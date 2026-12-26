import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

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

private def cellTable : Nat := 0x40033a000967b9ed8002c9ec7ae000a300064800731e879e000770009480012c000420000d001153c2f0400024efbbd0010b3baee400426001fa769d93b6ec1e275cf1bac791d53caea400344e9ba4799d13d2e81ea73e00189000da8006ac00104e5b94731c939ae440029a0009e719c58005b9c470ce3b84739c180059400148dfb7d000608006c400114ddb7500097372dc1bc6dcdeb6d000bd800609b46ce0010b00020800071b06be0005a6b9ad362d6400110d5b55000ec800111a869e001e90009a80089400428d1b4500016342d01a467cd2b3c6999d352ce4001bccdb346c99936acc1c065e000db000b132aca400162000d264991326c84002d6001726398d8001ec000fcc5b150007a312c4400128c3b0c6318531ec24002ae000c26098180057400132000845f97d2febe1805ee000bf00053800364000d8bbaec5e1752f2ba4001c2001785c9712e6b817a5bcc1adc6596d80050c00314b5ad50004d8003a16859e000b4599652d2b24001d600093001008001596057e0022d0001180002c0044600000569592b6ac15c55caeaad0010180083c003fca9aa4551512aaa84003eca7a9d0002f29aa615e52cb0a95000f28007514851ca4a8c589458003bc002f8a1a84511412c6a0400296001a90005027a9e13e4ee000b7000732729c13a4de000ab00039800729344ce001c24c9318002b9304bc9aa5d000cd8007740040a001f84a9298000cc0009c93a4d0003324a9212848c95a45000de2429012c47e001464791d25a8e13646c9fa35000b08004e4000b88ba2d0009b22a8a11844e0016d0006b2228811243e0006f000fa21a864000c2001de429098001510841c85a0d000dd8001a10440c82a05000a0800691003fc809fd0005d800744003b6000310010c80009c004520002a3d8f51ee7a0f83cc7c9e5001061e2780fa3be001cf000f61da760ee3ac7d9d5000e01d2740fc39c7e9cc438e580053c0036600074388e11c6704001ee0013e378dd1be6e4001a2001b7000eb1b26c40009a00058358d51ae6a40035c699a4368d18003f40034c6799d0006619a660d032c6d994390c92326416c31e0019f0004618a624001e2001b900099800140c02fc6097d0001e800118bc2ee001c62e8b980014c0007e0021d000f916a5a400442002062c8b18000ec000085795c2c0ad166560b62ac5b9542e0a98006f8a829c5e94c308a51865240032a0018e288a18002a4003584f93c2809d1464e40010e00126268998002b09825e000b9000768004c4003fa001e7000128007a89023c4891c2488d1264609422c4a9142588980059c002920007c218858006608420c439042208113640400302001a01f87d80065c0038a001701e8790f63c07c1de000c7000c68005f8741cc3a8e41d87180041c00324378dd0007d8004ac002d0358d50007f0d23406c19c368cd0005e8003386418c328c41c0610fe304002aa0009c1785d8005785c16e00103000320b22c40030c2b8ad00048800844003c4298a5000e90a2284000920020b0001409a264003dc258950001b800064000282388d000088000204410c22884120410922004e0fc2787c1503d8002383c0ec2a874168398005d400322000dc0d83506e1a40030a000e20c831066180380be000cb0009d8003c82c0ac16855000ad8005d82809c1484d00062800204000c6001e1001048000bc000840f83c0801d0420e02206e001c8068198001e01805c1182c090158004f40006a001f10001c0220801203e0006a0380d80043c000e00581403009026044002a40380c0500504a0202e00c2f80431801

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
    ClosedState (140 - 7) 279 (0x40041100000000000000000000000000000000, 0x4000000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x1440001100000000000000000000000000000000, 0x4040000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x1050001100000000000000000000000000000000, 0x404040000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x1040003100000000000000000000000000000000, 0x414040000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x401040001100000000000000000000000000000000, 0x414042000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x1040009100000000000000000000000000000000, 0x400414042000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x1048001100000000000000000000000000000000, 0x40041404a000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x1040001180000000000000000000000000000000, 0x40041c04a000000000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x3040001100000000000000000000000000000000, 0x40041c04a080000000000000000000000000000000) :=
⟨(br 127
(br 154
(br 157
(br 166
(pk 8 41 0x1be243e7f13d0be0334ca593bb2d8eeb528c49793e10405e6dfb735787d2b12c751c7d6664cdfdd337c4116a2413d7fd473fb96695b793fee578af88d3084c7a840b89e749cdf791ac27b9df5273c89fcbd2dbf4561393f7fc3c0f6d0d4170ae28166212359bb6d15eedb27c73090fb2cf6fbdf1ba841e0d39b26cf5c55668fc737ff4df4f5434c848a75b5b755e35b2f42d3ad35bae2e327844da8b0b60e7585b96c9a4b7158e4f7b98f13f423501dd6e74fc368d4c607a13fa1df6f0dc8e7e8293cae029a1aa56744f846ba084e939bc9f7fdfd8fbedb1595fe23fe7a0f3c8366b25b9d65e1ade92a1bbaf0737ad05a3d96299fd56b5923efabe2effa4e4fdba794eaf4749ac71d62bac273881e56352b8761c50abd7a2bf7b14bd1d2bd3fdf2bffe7fc6d6bad)
(br 178
(pk 8 29 0x48edcdc53556e5015bb9dc61b9d849238dfec02e526838d6c73fad4eee218aca4720c9a2a37e6f38fe16b71b857c63bafc1fb8dcaa39ec2a0755995c59ee70e83f349e375bfdd799e1f3bb8b9d3ab5835b993ea1ad04e7d81c2aa927a6916b4fec750b73df5582848adc626c8fcf4a73ed80f95dfd340ecb2e6921551cfb3109af718dd26e234c2150afc7d05f7ce43a96cae5493d54327e92a171a4c215bb7306ad6bfad09c3c0b80711789beadd24775eb5a74412bdbe113fb2b9642a72930175b8db62b738b9bc6b6395e146cb6f94116a508456c70aa64285ae57195dab61abd41a2e2702272df4126dac13ffbf73652615052bae3c20aa1b8de867fb8d61d3148ea1738ac31893e863d6db4b60f5ecd402f739aeb7b95dc6e21bfd86ee350cdcdb20f87)
(pk 8 33 0x566da4775857cb34f7720e18858ee79871b9cd390f1535e6c95e2aaff3845fb9aaf0ab1c9f158af9bc691e7573a1d275b93e544f37dd6eeae2bf9d0e7324c20bcea97bade685596c75e8ac2526eb4e8ed14c2da311b969bb82b398ddd65736bdc62233db2824ee3e070ad8b7254a48c66a073e75295ceea10f37bad8e9d7bb3d96931b8c4e5b6122b1dffc62c63cf0e30a1dbb32a471896a4f3984f3b946e7b03d58d2dbfc46a617186c14fb726fb7456e55493feeb705abeeb73a6a57916fa05c17e31f709e402641d5f2b8ed23dbe49934d0e91d4293af55ab7058e9249e7fa95c55f68f7181)))
(br 151
(br 121
(pk 9 29 0x12617efcc9dd3a6fcd5a3ccfd50165e5aee65fcd834fed8e937a93b8d4314ced2b338c0b5767dd60203b79d7f625ad403263bb3b899e17ab5e0fb7eea8ac751b49ac1ab8c0f8419f79dd9f610f15c19abf2162cf63b77a6d66b537843ce3fb6985f7b6164770768f0e98f68eaa5533083771a8669be71547cee33f38cf89c607190cbbe950f81c357b39dc607b5114cd556bf60d5f61b198586b1d554e384ee7f9ef482ce3ceb52afd812ab8c3408e03be8d30aba8343502269f82fa3f7c3eb6623f1f571eb597337c4173a6bde3eabd6a6931b71e5cc3550bdd56ce473dd8554297cf66150cc76c3c659b17b99c61a1b9e9aaf748eb534869c5e40b74e3953731dfa996aae363bdd842caa01c3f61d6a9ec2ac739c6acca573e0d629147692e82f554359b73ef87)
(br 161
(pk 7 28 0xdb5eab64757aac674f5554313d235edef2b59f9a4d073de8e35a7420fdc6b55bda696ddb77199784db56abd55b4c3c4cfaf56a0d27b74ff77b16152b8101e07e7ef5239feeb03aad84da3e61a317ecb7d77b4bdaaa91cfee2663d46cb7987dd7e91d420dd2334a8d9cfc380edb792473b15aa3499111431a6b703a16a5b65e0d54bd4bd568ba4fee8748ee36136a6c5)
(pk 9 38 0x16446b1b741f9fd8e7b4b6aaffe7c4b6787c06aee221f67977ad5f27b752a3b8eefffb896aa4ddac6b3687f3e67dfcf70d6499e1acd09bcffb9d43512cf292c2360d7aab81abd0d49e7723537bc6fabbd43692bdb5549a4dac22295555e8346cf7aa437c63ae1cc3c61b5a9dd7bce10f367f48fd8fd2add56a472c87d544b4ebbdefc491cec337d71a6d98a3c3ad450cfa1712d3a1f738e3675e8a1a9948d48e49bbc4b5554bd4350cb3d50e6b1dff19b2cac02bd6115b3e91d9cbd399de9322643af55a88c830858ecbfdd6635aadc4f23b15cd9b5ba4f71a752a7f12d343eaacf61071d7c68c3b004eb23bfeb71d83f569cc2fb76258adca7f33eebc72476727c1a0093e47e334f15500fa95f1b5e835f71bb6fdcc09d578fbce36a71d48739233f23bbc1ceb349dc52fae4712d273517cee24684e01795500bfbd456b733bdecf6c7fe1c92f2b73e85d3aad778ed155e3d9591a0734e132a8d7a3b99a68a97a077cdbfef557df268d4571b773fd8597bf7dd6aa91db1c7b8acff770127c2131ea149d3a35add5a1abda873c8eecc4b738af5546151cc9ee30b123bebfef562d667936aa525deb5738fe731ac0edd8cc9ee30f)))
(br 155
(pk 9 35 0x1d603d7e7dcb84ec5b2c353912a30c9d672029a0a1076cdb7717e77548951864f656edf39b6af6ec4b63b2cad272b49b0356094f8fafe67db77a3b99f675583c9f3f998cfbaab4f213aacfe7b6ed9657c98654634d4293ce81f6e269dcfe0ac7e1f842be7c1e77638d3cf842a4f8dfd6a754835eb0e093b29c91f9e282a990d44b48f20c208d34995c6b31eab6785cee67eb49ea931cac1e3b49d6eaf51a853a4f85514feda14e17eb68f49874eaad5ea5f1983d2a75e7e7ceb15635c618cad46ab18f23eda1c256ec23b3b9b8eb33e29fc24dbc2c5964474ee73924e1e2be52472bfadb61d3919cff107d6145afdcbb2d5a7909db619cc61e2e53ce8cba7a92fd8d9a3703cd31bc3e8b89ab02fb6af6d2acced23736bfa4e24ecf20d23edb2cdef6e136d9f6e6169392799d8d67cdf7a1b8ce24cc9aeb5fb2c252736a74ff423487aa535ed49dbaf51136add96cf3f8dd853e6d9bb0fa31c9d8b7db116e83d42cf8de1c4d0c93ef5d65fc3c5fb)
(br 159
(br 131
(pk 6 35 0x6f84d9ab4f29d0ea6f5b137b5ba5d058ccde72e37d62cfea172ee24fa4e34d9f36adc3524dc59e4fade283dceaa2b61)
(pk 9 37 0x758cbf3e479a3bd79d69f247aa48e4580e149a66b5df1dc7ce44d03bfe6ddf37ed609bf46993d5c4526fbc8e353755e273dc0e72323ffef2751e7ccf81c91c567f1984dad6a9d5695dff6eaa914da3549d46b7a704badd4df57bf56e0477bd00c3acd848ae73ba1d2a1a99fa727c56b751acf8967522e61a8ee3bf3abb89b566af13e0e72a327a1c3c1a0d40fe3240759f19340f56048faee0eb74913dc42556cdceb5719b43b9c93d9e0f152aa501dcc53effa97e48fd6e7113a1cd5acfe331a6f6a4e8aaa48e1e3ea287ee7d354f5e4fafc2faa83d99df2f64e67c095b6b01f2f04b94e8d3f7368ef6ec27130869c507a7d7ffdccff2e1043ebb8ca74764d3329c4e610f03db4ad12bd2ea4e32f180b9d6f4a008483dcfbe5b87d3a33759caacdadd09a7a31be6fbbfbb89210e99feb51b8c04e56ee77528cf7770eab5567bd7b893cea0972e373ade5409074d67aac7653a7b89b4f7a5f515d6e077ab2f1da5444e59e1a14b4f349ea34d5979ec66e367aadc4ba3b0f914f25d27de9b4cf43dce957a88d49d6728bb994ef587fb))
(br 161
(br 164
(pk 8 36 0x3fb5b27ad4172726fb432cb0f9ff092f18c45c37ae55594ab70f9552b3d2bb9725e154be5d62cf6cb559d4bfcf4e92aeefa791873d7ade256dd86bc5bde9ac5efb99f85461f01a382a1f310df764d7a9989e25e9beeb7726922bbf13da5198b68efd6294978794b5aaf40fe28a693137f38046e0f0d03c6d9551ee84f9abd18b3d759ecded2e27137bac979dd379cba0d3927dba79db1f40546374527a6ad6756dbff9f1bcf57d4d123de55ab631a479be47)
(br 166
(pk 8 22 0xe204fbf58bf129a22ee3749c39f765ef6b8afd362825a6b418c556d508a6dac3efbb88c61e6d6d89f2ad5f34755733a9cee03dac049a3e936bccea7176e3c698eb314d8a0bae7ee9aafa4caacb8f741143082ccb71eaf53ffcf703be26d55acb9a5b08e318cc6eaf55b8ab4dba4d5b1133ad6af80ac84b5cbd3e4713f3ba169c88da737d3d352d95bff12f0b6ab07a02ffe7ae2db1acdf792543d3acbda6f403b39b4134d3fa75ee210cc62667ddff4a916ab2f339caad6b49ce422e6f3cb6c241ed3466987)
(br 174
(pk 9 30 0xc878faad37dff1d13e76f4272f4a59dc833defa9407dc621533abee2af6ec52bdbe4b7156b49ed4bd33e2eec0edbb8ed96ada2f6ddbe1d7fd89a132d21a5eb6c66f769079c4a3f707a4f6a6add7cdf06507ff16bbe9080fca2f1605eec190254b45ac65dc4c9e72054327d0f95c23db86926469b13396949c77081519121c8cad53a34d4a8ae2375183dff6d9b41cff82a4f2d05166bffbed26f9a602e20e69211934b6ebfed3bfa3e47114b556c8fbe9d49c25ff3c9b6848a139b4eb07fdc7d4f6d974f79aa3df05d52772f589eed2dabe9a9a6627ff692bcc63df76e32705d5aaf9be274e9b55ed231e11e92383feea37fda4632b889935b6af697fcf26d711f46987a75460e6faf6846eb7ebc4f210d35481720d23bdc9f84277cc21a48ee4f7279b5a44f5ff39ad247a130ceb76a182a31693385c4eeb5ffce82b9823e948e8a02ef6e8dd278701687278c65cea4f27d36826b5ab5429aa4edd0948ebd108a326d55fc38dcce02f72e66cab4633e927d167a6bd0debc9a2e71d1edd05def15de67a690ee5b6dd2bef4ffd695f15c6d1e5dc4c93b683aad0be92b420c5cf4dbba3c1324fff03db425b65ddff5)
(br 178
(pk 9 36 0x171ee629d46e266f0de4cbd4c7813fa0f62d52f54be654aaab3dce0cb844c4fe8cdce047a2b33d6bf027ac1ecb7391a7bcd5faac99229b93ebcbf234ed3212746e1aa11d67b2a65b4e8d67263da3c4aa8dc6309db98356b50d686f6e68f18844c9e6f7a81d2dd284fdd6950843acc84bdc6b5b8cf7307bd42270ee23adbcce52d6af54aa68bb2ebc23b32332bd3e7b6fd42a50cb9d626bdb99bb5cc65dfe11cc4efc50c69842cca8e33f713c412bcd6729baa84ea35bad69d7121cedb255db2fc1f96c3184fdecae9a3b590b56f7c2ba3c85a9a1707017f7af71556db9d9e3b4a973b501d3c6fb59a3c4106843239521b9153f5b83cfa16c84793d683be96c7b93fdfe426755254cc3a1099eb7fd4b7db13f11305dbc20835c6f40362b736f855b64f0950ab41e10a366a12cfe9d02f5e88fd7e9d5552a8db6e27f55a6420d13d5eb7a84698a9bdb774111b5a11c318705c4fa47216fc514714208b9737410dfd5c4f56c8421d16af517bd247d2b8f1f5b9d43)
(pk 9 29 0x73849bce75aef8085444e546e34e95f540bd79b8dfb609ad068cc2d5b597956af96dd4e3bef739d730131755ab684464724737db57a22b7b410d5b93b6c9f7113d1a66f6e8cc241aa1df37e474fc3a8b9b44e0682daeadf49ed668f6ecd0bb54ee4fd239fc20c386c9be26bc8d2e3c9fadd0265265420d7415434e84e6d568cf731fb5ebf6d9b61f55d55695eb8f2bfa09b7d45784b788d87286471a64f97bcfff089c87cba68f2e9dc65721f0ebac0a9741fe8f0232fab56ce71983d2386b87b588869d58ee221173ff75044d27df0dc1e33bd1dc33b3327e35a33ff4ca6f9137ddc4f0f55a7bb7057b4c09c974bd0f56e9d27fc6189ca4cb2dc5d6ab1cc393e0fa1f8d6b3f869276fcdc204f5b76333683c9793ee367a55464e9a651c508e1c98d50488271df862afcc9869477e210b6c0fbad34fe376ed841ebf554511af22b09dd6a22d44d9e9734ee65c42127fdcf7692fd9c228319b3c61f79a4de3558cf549f3ddc6318a4f91cd277a10a5bbb735571364da174ab7546394daf61719d8387eef9756e023f339bef6ad34bd29a22dcc1a8a29b131161d57d2a03fab2c8327b7416f7a9)))))
(pk 8 34 0x3764bdfa3b12ccf7ec5617b569bdc5f89717394b3c8ef0aa3c3a3bc293dc790cd864396f172682c9b6672ef2cd373fdc9b275ed78c71ad8daf9d065c4a8efac6b4827bd27c58fabd3326b8a7c57f79b8fada1aa846980e2960cdfb04c9ec699730b98833ed62cde1bf32373bebd3a9386a4de7d8d67fb86f55be277999e49f8a7b5ee18ce950dee9f26da784bd0bbdd5a6f36a6f970ad7b9b43ee96a3b1caee3a8b5784b52e6cfa4faa184277b78a5f3a759e333c8ecb4f09126a4edfad5403e13de689631a4eb7509e4da3b097127f6c560f))))))
(br 166
(br 159
(br 125
(br 165
(pk 7 25 0x2bc0f9e97ca3dafee678901d64140ada3df7d063ef2e11e237c5dae9bdccf9026fa7c242079a590fb5c3f3e5b99dc830cdec355d15fee126dfb091fbf15979be2d923bb808470d6d601abca63bb2f5f9ecb583ba8f25fc536c9c20d9e7b7148fdf0127fccf726888d32e9640537157a0adcd27a103b23b8abc0611cda93ffc5fc52d7238ccf212e2ad2471abfebda7)
(pk 9 35 0x2ad8adcb8d349a6c241e11cea4fb74efc5f9bf89864bf031731ef308973556e93eb15a747198480957ec636ec3dc7569b3cb993eccb7663df4df9627deeaa8a4b1bf9791c8afe791f4412fc420a039acfb1ee4f4ea572a18e8fa137b8b95c2420b1f8cd471acd93c80d7307143538a6dd48f7fc04f94d7fcfa469343a2d33b8b6de5892cf704d3edd9eeb98b9169f7c16d3445a2d3502f898ea47804c8a6dd3188ab4dc622a39fc068d1a098ff319e9ff9a4f71a0194e1d18dff01fbaa9bf14c7c47f5e0486bc3beef680d69b51309df447e0a3353847078c75a0ca2e7f7387f7cee4fb5c140a6fa543217dbb51c660aad6658df77d551580bfedd08fb999e5f8b84b5dbb499fc9f1bc75ba6e5cf210404660a108d445df5f89c3deac8e104c7a4c660f1584e378eb8d32e25a4d473f98faf1ad5a79a7cf2950aefd4fc41738a484dd3932174c8523d5f91dc4df0f67a75016d2685322b05fb9d4ff6584464fedd84edd665aeffbccddc573a8e27c560f3fa8e9bab5e7bfb52657f108d8a140f359e4da10c9ccf3dcaade11c9787d4732e10bdad6cff28f05d3edda6c2427efc96931a8bad457d3ab2e471f5fc6b09c14f26d0149db9d0890a6842fb0eab5c4f233bd))
(br 113
(br 176
(pk 7 22 0x806714f80b323e80b32191bd8f0191b7e071771933e4c723a47835a7079fd56330509a2e3bf4b3fcb20716cb9b5c682cb75883a731ee291f5e759be176fad0cb030d4661e93e9a29bfe2b0549aadc423b32ad4ace950df24fd9957d2aab8737c4ea3)
(br 92
(pk 6 21 0x51b3c4e13116b5b7327d23dc4d458e9b24fe7b970f82b8bdd476e67d09d56de0bd7ef8fa0600c5d5e53287747d956b8c69d)
(br 174
(pk 6 21 0x37df49a57839cbab9debd46cb116c4c4bfb078c627d5b32e76b8b95f5f057106bff06b3a3cc3b758d)
(br 164
(pk 4 8 0x12a3aeafa1abfe6ed08d33e4c6a3)
(br 202
(pk 4 7 0x7bd7beb3f00e1c0796cd918c27)
(br 184
(pk 7 23 0xbf7396a9f0ac66b4108982a1d2deb857bf17ff346042582e0f5613ff3d62b80e74cf6b9ccee37aac66794380df4c14733432c9beae5fbbbae6803b1173bb5d3b9faa1aac97a4c4b717fc6691cc7957899b24697e09a768794038eb62a3e7e7731e7f0f33f2ba68d308263d420f6f8459bc73d16ffa746627)
(pk 9 38 0x33f3e946518fdcfd6a97cb2cca8c1e95717fd5c97ad63a0773d2a3e2b1635e3eff73f9a0bf389a25aadc5cf6323a6c33fb13666826f90fb8a7cbf287949f71eb1ecc4e55ffd707010df7e7d6f5f80dd058fdf657d1dba6193fcaf7f09c2f9e5ca3dd34e4074733e4dca7f37e7e67f960b64b026458f9bf509fd6427fa4d2a22d5f12cd333f3219f02dcfcfa259be470e3dce1e3eefd23896cb7380b329f33f5cc308f9a1fcfcfa27e533783cb591602723a20eac5c40b5979fbfe1d36f019b2af942f23312cfe0acc8f2af80d79430073f67bae8dc77c57cd97118c564fd2a0ec4c07af3bbfe6f01665433a09f1d75bf546f7728ac6609b320aaf55a741740b58478ad62d74ee7ed45850d4789e98998cfd48ede0d39d6c838af637fcee030b4df37b5cee2ad9fefd09b23191a1380d97b3d5ae47800796c847ac6098bcc847523c9516dc54279cfc05be4fd5f05cf20ff96ec0748e6b2a1998c663c8d09d997fccfdbc153a2588e0dea39fc4b0e83f7c5c273caacb9b2dae318ad3a3593e34d2bb983cd09c87cd957f7d6b2342728773558d60387)))))))
(br 109
(br 107
(pk 6 21 0x19ea3b2c061aa47e0ae2ad7e8473ac5c7d7d5b1477cc9c72f01f733af5dca0aebefc03cfc9f15efa87fb55)
(br 188
(pk 6 16 0xa36ed9f9cb2c4b48eaf11bf664bf91c9f67ebd08f17d83e2feb38ebac45605f37ca1f69e3aa39749f6e6e50bce52b7f0fefb176edcabd11710f)
(pk 9 29 0x7528f35ca17dd2ddc3a2be6b2b3d2aae4198f4f97b22d7c3e7515d666c119b2c811d4043e7f218ae1f72eec0272b7a7fbe1104ca659ead64fc53678ae06d4a3b95f5bb1fc289f7e6ed16479d52f82e3eb53e6be116f64ff7c7f190156d8a7477a709a95770aec6fd5414178125b7b0ae2f11741053dda946aabd439bc26a865fb642b3f80aa87fe4770f0ae0776350d9665549fab4535acee754eb784753a55178835d70fa7f3643e93b88a7bf5527c20b9709cde19717cd185f6589613cea1f54371a33fc23f39f82e0628f1647076f77c6fdf8269d299bf5e37c5d4e1d5f84ecbce5f27711716b87fd86fad50ffc57fedab6729affac46309c1367acbd6b01b5d2d9b29d53ee936b5012b88351aaad4b2063ae5effa54e54bcb4c05a729ec9f2e906a3eb17e05d67b519641eca453b8f97eff90eebdf3e85f116cbcb24fcd05d14f645ae75ac7bb24743aaa4e956655eade20b9beafa56282d94dca26c3bf94606af05c3dc5fffb00d272bdbc758aa10d423b32aaad9d1345e9fcc0bcd2780b5d979d59908ea15572a1d155ae295dccc4c2b3f85c1eee3edeb5c9f06a078d)))
(pk 8 31 0xafc534e7af19fd7b74ca67f7e563feb60d6ac7f17c32dd9c72c13f9fdff28179aaf0189f5787c98af5a11c93a1269345cae4680e2806e36a4a89fe3c60bc0b9b3a22df8ac9a2f7e9c606cb0bf239366e9a1d1475576e8d67d3fce56367e062b48f364bc9f8ad5eafb7327d429d56a2b2f6ead6753691a35a7a9c2e39b8c086f1f7ca540e7753bccda4503fb16203874d8500ac416f4728d6bf6b6cb20d471149c1497b3fe24faf4737d85fac1fcac0bee8c43fd93e773fa6d56af07a4701956c69af4569a7d33))))
(br 151
(br 169
(pk 9 32 0xb9c423c3ae3d421949c7dc50b8548aaea3e820abb9146c9f79b4d7dbb0eaaf8d64fc7ffb27c195b13855c6dd86dc73fdb05ea182e0bedb790b5b246877af87d0b4dbef4b6a86fa0e7b6fb3b87d6a157171a8e7927c7f8a576d7587dd7c15df0d4df0e468af0b424b2dbdaa19552677693db6d3f36fcc04d14cadb6ee1f8c271fdf42e6d311c6285ebc2b0ab390e6d1d4c5f6db7191c3ffdd681cdfec5e6d2af569b42eeb1b28bc40c08e43b4f410c9debe9383ade43ed892cb601f5bccda75b386a6c923d09b6359fc5c4b723a4e7f36a34aa1eda6470bef6acb9c91f89fcce622ccd9b0acdb7a27edd0d86a3995c6b2342eb14d7d8c4db3a3431a18fab52f994df52d26aa77678861b0d5d6011fa8eb25a959476f8ee2e1f6e9b73734fbdd87ba348e03579255f8af86af33dacab42fc9b1f90b4a33fdfc069d2d6fcbfad63f53201fd8fe847a5f33d6a3e4deecb5a8651d528f355caf4d04c3ea36d9250beaaa386a10b32fb5684750a1d7ad904ecc8ac2118c354e9bc876cf11fe52d6a0fcca7775b6c565949af53a9b57ab53ff7)
(br 161
(pk 7 22 0x1faf80c7d7e0b6929d0664244c85f552e9feb589714d95437fc8701b3f57ab42faf515bc034d038c45c1f7587e28f3c9b6bb618c0bd1ad406f622b1f9803cf6d99dc55ed6c3e7faf41eefee2699a8c6b589fe25aaccee20336ab56b9d)
(br 99
(pk 6 17 0xf73f9cfe4681c44f635509887c9781bcff315d269399cd60c4679ef3e3123e7892a4c2a3525e2b6ed3d56034d)
(br 86
(pk 5 20 0xef14ce91e25a8d5a11d276daf46b3fa74132ba841e0367eb1)
(br 119
(pk 8 35 0x3feaef391c5791333d4b34b699332b2c3504c567f2d7eeab63af53aaf7431999c731105bf41f8aeaf3fc979779d5a031947b11a4ebfab90e131feb58ee8682d1105fb9698c8ae1f8ff9650497b9c93e3558d61ed776c0d7cd8e7958ffe1ff26a38a9e75e01b38047e562b8c4ccdb7bf1770b2ae67568cc1f86a037431cc1622fd1d051d6bef32c50592f71f701a4c131ecb2c77700ffe00f3d9c6b5eabc2cab9a1923da60fc9e099ed74f3ad02f9cad49ed9268ad2e7710d47d673324cbf778700d267333c57ac48e108fdab6eeaf6eb74dcb92165cb26f7781d6bee5fc1682ed91dffe4a2dd0c9ee73caf4067bc3cd)
(pk 8 34 0x4683bab83faf8ca2cad238fe7758ccacf5963f72866695c5c77cfcde0fc443e0f12d7a91d3aaf28296cc457d5d350ef65fa68be2687c4b17c70ff376c3bcd5e80d3a8a4954751d697a49c3b6463cda862ba74a302cff7f328b2b8a450321c64771d4fe63ca795b4d7b5e9475a72edabd1a05b7b4fc67abeec5ad5ceeb199ccae865d51e83f0e85f27e96d5f11690fb1ce57beb15c4fdef88571a857f331388cb3d54356b1c9fda89a63d4324abd019429a350ee1f018d7cdbc6feb07464cfe74b8f741237fe394f391c8a3edd3082498841ace83f9f9253107e2b07af4179a670c71ce54ddb03ebc7f030708d15d261915abcf60fd5b140603cb66caa1e780f9f84eff9476a457fa699fb8fe9e79))))))
(br 155
(br 95
(pk 5 12 0xfdeb035eb39fe36ac42e6e75c98fbb6cfd46093eabeab8719b1a2b)
(pk 9 31 0x36ab457a4fad277d3fcd8ebbf8727d464981af5560f19bec0eedb7f3f6b9f7cb9d644561f49309179b2f68ccfe8523b38dbcfc56af3388af52393d0e49facdc3389faf538cc459693a87ad9fbec6e2b9d1365ac728b8e9fa1d1adb9ea2c84c8a94eae299bbcc0b266f7d9d5afd64f2cb9cfba367e873acccd77f15c513c690189d73d9b57adb518dd3693a2e346feb51dc85cbad5adb764f82ac6dd33b5c03931257ee67b0c8358a6d49c22e7917f493b69177648f4336b525e57f2e154bed713f9fb73370658a3fe7e6e286194d7b5ce109584d24afd282566e099fe67664f2a13e9bca65cbab4092fd41cfdcb99dfc15d74611b14fe51958d66fcd4996597b32e7bd1ed275633db9a6a8da5cb9b9f4b2e7664de7909d36eb543365278737c92aacf68a031fdbb8748ff60da1a94ed25f95da46a1ba3cfd264692579bf842518dc130d965e615f6b7355a8e6f3cbac14eb91ccfdbf34ebad1bf1abddb0212635195fc36fb4beddbf73925163cf09d9786aeb3c9f492aacde5922e7e0a35ab4598711a87e77fe683524aeb56a471babc4843925bf6eabd23ba185cda040d9667fb60fb1))
(br 157
(br 169
(pk 7 30 0x49d4065736ab5be2bc382a6ebd1979acf7c42ba506ffa1f019edc4ea7fa4ccacf2cbf8468c4db472be952db755f3dab433238ee4d93f91f4f26f36ab515252696a3ff621cb2935ecddb15ceeb4df27fad4ba9133a8c5b6cf49d7d2fa5b5aaf5153ab59d4937b37e44cafa56e9dd352701b735687db6dd86d64ca4dfb165251678fb96983f349eefe3)
(br 180
(pk 5 14 0x10b73c16ae9b15c41e1f2e9be064dadf738e38d60f4da79)
(br 109
(br 188
(pk 7 30 0x352564d6ab4df64f1b8b9fc36dd7fd8ee59a3a8859920dc42b8a05f3f099df3a044f7fe4cfd722819b9ae86e0f1f2fd4adb27c060f18b89943e454e80dde357ce262fe29bddecf4ea1f18b95c5f250afdc46a4fd50d3aff8e936f49a758dd9f8ac1ecf63f176b93f7fd3acf467ecf171435909953acf7bca55d3a9fef9af)
(pk 9 33 0xb2359a37816a8b62613fcac849fb478b39792104cee41abe378d83a060d7fe7d67a04c570e92158cc7ab4d260f6d93c1aac9dfe49b6b0355968f4504db99a3ddc4d776e64f2687ed1663d2cb2f1161db58b8eb0ecd158269307bd9ca0c84dc416efb50d942bd49d5fff4be4fd5fdf6e896c2c8babc8478756421a826bf173e821bdf0be9d5a67eee63706b2f81f978c7cff6dff9b2a2b82dfa8a93a7406ffa559405fc85b4522641328ee5bf25167cee672a99934899952fabe0e989ca1677fe83238f7725e4d3705c56f2bf4150f376c594fca1ff8e59af62b8d77dc4f9b567b9e06b34154ab213286da3c909ecfaafab5baef712bb3dd7147ef3e85f6ec037f0d86e9f6ebfe7b1fcac25ae655a8c59ee23e33e29341edb05b2f3d83f17287feb507d3f32abef9fb0e59b2a4a8d4834be4f37ed4ff1dd64a8b2552174cac8467efabf9783e954befb14d2d93f7fd5f27bd367a06a3e5d33dbed3a4852f93d5fb586daedd5d02cdf77ab86ded3fc56e575))
(pk 6 27 0x7d7efea512cadadaacf2a10d97e15bd0ac74a5ef282e72cbad5a35a8e2ad8da2b91f1c91e4c25b955e1955be8cfdf0a12c6e93cfc068721f73))))
(br 167
(pk 6 18 0x315ed553c8e750cbe636a774813a9bafda5b69286e9b0ea38f6a53336c3c1dcb125778895748a6074a843c48aa503fb4da4d8edcd8d)
(br 161
(br 164
(pk 7 26 0x4f9a13343bee6750bcd23cab5c2737bfedb0cf8988e78f78aaf771f774048a1146b32dd4a874277fd352526a29bcd64a8d61385fe44519cade814fce2b3d49e740cdf4d9dd7fe9c27c3d4212333f8d351b8e93c824b1445cbb2c9f48eaab5373a9211a6af713f973085ed079bd35b693b689289ecf0ab743a6d757fc6e1a69da36903)
(br 169
(pk 8 25 0xc5a52faacce9a17aaafcfd9e7fb4855ae7b3caae8c173736927ad22bdc0c1bf7dbad2a108e65d99f70b665a522897b6de8ca1767fc89f2d7bee2d2655fc8e124d2b7dd7ae26fc8e1542d27c2ded8a36504c17754be4fb3dbae9942d0b6d745cbc38d1c511aadf701a470b69a1255ed94650d251a76c8a6e196b842125d16bdf6efbafc27e2e3aafd386ebf3de1d7a754be6d5599c978c5c555bb12f67a4f1179e6fed93574f6fe22995cf9955e6cfc06b59976657e229aa79d)
(br 174
(pk 8 24 0xbf210ea1ce42f24d1bb2dfa4ff6a28d0c6f463bd294a1721809a2ad6113b568f10cd92d7fe1d88fc7f02dc68c6451bdb914b6793f7793dca9bd633935b54b50ceff2b6af1711616b5bbd08f3f43b9e27ef6d23eed886485e60ba7ad4d97ffdf7d5f135573f5eb763333a95c4190f6655e1bf58fa25238b1cd189edc5d6790952cdb339fd154a0c989344b3209e426275e7d1717f460f096ed967225928b1986399332a5aa6728fb6bd71128baff7070e4a5b696b8a1d68f365efba0c5cae3148a15bf4d11b239b2a8648edaad4947d579e4dab5b755abd49e7479fb8848a451dd7)
(pk 9 32 0x644523b6ddea39b6fe0f19a1dcb915e42717f55bcaaa3c87286033e848bf8aeb6daa9145b28f082e5c9f43848377f115519bfe4f9428b5b34e54d7d743390f9b6ba5537df4fee5c249f113112dc527c4e0f22f1229d50f272be543a15ac449fbff9f88d6eebc2361d4a07ee0f83ccf7722f5bf5a4ff3a8c4b59b9172cf725816cef326d1aac3e9ab1ad6d6cd32dd3f76260f556e864bcee7f8966707e5d07aabf9e409ed9b66b091e9bbecf5deb58260593426b5df975ca0f37c5f33f483ff7ad1bfb6da134de7df7079b44b35d9e0f4a67fb66fe7ae991b734cfe6750898b4c8e67a4707b48dcba065686fbf1884f9fb2cba7f9c99d5e245c1bf3ce8314a3d265ba65cc208047bff085275435e823a2d69ffaf18fdce82ff9d72f0cf076e98c6d2adf7030ca16d3410f7fbac6cf5560f332cfcff1babecb55842dd8d67b33b6c620e018908a681ebc5cf752b7ed67b95f8a9290ef23a7b80ffb839e589bcd146e7707a675788e78d349c1f9c46b3f84effb49e6f4daad3ad7e9ab19ec273b83d117999c69b49e4cd6b9d))))
(pk 9 35 0x15c2195d35ff198d6bd3c9b55a0307bbb5df2259ee7b936a75f8df35ed050ab5b93711bdb6473c846a6a9c130a8dcda0ae233df6e75a36ab4c69d65923bbefd26624bde677cd156d7ede7908ce896cc98f56b767be392381936da48ea3c757e9a61150b324bc69e58d6678a8449b26e9c75261f79b5cdcdfe24e99c52b47b8c647247ad719b3c8624b2476d26eb63e854e8cc6ecbe5c1971368c43aef4984e796d8ccdf7a17ada7937efb6dcb9f47df71adf327eb3dc28efaad49c2745f74e9d5ff5ac353e424a0ad63583f3aa745c69f58ac31151be07f756b6c6b3caac4b36cd079d7ce67cfc63a4d633cb5d9ea3b2c9bad059c48b5b2d74e6d49c662b44e7e4dce8c4469b62af7ac1e01ac6f90cb5b5e8c52f8ac1e334d13f6daeb567fcedd634ce9f09d2b18b1aee2583df2fe5d55)))))))
(br 112
(br 119
(pk 9 33 0x114a39aefca08756a66626f27854e315822f1da04eb799949e41ad40d6dc7bb427379e7acc4672660c9cef258cf76808743ef349d505559d7b61ed67d64943e1af9cfeabc74d1bcebc76e889e41d81ab6b6c17a86c9a144b3f95ce63dbcdff0a9e58e9a241d5d7e6029567add6f82c5e499bafb6671150ea69e4f5c10d84ee609033e657234fa791ac44ff51c3e9ac159b73738ec4b1cc17d606711882e9c6ff7fc8a149d3517acd9e79bbd82b373a2ba9e7b98269a0b7ca9c37c66e69ae406aa77cf16e62abf88782f302a94d25ecb32c3ac16e6f9051d9feb3110fa9d354712c664f39eb05918f30abfe333f971ee82354d2b9251ce2fdb59b04eb11d990ea4be417ee6e377a9f480d93378c5bb08dfc9e0b490d888cdde4d3ccbf31e826f00a3416033ebd4364955f05f821f8a2582b1d4ef93971f7)
(br 109
(br 151
(pk 8 35 0xef33c462ffcca650ffdeaef3db4acd82ee5d2cc35621d495a865b60bebf0fbbc9396267e35608bb15de037f63f0faa8b335cbab97e320822724e90c7e6047711eb8b7773324d62333bbcf730cfd276b8583d5dde4bc4b49556dbcf7658b05996977b731112c1e494ee017be219833617fcdedd37767e51f89f4f35d12d5cff84ca3810cc67ac5713fefbf09d2af325f9e4fb7691c3eeb2ea6b6c1e258cc8b548a137122abf6e757a87f46b781bff0353748df8a3a9381f8ae2a1c10277418a4612d152a93b7cfa453784e0d67fa80c479f95f0e91a10adcde93bfecf4ead387ecebc7)
(pk 9 34 0x1058286bf5086f1263f28a0746e8ab4ceef55fefabaa4ea1f1862a4a65185f203cf1185943273731b28f8202e6ebd88cc25b73e2d2a71bc064de9af57b42e8c4fc52afb5d8211377759472267d8c52e8fe12f5379731f1bc417fda5f2254a4ded2f93eee618aa99915477209dc88bd423921089ce0aaa2aa1805746f4fc03625cc2777ef99f353abfe18e902ca4fa6ef9b9f80fe32ef8bbeab4284c9b2a8614a35eaff8412e9dfb9be5a52387cdc1437cdf819ea2ba9c216ec97a47556659e87c27f9392329c089d3859d43e5d074883aa7d765e7fd4e1a0882d2af57d28604783aa3c15b726f0774b3dc20c27dc4e9f7dba286cbd62cf413d09d4abb99be4e011101aa8ab9fdeeb48ed719f1fb5985fe1194f6f7a562969b92e80c3e01a2ee677cd403c450814d714d647a4e77fb5386fcc00c77e582d246acc92bccee37554984753b7613814711befe5f474fba7df023cdf9aa4de6d2cf4ea1bc21eb4761fb14358b49d436b308f9f82708e7dd3acedca3d0937bdc43c2cbadf265399ac2d718a9c31e2b56384bcc66d3243b989c935270f0134be0add83f4db1eb02f1d4e5aa681598cda5e635))
(br 99
(pk 8 33 0x55c6495beb3799b671dcc76293f856dbef66973bcdb9acc2b562bf4b5a9c6c10facc8660bcdc747234e360b4b7de671a34ff3f98b0a6811ec2c45f23739538a3a8e8ee421afda4fb97db4502296b618bd914cdbb3bdfced0f8c1518ecde27e87761f2ea2b1617eac25e2387c66c2db45b718fe8c3e7f6eda4dc18e0e5853a5eb4c6b310b0ed1416011b8cc16505bba3cf24ca2df8ab4bc4b691cb73db9a6da6b1f8cc88608598b761e03035a9d8bc105f4f79987499949cf2521733598f6e9d40cd93dab737020fe202fa5ee29a044fdb38ab9b6badd86ff16da4e059fe7be992fbfc97efd962ffb00e8ff159a9dce7fbcc083c669a0b39230d8cb3145539c8a42aa38cc069363b4aadc5e635)
(br 175
(pk 5 15 0xc15bfdb094fbb058a406c71cd259e1aa688c31b1)
(br 186
(pk 6 19 0x6b854ef30f92f1ac14ed018ddc4ae6e649f080c24dcd4e6ef350fd984c403c1599272bb046b92046f28ff9)
(br 89
(pk 9 31 0x1621ab9cee756eb5c737b546c10559bf7fdaa5979dc369249455c563f387584dcfe5272843dba6f8d42b1249104c3265ff2f3462b304b078dc50c55bf784fd95c474ef30495dee5c20a4e0f712bbd6c5e631df179622312793084dec1b15abbdbab317b5ded73820ac5ab6d1e3b72ea723577c982e724a5f8bddeb70fba59fe03fb1dab10a3d95831282d715964f203df1207f89dffba30a0e16ec2c0bca15973be43762fd0fa8c141734cfc0ca4aa167b261a8286d4e73228284bec62e293a8eac4d0ed2553aacc7bbd6e7418bf66e7786a7549c56ab1b82f39a4c3631f30ee36a37e9759967bbc2be72c87c163be8c3ecf665fae701fd97ff2313ef885e01a2b32b15083415cecf0f9192750bbfcf73021e6922f5b93d663de0a854eef092ba68f5a7fb0ecdc37dcce3262c988103b2702f73e0b89dc35df1ac366f77acf3f7cb1f6dff)
(pk 8 33 0x79b05d7c5d2cc225b2dd7f6331cc1661235ea494ca358ac4b5a85556c74d02760bbcff0c8174137335a8ceeeb235344b14e6ec124af325e34d42ab31e7fb32259494629ddb0862ab33fb0d8373bf376081612c94151dc6609880c56c712dd763f6a75ad2aa960b5c92a6acf5b9801291af8f7a472c46c767fa8dc625b1d569a33e72c4cbd62dcf8b064c716b8179a5b198a5346a304fb1ac4bbf4d758cd8e1a9b9cc0d5264693f57c6b6ebd5ab6d1eab24a049a758ab47b0535b138ee60a78f98df77f1fb125399378c66c712c5e7d86ac23ec5fe67dd38e69a3312c8c0bc06b731fc4ab11a8e3b24ab113b1c7371b47b2f49b731af2c0d81779dac2a38cd96495cea729ded004ddc84de63e8c0635b0a8e2584b9a6fd8fd8ac351185e1714e779bec23b2c4b4d12db)))))))
(br 178
(br 94
(br 110
(pk 9 38 0x57a87dc833a925117a8ac16a96b835bb5a8cd9657083ebfb2c9fe152dffb68f75a866b1f93dbb24a3f8fb1cff198affb572a48827af6fd8d350a6a57a737dae72bdc238d34eb7350bad2fbd7ec928341cdc1bb33be667731987e8c02ffbbd66fdb7315b2d8e59f317ff62a33fdddc33c2fed9c2c52fa8e69dcdeac332eb1f0afdac789cab167b911a6eaffdcc785ccf54670dc37affb09c07d7518340de6fde8f4d5c4b5bbb1cf5f33905bb435f7cea3327f581cee72dcda3de6dd24aaaab339fc2a53bb649d62787c6bbafee5f6b6d1e72c7ea38ac5d96aa9a9dc12fefddb9a8d8e92ba4903b7368f3fb7492bcc29746eb4be67fb553b42a2f19d9fb3d24a754d416dcc563372854eeaaf33ef8f3962065ead5b4b6a3fbaac9e5d6e60bc7ce4f5154d07ec4e3cff651ed6670f513b7c2e6edd8740d179d56b7399dda67e5eefa855c576e724fb27e5086854ae9251baf9937ac0855bf4dfb6b9c68dce5d65b1c9b6217f19d615339cef375ef8dcebe50ebd5554e35)
(br 194
(pk 7 33 0xdf0757b3dc853548e72f9bda5d279061ba2641967135e63293bd67e72f108d395eae7b99b9c9baea329603d883f4bd6f505cad546e762eb3aaf523b9c0828ea1df0681527e736188d56ec726d5c710b7a419266573add4235cd5ae6fd3837bd9a1d89c3bd62b68f55a8d542f7680e9b2bb900b9ced15)
(pk 9 37 0xd7a70cfd834353ec2c2f65954969aad097362bddaa3ad7260ed9b6eda3c2ab56b98aaa6f99f7c6c70ef36d763a6f2ac4e72b91d56cfc3a6fe13a8d7a019fbbd5293fdf1da55559e8dfbd63fa834bf3b5546235839ebc67eba9d05424b13f188be394c64713fccf31ab479ca57f59377c066cf3a3159b937b982bb13ac5e58988ea50c38ff31ed3f071fe63196ca08b1ebdccee0bc45460e6bd289bf30151a5555ca9c57bcf3d5a957414990e84e7f94a6e04f4a11a3d7062de3e51b3f90947eb2fddca55699fbe2864fd7a0737d7379aa5d33ea0151c7f9bb984f0beb5df189dd54aa0431725d0fd39bbe5fbf71706e48fdf11309e867132fe8eb74e98f4d4fd138d6a13deb413a4a0dfb3d855367fa50d40e932c4ac0cf5ac49f855f62f2c6acfbe31f6f7a5f33ec0b53a8e9b7e5d391aced0ab8d57460a3dfed36667dac4a5bfe726f730642d60eb710f7fddbb3927eb568f588d67f6b9dae30ab9de6aa337df294e2beecdde786af32e81c2f4989322ce260d0daaf7d6a9d09e6c2a0bf38078c6faa63c01f737fadc6a34eadc27a38ea6b1f75eb77f15fee54a8cb7eba74d9989b57f5852d602b727ed1e96d527b6b8546b73b8df7624dee6628d71)))
(br 108
(pk 7 31 0x7ba349a1d75f9feee31a6cb0d4e504fbb76145b5e4c1a51d4a1ab3b9c01a5aa37d535e0d0b00d881ba45cd311f8ce88fd5414c78a18d64fa6adf27e46ab557420693635f90eacf6bc351d074ea58cdd7133508f3db1cf771ea478d3509ee0eb5c4cae153ac6a0385b4fcebbee37c989903771e319433505fa08fb03a9dce2ee3d235acf3f2bcec25ff701df9229)
(br 119
(pk 5 19 0xb81c2dcbeef35285417cd0b75e3b159d7f2db5571068475086ae3)
(br 90
(pk 5 19 0x3f86fd8749f5bbad569d37c5e6fae6e3020b57829f666dcde629)
(br 92
(pk 6 23 0x1be3f83c17b95f77ecb2c79427ddce7bd1ef9bb519fc042cf74f81edbaae33513555a0e917447e6f4d455c4ebd3af36e633013a4acc2db4efbcd11fba0a6a1d3aebdc7dd4e9dbd)
(br 174
(pk 7 26 0x67dfacaf7b8dc3add24a0d01e2eab22652f81d176fa78fe6218b6d7e05ce3437206db844cfd7afb93da3d2f804ce261d5aa6427ae95b844d3f13f50dba3927a5b0684edd2e3df403e273b9f99f99827e3f6150c7e0f27957b6ddfb05dfc67e7638cc2a5725ba1082931badc639faf5248daa36c52a571fb09f8c4eb4fdad0492ad61a98f6657aaf0ab8d54169335)
(br 147
(pk 6 28 0xbac45cead2e77ab8fdadc2f26f582ede1d5fc2742d7d05557cacc09353e0b038246b9fbcd4a05ea8a6f4560f49)
(br 120
(pk 6 23 0xeb63aa5e6076edd3296d0b5f21d1a09d7dd260a6751cb113faf4d2c6a41ef622fbff20b8d4c7a6b6eb3728d69229)
(br 96
(pk 7 24 0xc73781d52951d409ceff3a37550793b9f8a5e63afedc6a3aad8e019a5292d2600f59639e9323bbfafd2a2413ce02cc6a99e229a16d3a154995f84aab8de6293705e56df7aa4c6f9f9f5f2a92b811e6cbcc7fb78c4cfdfc22658959f6ba1571b9f945a6dcfdc3c5c7e8172681c4f3f3395c08f376d9390b652ee695667dccfd533aaa1b79c9)
(pk 9 31 0x7d8baa9756a1130a8ee903a6bd52d8059e67a6844175ac0b45846747337ec674d07d2156054235addfa07089a77ecc61a17ff7556429575f180e9facdf2e708b91e010b0ea2e0bb10cff701e995a082f0b456e73fa23f3a93f09c36de7d0b60c4327ad8be5a4e5561551d262b09170d1e05aed20739177ccd07b8acdcaeb05c721171a6dd3bf78f4ba3d988a19f750c11fe4f9a127e1885eb791e0898a67567aa127e932073a60ba4cee0b2c87ce4ff1baa9740fca0093f310bd6b1382e008bad60705d08f312fe684e25be9621ee2395f6cfdc068bbc7a626523d50da5026450c0e1b27edfbe268bc05c3317f5ef9d5d32f54afbaadc4e41e15738d69d18d5648921757279643e770109c256b2c5d6c70109e68ae2f15f3c667583b8fb8164902529573aab4efa5b14bb30aa746a0bdf604e22b59c80ac4a4b8f7a8f6350ebe4fab76e3c67fd9f435107dd2ae7550a93f71cd73f6e6f3))))))))))
(br 184
(br 100
(br 99
(pk 2 1 0x627f)
(br 117
(pk 6 32 0x18fd6c7e571482b74febf3b906d759889edbb693945e3484d9e22cded70a1bda5b3694ca69cdeefe495052f93c9f6ec36dd2b8c566f97581095383dc4f215)
(pk 9 37 0x6f86ebba5527cacf3957638094109fdce51931d3b669a93e017f05e9d330a817dfcd3697ee52b559144b7280d23a74da9a86c2a5759b3dbb7599f9c25ace9cf5498ad6a19490385547a30adda0ae4896030eb752ac753a4ce416cb72a8d238cce66ba9cdc02b173a473b9ec66d74b6073b567c46f8120ccab3558547373805cae448499c708522feb01a8c256a02ca4244b49a8ce668e648df9e04e16e2c5889cbd456b7023d9e1b0918d98df23a9d2bee3b3c9b556153b47373ffc309bc25354980f94e44b0171f75185556e7f902ea7a3b76c21e2b94703da32959f12cb76ae04ca2f25e14bc947962b8189612d47e52cc1c3e2993c80bb97f260a3b094a82413bec5b93de470081caca30f02fcb4e399af35f209e71fd14064fab04f8fe5693fc9943795a7a8ec27c87b5c5207e52ac6f4e9562e24ca0fe714b14c83bb97e4f571fc73bfdfe2ce75fdb813f24ff11aedf03d9bcab195c152732b16b7eb26bdc5e036226a29bcfefd59a75276eb975bba593e25ac7dd238ed97be47ba6d8accac14377fe5266a328e05ce162e602b726adec52383db48c0139e9)))
(br 94
(pk 8 30 0x313da2993e6d3bf5aa9dbca3be35ba9531b350c52506f9c29d28edd70c6a4eb92728383bef9cb1d3457ee9a9b40615739ca536205d38a926d8add7a6d73f2b1aa52302c5622d4e49b1139622bab1b4eb2b98a6c0815eb018cdcaaa9b6352daa4eea70396e47c41480d23d88526e730df926d61e23df58c4cef75a64f6781dae151995d354a39863caa914d2a1bf32c5698052be61518896e772b1cce337994d9e7985307fd67a0d115ac23cbcb1d73689bf791c97f459266a198e98fc7c14e47768623322c2984c1d020b204a641fc932f073687ca5b3d23bd852331573f583bb89b5238cfccca292791896672b24a2bad6b524a22cf642d022b8db74274b66d0b01606a9627698fce1512c97fcd546734c291d363365a6a4ce62f)
(br 110
(pk 0 0 0x0)
(br 90
(pk 6 29 0x56246be4e54f9cb76cb00e4cce0b39e9555463719b6c623fea8736dd05ac55405f2954959a8f137e663247df0b9fd42e829321380709b527)
(br 76
(pk 6 25 0x7ffcfb8af3aa33b4a32373aaa69e4a3c2aab2b8756a10855cf8492460d815a09b278f41dc2bf7393e9a8e9fc9733e4474b6dd18c273cacedc23a7046178d03ce6023dbde8c6da9b)
(pk 9 37 0xe3363feb9918416f49739fc1798df202087a8d8e671ba6c0c2c0be474f85ce6c560f1b84b492f39768529fd9e120620d885e06c75f97355add2d9ff76be49f3f81040c2cffd88d95c79e6699a4c6b36e3d50c42932e821360651e2f2adcba0a4cac58f0ff3675892698d6692ab1b8cd4b3a7111c6f03f1a8d04936b9bc936b76d03d353a179cb6eaa9c1db262e651e460b08215234239a5e78d58addbcd33a48eda041dc066cdaa37585e105ae0b5bb1dbc9f26d9cfeb1198dc1e7316e0f39768e6db7585eb138918f24f4c698cd214662e6e33a9b7b8a1b74c69ba0a4cbcef423634e416eb728e646a8eab1b83ff10211dff11b9d8e932dd31a0865b4379a34d36f71989c063e62f6da9407dd242ac69b42749955a6be4730ddfd4eaa3cc0af5d0526427078cce48cf701538752641e161cc6d6279c23966c9f3cc5eddaa82f2305ac4209fd8e2dc2c042f75ac4aab988d36da790dc4e9da139c00cceb76f17a8daea526f6c9be74d093cdc9fa45f5a85252aaaa77c82f5184a47230e9731bf1a48e16b1069c8e7994d8445a4a543ad44db8f143741499083978da5613aac6e0f0dc31f712cfe011385ebf558ad265d052631a74f2f361bd17))))))
(br 164
(pk 0 0 0x0)
(br 180
(pk 7 27 0x4188e6b9934310c5f74a9a268c60b569fbbd42de746fe3701fd82f79aac07ed3325cdecf7b72d391c569b3c95c369a05244dfb3b5c805e7fd86d2405dcba149cc15cd3887f9b7e370a8960b234a4e4cf3138d6982db63bf149a02630c5cefb01617fda5f2036f03a0d3ec1a25d7ce56b4b609d3f2bf420be4974fba703c53aee82fe3)
(br 100
(br 196
(br 151
(pk 6 24 0x6082783b69aa4786d140691cc13111862aec2290216d2a22037dfac1b922ba6b1c665d1cdd62358f3982cf4365d6ba4b4590639bad969387749dd9e07)
(br 186
(pk 6 29 0x1fadda7f731e84a5f72b1ad6e73f93e611f0e7dc9fddb2cf601d7710c425da06a6911caefd906cf3b983d61b3ece692b3)
(br 158
(pk 7 27 0x1bb3128c7d964df51c9495cfdd73ddfca74f934dc442441ed9752a3bfb007f3622bb9c6ce7926d8c493f2a31df58e49b54561b09768e6539cff622d2a4f9b57e7f7a889187debb30156b994ae9b4674318a5f7e8a54c9b7d2caa3e08eda299502654701adcec1f91e3f8914b230c5b723b9fecab1b758da735981031518127db6e765bafedca7686caeb300a474afbf1)
(pk 9 33 0x6b8fff63363b94e5d6579f4240453f2d995d2406e2c26ff73ace67b808ae2854376b8862b1984aacb2b53933daec5a4d4763828ad6a330955dfb9c4622b30abac7336a495e8c1fa0216b3f7499f6269c51d3b90263ae2151db2f4a95fd4fb51b976ed6ee96bf33a5f28f5cf752d9622333b5242a39b9dc46eb3090f3ec73db3947bfe823b3e8db6e727ad4176793f40992424f4d4c4c9e450c26518abafec45ff54359974ae926f3103de78dba3152e9dae72966ad8faa1ad4a3ab13ff41db596b6e05a8ead63f9bf67dbf8f266e559d381fa72311492bb1c066faa10611d1d39dc7baa7d9ccba57679dad7739737fd2a923b37b741d627a9f67db903da32c897f388d3b8816fe57045faf532b6c2a5d73fde7b1c020601ab345bb856ed00891ca0b39f7b103c2e7b6936b834146612723732f288aadce7680a9c3b352426c5277b432ad25ecb6ec0ea38283c04ddc1e7ff7019ca1a5581362abe512cde2b055692f1cba2dfc79af51e6acc12cf73ab8ccf7fb3ee9c4ff1493458582e3a0267b8b9e8c0354f72246049dcca077105c8ec4ba1d3b54eb311490aa8dce02fbebf90730b1b))))
(pk 8 36 0x1f734156e48327cf6d75f9132369b85bfb3bb3c37ba059149d39ea4660dad9eb880ddd6962d9e768907723dd7aba9eb24c1db0463faffd5a43fc4bf6717f4feeaf0a67422f73136ed6030c54ee26e6d93a4fefc06b589115b6472873d054feaa2867d6ba4e234575229d9ab723d9ff616d2411349b30dee874080b5d6e3363bfec13db969c44ba593ba485b67a6ad64f1da5436158588d9e9d41e7373b8c49c91f4b9d3ab36be09e4067757dff2eb8d159ec239abc03245e010091e5e04d250b41b7fc16fb20c764fb8dae5d750826d06c3535b106c1dd6f9))
(br 170
(pk 0 0 0x0)
(br 82
(pk 7 45 0x6e63ac46e3bed169a8e6b50ab160d1127b5d357af574ca16a478269d15b8cea5367a1d7fc16dd6d84ac40223fa87ce5ce77409933a95ab69ab47b1367ab5b7d239d46cc4c8f5286b98a67931ee235c56e891c6c2648e1aa10ba7552db0901bfe10427368ec4645adc169)
(br 186
(pk 2 1 0x161)
(br 190
(pk 7 36 0x2bc09352afd5a93cf65aeba4754888bc2a0d2b92a3e330526d500f3b8c4b1b9ce0a94608126f39cabc71c1f72474d3705d89373e2bfe0782f14787e0a8c240c035e80d999ee7768eda7373070046291c669a2ff31cb4f84023cdb99b94c826259edc6a963a6c06a33381d8272e50bdcec2338a73)
(br 157
(pk 5 13 0x52920b04c9a7beb73a979c156a1f3949a848d23c1ac2035ea47)
(pk 9 41 0x1ae16e520d6eb50a952eff6f33c96402f3feca596490b2ceef372bf4e63942fac4b49d3b1c7dbb7886729e73ad74f3921cc161439959ca66247fb758ccc4e420baa1ffec7efdbb8c56312c1ac4d698a6e25d4975fb805f682d7e93c56590aad5ce39a55545e011e673924f5283d9b16b5ab74f6773cd3834771573a132eb2e8ad25363e679ed5c494da549eaa0fc56e716c73070ed68b3efdc95fd2bac65e95e4d2392a5649023ac53f7715286a9fcc167ddac9e463ce9c884607cdfed523363a940f5601d239edce39cda946e920bfedc40c2842c5d842a293688b0ddfa0b6eeb4d8bfb2b9a2facb1eb9ae73297752608ddca607f2a9276aac04f7071173cd123ddd4602cf798edfa5abcd9406ab114a9da0b1cdc89e02cddeea55aaade6679e7eeab9a79f119fd869b68013771529cd38a9e6ed110f817aee52b8a5bb82efdd38cceebf63a6cae62dd4a8a6030bc11ebfea72b89ae0b4544cf6dacf6c8e25e1f94e1aeb7392753cd018cc2a2279fb03e9bf6d77582691ea9518adcaba49daf699cb363fbb52a299d6733dd5a2f0c649f6af823dce445a6f5b5c737da4e0b1b8b41c23c08356e0ed68af73))))))))))))))
(br 151
(br 121
(br 154
(br 120
(pk 7 21 0x3dade7d0acf865f67d9f74733b1c2ae7df548d3ea7727c3db60a9595ef79d7fc1d4ea5b65ef55486ccc6b0f7185c2a4f99fd634128f13d3286dab6020b84577d9f6d63bb9d9f1a8cf8d46b7dd13bd9fe22ba2a75ff04e8a35016dbd5c6f20d)
(br 169
(pk 9 32 0x43a5b044dd42baf356c4e6e3ded238226da579fd54f2a172e3ce7e190870e36868ff6b32f96d2132f328ab0e1af71ecad15133bae61edee35e7e9bf504f432e357a4baa6db57ea365aa9fcee92174c84d6cfd273d9f7b6054699ffb99f823c27add3234c78d6cf4cf5b4349320d6ad8d64fa8e9b3a8efee271f72d9b29a9210e84e46829b49fb75669342050ae134bccab3299235277cd1ef51b028d96f91ade0db58373a2ab6542cfc2742d87147ed36f883f7aa48d2f8c877f28f3db3f28d23cc84cffdcee0aa205dfc3a514df24fedc4927ff54e8b9d98ec6b02fbf2385cd23d7a6429d27e468acf671f7247fb09dd47dfa9d65b38bec9f4951db34b71e108749fb3d5ac847b1334a35d05ab6b30684187ef19fdac0fc8fba0fc27efbd8b39795ee51546b5374f6367726cac1771e337f6c089d58751cf94446b3d3b9d5ea3d9dc3826dd11ba5b6b51bf885528f470e9d5fe97bb13395a9df09e457af051fb0eb54d99c9fabe1385cfa7905cfb7f73)
(br 99
(pk 8 26 0x33c67e8dce882f3c57ef0790fb697cb32642cc991a87c14b573d82b7ba32679c51b592679dbb4f437f7fd9c673daebe02ba36b1655ded9e723f8f9bf3edda251e32ea5471e57717790eb27dd19dfea92b333d442cfb71a887abe77a88f8e5452765a2a5f7e8ae1f363d87dc53634c8d3cad68a87cf83eb32cda42f440eef4dabf7321d479cc7e66708b9c51d99829ac6938e7d529d572cb6ca384c3c623629e41f071fc0f9f80f5f4915c07c3b98cf46f795f66360a81d42219ca6d47729cea11b53d1d78d523b490d4570d42dea0ab9ecc1733eff7315dc611354372855271f8e40e8adf7bb6c9edcca7a13079a1a5f0d5d0c3e1a02d5dce59bdf79de71e3f3bc559f57c3ff60679f0a86c7d52db7aa9ea486a3b59837742b6da4dee152f)
(br 85
(br 190
(pk 6 12 0x1fd1ac23bee62373ea13c8af32af4e8d6a148f15c60e7b6112d5293ad6be67f3f01646b8abb73ff80b7d1ad23b88cd9fbfe19b349)
(pk 9 28 0x67fdeb5891fbcf24fb8acf8d3a7fe1cef8add02c7ccbd239c7a50eb349e8a4a47678cdbe1a7963a2865ff49039c927669d288db6687037bc66dfcfc0736a4e2610f5835c559a4db60f05b1cce03a8f7ee603acd44136ebd5246a33fe3af944fe359d5c73e01d2f1ac1eee719c69796b661f1df75c53a4f92fafe6d140d1b7adb9bedea46b6cf2773fbe9d8ca6f1aebc7725e65c26933ecdbe1f457a805a653fbfe4f53d1c7ab6423f29954a2995f7d67184c65af036bedd0addce5cf9df6b2d725843552c1d9f6957a4d8ec267b96fbd40b1a9238f9fee233492792f13fec5da7ab32b81985b3ee332abc9e02d63a4dc4837ba8bb923866979fdcaa31fe89ac359966c1733372a8cda3b25166f423f4dabd26db06497b1fddc4b3498ce1cffeb167d6c28aaf242070a7c69530ee60383553de4ebdfecef02ddd859e1aef88d45579e4db9f0cdb9a6d0e6b3bc745b37445eb0715b3e18bc2610bf71adc4da91c5615a517440fd9fe32b90e19e7a4763b2f53d6db8c4a2c5d740cfd828bef4bcdb67ee291c666f95bbdfce51597e17376b7b))
(pk 9 29 0x96070a9b74550d4f4b3939b21dccf0a476f99fffa48b35485fad3aaf0386d363d959b59f0cd36e413d49c4b394994c9ec6c0e9983a1f8cb9a4e6d12c2ea971b958e7d716f81fad5e8a764e85c9f33a6e896675d7ee63943e132f510f0077be37593fb6f216693638adedc59f95d242084e6d6dbd5c60f33f077948edf0d2ccf22b0781abdabe954920d660d05a9ea6a938efbeeb2b83f3fa130e902db9f783619b1fd983cae6d12151f3f61308d4afc5e70660ff60cc4bcfc91dc542fedd49cb30bb946610b7599f733f8727c0645df415059591a92dd27c66870258ca477f36ba5866f293f411cef3c46b8a1fe47197190a195ef4416696eb0bb89b46bc73fe077582c1acca9e9736973b47833b9aa4328cb6a4e31a84eb3a3ba1cf2654ea8c360b7382e10fbde0cd98dae487dd30ee66e614cae72ce84771aa89d9859f879273bf73696f87723b9d9f3683c560a170da85b22b9dd4f5eafb72137a4eebaf1f)))))
(br 119
(br 122
(pk 6 20 0xf61b08eff9fc6b06a84326d7bb799f678351b53daade73b8c2b3267db46679d78260d1d8c723a4e92796e6b3)
(br 112
(pk 8 23 0x1a453d3d4516ce1932ddaf69327d4719dfc35bfc935084263d9f69665ff608d7238f6330f24d171c791ae4e48ec16f1e7899ec17787435a85a492a9ef19c76b06b9f491e79c0d1ad1a1ef8d9f6f036886b0d7b9c525f397e715f3e190adea16a7a505c435d122e641ac9c49c2ca87c6e7282a277266a9c40b77078cfdc49ef3b7fd74196f48f3bdf4ee225737dc8df4f5b98a16748e0f3b95d554f5ff1988925cba943ce07ab9a882b79f17e91dce5919f5a8a9e9f566353bc3567db99738a49a9e83c8b23fbf99a4b59965fc999f44d6e5ea8761d86bcf0d727551728b1c9fcf6ca1ad2641a92f56fb7309cfa6509856c630ea32aa49d9f6e6d26b37605df98caafece379473ba9e85f8bee06450cfede069ad2646309f881)
(br 78
(pk 6 29 0x33c6db986450526aa8bacdff367c2f1542029306b74c2083327ac7b88d30846b6b69d0d4ea6d07a4e6f)
(br 107
(pk 5 18 0x768d61924a3b4e8d36eb7305983be1ab3e53d7f836dd9779dee3e9f9f5c51da27)
(pk 9 34 0x19f1ec2e282c7864ca2dbe292f150dbc97a4c356b7c4273e9e62ffac1621337efda106c8833d2c7fbac09adb7833272825900994373a49d7c515f7e2f93e4bc8bbb19f776ecde93d1cafc7117ac1a1ab07881b6082e28368da7bee550082ff59da653794c8261505b8ccfc124a79835e57558a143cfaceba15124ae22b608eeeb0b28b8e7c1955b24d5e7feedce63e292f33a7555fdff1140864d649927adc4eadd7b49786a761d6148d60c56586a455d7fca17b25e24a6b67a45dd3064e7d716b6751db68af0d535143eb2e674103d5acca772825cfbc64ae2b1da932e673962e46c511665ffc367ce9e926104b9b327d1dd080f5f1ad2a3af2c74ef1522ee88a17541579bbd253bf9c4690b7bc6cef22835ec8d1adc4136784136925e30343506be7a4023e8e57b12ff30c8b86dff5783546c9942fe318473682e3ff5bdc441fb5b3ba47ac60b0530a9fc07cd6b32ae834da3dec9282e22dad88a132dc78e998f74bf3e827b9babab1d7c3625b028d8a03a4c7be31d00b8c8be6147ff119ffa24f3c368ae964f7b058374435b6888dea383f710131e6d65f1bdb541b3df3e7d660677d5f83239543655af0f)))))
(br 169
(br 109
(pk 7 26 0x91f8fee275c55f85b7df6d132ee131e9476d660fcc7eae0b9ecfd8a6f25e9da12292f6da4d7f0993668ce3238de17bd57909948fc71e5d67e469c70d536d3e28deab596b478acda26db27c2fd2cdb514b994c2570a21ebec124a8720d25b9d085f614e92ef557af55db60fc9f7153d7433da8d8b7677)
(br 99
(pk 9 36 0x2864b7427184d9e91e1f0b7f657cfde79f06bd56667e3667f4525ba3f836a3238d43f8d58f3cf329386f05c1bb659cfc352bb32157993f49cc79b2b3490df7835bfa34197912f71c54e8fe7637d78fdcf9b41349927df60d1ac96fbd24f29d57a2f105c831a6a136474d9908e46971e2cbf98f658eedc1e4eaf60da5dede2a167e17235239c6895e91c6dcfdfcace27f6e63b7de11c65053a1f1920d7e0b72e7fabd15263b4bec583f612b8538de87ff13f83d38d2f05b1f95c6b617d8be33ffb247cfa2864fe1a83aa4cd6c234d154323a4ca132ae67cffe248e97addea93d1c65b04ca2dd7885f05a899f378a1bf9c6dc11f3f1fca3a5eb320dc6fb0a9d87f1db42979735ad44168d02cba2e87b14d21d6ebd49f8b9a4a468555f4934e0acc49629ded39f22e7e0e9d5e43a86b0789ac6f0ee187)
(pk 8 34 0x125ecdee328e099f8b8f38fccfdb4194695857f13695b399fa842edd8be5d6130974f31b67e3be09c455241fabccf471ac71a3fd8cb9fdb58b734987c767de0a4bacb27724ab379b9ced0af89452e15b38cffed664bafd245649b7d1c6db7e121de55e229deb3cfcac8b238d8cfcadf63b6475d2c43ee72cb73758ed66cb57b04f276b0a2befe9bf99f9fc97d2506e8b730d5661575858a7b23b0923bf90f42db514f848fc66d6eb7e28261af0523cea924f86a6cb6c16b30ab0851274d5a73f49b2dbaa145097cfa8ee753d5982c6a0c85369c75edcc7ff322a34cf3a1d67b617ab39ff463fb06472ad8f6c8f26451b33e618a91f3f1632667bf2c56b25e2e67e9733fa251f8cda2377651f1578ea35b4853653aae4560b7c35517d9edb6efbd)))
(br 194
(pk 7 33 0x79f9896e23304d8ebd37f1f8f6afd60d7ac53a8f79f986dceb1f288c6bd50c8fc4bfd672bf8758996071d228c65adeadc29e74f41aee96e97599250646d547b19a4cfea95aceedcc92a1dff3a84ed2f559e0fb8ecf2e7)
(br 182
(pk 5 17 0xf21133be1c6aeb3df7ce5a4dae70fbcc1ac8e4f90fb9abd82e3)
(br 109
(pk 9 26 0xbd7d81fbd2624be6e96db67eb1e5f7bdad61d05ad4c7bd7da1d6ecfc6863e09f587b0bf52d6652202d254eaf5a52dbffba12503b4badbbf74f4bd3ce9ebb8eff3dccef7277b73550fa9ebae8866afbfea7a721979b08d954f60d1bdd56e91d2a46a4eaf5ea88df725550aba4722dead4c7a2e27f24a366f89ca3a42f8249a9e80fd7621d622fb3be647b9d5fe5a4d23abc91c4bd476ece57749c563923edb8916bc974ef981951dff5179b89ed3210be7567f463e25e45e2c7064cc2f5493550cd6a7b758fb733fe928e83f62039bc4efdc5393bb6d552645c738d17fef73e28eae7b35162838f447be2659bc48ea59654547e6fe5ba476c9cae309912ecfea188ade91ccbcbd557aa94d4976f9250982e21009bbaba89ee4c2bb7b9444cab709c164957ac7ffd10595dd2cb2b58899554f37b5b84e247a3a52a7d24a1bc267af5d6660ca6abd3bbffea611d15d26b5889957a96d275bb3f6386493518471dc6892561b53a1b9446c4ff86dc955e74f467eb525c53194ab74ae0f8eb8bfe3ce2b3f63b6c976f32f79868de2149906511b12faa3cfad4550cd90bbfe733a4ede9beffbb915ffc251a7a0e35)
(pk 7 25 0x33e97123d17fcf19439594b0eb1622a3b94665ad5ca3cf265ff37ea431cae4c838167fef114a5c99f32d6cfa5b548afe60d8383b8b07d3dcf9458cf1b51e2510ded96b9312fbd99c570b74b7b44b595b31eb740ec59da4f73b6d2f53d39)))))))
(br 131
(br 103
(pk 6 32 0x26de77ea325ee96afb5d85ad87c662252ccab595f6641fb8e64dde93676b1eb034fb238f38a5249465f5b917af3e3c667e6b04566755)
(br 115
(pk 8 30 0x123abc3561bf4b21f391b328c88cdbcb778161fdccbf6da74a081d9cbf6dc47af419156eeff83ff75a81c66cfdd2cb2151187f3e4d4f197ee67d702cef1f3292f490393c1afe3bbc8a3b7c44b4981918637b7442aaf9ed2619d44f7877a67cca91d2542dcdee4633b9197eebd6fe09fec433f862957a4aa41a957a9254ea2a4d36653bb73a21527b043e0b398149192667515597331ea991d23c299d4919bbb5ddee2cb3caf55edcc9e39f98a311e58e7e9a2948eaf457174b4eac659279dd37c61172c49e58d48c9aa341a94886ffa4719b6dd2c3a750cb7c36494ce599e59efd339346d96337f06ddc1b223ecf8c799b093d11ade8cb19a84361933c5f31e5867f3b86ec4cbd20de0d3d)
(br 120
(pk 0 0 0x0)
(br 108
(pk 7 29 0x450feb1df8353dab97447cc836e99534929c86dad9e6450d92b5a6f51cf9e7d6118399fef39773ac2d66c127c5eb4ad6f7fc0edd942fe7dd58364f4ade964db12e79f19fadeb04c6f1d05cde1dcc95a63618361ac2cfd66c1dbf71cc3eaa29)
(br 91
(pk 7 28 0xcf91511ff60d7cd8ed6cbfdd89645af1dd24353b4cba692f7f1db08ee067bf4b1ccf27d3aad714b8d964f19a9e888fab9fb2cebf652c6bbbe23f4a9e99cfec2dd57c36b31cd82dcc92bcceecfa4a6c35db33fe2b1)
(br 109
(pk 9 28 0x609473e0b57d66077733e4688f33fd6197fd57c83710be9374b7fc36495bb396b67f11cb1d6f6f524a419ca4d3a0d6581d455c037ef49d5369ab167c2b45fef7c3df5c90b167c5e8ee649494171a81d5f2b4e709dea2dcd524943503be835613ea23db9bbc6d6637b7f076c7263fcf81d23f4bedd0db041e92f59925496e61a99ea86ee84decca7445c58edb9b5799fe962bd6bbca14e80c3f391dd5ecfa4e53257a26db39146c8bb9aab5df6c3e601bd79fbed82521f166f377ac63dcbe67eb53603c478a58c81a22b58be4478f8f65759ac79e77acd47454eb325765eb7ea5492afc7b6da47ee9652c8375b76030c835571947c07f35697457cfd133ece3383f6595eab04aa569fc53082cbd55ff67e01d54942fb3d14d9fbfe9515c7f3e55753be23c1feb5154e792a4622e7fea07f3eeb778383eaba4add72aab5c9d61fb04ad1173f9fe7f628e7c93e0bcd2511ed6cfeef6e6d71ba3)
(pk 7 27 0xe42b45f4bd40e93a4b7fdb6bcb779a7d4fbdf1047b97ae65b901ce45b1962ea2631ccd25b93c479dc1ccfeaa35ad6ef074d3be7cef7529e8fec3eb2e6a2ef3b8c675b32cc6f6ce3290581b82b10cac26b66d7b7a93f44cb0d2ac98c67f24ecc33d714ac4b11b2c5c95cee9ae20b1a8cf3a8a19918663e03)))))))
(br 123
(br 117
(br 109
(pk 7 35 0x4386527a20a41a54c3965af3e0f74974455f10c5daa697ae79645977ba8b3be0cb0ab4039f4947f7d97443d733e7d90eb205ae9b2edabfe017251a926facaa2907097e7d0fe619fe7e892eeb618a5ae35223dde20c0b3ce5bb556b92579c9223dd76667de6361be1ce7045bf5b0ab5f6f3330fe4bb762199444e419adfbab)
(br 112
(pk 8 30 0x25b092632b3cf6bbbcced25d49599a623c88fc2fe3ec0a898cc780b9e2f80fca0b7d9f5437fce63519fa4c0bfe2585f056c65846359948052645402932b37793cbbc60ac099d066199c521bf0ccef2eb0ab8df6c2fa6f63dbecde17f970e3eac1955e5832bf73854e5c663c4b05223f0aac354bc7d338a4437fcde4690617c142ac325e9f2ad2587cc6b30cc249582cfb7d45e6e5cc7aac520f56b447b0d66042f833241f99c35223c1e92f1adfea832499ccfe6187e4fb2d84c3505be7df2e0aeb79aaf7635d7e730174b30c644bcac9f30d59872c6b7989ca2318133d9db76c3278860fc358872732816fc7f1ad863b6730cc7f5927ff8322f8cfcb82f89c677d9b)
(br 176
(pk 1 0 0x7f)
(br 119
(pk 3 2 0x1875a046b)
(br 79
(pk 6 30 0x1fe5962dd672dd02aadccba6186a486a218d6ff9253caa56617d96af8a4cfccc7f07609446c01fb1500a5dbb)
(br 165
(pk 6 24 0x398d26f8d4e6c7e0a330a93ce707717db5ce5c622b331f80bcbbc3371a8e5e7e7f1a92f9cff498349204a3964bb08549e67117db76e2332894b8d66efb5806b46b)
(br 154
(pk 8 29 0x6a733abd5de0761550af8d56cb278e3c251193f9f41adf55817d9c602b59ec442fb6a5e1a16d6b0cb47a6acbc45d14aa4e7d1ec13adcfa7939a4eb59069a8744588e157c4bffe3d40bfb8806cd247d1b188f7ef7c351864ac622b327bfee33d9bfc79ddf9f8458672677149ca113f7d997391ba56edccea4b635285f4c5eed560b9f1fc8327bd40ecb1eb9f81396e6ef09fd17e93d9e29a54b2e76b651cb5b9cb733a88b7f3e0386bec4b0fe67c088b9f3f0d49ecb71d50f2cfa55b9b2cfb068173addb59ce324f499f08ef4afdd5b762e719de0544ce7f616ece339b9c353b07be7d733)
(pk 9 38 0x125145b4ff6b617c6a4f2827221b7786a90dbfe67c1c2a51e2dcd66c1718378d436d6dcb8dfaf8627a932b18c954ce2edf1c607bd267d9ed511a867a1b5f6bfa4c36d0d5611e61f189e9e4b5e702221fc6a0d5b56ea1778a695a26f30c44dff30cfb7faf835e233056b73e358357239510d411e13ce3039f1ac66ba0d75c791b599be73839f81cc2ec177e7e10b323b6b6795b98f552346b0dafd26b37181cb1ec25e320f59667713f86c3a9cc6a0fd6a35994cfe88edce04520d3954bd44466d703acdb9a5cc309f08dcc92b05ce72d77ab7c760fd6ab36102ef038cc02350a67e05f3eefaa3b149bce5841435ab0080badc20a5b023584e73cfc66071159b73679c93ddf245b9b46a359e4d2c767568b0eb89bc9e51089e7d5667fedb992556bbdbab30d92e63cc60da35cfc3ac13c92e4f6e6ef7da855aab33b759649566fa1beef51096dfce63502ffbd42a9506bced72ac9113971e7eb36e727))))))))
(br 161
(br 109
(pk 9 31 0x2cb7569fe8af97b5f0d6a72a2ef2babe29613f92e16d89b3d4eb5c3af667cc61bd435ac271bddf0f6596e95d44e42737c7c56e288bdeccc9cb58ab3fc514a4a4b868ff34b2e2bdfe7e5fa6a495859780fd4ef693a80d9ff30068a32c7e4fa8e93b3f15ec624b86f50ff19bf5cad82b70993641dc2678731f966a9ea79abecfd9ea561c68fdd8f6b54d5bbcf47b17c6610c644fc4e10ff4952bbd7cfbc43f99252267e44cb3d3be1c746ff792e77d0a77748779b3f0764fa4fa7ae0ee2c05ef9a7cd2acf5648a939a554d949e1d52cfedc8a0e49bcd7bd679b750e418082e89e6e86494f35957dbe3aa2646f532c598b24aae3d859e6efd5b4a8052aafe905b01ab59eb7d2ac5e261257b1f1bd149701ee853a20caf5e6aa0e2752f13892b7d995eafd554489faef19865d6a2cb9fcf33da59920d7a22a94a9250fe092a67805d4cfe54fa318741fdf07d941d7991cf99f2996aff85b01b0d979cee83e95b5816fccf372b5aa8392a1a14f5c8b52f560a8919bef52f748ff1f0b6cc8e72f3bcbf21d5187de7d751675ccbfac136ea540fbd906c59657ecf42d36445ba96c59b5b2f10ce73e4ad7c39d3ff1a77744d21fa93acb272d7610788f)
(pk 7 25 0x9388f00aa893bfb3911fbb3e93560a2bfe2335b4956ddb79a5e784271ec3c67332a80a283c3288f1cd8413e9119bf0e1c3e51ad111ec266c3e275f304c537a8e3dff694997eadccbb747f4940e6d0ba741e6760b0c0c87195a4df495979a7cdad9b53a43d560816ec1f9564669319df27039492ebd))
(br 80
(pk 5 13 0x43a6dea4955a4baaa880dba1b26d7f14e37a0f)
(br 165
(pk 8 26 0x63d11efeff8a191b276ec46ad25c88f3319d73223c51633de85c8700acf274479dbbd7a46a7467361180a6c166f508e6469f4fe25b3ecfc76878a7102c543c9876208fe272f70c063fa6c2f8c81aad0172f33fad57d11f66cfa85ae722c6ae49d3a41a4d99274ea7fd9835c2f626d5d9d470265ecf3335b4477daccf7b07a22259bf667f80c351f11aa22bf7de8bd7be5c3fd45fccf02dd886a39df3633116b63232ccab58280f3dcb8656374b0358b7a6707002d23629274bd8449f330e3f896336b632cbccf7533c6a65ead614be11d0e7515b197710321ecfccad30c47877c9cc81db9abecbc7fcf874ccc4792f0d401cbbd51cb5918a332f325f14eac2ffa1da435447c9d9f99ee2a207267dc29447b0d6e4bc17cfac2cfd3a6f5694125d7a0761b38cc0613f39860333f296d)
(br 107
(pk 0 0 0x0)
(br 206
(pk 0 0 0x0)
(br 103
(pk 6 21 0x74b71f6f1f70a2d9e3ddfc56da269323426ae0f8ca5b1fc599b696f95c37e684c9da5bd99ae1db6acfb74c7a18ced5759f11fd1a0f47fd137ea132a641aa23d82ef4265faf30fc79e1157199c73)
(br 193
(pk 4 9 0x579fbf9170d6eaa675e80d11e9b)
(br 167
(pk 5 11 0x1e6f6f6113cf8f692acc29ef1eea1b5cad84069b)
(br 155
(pk 0 0 0x0)
(br 191
(pk 6 24 0x2accf5fc8f54174b119132a398f4f528682d58c3e52c3da83fa563b2fc3282d14d50a57ae42679d7b4294bb095c069b)
(br 169
(br 115
(pk 7 25 0x111e779fd9fb58d4847ed5b2e99f670374805a1b12f6538b2ecc925177324cd538fa925a23f87f8a4eebb56dbab3695e9c9f46d0f8238c50ce584be8c9914a39f0db7343f987b3b547899da2697c97994a2e3d0fcf3a38fe8d)
(pk 9 33 0x2bba5acc3ee72c9d5ded20cad8c5856efd47ac2b95b2991d3e20c840c85413fc0d5a9250f867a58ade27fb2ccafe38f509952cfa671c5d8ccfd64e47b3f452dd2c3ef50186c16935524a1059e3344fe016ac6447d9892bfcb243e09c8be5128fee3f31f865fa5ad4e554ff7eac7443f6898a594708c7ab2ce65eb4e3d2822967e9d6b6447a52d2f80d2725e7faf416d1351365265aca086c97a4c3e14594b63f689f4b58c7f3fd9df4c1a925690db3f05e118f6a96337c2655c2b82e77f982f9f7b3905cff44517b504f351e74b5325aebe5d60c50a0bde1accbf4b87fafcfa6f63f60c58714b67a132ab0319f8ae2928fe7203679b33e1933acd11ec1426537472890ecfc35065e79f28272df5992557decd26506ac84979749286c265a9fd5c190b33b44ccf80d0ec359cd857517fc7e5fa8526194b69b59d1ce2a3e130c7f176188f0ff0f8226dc59ef652c19fd1fe1c57495547f05f19a20ca8201b39b9e139b1c8fc32cf69d3aadd7a4baa80d455a17d5f3eab0c8aaf644c8581b661ff7ceb822bd1ca311ec28df7))
(pk 8 29 0x2b859fd840eb211120d36fa67f8c9367f2bb0b3f49e58aeba0d6a43fe5e1a92b302f915fcae031aacda3c8c3f838a64bc1aa9497a86cff0195d85661131f332cf4d87e06d684ad8d7499f33eae4bd260fdeab30be23e667cddf9b399f3383faa3fb3e075ebcc320ff881349432f038645b0da1c45fad203cf447ad66507eb3495483585ea496c61fd944307e7222f506bbc8b369320c0649ad24d519574aace43ab9ba464df9ee619f27f559b4925069a73f49c1)))))))))))))
(br 119
(br 109
(br 188
(pk 7 26 0x2cabea7b5ebf49aad3a033953d49f35adea5e91079dc79acabda4bacbce52a0f1bf6d9e2b55bd8ef11edd599254d20cffad69a41bd444cf549d52a72ffbbb3d57874eb88f3fea6415bacf995664611986cbcad35bad215d7b1f80c44cbeb19623dab744eb79853a2b324aef696e868eeeb3e9d5e6db25c07b999f1b)
(br 182
(pk 6 30 0x9082dbbe965cdde20dfe4f82aa6bd7e0f516e6db75877bb9fc9783ebf2e23cba2860300da89f9be8286061a5fce8474961a8497)
(br 158
(pk 6 20 0x21bbbd4274d4083616288dd4927469279519926e629250688c1166f4b6ecce7204928e8e4929ea0b67cddf07b6cea37e9)
(br 173
(pk 7 28 0x44ae0afdeee3de7d2ad210497bf490861a504cb7f223c6d6a9a9302cee6525e41a5535ba037e86d56c20f2dfe33927cfed92533e0d67b736df983f2ebba5511edd494d6954bd4ca97dd0d637e97eff06b733f92548ea12b0ffdb02798ff1599cee35a7a48ead447a680c3c7d3ccf37f58c83396ec53cc0deaaf56b734d2311648db020f46ba18ef8fd352754324db2671187)
(pk 9 31 0x7b3fb5b0a2d2f92e3fcd596799547558ac1f812fc2d964bdff2f4082d373e929d5ea741dcc351100882cb256c677e49cdfff25fab0cfbfcfa5ee21257f94b1902eb19ec049fa47cfc98061caf725ef5bb9d606b26f76a035576e6ef522ba23e48cb2d607ace4b5e7d25347592567817b196ee36a133f7a190cc7f4dad3fdfa950cee7de3bd23b3e042fb1c1a61c3b3f6c28e3dab9631b5ebb875879f0d406720d5aaa50e921e4d19f4db58a63558cca0d5c89fee806d477ffbd49b2403b990695548641a460364501811a80623d0ea125e688c00c506abd5ad3364bfe0d6a5d74f45a646035b520cb246a7a43123a1ddffeb18774521ba19756aa94d52a0d497ea4ad23f87e2cab8924192629e7d0eee0d2e83f01116b59a7ebfecfb921fd497c88ee2d46adf25c41bb93f7ff3e0bac675920d117b124866cbd497126ef9f1b21d261e012d5ec434d678357a9223b6dcc67f6dd0d9ea3a688f78f6b1a5b256d8b394926ae87de71e9dd9e1a85abda4c0c86c60aff67b6dff33a9e8ff77590feaea7aff9ddba67d56b3c3555b31e843c7fd62759957bbc367fc52bf9f1f5b275ee6ff92edb33f3)))))
(br 102
(pk 7 26 0x37c35bce386234ab7f8a55b394f42e1cf35d29ebe816730368966160f63aaaad2623082d2085ffa7a28675b782653d0826f3ccb63de7ca3a9eb64e325347d46c3986933990f146ad6d5a1b)
(br 115
(pk 9 40 0x7986a6d0b609874b9b88669e8044721d1a0ce7c91cc624b9957a4863170d8556f55b89733655f4f4ee498b8c64686e23c731bf2d3a06b8db99c86a2367c2a0738d14e9253f2e82cde28293c136a842e0d4368d1bfe6029d0d8352fa88e3d476386668f39360856dc6a26d7b433238e71463c3a74da9a6c85c7313832190d50fc582dd3a7ac7e57bfbda7698ff3ce288f3918d66f6a845f125e5cca57bb805c7a710c632e5d426555955fefc59f1286447b8c1c934bc199d234879a451751c8a7fc70c796ff9b5e46f57a4c84172e5ccba0b44784e93aacda9d0c9e5f4e70d9c82c230df9999575b2752e00a23f89d523f066ac6997416c15092f379f5a5adde855b19dd8fe140d4cfa23e895fe360acf89141cdaff8cc8d4d0b8d350e18f322a23dec1355a8e4bd674f421e09da6fbb9f4da7f4ea4c2e9fc0b0432d2730eff8cc7b0b0a8e6dcd9f03b38f66921a5bef)
(br 190
(pk 5 20 0x6fdbad44795d9949d7a3599d5f4959bbd3a498a7f02af6082ced)
(br 103
(pk 8 25 0x3cccf94c9ac1500f98895cdb0e9d779ff67dbd660188f1167658b567c084cb30b7186b79bfe73163f359b8c4514132860153257876b7a2f9889cb8d6637f78391a1cb3b2ccc6713fef4906b486acb4985404e5c6f37fc97236f7ad3497dc756aa33eda79ab53c6d1ac6fcf9c4a1b32938db352fbbd351beb49b11e4d37e198671e040c80541877193c1938f713dbde6d03807bf51e93e23c4f93ad33b0a0b76cfa683f29902dc7afd277d0da04fa013b6703539bcc5f1bd9f75de95a0d72381664027617c02dab3494bed8ef36a5f2bb3d69b16e5ce326dd9f46f1a9352e25d9c2faf4db93b2d3a77ab4766b028bad897afc769348fd0ed6c570b4e9660749c47a68e6ab557f)
(br 117
(pk 8 29 0x1ec33c5347350c944785f49d661ab9c1fa47a22cfb3d46a8e2ee1e61df8a1956fe509acab963ac041ab1ea20cc47be985f2879dc45059f2ac0bf94705e493c3670b9bc93ef304c68291f8a1a8596d9223d4201ab6e6ef6904d34c649c4719f9a35aac4e223de55663d271addeeb46873c70a0b3815b199306492bd4d65f88255b24e4ee31944e02756ac93d3d24de7bb3f9270a8d6f577acdc607a4bfcd5675d3dc72cf041cc6582dccc676111e056aeb51364fe55b3041a9cc64ed4f5cbb4b3e11c1ee263d9991c494ab13fa1469273b0ede4eeeb7fcffbaf1cc7c3006a1f111b961cd23b0c9f1db976fb2d276c820877040d3ba89ff1ab8dd67ff36f)
(pk 9 34 0xab7b3be23da56632e17ce3d27ded6c956ba6453ca4d2f93e430255f9be999f88eb48fc5dc79ff8c63c9d944fa726ab37a4705b04ca321dd0802767301ab0ca16fa28cb38f61a105b9835cfbbfacff0bed291c23b1c19f31d68e447bf87393553cc05bd577e49aa9fd14a180b4be532c5bda47e55b7b49f6977ad4e3e6a399a691a0d56665c2f9fd9d45cb956dec9f51cff08219c9944b98eea8ab1aaa1f98c786bab270cf7e631e4ab9346926ab91cab8e2e603865f88e24a5cde7143dd58d0523f2e611de6fa6fff11251fffe46b78666f81c10d6ffe91346b932e82c23a8523b0c8d51c6333b669e8320674f59c328a46b059fbf00c8e49b78e65d7d0789a2863416647635bcc672631a843291fa8e5d49ded2e6388ce4eac166f24f1c1e7d1cc4e0f6e2a3b38470822866c8658e8bd67413b3fd23aa83c273f923aab7aac8dcb)))))))
(br 107
(pk 8 30 0xf6350e6eb2fc2b8cd771838d33fc47ebaf4c7b32cf49b2d238a4ee5661e930dd6e4215718210a447a7dbe7db724a67f821f623cbd1a9254d0dfb9efb9b7453d659fdbe7788f67a4d6edd24bf61867fcfdddf6f7364632352656de8d691c970527f3e06a03bdddd7a97b731cca64a5bf56e73a7d6332835826f8e6c124afdfb3f82d5911e447de8efbde63c8eddedd23452e5d8b07ecf713f86acb61abb6574e88cce8745)
(br 103
(pk 9 37 0xf11ce67e7f0c132960d59bbc1b61589413761faad2736f189a4973e733920d557a50445ead3860d59bbd6b6326a781ecb1ad270ca7cd7920db63ce939f5963b20c1aef5993e4f1a855d2de60c31b1d61ccfd2f196b987341fb9761e30c34bc6526ad1ad9f0651a3183f1ba3567d85b4299190adb5e69cc7633f194b8debd6166477567d2f64e04c6f88e46a4ead3996830eef07e1ab7655de8494361d490d41fcdc326dfb0ad4fb47a0df9ff1b1f842bd25d267d1db2dce7fad57e9f027a80d1ea0d3983d278177a6f185f54ad74b7cd3ce7d1afbbdcc1b4dcfa48ec3500b76f6d9bfe0788f007651d8342a1ae180b3edf77accc325637fc6b79a4e447a7f582b6181038d6f3e215384e59f60a483f7fc88f07c3282aa369ac9f77acde6ce05f4d7b58fc9793e92e5d6e588cab511e10e18733b25d566d1ad273ebcf1f6c033a00f18a73bf88caef7)
(br 117
(br 109
(pk 9 28 0x33eff0cadcd44379f7774bc7247a7a72d6e69441cad92b319e367382cb6b814ab68b3c360701f2cfe67ed52413d3d5983293838ed717a779ad759145afc0458d8bbe8b741e91cee938b2a34f511edcd5f3d8a205ff57f3efe59a5ce467db98172118ce3d149f5274992e0f03b3af4a26f49d9f25d23b3f14e39581967cff44ff447b736b6bf010be9f0c7cf93e8767e7d25d24520de0a23c19dcc197fa24b123bfb0a1db9b5d5f06aa5258222295eb2ce40f5653d6e6c728e081d961ab3e17dcb83d560fea80f33e236dcac7fe3aa9564f454f4b2abdd95659087f4cff25c12d5565473e29612aaaf76559bf341307eff83d53d2c889ddae55a6e934deb92a8383b826161a4a19d840bfb3c5322f8b2aab51cadda6f497613d87923b3f6156a841ea4d5523d34d3d3b8cabacfcbfb032c791c01177f48f0bedcc2749d55bb19f4a9dcdec79addb3c36aad75165b73ad05ef47d81290a648eb4f587ccfb569fec7eb)
(br 115
(br 154
(pk 8 33 0xcfcb9d14d55f14cfe597fde43610b32b7719d5bf9f096d959bbdd2d424be19ce69296d66e206a73a9a2af9ecebce3bb3ec37261d51fdba60df1b88c6f6d3d01f74193b9520fcff472c7ae181c35d71c826bf0d06f731bfde5ad9f832eadf4930e6aad266706e911a3671f13e9e4c33fb3d6ed9811b545be4d67c9bbe733bc1c351ff0ca2ce0d5beef599fd371c67f458e41b5c39cd3eb0cb27b57d2a753971bbd67ce6ec6e471665102c7cbda3ddedcc7338b0f4bfe51013ce7e1cbf6ba9e9dcce286935583dff28b5c0526ab9a318def2e27dbd)
(br 108
(pk 6 28 0xcb14350a9ebfee5dbcc36f67e9a9539a9e9dc6d0718dbaa905e899fef0db2d66f305d9c1eab074a5fca11533f0e36e0b8d8e7d)
(br 104
(pk 8 22 0x6a0d4ef9f197b16ebd4cfd50ebbd66dcd82af86fa11639f1aacd453557c3a5d1b2a86f8c54d1cb06acfde945c61a8a50ecb339b42eef0d06a0e735697159b04b99d5dedcf9e4836e30e67b4d364badcc929d4f21b34b57f3e51c115fb571d89b9963c61a0d50fae2c4e6aa1386dc962cf99fa2e36bb05c6f73c5e8d69e84973e1a9c9947310d9fb1fb2c3cdb86a4bf9f6642e14c0b46924b9f6d06c92f18df963233f9edcd25c436c17f25f0dcd598398369ea7b6eb371b736643a41683745373e2991e820b3f09c0d73f4b7359973a10e6ded1eb411d65b08492db971ee82a864fd5f36524696dcfacc52ccee87be36656a9aa4b7325fb759a6f78ab9f67e1ab2ca184bd6e7f3078aa1b78a497d9d9f8f22765c381)
(pk 8 34 0x879f9ec97438360d467dfd978368abe1b25c3fabe73dd8cfd16d28c928e0e7e36b4d9bcc67e3f94d13784f0e391251fe1c45bdd59441d290d853dedcd8249566f331e7925ed43f544cb92f49b7cff1a834b1ef57cf2c159e7e50c74b51cfd9f799566f870ef10357b7ab7363f79b05276ed26566ef14a340bfe67c1c6d67cef09d66d2f56b622cfafe411ed59971494f5fe79cfccfd12ccb9b6b7320cb763caa6f87023a5d3dd729ea4e4b33e3994b06bd546fcee28b6b921fcc1b0f33f551cd62b7779ddcbaad82f3390becf83cdb27347b1e6892e5960873297fc0e0ccd4be0fc5443eed9f99f4b9343f3685f53d03f186d67c3a92f55ac360582ef53dbd3741ad1c7))))
(br 100
(br 154
(pk 9 31 0x73599644525def69e40e3697eddc9dc60d023d246de249f0aa19ca564ebf27adda89a85ba75a393980dd2ad615fb74cfa3b0efbf3d3093d1c4092f69f69e45d269cc1c590c8e7ce87ab2cfac2d409dce6af3ec316727023d23d3ca1dd6cfbda074f95a39d130cca77fda0c08b4392ca3d6730b93e0d4bee2cf27a9e9dc6a0da2ebf38c04e6411eeecc7ef35655fb4ef2201cfb3c0cd5b9490d5d6b35120d864fe581a36b3e0d5fc1f9412e9c864cfa5edf28f39cd569aa7a67c0edf7174b4908f5a9eaccfaf21dd2f61d69d69f037d71c6f92167f9c3ab733e20a5f508c61cd9f61023cffda4458649dbc6c03835a27301f5d5f7132c3474b39b8fd9740d4f99f38f9cba31b2c794f8d878d2f6c59749eb4c4367abe396d1d30be7f63bfe9500cd33e3df1839c6cf9118ee434cf80b8de524cf9f72fb8cf6795680a483e886c02a2ad06971e11327e923a0fdefa6bde779d9c7663a5cde729e81be7671ad5)
(pk 9 28 0xaaf56b93cfb952c995cea7a7730d356b3e92f9f0e7d679a2f539ddd4f4c3c4c1a721cf5c39b9ec4aa9f711aabe1ffb148e938d43aa7a7d06bbd5f1b03587c626e1d984d4e64fbd41a1756aab4e1875276face489f5614f77dcb5d627751c13bc93937bc654f5ce3ac47e77e906b7e7706bae0d52765a23f34b7b2c53e411ee7d0e1c7de2e7905fd52544d382104870d1d99f1aeac0aa68ca5cef29073291a99f559bd277f38ccf907be1ab69a5349f439e4e5de41f3817939e49714a6aafa132a86e5c1a157186d24733a7544d20c6ac134f786cfe3a7862af4b3ea8d99f61aac4736b64f15b0831bc64fe4bdce1b55d5dd983c40806c08d59687279cb1ea84ebf6b9dd62eb7184bf861a83daabf0554b0653e29867035f2a8d6832c55565ff569446c29744277df7a5403be77cf853c40d810eb5c276fe09976a3686acf99450c6358b08d644ef58bee6835b3cf))
(pk 9 35 0x1e584fb3ba119d7307a65c9e1dbf98f5b942f2011fe8444505cbcdbc74b32e322383a09e7dce005bc34fe79a21e40bbd6e125099dc91bf0956cfb9d2f93c6a2adfe9ebe9d530c8e5093e6f57c357eb9ceab599c65d2f7d3c32a86337bf92caa9a9399c5f2689c0f2469ac13618ecabc22cc8f029ab1755962583f6b93ccaa7a139dc2ff1855810be35d51da55f4c27dd8c39a4ad98f71b76696fa6358a4a323d25e191d357dbef33fc9f49a4733df8379adde6c86a0d4a5f4dce22a2c30bf541f8f3241945d56f02ff8321490bebf33a7d3518dae0ff63c135507ea2d7027775bf84fc4aa676fb3eff854e497835663759f3939cd7193ef355e38ce0c9cbb783d619f7358f54630a51a2e6f291cfde2c2619ddc5e6fb49fe98de27309befdaf9e55b3edd6380dc31a8c6d70f15604aae2e3791e4c659f583d8e3ce58a9ef6f06b9f1270d8ea17fd56775554a5f6e80835ea732afd8c7ab49c0432bf1b3c49fb0f4954761dd5a4edd35f84e8d147f45537b2c4b25ed9d291d5fc311e7d))))
(pk 7 32 0x38d6e87368a67f57ded2a1d6961b3f1571436aa2367ed2957a90cce0fca64136eb7d52921f0d40fc438a1dfcee93012e6b1853decfda3c36939aecf62af798f7c6d2cfa201e77fc7fb330c55820b))))))))
(br 121
(br 157
(br 109
(pk 7 28 0x2e91c24a2e46b057eeb8a1bf250a64b560d73f0b02d7aeb2b81e23d5e3b8906e48fd1974b49c97b76e2bf0588add158f9e3042e69d1dd2dff49ce5c7cfc3aab06fcf7daf396ddbb25edb12c44190f5ea1c938ae4638cbe55efbec81ec952e48e6f0684eddb2549c456e4baad4a258ddc50ebd6382a7c0b0de153d01)
(pk 9 35 0xde1d9fabc0edb710548e03576d4a1c4892a1ed312548edcc0f4203a420dd12dd52af0ba4767eefe307fef2516fce22db5a9bdc725559ec0e9d05091a95df6f5242b4ceee37cb3eefbd1539281ba4aef20daea2bd2825951d5792b9c2d9fb8a4cee7698e2ecfa473cc5197a4affad524ae7b0386a05f7bed7a12cfbe474c7eb1f25d3b9ec442a1fdf67c5bc3b6cae6ffcfeaadc60488f32503f1d456a152b8d5b9bbc76c392f451c76e05f291dcb04c13c8482cfea296ce5ae484d0c92bfedcd9f7cb3d3ab4c35038757aa92b06c35719257c81e9e81bb76149d240ae4aa222b51abe4e388f5f9bd3a05b685c76af77a299fbe43a5099fa8a4edcd6e72495df8fc65645c1249e43ec187067e7df2a2c586c28635559fe676b906bf31e494feef2b54fe92e221d43b0b05ec0ae28caddff03be5f6a3bda0f67e4babd84dccfc609585438138fafb21cfd64fb8aacda67456382ec77988f6d9d77a1d612f4dfeb0d524766d6124af90ab760a47e5))
(br 154
(br 149
(br 123
(br 120
(pk 6 27 0x1843ee7514ab2f67b1d55c46e63c14363fc9c1f1bb1a35664b994e6b4e8417fc3a79690d6de12b3)
(pk 9 39 0xd31ad77082956c2b629b5b7b48a2730eedee7b5c6ddd58df3751e1adfe259fdcbb1c208426f8798d71be8ff009bb3c356383c7b1084150acc2c01e5b35f798f07c7fc39924e03c532e77d50592f1ac635085cfb3a00869aeb7c1e6e31accfada3f40bbd474a83c6b509b41faab200bbd9eddac651ef698f37e20bed83fc9d9ecca75f6eb3db2d1554070bc81f517fc978d65d71b8854db85bc49c3c2098f1ad3a0aa13dbbc6980f382b6a1599b5b67612690919e6e3e38f481737296cbc698a8ec0964f6859c634ecce33ec4f79c6fb91f8c21ae5cfa91fad6886e0b71f586d173ca286e2b674c190f80fc6a72a2dcb8a5f79f42d9657fd2c3b7f1971df38f78e0cb1cb2e70ff105dbc37027ced7058d4150a6973acc0eeb5163bbd42aac586a7f6fed954960f9c616058d4dfb306c1cfdfb510977878fd0b5f83f856affbadb60704bfe0f75b6c0eb5fdfbe7e7eb76c4c93fb56307bdd4279378edb612e74f82a057d6ab752a73c93aaa5d630f38d4e33fd989fc71c636de0086b84dedcd66277780585a3d350b2cd8b77875cf9f94e13bbfdc49d53de6e6ba5b610d54eafc587))
(br 119
(pk 8 25 0x904e5d78fbb2059b8068e1b896ba0dc7c54ebc7256ac8ace63b6875811f0a1bf197e12549bd5116bf8945e40b63accdf550aa10d5c544ecc68ef13d60b0536aabb2e4af590cefd1237e3b880749b542aaa8610f38cb8c6f70f2fc4b28210bfe059b817eee328fa41f0a597101eac1e05f4d53ac5d121079e477fd9625965ea93804ec20906ef0b71a299523b7309dc435e398e3e1df396650cffb7917dcaa8d87)
(pk 9 34 0xdf57a477799c36db37e903ea5150e03ff4c3a425677a54bcf3ad36ebd4f61d5787826a557c367b2353ae20a779b927c234c27509b47679450ec16a44f98e3b0e30abc6cf6cb7d30de81f8b1ae2f23f181dc73d8ec250ebd1097ec598fc78d31bee05c35855ed72caf4f2054378cf5718f813cf52c6abe419efec05cdd561083f1f0579dbe5762dba92653da5f53d34ed9ed7f974e4d0cb2b50205cdae2c762eaa1d7a62cbdc255b9256bcfec772e48fde696d0f7fdee07b0ee671a9c15d0cbaf7097d965b61f0f4bf0205fedfe676fa7893ed6f9fcd32b4c5367ed26865e8d4d2c91c25a68412a95eb7fa187473de8487d9eb4c530aa0ce35d279c986c60706867ac1f29cdcf71b93d5ef52bacc909e4da6f6b8ef7cdf7b97373aa4c3faaf5eb8c3cf791c14b4fdf28f68b57c909d453338cf5237172a4dff75e9bef63734c07e5aaf781eaa5cddee307c34cfde57a61cf379eee597b5cf70a752baa47691c74613f8d6751b8359f857fcaea2b3368edde0ade59e523f589e0f3ff8eeb871edeb1ba8b5dde593d86dea873bfdcba04d7397fc1aa2e767a7476dd4548eb4d678d0b)))
(br 153
(pk 9 41 0x7b84b1c390347d4a87b327926f6b5aa4b239192ccd3658a65d07e8bedc6c4c3a07425c8556b02a24ca7a66997fd4366a25d719ff39cb07057972cc2ace3da0facb551bf397d459998d6dd06a55566f0ea88ddeaa927b6d42177bbed16f4b363d53b833f5d9a1d23b2c2ef77abed89aa9f6e43a1671817d604b3017b92154a8af515840e0d5943a0f56b27aad7e777aaac9146a4ac09eb5f8ac549d5ec226a1439a583f2e98f23e1a93e91c1ac2db34169662b5d626af90645aad1e20dbc12908420927ef40d7adc8a9ebd73bbeca9e3010b93f9c09b30d5154227c6596776155010cf8c9b676e82d2af509fca2e51f73ad2a3a2bc6873aaa7426cea515271bbfe073b80ecfc35457fc9e87c71b2de91ca38491c42f71f408746c1b8133a894a31ba954d307eb591d42939edea25a74a1370d79fac60f49f517387c06cda7aa437c6ff856ab660e9bdbeffa4b3d47940e0d7239bd2733923f3e3427f8ccff60167fd605c08659600f1d57fdf66773b924d361a99c42719b4ee55b33a8e13b9dcaab15a746ecff88cfcadce370de38e4c7e375ed8e33738eaa47c231dbfdce7719988d7fcf61d7db08ccab634c566759c3e9)
(br 125
(pk 0 0 0x0)
(br 108
(pk 0 0 0x0)
(br 95
(pk 6 22 0x3eeb3332bc9b5c55e2b051b9d637bd1d8e544d22b84cb0fe516759ef4464e71be555aa84a1ceee3)
(br 131
(br 161
(pk 8 25 0x96951db3d062ffa955adeacf65d5657d54995432eb04dbea39b876f23eb3cfee365e794aa755527636f41be967175c64fc271badb434dadde3b6e9bacfa0f45f6c7df496f5678dcd0dc6e5d26793386599551a6db3af0d493e07df424d0c766632ebcbd4bd42ec97a6eaae37fdcb99c32db27d73067d714c2cf10c33255fedda4e6f508fa8eab1feaa4c72ce33f3f99ee982555a193e3eb3ed2cfe333fdb36851f7d56951d8f9b883c7e6fb099ef68c1233f46123e596db2cba4f8ed5fba1087d12027d6cf7646e3e741aa3ee3f03e227de0eb4303dc26151b32cbc2c1f6ed649ff7)
(pk 9 37 0x6e03dcf516baac146e6f6668c765754b1374b36b09b24f6f8749baf28e84cb670dd855f7a77b7d7a7f63544fa67578b86656056595d446ea12583b1da75a3d458d0d59f7d120991f8f89616d978af77a2fbb932f3d7e591f59f99e662a65f1888febc763eb783469cd82a3b0573deeccc999fa29963e6e32f67a6d474e85c6fbf1d896c84b3784e10b329331e194e85c6b51c6e0b7dfd2c34db4cb453fa4cde6f9db329ba11b788fd12d3a24216652750833156b0678ce36d0a1b866a39b42168f0e85536e96ccb88fa4f973486a1929ce43e593283b7c1e8570996e30a82a7c2fe9f081abeb5b0557a4ea137da6c6a293e6bbf8676607df58d69378933c152f84749b32bf0b6e3ef0e3f132cc410d79f22f1bd38d7bb7d6518cc3bf5c4a4a4ea3956d0997212285365d2c33c4c7f3b50b3eff825ed50c2104b78df126f74bcfc7b17369edc3d65e8d824f7365ef1338adb7ce67e519b9e13ac3f9facccf8d9737b5c4feab31e9d1d4eccc9f578b333bd5127a6c3b499bd3a4fb8b3f1267d9c5609177955))
(pk 8 32 0x5533145ae7b48fca0bdae363f51d42dda4cdc2f86eab9f86e7b33f155a8162ce5ddedf49ded37b3fe21bbfca2c2e35912755c9f445779b2cfc7cdd3c26103ef46665fae350f5b6c4a8cb76ab67ee96ef5155390f28c59df27d8b552e95d44ee6172f5558e5e9d530e50421010b83de40faf0083f2ccf7f085c1f995aec69dc6e35b767f59b8c2aa2792fc3c217b45499b3f7d339b4763fa781f367b8526d52f78706414083e0f8a9deaecb51eb03c1ba2566f9be25a74ea66f706aa49e7f6e6870d5d615d1658f7fb0374fc663d33810cd96cffbccb0f809d9c66f99d996983cff8da30b)))))))
(br 163
(br 149
(br 112
(pk 8 20 0x1aa71b032cedda8d9fb0a4729d841a373655f0ddbbd77c0dcf416d5631a4793d52766f26c4d8cf59568cab8e7fc6ceb6c9551af70887c05847aa9e9b459271bc2610d8fa795cedc599bb08f33513851ee7ffb78a6350356e1d8df6fbe55fb33a473a8d602378da9c11a35baa5bb0784ea3bc8faaf86cdf85251fd4e0296d3568f10ccafb1cffc7daf9ff6f06aa77fc6c9f827ba67e7587cec9fa5b044e4ea7ef036fe6e3f0d3adda3dba3c85bafb3f2e8a605b1130dba0b1d6fde77eb9bdea2346a4877c1386d6eddcbcb9c5)
(br 98
(pk 7 22 0x93dfbb4dcdf0f1af3f364f2aa05bd24e379a835b736abe4b65306da77d95f7d7a9d1ac34f76fb786e96dd4df49437c9d35365d05265ce9d5e88bc68667dc1f4e795eb1acf4ea27127cfd6e1b06b9c929e4da13ffc4c862c8eaf)
(br 100
(pk 8 22 0x3ac6e51d4eb3f7559c7b4e6334dc6b30ad89651ee5c76b73e9bc3a287463df786da3358fa6f1b3c9ff27a8cbf5512c2384ee438e0be73aef73d43acbdaecf52dabe299d45c1aa9f9ca3da8e55d44795bb135ac3aaf7385d979d4d6e302ae717ef0f28cff12dd93b56a5731e85ff0f8ed4773b3d56aafe6ec6e72575fbad23835598127bbcfee30d967eec70a6f86f46f7779bfff3cb3d65e75fb)
(pk 9 42 0x5a6234e16cafbe10a5b2e61053a023d266471709d425edba6a77c9c133a80c8f7de7209fb9efaea1df5a9bcea8d2473deab5d9eb71d84f0b4fd58c9e6711a94d483017b589b3d71add27423c6b4ead50b4ae1d508ec29ee152a327adce62853dbdc023e28f8891571ec4f7c0a76f6aa18414fc3dfbb6465f7aaabcd97b4209bf23b135150af41d026edd2476d57d97bfe0d634058a6d65a6c6dc7229bbbc9b020fd596e1a5ebdc5377d522bd8ba0aab6733ddee73fd3a7b65a8d56c733aa85dfc044cdab5a05a85a96c9e5ce4cc5082cbe4719ffe1fe2bda104da0d51b1d55273b1a8bd468ef515546fb95faf3388d371ada3cdf09aa1b1cf6ff9b2363754e29c525bef55242a90d87ff7af2ae35fff50dfaaa35f9942ad75b99ed348e0f9bbbcde138d60fbf835ed0821b7fd2524706b6e973c8a74ba4e3fde8d6757fc1a3e8db7ac71baac36938411a84e3d8b8db7e11ca3c69efde91c3caf0509c63558d6ffaa8dc760da755e35bad2eef7aa47b3))))
(br 147
(pk 8 26 0x1b55eb37fd7e795285c92815cf0cc8eaa1712e6e0ffb2afc996b78701ff6a0bdabf1161f5d6677df37ea5c67fc3aa75e9c9ddae652afc8d4cf22d3f783ed707c560a19cf24a1771d194ae319aa6742946a9e776babcab9edf1b3ece319439f6ab3db2d8436b57f6ecb72b3eea8f69eb30d4fba3a470248e33450a95ecb017beb10e92817495bceeaf32fbcab4e65fc84215eafb4cf1b1e57e322bc9c3e77a1ca0bda755557c836ed69b75eaa724a1b0254f1acc0dc399e8a1bdf49ce7a56ebaf066cff9ff1d51c8a678d)
(br 131
(pk 9 34 0x3057e67d9b0896cfa9eb8c75c52b8892386dcf9b9dd521ba729f1c6667cd69d0d4cf0344b6b9dd3a1b0d69c7ff5947cea7b9f99fa476f0ddd67fdb86e1bc23e229b8961cb9bc56f9f4de675b8c96667e37ee12ccc5be7c4e2dc652f0dd872f0ce9e99fcc9fe45bf33f1af64cfc3ec2a3b1c4b338366e2be961ad9f8961aa4775b1d7ea2b3ef30b643fc4b6b7d92ea8433b7085ed55a89ecce4f0efd966492a87054730df99fe3a4e6f369be2ef2778326e760674ea2dce2bad6f5e3f828193ac97147d569d638327667364f2af9b30eb635acdf2ef31e1a9d9cfa4e32f6e51cebda718b9b837cf4bc377effaff5588a6e5a7bb74b7b4fa9293ae5996394eefaf3c8f9f7bf2fc9667228d6c25738e74ccf757bf8df1d6cbbdc50adbbded085991c7ba59159cf24bd2737bb225aad8e7f7fdf3367655e8a7d379fcf67619865ff7c8427f77a4e6f63adcad4f72c5b88abe06b4fcf9747476f953bfe0d59bd55ec11fc68bfdf2e6cf43add18cfeaf1599f6d0bb05f2b37784e7930aa436b30b9b5f4ea1bb1ab37c8d435db9bcb733bd)
(br 161
(pk 7 35 0x2ad8263dedaa1709cfa4b867853a55a312c766d1ac3330fb9bba58da35d09fc4943c335507941b7114974e8cbddd2d5e25832a0b5bd71568e5f10ef707bbd5ecfd4f5471f19a5e6b871f461720c4b5572ecfde419d183c02b5856cff3f85b55ad368992ef68ca859f89619fbeec02efa20b92ea945613de1c496df2fb291d7a7b27b1aa5)
(pk 9 29 0x77c381eaeab3f48bc69399556b3378e5eb4612f8dcb99aa54e59bbbc9c6c2af67edf7fcba19abba5e7a8e2bbf92757d103d3c4f71aac35e7f4219a8e7f5793fda2fc3c57960642b466e3619d270e9bcda3b7957cd86667f3c970a0dc1acf5581dd71bafc4b3b99945fd960f7fc130a1d78d84e6f05368ef042e1173e8c56190ccdc8a15ed25e028ac65ff36b3f5783f3c8df5c2b77b3fcb558666d0f2dc574719ffd171fbc6ee4f0cdfcdd83c6eaf110859f0d5de777b66c7cf90f8cfdcf71dfeedcd9f609c8dc05f72494c7b0aa5de25856e299a8d5cf7cb0a82a324522e5cd81bdcd9fe33f5b99ac21cd68a4b8566d3c6e965fab71549cfe2dc5506af62617deecfddecfd155d506ab59ddb9bbc0d58fe582a7056cd6aa3d60dc65471ad4675a292f65826139bd6e1f71b732785f32bf49b3a9ac6e0ecde8e1d56065c714292e5190fc784e351cfc6ed5fdca315eb8106ccf87185ff4946a9d2dd0feebd2af398d67875ecf7727beb8351b8cc9757a477bfc85bfc99fe8331a8ddee1d0ba75968bd607ccc32f76583f22d5ec8aa350562a1dfa4dfb8131dee3cf673f71d3d)))))
(br 200
(pk 0 0 0x0)
(br 190
(pk 8 29 0x9e27a8b2521b3f5ba8cb253d35b08b51fdcc143d8ca6c56444db766755b3fa7a158c829ed85b9b9764a3690f56e6f35b86508fc951acfcdcc5ee4a37f3068755e4ee904cd39f95d23e11594f6cc15ec95705bb22cdf19ce7b7f127170dfb3d65ea3b88646b24a1d42d68f22af5deb742d51c6b68fa367e0d5acc2a7d224a1359b5dda247739e5270d592a757ab379855574f460c54ebcd66155eb0f11b8496e1694e353acd5edf73bccfe9b7652e36cf74621843a7aa555053bb3f25dd93ffbb3e058ee5)
(br 78
(pk 8 28 0x125027ac8767e6f33baf255baf5b6b305fecaff7ccbf8c75bb587cd67462869d0b8756e9aaf5b66d764deeaaf33f3ae1f8992ee61d68f054a2790f36eba7a37edc2e12a5297048d3fb7351958cfe8f3e02a5d0ff65c6e7cff948ab73ea1dbe43d390f50ccffdadb3b3556a10be45653f1b9d5e12bd24aa55fa6ccc53d9b51aad9f26fe53abd0b8210673f394eafd7a256e25aa944ac2ba500f64bad7198d4a70f19fa9d3af66f5127de69b71c7)
(br 169
(br 125
(pk 5 19 0x48ef72e9cfdfd64f082ab55123c5a7adce6ded15add7ac255e37db059f)
(br 147
(pk 8 30 0xf9a367e65c1e87d23b8d6b279d45437533f5b86ad6bd2bd46bf5b86fea2b33a6de63b1728da50ecca4c764fb8abf7c51fda1df4aae20a3ab5edd7ef38a91fbc4df9b7ebedd16f6e4fdf49dc7ec9f3e8ad3a9b054d4da8a91d84fb8734eb917742119ec9596dd7a99725f9fb5c569339052eb0d1afde74e5bb49757e7d617996e6e69124f6e85d3521d46d3be6d25d2382a6d25492decc350e31492bbe613f5ef7a5b035a192129d25cdaaf713badc925d877f1febe79e93cd2b6329ac65c209a9cef30c38dd7aaf3bd264e43dbfc8f30d66c91cea3749c835ef7923be91684f369870678add84e5ec53893d9c9d47b1ab25451ba47cfc02bfa47693de7f660571d7eb0dc9ef3695585c75a312e243e7291f8d)
(pk 9 36 0x1c6156e995faf30ba75ee7b125147e30f84ef33e5c6767d33f6da333f0c9fe9d67c92e95792e4987f096fc4a3170dd99f70569e99f8d6172e92eaf3b99d56e487db15f64356ecd20f8d448e307c6adebf60b749757bce6c8af90bbcc2abf5bb094e7d9476b67c7df2d1324a92f35999ceeddb6c43159cf649b125b8d472f67b55db9ef96af90ab3e8ab3495ac02d3ed4c92b6c2b4c1f8867b3ee89f6e4ae193286a21e8cba8aa7ad74e864569b60f1917584991e6c35e702870e8b47de7f053ac6b0f7d62287508dd554f5ba08612de099c8ddce3555879f5a8eab63713416a9e975ed25d0e3284fdc556f53d7b53a6d1be99b2ff8ce3b706ae3c20d5fcef00d5fa28efbeaf1e7e48ff6df4d5a454d0daecc88b5ac76757107a0afab092579871192bb48aa9cb2cc8d6f377b2d0fd685a21c7cf67b4657ed765b8da653acde644abf4ceb4f9eb898aa3fce6fbf99ffb9741f696fee67b5b614f70ae34cfdd624cfcdea24f3a95c3e0fa4a0d7f64524bad20ab30d7f443f783717cfdc5666d05e306ac6beef68f25)))
(pk 9 35 0x11431f168c1fa85bb67a8e153fa4da4da79b3f5537658d66f6d9470f3adb67b1bafd8e4f8df0fe7e7d8662a6add125d74ed39b20ff4b29c25f25774363f27cfe0ffde588bef54f727c7b7d7993ce43e25ae9a4d658ccfdc8dc67f6f3279c8ac37571f2287ea86ff9b2e9645aa1ad75f3d905d23ba5b3f3deaa7456126cb78eff775d12a9d66e5d6d0dc97a7526bf74b7b44b5ace4bfeccd8f7fb0907e79e7ba5bb89b1f1ba4db6bf04ce99fb6923a5ecb1a87b8a936db88cd4eb5b3f1f449b27715e51c4eb1f60e723fca33ec9dd4432db07c6a0a0f1599f36a73ae4722f99107ce503d6ecfee2773e9c8f85b329655633ecb1c15d2c2aa21a9d9aa6c9474ef9078aedc5551d97ad633228cb16722346f6adda5e70e2994b9975e22b3f1cd528e1eaf28e1caa67d9084cbf69d95d7993f8ca31252251dad96776db88cdba13848b1c9a8ceedd7d3cceedb5a61d6f6912c2a7b0792f8d1b5d615719d49f5fb1c2771378284de94fcea5))))))))
(br 154
(br 115
(br 131
(br 153
(pk 7 26 0xf61ee8d4b4b5f9d9fa49ec52f4aad8e3336a29e4446f341f57dbb7ceaaf834699a071b30d146e7b71bd7a9cecb1f46abdb303ed75b8d58b5fac59eec99cf2cb0b268341bd21f32ecccbbd7385f8cd23a106d35ecf45fb1fb3d8b0f9744844c1adee183e6d8add7157c1b8d)
(pk 9 30 0x338ca6582ded3e8ceb7cf97f14e744fe937b8fea17e8d964d71f3c84b730a083abded24356eded27c4b079ef26c3283459f07e7f36a2b8d4279230f62788cbf7c7248e9d2cc774b20dea0d5994ea23665778a0f18a1e7ea9658283c6dd71fd45aeccb2c8ccfd14cc331902dafee67d4ea227b253b4bbd661087414b20f7fc667f7b4e58ee2236dde86e5125aac1526e9663cb2cf19a84d779639fc321b0faddbe1bc56e6cc9b5b6e39a0e7ae7904c66b363a6a2a8e349a093dd1e70a3ee259f3fa8ee215084fdc731e3ed4b321a86cb9c4b76a3b1ce7511b3dd1a7f6f1246edc9321a3dc6d9f8a51a106c2c1b67fc61be259f9a73d49c9d41aafbd5420b6ed477183d8eb7451733f6d147b29333f7f5a6d709398247428b8c1ddf5ec75be599e6d9e4ff91bce0b63b899d424d9251cb1b09cbf1706a7319564bf6d57c0deda0c73d4bd8240ecf9187432e2433ee0d9fd343f0c25b42d9a67e749835a25be7cf261c5254e645e24df5393fe3ae3bdb1))
(br 129
(pk 8 31 0xb151153963596230eaa9fa559ce78486c452746afcfc217b4167e994ff6e7e8c8950dfebfeea03dac6d1a83e1e28dfa484a323a705a74de953aac6fca70cede1ce37728c0807611ec77186f3f5880abe8b1b9f0336e871463503e7f5d4f411abdbf3e676fa8cee0e1abbd4edda8e59199f5254ab5115baa80acd8d0583fdc039ece4454ac704c90b2f3bad602750e76e51d16b9be462346a51b12ad7aac07f7cfa9ea4c51f4af054cc24f6a7aa551ebd4833e770b39529fdde376e0dd1a481d8d38c088c24ab8e11fbee618c20c1ce59ea2039fbfe4681f6e3353d438731b06a85b9e9)
(pk 9 34 0x6c1cc06fc4f9b9c9b7c66f694e87d54179f05339f6ee7c0e72d345be750529da408558d7aa4ce61cf2c1a1f5482dc5b5ee19fcb0abf535423306d2aaac639e9c087c736b6b3233f448daee3782a9452c1d6ebbb63df1946a9c873e734e34ea0ba307eb1338731bcf867daeb37b232a46f88aaa241b5cda34da4321ba5152968423cb08fdc3e08e95eaa97787ce58d5086448139f770e6bf7aac416070c6bdfa880855c6fd6904b7edfb1c1463693bb1a8aa17182c066c8e3ade89af733994b27903b8db6b701a5ab33e03364d0491b3cee7533abe220b7bb7c1b36a8e7deaef6959b1a72e31bb6cb1029b0687cfbb983587578754db7831d78a9a51a9a78987ed58f38fb6659bf5a61d9f9ceb14509d66cb06db966a5df00ac5bec6aadc7b61d7b9c81daf4f4173c3b16b6770f8dcda619cd9f99d0eaf0f)))
(br 109
(br 131
(br 157
(pk 6 20 0x30c6a0765bbd2db32938c65c7ba0a483c4d03fbd2767c28d6f7b3fb79fb329d1713e8d01b5b6e1f44debef1292a20b666bd5f36c44432b82abe920b2bc3c6c078de145)
(pk 9 31 0x1860e241a1f62d85995fa2add360b231a3c3e939196e4fa54e7088abc079ba26babb7c9b5bc915e27d4cfeb428896f9cd782cfe93adecc096123dcda4b3ef0481d6e19cfb6c1f63a8cbf51e593e32ffa7fa4c8a6e4d87ebe5ace72f30d5a2da759e1fe7f1f72c72f64f0fe9f7f5e1094f3a1a93e34c238907d61cd125759a0cad0d066dc3781b3a4d7f1f6bcaf83807fd1f127ee5a2ab73f29c9a6f57c351981cffcfcae9bdb01c351af479787acad29e8a681d97b6cb19fcce22321e58caeb331ebf6a8fdeb59a55d907b6c1b8d2b52733f4f67d464daa06a7caa0f232b4098faad5e9d66515c81307eaa0c41a297318c273e8655fb5867e3efbba08cfa32f6553fdbcff823be56868b93f57c0e333909ce1db05d14f66cabd3a9311b166727d6e65d857e3dede18739fb7ccfc3d9949b759eaac7e7d5f82c469d256bd172c9a230af41919bdf4d9f3aa8e766acafb19fdf47dad3bcd3046df65f5c1fc33f54677caaab915efb8b0842341d9f6358b9d1bb61b967864aa3e67f3aaf91a6caadf4c21e5cce1a6c34d6ed5f1999d3e27ec6151d11b))
(br 96
(pk 6 27 0x21ee6720709558fa02f6df53bad6a0b378dfc5554f5ff234fec205fdb5d9f198e54f544054eb32cbda0b62c9f5b88aaa283d848cc96f4b5b14d)
(br 129
(pk 8 30 0x1b9851e788b5ceec68593e0ffb28c1ee40fef6bb2f3b93d9e16d2070d52566dbcfc53a2d574b3b86a92d759c381a85b3f69457e896ae03fec35495981d8d696b8655aa3cb03c6cdd9ca973e07aa946b41fad4c39605d1d9e55811f0e40bd99ff131a870a03817f7621ee8fad8e0f947965712ccfc3a8b1ccb0f24f5ab32307cdbad02ea998e2fb59865b9896c755ab48c66242305d3d)
(pk 9 40 0x26cef0f94e7adabbefc1e16d97d18f6ea5e86946d94a95cb3f60fe907f7329c1d66e966e7440ffd9117a163612d4b96610a0ff587daaade9c2dded26553d12c45d75a05a540ba565ea7a91d6756772f4b7fb51d276137a47553b9b9d1c68491f77a9d6b3f42c1fb5a307e8b3f2baccf6610fbdae96dd59cd56a4730ac842082c2759a9e1cb7bd10cee058e228fbd4aea57586ab3634f6ab69235ff53ad4de91c930e5685cd98495551f12d86bf18c2710c1f9b56b3f53d3ba473eef4fec74383f89f64d7d8867702cfd565948ec75eab41fb615631a6ed87a29b9d1053786c9302eb05b5d0ee461ee6aa0aad397167e272567c660f6aecf26859fd4f47b777584e193aaa5ea554dfb490696f7a56af55789af44ad7d33ebd07c9cbf03b3d2416eb3b9ed96e21ae10914ff6046f83ee74ab3559181592af50e071475deaaf835ff02f7309fdefd83522651181c5fbeb0f3e1e11bdb8bacfb7212021f53db1))))
(br 74
(pk 0 0 0x0)
(br 103
(br 131
(pk 8 33 0x5b9260df3b0897decd0a99f39bda1e4dad30ee61d49117abbc16cb39f88340f61e33932fb207b14d8238f8dda4cfa31d83ee7664979cafd96379733aabc3e195a9caa4de97c3ab56be7c3e419cabd4e23346b26f7b2dc6e26bc96111ba58d59de95eda4512fcbec83e65ecf71b4bbdcee9617d26b327c4b659f4df7b46cfc7f71c3eb2c439b3d246b6e6fd113956bbd5f25fceceaa2fc65c52c335e41fe8ddd2c97873dd9dee4fd25f5b972e97a27d9fbbced5a72ec9d75e0fb13ac4275e934e34ce2413e255625b1df57edd9fd86c21b65add26e3714533)
(br 149
(pk 9 34 0x17341fe3779c80555a59977e193e4bc4b639bf5a1b2a5f4c357b61cdfc1ac38041ece1fe72dcc636eadbcd26de1e20736d67efe0fc39a79bd26576b66765b8b329d6780ab75c6507eb193dded25d11589cb5d5a5767bac3e6f017115146b7c26e2ab4e7edb0c832db4996644b27b2d0e05df9f4cedf55888dd62c775e156f64a55692f6587d55428763897d59f647155b5c57ead4393ded03cd966c2e82932ccab5b6aaa161a7536ffde99fb8a1da4494affb2d25deaaab0fa8c2a50a479b7646e12a96100c3835ea073b17e2fcd617cab4a57338e737cec24f4d5b81c6eecc50f512e6f1bfe92b130fad5207634cecf0a95dde09a37b6a302ef29636b1a672977e41a94afceb300d7cfed72b4ceef6343c0249e6cecad0d001d20733e16b66ddb07b906db7d90070acd3a6e2281614d39279bc7c9bcb3f4fe5181658e98df42573933a6c57eb598dcb34df65c41f0e379de6f870ee6893b2cb30d6beee6738097ba4d26ee367e39876a9588e624ddbdae30fbb3c4120e4da786b67ec3058e6375ee38e73693c8d72ea79bff9c6475b8da1ec2d74daf)
(pk 8 30 0x95b9f235499ce4a31becbbc875749634dae20754acd864fdcc4df65859f0d99d5ac33e9b523e58a3232fe1d5354871f1c66d23b8eacecaab76ef659ca4d4733b887947ce67dcf8e9adb35c02da730099fb6e9057df0ca4effb1cdeb3a5bd26a1c76610f6d9b816ebaf38c718795b86953aef1bf0d9fb88ecb78aaf3694a1a73f580647038352bfce6dc71be1cdcc1f7e67c7c73b135d561f2c40aa4cfd3842e2f6bbdce0f6343b9ad2723989)))
(br 129
(pk 8 33 0x14f4e7b242cbd6b3b9c808deaeb1517188f3e198694e3add4aa48c671d98f22733fc5de71d2f554801a7717965e939d5ba2295008aee4efa4abde232a878c61386b37e7e27ccc6ff62fe9d62e3390f8083525deb3548dda547d633f27b88081f6ef23cae693866ceef1ff3eeb2346ed3ae7581adfe7e294655a2d73bb880b51a31adc5ba793bb8e28489b51c2c0851f7b76ab79c44e950ea4867efeb1cb5f3e047aba5625991ee60ab730f816dcf8d52cb5580a540dd39dcea1f110ee4aa7ab111946b585f81718687d6b2baa9b3a402d327059aed352dcd621cdb987c460bcb3f44238c35d52bf654b4f1373eb490ccfd553fcae7b67a9eb2f62c454454eed2b175b2c6b8459db88dd61202d1e22d85ff6e875243ef549d523986a4f3b)
(pk 8 33 0x27efccf93b6cbf6703f9dc60b1da2b2d24361aa9ebbc79b31bbacd3c5b99c5debf24c09bc1add4a86d4ef50d55552ab05adc732dc3ceb1d2af09b9a79b9cd7d8ddae0dc1b4dbf6fc3a4fc37af815114cef1b8150abee3dcccbf5c9e0afdba0d583e1a6b89cb995f27d8e113510fad052d93f68f09d9f8de4e9a9f616ffaa5ba950797ad50f848ddbab5bbd17ec069c1b54b7611c1bc21e1d7bd356b27802371b220d5108213a6affaa5eaeb927d844cec0f817843c6a1e79c25b9badde036635f8d45d6098e6ff86aa705e5d1e4a17ef21e6e736c4a32336cead39f))))))
(br 157
(br 115
(br 129
(br 131
(pk 8 34 0x6ca081cf67faa5bdee1524accabc9e0be595f170cc313935fc39b6b761732a72d6e13a493f0ccf9cd476eca16d06e8aac2a4f88efc231cc1ba38e930e61ce88559c8bbe45c10322d40f7f1582108335e1549278db1cdacca4c4b0a30628e72700b71c50d550cd93785545bb1b1cdf47d67c3c6f9cd44a411635cfcf7373bf499f4efaf18c2108dea9a2e512909614a34249582240d33f6f85cda1d2dc355335ae7292f560abc52f267e035e55ecc98f7b04bef57b2f7fd2ac711e1a4a749282767e63c4b056263533e3a0fef64fb8c16670563b7b7c64cfe4e08e1b8c16d7057b5bef7069f72ccfebec1f9)
(pk 9 34 0x3e02d9f9cbda5cf0c2fa95bb3e71de42e2971895679c8f92acf17ef1e41cc36f28c53e4481d06a488ce435d743e5851c7f3f61b680841838af1d4eabe2bf1ff56e7d057fcf2373f73f3f80e3549ccfc3cda094f1f01c6caf6786cda0fd7e0cebf194a04ee3b84647e419013bb7d56f90d424461c1b0b06a79a22ca47d78dd9e0a1d6180894e86a55bcb970a9a1b1337e4eb70d0d2b5e3e07f3f6d078df6f5b8c891e2e6f5fc506bae33fdf7b06a7ec567ecf1b2285d86cfc2c5b82a546a7d455ae1e6e7cb72781c9fa4e751fb869293b7d260fe8d1b0a71d8caff9558dcaf0f6bcd7ba8819e37239dd99fc7118af3bcbfcfbdc0f86de7bb9498dc2163aa44851d15ea379a3fa2dfabe528df8cee72dd8dbdd442cda22fb94ee633f123db66b7cf68f2b9ba593eaf664c78f9996f30c7463d94a29b0e21c75d49a070d80ed0d9eb2f110d4ce1d43e7e7c1a920afa81b1fe313e04df72a93b9ccb70650e13906d73d87d56cb13d8e9329a047b5cbf1b0f9b70c2e52fb97ec76b93dee6ddb32e4c6d5b9b81bc3123dc5c3f3ea9508a5250f27f33c3b752aaf4ea284e17149bd56f90136925c1))
(br 117
(pk 7 40 0x67c7354b7469a9ebd40ef9778191aae99d5bacb6bbd4da0de529677242a273d485ce4b992520c6cdb9cbdee306b4f4fff133e736f0116e369a84e10aa5aec7dcccfcfd8386df19691c2ef96ff749c91df47952c925c5287)
(br 169
(pk 6 27 0xeaf5497cba5d79250d56e9d7b432939ce15c6943a10847ee0fe0a1d9faf46e935f96e7353d)
(br 189
(pk 8 36 0x12399f9730e9473f95f91d8984ebd4e8993cf91864978299cdac714adf952705a2a9e8139f339250d49b86f267dde9325c5291d0e774945cb1dc67fe48dafc4091a92533b9127ca9a2353d3ab3f5e67d177354927c6064e794a7bff095aaa4f64bbbc3571491b0f9867308cde1b3e9b5274393629c855c67b0f8e614592f5b8129de50f8508ebd4706f899738eece5670e6074da9e721c9af90c83d7e82855ea7f05b9f95c6a7b8237)
(pk 9 50 0x91d9f6e617313268171af3abc14e43aa9120d24a75496e86cb98fe6d3dbbf9dba4183d0aaa1aad5ef94ab730bbd414928a46d8b34120a9e224eabe89f21a1d04c971df94f52f13ce67cb29cece108da9af97785d3b6e67d9fabe418741a6d6ea486d14ceb27ca89971485f1f0ccf84bc8f2cf87b76e207e59969a268c86ae862907e27dc7ca479ab7548960abf24a15718e6a7a796583ccb2601ae1835bccf8f91749df33e319dd44e3d039bcdff97fd2523c6b9f82e52bd33e4b19f6fe206afb422417af3684237fb52733f8e0d629c424cf84e7ef209a92885cfae33923534f2afb7375ae7f4abd525beaf05b8ccbd2a92f5f9cb04ee64607f3e8a4f24aef1e4c31574b3eb7d27055581c4f7b54bdd2399fcb4908fe4368588c3493d08d4cf9e49e1b0cd7b8c38f731185df21381f9f51cdaa7a9d57a4eab6fbca479a0d46f09bee46d755b9c36a3856bcc7bda05c8dcf8e4a2dc858fcf73abb84e79278472471a93e7f0533e7c320d49134a03237144973ee153abe41b0fc105bebbe46fc7c37785c973ea470ea4e61b2c3c93c51aabdbec10dbb44508edc3639b1cfa3587)))))
(br 169
(pk 6 27 0x19f096d8a56a92f53bb25779cb9df2c10fb7371d59b6e701a472bafded0d59f8a424733b59f4e9fc29b7c514975eabd4a16bf22183f67edd0193dfa1567afcf6e3cfb9dea466d53d)
(br 159
(pk 8 44 0xe50271a2f4588b7a9bc208b93f149f2b9b777d253506a277fc7fc3d9dcfdc794ffba9c4750e241aa959e7757d6a41a1edc4b11f749c135e1f36ab42ba1d7e11d861e52cd49b89bca556e38f79f867e5fbe8755f0fefb1366467e1ab8f2a691a1f626cb286b4632b5be474e84ec343897ee3bd783d1a6e5c49b49771e7c0307ab4285be19bc0e9301b088fbbfe4a856ea749714aa41a92f5dcc5f906776bbfe29b741a756640e699714eb7aa52aad6e6f54914d59e57a52c50a832e46a8427e533f4ebeb3225828bf9b0e35abcf9170a90fb9b9761894506b4a1f44e38352933e9719fa6a8be7dc3c109d81ef2adeca9e90f929dae7)
(br 94
(pk 3 2 0xd7ec99f87)
(br 149
(pk 8 42 0xe70bb6a9511b059060d3458938de16f987730f36d5251f3503d730e8c61f3b2272be6e6361d14350be96fdef7874e8dc2e3b3fe0691c527b65b8ab4975e8731237e85da04946dde79873fe3e7b6e6777187b9d238a55a4baf47371d736abc6ba4aefa51960600efc4ab57ae2676db736e892d2fd8ed71073e70a1ab5dd948e1736abc975e82ccea56f1b60351870505b5c1af65c66d57e7e07)
(br 153
(pk 0 0 0x0)
(br 147
(pk 3 5 0x35c7ecba92ab)
(br 171
(pk 0 0 0x0)
(br 95
(pk 6 30 0x6adcdbeff9fc0e06f5b3ef9e512d3a91d567b0fabc3e5445c17cbef60925268fb5adb67f9f33f1a9355b23b0982361e67e7fb3e7b12d26af0fb78a49743fb81f7a0a7971090ab8c73)
(br 129
(pk 9 35 0x186c2cb3780d42c272befafb718787525420c8ff8d52557d9f8fbdc14c31b6fb3c6b03499bc63c1e951acee13d5e7c37e7c7692a2e39397e4d0f49d70356faa5ff67e3584e950f50a4dee0a92f500df61382a4875eb3435d6076dd2a1b0aad52544909bef70bf341d359bc76cfd260aeb7226e149aac2a771db764f7588bed2544e77300c4b6ff8cb81e7c1a6def82ae4a3ae923530f736599fe349bedd6f23fe9ac2356fbed9e0d54a4bd5c62ad8445421e72e349495276e6d749badee1c1b51e503c1d5e19f0b6e9721ca4fb4da5373ad3ad44e59afb0cafd564955edcdcbb16150f80673120f21e618182a84df0ee5368ed5ead0914e0833e257eaf4e86556c3616df289693a1fdc135f33f0b62dcb854e522117956947e3f91b7cacf832253a591b8264c07f291a070ca7ccff7672d1c0f5bd595a4b394286d4a870a84d67e2e656bb2c836ed2492fb8f8496dc17cfc435abe414deccb3ccb870b027942a073fabca5c63bef1ff67cc7a4e7fdef84b8f6081df2cb3dafd42ef21f3f0b87a8e296e6ad3055bca6d5792ea50567)
(pk 9 41 0x82bf91cb99dd24442765b0ce41a1f4357c84e9d5f893388adc155a19c4a773f9f9faf660be410e7cdd8d4ce7d09d238796f847252a529403529dd5afb09d841bdcedd9f965d6296792e1667e1f3befb51cfcce56edb56c4fb3fcf8b99fc3049499fcd414cfd296fb986fbcef56b3d7ec24f8a6bcaf5b8fb8877cd61a5ab17e1458be7e494145d689f9a9f2b99b211c6324d1acc89f5d09c72ee24cecb618299f0f1764a74dfb704949874a0b8f935bedb48e921356ff9277325e84126bf9a4d7b609b2af8bb2f6e9d56e5d0d8471430f5086a1ec5cfb9fb32cf1492edb9382187f4f8ffcd2be7ef9eb056eb7360a889bd6ef0d544f79f1cb399eab27d9f48fb6665b6ba651cbb99f6da88df292e1f6f30c7d268355d4eadc5c44141e038d81f9613e7d5e0d01a5d129d37eb4ea073fc931a95a1e4d1bcfcdb93812ef9a0d05b04baf96586a0ade16414e497d11e9354b3bebd5224df7758d5f49d6e77d68899583d667ecb5586d633f975f66732e4dec03137bf3f49c279267e1ae10698927d5f0587444ce494a54a1f1903c2545b0e8353ac3ef2546acfcd32baceee2bf666f41719fc3a11a69382f7a4b43fbb8c73)))))))))))
(br 178
(pk 8 32 0x6c54b8c1ab33ba895aa9062928bdf732aafd5613842a9fb0fefafb0f1df64548fb95962e2bedd9f82bb4877bcd81efb5be4a03f92fd8270d07decabe7599d9e3050790ff25faba6c6643952761385cdc06fdbb4cfd121c37b99b9b399f6e79667e95cb4632e95ca07e4b8e0fb0ddcd4e1134be221567c3eaf1c8d86aa955b2521c3fb237fecfbfd6783f9f051dd183fca0683d5c87d72ad29ee6bac3257ab3cae1f6e7f6cba30ba6bdca31951d47aab7f70f855ae2b8759ba5ac6f955857bb2b9dccee3ec9b9854d49b5e91cdce6cdcc74f7a515fac0ab437bd0b49)
(br 153
(pk 7 22 0x33f33feca2aa809ca4e9b37a1cadce576340ea4ae7e531bae97cf6368de684be69161b0dfcbff16fcb6656ddbacae3564aa51355eabcf21de552fc9662a4d719cb5c273cbf40693fd893fd86c3564a9bf7)
(br 129
(br 165
(pk 5 17 0xa76767a7561018edee375182b05f2a959b5c3e0d)
(br 163
(br 92
(pk 0 0 0x0)
(br 112
(br 111
(pk 8 22 0xbf192b5c6acbabeb33d49aa2aa593b8d54e367eba8f275c130595f2fb01faa3532ef953b16ddcf9543ce4b7ecb3b9573e4bdeec157dae64ab31b65ef9df135ff0a8d4eadd7bb47be428f795086d5f59aa19f450cf96c9f263df37f081f7d31ecfc6b508417b9c7957ec370c669b27cd717cc78d6193fa4eaafb1ff7dee370642836aa8d13f3181bdfc223a6bfe573b8656ecb1ac6e0a670b636939878413557ba8b7773375bb5159be497b5deecb1b89c1054e1091a7fc277c8d41a84c0188a8ffb147ba9be365b84e3711c1cc0f3e67cc34e6b2ad8f3759faa0559f364ff08e13db96eab6dd15e1a8525)
(pk 9 32 0x3ed6a33f76793cfb5771a8a4a51c119f9f153c8aefc4946a232c9c9dc13f8a35b0c66e33912d859ffb3ed392f328323ed70cf8fb7ceff667dbe9baa3b617ab04c34e64af267ceec941a038b01958fed822b62c9e02938fa5e0164a3327afd6ac14dd735c6b567197e92b7cee57365446c3dfeeac4e33efd71834ae0233ccef6a4a938a58552f50680eec4bbf11acfd59f744a2ff8d582c94e617337b3d06b0d46a87cf71afc892be44de7d86fd9e86d46485520fff756c956fbe9393d825fb05f202373e9dcca67118ac1546224f4db8c374e20c6a718c84ed7cb5996e4567b08048baffa4f55b13116b581aaedd26913bbfe7e8afffa157c6c0987727e9b82dd0a83629c843ea508821c62b3099eb95d54e56b278dbdcce0d911ff1639b767ff2c37771828dab1de198744aa14165e18dd98372709f73))
(pk 9 33 0x75f7c730787933390a9bc4349c33175fc64cf062a8e454bc33ddb2ccfa533867ee6bb7879c15a971ef526d4997898ddd04fda15af0d50caf6cabfb9bfea25fd9872ddfe995bea3879bb19e7e57d38db1af907d9fb2d471cc6a0cf5cc35fee7561b9aa628de64cfccff5ca4928da42d1fc3919cf62cdcddcce4bf04df369fe92a9d96368d6295ede6ef3f66445c367e337c92fbf084a3abc19c367fee61b3f65a4e1f7aa9cdec6b04336fb3f8af9665e4374d67e2e12d9639949facbe8f289a7297d8b1112dee1f5392501514d8d9bf9fd50541f71a9e95ae333f9c63265e978f2ca0ca94aa93b9435578cc54ff9e2a8ae7e33c6c9d61f2ecfca5ad61aa944b1132fd79a37cfffee79bbb986a5b9126a4a67e1ad6e309e2affeece671e58cbfd7712512519bf473b73ee341961896cfd8df733f57b7fe4b5bf54e6d27e177c9655e776eb1af7a39f)))
(br 155
(br 112
(pk 7 24 0x28e5b12c6e6767e0f336fde6a7ff956c7a1697f14f3454fcfa51a9ebe33a8c421f19cc3bf453e8b8fafdb9bb2ff0d6ea3798dc4e4d191479e64e27fb44fa2394ddcc13a4c13d26c8ce9a3755a89add567ed2a39250f)
(pk 9 26 0x57b3c5d57cd174646f3aa4f46dd8ba75c71bc8abb35289edb981c359d3e9850dbc489ea36ec24fa3632ff4c62794157b397e3a369344e90178ad246849fead595527d6ccfb70f6b99b4fee532eacb7d6cdce5ccf8a66552a8b8794603809c1f1dede473a4cf22f680e03bcdfadc7b0d411e03e2c070fbfe9e3d87f08f195fc6f1b1b4fd079a638f2daf6811e4f86cff8356d11c9e12ddb5133e9bd1453ae6dd611e7d45286499173fef85cf1d46bf11313d2a7e83d7c4dbf330ba72220e1b4a93c3fc65f85b31e9d461a9fd3511695696eb08f0dd1195a4351193ee3510d81cfc4bc365d6e61a9b4cfa394611a97eb622fd0d8cedc7b07cd2fd6e9b56450bd11b44d27a5b32fd5b67a0ec6b4348f07dd446cd44694c423c6cb73686d256e8dab77f1b2c4c868734a182e3a6763b7a6ae925038424fd353f9d4274c8425264226ab0dae56c047aa865c7ba081b08984f5d41131ab7888ea1b34c2149953a34c68b8cf48f6721574127bdac75b8fe3e227ecd51013795f286330d8d32d8261130d80a169bc50c66e96c75ba28d73fc3))
(pk 8 25 0xaf7287b7eb8c2a954f397dcd7a307fe48b370caf0f498de14075f9981e3d99a8e93a4c161c8a7b8ce68330ad782b8cba6551da60bb65fa793683d0fe64382b86e3027eb16a31bbc772a7888f73417dddcba4c073ff755a8e7f6ec6312cde930d404f272a0c4f106cfdec41bcdae93f710604677e075bde6c6e642c93e6bce479264593e2377331e25e15b0127a132b588b6eb44cc7aa774b72e1fa335c08f6388e538bf9d538cc45b7365fea4786a63d997989cfd3d9c85cff75c3e4c8655b9809dd5edd53e18bf1a854bf756e67779c389))))
(br 112
(pk 9 44 0x86afb3c7307acfa4a76b5d2737d34059e3ff667c54277a99cf6679250a87c736b992b0ffc37768f24b61b3e615567a767a2ac44ce76fdb5c04dff50684e5d3dba8597eae1b0965ffd8363e0fd9e224f2bb5d2a5d4de765a4c027fdb2a8913f67e88dbcff19aea3b9804edc159be5247f3ff9f1a827486b86427c0cfafec5b8c7b39b1cc21aacf7c5715c947d3df08cd8e3767c471f684c94f3861693339ee756e6c17cb3e67fb00d84835986c39eb95ccb8cc1f7b6918436cf85d3873a2dcd82f94ab9dc6933b66a48887d1837caea2e754995ef9286586c71cc3ecb5187b3e9a7f0b0f616059e7771be582dcd26d2db9b0ab5986a41b1d96f714dbb9287c6616325738ad9e9a7f0b9b7a8354526dcc73017cbec8c5173a4a6be582232bb4cd9959ee3499ddb6fb013b5cbacfdf371)
(br 147
(pk 5 10 0x351baf61af41a0db5c3c0dd7d9dff3280b3f)
(br 175
(pk 6 22 0x16078d9957af33ca4c73e5635dc6fdd25d7af69ed36d2330512d558ea2af1251670e7ce0cc507c6ae301)
(br 167
(pk 6 18 0x67a880f4e9b63e7c667306a6a9446728e98d11bab49ed158d799643ea724a91d5e21be535379f023ce8f887377)
(br 117
(pk 6 26 0x1edb40a6896cb51c75150d99fae0dcdecb1919496a3ae83d7d333a4d8e36850173f07accd500ee612df4ab2730d9fca4d4b8a3c33f83dfac7116b5b16ab18cdf8d115ea47)
(pk 9 48 0x2476ff4b7a94a4d3f93e7bb7839f75ebcd7e525e4fb763351cfe30f5eac153a37e6e7e20c3d35ceeba9b25c4a4e6d02c50f6618951c3f4a9b112d3654ea4e1dcb0258905dbcafc32bc7cc7b76a38cc14db4ad9186ee5d62d2707e6c9b44b45283fa296fde6f2bd3dea8423bfb467d2874ea57859f2fe57c9aacba4ba752394b159fbf71c61e5b7d9f8860fc2a9abd3cdbe7c8c6e1beeed7237aa4acc1af31b88ee61bd48cfa28c8dd36cf1b06fcfd2f399edf67ef924a0d3caf5542ae7c124cb3824e6d19fbf7b8d4dc929f4de0cdb8da1af911a4714b1f94f70f22d79679f9fcf216aa1f79b7373d169228b755c37b56bcfd18f337d14d96f1e70c8ada0fd56957aab0967efde2728636473d9e4df1557cdff97b58e8a460749cd95b8df3e6d06af49b079067f49d108f2d5ed272ee67b8d8ffce7cb387713c555e6a34f0239f79d1835f2f5496e6b351608128c0ddcbfadda2653a89f013a9fd373c928bbae330539496c7288fa470da059c1f9f0de93adf3e8ae51b00a8c9947e60d84ee66b91893e7e6c72d125ecf6bf3abc36832f6f3299118a5ced7a3df33ddd562273)))))))))))))),
(br 133
(br 149
(pk 7 37 0x8a32131538f443197f68ddbecf51daf7e0858f47ff4325ca38497dea74da3b2dcde242b4bb29306eddd46f42aa5c477932ea74bfc33c9b476ec92f6a0ef9e9439ca5f761bd49c28423b36b0d96e2373cb4d501f0ade3ac183eab2d2a5643784a88ec97616f9b429746ea9bbc3ad2fb2c92c61b08ed15530e85ab164892d368ecba65679653c2ec7)
(br 161
(pk 9 37 0xaa2353b2dc6ccf6df37aa6f57cad5ae070f95c9e7396a39efd8d5793f0153cb4dfc43e251864769846b71d1d8578328fd664f1db2dc42312891ce246f2b36d586d3fea4b5d5378ed837aac8b52b93306e7a525c73d5095155fb66de12ccb18c7a5682d08d9495b3e4867c92c9ec31f12eab68653c89857de6ec3f62c63d017b0463fd0cb3a38ccaad3acb1a598dfb323e70269df215a5cf64f634043d3bd5457b6a229922c7e57f73bc251ef57667b2cd65ea02d7614b4e709014b6aad44b912bb1aa25d0a87ff45ea7a55ee9384a5930e28f7efe73bc0a958329d2ea9825f93de5a933befd44c3c2c68b8549177bd40e11fb8247c2b65fabd6a5d0a889b47663094ac9e93b2dfac18568a7fed9cf2d6ba4d87ac3754e02b417a88aad6e566f1dacadad42efd2bbbdd6c23fa4e76719709659ed95d2d01550954a3584b74eb4bf3b2c3ad29333)
(br 164
(pk 9 29 0x1b86e96f3b2d266755829bd55ae0af138a785745ee178aae344619fc8c9a2dda8e1b5aaace3ae5177578ff67ce2ccee2a25288b9c65b7a7593c2bb5710bcece71ae05a3ce22968dc69dee1096894571ccf2f45e1f82f05f9ef65519f3317a8ecb0976c653dc9edd7e9fc137c8ec2a719682a67ce772eb4b1d96ae71123e579cf6b33b9d75e02971847edb8de2fbd1bde5f2b30bf3b1d26128ee9452abaccfdd739c085c664bb1da448dd0a895565809dc4514aed2c70380224ba1799d54144a09db3d8d6c2da28811ec04fd2d64b0537776af20caf6da271a385c67a0448255c0f424abfa156795d47c598b1be12ee925a692babc533a8540f6e79493308786158cc6f12af84ac23a8eb0f1c772bc48895cca93a8eab0953c4f2f55ceee23315f398e51134a710950865ce02c35ea5cbd3493ce252cea4bc836793d8e7996d10940ea52e8bcb73b86e9fea34dbb9c0ea50e93d8e178d856bd0bc24446e57b312ff2ed)
(br 173
(br 147
(pk 9 28 0x4f0bd781cce957c80890cb67bc43eec92f0bd4955c71c4f132d49453e46f8625a0d0162d52951257dbb0cce92b345765852727d7ffa27886dd110fb160f4f212c371bd0141b7e0996b8f78ab2d4990509010cabccc63897e9fc9e0a6f36a2b0c975fe0c125fa7d280e0a63d5095ac137fcfebd67a33016e947eb708a0c07953e456dba36e3883696569ab75f665b81d6624c1c95acb3cf6a4c585f016e9516139f4f269912d6b069d47efb65b4e5519af56b8aef2b248b76109cff7fbb489843e2258421f07a151bb26a1628327645ad63f05b568fe97d79553a6f15b2df1c7f370a80e1e80f4c7c4ddad43ebd36aa5ff932561d836c5bf0ae20387a45376b6ffb093e1549cf6cb48999ed61708d4bc4b67b1fa84fe57f4b4991c78ec210df5e2e67711bab52a24af3331c8aafe2571d8a19c4483e55a71904e78adabfa672dccc150fb763184b4783d085aebf170541e87c9fbf405aeb52795f0cb54ba4ad15bd70a4fbd0ba755ec3234e2f605318cc1e8d6052e99ee48150607389db1cbd1f0372cfea525cdab33cb062f)
(br 86
(pk 6 29 0x24a9256a9d56e0a24ebc3451bb894158c1e9c5dc7c13ba108b3a3fbf2cc3eba3f6ae3876c3025fac96618c7c89d6e74b9580eadc18d605a504a785e7b61)
(br 151
(pk 8 29 0x45141adc7dca946b3ea9bb8a1055e1095eab8a5af6b5d9cfa6ec5c1f3d907842fb2dbb5629d552156b88632b4c4ffbc7f8be6b8335709555c57af376fae26ed8f0a73da955fcf7c733d54ccf2713b24bdc66972a9dda26d45b5d7ecf7593d423b710537b2c1cf7b3389ec830fbfedd04d66b70b6a903e187f91776469fea96e0f4137fd531f61ad5423b65ab497c18f7e7a5)
(pk 9 39 0x14b31ead4434a8edaecf758f77fd2f10dcb8e3d12f191d82b9709d6b8ffa69675bfca0be4554bdfcd76385f2827f3ff066e83d7714e833b9b8a3c37758904ee9ba1e842b53bb762a3fd8ed32551bf12f42f9b263dae671902bf84e2314bad6c0cfeaa5f2de1527c4b082e5c9e16fbb6b64f9fc2f9fea3d31e6cc59392f2dc484260fda56ce983c30df7b5e064eeaf3385370cd6e76792ae10b955ef2d0cf889786784764fa50672767dba9553af52d6193ee218c6ea73392f3c84b0fdd834b87f1ad6b3de2aab09eeffbd1b8eefc504a91507a0d0f849876e7fc430fb3c2aa767ddef93bab429c7a56aae0cbf17c21b07ee15b19fbaa982a54eb2e9410ad84d9b3ef69dc9222e1916a9060a5d57a8fc25ffb367ff4b7a7191170cf725e3b56a9cd2d52aafeb7090ad9dcdc6f56d28baaf759987fdff12be7))))
(pk 8 28 0x16a5bd98662a58d3f9c04f7f513e94e7773dc3f2ae39ce44f61116312efc192ee731ea4e25cc7c35507c4b9cffee713b1862454969595785ed0487e27855f8c7110bbb24182a799426d42b126ae163b2c256a3ba532eaad31158cc7a21cb5ed18c1fa4c2adb1acc7b7378ac2752aa5560a3a15f5918075a5cb788fe6e6708d8e249d0a3597ec1e18dfc184e93afc5c7733374ed4a54b78b5bfc2ed18e5507b6e5aa7f88ecca638bb76db158ccc7eb25e1225090fbad361a44cf61f50b2cf23b090bad4ba15116b80a5a3357)))))
(br 147
(br 149
(br 127
(pk 9 32 0x5784f7d3be6875beb70aa5518c4fe1700ebb8a9b2fc3cf68726832bb0de1748d37abf0f01ede62699b0c514b20ff13b1bd8b138feafa4df47545171fe2debcde0a76240f5579114fa6149eddd2b5176c5965c4de2f8cfd0d276d08b55769b49964889a165a6b6ab557b2bc75aa9a557b6fad5dc8a9b3fcde7527eaf9efbc7b4b47bd3ea78f45f83c133c9dc5f65d2634d2d34326f12caa83f3bf167b872a9fcda7d43aa69c08eae565e5d6e9ed0eaa4f7fc7695008dbd5a4de1511720f8ec2296e5ab51dc6c6d04d534e22c0fce79439e51161e3fe161c5d8b845ca8a7a97502ef8e596f78ca22f64b5e4de2ec9b639203e4bfe7b2edc6f6a61b43c72676daa11698a551b3db2a0f42324ab5e557f0d61ebb09c4922726de2a509e1f1a7152ad37a311b66caf1d16e1ede5b8d3453fc385d9b50e1d7757d2a4b59d4abd18a6c1fcb85d8c797162ed140fb7fd27c3baec1e03815c88b676395f1d7d1767f9fd96a518af5156b638b8075787bc89e3cb9122d576109f4f207de87d3659338de250e2ef895f2d38b916827e8f955dd2d65e437a8bb721408168f1a07b3d5aa95188b3288bbd354e9bb3)
(br 121
(br 123
(pk 6 19 0x6b9664b0dc6042e00feb785b3f69d526f8380a071a2a6072f309c753b3009bd8f0dc15feb103f0600bd82acc0fdee5)
(pk 9 39 0x718cb869684f6199d8b3f8f89e1265c249ecb33878e3d361dfd4a84e63cff7161b321938b2985fc6e10d86653fc28c2144237bd814af3737849da281157c6af2b9ec065ba41ed0257d2caaf88b05c3d4fae6b865d753e93e99cae0e6be79c766b1738142e9952dd20fd967fa4b16691b13c4914766e69f506decc35f2c83d06ed408175c15ecba40e192dcf0ae972eaf4cad74aa48ef9c4f38c2aa6cc4b40b8c6eff9643a7b495498fa98bbca578960f491da55eb6209f5428ed866506f5cde34d24fe7fb94ce5707043d2f571b1307acf0380a9f678dbf01b8d54c7b077253c387f93e2bc0dab9c96885c61d5436bd52bc4e39e7496d57fc63ebd56553712c17f0837c2d7635243625abf3201138c788445a99144f7a00d7aa6b19ac288a140c9bb9e5ae5650cbaa715fc02e3394eb5dbaa95381d15531ad42fa3969dc602d74a9940ec68ff927f172bc28fe501aae312c0e7f329f4ecaf00cd93e722581d4ee30062a742a5bc4c6a9d161c54e757e63c969c9d8968712bb04b0c15a4f610d3f67b5c4fa99cacc0ee7ef))
(br 104
(pk 8 33 0x51bbc4353aab880427f7d178f47fd588d03b2e5ba84211db6af54658e58248b7fc87c22261e505f659ca7cb37d28d66972fd5d8e14efafa37a9edd74b2bb5b20dae5d3bb8dce7202c5aac2edda4cf2ad659edeaa703bbd6f1472deb5c430155802de258ec5bbd5e1e0ae552185027d7fc0e5fae9a45b0287a56e392f3bec4f612cb54b16179b1af466e369f424d931e7f9bcf21760c6ecea5)
(br 118
(br 131
(pk 7 27 0x6ad850d070bb4b9aa05a7626df7abbcbab174b19c93aa1e55bf31f88c6adc34144fc39662d620f3288bd5be592e8c80d5707e5ad3ea67fc0eaa46b7d53791d6be33f380aae1feab72221765bdac2c7779e49ece7b7881594ba0fc7c538fa8cd18d0a568843a4f0ba4e795bb9c0b5edd54ac5bf7a697b)
(pk 9 33 0x3da34cdf83f0c6aec707c56cca7b221a4290d8b2ca3217eabe0f4835a9ec22e2671e57339067b18cb222105768757b7c97079e40bd40141a89eddc2ee55bef543bdaba7a9756307af6875be150faa4a954d0ef69ec2aa75d81d8be31746522a9e703c7f9b8b8eaa77eb2ec45684ecb328ea757646b2cf691e13b1a957aa6ab44f40a850e5433b0ed8fba6955b2acd329da71663bc88db72dc05ba9533a9dc8179c57d399ec42e3397e5dab589838ce3b626bf72fa55e638c9630e55d6ce421913c72b1076c8cf3529e69c87496350c194fedc2ed36a811432c4051a019b31c02c4f485a2050eba40bd77c0a0507ebec4ab615568d332a55ea02459522d5c5ad88e43116468ed0e65a98900852d3d0b46e8acb29969086068834ae35f49453c76650ea283b0986bc62e89c8553f0f80ef62685af96be713f7b48aa7de578392ecf78d22e310c16a84aa457ebe9cba09b117e25c6f271974ce54dcd686e0ae2d2fd3bab88b38f5c0a777ea556234bbd6b29c4d217bc776bb7ef40c850447a4ffd639fea74f8321469adea98f7a6905671af5597b3222932eca59ba1cf25b8904d880722df85d0f6b61efa3d9))
(br 103
(br 131
(pk 8 23 0x28ab68437e708e4fa29fca3841b9a51a719d34fec29ebf5d95abf6343f5e5fbff530446d9328df845fc6e36d4d85775472de0be9728d1b2c765f8d0e898f96a7551776318f455d464baa73603a69bdbe92a1117793caea20846d5dd6a6d15464bbd477625986c5330b92ec14c89badfa47f920cd49a525661b4f01eacf1aba58f7c52d52925322587d9edf3295dc57ed2224f9a5fa6a5c3a2bacea6b1bd)
(br 129
(pk 7 21 0x53a88e426dc4fd754bda191ba8cba519b01c77621dd094f530eddecb0c81d8546a96f1bf1c1b7d4526d8f5a094b94575bf6669a99bf8e774b61d2ccbfc29e2790cfd7f30944864421d495c1d59b908672d71b2cc38f299bf2b9ddbea98861d54be95fff58861b722418a6f6ac61d6e86d5e7277c694697bd)
(br 123
(pk 8 20 0x13c0f660dbdc3964ba293eb1ad75c666c64f2265acc5f6b6069a640e877f0a6cb03a0c2f68eb93cbaff8f914974dd8963712f68a1dff58aa734278de8b2f369d4221fcb07a1d03b75ea5d0dacf1a58d97779846e0fbf4a5927bcba1b1132d4ccd845fd529a0dcff194534d15d8dad21e229bbf41b52ef4e265c3b78da77a6e111693fd1497b2e614b8117efe371fb964b81a7)
(pk 9 32 0x1c8432f52e60c9ba4c6549121b52ea544c1965deb7e7b65b176cc3db991ad6af5d2a9947a5b24293e11762722ad35fb48c66e5768f53ad576df066bded169817121a4eda2bdb497a2be9a3c37c2f550a4d412a6e3739f5440ea752ce72ebbdc60fd16862fd76692babcff5ebd40fe832a7b10661c33aed2771617eabd267dad1ea21ab5fa043eff86d540e5771b47ad52651a13b0bb50942fa27a5cefd6349dbb2ff8a4c3bad58a1c420c8ce375faad7842a9a9d62e749af4b1bed48afad5ea2e385fb6d7af5629308476ddab50f961c74b1dc6efaf7fc743fc359cb7d794b1c798f2fc5f1bc6bb72a6b743aec7fd890e27176af3714ec6c3bf8ff9654c696de211461ddeb7c734cd9454e674bea3ac66f28ce953ff9971536dc70e9624b659ff422a81543bd1be17dbcbb54d96bd3fd68a084219392dce3c8326d89fc6f814e90f8981d36a1bf569d891455e43589ca853a515baa6bb658bb370f1cafcad72ea9bc7bed25effa8b2c035e53cd99727634fac297))))
(pk 8 31 0xc20087d8b6be1a3047120915b5531c02239d8ce3bdd025cf64a30f711b83ea20fb6b74cb8112c2b8d32de403ae63d4d9e573b99cbf12aa09659db894f4a52d898e03ce6354a1efe1caa88b893e0fc69cf4aa9e0ca70dd36c7a3de04811d165ff58b9cc182a774444134e49a59a27dc56e4d8dddf449e98e0fd1b88dcefecaa6611b3dc507ddeaa3b6788bfe21ac4ce152b9ddd952bdac728e6fa865d2c97104d107aabb2773abd465c90d9d41e3b10caea2e2047653c3f8d0c6d5a7ffcc6b938916f))))))
(br 173
(br 118
(br 129
(pk 9 27 0x6b81efd9e0b19fba7fa4195a41ca9534e56f798f542412bd4f38e2caf086b1a94988b5c9ebd2992824f99d86dcd6d62f6539420eef37067e2b73fea52a72229b1b93c4fef022780e271a568aa0e0a2aafc1edd9796e76c69532a54adf3dde77128add96ece372b1cba799dfabf172dc330e31c4b5788e055eabcce9d568960749b8e121edc6e0172e418ac6e104fd123083b3d10d1908e3e8fc036e97cec3b56823819524e96c51f808dd5ead0b844b3df4117f5e8a4ee17143a08fcb4c413d8dd1a0ac16fcceb70420ec4d5e6a2cecc76a2f0902d3196e190d513d4780a76ee5f9ff5fd1fb8a08fc6e0ca4c84b517548a4684ce5ddcef6e93dae232a08eadc4c55051bd433bf68d2cb7cf04dff279fe7b7f46e6743a2b1cf655a8653397394169b6edff3d84ead49b1c493c45ae5593afc5f483b375f8c64f72a6d8ea1069ecfa22d74527d84a19d49a9c735ae5c2e3b67873ed6edb892b93e538162bee8392ba5864c82b6443b1583d8a394f017a8b1598c0df908bd8327bd7aa7e854441ac36256b389f3df11fee5c2445365753ac4cf0e5a6cf4aac58b34eeaa50b505ad77c9649e233918f2271095702bb)
(br 193
(pk 7 21 0x2bcc194b51f8ed9d963db3a41afd6ea86e3d1432346e02338548373afdcb82da5262eea19cb9e44622d26a94aa36a890340428252e25f8f4e28650425f8ed70769119629569019323415273e897e59cb9b823aa8debd0e1e0cf2624046eaf10fbd85149f)
(br 113
(br 186
(pk 8 25 0xaf0978b2baa277ffada6b1fb74b5f7954093f2fc152f7109ca878e7b4276ec05cbcda4ca3f3a9a6589947b160295cb176ce09fe7b5e0a13847085899d4ce631d5899bb3413d814565db909c841a8631b2cecc58ecf6afd26e5d967fc28dd8ee25667bba6261665e3404633162704e840a33ffdc61c4fc8d2a1b94d0ac1d5ee5d966743db8cf2b68f286aaa56a50d1fa6a31a55de51f8ac0a058b084bb57a34a13bad0173ae51a65d92672ecb1908ee5b75a8320347e01bf394bb01ad17)
(pk 9 29 0x3e9aef67855b7fd4d078b7a9a70216ff2b5826fffeb754eae339fb6e9a4bd55de0e549fa33551d9944357828dc1c5b83aa4a583dcf11a132dc0bfe772b858cf1a583f07a41ad059f6e2b96fde0f62d2b354dfd01a0f49b8994f6af3adb811b855c8764bcaa3e468dc6663add26671bce8e4291fbb9e5381713f446db82ca7c5809baf691a3e3e6a48dff807c79b67b5e2aa8fd429d0fe2c06b4073653572770e4358b5aab4761076e0eb14ab3d054dad7de5613573f2c767a22ded18e1a3eb59d4137fc142a6383a6abcb70bc681501c1398f4eee91a6ecafb4059e56172b87d2f974dd0c460e14c0f9e2861dab66a679c841c69ffcca15a6b2a5be2cb4c088d56d7869619b4c1ff4c33feaaabfda016867b0acea46ac61715726266e838579ead04d0d978a622c135acea1731829fcc392b3431fbacf41f9567809ed34af525084f71303b3d741439d4032a01a860163c8d0a3a8c58385537e405c853511629b06e7b113aabba3b67b4585b15ab5422318d62468285891f8b33c08b4edf74f60b9d6c4b4e1c079b4ebb))
(pk 9 27 0x24cbb05e24f49c792ad90844ff7493d4820fc820ad3cb57934aef25fb2e9c3b51e2ec7c1e4bac7885c0e61d2074a92f235c5badd82d979931e390947e337e015dd7a845fa574c9c67019a51f8b947f2601b113f3481509b2153db7652fbc44c85ce837ed1e3b4d539b2e3296938a26d7fc9b8762ec8d03ad7c463c64667f829c4dddf87d47e138ee286e5d8296ecb67a5e147e8d3ae98a0f1981089548bed377781d47ecb338214fd527d53be66ca929ce3f2c688dd26eefaf0062b2cfa10add5f265ba2da863edc762f07d7a02cb07e6ddf62010785ee319ad6ffa2bc82a0c754037eb727ee82f919b2c1e5fd1fabcdcf293056d62e82af084c7e3f5a85f3a16e4ff4be55201a3f3cbdaa7039df88bb0a337feb43705fc43ec68cd2e562ec2fafca3f659ecca5883b1aab36d29aef390bc678e658ed857abf4e98f3fd6e0bfa0781ec5d484536939a1718fd9edc652960de26b6f607aec83e5))))
(br 151
(pk 8 38 0xc4cea4399e578a7f5ae900eba68af8402a5888544dd2dd9261da629856de77e215d8b396bb756e6f56b3c0abc53619dd964f61930fe29d2bd90f830030e2be238f14cfa173fa2999a466ad61418de56d29dd34455e1e4b97615de9e5ff00805c516573d9652c1314d2445bfe01698f41e9583d260fd2fbf56a41854957b34b29a53ce2aa9d619d58312d8e0f1d93c02d329066f57249fd6a5748983d078500cd3911c680b75e5693d484fc38e42a332ed857affa483c478aab3984567d0bb065d92e8a1999d175ce58d053c88d199ed23e778341d66e5)
(br 115
(br 123
(pk 8 26 0x328752906e86237649f3f928b49834138e0a1384772e33386041e1ba9562fd0dd86259c8c6c77119d863791ea9c4804142a2d97ec3050fa0c03890152c0a01c334c3e6403ca8a6cf5ba22cca496552d7cbc077918626cdb4125db32e24fadd9731aa77ca94cec75ba74f39658de8de53817d0ba72a2272230f94b7782a22418fe1586dd9c9991f371de072f2548661843e2b5057188d3feec23de9ed5d815b379300b39e4193ff64cbb1c27fde6583d88cec33ffec5049e4fea5049e71c44de286744f78819e3141f832746e97)
(br 122
(pk 6 19 0x33c45aecb1ba5525267f0c75b7e2fe8fc1c6651e5ebe9f237039a627a5fba8751a77e37a7a9)
(br 78
(pk 7 34 0x21833869ab9c49877e3ac9078cedcfe05fb7048be9aba19413283edc667d27dcbb5b7b589b3d65956d267533b8d78de4b04190d99076b88a8fd4a9533a4acc4bbf2df0752390d30609b702282a905fbf3f8cd5a7572ecc99d47e03d916eecd7ad60d3b3569c0d870ab6fba0b62c044336821dbf641ae772e220f60f1a54de8b1b75fc5)
(br 116
(br 170
(pk 7 23 0x2a98d5e18f8b1c4b2d363cb711dd9124f9fc45aef69241073c232a7f62641aa4b2d70210626941f282024fa6cdc73626787ce4ee1503b1c8302b76c74a8ec5303b74c4f4c785a79e1a09c1d522e9813763e954912edcee7f12222cd88461512cc7bf4e5360720c66c752e670626c29cd6954d30dc1afabd)
(br 188
(pk 8 32 0x6357aab687d62376383c66e334c13656c6d95082cc82674090f8df4a54edc511fe2696d6646a4915d408f0370907b6b5b2aa7c979a6cca74238edc52d8b19285acc84e34dd511f91a3aeadb641a4562da2d6217c66259cb90811e932dd308e10427211e96dff1a646835ab60a4f4138312f02f84112d6dc6343c7aa9d27c1a50526dd8cc1ee2579b86d41a34fe065b227154485064630470d234470608e4f92fb10662db825e11db4a0d53394b4bed6d4e224fb7676732368c84e7f0484e7f0d04d51318b123e6ec9015b45419c828a68169fc6f55bb6e27a75079fee3420831216e54cad757a5b53aa4537152ac47297c66e2ec888dcb9a9d62469fcf4c15661a816bfe924e89ca15bc51dd694a4a9d5ff1f457d)
(br 157
(pk 3 2 0x45b41f59)
(br 120
(pk 5 14 0x11a69bf08ed709f88a1889f49f57aab1302c7)
(br 126
(pk 3 2 0x920406489)
(br 64
(pk 7 30 0x4abf46d0a09b2f67b5b4994dacc6f23d6b85f013388a6ad6ea82496694f9a40a24cf7e0f8de9c1e04a9db61d8e0907eab5b27d7e3a627a0b2655cc89d49135a4e8dc4e1bbf923d349ba9c45b1301b73a8146e0f3f99c45351436391b8d008044732b32d6c97a4cce55a713d72effb1aad3f95a24271bf640d7f895d2cf16bd35467b2e34fe71ef129dfb4a59b1ab563bfea57d)
(pk 9 28 0x21691a3eb57b49f6658e0141add4a377107dfd50c4f4c7abf4897b1dad9dd7e3749a946cdb8d9336edc4c79fe48d9a9049cf7dab70c84b7408fd2932c4d0e11d50cfe63088b2227660112a6563b90856c2ae2ddacc6e63d5fa448d931b1ae4221fed9927724bdadd1f626ffaa5730c6370096b0b6e42ec832dda0d3643a5e6e05932b707dff486f6643d3954fe3ff6434ab26c7247a33db1a57dadd12cfe67a5374c0471bc391b3a93210bb2aa63cc6db96f8fa425eab6f661ff542399c4b31ebf49b1dada1cd331a2a9a63ff13054ea4bfe4874d7805fc11c3e63c1ab1989a5e9d7210ab3cfeff8a60d3c4cd94eee9ed954924cead973a90b7d21b4e25b402c38c6bf6ed364f9ff4acd2645be953a1d979b9c84ccb7e26ed289cb304f6f5a5694e05f4d2b729c057b469adc08f6e9e9036993b898b5f185a329ab6d9c68054e830894d8e00e96d2deb4b5bb8f6d5b33fc5)))))))
(br 186
(br 94
(pk 8 30 0x1366d719c93e9d0c81d47e4187d542b60c6da14c784e5fd7832072555afe63d5ea3f20c3e464357323f9d80ba6ca048672b50aa9da262297cb271ea3f02a6dfc651fe22fc6e0b6feaf025ad1f88c84dea9b7da04ca65f905b543e92ee5f86f6f960dd9b8cfb4fe03dfb387f16ce49fcf0ed960326fd15450467daad2990a655bf38f6799c951077e0e56a54dc5683abd47f6e871b5fc7f0cdef640f4ccb7c7)
(br 120
(pk 3 4 0x1990ac3078e3daf)
(br 92
(pk 4 11 0x25bc4d47e136e15b01282932b597306b1c636d)
(pk 9 27 0x2370d5e236fcc68688d0b1208325266711ba267ff2cbf0699dc7976ecfecc97e2350611a0e1909cb77f2a8e3cdc41b912578dc7d263fb38c5df82ce5ae1f11365998704864340ab3364bfa3f7fd4207e321167394ab5c6fd918b04cce4a838907b8a4cc4c32954993ecb06a845b0327226a9fc45996bfb5b4bf1b5fd5e16ca1194d4af50adc61aa486cf6f4d44986af6349f8daff3a2366425fe596eaa6e6185b53236c98dace36abd26671bf64066fdb586270da332427d26e2da3707aacb604e2e37d332e72618c90c08960f49b977fd3559a6dbb28fcdc0e3fa8fc6e9b0d0df2cd5b1fe6e9b6eccbbfe13bf47d410b76d098730d2a6964f9fdc41aabed234eaef6b81355060f49d28de1f2dcde2547e211987f5b893794119b5ce5e9473c5de22c3c700547e7faf37ad61bd09370e09e9bc6351f8128fe6a92e5d6677bf3da3775465063fe5a4cf6b39862342b2cd94959a4dc547e248704a8fc6ea86b3365277e1f5531eddb89be5b376a642361ccc4688dc32571b6e2fe1ffe1b8ea3a9b36e1bafdcbe26711f3fa844883f6987990718f3f854ee754986fc359b973fa4dc624bf67556bb8d294a5ba1c4a4ca1e221294136ec31171c73b))))
(pk 9 36 0xe0390c64a0808ebf3a84e0e3b1b28d67a6ae712505975e952bccedc3b7f2ddf41e5fd286fb7ad0696f8332f02a700e3e7c9b8f31fbad9234458a67f543b72a1fb4dd689b69899a62466713952dc07b643f5e0402fa097cc099356c0878b073f896d72cb3f136ed3a48dd0384b376b88827b36e0f3ed987608f18f93209e89663d26de8fc596b8ef3d06839c4f6f875a086193f809f42fdb884766dcb7d70588834b70688d556a8ff1c1d337dbe0c6c88d6f75a9037c0b4a58c7badb890780a8fcfaad4ab065b86b3d5afbc0258f08bb350c291a7707dbb0c21bd0120ecfb73f82ce5ff4a8091a7d1101fb20d026def41ec1e34021d8410be153646fc750a6d862419ec97f8b18ca3f469258f8331ac76701f91eb3d24165042fb5b0151fdb9fd9667665ae2355cb96e1e6d53c386756afcfe3343b0edd96c6c5))))))
(br 112
(br 164
(pk 8 24 0x1fb46c2e2096d3f82f9db0dc5540b0a4c2b161512ca37e954328ac20b2a0f5ff724ae39546e698d1ffa46a2bfec2aab5378580d956e92b42e4046d0a3c8c8e7161de3f0e57755867f123705a2b0b39ed339119c16a36171332553e2a89ad2227995bf33bf4760546c79b0242cdafd378dc8d27cc5ba5a4eae9349acd30b44598648cc9305a05177364409fa1223460abda22e4113b7904aaa780589ad6a336b90be98dc533b9fc2a4f097b1763b55f9ec8d2043c090ba5)
(br 170
(pk 7 20 0x7257735466639bd9e140d792df2cfd670084c791982b87465b805df3596762584a3f0ff8f62cb2fc4826dd3398f83a532e4e58c1f9fcce02570f2943b02a30ec8b766c306268d546fc731f3d12db56c536e3d5166997439a67a0d333f4e58e1305fe27f49d841f69824dc0179ec8b4ded124d1bb3ce5ae570265f62090a3382e38027225ae223ebb)
(br 174
(pk 8 26 0x2652eb8556e22da0987c249e545b56d273da6b682cc8d320291e9a87cf60f4456e07a9fa9652a8c2404f2b765ca3093c9dcf6518adad346adb6e900da551b4b3251f67f424b59d922d701711b84dfba67130ecb1d6ac5fe8068d3426d7de0488e9b07f3871e106f66a8e7450118d275ba8da4f2abd33ba2988d7193d1b45d91519dd350b52d822dba5351969e591151f94c4f79116ef557a63bc449e04f48a5ffc4b26c3ca5a326f9f09ff51ad6f23709750d0fb277d282576b714c4f4f29a4fcf)
(br 78
(pk 0 0 0x0)
(br 202
(pk 7 22 0x4fc499d6b714d88a8fdb5ed5d9ac2161a7747ba658e13b32cf19adc127fa5ba36c83cb755371be94b75283f27c8479dc6e9b09cbb369d89500426254ada6c8ed5571e38a7e4f45cde3d750135459c73dfbff)
(br 186
(pk 9 30 0x19cc719d6f970a9b419b90fd46f68fd6d4f2a85947e637161b38ab25bc55037e639b89249ba8fc2fb3d9605863b3a93c664bd2636b7b8aa851a619c7626dc5fdafbdae195c409b49ea32d7dec5b1d26ff8dc4e06911fd3e0f1b4ef62cc5ba1b0d9c6e169523409eb8136fa5048dabf02ab363fb47b1337b5d6a7b518865739719371c83294cca54bcc7c32964dd2ca3f0f00cd82865543f840f9fe549bf68a67720d47eaafd67c50ce32bf7125411cda0ad45a4aa8c97e4bc6b933478840bae0477ca8db6e242ec0906b706a4c9e8b9e0e44e2624c65fd09b1696ce3924f67aaba5888e319218104104fb413117eb5b41f2e5bbb81a533f9544b33c354a7f0963b3faa895bb7861bffd091fb7e14a8b2fea816494780bffb7a299efe5f94c72f7e213b8766755f6b88de8fc6d33d6ba1690638c0882a37788bfe924f14d3ef7d9)
(pk 8 22 0xab4e4d882ce4d1385a243bdc7bda60c9e0584b1396b88b3cb27f14f8947e3b9fefd86939ed363389710c82e9452cd331b985c46eaa021e718a24d290b44808de8c0958cd0280d18882b3657468254604f3b3e5b4d8dc378a679ecef88f4ea29924344d15112ba35ab7a3c02a3f715a6374d84b3d553f028fe9e331bb8f643099e958e7b1bb894a332452c9cb590863aa52e0c764d3f896263f8cdc41ec71ba94c18925bd1eea7ea3453b7)))))))
(br 103
(br 129
(pk 8 23 0x2a3085ed50a5d5a1ed026151f9156b1c2708748dcfa3130163e1a908b1d5a97053245a7a58da33467b58e299dc0ecc84e10aa5467d51f92fba015f9d946afb19b5b89703bbd2aa15489128b6f12e9e3f947a5bf295d8d27f19fc08f728c6ccdf9defa286dd3c2258efc38e374f08267f8a38f3f865ba2233b713d6b64f8965b9fc9f12c66fa63d436638e2a8f44b31e12e5634a3cd2de19359148a8d2986fc771a8f4c7aa1aa466ff9479f64e5fb0d796697313f916fa584fa0cd992effa47be589842b582627b5a6977bd)
(br 113
(pk 8 24 0xc34d54234173acc6e359c94797f7a2516deafc34ea34fe35857f9bd5390d24a1b30e3e6ae71bdb92496c0835de9e0df47ab95b1981db8f2e3d66afb7672694246db8d6676d0df6f5a50bbcfe25acd26555ce38f338de2f842b708e37f68b7afe5c01af204c897dedb937ed50a74fe631bcfea1c731c0e0d20dba755f9869b6ea90596e9e6d63463c198d0dccb8421f2dc044842eaac44b6b61ad8e3419d6d2746ee43193d00a5e4eadcff13806b4035e18dd5765e8d6a7069cb2c6695509fd5a97)
(br 107
(pk 2 2 0x14651eb7)
(br 111
(pk 6 20 0x177627f938d6a12f6dc4b4ea4c192cb8b6bf68d5e016f047ad1fc4325cae9365d8328f2cb17ed1fb9c8355)
(br 82
(pk 2 2 0xe5f967)
(br 104
(pk 5 19 0x459ab19b14c0e3b7eaa4fa5763825def2b2da4ee7f5520c9eb7)
(br 126
(pk 4 10 0x36bbc767cd6add8e4f20d540ee5)
(pk 9 31 0x9b147a654a952d97937f29a32e8f9726cafdecf13743241a1f0108e265d95cca51a4e7b84d3de36dba749a0265ad3db5e0898f196395ce437aad02eaa8fdcf14dc693717e05ff59b6b1dfa1e86e65490fb2f08a96e77e8a3021b92fd32a0b6a70b29df59e0586f17bc57f9b19cba8c3e9ab4cca0e012a8bb38e97eaa4faf902c751fb2c0f36b731ef7748a3e419e207dacb34885fa07639d85a784dad225f220f36b75e946ddb1c978fb9c7683071f7ae4cca2b7667639975fb2ded7e81f5c5db8d3c5498f00d1936b56afd2b9760fa2997af22eecafe251e5cd896bd2f6fcf99d1f515fc1f3bb10a352c76da955fb8bda27acb49cfa1fcff1badcce04710399038bbb120d47e4f7b477159eab264d51b4bf59ecb51f94c5d9b4835a9f5c4b29aee0cb2bcdf15681598967d65e08df947e659a5ed18ea7750e5e5eeb9b8479d9efd08a795b26aa97097de89a44ae52da5526ecf27c0e9d2b4e49793b144b5fb3c348abfaa552a896447c37390ba18960727c8d185faed7bcb84709950633977bb0aa6f85ba1bb9cb26aab3d164c614d26d6896cf5793e45fa654b84bef7885dd54d51af58d6967bbd6a9e3be5))))))))
(pk 8 33 0xe5e6cfa756ea8416a50a9c99708e4f9b5a59eaad727bf4fe09611b8a5f9690e9896f5be1a7424e137ad1bde4c3e2057976ed96591358b4d59e93ceb849b0777b2c6ea125e73ca4d65c08f86dcc3c5a424feaa1e0bb9d54de75282cc8ddc57e938fb6ebd3cd78039b749cf34dcee7f5bc51374add52573eb5c443e1bfc964e59e4f2ddbc9f3c987889f4e7f8126c7fd2998179b02efcfe79710859e6f7b7b23b0c76f54a84480835bb83))))))
(br 164
(br 129
(pk 9 31 0x1072d34b32a6cfa59deb2c66370915c0a26dc17af713048e92d5bb881f89c58142da4af2ae79b476cbcf2657709f2d2ecee20ebd840b5f1cab8af2a3c8d8bb0d828bdd4039b5cb486236ce1c8481d26e2310ade15dc42f0a32e987029d50e0fc6ec5a6dbb19b487775125613f5e125762d6e0d690c78d2a1b59a1dec45882dc5817f1a7c90f7c58b4bef567bf546871ed8e2f20d6983f5ab957a921b51d36d2b31582c88bb57a5f5a8ad460a7902895fabebdf90f68dabfe996d327b2e1d46315e9c98f0a37064488721b0b4b8e486df6d79ed2bcc5763304337af648cccec4cc7abc411bc66f215f0a5c612ec2749ccb457e92791017b7a8c24329b24b2c3af46e334b55e4b9a58f7b08602e7f19580b2b6a0549087556ab596eea1db2e1de642ecf2c88b2f39770311beaab815cc39dc45bb34f130b39a426bcd26e714b82f9b198f7461995fa82b22773299ec93c92eb4c1af531e6f6796a17e408164f117f)
(br 125
(pk 6 16 0x339bc2505906aabd3e89e17994bb2ebd596aed207599660913dbc257760c9f248bc1662692bb1e059660e561765d77f904cd)
(br 121
(br 169
(pk 8 25 0xe31bc6fbf26dfcbf33daf3b09c778ac4c66195ec2d2dd24997c125775185866f29951cfe5755454b46613a4bfdd8504a2bcae7e7aab1343974c8d4ab4b0849a4cc8a90a8f487691fe6327a870da559e57498d04b2cbe49d985f5421655e330992698939596aec38dd526ffd445866711f24bd89b0a96b09ec5dbf83cde2d725eb0ec332cab9e665adb249bd06cdebd65b0c132cbd6bcc4d5fa55c25d5c5792f5144cc3c5816d334b4b029163a69b2bebe0f4d216b5e31ed945e0ce48ff5da5a0f15dbcafd2c33283e5db8c25122e38da8cd97afcf612c3462ba5412e25793f20d8860be5493578413baecf6f951b9)
(pk 9 28 0x18b395733d5d0b5c425c8a60fbfa4aece5c4c67391b0fabb0f43b19c6ed315fd4450d0f92120d899f41214250db2cde0e1cabd9807c5bd8bb6277e176e53e04b897696f2a6cd0cf6cb614383cca12c339ebd5c9fc598f052bcbb0f78c2ec1ee78584ad876bbe705fb40a725638974ce42bd7120ce51f086379e3330f2d8b2c98baf1bb5765043cf4b60707a2ba79943effba5fab92a80a379e5d07fce0975732b97b03c3e7b924538c28ad0ec2333783f38d94f65d5a82d246414b5749d8755960f2ae12bdec336639ebe6cdd2a8d93c1fb76b5712ebf84a2f2cf4874c583eaf95bd4f615b16ea190f6afd50e87c9760d6b9272e9e69cb1edd2de7195c5c9b128bb13c3f24969a69b61890acbbc4c2ef9d36cbc3ec185cf6ca1765621bf9c45724895d92dafaf4de4f670af7afaeea3))
(br 131
(pk 0 0 0x0)
(br 169
(br 113
(pk 7 24 0x10eaabb199a4267b26dfcaa0f08456de554f09d65e33fd5856ce051febc4a1d8bb773dba8132ecce0a75f69c41596c337e0c61b6d18f6e74a86cfef21d9bc665da642098f2f69b7b55caf1725c2bd785c672d16abb7abf40aae7b4d84bf20950e4587bb72edc98b37cd)
(pk 9 31 0xc581f0ccbb0cc907fd495e738c2f3aa55ce360cfcb74acb5c593e07d6a65d69c96ebd5dce373c49e2ec88561e0bd9da2697d348a774b57e3b2b07f483f2f889c73419c26d26b925f892b8636b3821a8cbb7e93c441ec2736999d34762f93e159dda4cb99dbb4be4d597f55056d2c2c1b97e39671e8994666a385255ecae2bf897611d22bc0fd7aef8906fd0bcad463da610c8759e86c5e1f3970ed6b5ffb45710ed39a454ade82f4b97e3fe2af68c5322187445d789749addbb94209ebd477eb327d60cdabb689aa85017885e35bf58b61be5268a2bcb2fc2f3a976f60882a2dfa5f4984e0596957973c83e1c87452d3bf499410843afd22d1b06bd0ed76af38958a336a4e97f88d363cc2976899edbb7f9b0864ae96f07ce5a73c0518f8a17a8d7a5da5a166d6bc51c50fc22e4d38b26c2f0539750161dbf88bbcf093a6542e797eabe0b7a9d52d5abe4ee1bcd3905ec793cff7b05e9acf7c83f0b935b4dece33af68e25))
(pk 7 18 0x3699e9e0c692575d82dd596278cf2474d2c3ff9ca5974e4895361f20cd2f1602a7b16ca31dc60a12a7c38bb3642ee4721ec753c4f128ad9e93ea374e577f212f5519d3db57a4bd990e20caccb93d542e12e94d))))))
(br 167
(br 121
(br 131
(pk 8 28 0x2fc6672ebd5dab8de211ef483d0cdd9a984bc76bbc22b850e93e7d0aaaeaf2ca4aec5e62d942f8762f0af50eb165387aaf02d7c5d8394c8363e11abba11769e1ae4d47e7925cde5e892f424761f693962c2e332ed5f2dcf35b09cb0aefa8a6f4958c213dbd5f227d387441b90b8f7a4243f861d81709bdd9090f93f7615ed330e2d7e45df1ef760f43a4b9b98b15f2c327937a5a69612c36efda1c986b349e78bf8814bba3)
(br 159
(pk 8 23 0x3c4f08da96fd9b177e55a72ed7a0eacc83a9bb22eddcdf122b89f4e125d329659e0454d76b31778b1f0bbb32cd3caec5b4b2ccddb7d3fd40f52d3c1efcbb1d98b955a994b2cf0f8ac4f77177665382feb8e97fbe5ffaaf553b4c9567a855f14dd97e97525ea073baccaebd65b7fe459b16c1b7f5d4e6f038153c268c5397b856696aed9617d53c4177aea98877e41ac6597c9879e1d6f9d4caa72995ab8a1cee12bda5)
(br 103
(pk 8 25 0xa15e9dc174087c0ec39ee72b8cb8fdafcfbd2292d9900c98dd2d5d926a3d51d40e33cd2dd5dccf392c9df4aa62c85817fa418ef24459956a3bf396b662f05e1fa96959a49ce78ec6e57623d595b57c2b6f50be0755282f6a7845b357cae756f9665d8d0f08da9c17ea8ef24afa5df225e0e93cf20c5d8ba7725dcb897d7d23d26939e22c10d77f210d95ea043781506fc49d69f1a31d98a6f6199715b48ec9e15df97b5e01572f78966e495196fc1622d6a07084321f17c5db4bda1f559685627abb4b2f5252d24d199eb946653aad456696b367886592b87c3aa73babdc68fc7cb7a5aa1721554db064b89)
(pk 9 27 0xad995ae18af0fa56425512690f248969554a1caec5a79842c69c369661d19864c1d81e200b88ac2476aba57aeadf154acd2c4351cea35b089f5571878a30e8c8b24ceea5679c8bc2baaa8e93679ec3ec1a2c928e1c25c46c3b1b87624cb09299453a8ccf632ed371e5d262373c330955b37e5a7b4ea9fd2618ef161b9a67d0472b738c34f09636bd4d94f2d18b4fb300fc937844f51cdc3da6ddd6692f6956d849f61bd7486e1bcdda6099301d66f549a494176407d2563e809566e2b49a0b44b34bd72a59e49dc7add9f5ae3733bf166574f078ac667b2fe9d265fba875c43ef922f88ecb2d72bb1fa47a6ce23ebf7d312d8985d2634d8438eb64f6b87ea9b92d15fb5565ab8de8374feec023b330cdf41598f12d7edd8410b9d895d83783be9bb8acd2d522d7e983c57a42f98796590f60fea3ba965a7fa0bb299d0c6d3575015e80fa5c8f24fb315c8b2f4f6ca15ad567ce2faf))))
(br 129
(br 182
(pk 6 21 0x35d9e56a54dab4418bc0a6622caf237133de41a051b976cb8a578ef26a816aea37299e9e0bd2e06b67c57115a5b3eb2c09a990af952848ccbb3cde84f51dea47e571ba47e1)
(br 118
(pk 8 23 0x2cf2ab48bc1601cb349a44b294eae710954affd5f20965ad32b056e4c02475e8709f8ebc56ba40e4197a022f33ddca74f1971cd22457f97b52614d207276b456795e9a5953f2933d976871b87b0730e9af55d7013026430ec1c2a1c07f54da9cafa79a72cad2b093d85d6e5d8ddf32648d5fabe230a31f4f13eb9701e4c21d48efbe0cb4d3a5f086abed32ce595ea172edbb3daa76b0169c8b0d3c483725395c2fd50972e7d5eaa654f2dbef9e5)
(br 188
(pk 6 20 0x9b39693b851b9d54e2195ee40a469256579cab92e0de17152a8c72bb0465621a95cae212332ef4599e9e7b)
(pk 9 34 0x6c751ed0ba55f5a810a974d3ae2656cb293021329927eaf5ae9bf0863a2d6219a45e055f6eff42e036ead1e4843aa98a697cda950a8a93b707521e90d26f7c6799f0e9b06e90d8741bfd922f4dfa44354ea404f5f1c09924c232eb8563e96f94c88615a325c2b8502a99126925f10c2fa8374a248863b14dcab555d2153e85d0a3657569e4eec7090b92e662f75d0ead1d8495fe46d10cb20fc2a9d2996793f499e40b15bb5685d8e43e12d7ea1d0299adc871204ebc977cb912e1dc3a5f7157b94dc43b4906052622d2f8dded118543adf56849dcfac7395285cf28aa333d2ee5a71ca1ccb4daf5fa25813d7066aa8f4b7c87a730b4b1b8a09997a4592e05125ae2b7621a942c1bc927d4e72cf6baaaecb581b92ee0557f5caf468cb6b85b14d8ebd3b834a67486d9eca7d3c836e465f922aa61b54a4c1b69d76f0648b34846b7692f6a44f4be40ad40aee4bcff2188d4a3a88b11d395836d24beded77ca9ce5ec029ac49dcf21763f5a6c28a1ad857aaf0585c438517a2d1c8b8e557b1b9875c87a335d2e495db76a54f))))
(br 131
(pk 0 0 0x0)
(br 125
(pk 6 19 0x38a5fd71596f869b13e68de9f118f62f53c398f2ecc3aa6bd68ff55b7d5263cea494f56d1faf46e0b)
(br 185
(pk 7 31 0xca04bacdad3256cd326f60d6e936269d6592ebf55bf4baaa41b3c2b0ccb3725a664f023281c7e2625260451c15565d8163adc66299764c384b40b3dc5be0ea9f4ffaa90a995eab303b1d344918fd02a9a3f097e5a395f81f8b16c712872e82d961e3aa1d699e44588c2efd1bfc52d62e6c51d45ed7)
(br 193
(pk 6 27 0x5501cf62c1fb9d3402ca5511d6eb3492de5f7b5c86bd4233c2a5e43c999f6302e58ab2da3f11601d2fbb82a4995bb7e835521f67b7d2af5599180f8624ead5317128ad7)
(br 93
(pk 7 22 0xc5e90dabe545b2c9f9ed341ff91beab89bc485e15c525c590aa39243c9c134e15a69163ff08c3368fc2b373888c45a684cb409c4140eb30aaad96418dc3c0aba69014b44b61a4e66536142f611997514459ec1f5e67849ddc86eb551f9a5a5a7b61d7)
(br 111
(pk 6 21 0x16bc546337c814b2578d9f73d1b69d35ae41a4e0957e59f347ec2e5cbf6bb2e5aab3e61c97d466e04e2469b)
(br 181
(pk 6 17 0x6e325614f6f557dbb25d534b4459863b1a6576fd55a8d2720fe40a66e5cd2dea3f0ca570e23)
(pk 9 28 0x658bf21d781396c21cb4dba4f6b934c91435a914ccd3ea5bb4d39ed0d2e4a557e72e43148b4e235d8e7e422855da485f6f9bdeab7c18697733d2faf25b96a3f50a1cd25d90f9e07926599802bb23097be59e332b5ba8fea4e2cba5fed60ccf774b5549702e75981c5be9727b554657714c0e3bbaaf5761434db81738555e92bf53acc0f86691dc86df0cadb44cd0ca5cd33f1c2e243a81ccf1dc2aec05cfbf25f4845dafea5fa05399a549cd1f897e392fabfda076b755f102335fa6ae75981f0c1b05f03a2617128adf5a61e8ff15add86720561bd0824b9e4da0cb7bd4f689658cd47ea70cc8d0f460ef2ccb0a17418e2bf1a4f6996692faed833db464b815e965b4c4df692e45f165906aa14b4e9c1f29efcb24f82fa96cb5572efd20d47e17af152955d91997a26066c653b8597472aa9a04850d897ebd2a5d0db765bda6395d8295a1ccba34d020b3726d3449d2b4dbea97a99e77592b57c45ad45e39493a82c2e9b51fb0d966594e24e536f54aaa61b37a8fc5dc38cb242e04c3b7c36733409268c2fc585dd7a8fdbe9a37935a4deaacf0dc96ad9a582cea4f93a9baf1de8fcafa7390b810bcbaa37b))))))))))
(br 186
(pk 7 33 0x397e212ef87579ca8fd7a333892b0e1336091bd1825173bd2a3b57add578424c3ca8fe251775e7165088b71424f162d872aa3f112e8cc368942e6ea957bd95f2d3da33627c654cea35f92d227f2bb7c650b7532eb44cb237550a62d241f8283dfd02eb8172cd158c49ecf0aa954e750382dd9)
(br 170
(br 123
(pk 7 21 0xe56107e873d843b2ebd2987887cc20407d8cd9f465d8e0c02626ba4a94cc0256729b83d40bbf0d8e37b153b7c3eb30a8ad7a240ac27e204834a9f54a7b5e8dc0e12315d936330ab5dc4e4c7b76376397619de848afb21bd9ce5c22e2498d267f09711f98f51f8dd422b6fb16791ad3a153d84a5c25)
(br 116
(pk 9 31 0x154cc8ae62333266c083cabca3b22490656ee637fc3bc9874aaa535ae5711397b1017d36d6e1dfa4fc9141cf1fe54b255d4b5c7f9a764895c093424e7e5765625731e67ba3c3411157a9649484af72bb27f65673b2a8483af4af2bc47c4ce57b2b944526c74a9f44a1af25bb0e6b15f635a0103a69ec251a5844d85352633af65e0ec0d527c2b370adf4aed70683cfee505b72dcd35086781b711256a423312a41b84c23b8708dd93be7a2bad4627d49b884acc89ea1c2989b959ea9c226d5b2bd7846154d242a95a87224ca0a9a04317b6393aae06a75cfca06c98ca6e28f22d71f0dd11bbe26e52b9c82a84ce7d664cac22c6beddae220e508141e04fa4f974ce22a904ac6dc1257af6b95fd9ad968b51060eee9a570c70b5c3b7da52d467aa48d26c733855ba25620707962ae1f12fa672950840e570be18ea8960be1e4fa4d4733b32c719a68562cba011942eb9633632d289d027fb1c88e4d64b7945895bee0c6b6627f094244f4073b32a84446b4eabca525a06dd620f394dc138317)
(br 179
(pk 9 36 0x4bd26968943e97d7a309be8fc17ca3cb4de6729601683cb2cc8d2c4a4baf5846e144b9c42596a756ea3f6126d9d56050f938ca12bd810cb96312bd40974cae229b614b4cbd64128799d8e29bff0e1b84999bf9e5d18f0e5da57286f1265dcecc99f0d859e29bfea96f92f2cb1cba2cb0c9798732e2037a149dc5986fa51fa7cc326614b8afd13220afc42897af4989634cfa4f83e6c122e72bc9de5bd6e0c0963a756e0f5e85373d8122a0a952c95dea7b2e8af129b2313b47ead5e9104819683b12fd07b164b9dc13be22025d24b3b09ed991bd58feb1a6ccec71a629a55ff2c8265ac21180bc8766e5d1107c398e4f90e76ffb16a92eb7d5a9b3bcba032d3e83a2e49829b9fa7f0f03cbadf62cf6174d8dc2b7a250f6c2a74a8a6f5339244a3704b8f0f4b627aa5a0904cb2b1d1f92e14e1c250107e71650f762ae589ba9c66b372491996fa3fd7)
(br 169
(pk 7 23 0x6f614b4096d44351fb3d8b57efc2b930887821dab5fb2ab04af6b13385c62a7a92b80a8728feaa96f85ccffa761292fcb5c4a9af15c3ded30dfc57a72bc4654b28f88b01456870c85c2527ffb2419c35535a4bf0e937161e0edcee4b89)
(pk 9 31 0x2dc2da8cb4a4baac2a7b111965a528c444ad0fae6bd39afde5b9195ce4e52a1bfb89c8532c3edca586796ceb063b5796f860fd5a036a52d5e9582be29703d5c2b4194b0e05ec81e2e5bbd947e625b895360392d32ce70c6faf25a7ee78962e0fdc84bd7f04af66ff3a4dc4afa7b713621f3b84bc2b2d3944b5babc7615e18cf841e1972b0fd261879476ad0bd9b1097e20f0b652cca9b770eccc1d41952c34a766a9c61c08e171daab5c74699f58337adcfea5739dd8466c37b00ba548762a70ed2a15eeb91d3d8e6dc3b7f1de1c77d8c97a8efbe671166533e9566e7121622a58c92c896a5e7d49dbe6565a4d0e92a1cf1d52897f293e7f1ddbcce71bd73aa88894ae2b87b44ade5aaf835ad88b37a499ccae51128fcc2ce9b5eadc12de39c4958a67652e1439129b871ff863387986c2af1da1dfec554a3f0aeb9aea3fa535ce5ec5725a2506091d897f43b778fe389b0ecb1af9683f1cecb39ae568718a94a97f2a5ae15ca5737)))))
(br 163
(pk 0 0 0x0)
(br 129
(pk 2 2 0x6e1233)
(br 105
(pk 7 33 0x24a28d8ec2e499b7fc0a121714d575e6761806f466055d947f84450a1287a726d26e27f7f824250f25ca73bc2cb44995a312f71650ca2507a5a0ae86abeab3032bf0a0e094cb53051fd3b2fcc8ee6d467b54cca0f5fa54880ea9b902ebb966896d88a854e1dfe94563931)
(br 115
(pk 0 0 0x0)
(br 188
(pk 7 28 0x729caef6ff105a7095cacbd2ae23b12317fb3608c5f49bb936442ee5a0f5f99e159c0f091b576367e84a8afe096f26d2e047a728fe6f08ce6fc315ffa12c4a3e33d1d8aa8cd4a92656bcd)
(br 179
(br 182
(pk 3 2 0x296979d53)
(br 192
(pk 6 22 0x58d1c8b4912b0c672da485d5e09c5390221c0bd83f329de25ae4f7292e21a5ac72b9dd9ea5)
(br 181
(pk 4 9 0x6e1c051466ad5528e8fd2d39)
(br 175
(pk 5 16 0x7befcf113d99e541f9742a590444a12e57fcb23633b5abc132799553)
(pk 9 34 0x4adac73d7b06c2bd1b4438a37c58b04c2bf784ac194747e6fd8d6b16a252b887ce220944c97e9ce574db1c02f3878d869f785f3785f94ff2cb394ec182fa9d9d8e240a9b619d94ef2096c1b0851f1259dc4257637b0629b165d3c83d271161ab3bdca538512812a8ff9445c98a70b142cb3d181e115adb4d9617785d2da8ccea3f3075f6182602f381e950b9bd1586cbfbc24b32409274b98444246722b09fe571151852c848d9e42e4bded88bb117b1de145db0e9c1325158325d26239e0904c94519825ed8451e9b2c309e26d9b029d8259c020949e1f4aac6573f56a9558caf699658b2e83c2b24019336492c7de21974b2ffb1121223fcb252e8c939e29bfe1fc8d38270e6793cb1ef3bd6554ef0f04a5319a6c935d0a94ef6539106709b130fd8921578a65d548cdceae099524f7e5a2d7c42cf165f24f6ca010492788943e17b131ce430aa3f53b478a60122df04ccaee12493cfc4c5b38177c1f92584b352777e8259408872cc97b7285e5d11278a6ffa5aef67a9ea62c40dd4cbac319bbc12ce77d89265413875498f6f886a7e7a51bf4e12a5a6faaa4ef68a5ac8b3d65e096a50e6567a55242f23)))))
(pk 4 6 0x7369b9c57a977bdaa3)))))))))))))
(br 151
(pk 0 0 0x0)
(br 149
(br 127
(br 118
(br 103
(pk 8 28 0x4e93bd042f8e98047afa63d99ff9a571e74193aa562e30156bbc77d685f7fd273fa5b9a8a4d554ac9864fe4f3a80790ad5ffd272e0e49a8f08e580efa5a9fd3674adf68a3d8d0f4bf75a688b3e80ea3f7c77110f857bcaaeb19697d6a6d9931e13b3d49c428d1d43edf31ae5340eef71e39df0e638ff6f847ad31e9a93af4fe17cfa69c684e63fa8dfebff8461ea18b9bfe674ab7d0b4a869f92d839d88d08d755693a23952adcca689f98c3fd3750c44b8f3b77e93e97f5f0561c9ddfa992d81c9edf6954b1d26cf6d84fe82756e9fe72d2676f8885405992d43e15ffaace9732b4c67febc54d8c9c1587136be07e300e5057f5f11395432ed0e02b8f45a7)
(pk 9 27 0x3da1cb3d4fca5abfce9b204c4772e087478e4ec171d0e3ce6b47f9371d52d6299646d79f5762a886e55de3996ca0be73b61d89f24fdac7e145df9531f24c65ef6dcbf4bca7e562ce572e5cc78e593c72fd6e2165914b5af7b40ecb7a8bbc71c7b50cabad4980e7f50a4cec212ff96a927719272df8c5f5893eab0e3d17dc86289f45c726d7871edb9d8e59c735337d53f695ff50e7ece867337bc7239a1c684438f9a72076f8935ed4e80e50ed8e794979df346ca69968d118a110ba6476fef89cabb1c7bd8feb089c411e75fc8adbc72dde4c7eb08476cb870081ce393549d069dfae86314a956e41d1f0ed2f01ed6ef1fea6364420ec2ac6bbbf4498d22c02ca2a87576c70cb398de56dac5d6ff1b6af7b486729554c7b6bd47d2bf2ddfeeb7a81cbd175596eeb7b4fe7fafeb4a98be5bb39763fe583febc3fbbd52fc5f4abab8dd672ad498429b3a13e0becff6cb1778d5b9fee2b175f29b69d4d75817fec2ab175f29d75fde4d177fa08ece10bda17396b4afab3da67db36fbcaf93247b97bad7ea3be8157f870f))
(br 94
(br 109
(pk 9 23 0x3adfa114d7724dcb2a57d50657eddb94ceaf6f01d8d4dcbca737d1807225dbbadc62ff1c78df5546fd296e528e939afa649b76ad49df41883a6fa81ee3407f69cb8fb6635356202fe2e317b60c7955e676df59b6bf279b6e4b2a5a8ceb22aa0557b6ded9301ce43e95555b99dc635e3472fd7731afe3bb6e9ecc025bbbd6667010dffb5fd6a726997772bf8ce5950eebb14ccdbf50e93211c88de0706ebf4795e4b08a54b2e9693252dca00b79c7a4c7c5faf5bc872354af00df8967743fa8aafd6fa30bf7fb9546aa9ab717156e8eb326fd50e3ed68ff6f005ceec312e9adf1cddd7edb6421d640a8c023f88f8c477ef165945d83b948309f2ac5b7f8cdf3bc1e9952afd1881296e551e5e010db2f416bf5df344b38d376ce37ae3877e3cb164dbe3e4215f27c619b31bd8b59b7dc651839d407db113f53cd32665ef6f781f49b132268158ce9bbdb6af33b1d969b52facef1de066d8c9)
(br 112
(pk 6 14 0x3bc4fbfdfbaf8ac6aa75e58d331dde65c076c22c75cc23663f85f3c84eef659b2ab6e639d98eb70c9e53abf12d46fd55a7)
(pk 9 38 0x1ddc4dd8d0ed4eefb9a78f728b2793fc4efb4c2e419b54738d58d31c9f6eeff3eed8447c93cb0cbedbf9b7fa551114b65d6493651f6bb58f28eeef416aa80565fa34c2ecb2d5fefbbf0376ab3635f60777a47ad2fa66d4264e26d77add26504febb4e954d6ab3fcfb5e72b38af720117c93596f9b45db38d61f65f21223f258bd93eb24cc795fd6327b4adb1fa83fdc4d6f6dde7d6ec9f0f9572dc841f995ca7165ed47fb6e4c1f6758aedf6578cbd44b75cd81f7e9f52fb1fb3d9635b769b12d4772b90994b2b3b52e9e4fe19282eb5f989258d58b8d0990caccfaf57598fa31ed3b57b7b1c4d1968f569906abdb4e896cc8ec6dd1ed531b9e2681634767f1f1cd98ff3da343c6d1ecd832aed2a074d1ac761f55a3d6f9f78cdb7111eb00aab6cffa316fc6037e3aec658dc87cc46d8c4f1eb93fac6c658e9cb1f1a8d7f2a2667bdaaa338cebb08f58fb9e6fbf7103ebb37988e76c63c23d6766d9c8d7343b236dc634d64688622aa6d886c693f07fad4734bfc09c9ed0cdb9674f7b5e5f9c6c6845fa1e808066dbeef772fef4931f3383eb683bbc145aec9a3235a5f6ec3e0255b7138de97bed4d8ec194dbfdcbd65fd18bb77afd4667312c5fd976385)))
(br 82
(br 120
(pk 8 31 0x2a965342d2810c9730f3288b3c2fafdadb767231658e4a3cd3db3d6222e83b607b9442a312ccb39116912d9e05dbeb1b67f550acb395fd6954bf3f85393fd4a773dbfe57e359967b6e4cc6805fab156864ff2e75ed9005c7a6fd783d5ad623a6bf1707d46eb393ba4d99296cf37c3e7751d515b56c84596fb4b27c5b85db1bf5e2e52d0f180b8d3daa4ccb6e683665d993fdb6a3889edd057e504fe1081672bcd36e5790dbeeb3b88b3a85547f6692ddbb248d509fc2e49ffd4cbfc72dcb177332773586b9a6ec410df35d7b1cfe3e4d3bb8fecc68d6e4c7e7d33a5f5fb1bd0438d977212cc90b64bfb6b1391b204793d25d6e422277d2cbad0b9dad25ff634d29b5e4d722e63472b700b41e9943edd5acc4eb4088b8dbeb10dca95a1f7d9dc9b6b393abff53f7)
(pk 9 24 0x19772efdd957b6a3ad435c9878295b3a7ee58adf719f76a392f49b2dded3d6bf6659e1adbe3970bcd7b9feb5fd498ef9eb71fe029b7e39ef6d893df89569a71fbbbc14b38e2fc49fee27627913f46763cd369feff88b1acf4f82af7568082addad94167afd8e3baa2823b80a5668ec4cbefe754ab76cba132686b13ac54697c6cb1b26f784b55e3429b23bb2d46e5dbb3132bf0d6a0d571008cbcd3be54b2e3069df54113adadc9a5bf4137fdbb4203690cd509b2cf4a9ca94b9b2d46da7fdb649111a58dbbbbc732d942dab127d3553c7871fa7ef5d79a588b58a48390faf02cf719fccabf518176cdf6df290e76623b90675cd7badcc6b487f81fd7b9b5f4cfa3f4d6ab673df767ee5879ee59399319c6b096594137e4d4b0da2eb751c8daa39735e78159fc493c76640e987856384e63e647d80fed531eacc7591fe84c76d1b535255543c61cfd58b7402367b038fff767896c75a80b5e0fe33fb94ca6243aaaa6ad6ff7805c609d18a9baccee2ad92313b1f))
(br 120
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 70
(pk 7 26 0x9b3949afe035207a220e6df1850140ca94ee5d6c67c6aece54bc7f33bda9f1fe5799c3f2c7b54216b46dd78b9ad80d1a4e3f8ce1eb3b70ea1e05dbf528db61165eacbf6dc98edb45d89e075092f4a87d27ff634cecbc72cfbc6279)
(br 78
(pk 5 17 0x33da894d51c43558881e13c5ca2581f5462a52be6cc7b1d5aa3)
(br 92
(pk 6 18 0xb750d572158aed966531e7f09638bbe2138aa11a17b5d69d2e6c71d33fc76da7f0a54e23f2bc9eb7c0327)
(br 74
(pk 6 23 0x93d4ecdb72afcff1b6ac4434ce51dc98c66d9976b64f89e8c750c3afee554b8d4e63db6047947b5b13d10afea8ffef328ffaf5d82fce8e3aad2a77abbdad93eeb9b394d60ce38c527)
(br 90
(pk 8 24 0x49c0a743aef54d47acb3bf6d54cf7f0a59d281d52d2316f9fee20108e90f7d607ef12ce3f6df50956d53085549f49cd80c89af58ccbb2c210bea55434e98f6ed26a171b72a6af5571c70076dca1f1ff5e7f26f2c7fd4d7e25a1ccaffa68ff9367bac7f892ab68633a64a89e3aec4d5d9fe71227f72aaaa6930858e7aa4edd42ce09f1ddfe5d02a9805fd356663329cb7dca936399c02677e91a9aa56fb96dd2712dd6a159)
(pk 9 27 0x2fd8d017f115aa4c9970a2d477583cc79fe4983d5311cb52a8422011ad530d73b358fd8ecb51cff0a758442cd81eb7e5197ab1fc068c0faa43bacff910ba97c9781ca3c6349d212e9a8f4cbf1ad415befb54d8b0780aa9ffb6269ca9c0465ce5976e0ff1d51ed6587ea9fd3e5be386562d6c7f118703f90865a4c9fb508eb7ab532a6af121fe95d6e301391a08f4c03a412e43ec6a9c0e333ff015f8bf4218fa15cc03522a66b319d6fa6db22019b24d7edb12e8f45489c471c9b7fabc33e4c88c6a9b1fabcff5f83cff963f80afdbb3fc2fd50abb0150ae34beb16340eee0fc9e55fd811777dd4d56c65d4d8b55b1ab17f2a95217da0550a9c0926c750ae60c6cb5fd54f8159624421dc9d26d53186b36cc61e50c9997f66a2c899498132e9c0a74c635f7cadb6c8a19351ebb02a6d2956dc03f9576db52a8eab1903fd47f6daac49978e93b386dfb58efa70e3582a745aed895505f0f2bfaca8635b1d2665e8552d243e5a6d4610f1)))))))))))
(br 121
(br 131
(br 171
(pk 7 24 0x7e9bc6ef4d95a83ef67ed12c8379e2bcab89748a30dbc6ea46983e5dd51cf4b30d46f20b97672a29f14eaabf37a549f2bb6cb38bf718f4eb1964ba0fdf6b52c6afbe62cf71f926eaabdf1a1ff57c4c76a90f9fcf607bbec5a4a8f596ac330d85f6ffa75ed1dae942f24b987ef66ef)
(pk 9 27 0xeaa2aaf653e2dbefb34b0e9bc41e901e9e6a6a5b3c763e31607bbe82d34b068fb479bc3a75eb3172a0323ecf6933b166fa32459b743d34365bf5947ff4ea97d56bf67acdbe7b2cfac2de2c9f0ead60e2b94b5157a29bd860ffda78f6cb32fa8b2b63ea2b590697c17bca75533dde4ffb5ad2af537a481c863d8963beaaec1fa9b6c1ffbb51c5eebf65b44c4b3c9ec1f41b1637b3696d9869c436e8d8c5f586d89874eaddc69defd7bd8c1b87e895c07d766f962eff4a5abe0ea0cc3b665bdb7dead2790dae946c4c30b82bbdea074e8ecf6f70f81a3dacda5147dd90a77a4bb6cdcb22d55cf69559b0cdef5038c3fb1d3178d679b7447b0d6bb45673dd3eef13bfa16a81f33bb27d57af71a3663bdde437142c713f366c9de18a613e7d3b8a0837a356e6c1469d792e9681476bb3f7dd3a63bdde47f87fa58aff71baf6c84638fbdd8f4f71bed98ff8f5b9))
(br 167
(br 103
(pk 9 30 0x32e009bd1ad4bb6d83d3a51ec37b44b229dac663f2eec93e0fcb55f3aa989e896070d7272ad9731ea6b8acf31e4f91525536103aec37a105f1086e7658e6c03e17207c5f4da8b3ce4bbe5c5dd2b0ea85dafdfa10a842fa6d8754ab14f6843aa72a53b75b1c6103478992d1d071feebf75b8a29caad46c76f037aaebc2c34b98ebf50aacde3b57cab9692eecabdf41dcb43702926f63b0d6601a3d57d1caa3589f5d92e2ef0a94bbce1bd1a4b406bd5312cbb25c49a427f5c1f51ad49f8175a34c3451b5acd3245d914068ded51e4c89e6f87c6e47895a3e227dc984c76f2ef38b537e92ed134a499751a98b4f480bda271174abe5a51b08a65d7b4de4f4b5a3d5351c137d13c6974296e3428df54cb76c75551dc41e96ccf426a993ea5b30eb51c17dbba37d4b7092da9aa5eea56398f50a4f5fbd)
(pk 9 33 0x438ed8ee869534a44ff4d0d7e2581ccaecbad8b9229d641bc86b565b162d6aa9671e9646f1751c08f9a1956c7e2fd54f9e556a39a59757cd38d53ad4083f8b3df2cab370f397258b52c8fee98bbec9d96512d5a87be8fbd6011bbadd9bf1bedd3328f8ec073dbe9771ebc664368ba40eaa46b8974245dc3a307c1e3f55f6e985d8d7a815fb1fa47a95af32836928761d1956d531bdf75cbf3798755d65d51965279c07b4ee7cf165473e8b205564fc7663fecb3dc9367aef89712fb61d995e72d712e8a968dc09955f61a84c3a3599f55363c1f5a804b204811faa07d983e4b07f9702cba1810fd2657646eeb12cbaa9e261656a069c6bfb5f401219cad5a641f5519567166ecd7695ae1079cbde98576012ec9e80789cb8ad98bc331e373784b0746cf18b1f1b906af09714daa8398d1ae6bb36265d67f380da9b9d4e7d388fe38ab8e59e2ce443634ca5d03bacd0cfa1ed1146a241a78ddd0c320fce4bab562c9f3d85db902dd3008261e51b433f6fc0feb31eac1b5e8dd66c7764768aaf513dbe80595cecfdb39dfa87a5))
(br 171
(pk 9 37 0xdd7fcf20d62d5ec32c8de492421e7d2993c91a5d862dd46e676fab87db8f74b5eb0cbbc215ff489961d7c76c19646c0b2d83f00a4da8bb5aeb98b329774457fb1ff6b9b2c76f52b6caf0509a760d44df4b8b596bc974b1ac916485c1b5d8eea4bf18bf7c2dd58d6a615d9665450e2627cce92a37f9e25a4857649ed617365d2d2db1d42cf090fe3448f01eea22d240a9204df5d31d47d5cfdc72d53e5d67815cb1659328da8f59ec121aa469f43cba655095eeb8a3b0907dd6b554b0d5ef3663af0c76c733b7cea9206d5c4b4aa9d8fc85835a9862124bdc16fc4bd521c97120153b93dc5cb52842aeceb62c2689ee876184d9cd802f60fef115fdd6abbeb37b4b37ac4d8b55a8e6fe3856dc4bde5cd93d945e41946cf7170cc4cdca2b30f0c68b3a53af57614f470c3821e2fa5837422843dc6848f658e10207e9c5ca2c7925bc1f54b7cdf8300829bd1427bcaac7dba3)
(pk 9 35 0x374656bfe975240e0f45afebf7484e22c9f55bd4b27f9e5997bcd95dbb023dac2058b6f83d116f515c6c9565165444716b46a654f5d67a262d68e5f24a882b1cc7add2c81dea0de6513251673d863fed1d887f15345842e2387586ccfeba5b74f661af3f65a4bd38ab2586af5982a5e49514becb8afc22c6899cf6a78a4b9b8f6828860fd6a791ba5a4b925bc0b1cf6b352c7b974ab2af69a43c6f4497228537aac960da88052749d83b0251d8f79fa951dacdae6f2d5540fd804f6b3c69473dbd4c5d9f58ea2c40c500f3745533afbc764ba5b83678bb03d0d848fba5b74d8671eb3e9571fb1d0e0ffba5f0966e55095aa0ceb4bca3d90f3579751c3fd57dc9e55b093c9414d8646e63fc225b2cdb61d1c6fc72be5a553fcea2136fad662c99c0bd7e924ce12c7de014f54d666ee347ff5825e1cbdb744173af6dbb05c976a19c4b1acdf4547c1947870f2a9fe9b5798f56aa12ace99d1476c72ec283e0f3781f0ff713d6566cf6dd5b9))))
(br 118
(br 131
(br 109
(pk 8 26 0x1ed7ee2af61056eaa52adf7aa9f2cfd1069d735aaa06dad62ab7430343a5688aabed6e0e51957a8aae71a2be96f946a632fedecc1f781a7beb5901ff6c6bbc0da2322b83483af89beb650e564adeb9a083939ee6aa61095b6e6526f595b858d24caa3210afd844bbe9ed8d224be6563547a59fe8bb6036b5deabce553974b4be0d62c7dfeab81ed16f8ab4ef67fb069501ae5560addb7cf6cb3fc234e0e4ab1d967f88b6955e3455fdfa9fc4f9a7df7934447263e713df6ef00b5a7acdd651f)
(pk 9 38 0x12796b54be790cbb2913a21507abd3d911153bed699fec70abd4fbd2177d3456794b49cae765f7962d7d94f33d538db96e2d9f6f64bc07795ebdae4cb5ef59ed3dacfb665289ee68bb0ad7b33f658d4d696782e1af525db6f6a5f3cb932b1eac7d88947758b6faa4fe5ba783d778558f55d6654d7a81eaad26af88b32b4e35ed1f1c59cfedf6df397465a8cea2b7dde1ca8a84ce5dad3b579d6a2ef1f15f96675d946a649d38cfce236a9d734ebaf8eba37e1126d3b767f7b5be1f3973b752ab19bfd65d636f4298e068501fb2fb20cf6f5b10b3facf5276e906b72e89e56e0dba4d0b44adef3bfd4ab6302f3bac1769321acefb7aa4e795787d6e247a247b6e190d5e9b29d6757a4db6e29795bd92f428f5cbeb2b46754dde79b5a7996632b467bd49d4749aae115312f07ad5b823ceabc637da7c03b1aa77795dea7963f65d62be5ac60fd836da0cad9ae4ad1cfeb0695042ba9a4dbd28f65e57fd855cef5b10f))
(br 89
(pk 5 23 0x1573405960a950f6ebd5a4ef695d6359e072689069d4cad73d9642a221f)
(br 119
(br 173
(pk 7 20 0x775d8670d1b95a14ab15ee7532e915a469c56d3f381b0e0cd795af26e85449c613ad60c2e67691bbdd5420c885cece4a152c0d1522bc8ce7fead846bcea34c1cb53299c2214321bbdc1506b172e49eb55ee7c2338480f48839fe22d4e11fd7181ebb8152f6ad81eb292aba7388d8aa63e1a65565699a4dc0ffd24dbaa957a29e4bf1960fdc3b176ff1b82e3f55537781)
(pk 9 27 0x7a9ffd2ef63876bb25d4e0840564ca150c956acaa6902ee53f3aecdfeb51c934f821938d9a96385ddffb9ee2ec093ffa559c72fb2613b3266e7bd8bfc5fc51767671cb7654758b0623825c340d4fd85bafbe23fc097eec90623ac4cef7ad31cbb00fb99d63cb876f23fc1fe739f7ce7c69ef523ff4bd4e36a2ca8224f320f0aad4f7e7ab03ceed3ed51c65eb39f1c752ca8ecb5a92f764cbfa3c927eeeb121b849d8040777bf0a0811cb3d505b6599cb2c77b44583d558836558ae884c8fa4c2d92aa90249bdb9d477b4e700bfd520f58fc1ff6aa8c9c6d49577d89275646bc072b464048d24d760efbf55a17aa349f2ab1e3b63ab62bdc7d31e13abeaa4f9d040bbda4cccb64fd5a31302ef01efdd6e76351a75a5ebcffab404d233271767fafcaee3758af5daff2d5675f645dab79c235537739765edaac7c2143b5587))
(br 183
(pk 0 0 0x0)
(br 91
(pk 6 20 0x28aa3fc3f0a8e5b9dc3fdc32073fc4493d5ad38f896e25150eaf2dc2ef6afcce573b2bd15c4dc17c7db13ded9679)
(pk 9 28 0x1135f4a7c45bd4d2dbeafa5f54ceea73fceba46ee2686cf0ad98f6e88a9ddef5578227adaf5cbac7172cb20c9784abe877434f073c66b98fd2f503bbea8457aafd7a1d276a5d328eb637da037ad857e656fb5cab962b55fed1213fa4ada9b7ef4ab5f13d533eabec2ee5fd3f1bfe1422871bbd89f4716fc67122c7e75613fcba65088551dde4bf1ca3b1ec406af4f6876b6b5b959338dfa729dd41aa2539129f16cf026e48d4a8bf2d747775100907356a55221da8f3dc410294c653dea8a6b557cb62353eb72dd27172a185d37478652353a45bd51dfdf1a0504cd26d69353f8e3901fb15ae47d5784ec1fb95b8ebf5ba2839d0c46c420c895d6a774d62d5a7203ce3088e903bfef6ae833de0cb1c19a38cef73ba9c9e0701ec6ddeaeb00fd8a5ba1e34adaf3165796e0ea94aa792bdedf758833be91dd744189f2ae5ea617abad979ddfa0992de95baf552af03349a57c9ff781df6c6b0afed4085a4fd175fd6b0b1d6e6162ce4fabf068098bbd3fd6e7d80af445d1cd2b7aff70e415f6c75fd6891441ec78cad57bfea930abf3a1c3c770dce40ba194b7659ee77bdb))))))
(br 109
(br 131
(br 99
(pk 7 19 0x4545fa2ca2aecdda8f0e3f9c359fe20927e96676d8bbad06516bc739ad8ede514f53e17e9d2d5c35b3987ed8e27add658297617c3c0f20c45babf4eacc195da8f1a13e8de4077db1a0384c6e9120e4bd57e9adf22f7aa783064319ad2aa3a4acd267f95a6e6f043966707ea6f54eb1a97)
(br 85
(pk 7 21 0x2fe88694b01b455353fe8446cf63f94ea2a586c7ca36f07fecc2bfef1466c143e1b7eca947626187cfab33cabddeb72ed9786c3cef619ec223f8307d471a4db4b1107e3066f3691eba586c8991f27ac6e2b12543c58e6d8312ed2d621b592c45f2b4b1f5eb675d9081f07fdb5bfd0de9c37feabb9)
(br 71
(pk 8 26 0x1c807eb01e9eb52a1725fe72b70cc33ab72ecadaf26cebad8a6ff780e7b6f3af49d44dad4a917bceb536346539c893766599b81e83338c5cbe41a96d2a72cd465d83dba41b6d841c7f8c2f66ee432f5934dcb272ffa993f41edb110fcc7053ab76a62762e34c2ef5ad36546cc2a9a2d19a52ccecf4130eb7ca65241f83d1baa41a077da55eab37595a1b26d3a0dbaa9b1b5f00e3be2a6c93faad6ec73eb755f5432dffe361f46d6e1777e18349754df6a3831468993748a5471e11ccbbd4e732add5aaf7b3c9bcbb08aa6ef4d2ecf78339c0ff06ff7e8676370691e8e3ccb9fcf66577a9e4cdf3f85f7ef5936ccb9cdec1a6994c1a4d569a652265bb8aa3fb19428458d296a714cfea0c671b8e79d8320cfe38f0f1f)
(pk 9 24 0x26a9d23d518fb9a04c7d4b65ea295c207f380f03f9f0bad537227a03c1a92f5c253d1a8d88c6dd2fcfd9385b35bdb3ac52c7c1fa993ecba54e43ce41cd6ed89a55a3c9f0be07a296c21269be0e7b3fb9c1fa98d6fa1355cfedf0709d275fb9dea0d6f1f493c9af1a47ddc7b479216961bcb66dc986b54dbd898438473a9d27c233d4b1354ce46c93d1bad0dfa754d27359fec72b6bd2af52d7de77beb2f06e97e7634a334c5cad0686ffc234b7d1cec68dd79fa830f39f7414ebccafc0f3751ce87f01de5a71359a9ddec21b67b862aeb452d452656a4c7c497951accdbf49b269cd6fa95b860fb782c5124ce935fc57db7649a2af8c63664e32edeffaa185c9754c1b831cec18d8f2e5452718c146b54c3063e72f3141a176959bbdb63ea88dd7e93bd457eb27dad84ecce16355f6e1ad9bdb916a6bb))))
(br 123
(br 122
(pk 6 16 0x31a0ab3017112d4e7b3e8fba885bea99211972694ba26647e4ee700b2c280a3f2d8fecb0134c9daa3eed9247d83fe9416fc2126347fb3bd)
(br 126
(pk 7 15 0xde37bc807aeff8c1f0201c6bfc03440fd14fc194d73bbc6b12dfc173fc23bec5289fe0ff7b893e0f6be58fe24127f5beb735b2d45bdf6c681ea90fb603b1ad727e6c85c1702e301e8bbcb98fea3147fc6f6f0c8b53)
(br 98
(pk 8 25 0x957eb9c24e652f86cc7e23b2a8f465f4d4ecb1e46fcbbf07cfd665cfc744bfaa3c86dd69ab1aab2e1fe45f73627878b1d53fccbbadcecb0a1541c28320cdffb5d2c1e34cdca72287ff49f079a580f634a08d87daf0e32f960269f4d4f199370afe06cb75ff3aad34fefb0ba88c84fb65329adecf4f66508e4f050411c78a3dbc9fabef5491bde78ca2c39b34878ffdc79538707ff1b2d8b61956c9f0c9060f32f8e9f68a222c71e931b88f1b1a7bd71c6fd92aaa3d3f68888f83e234e317cb9bcd312b354446c4ab3437d332e4fa5f759641e906223fc7daeaa7ad7c234e52fa585992c6f383e27d4e71ea8a682a9597fa4a2ccb83c1fe967b7f3f415249ea213afd36939a4417b76c0a1fe3f241ea9db6a27b4df781)
(br 117
(pk 2 2 0xbe1745)
(br 70
(pk 6 21 0x5ee350b5ead704d35bea93caa6ef050fe14ff62daef6adc3e5ea965be35add99472c95070ab6fef63da14fee708bdb47886751b1fc16ae298750cc355ffd5f)
(pk 9 24 0xabf14b35c6e1deaffbace3ab03bbd3ae23f43fa963e0c92c1f29614fd0ff184598daef51fec6997bf8d8fef7662c87c8365a6d4cd15881d66258a5eb8867b0f204361f51c1e88625ba1cd1efbc9b0507d4beb1af05a4d1b3d87c6e5129f1c926cff17bbbbf2fe68dc191bafc797b4a5bac6e043e0cae98ff65658ff35efd3a875b87c473583e07dfe9d35b5ca59a5927bd65add4fc5b31400d5bbc8304da6fb635440e1054ebf35a94f2e5d470be297c6a83fde86d24ba61f3974847a6de37ac86e698fe1f7902db86b6cc502ffcaa0b0e3fd396631766fe877fc2f93e0d7784aad128cef389254c7fc5a8ee5ccbc8809d0f4b1a6fbd066de2aa19479324cd5841084246b3bd4f0e9d1380c9ac4b0a2dcb927065fef54e1387f19e71fafe0d74737bfefcbdaa5f8ffbdfa63fc7f34cdc6f3faae586e7fab1c6ff498dd96aaccb7625dbc527c1e11d3a2e17eff27a2740b3d06f970fa47b79fa3a1a0f787fd5a7c65d478f32646f1bc9e9c788a2f991bd73114094ef61b096cae739c4db9990c8502236dea24fd5f6354eb30587c3))))))
(br 113
(pk 4 9 0x30c2a89fd26eb0f9c976af)
(br 119
(br 112
(pk 4 5 0x15960f12c39f08ded80f2cd11f)
(br 126
(pk 6 14 0x3e58ed3032629272c8ae402bb01c5c6cb0df4b11ae8bfc75a4a88ddc714ee2b63fd2e30c0ed8f263)
(br 122
(pk 6 25 0x5eacc0efb3aa4bd553635d6e32b68bda36c8bd46b026db90adb8b2c3e658db229571a89479eb5c419bf498507eacb255a4dfe039fef203b3dc300b6cd3)
(br 94
(pk 8 24 0x32e06fc4b65bed7a32f5e9530f6c88516ab3ad64ab60c97aff6117eeeab1dd06cb5d957cb95ef2145c98a723de3fdb692c307089dc436194b01a231fedbadfa63fa9c8516192cd6844506acf2eb2c813965fe12f6c29d4cf255b32e1458cbcbc994b7ebd8a27d9177b8c0425e3655fa1bbbbac7c195ea5b0f8860c9bacc197f956e4750d8395b8428ee9381c4b0c8ff39eb3c8dbbf931fe931f24afd6596aba38578caae5f51c4beff75deafcab52c770a1bd695e3e49a278f56b63b5b31aa7a2c30bbed85e4af5592cc3dbe7)
(pk 8 19 0x325f9a097f967900e655a3cb2c209677c6b2e56dfbbfab63ce398fc04cafc2085c6b09d8daf0d04341bf5d871ebf75b909cb9d26db49905568d711f8fb3922a353043562ff320132ebf296c705e4f6c49b970344db296f52caaeb40c9fe6e14bf79659ce4a8c92beaa213bf4159908c98076cd248545275b5f2724e271bd6b32e5c6b06dfe0f1216c926c63fd5b440a3eab1cab564e4213fce6e0cdfb8832ff55d797e115581fce3fc7c64bfd1e0ffaf4b2b4af056dfaf197e1905296cbc2155e598cf539c45961458d8145f3965eafd1f15e464cf655b51c0255b084ae077185d53065f55e52d458e51e4f6c09db726e5c2e93255b51eacd3)))))
(br 183
(pk 0 0 0x0)
(br 85
(pk 2 1 0x1bf085)
(br 197
(pk 4 10 0xdf6dddd0dad95a450ebf2cb9ce775)
(br 126
(pk 5 12 0x10e1752b6edcdea354971ad3a008de1964ca2279)
(br 125
(pk 8 25 0xab72f55d624e5d8c7552ff39f57a140a327912d7e593f8d7e712fb2f346fd6947a6e9a4f5a51c42370a49e4c9b27f1bc9f6eedc97ca654e505c7d2f08ab84d30ff84a9cd791cf85f461e739eaffcbf053f92ae3278151cd97fe7425fc2a9abf3474d4e505473bd476e8e9aa4a0a9f9cf22f358d55906f56bacc0e4f93ddeaf8e99f4ab6e36fa9ca0ac814170be97d7efb1bb909f4fee9785fe55bda593a9fe6c8d339dc755761e3c8776bf3aa6bf77a6b7c38ffdee184b65)
(pk 9 33 0x9e7399709c0589abd0e14699478aa327db728839445cce5551f760be63f0509f8dfe01bf31f88239f683bf3dbbdaa38410b8d355b3d5b2930afaae43c6c38a438c81d47a0d3914349ddea29309d155ec32964f2b85010b842ad365bc73d6b76104e319015be8eff9f46f1761de95a9f2a9bc967f308e30a197a81597ad7fc2e34d2e2aa5cab842e7f2ed0e3ec527eace71379df4d4757d85dd5562370dd4c845c94b0d34f07e61ab85cce7fc710628f5b7ae77b407aa4f24e046997a190be63f4f62ce5bb0cbd6d1c7f6739d56ded1d068f54c6a48849aa9a5dbc03dbbfcbb4381ba3834899107627701f810f4e8f5aaf722b5062183489949a1cee17f1f96344a39fe143163210abcff9bed7d31ffa39b2504190ad0ca3906c7a58aad8027fcd63419b307e92572b45f51e715b5ee86fa6932109fe9e63f56d5c25e88319617b44b2ad856d620fdbb069fea3aa9ff1c197ad13d9afa6725cd8e6f1d36e9bc7a10469bfeb72ed5e55b73a1eac3ce862ab1d539a7f25cab6ab2b4dfce2adf4ad588cee5bf2f83f084a29e0c84ab6e72b5417d3288be3feab1f0832e30bf261e743228aeb32f4b))))))))))
(br 103
(br 131
(br 120
(pk 9 30 0x2bdfaaf3ab52db2c496ea556bcea2b34d54c259674574a28328f6452d2d9065dac526c71422a74f04453a2154dd21acbb1062335622709ad165db3c6d6a4fc9e45a4d34422a3c9a1e84e111f3da836ec1e09e915173a0b6cfaceb3756eeb53e93f56b665db93acba28dbb915f6fce0d913ffa3c9f8cea3249a130e6dd46296ede27dac72631cee525d45ac8e948f08997ae947f4579a67550dccee6a6344dc92f8da6a22d6b27eaf9061b8fe261f447ad63519069aa9a4adc6b6918c1ec4cf08fd777cafd884f169ba91397d57c632d7a44f1b06902ddfa7c230e5eb32296c3e752422998f49ea6c4cce56ae87563068477d4e35aa5bab12b79c2e9868dfd78dee54209663ecd9eb13c31f4a5906099ccaa5c0db791a32f39faaedd18c9fabe45921391413a211d211b32cd2f8d)
(pk 8 27 0x724d0df59bbb7279466b89fc734ec688e1cdbf39facb9cf4226f39b9872f16edaa9bbd4e5dcb0f6781ae72265df97eb7aa58ccb4bd18e7568d836e497b163a2819511f7592f12dadabccbd999323493b11f53c222724eb46edf55f84163a14e8d84553ad6d0e83297adcdcad0ada16d2846cdd061ba4c2172e1d27dded6c06d17fd190abeb76761aa26ac465d64f51bf197a8e84fefd6d07afc4b58a9cce1d2dfbc7d4bca33a1a34113d18ccf1cf58daa633245faef1f2a60868d5cb5d8ec39c3ebb58d4749dbb2821d37691978afd085d91d94e0fd1f68bb931d957865bb0fb9c6cf687c1e9132d1310d2fa8b76152bab4dc5332f586e22b0bda65539b8d94b7668ccbaf985996edfa4bd5a3b4986996673957a5c0db9c8df97e2b8fa8ea8e71bb19b))
(br 123
(br 122
(pk 6 18 0xf83986fab30e835ea0292756faa6a718c6ecb49c6b0c69388dcb17f53764058988410d51557b67be07e4f4e4996caa03ea37621359678607008d693bb2cb7ab7e1)
(br 98
(pk 9 27 0x6e8b6326d110c234dd4e2afd06f632258c054c97fae1b946fc0e91fa0cbf1086e6b1ffcb9bfbb2c69d0841a7a65d31ac52d971c78468d1e86fff63b89a54e920758bd566d74ebbc8327c4b3f48badbb37e596243a9d2fb481d45be374df1f64024bdb691fa6dc5966997645f24ecb4e83c4b5bb0dc85149b17dfa6f08e871f0886e36cb76526405ed4512dfca51b8c6228a6f49c6b176318dc8311cb6186e52d4b3627d37d9088394bb754ab6585f7fc0e3fdb6c7e1f665ce11c6f6e7d37923dc34536d864f8d64bc2a1f08ecca2afcbfe39b27596ccbfbb265b330eca0121d05b4e1f48f45d83975be7fbac1e9e2a77ecb1b84e5f8c7ed08f6438f4f827043ed191bd159927d62c6a9c45d6e74d7fe3211bf04c8dd36f09dc58d53bf838f084ca4f0be7f53953dd82125963edbf7d389536f51e0421f6ba54341c693e220dee9835f4272ff48a9c98abb166fe6f268107f8c6ee76f8788a22cbdcb8421b3416ec3e13a9d67864d3f47dceeb0dc8d0227d38961b9fec71ac32a712c89be7f87c2775fb4b5d738ec4b1a9dd93f906156b94fce48f71aebaf9be279bebaa323d6eded37c34458d047a77594bb3b7bd)
(br 94
(pk 8 26 0x9a5d738554b02219d7367ebfc026edd8296bba3d758d954098165ca2039b8f8070c2e8cd99fdd925fd63727b90afc05faa73fdba650547a10fb29b28badbb10cba60173d8cb3cc966b7ec9cede6b0b31b68b12dbba9376219d52153b47b1ac4c132e650c099637f14cff10c03365b37c3e2ed9863a9a9d3f0963710c9fa6dbb7d33fd6e0df763a66b5c793444ecd99d52a26dd967ce4db12cd6bae71a787c2197f62e70f80d38d73fd9b133a906b11fc09768843c68a10993d2d86bb114b9a49bfd8d24c0d1ea34eb27afc0547b8613ca2051a0c8d67f58e4b5b5dde84194b626df07a297c61b6b696c91fb1fa79d49fb76b1bd4dbbc0e1b8fe3926d6dc6e5dcedd93ef6956fca2bb176270ff5dd1eb89d6fec3638fe3eec9bdb47f9f443db)
(pk 9 29 0x73a543732e36e826be593c18e84bff6ac4341a25cca22b60474c0ca8897c64dd50c0267323598f18c6820f27c7d65dbb08e7f12d26a3c368da4d440db6bf4239172e71d4c236673d3927def50dddf2a0106d96dab30f93c3c92213f5429790c058fc23b5b73b90a6b1d4e539b83dcbb76f50e92f5cc226d009b98cef73a4c92c635b4a5aa693bd597bbc4e779963f916e993ea16d1b4474686d658d99652d56ef02938977f0e19729d35a40a8f42fafc0ea27fb7db58e4bc4b27ed8da5f9ae6e9ae77648bd566ef54d4e1a0a849f378103d55e8198703e8badeaef03b883ae64273fd7611caa633283c5db2e7f4a8fe74cde09fb2da06f967f1ad47a7f99708e38f1d337b6b90a549f765c57a44cc9bc97bb2fa376195da9d660f25e25b88ff7adf77f38cb97b44dacb1bbb2aa7dbf14432058ee2ddb9092f5feddb8a152815f9fe17cd36e1f3f805b6e8225e099008fe3f8132adc6cd3ae32e44a1a20712c3ef507e1ddede6d9bd7a9e016d866ae1801288cb699763b2c258861d546309c0e1127cfebf6edadb97284d6c757ccb9febb07fba8c87dd0c4b65acd2708eccbe956ddd99d))))
(br 119
(br 116
(pk 8 27 0x17b47a6835e2a92daa2a90dd5d4ed2041e87445196754d8e93064a2ff758dc7fb2e0cde943e3d7fd8e3693f53bfeef6340e13d7910a2068732008ff7732ea7bde33ac3257f3945b4277fcd67b434677149b32772964bded1f03f43563b8e4318dc8a2abe9553b68746db522f1a4c516d1b99757abe7faac978fd51f4017d1f477190691bf27c0e368f8683264ab60fd51b547b1d140faf4c723f1f4dace0ce64ab578465ce71feef10cae0526eb32f7e235549f03ed9c47c9e83623442dd30dcff556ec04ca559c7ac5b4aa38f53ae6368e3dc9439913dcb044035354318c210c9b4ce4fed87dd633e64978daa99baac139b54fcecb49abeb4cb0da4c3eaaab87)
(pk 9 26 0xdaaf6faa60222533a437015f84ddea236b90de92995897e45cf14e700e6d81d2ecfb4ff56af59632229122f1c9c02bf58dbe072825d58abe922cad97b7e027b70f49410387c8b9d50dea4315b157aafc71ea76c7349b687fe09014b859c57b42ae353aa6ab7a9b4ab63b0f81ea43203d6be87a7a57a21528aa27ed4a59416186319084ce07d2b10f9c92ead28f0210dea9c8464237e1c81db5ab0cabffd2715518d56fda7d73e132e1c013b04d2d94cafcd3c6ffa940eb177aa6bd439f552a71d0ffeca8e1f1b8495cca71f38e6c60d9a263e72497739c55a408043903637436f994cecb03f139efc9258c0eadc2197197648d8a1dc653217ab495d8d71b47ad566a96d06a1cbf4b9bf7a5a8106497f4805d4e40ea2ef72e0f4863b8f895b416f380da8232d135fb0c4bbfd428707fda5734b5effc2e6e7377132fb29331f8676d7ea643b0debd157a77f650e2995aaa6c4d0eef0681efce71fa391eb))
(br 183
(pk 0 0 0x0)
(br 85
(pk 6 26 0x28e2235aa5ae874b6a5ec844b9b5c353a9330d5079476f638095eda5f9d8da3b55549b81d865bafc6b12555d8bbabe351)
(br 129
(pk 8 31 0xebad5899c50d4e08edb55af1fe973ad4b509de24b5871b4135e3b03f086f12ff3e8dc5bbff6c7214fa38af13d64a887be3b07ac4c6368984209b5d47c2a90e89e9732dc216f36848dd53ad3ae84db0435a44aa56bfd478a6d848dcfa4f88b0b5d4eaa972b5871cb75559b972ddfeca2c71ed7848e3dbf33c88b721beb71e690658988b5dc6df089fab566b986e1950455c219109a447ac192ea99186fd2e6104ded282d1e190bf4728e6099c21954f1ef46d04187dbaf5ed50848edfe61ab4bc669ab)
(br 117
(br 171
(pk 8 25 0x36ac4ca5d4939636d5c6652ea4db889bd86098bb7192ea9108ae2b90c25fc68d8654e21947b52bb152bb4fcf1edac8a13b18af96ffb25c6b57706f7cb4d539e3f4ba2bd8cd0c6e957183d10c831b67cd268f4cdf9b47b660cb0a6956bab36516fa612671bdf8273e93ea703413bf71aaf9076e4aabb7c1ba91623734b5b3ff823e3d37c0f59878e06f7cae26deb3d26a41b9908dc02241315ecce4a95d81b5de34bd6f9dc9f82612574ae26012f6a9bcfa125d7506eaa12057b5f2f5858d599cf58bbad15f1b36e3d7954df37ec6b5cd06f781ab36353425de4d5eaed1)
(pk 9 23 0x27bf56600feabda9a186feb31ebf4bb126700bb8bbe864192f803840e4fb50be59bea4d55d649943a865e85f3392c2584d597a972fcb7496f54eb4c31949aa9564e5ad1ca56d21d3e27d74cd2bda10136faf024f15e9cb30393e895a6d3971673acee2fd156b9733b7d247faed5e17ca59ddea0731f897d64f59ac5dea71cd4c48bd671bc4bd4ae03f580a5e688aff398a5be159de9ba6a110b1f896d6cda4b94aa58e4ec2f8a59b97a5ff58635e89eb7625be9aed6e01a396e51ef52faf0049ae4ff5381cbb599b5212793ec325c482ee84256e10a424f12eac3ba1dbb49c970201af282b4dad84b811085f05f4f1167974c6f54145af71c22bfce45d93d49d42284085f6facc3b4a4dd6c249ade4b8ecfa453700848dd5f54cfaba747a4f177d6c7ad174eeb1268ff10c0abcbfab06cbe1baec36eb1cb811dd06076385ffd0373c7775b49767d5eda9d6bf27c4faed8e25abd9e4bc480fb72eca0b3ea836bd552a409165c77090ee077fa789ee2447f8c841878158d1e3))
(pk 9 29 0xbbe34a88b05f1bc4bbc7f5d8544b1ba4b1a22ce3eb65c2eec79e16e25b44e552eb3dad93dd4b71fdc6b13ab5d9e97d973bb1b7a36b282d5d5b5530f09cfa22c06e6d4b0d2faa77a370476513f3c2ec3c4b67ae83bd8c0b5deab303bbc6e97d9e6554d4e2a3ff1b47a032151ea9c458780fb74d556152e99132f56b9beab90b5b24865c09fd6a5ad3aa7fa672adcd1de5f38f0c4b63bac92a7279dd8d51dd6570ffd12caae312fc7a97d625d00553635d76ec3cbc0bfc72a7e9ff5c12c3cde28b2af2e13deb32554a9b89f9e2ed9ecb844d091bf1b3250bbdbd9ea3c38da369be5db0a5f72e20b68f6dd2151c65e9c54810f4b741937ac25beb1c6c2acf1be90d98b5329526e90a741ec73eeb8bb2cdaecbe3487efe7058cd1b32b3caeaa0f48359b1bce4fff8127581872c7fec2aaad3b))))))))
(br 123
(pk 8 27 0xd2c2a1d5a6fd58c1f93f27ad52afb227df7a6a48477abac36e1550908974eac273fe9de1ec37f539ed7388856dcb83d1d2cdc2b6e5c1ea7ccbfd08eca9b344c7f07bd72dde63d78f5f634d354e3e040f8db9f8c026047c02f5154510d8e06c8a4bd5949f8d005fd57ad9de282fdc2c304df6ffd88dac69e5d766795b4aa6a4f00ac7decbd537e80465c69124fa8261e79c26cdf6e301365a7d70ca22b185fcb229b954229f4e8ef932650cb37945865269d1ac1f963fe1b7408f54ff140f374d0253915af553474d3c01375506906dda4e6c842790be2584efa6c772e2b60f823b5f2d86f680456c95654d6d03f4e036236a4891b4224f4dc21fb309f77a8211fd2d742b1619b5be88efc3113753422054eef1b3bdbc34e4cef8a01a2b36155db)
(pk 8 35 0x5da4d162d277160ded2c9e43e01009da4caa51e816ed86b37ab8deddb0e85f06c8d778d6cca4d421398d6d714553854b26df587dc837621ade66ceba38776e2edb61e51c7023f580976b1cb006ab79dc052f8c6a39b48d49c27459b6bbd566a777afc4f5cbb89d42f8d6796587d6e4f07d58bb3719c2f8ee68ab02ca6dbf8f21fb84ff3432a3b5b558ed4e67020d3a994f62c5b6ab60d4e194e8ecce05c6656b9ecbb6b7ce3763b2e94ff9b544de5dbb2b70fa6b2d4a653f89)))))))
(br 131
(br 157
(br 170
(br 118
(pk 7 20 0x221d08d4a6877266508fb42906c591237e9a5d0565bed63499fd978798e3bdd1e9bc8cf9a57394983f893ac227a63dd0cbab5678d33ea780fc3b6738ec498ec2c7e0a93fb80e4e87b0848134f03f3d338b2cf4d0927fb99fcf5e7baad8e5917)
(pk 9 30 0x5e87b3c8d09c2596fce7224af73fb8e73d95fddfe33b2aacfa04b78b9be33dc95ec322ceb52eed84faf9318ffa79549ce9350b178662618e97a37af454b39770f9c6f87fb95d4e27c909cbdcf5581f267d1bc5e69ee120bd94d95202bfa97ea5be72cecb0e43d23c8d4d8531c26570299ebe7ee7a3160b527b4beafa9c1367ab190672314840bc407ab3be4869a8bfeaf32ee272591fec621b3c59258ecff2ba4d573497c14faa72baa4342e15f7c9f0b21adfef3da4dff4973b3d525fcd02e3843ee29cb79ab735bbc0e16dcec704d9cfadb0f12cba3ebf85c41a7d96571db3cdbc30437aab5aa7e1049476dbe0add9cfc542591899dd949b1cac0a09bd0399724bbfdcba931a6ec8c5974624e695c457a27975ba7f0395d96ab020b3257bd4d9fd569227a5cccbb2c8a4c573126fb9cf438619c59fd3fc4367a5d20ccbac785ee076daf5ba26e154b9d979114c1a9565878447ddb2b30d3546bd764537fc1ae4e707b6c6fa3e29702f5e299c92a1e09965979e5ba0d0e8df6e65548c58e77839f5362b5395e73b625))
(br 161
(pk 8 29 0x78ebeec31dad43aa325a8aad499b4761d25c56c3720ecd57c1cf712613b2db2965904dc6bf3a82fdd521d0be2b1d84b07ea5d053594f30bbd279e3fd8b10c57ce09739cf877cfd36c3c459210e93dc65d3da4cca77e79dfbe1773d799906ee89f97e2b6d94b764ca0ee373b75be969103c62e6bb20d0f076da29fb867b10d656c4b8ea4c2e65725d3a9fa44f7189d4257a2346df5a667f39215493dbb2a0ceb7f772cf57)
(br 167
(pk 8 24 0x2fc1f4e2b08d635ba5436f52795d4661dff70b88a4aa425454b56476e2bd15a44c12891bf9e1da725a092b0792c67cb53c934bc93617f89e0f7aaf42e9b25ec20fdef2f837d0c0efba5ac58ac0752d6307e4610deeb412ca28281fadfe80ec59f4a5a9cda174d84af68e684fe9c971d889bf84bf96bd5255213b6548e257ee45b732f15235246b31784e4453511744a73102827dd5e755383f06a54f74f6d93f04c62a215e7)
(br 192
(pk 5 25 0xdb3fe9fe65c76cf12f970bbdcc7af3656822969e2188b4db2f0b45714996546ef)
(br 179
(pk 9 33 0xbb088b0e86c317dec4f9ebe05b116fd3f5becb95fbce5ff0dfd5be762c44ce73e0ce7fd3de8dde9301facd3bfe1d391b075865b6b1dfcf4402dbffe23515adab6df60c211d85d26724ba5a1dcbca70d9de0da9f16fd055ed5e3da9d5f57a5ba3c4583de739c3f0e9fa1609a265ea2af00b4a588641ad52d058754effa7b1396c3b016579e1b77a4d2f964d13a227abc46c34e1d9c894cbc3714e9905b09fa1e13e9f56cf77257dff5930bff45978ed165a11a292f460e3162b1a659095155eb725bb188b397fc12858db1307a41874ba2253ef83f29d3d265713c8d45211ec0aa24f3d3368ceb36b62c832e867bddf37ffec192e09af5188d5612b2f0e8ce4f0b4b526739e814595a3b4e258a5dad468acf4142a2be2a5911fe9879dd0cc245974243851445abe4b9bf7d97b061333c3d9ec5a755a122b65e73e184b8ac18ec12cb9fe1177e344c95b0ffd03c9fff3c9741f81cc3a3111b049185ccf96a89863a932cd4812e42e676f86c90abeffaf4974b526579549)
(pk 8 31 0x1fa7ba9965e96c2980ddd77b1641b283ca8b416b44c44ba725a6b2549c88974ff090512d260f7fc9736b44f2f1d936578795af704cd0c171c2f8c4dbef20cd0fb27d32ac6313dc2d52752e826ad7f8ec0f3adf9140f7f959ff54e196fba5be2c2b469ee24225d62cf77593fa0e7e849efb62e36ca65bacbbcae9a88b6e8ce4425d0d25c56a24add97838d69a88b67a757fd8fdba09aa5cb9f58b230b3eebd652ea792606307fd17fff4fc25cd2d91a27be8c4c1d86b4f713c1e0ef2bd01d86bcaf17619ee5d5f93cf76127ba91a17118a01e05a10ab58646bfe176e84c120adb4e33a6c4b7f4537434bea9664ca8a22c6b3742bffd93db0c2b2349b8915879785d83491518fde72130fbb2f3ab752d4f04d6ea9e703dee7fd3d21))))))
(br 161
(br 170
(pk 8 26 0x221e18dbc978cf5556ec87fa7886dd59b3c835aaa5c624c33b05d87965d049897e17129fa129999e96f8b20cae6f37f6efc359889fdecf15dde63fe3678c44227b9c29692d77acdceaa2f8f6d9abc74cce35ce95e337399cff1ace7a08afba338f82bae6de1f0bacc266d971eef49afd993c973c3f71c69e22727d6e9a5f04dba5d55986e331094dccf77835be59038bb6e22333ca6c1ebd07fdc7467254c307069877dba618f927371afdcba227b8e9877a971deb33dc7c470c6ba3166b25d111babc619daf55fce4b5c9523eef2b)
(br 178
(pk 9 30 0xffd2cf9fdc5d358d3d9e1c9bed8e53f0d6674f9bb6dd526a0cdb11e59eeb70f896aa931bacc4f5429b2e78603d3df4c3ab30c8839b303b4a54530e93cb9fbd78ccba2b0b76d88e195aa93dfa7608d6e5635842f6bdc48109bed77a2dcce4f282139f57a4fa6d546e171583def5e2516b39717b5afe5b12c72f76734b626394fc9fdb2fc8869625afc8d766d7a4128f9efa3c7674834373ee6720f6d7e59f3b2f9b13edc7b93c9fdacd95bb2f2989e5691bb2bf7a8ec4b36dec6e118944fdf3f59457cf62cb996e441d6a2fdcead37aa393433326d742d6c6b5e92bc8c8d2e9a1b9d97aac44ac095ee10cfe5696c953303bd6cd89b2f692f5a709676e4685c576788b11d1f36287697c3e5d68f0eabc0eb325fd2625ac34b4d55721ae6c074d32e21844c6cb93daa8dc324fc35f387fdc3722bd8a4688a2e34c4b07be82e63466fbd4832baa8cbbf23199ed9edb18a4cce7d4beb52ed7cb5abf83)
(br 182
(br 167
(pk 7 32 0x2b61a5d36373fd47085cb8ac2767a4fa4e45c354301f766eebcab3ab7083ee5bde91a453318b1149d346f5a1e457917f8b279bbe5c1672f8fcc5add3e72699c22a62aac99349e7949947bf42107b0be8561bd7b6848c7848cdbb25e10aaa4dfa4f08eaf3b069e2d6e7a617e8c3b31)
(pk 9 28 0x7b9b618cfa4b9effa696796725b65deb148aca1f2c9479f4909e4acfd9a45195b1fbee67d6cdb7b8ac3dc8c24bb96d3f6fd527ee78db1bb912c1e2516eda8a33eadca89761aa24d57dcc7bb233158566749c7fa79ef9609f0d52098ceb4258c6c26e617d03f48b9aab0db45fb6d781aa911764cbaa975bacb6194b3c8aedcaa26195b3eadf6c0f9c88cac7bdb612e9b6ce593df3d860aefca5b693cdbfd6b6ab148a4da2b0cc7abd9ef6881e7b4f76703c4b8b679e58617c0b4b9877a7e9108998d2f6c0bdd2e80f5466b3d5296ccfb4dba34bdb2a547bdad6ca915b112b2dc56b5a55ed112eb9e71ce2f55295568792f8b115531ecf676d9065d279cefe33a7d96ecaacad15b6c1ea8e93555599cf4d275b9cee5dba6099cbfc0f9df70944233feb16e432df296e73fafc46258cef692f12cf3364f915f5544556db0842faf5ba0f25e8ca97655aa3b7651db36f9c6dafcac2cd36b18c979cf3473564d7f498af2b677e842aac24f3b13497dbadf5173db93ebc2154a8deebd126131))
(br 171
(pk 0 0 0x0)
(br 121
(pk 5 15 0x6f554b5849e2eb1bda12c2d37a4210e8acfadf5195dea95)
(br 188
(pk 9 32 0x3f416495f725b5f3784a8ac38b1942c594fe30f99fea7abf86fff04ba41d6733a5a16f532a55ff6f95ef4dcbac8514834daad2f8ccae5911aafe926ba05966c623341d4fc5330c4fad13d2eff84ff7aa49bb26f1d93c67993db471b9eed0cadb72b70633e10d1367ad3dcadd951c9f84cb41a5aceca6d8397e2954f795665642227565ec18aca63de4c97c3c9e120f9b88c2bec86ef768633a7c44f707cdc7e2deb5ed34c88a29ee3a0ef495ed81d9e5f44c752d3d3ad378a6af1da8e4fd141a077dc768a97d3cda13269966dc50c697f71160cdbba67b56e2b7d07c4bc4bc48d61d56dba5a6ad84fb9ef35542112b903be39afd27e9514da56334307c8a5f3ad4b7413f25ad348983f62cd336b183c2cb21f3f4fdb71b9734b4133432cb932f3166f346e95a0cd13108bf6731e8cfb6c31bac66996ea2a79b67296bd8dd2b5d09ffa6d859c9651456459b58cdd1f3fe8a1a69370dcb2f657a2bf56e2b58dff4b4a7ee2c8ec53256db7642da5a9a4688de0cdb246c55f84212a27eede2f8e5f5ba3ea5c7383a3)
(pk 8 27 0x9a2583d9f44d1307a8c2f160fc1aabfd08bb20f592b58f44319e45ec33dfa178b10d562bcf43712897896b4d4621ad55a4877dea114db187eb43223b37feeb515a7e07a3f7169fd51328b7cb22264b4742c8782cd0d2dadd3c33b6c3af53d859959e596f93e5f2b87cba257132c9d46f0ec17db672d39696bed36cdc63f171d3dc4aec8ce8a6d2b19d7a2103bfaecf2f6b01edb97cba1f03e5967175519ff5ee4d4f4d9eaa889ad053f1bc36b3c50eaf68c4fc2bc7f6e5684212b6d2d15969baadd4644331592b659116261d2e9566a8da8b5babdba7eae412f74995bb0c1e7f89ede3bdd)))))))
(br 170
(pk 0 0 0x0)
(br 166
(pk 7 34 0x9db83c51bf0d7e287b6468646b4beb52e8cc1f9a6c62dc1fb26d34bdc29a5b624ecadd86c745151d9d26e4bf35ce5b9fbee45d235805ab2153a693c445367b9e6198d10f858a20eb5abe298267d0f964f6fd1153b9d5d2a1b6fbd52404feb45ab44593f4be16af85c534a921490db7c3aa31176dbf4ee74de3)
(br 163
(br 173
(br 174
(pk 7 28 0x1ee4f0f49c1a8a62c4e06f174cd8cf8ecf2eb742a4522469b4f7c313df40f0a13efd9ed334663e976f4368269a46b0c2b15ff3e8ccbac7084ac6901fdd3f298ce11d24f19af413172bc48ffdac2e9a88b05426c7198297444d3ba6ca168340a3ffdf081b273ff3a3f41d352eb8c4588b76be5a2ccfd96fb9ec2ee73b39e9a25975ba151136bc9a45331)
(pk 9 32 0x72ec1b3fdc6f997b4379a1260c96054dd133743c2bdb65e1ff67fd4d144dab69e5b9fec589641826b5ac6c30788d9795c246e9f85af08d66d0954987b23760ffe3b0d4502b8bee0a120f6898dd50d9e45b70df067fcd94f234374b94cf70ce2b62995c6fb69a231105c71359b26cac20cea4b27bfe258b4bec73fc662789f2d0f25a4f03b326567a28cc2fee1bbd853227b8aca08ec0d0f1bb0cbfc251e56eb67bb0f1f9ff6197c6b7166c9693e50cc28d0aed467b602f8435b2d12c456e6f3681a8b85360a07b168a29bda17358ec246e453303d7febcd13198dc1bba6e8cef7b3a4c24bbfe96b0c832e9f496a6c6e4baf587ba6ee3bdcc445987529a92123445b3d7fc1a196ecad5a0544f56cbf6d17405a790366c09de83c1160a54dbb3827847659cda2373b3c76cb618ac56c33cd86e1e3bf692e19efcc4d207b587d05016a6dd978497108ecc50cbfee72bb3c836e80d075a6312b9a2dab60a62f3da911b9cd3215b67e1f72a56e4f8625667035c86e471c039ff696ade1115bb74dbfa3b679a6446bd03cdd3cd2379a158ddafb704d34e483278c41abd085eef689b3))
(pk 6 28 0x7b8724b83f085ff71bb3cf78a9becb1cc3cea9050945667abd698ada49eec988a9313b26db472246119abf1d98742e3fd194eca2cf3c7c67154d))
(pk 9 34 0x3827bf7bcd32c4cef72396513e9c6609bfe7565779de9e568be2794ce9932826c1c901d6445865ff0f9999a32d8f1614c45bfe60ff6dc656195aa46dab8423d07fd6262b639643ecf20c66b1eefbd14ab7c1cf792104cf234c9f25c1ea9c2dd6f8aecca90fc30edc9f44c377fba8c2e4b7064da736875be240395ae9ee09eb7f754d115b743e0ee71167bd9a54f7ef0a9473c669aa30eb7f89fc13f86057bf32fe8c269d7b6cb2dde2fdc66b1866fb458e549589e33639a65ceaa109958b5d4a8d0d52c4f3dbe37fdc0d3bf4b41cfaa910d2adf12c76e7c59679e5d7115f19c63e0f84abc66c32eb7dbab5b1c5c2ffdcc3862c99b3d14e8af5ba6c7eafef0ea8cc416e0e34c6da7f780f24e5dd4c5cbe5f8c84fc1dc95a56b1aa4a9b3a27781d8ea79adff736ccc2b7dc2a9a33a2bfe25d27cff14124f13cef18e4b84926b4c59ae8fe8397f6e56add26af04dff53921116b32b2bd6603a7b2f242175b96777dc2b5d6fa54c2ef5ea6cdaa39fc4b4a8ed15b6e2c739093eb7cbab757518744f61a90cc5596b1f645f98a9ce473d9116dd15d585659aba6bbfd41e9883bf3965a5f6adb136eaa4ca0e333ed159b7c3e157ab3cb3570e975ec25))))))
(br 190
(pk 8 40 0x35d4ac1aa64bf59e591da6c8a148a258710d2afd0fbfe7fb3cb24395ba19ec1ef73c8edde77528a31bf599cb1ac81eee3b9d9fa256f80a56ef3bb8c506f166c3e7583ea46fcf12ff59192438c30b4612859462b0958f9a152e3a57fc173596ef110fd685fd1fb9ee25650ee14ce2b4d84a65bd044dd7a6f27bfeb53b99dee127b2a5979c52cd77b9dff038862252858a821888fba8c4d743a2ed8e30721c8854ee677228d1aafbf4257aad3da9490875ee7928e68c69c8ab194c87456cf339dc82d929b1a622c1bf9341d14dde777eb75ff07af766c49227cd26bb9d4ca7f07aef45338c5a55eaa33110f9cb9f0935b6a718a299d5eb53a8543e22aa333973abb3eb3)
(br 129
(br 123
(pk 4 13 0x331bb1dc5ee071882ccea767c152497)
(br 193
(pk 6 33 0xe42e9e959c39ddba4adb74f76ad57bdcfa9698f4154bad5b6021e372fdee8712167b918466207e3f1ff8f44a23739220a84ab9ecc26d3faf476ad33d2b8a8eab)
(br 81
(pk 9 38 0x4d8acfd2eed95d5eeb59914b226cc7d9994b30f8a96dff05bb367a4196bd1303c3d2a789912c52c4b545b6c0f5ac3407a968a2a652d3cf03c1f48c5daca659a1c490e0f14dcb9b2123666ab7c4c154b566db3487a9b5683cfa17379e57bba3393e122b05f70ec0e07a6ecd978a6f7332ccff8a615ba96ae9898ad0ebd4b4d2473e1629622eb0a9162cd880f189a96c2c593f6d0be5787ab55e9fe6c8da90a946636b430c4ff2422bc7e05139f433173c96b6104c45ac41445142e6c9fe5a61b731e36892e85d39ec1b43d9d6ac7e2cf49663166709d44b6dc384e6f1a61c298f0cc4986a9f4b3af2ceb431173c96f7a174f4b3217968d136dcf95fd62cc0f855ecf090cf1f8ac9f6b82fb8f769aabd6d80e162a6ff4a97ebdc5625f130adb1f95dc443d992e667bbd854eb6992dcda7d5a854d322ba703f1654cd9ae048c2ed9ac5ae875a99d9eaacf855a41f2688c2a507a6d56093b658c43328c52b3deb4abaf3e9445c0ade7591230ab4f78237fbad559f716933e3955363af9)
(br 173
(br 163
(pk 8 31 0x1644b759e8a16f49f4ce5d0a9869cc78c9173ead548660bb6e5c0e7b99ebc61d34a4561bd36cb787109f67eeec4569854190a6c98f5a84e871195e265a1981a24fead03b2f7bbfeb5b3ee5d7a1099957a2cb444acc22ccb4f7075989f65cb3876b8ccba15185ee1952fe9ddae5d6e8cc15550f6e57a1d84668d3e92d791130dab2f1b8784b4326e13541939329652d67c1907f71184e2e167bb0f4b8cedd8cc25e13119c563b2dd54762b6e9b2f0accb3cf22b9b896ad22d796e242e1092eda1b48b56c666c92f14cc783d52b76129a92e28f61c0e61310954bf5996d974f2bd14c1e4bdac96bf49757e7c331dab9a5dc45f585367c45aa7b4d665c215ebac9f15e99b)
(pk 8 25 0x77072b96b5933f592167df2a711601dcbdb5dba666cc2a7781c88ffb12cc577b87b240a3359233a96bc4d8b15ac4b30f6e99c9b12e5799a2a6d2d18eda56c5919856ff6158799c1c7db743c8897165f61ff22c9066d029592d128772e336b8c4ce0fa7126dc56750ac1cef311ec4b752d7cb161711339d82bef01edd4e2acffe85b95c8ccaf93d9d5aedd15feb3e9b0a888116f0e159d85c59f732e1518e943adc25978a6074b5c85cd0c1352b74836bad33b8ccb777fbbe42a5d18d512ef71b6cd97854d32c583d6a677ca5a3b7dbac5602aad352cf))
(pk 8 35 0x15b166d31657849588d842e6ec27dcc2970ef5edae40f6f3f866c2e2dd7e83c972255866233f8dc6b15aa9e4b26d0f870ca2223b5811dd8b36ad4ba59114b41fbe0ac1cc59e25cd2e75c32b92ddd6fd03911501c7e83ad59fb622c2a43913dc44acf7653fb5c2ceb5adde4bad3019b25af711d481ff3f60a92c718f2d0a84a48d603db7d7856a57bca1c8315a74de593b8fb4d839950e590a92172cf1d9b514f9d70bbd56e0bb123397ab74fa05db9b46ea3b890648569ad58b3dc0974238700ba846627f07647d6650e7ee6cb27d8a9f245249ba93382b1d5c1c8492ee246abf663c23af11665368affb2b12e0f3e9e4c79b44219aabf6d30a9de44fe314da499c1552c7b367c9688b5d9e59a7)))))
(br 157
(br 127
(pk 9 34 0x7781e6c166e2b12c2fadc0a75bf659949e53bbdfd4a26bac56b7075099e6e924f84eef71121245f077729dfe32fd8b712fb4b4fe6517519c6eb3108bc62312c1c90ad37fdbafd4aaa5d692f57792afb73b60e4ae6a8de467c97d88cee7f27edbf71341c9affbecff369de7792e27d27c3f5e7f528c5bce31d78a4ab4b20b3fc45a95368a6526851519e4f2cdadb6af639b5c61209abeffa5add549d79c2bdfaf70777cd529b7f61e638ed15f67b5b91a151a60993f57c90b2d2d3c9b5c6ffc39dedf7d93f3cadc2add57dff07aa4df7ae34981cba726518965cecb5aa8ea55195fb6c5b7a4ea13f8555646897f10fef76da8c0e31096f24d46a13f9ad258983d3deb43ae5c29eef2712b26be95efd739ddb6127f0f0df3465f71bdfcff6d925dc92f2a73904e1c6e10e6c04afebdc69365b74ba725918b2f6654adb2bf9c65f163a6a16f2bd94c79fd46a74d9e46e2e27d2d57b7c2456497f0dd9496f39dfb67eb918f188ddce651d350a9526db173bf9)
(br 96
(pk 0 0 0x0)
(br 121
(pk 6 22 0x7e9d890b7b8e94f69529f7c03d192db0e96bd677bb9df7a1dfc9c79d837ab3c3efb25d2d)
(br 118
(pk 0 0 0x0)
(br 123
(pk 9 40 0x9e12a3b8c1f9b4caa123536c72c93dceffb5cda0b6f317c672751187e1c443784b8e1e4c6fe25584a4237169b7b398f10ecbed86f07b1a8f4097f8dd992e656938144718cff81c23b977387cc30f3a88a4d631ac569b51eaad8e63de5be08cda701c45aeb1a68d6ef51e9d5be3715fd8ff34ce3cb0dc9a71dffb91ac726cdb8bbc9a04e34f2dd9cde11c383f00a4b1cceef31ef6b56d8c7947dbfb35d35b603f79d4dbfb6587dcf2d83f5227a6a431433c55287ccadf738093dae63c6eef7d98fb679379edf2cb7d1ded9294679afb7fcb4c891a93450fb2c25bef413eb749bdade34d965f8d33594797ece1080f3a5b8a2c2084e3ad39e423fba4e6d111b4dd8e7cde8b914039bc459750f1424c7cd24f190fae45db1ce587dfff502b764593830195f83c2749b33862426e45b637fb9d4467c80851ed36b52e994b2d711c90f9efc6b18d319c5c6737cea4ecb1adbe97)
(pk 8 31 0x26e3a4ef951dc5bc30e6fb82b7d47059d452d4e5f9b221c99a28e04280e17fa3bbabef09fc7ba96461e0c9df7e272fc49fa7c85bd1fe6e2f70e64050f26b8c9fc263c2712c6e7fab049361d996d1de6d03be465f0ff5f403e18bf9a9fa3eec70f4e84e93a8e1512dc596abc263d99119b4ca7f5ebc8de050df261dc6799a7b27b7d9909eccb8dcb9edf6f962dbcfa0ef5058df2f1a27f24f7ab5cae071f27f886f50fe33abecca3795309062af085a8efb7abbf6c23171c7b60b3be1cb2f55685cec7bb1c47fa3765e0a7b76d56950bcd8d1327efb7182c1db69526f7be5d6756fbd4c3c77b95815f58148c4b3dbdc2a5727aad2a592b40cd7de0c3b611b9fe0385b6ccafb67))))))
(br 188
(br 122
(pk 0 0 0x0)
(br 125
(pk 8 34 0x7ffb9a1ba1b6c25365d07862667d6582ad4313b2ca9c54bbf0a6cf734c82dd78e3517842984660fb7a22ff0b3e54d15a9fe0bad51c7107eba8e9b05cd35db451ed1aa1bcc78cfa7fa5f5bad5ade151c16193693e25a4c9aa90f2e8edb615fc35416656debe2c6bb8fdd8b07a8eff906c7eb536b6d865dfb156cda369dd9963acc16ef5fcd75bdcacf70b8ae8c3a05814fad6d965671879b22185666fb7162cf6d737e0c252327aaccef9)
(pk 9 33 0x773fe969bd2ab5495ad2617e689bc7167b553ffeedb066534dbf43e9507f14e322419ca8d525d6e8252d1db755a17cfa4fb768a22eb4f26d9bbcfe1462b2319a6d5f148d3c9f420b975a889b556348476d3a6591b71e108755256ff9466651e63f0c7155b6e667dc6de5c4f7896e1e0edb6ab228bfc6b55a6fd27aa5a5bb3e9b796174ecb44b7acc43eb6a2b977c8cd9cf75799dfe6d9dcd2cbad2117257ba9979176fadf211ef6ec4f4ddb6e5a71cd3ac119bc63154bdd6ea35af97370cb7fa6a5a319d84235bda9b368ca56ab5095f3a5bb383d461db2ccc6e2febded51842cbd42cf750ed6fb64fbdc48d2da234dab34dc57bb7696aa1bf82835e231ba8deee3727bcd316ca6dfcb740e9d83cf2e2af9417b99ddcfe2d62f792d1ba6cfe6723a3c391c91bbdf21f18b8cabee04e682d91af51ad6dff636a6d38fd27c3b3444da0f51ad554fea73db6f3e15bf475bf6d83f4504c13eeeeafbfe0f0aacc431119a6dbbaf2bc7caf37348e9c7463136e5aa90ea2265fb4f0567d4e33c8a6e0ab1b8d94e44367c456a506695f7fc1fd616c7)))
(br 125
(pk 8 33 0x4398b2cf8fdc2add4ab0cf7927d0bb3e43b78f753c3d19c6a2ad5ac66ffb7cc5b7d2beec4cffb7e9e687eefa9fdcc462e680a8cbacf4eadd6fe0c9acfb1d8351bdcac2b4d13e9b0e762b59f347405df67ad7eb19e62df7b862df619f4f2ad07e7f32a8db6127b65ebb742595d483dd5d34245641f1d99ffcf3ddbeeec4d8b0e80a8dd7ea2deccc7317bde8567fbf64aa8866869ac5924ac07c90d1272f06e0cee5bad06ccb359a229983df37f5d2a6b83fd54e0ae88a8312edad66af8552ad76fab9256b026bda61d8e983a3ef1bf7e71d507a4c9a4b2ae2cf79b2eb6cf7eb3abfe3b30d541e620b89cc2fa15fddbeeb2e855bcf7bd38de4f7c19beb4cac6fe16ed4a8cdbf65997f34da252336f48dff267)
(br 174
(pk 3 3 0xcb45712321f7)
(br 163
(pk 7 36 0x6ef76dbbadd460f19aa9ecf70898869a88b14cf66f8ab5b583c247796b77beaf0ffdb2f04cb34d4f63b8ce30d57cb3ff9646526ad4ea63c1f8261d3d8a64f57dddfa334da5a7db6c487d8e62f8d97fa967ba4b6a4aa2a2c7b63be7166b5fb34ffd97835baf56edc6afaa5ce1f390a9d4158f9e7bb8dce62eb1b4ef9f)
(br 121
(pk 5 19 0x1c63b5aa77ed2d3a99414b2a97ab3e92b343a8da57ec7)
(pk 9 37 0x13eaadb5e56877396bef5ab8dbb0eaa5fa4f0accae777bf8d35e8d2dc8cb37d3acccd22e3390f7e5ccff10c210b88ceca388d3a5795bdaab50a6d5a1d8b8da6e63c9f3f99dc622d523312691cb9d7ead11db8781e5bc3bc8ef877fc25bc873891a319d6b0dc8b8b8d36230b9e4c783c677a13f08cb5959fec584643393bd99bb172b5bcdde98a11c3b77dc1502aeeeb225d5487dd7ec15242bcf8bddf7a9f43a22c59ee1d91849b5cb88817efcf5698f7fd5e09aa44f9beef12b6b5fbb162595e6e2f7dd2f8a7d7e99c44e3cf045fe1c87e5c71f13b16efe579589b3fb33ef63bdeae232f93be0f2368f36924261affe717dde99c6545d249b8b1eaf9243af23754b8d8fd734f7679dc1e1f4d8ac666731e3737fad9783552a359adcfe8711f906cabd6efd31f156639a36ece246a9147664fe73fe69876f1bbef59fb857c57bf78b858f8abd69b4c5078268757dff54f591546afe30deaa7f4d85ebccea97ba8cafbdf937cce37121bacd46f915a8eb57dfb1ef3e92c7db1537e7511a684bacbf7584f39e56b718aff9df439fe0a38daa4cce0a87556edceb584bdbb639f54e9a5dd1405f9aebdf4ae7d8f2d)))))))))))))),
(br 169
(br 133
(pk 8 33 0x1cadcac647c975a616cba5adcb3d2aa39455c15bb7cc6187f7559e75e7bd2b50ac87abf612fa6a42e19aa818577e511da5757d25527b0ad2fa4ca030bbdd5677fd1e605f9199be06e2ab25dda25c74f997c76b2aa476e19fc32bb5649f7dbdc4806b765ecf5a612a9151db833ee9401806b210875f453fdf7ee4987f36fb3ea77eadc8cc2fb7784945ed9edd02dfad43de992a534ab8752a09aa6cfb7d4e15bd3dc1755dbe35b0d9f53dac3269f52e998f4433b9faf61d678884adc1334fc8542760d6ae76c5a62a0557393bb3d116a9b5c3e22cbd6e3b06b7dbacfa5403ef7ef39eacf693d76dae7758dfa221feb)
(br 147
(br 121
(br 155
(pk 8 20 0x152920ba79864f01a8e97d2db4d46c592ddd6f9ec343bf10d5e2b3b1bb44d6982b16bac330cd8c324433295f365a647f44912e43c5a0b542696ab018ccfe23540f49d71867610dbcfe69610af6543b0ec0c14ae01d5968ca9347a43789ab7aa97649fc459607eb82737855095f4db8bf755d0b9b21392e0503416afc7b9b07abf497f4e25fd52760c6f57afc08f3ee100e8c01e996c98ee30e488829c735554d9fe5da902caabd4e2e8f6ca77056b8baa8b2ca54d7254749737b9720d2f91d205579be23a65a2e9a5956a7b069a64927cff408ebf5ee9a3f9)
(br 161
(pk 8 25 0xeb5d2db064fd2f84731efd3fdd42bc0c6ec351f98b8764465d9fba1f4a845ba4bb093cea9ab78afbe0d05d0e19848dc4307bf40c7f85ad738cb42180ebcf6e1275f2de43b5d52c211032bdbf0c7656b4a92e44346fa3d261a54c3d2d748f00c354296d3557c23bf6e13fccf3235325523c3add4b69aa5ac193d5f5ac9704d5306b7ceae722c22f357fd45d4df78b589f560610a6a6864859e826cbcb25aba87752df4abd546a130db9bd2d1123)
(pk 9 25 0x10e092b9df86de17578257e7bab05e8d83154ae22c4685c4dec31b818498921ae6090481a8c2f27c1e37fa61121dfcdeba61e12a75c558acec7dc24b8ea06cb6b9947acbe4613e0615c5466661097fa6cb49c03c2ea874b63aae69524f7bd5839b08633af50b3d09dc423ae0d37db845f422331728f6a5b8cea41e5f989abbf9a407b78c36f0bfa3584e34fed78defe7b61d23c2e24a9790862b99a5caf25c2474c336055795e5a114b41a1bda8b9a5a1542d71ff88eccf12056f55aa824fa69b5585e5a555d199a1b5d5c0c65c87124f8ccca0b47f2093fa7924b2fd7985c92467b1242ad6c30bb2c1a4b4755e0bcf3e98bc0a7b2cbcd7eaf2a6481b42173b9d4771782dbc05f957c472a059b17406ae08d6a777981964e5f3c45875269c656b95d2a22cea1f1185fbe1eefdae3743fa89ae13772d799bd866565e1d5ad52df7aa54764b98f4f09792c5ad329910c459ec3e956f93d6f5315d47091ac664f54d5f53bd583a3e3)))
(br 115
(pk 9 28 0x6cca926a9867d8876354336abea9493b03d2f30cfd75398a9fb3fae9f6a2e2936efe4939fd366d25e39974e326970da977eabc48c8350eaf5eab5bb3f8c64f451b4e65d1632ee9fb345af6a46d7d1adb299db9f3c63faa55f6fbd4d3f61653bc925f2afab1269704d4e9d3c96f0e2160c5238d0858c8e9578ec9e2912645744b878ab646e777fd8976b614aefc860e89fe6c1e5d718c89a9dabc1a6776453fa28fc8275b71a5e2e998559bd27f1993c46df2eb9cee0fd6afd71a9c2ccf2e9feacfdb129c277e34ac56bf612fd39539a47dbaef029cdf20b2e847c67da9c274612e1d45e2a157d256a67739dc3e657d32c93d2adf7a9c542aa9b49a8afd9607e5ae7bfbe9bd4b24ff305974137645e12f537fa43a594ab7c461d853eebc52b504d3bd5141304bed14cdce727771914861f27842a98e72d)
(br 129
(br 118
(pk 7 21 0xcb3445ae871bb5b124f9751449c5b370e81084cd10c2e924e193782abeea4d5f865ae110b2a1e6fc9f54a29479cb77889f82d4c5fd17cab92e15c4cedd9ecaefb453910c6e22cebbe25c5e289b9cc9e4df500b7e21a16a0b424f3443a39ad41357dbb4e231a6fcba771cc9e37af)
(pk 9 36 0x4d95a8a49b4a744ec2cf510d7ae45373b85278d6d2617da35cfa63d4429a70c9ea32e6376eef43da14979b178695eb743af697304efc285e3751ba817891427a126ebc6125dbaa2a10ada7a84ea70b02c9b445c5133790f9693abe9abcda0b5a736172c0b6e25c4812574d2eb5d2e7d54c4f5edbf3684ead4e857131e2327c6349d96509bbbc44ff61abd6e172785e8a763da9712f7a3327c9e17add5e236ed4617453c9edf639d5817cd3c56a099b4ee15dea3aad46232eb0b7617450bc9ef554c9d5eadd5a09af5551a4c454584d0c2f2ea2cd27cf6fb1cdbc24c0da2e5efd2a28e76c214c27b7ce59f2c39e4a9b946a90b43a21d27d3c8a325a3c9e1d57d5377beedc399192476d733aaa8e6b851792466aaa250850ea546e2c651e14bf55ae88845c956da6864936bed5623ae179d866f699c2f556bc51f2ff799a45198d6cb6e9f4f23733be4168c55f9456124dfa8e95242a99b56a1b427da721ad7f5655d1cba6910cd12bc45e453982f8d66d3a95fd45cd242f08585baf53d84c929e05a3043f96b95cea229a23fb6f87))
(br 123
(pk 8 29 0xaefe65cfed2fa673630793e5d1b85269964de179a7184d477d916f46f1c66d3afa609850b8a4fafb1bb8d4f8661a28dedc53209e586b674fbc2e4b999ec05d2730a4de05373cfc8afcd718c60f7c92e590bb2c32bf51cf6056c2f85377dd58cee20645691b8da7b13852a59a774fef91fcc67d3c84733b0603053260f0561b79977ec38b73680d35970ef69fc2339807f27cf192e14e0dc42e0f4d89)
(br 113
(br 118
(pk 7 29 0x6efc86337dfd534e599dc58309d9934d695a2393a7744f9af8ebbe691d0ea075e19e15ba59549ec737195df613afdcee206a0801689bf49dabdc6720d09d835599cb33aca4deb64bdbb1ba44d6a9a0f526adaa772b9973951dc6c1b7d562e22c0b2a1cc7b07abcaf7e5235179ed2cbc9095cdd91e85a22d6b3a82fcd8842fe8fefa851f90b81875c629a734a788c05d353)
(br 112
(pk 8 21 0x3b997e19c987fa37e91a66f3db9d8a583b18e658fda5b9b850a71f8e53cc3231bc1447473062975029bd42061e6eae34d9d082f699d8311a4d6e6d279a1a5e71858761dd59999ea25762c209a19d41611ded33c7fd12b842936f15f88deab29278b73b14e0c463788c90b4df8cea81080da4ff65add69b062932dbec67518cab4f7b455b686933d82dfc7cbbc22c16ef9d3a81b32cb9b)
(pk 9 32 0x7bf3a41ffe429a43dc40dea0e3efd62953dbd525fee5cafa38149736423a4814ec2711bd552c30fe155a4ba8ef56f60cd0f5b0281adf23c4d47f935abf2ad61a47bd5bd96c1db814cc56859b1f2de37cea6cfe931beb45991e3791b6e777a92ec19b452cbf68e45c93340307a495445a55bef553a4b687657b79fd94a1cf718c7abbcd6a594eaa5becb7410864f55e7cb78b245818528406cc9b27f8ec2757b5b7118d7f5a39fbf0633814deaa077a1f26ea5b38e4e647f90ccedef08fd72b64de70a033646e3bc326ce5833f8b9240337b0c2abc2ec1db9f2e5ddef5364f6a9a542e527791814cec667b48feaab18edf6c1db814a94aac845fab7d426d25d5e93347f6860294aaf133f2cb7234985cf7561da6ce4660e86f9dcf2b8511625f7413069ecd3252a79949fbbe69a7349cc29ab7ab8dd47739799266b0d3c26c2ff696cae335f8ec6e1388600c2afcaede0fd2df60c524baad533bbd4f64f0b)))
(pk 9 30 0xe26121cda13fda8ee5efc2e4be9187485578a7e27f9e4735a92ee30f9f65a6b7bb0289c2eef18cfa7ac56587d7ac365f455e696d228e830df98f6ef4d10d346fd1675470e871e155e50597a565a0597cbf7b71739b9f25094f2de261871090e377f3da7b4ce39aac506cdf89eb973d9ff8af75b3e9e5f2c18dc97578cf2d7d30b8ef1210bc907e219ec44b3ad9fc458d363a1548264b837c296fcd112de26d0510cd0fb2d0525a2685e27554df8eace5fe5be992d37930dc0bb766c84e0a4bab65b7e24c2c560cf26d61a1dfab9807d13a994ae331f6219b8ce5a8ac305439fd2f9ed9fa42c220a0f61b3c210b8ff0efd5d1edb1b8a1d2d5785ec47f80f58c39f4ce6554ec6f37b49f19e6a3fdf80d74ea9e344c3e6df75066eb14a14539736bcd35a26b6ff4b553fb02fb3a2bccfa7f92eb163ca74b48cf9af2c5f2b98cba5a578d6933ebe7ecff11fd310ff6ba32e14a754f39451407f1d6cb9be993e5163d350557f784b66a5f5a8b652d9797e4514feef34be42b8de673b4ac55d261f370fb55a3a42c0c7f5e90e21f89f689a5fe2328b5b60cfa033f95c682bd6115d9c2abccb632490fc5d47fcb4f3fa65938e59732eb8c162f))))))
(br 129
(br 155
(br 118
(pk 7 22 0x6084d450b4ae04e688982ea22c19b5a47bccaa754d695584e791d032876f875f7a5362b08c2ab52afb6c90b2f5ac1350848ed0e2112ec29d30c503ebc5e6957c24dff9cf9f2098245b67f7436caea9f26e7b4d0aeadbe0f439e4de378bc46c21a0cca893b0aaccb9b98f13d0dcecce79450bc23ab4466f6d8b81be9219ec1e4d41379837e43a108895cf28761a7)
(br 121
(pk 7 22 0x15691360a6a0b3a8f6a25acdb3bfb6f8bfc3c21d0bd75be5930baa5b0b8cd35924f986f4935e1d9b876df31ec34be91821e950bd45bb0cda9821321cfb6faeab88c61d27cd19b12e55e1076a2afd2c3f7e64d90edf9f09fb7a7)
(br 82
(pk 7 29 0x4d60c3811d561d898ed82b584e97cc384e3b09395abecab192adfea3aa94ba2d85b78624d5b7c8b0b8686670be3b627a523edcab3aa4e174985e43e927dbfba04d85ba17f551851f4a68c93e13a4e933642e6d610be22d4714d35a9a9bed29703e542c7843ea55ebd)
(pk 9 28 0xc2a21ecb07acc93d269d27cda6fa9c2cdbab30ea9fea384bcd9b41e6e6ddb86ea77526d7a8c6dbd26d861704d636fa481f6ead0eb74c7abd566658dba17510a8cc9e31af54ef54907b49add79e535cf9347b19e96127dfa150bd6e7fa8e67e8db7144baacecaf86e616da8f995c19b5bf330eacee482d420d6f924a39fe67318cc82641dd59b2331ba74270478b9e8b28547822630b30a34ab187846b9b51d46670c8cc6e72f44fd6cc5d26951c6ec3dd2693eeb4da8cdbab08b49113ca86ffe4696168b0ea5b234d6a108461cd89c66a33c9f55f7cb756f4e2aefc31db9478782f079a70c6ecf33b696e3b1ea7782467a88b25fabf4db6da4f235be44f9f870778672f57caab49d5b6331254a6a1d53b3e8aaf81367d44cfcd0c74a3313ff90dcdb27923ba8888cdf293b0f748addbd136ea059127e0d2356b30c4e26d9e75a2551db0ebc22278a31f565f8e8a3166a1b6d64fef4fb5fa44c241e1d493f6ab7fd44fe1c19c50a9c96f86bf7ca1e9c194d5152be5ea33cf8e421e7a94cb8ddbb43bb95e31f86cfeee93e46e9dd7a2be8fb3b6e918cb1957a8efb19adc619ddf86697832333a66ecc62b4ee4e6189cce0fdb2b))))
(br 161
(pk 9 29 0xe463439132b0cb26c84e11e5daeab19b0adca38a8ecba4be916b58d57a669ae392bef07754b1ef61b3dfabf37fe49b5f913cb7584675e10fa66b78445c2b11621abe6f6ebe4ea51d24bb5c098d3443aafbccf24ba566aac567b51c3caecff722987ee13be48a2e41a0b444fa2e9dadcaecf0ac541ed73792e6996a8eb554aff6c0d0b8ada2c2650b68acf146fe6c51f7a92d75e45db0a8747636ea574fd1726c5665c6e4faadeadb36f130e8541f2d032de8a654daa4bbed017b5d7aa6be4b52fa49684d4c51b5826c15782defabe0cb288b9a7aa1d5c2c195baf5de3db88cc883e8ccf3f4dde12eb0cb21d064ecb5a5f4aa64fa54f6f95a95de62b51bbcc49a8ab875e84b0c435a92ab56fb055c9319da63f4afef846f0fef3d982b27b9e72a9715dead1e793d826b59b7747a9da8c744b9ea1f2d117be6cef6d959ea177eb7c1357cda796125c1a8a2aa91123)
(br 151
(pk 9 28 0x7134852f4df86597ba1d8c45964ca3b0aed2b41715ebdd360f0e826b5aa445d8c3bcbe94d3a2669a38b2a50a93d6bb1123fbd6a9209ca887657b0a3f7b176b04dd0cb1ad6b2af85d2fb881e82f2ba409ce95f9692e717271ab9f21c3d93f3fbe59164866554bb96a28f0e5d6992729b31e7b9590b5b4ae969252fea10c7bc89cd3a8559eb19cb6c3202cd558ff8aa3aab3d9663c76af15676abb6a3188772de26105084d918c1e31338ba5633eb6616d2bc153546d13d25fbbdf43143bca852d0b935852e3ff6e6c07e12e62e70e559dab487f742d02bdf0cc37d30c74c2c3db308ede43ba1a5f36e9a48a37b88556ab1832da3dae8ec9e37ebc3c971568ec2eaa67619641e28643fbc915d58b535b4b1255c8602fbb29c58f1ebc5eec32303dc6bc7b10fccd257bd8862b328673c21be85ad5aaabeecd2ef721414990c23dda483ccecb7138cd9b14c8267bdb1ea16d3549778538bbdbc3de1a490f0b749b75ea328fdc92dd8bba5efbe09d266cc3369ef5e1e2bfd5e42ebda5c1)
(br 159
(pk 8 34 0x39f77a93adb0ecda938765b767d2c6f243fb44302a5ce46bc3c50cc742e51eacb5bf2d43d2a2203393352fdf42da8b885f0d49d6622b12eeb9b02f157eaba314f6339519f5521d7b30bde5be621e4db8569e3de9c26df0ae1d4552a38676a17caead0cf6c21891570e6b713b3793a92130ef3b6661e946fa30cdaead392bafdb251d38e43cf57b35b9b369c41e6330c76275e81971079c8c70ef23d9dd630d67b6f15ccd5f3d697dcef171deaf3b311ee5a023c39d84e16cf2969ed35390bf992d7a9ca5f059f)
(pk 8 33 0xef176ac1aa97a9976fabec2495d9b114a85c977ba5b349a76751feca09db37964165c857be8826dd1ac968154965e7b2cfe9bd7adf394a9e42ebf3acdca3c3a4c9b671d92d2b06547f79a04b7d1fc9ea9b7ceec078a387af55e3fd0e23e11b85cda679a2b1d9d4cadba508a45a358c248b37342e4f28a5cca956d8ed9f26a6a70f5cf3a1ab9d5be539160d10d2daa70535868a1d0b69a8eb8458cdfa934b3a8567abcae32a8afcea016a941acf33d7eb2dd8cc1e4f5485421d8c7b68abdac9bdb345afd3f1d48a9b37ea1371644d8616c6eaf244f6c4d90ec6a92ad4b9e3301b3537be216ef9d42db3d34baa2af8203e9453345362196b913328cdbfbba4d212b7a66a9ddc33d34d177e156dbad97a66c2fb7c5da3ac6b51161d2b9115d5f25cdf530b71)))))
(br 151
(br 176
(br 119
(pk 8 26 0x15232cbd403d2a2aa3ddff255a24d1e58545fbaabc8423f9581701fbb9d6a7915999ef5f1d5863f95a5c4bb2d9c68b6758b69266801cb69d43bf8277f8cd3554290e677d07fbda1dd2dc6a3ee334d3dc0cc11ccea108cc28f2ce60f12af2cfa4daf9b5564c054bb4b0cf29287310c40191a4e63c1eeaaaa2e2933fc14d94d4384e8aaf968330e9bf9f47b6cac62ed817cffd27565e018bb08f05b3dad5847a74b3de69f51161fab263d4511a8ee328ee34d418cfdc7fed9c7acebb126b6a07b39ee632458fbe4784585df52dc233d274d9227a7a6d2ad1d7ee9ae2b551ab55667159e4c685a91ec334e8b2e67d43a852a1da5)
(pk 9 26 0x3b71d263d5fb71f84c3288e70b9e1c641e6eccc05ef7d365f4c4fa4e211f52e452922bd83a714558a1cecd96122949f65a491da28cc87297f0cd5f1702aa8cf2c7f8ef632494b3ca09fdcfee13aaf716fb53a8749d01680f4f77abecf49a7c3323055533e85b667cb4968b8de7785ed55f0eb49a1a850e031bea8cf0c0a61abee38f3cb2f5d16620e6fe7b454eb76572ca8e72f719b387210eaf6d5e319144e28f45969e41dd5874c4e4b94876209f414c52e6755518c38ffee696adad48b6b3eaa4f2290bef755e190e4bce9b4ac2bb4c38e6e319ac5c4ef0e9649e1561b4a299db6e46f312aca65ee57469a3bc533a69149581ea3b7816ac34115c981e9a9f03c567f7d3312ac626661b38df4615aaf6c03dbdbbb1a8e9533e77dc29490a674fa0f3cbdc74aba1077dea11a70ca36188d348327957265af19269576f339a4b9b6893c4c611b0c1f5f3d5f4927b98f08eac3a2cab0edfc9386d2f71d87a5))
(br 166
(pk 9 32 0x1d38a15a2a567b06dd3e80cdfde314e875a3c1357cea6d25c2ccd8ac3e77499bd177e950745c5ba2375bf49edd841d1016855eab52687a7462098c1d28f9d4971a1e79ba04ff5869d5acda9b439594a1fab2977cef249316b59559b67bf5ceeb18ab89b9a49db67abe25f7c5c5518c9559b783306294b50f5f36cace2aeb524e6d446defb916668297bc96dd2f19247192b1bd92167ab587492eaa5278556a656d864fddfa3071cd8c5833faf452a507ee2aeb507c926a8d2d14a5cb5f796b6738cacabb63df387dbb2a2c8336536decea4f496e86632b907d8c3f44ae6dd2937bef54e8c5a2d9ea3d2450c5be8a18fa92eaea5078272b0c53d2d558dfaa10d7eab366dc5618db4a57f3c319d68bd225e54d2eb1503e68cf4aa5f9cf53d85586337273)
(br 178
(pk 9 25 0x30ec603695543e2960b4bacb33d6867fa2770b2a22bb190f3621a8e1e2e8ac90ab6393699ce6152c9af92aa2a8b22a69eb0fa2c9bdb10cb2329187e4b4593644da43a0d626775a6af80b47bedb9678ad4bad93ccfa16bb74434d590b134a805a3241a4f0b80d17d4922a7b13f3d875ba1551c662b5a0ac8589a55ead1f0e22d16f03eac9bafda85d4fcc4c2a124e8beee862e958866de799e5221f0d29354f34879cf3465ab189eacf07e651487c9e0636c21c8993e88c5a2d9ee751d56de05fd535018c42d87586a155a543e514fb52899eba2a03c669b44629551d56e77bb596a52c9df066f69a190745a3d5f2a974c1919ee4b4a55beeb0faba8c05587a4bd92f7288693d9fb619efa8e256d5c7f07b0d5e171986660c86e722ed98f7dd7a7d9b136fe1d80ccdae05a37bf13062ace788cf6cabdd85f51c432b8ffa2597b117dc28bf8cc9f158349557bed97546564db7d0e1bd5e4b3d2e61d60cc419946f60a3a67d2eb7d3b155e456dcd8de62438c40cb3ea7396668d32fd36fa1a4cb1c39255166727e43bd877a41df521d576b13a150e675092fdf18833c1b3fdcf71737cf7b5d796b7a9ba5c1)
(br 186
(br 179
(pk 5 17 0x1762e1e8b5f9bd6466f525e7fa8a5f079ecc116c0fe2aa7277)
(br 158
(pk 8 26 0x199fd7a39854a319cda5aa2653b83c563b3fb8b8c59132361c323916c27658a65527b3b5eabd5a33aa45696ac7be390d7b85cdf3325c7bc31fc6737b6005219ac56732adfd367b0bedafc066de1957dcaea3e78aa4ba5a11a150f155e4fb88e4cc337b289cfb9ee2e32a1f0c218ce6f6ccfbb0735116ca8b4d50b57a13b45b7cf7713fb7abd869692e17068cb366d99988fe7ba4d1ce8da4da8d3509cce931dc919b6c3b6de18342ebda5)
(pk 8 23 0xbb0e96dad9bc159de49bc63bedd02dad974b26f6101b773cab36d75354a81e16cf7b22eb9bb45036a65a079af0e031594c8cd9ca921d164d19226218c52d4eb099eee870a0530d37b7a2e4badab6416823c02d611ee9937ddc913e5d0b42e1d06bd5ba159dc9f36b742ebf4dbaf3cdf0fda2d2d752ab0d4a773db7454757233ce60b3f99514c7ae863b199eeb1abc1e5af3c7f0e6f79b37e10b984ec0f968760b4b98514cf6dc40ae8620e1d1466f75fb2cfe6dc998f4db3fb0dbb19ba1b380d3b54cf07a6d4a219edbabf498ccca621db3d5449ad79e3121a7525ea3307958c3c20f7ab746225c9bc3489a7e32958df4a750b627e6f6dd16114064b9b5c53f689dadfa689e783c1f98f49e0ced7ea75256ca65c8b1998fd1288eaa519886df3157)))
(pk 7 20 0x4fdc1e877115c473a5295862f657d0f4672fb6689eb8067b17307cb8c414275bda09c68e17158ecda5a0d2ad43a18d7c90742f8aef714495727e75143282195691a4b855273765b9b0ed5e0d48f4ea483d6828751d461d1582f4a43bba2999eea537cd)))))
(br 155
(br 125
(br 121
(pk 7 29 0x1af552bfa596e9fe9a82cea10bdaeb0e85f4974ce3315925fa49d3866f9dc28aba4dcd3442e81ffa19d3f63af5c9e696951dd95e4fd550debfd443e9a73d48d9f125dc02d689a6ad16372ea5445b8d6b7a9ed4ff33e9cd93b83)
(br 115
(pk 7 20 0x6d14cea8987b6df7d8d3d70ea71766853467abb8161e3cf5b0a919f6d2f9fa6050ef0e84149db6c21ab0a5f2149d94786af5bbf90f3675b49e41ea35ba8eab366b4292aa77cd5b83)
(pk 9 33 0xf90694af42ea382b1a682ebddf30f4815876e609197bd655d6957ec14d5ed8ab14b45947bd420b7691e16c135aaf423d511bcdd75e057d1cbc94d59949b7552b71ffad9f6de0cf951dcb928b0f052568a5fc29b8155552cf3eaddb667b45e90bbf49e1bbf90ab561b8c9f3d93c277e9f4da5042f7a2318f089a5261233306e168cf59ac31bc90be7b6e3cf310b7d2dbf5524f519b20f24e3b08ea3a8c2556fd0be7bf918cfa790a5b429331bc5b0a3d41c232e2e2e6a118dbf5a61b76eb48df5f3a0c69ae155ab43acfa84b99f4f3c1abdbacb609a68c2e50b3f0cf20f9b28c290a9b07b6c3a7ea6d865ccba13e9a70ee1d9b8da19932768413d1851ddfe1bd1ca36641adf2312547e6526911e7d4e05f97eb6cf2498dd4ecf9e4c1297eb6c63ab275830f07a67611c8d3eb5b2960f3ccea4c0bf3b833301efeb7c2499b237616dbf59ccf9f269f6b3e1467eadd6cb9e4d34655ac66e2330d39a4a31df37e9a76cdb2dff54ef31b93d843c1bc8f556cf9e5ad99e199933b0b6df2ab9b87)))
(br 121
(pk 9 25 0x93ab3d957ea3716a465a3f85a6a5d2d5d4c1a20d32f95497732a541aa92cbad46aa9d49dd0cebae13a16c8b5c1a2eb5e49ae3bbfde81b3525fe447bee702f563757055f916c1357f7dce754d4df114b92bae25fd45ab7a1c3aa31b947af273e1d8af9f54a54142e96e0c2c91fb03a9525a97f97a897ab61b3291e0d493d55d35059d5cec1cd873ef8341fae770b6fd68f27eb59655f51806ae00e5b3639f5db6b59655547350e9d5269c55ddaab976f61b45a74ce01cb53601d3fcb9c6fa2af834dd92e22d86e3491b2de9685d83665ce0d2a5ed2deb9f2c32be1a4f25df4163fcd492ae757ae11fda2d35086f5eb05cc3ebc25f9b895b9b0893cf57fc112fd5b5cde06116b9989ab7b6d5ed74aa1c9ffc9f3461ba8d356b9f207f7e6078eb2c90c079103ff547f257df0ecdc9d9525bb62c817dbfd34b05199bfae7ed11653e43f433a19ba8eaa64207cb6512c9752d15806ff2ae596beb37f323714b49b285996cacd81e37c0c17fadb2e8ee6ea34abd8aa9b5d514d4162183daeaf1ed2e170ecdcfe3300d3e0ac386344cfe52c97a542387b5d2fabcabdb4b4db1701757da05f6c1e93c9780d86ba13e2eea2ccd8b22be1c98f5db3751fde9)
(pk 8 21 0x4b8f9377dcd3a8f61bba80f49a66a34c385829871b9b69cdb7cb934bcc66a7149b514fe58e68504a68db87d2fb6f06e93871bcfe6ced8c6eb34fda4e330cd2eae18c276d863290904b782674b27d7d8cc7b01fc926e706b7d529519add3557d5a3709f0628297d70b8adb6f5b9c9f0abe982dae1ac4806e70f7eb7412de32fd937cc37a73fc1966ca59bdf817bf3d9973fbf76c370a1ba6c1e03f967)))
(br 186
(pk 0 0 0x0)
(br 163
(pk 4 10 0xcf0f95d5ac30b6a9616b85553)
(br 157
(br 118
(pk 0 0 0x0)
(br 117
(pk 6 25 0x2ac5ce7cd530cb082b749f6fbbded064889711397b57ac377a1e6ca5f51a3fee2946f945a7679dc877f3cc54673157b9c1e5bd1)
(br 170
(pk 7 40 0x4394b86ad579474b8ae242e2bfbb080c9f778c21e5d2bb8a8eccc385d5b4a0349a4c8864baf4455e29548e3c239ef7e65e9534b1125c2fbe48fb54be25cdc871252b39ccd156520aaf58cac30a8e48862334aebfeb0455d7a0f71758dd455e0361778acc40ebc3fb342ea74beab32c92b9c88a5463367f10ede2a07bb9d676cf)
(pk 9 41 0x309de30d2fab9d9e1511f32e9d41a09aa6a9719c61830ac30f3f5e49081f97abc5212e307aaff4fecbd47056184b8c9083d7993c53eecca5452cdcce7595cd32964f503fbc3e09b7c8c5932e52fa9c45d5936bcd5ac34db7c30dbe1d5a54e2a4cb263c6f122b369e3d29b1cd1fb3523d213ccb2f5cba30cbcd2275a6bb8ce6f09569edbec29b77b06f53fabb3e48291eeab51d6aa39a65278dcadcbe97bc499a634a9d4c2baa93f5ecc18a935dd9e11ab87af98df0cdb9c289b07c618db431d4ca57d01d7c2919c52799fa799a799489e49e64614b911528552a7d26b8c568a417cccecb6f964e43e23460f1e7248d9b54f0616c063a1ee4184ced29fd5e0f5f80d562b3dd878d8367964ce8ae7399a827d867b52bcd362308f0612ad3b9659f2423af80fdc44feaf5eb08b8aeaf9e62305ca596220d2b994b21f929709b9257489a4d5609afc3e22032354dbecf25cb2e73107c4b80bfb95e8d87de594565aa4a4c7886c2af28cac62227f4dfd85d9a0a232cbd5e64f249885d6a3766535338465744234d08cae7b7aa54ca4f71aacc2ee67f30b8dcec49efdd026f30c3c6f3fda50e9fbbee76e80ddecfa7))))
(br 166
(pk 4 7 0x51b0725bb4da9d6998317)
(br 158
(pk 8 25 0xebea7d7db7d6ea14b6177bd1c433dcf72bd1c924324ef83afaa12a9dc5fbc3b48f7ab44f740a296d2a8761797076e3de924e8c695f71b6c6930d0ac25ee0f0506988627db3f7525ee139462e793d9b55295c330f32057de7b54b8a4bdf3cda2d89d2b94b6df6e31bff462b73d9d552956e9e66a148adeeab4e50cd81a877bb8d63664f235b7cb1bfadcda173daa4ea956ee0cefbd)
(pk 9 31 0x1d7decbc274b6653df3c45b5c90b3d04c3a7754cf6a7063c24d69dd4d7a90687c67a8ea39d4b64fd6b54a16b973ca6cda099ec1a5743fa986ef1529f7cc19594687021ac6d0dc63307fbb5b36a4d47054169d6e33d9b5fa83659ee144db4ac41964566d9b126fee2aaad18d374661a8c43199ed85f4d5275fb55596a9da9836798f99460f1f21d3a9b3684eae71936df2e6b50afeb6e9e480cd75965957b0c56a33cb3e6a4864b459f43a957a8ba6df6e2d315a8ed1310cf7e62bfe62a7799b5c3e0c7cd5d2adf553b6e9840d51b0d4287ef18436dc90874292b6e9e4da3b54fdbbc6213b6c24fe933fd86a3abd5cb277678f714adfbcf277fd30d39ecfadd0ead536f554bacdac1854762e4db3deac1983799de0db19e4cfa993e7afd8f36ea74dfe9fcf3595a897add52757a9166d3061e873065653b4593f0b65d7436db2f4b67b1164187c2ea99956a6d15855529094ef7dd1dd1)))))))))))
(br 129
(br 122
(br 133
(pk 5 25 0x16676a4ef903accfa318d65d6785dca4b0cdf45e6a93693d7ecfa8eab54dd623)
(br 118
(br 84
(pk 8 23 0x3fe4730f56b94f70b3b40fb13288eab7da4d99096c70c9b81efe333ee37a21343c2f3288feb1d960d1be103c0f05d17d85c629355947dc1a55bb58e17d533ec749bacc72267c468e11c207b39eeba67dd4e50d3fb2e07aac9e22314db04fecfa4c0bfdf1c213e91816e88a591aadbe4dcf9cbf2667ed267dd53b6fc7982c6fee6558a8ef94dbac7331e557bb1dca17e7c97c8956fe1c7be9db9e3f9d8f687a6ccb39a4dd67688c76bf6389)
(pk 9 34 0x981e4f875f211a6fb8f4c2f44d1674cf9cb071cbf7bea905f4942fa3e853e704a9a99ee0f710574c951622da2c74fcc1172e72f82178e60b3abad8e3e797058e6ebd23b6168153e28f1fba10b83afa056754aa691e1c8bdf2a2eb118e98411cf11cdbb558a1f99d823f73ea8ec7f561a24f2cac5d6670bd475f83a1e120a9a617f9d4f257c2661a96b9bcd32ac13ea16804ec6b4a29aa4edf3793dc82df284545ca5d49c62733b7e481693584267937a6a85aa3ea26d69e44544eecca4e750b61791e4da980b5be62b5ca6264e5d6a2146264c550c50c023d3b58f364272864e1cbfc850bc50cfe75728e7bedb02f0bedbb082173b11c1188b54d527d6fcd60be5a899daf51cc3451d2220d3385d8e697f758ebbe4da98ffeaf361370691ce841a326ff11cbcc5e2a7049f12d2af503868216573faa6231cde667511fe20a4dbb6dbef94f391e0bced1b829f49f3fbec7349817f1aaf579b77ed613b1ca1a757fd2aa985ef36e3c2108f992a8bbdc1ea3d9f))
(br 166
(pk 7 23 0xa9bc36ec31ab2afdd3a318d354c9f3e8161b98f7fdbb426d30ce6f918c211d34e8d33eb3858fe70d3655877a5d62c9eb583d3a30f4b97e9dc2fb2dbb3e9d5ba9517861a549e1d4e9edc9f57eb1a4cd2302e4e759adeadf)
(br 121
(pk 8 26 0xa0e7f38ed70389df3b308d3cb3f681b82609b84fa3a423a98f96154f5c7358b3c9eed08c74231705dadbf544b2d71ccdf22236da6c1ff66383ad2a29d33111cdbe6754d624f07bb8669a9dde6cb0e8dc46d76799d37d6513b445472cbf57ed7278e6c733ac5d6233fd08b5517d8e65712dfbea22a9b7daeb30eec1610c9db5f493d360f4e858761cc4b373f9e58e0adb4da741ebf18ea876a13b78fc9dd473d9f55609a853af685cfec103b3dae5758b95f676b888dbc7730f58bc15c448c5db1f3758e667679e69e11e08c7f3d70681dba306cc2ca3252a00e16769b3b5853aab6b99f48fa3a03847d6de75ac4ab26ec4c3d655b3dbd662ace7633291608b17d76867aff207877e5194db0446d755ac7ef0c62c8c16eb7dbe553f7)
(br 109
(pk 9 26 0x126fd44ce4fb1fbaca3ee3cb379a47823dbe720b016635faa49f6f9e5aeeb09831ceb2d8fcf282641a6993813d160a72946c42f02616de356cff338e53e9af2b9762fe49d1bf7ede34fec16c2e767534ea4a8937ad85f2317cbf67ab481c2c1782ee4164f42e67284c2ff61782a8d8251fc93547d60479a85a74d672a485c2f05c9c6f4959a4ef354c8c1dc1f8b799649f268bf94ab230501c076dd09d6fbf30d6ca023d9d5334e8f0470a67e0b97c8e8eec1023f2e4fb33f603ace69674435ce9ca77cffbb351ac5d6a38a62f99c2e9a211ca0ee2dd8cc88e17fec0729936849bd6651d28c9288e48d857ea3a482fd7f305f6c80ede4df93187217b8bcc3c7db91c8bd62926fe57c962172c0a1731d18f94ce9d12d8eb107a5524deb41d046deff67965aec72ac73caa3b8a69fe9d61378bcc70bec47f85e6755b658669aa250957358547942c79379732ad9cbfcaa5247fd58f36655823d2a3cfd327a729be19849ddf7112d559ea9a8cfd618585e39236093b6661fb269b84e12d97420c8b874b999931a8f0ad10f95f611d10b28f2c82da7cd2ba34cb3a99f7be9233519827f829bc2eb18a6df7aa49ed8e2f3eec5f3ba6385e23bd)
(br 97
(pk 8 33 0x5899f56639cda1b76504caaaf6b92ae8d47e5be24e99a95c490ff32acdcc3c1156a21572592bb74466cab3b1348b6ec66d1cfa81eab0703d44a245b67f0cb3ce536c7eb1bc28f3eb051798562f32b8261d0b8475098e76aa510aab755992444fea237678ed54ae1b85e57ebd739789d693999a412f49b9fc141f82619d9982f2070de7536bd378147de5499c308baa608e6a29b553fb09e53afd37847ad2880b9fa4239bdb47b6b445621519b5d55d60a56d101f2f28f3a8799fb6166da6dca1d8cdb616a249329d4eee51acdea25906b75bf62d44d7b53)
(br 86
(pk 5 12 0xeced26c8dbe110b08e34cdec22daa633d63ca1328c9)
(br 104
(pk 7 23 0x23729da41b7472ff36a768a6655d3958c8accc5ab8769cb16fbae3ebbbb4669b39713fc1ef36798b2312c76fb68a6a1d93d1f4e5cfb990a8fb6625bce8c7b496a3c234df58bd07cd0b016ed08c3d75e08eb9b923ae874872fcb44c43069132b5cee927251ea3690588dd61960b89843dbc9b79937341edd72ac525d62f)
(pk 9 33 0x156a3096b9343ceebf05b39589dd4797173d72e88b1d36509b904c91a34cfa71a36efcbb47b5da0f51afdebca28f5a76b79448c5183dc57e25cd1a69abd4eed257379ca8f58aa3b67888fbcb34aeab5495b2701fd5ae9a93edd1a6a337858ee7d0ed4c3b71d3416df546927cb96fc69d99273797e5fcd05937ad455a23e115a2ac752563b14d4ae56eb95bd64f8d044f57ee51a651d85bfe446f53ae88edd251c6b11665caf542d48f6593ea32b9bc2d53d44c923b11acdbadd331e1d04b7953a10d1ed72b88cdb60e918e5a16eb5d52a21676cb519bd478ee0b1789bf52695d44dfa176877a49f068d303c5e02e8556df374269a8d30becdaf8258bda0cc50cecdb19bee399f7ea328704ae1dd133c9a235d20cb23351f581e11c763e9434928f178d2f5c128d1a6c3e67c8c5bb6488a4785b0bc4651e720b1db66a20dbd)))))))))
(br 118
(br 170
(br 166
(pk 4 7 0x26891775989baf4bdd7f3a77)
(br 147
(pk 8 21 0x37d8fce55d3b96b44d931e3715814497ee2625488416716cf9ad7b1063d7410d8cd21b746fab9eda2c2e40e9e536ab57afe6935373a2b4397f84d948f37d5c8844dfaf6e81cdfada72fcee590ab3cd2dba5d15ac77619e68ddbad748f0683f0e93ea7365546b9d83788acaf05138e72abc6e29bfefb51626b185306a8851881ba4eea9177743284f5c04d5ae4bad705438e9d382aa2578231ec73fc62ad17)
(pk 9 29 0x2bcf721afccfc19d6d9b2173e99edea91bb89a6b7ec7dc733f747d39a25f8517ef6ad3079ef160d2ecd0fea3cd937963421be93ceaa9c2ee24403953343d6afb14e1e50d4272f3a0d0baab8bc803f280e221e91f62a71b8342e4faab7da5c5ef845d5728b6c6fae6398f6a110f32a78a928cd0989dbf0d27c9a5672a7b7445be588eaab8a9da42ec11513ac72fc0a455f2eac7340710abdb6dd84beec5aedd1b93dbed209b05542e76050fa6ee20a47ac72b175c381e07917d97534338aded1893ea72ee3b3344d2c43499bb077471cdcdde2c15cf0de1fb63bb286572b1b749f07b9772890d6db61dc70f728ec62652e884348cfb61c25b08443db6af30cd25ef310c27ac09af07eb1a68dd5a193f9faca932c854bac73383cf687758fd4fa227b7f74278ebb81a63822a988627627a72c593e11cf2db37ab585ca2e73)))
(br 186
(br 214
(pk 8 28 0xf7e5a9cd5a6b5777163b6c1e9b1dce65a9df3c370705de99642a7b27bac9d1cc5e05b4b02f77242df069ed89b1deae5221cdd4cf75a28ecf622ad5af4789afda99064f578ebd67b0a93f1cc0f23e63cc05cd0d85e93638e667cf9d068dc2d93ccbafcfbaa05a9ab5b687ff80b0563afdfa9543d7dda388298bd68dc13d7a1fec14ed6393c2f3efac173b7204e1710c2d50d2707e87279ec2af3a7)
(br 176
(pk 5 17 0x2bd9c44fb5d5f93d530dbac2a0a178e7d453296fd4aa6c5)
(br 181
(pk 5 16 0x86ed55a27b639741e7217aa61a06d39dd9f037adf695)
(br 166
(pk 5 25 0x67adf49b8b1d2afd113d9219a6ed1611e72b417593a2f31e13a4ea70ded68727e2742ebc8d)
(br 174
(pk 7 20 0x1355f3db2d50c0ef7611da1917ad043ab618d8f37d842f2709c1a286d6df49c45898553436298d313de981ac781e2821a88881e2ba9ee5ac4e077fd2d873c26ffb449f06a986fc11c4137e29353ab1e7fd47d7982ae1444f861d53)
(pk 9 32 0x59cb8a6c3211ce0a44d6a0abffd02f74c1eb743707cbe93a20ae88e61b2eb7dbab19dbca0ee888b898f610a77e7f57d3c9aca7b03faceb65cfd17868473b8ed0a65768f0d9758b6fa6a7b0bd682b180e5d1cc16654d5cbac34c1771167a02d440e1a5d6f95dba29a6b524d40365be99a2df1114d0e7b4d3042ac76f03589b74d0e10b5167751e2fe28bdbaad08eafb589ab5bac88540e4f6095cba1b03f73ff347d7f3c0d75d4cc154599ff621d14feffb09ec344573ca068bc8a2e39fb3a0d79f6baa9eda545d0b57737f3d856b0ba5f2fc5073f941bd1e0b917585cd279edb605b4b1caee39821bb9583c172269667cdbadb612d5dba4ffd8775d20c4436cf2799c9f63a6cae1787e7d8e6ea7dbb4395d59ea6fd8ba16953073c4ff083dd6ff9ca2182c1cc19a8734f7202bb5f63baa85a28cb9e4f6f9e9bacd2db675913ab4793f26b9a996b03f111e9dadfa21cd278141cc1db3a937aced6e9ec3426d0616753d8c5ee0fc9aff8171d6b2205f5847ec0f5adc86772eb0b8190859ec1c0b1ef3d4fcfb68b20dee0bdd02d8431399c92f83ad5d627fecfdc59dcf667ee93c3d1823b72dd03989cb667a788bfe57445b))))))
(br 166
(pk 5 22 0x17513149c1eab0543abc45cadd74c85b0d8581d0b4272be9c72467abbb5d5f4d)
(br 160
(pk 6 26 0xdebe1d278dfcd9e23116b85b0861695390ddee23173c9b28a67d104c1a1d89dff28d3a1c9f91a6f)
(br 98
(pk 9 27 0x68b6385e06f583abed7009e2d2f85ad67711b3d5ab1cfb3403cddf0ef5f91e511701f9115c3c6eb50b06baffe4ea7e22dbe2bd7c29bb8eb07cd7bb958e363b8bced06f85cdafa05aaf3784c75173fe17231346cd1745c8b672815ee7705bacae9385edf299210bb5d0f140a12f953c0e1e23ba65a3c71109166e3dda3160e7b279216bad6be57c45eadac6579a171cbbe57f70881ca648f2b88b136f8680de51b3dced13c8dd422c70515269ce9c1194e37342f27ed72ba7552eb0ab76299d4eb39ea2c08d54ed58b1cc79b440858e53e508ddc29916f81a36639cc1c77178475c9f98b0db71ecb6da47b516dda5f2c93daf5f0a605d1118375f6b9cad049ff5bd32682ed166762c260386a2a47fa8568e7fab5d3cd45d72817678a69bc5d890e73393ddd69b155248f1788f98aa9b74c8af356ae50857ef328e1e0ef54d4f791e7dfb)
(pk 9 33 0x6d9ae14ce2363b8974267b2cbf58e153ec9f079d3380e56e235c1f1e88c10b1d0eec4a24536039185fba05a8c9caa459f6f2247abffc05f042f50ee889b2d74b67128fba1342dad077f660b7d79829bd657d395e0df1f742f07b04e63a0847376dfeb0e04f96c9f8dc1e9b5ad111ee817342f57bad0ec116c26f29a5843b568f3d81d633a994ed3b7fc8d365ae0d53888da282300f5be7477ad0b539da398f7bf3b8c5c7ac57821385e227db958ebf111ba82d1da2e1e89f8b03c8bae883b4e2b0bc1c0b8a2306aa4d92ad8d3710782e08ac2f113eaa1abe46bfe31a74c5b7c9c6bfb8ade4dd03875b6cca05a5c79b251e6bc5af35c4562179e47375c380b771b298ee0e50aa3c4665147facd35c5d5f5f0a674ce821d319af50c87456c9344e0d3ac2622c75a702f4e6f7aee9bbff0269fefa540e91858cd3b04677d6f73390e2faf9e4238a22dff3ee5b1769cf4c29ebabc39a783a36a223e61d623af8264fdba76b7c16a276c12345337cd47bbd41707094d923db2e2db01c07798bd68178b84ab4c605fe62757a1ca60bbee54c14681707df04d380cad4aede7b7fdd32eb0e85bc1798da6b9))))))
(br 98
(br 121
(pk 9 26 0xed08e3964f97728f18ec5ea1a60fcad2b32b83c9e17953ae15fc30bd23d24579aa9c63f3233e61c5711bddae0deb1dc2d6e1f75cce6276ed2144c11c1b353e96f4e5fcdbd40e170b0c7620cc2c9ff762cf75bf78169e2d6b123c706414b1c308fdc7d0b18dc4c3c584736cf1b8474f29364d4cd8b27d8ef72783ddee5ab447bf595c44163602f0c0749778511896ab3b5bb08cbacf78f6f95d56d755c730d3c7f87078c77b83fe5ec510dd205b493edf6ba49eddfd6721a3b886c2f6f30c4649f941635a6a34c769b82d98dc476c39be0bf73dc425b879df360bbe98fc441e3b48fd9e6f51dafd7f6092ea63a2df7cb458470d23c6f5bae8b531f9944ebf99a8f6ed2884c0b6baeb7d08974ca0fc9f6335b5bfd9a42d947e4ed58cfa1a493badeac07279f45d6f231741e0fc2c7e944cf6d165711b1c8264fb4e75b7d991dafd6a5727d367d552e9d70e2f0a3dbe11dd0c6ec311eb43adcded27d25f0fd4e7b3b41a3673)
(br 112
(br 151
(pk 6 17 0x3fc753983f6bbdc15be23d6053ecd26b78ffb104ce515353ef9bacf3c3279afde5d0283c6b49fb915dc76283b6df04c166f23)
(br 109
(pk 6 19 0x8a6692bf30c2ff547710f2b84e512cc3c15964603fbf2f3c783fcc139c784611df9bc173211c99476d9e0527ea833bf679bdb6aad25288c3ce7ec6ff9)
(pk 9 28 0x558d85b76df7abbc464fc08f876608f4e5176a289a32d2224f5584758c901689b24f08e8a272b84653bb7889e079de2d6ed28f6e3d5490c97fe9ca75728b99a53e924eec4229e4cd94765eda4d679ecae6d09fa9edd24eb44e60d9f4f4ddfe628f1dbdff2491bd3de6f508e8ab35b86907acec376a4c0b5987a2aa84bf1e1be4853499915359b2cd740b7da21b076d17cd2d889b5b83d55053f8541e5da3de29d3caecb49a8e9b598cc155622df799194eb148fcae17cd7510b79956cf2f972e059b08dcb95d9e58d13d98f5ae25956e940aca9371141aa331f4dcbbf8c64f08279768e611a94ff08ce646adc31859e6acb18a58a884b05d755b3cdbf3bcef347c5d26b7340d6f3a846d677d581bae5191e77d7c7d16c13fa48f98423bc3d3762f9fb092ccd8cd1d977bde3c9e1b6bdab3cf60522cb6ec0f7f0ab6cce02cd2ecd9df4419f9a6b7d35085c9455da419e1fd8a0a6d7f14df4db5fe49b19865b677379e61ef92e9cc9a7aad63b18cea13937174a6adf3b81a9fb5c210b03dafc413eb)))
(br 133
(pk 4 11 0x1fea5fad272ab51d8eeb7cbdc1933)
(br 109
(pk 9 36 0x17e9aad27ccbca2183dc85c5353964ab60d7b618ecc3e5f2cefd97a4eff1fe9f1762d11349f6f87851c79bb17c2dde927b029b6ca5d16f93ecbc3c148c33f2ab94732396cc46ef3303e8e51cdc23e211e58e6ac72ede398b1cb1f6ccfe60f3729a2193c3ff5994912f99c1d24b20b2e86d3429d6f287344b21358dbe0acb1b85f395b74727ec43bd470f2e9479aad27c69d8fc82ed8a8f2e781f5465aff9416aac30be5177bac436d82ceeaf394c6233ab5de672370f0d66656bbd6b6ed86738b28f03cd327fec05cd728bc218fb72109dd521b4965e17d8ecbb9751ceaab57aa93db6390d8357e4193d2597ac9959e7df59f7ae6d85710bc165719e3f0155f620b6ed472b9d4ca02c3e895f9906315fbdd2d6241be98516d45b76f33fc1648458bfc672fb7cf37e023d9728f3f42851e67991f60e65c16de466708c29c90db1f9bd6b054f817562bf338e7982d51639a332536b8ff0bd61704ccab737b7c5e30c2f3cfdf9a5)
(br 161
(pk 0 0 0x0)
(br 97
(pk 9 31 0x33d86c7f9769ddbe1b779f54e06df4de1654999a2c7285cd53b1c20a4be6cc7682a16f94f31c11dbeb30da9c167d1993f95c81467cb8faa3da47c826ed0d9142c09d3817493cd31f37ed235b7ce4320b3ba9db8f28251e8a109cc6335c6606f956622c733785db9ad9cb8e6e3798ed2ef0db5ce70d63d60977e72bb4fe51e3193ec75bb69471cdca2f0fb8631adcff565175f13f4441566ef539ca161cc5bd99cb7e3d447dd85bbe88237ea2f604c6ec2ed049eeed72fde6ef63f3fbadf20d9d5ae7775b77bf621cca724e73bf55b5cfe65f1c09bcdf2a20b77b5f2f0e66e4ebd41490acda4eed727addd60d539d4b1759179b907739f5bbce5667f1787872639dacca47e9396352ea51e1131d14d6fbad666188c8429b40753b4e1df9478dc633943c10e5e53b48b85bbc758532a4bbce5e6769d4730bd8cbf63937acca571cd66360503fad8efe2bbac5e58fe4e5ab9b1ca39dbb7dea02c8d4a8e92ef79be40beb1fe9e10873c73e49ef33a86dd60bb149dae511dce6a728859d7e61e539eeac575bd9816c717b8ed82f3b)
(pk 9 29 0xf3eb3284744361cb47f552b1b7dd6b56585f047a536c8cfe3b666c5a4b5167ac5e11c53cf1cf333145cb6e222996fa5be4f96e698fa1a6869d0f6181dae7fb2cb26569bf30face56f2966a4d17a8e3e99a2b1f85b3c63f9bad5c725ff2928b2b8d369638cfe4b7373b4ef09bdf24ea5d069cb0d15da5b91ae2138b776ac673ca96c1dbe7d147f6cc34eac5bf795325c48c2988b63f55946fd869aabe1672ebf2fec5ae771b2c49b8fc2a5751db6cf5f86df20d85f581b6a26bf4d649c547bad627d058842fec416779a96dae9a816363412dd4796f258657269d4d37cd3833f96285abd86ef391bf1d4e10badb6f9d25a6d22fbd0162b91a76fcbf79f581beb0479365b01aebbf0d94ceb1793a17a8f02f9b241bd272cd4eb11f789ad105fd623c7038ccaa4ed5fa74af8e4da2074b63ef594793eef69146fc6eaadbd6cd6c5eb31f586e50bc2e29631fec5240e57694d5d651ff2059cac445beab3f81c05a6976893edf394643140b17bac2102de6653b49db31b2c53525d67ff91215f9352305d391704c836eb0bcbbde490bc0b0bfacda8aa3cd39b)))))))
(br 94
(br 178
(br 161
(pk 8 34 0x238730dfe11374174311aafbedab52772bf28c65ad887235a6cf3d9dd6aaaa38b3dc9672ae9b73663d5e151753e7f07ba3f72ea6cdc333b3b4bf0be573b4a08ddd6b774136489f460f2a1cc79fd5eeb1ba6f2c874dd89477a1b982bf06582d2ba2ee7d0bd460aea824d15097627693488c5cd7f0edf567ac66a256c470e2ed53dccc7b88ec15fb3c1a7a69a15df30586f7af0cdee1d69177ac5d9a886230aa1d557e22db3b562ff0893e76986461558b431b611bbe08eee534d245635628e7a5f49928b1b8cded13feb58aacd82365cc318b0759cb67760b7c4db2e661eb767f18342b2157b7d56b175a6da81fbde4cbf508661cadab6328eab11a32b28c6868772b167947356a11aebe98d0ef55e4faa91a15111d9dade0be333b46fa3d7)
(br 166
(pk 6 18 0xbdb5c391a2b338dcdfab68f553db3cba4385f4be7d6381c14937a2b17a8cd2adb637176b93f78f)
(br 173
(pk 7 25 0x6466cded27cb2b53fafd3557a748c44f7331db3c5efbeeced3de1dc46faaf1e37054325907a22686fa6419956ef7758e5ee462ef29ef34f74db117704ac06a495d4e4f76bda298864382b39ec3b464cc2ef1ed2f76deb846b19b)
(pk 9 32 0x13ceb43a6ceb5768f1a1a9c1d9ed73d99c6e0e9a34d1f36c729e499c5ac2afea66f6b856e5f72fe1ec4ba5ac079b1786e2e6bbdc56660d974ae49a99bcc79b23b76ace6867b64b6ab1169d4d64896e510c93533f9593597ae3c3301ccf276d89b56c9bb59e3c5c5305cd792f1e7f423c330545e9a22c530b95d1a4f1365b67bc7971e2985c1463f71d6ff58aa63732e6c23a05ac7552c4ae8c1cedb643ffdc7fdb171ba682f365ae6a1b1d8adea3b556f54d91611726168eb17e908d25367b4b63305ea6619d9d049b31bdc673ad163a3dccc569b3d8a766598cbc7450cd90bedd8cd02d925fbf8468d39356c88aeebdb08e987f31e3cf61181d0eeb5701ec4072b3ad6524572218c56f1e2a589df9a9d3f1da2b08ecd242f7a03aa6ee0e5dae2230a3751bdd6605330cddc3b671cc3936490ede11ed8ed086ee3751b6f94bd15a7bd423278a611acccdebe608d5cc5bbbf820ca649e9312ced5a9642a5757a1d462f4d714168dcba3372f614d4ed21b5ead524ee7b67a9acbf5c720fd6a9bebc1))))
(br 210
(br 74
(pk 8 27 0x182f31181c2f5a8e73d7e92153e8e6cf99f9b54d82e42f1b9f58e39854c7a6cde7f495faa6cfd193cf70bfac0385ad524aeab2e93c46f354e9c93afca0ad42a17b1c327fd702c89ef6260de962ed1b61622c762626c730aafd9dd49e1d736cf8b2dc8cde5d6bac5535e9b7f64f9db446dbedea0772925d799656adf2f6ac44d2f375aa6cf91adf04cfe07178e6153e9da377778f)
(pk 9 26 0x4d95bdc6bd39ec237f1dbe3c7b22272795a6c45caf358bdce98ab769aca739827cf467f513c1c48523c6b038e6d91ca1113da0bd40eb11cd476e6bef946a4b11fc54742ea6c4e2f0d8f657711b8ac733ce8f5863d8a8f9a9ca3660989fca2235adea60e7473e0adfc379b67dd63c7e7d126dc5cbb67b36fdd467982ff43f42de99e7f2b25e9351abc6eed35cb30b0702d45beeb393aaac2bf751abdc5fbf6517582e1ce560bac16154ea6c7bc305f0e5fd1947f643bb4059a3fdd43f6fd28b1e8733b3e925672a6d0e6e68b3cf56c1db2aa1542c468944dca37ee271776b947ddb653b951bac2f01f94fd1d2a983ee9bfb3185f959ff0df67fb2d822bcacff5f98cf63585fe1958d67bdb24b3b1c4d436cfa492f3b4ac7b876381c6b6c825e799f82926e73d202f6c1ad704c76d15888d25d6077d8d215497ab1caf8346a9986fb05bd1ca8abce6513673ede017b656af78f1bb8a6d46874e864ed33))
(br 194
(pk 9 31 0x515b3fcc6e79ebbdcef53052ae9cf6676b67f7102974f73619c474ea9aac386d82d719f4e6e3fcaa631bbb47bac61cd73454cacec23db26c5c7f08f6de3c6e768b10a671acb20fdbe6c86cbac1599ee6daf8e53b0413ae9b2d76d8ff3b6fb3d3aa8c36098d655318a9e6f1e6653bdd66e27991b7ced608d6aa1ac2a22b104d635babd3ab5679da9b54d54c617338dc67ca53de8eed7d233dee11847830ef1f4ee56f81c7617ab8561786d9e4f398ce222e95621c5fee0bcadca25e731389df7318dc67170dcd78f6be7c05eab56c5b3daf9f5a9539d33b76f1e76ac5b639b79350ef54d8271cd0fe64da98cd9f4d4872326e9064dac751a6c135f82ac5d41ccacc6d6c58cd1bb0c159dc42b3d6682e085cde11fb9355c37d778f1e70e1d8dbdcde22cfb5d6b04caedf1ac5fd6158dc37c7050c8edb11985cb15d54d5258f298eb19b0eaedc17b8b1f79a04dbc9b6ed0fb64df5b3e32b9432bd158dd226b501d74e601cfe337685d52f1ed2f76debd1)
(br 82
(pk 6 13 0xc15182bb62a7345e0bf885edfdafc2acfa891abde5cf2a2c76aa16d2aa9b1c2eed064abdb5e9cce5234294267c38475554b6e9)
(br 258
(pk 8 30 0x1445d4393b3b44ecefd3254595255dad8f305e9bd5be751fe1d9f2b3fc04e579ecfbc785b438e6fb930eebc16d3f339caa29b33b3e67e4d8ea754c0e9d7ab7db20567d478817f1318751d877ca0719fda564fc63305ca22679b289fead1df94ed7b59f6c873728967f569dae36e1cf1cdc3b26ebc07cf82dafd9f4552e56382b06a803a6bef9544ad9f553aabc17dc0befcd915d18c3e5038e67f3bb5ceaf1ea98ed45f62e0e577ec7303829279a150e8568d143516b85d54aea77ba6d46660ada3ced55bf3a86e6361971e51e1d0bde982679d6887bdd8cce60bc664fb5c3f28f595c8703b38c1f7198bbc790e07719b33c17f618ffb09c74390aab57ed7fb5d05e14e50afec734395cc7b60ab3e9aa9cae9)
(br 182
(pk 8 37 0x194ae89ec3f95dfb895c6ed743bcdf63a0de8cf48e7b2dbb0a886fd2e85e164bc9d770b6df27aacca56e27205a98c6aa5515997374a87216b1975ae7b1ad8ea9b8b77b63315a16bf29f6ccaaf63b88ccae7b1ac157bee4da335c2f2888631e1a9a773d30b1cae8ed65c11b6696bf26d14d4e56b7ab7c9e15d798b7a67286855d32570b055dad6dae76679fe7f3bb7d5617975cb854a3b6658705e73e62895f8f36cb192fc9b7c23b5b1c9742d460f42b399a5198d57949b0e549c97feecfa26deb97e11de67215223dcef9ebd5ae074aa8bcc13daebfef488b)
(br 186
(br 50
(pk 8 22 0xe61588afd47f60b75b3ed72a6c11d30682ef545d32775382d80ecee54a85ea73bb5ce57a5c7b3e3719bdf0c2b056eda27bf295d5379b05633068d6a17a6dc5e3cd1ff7fa1cd44277414d3f42b6b60ba661c0586c9f579bb13039dd470dd633eefcc7a8833d6567dbb46717b1daef1e288585c6b2bb1dd6f1efb3dfbb896b72f0ecfe786660b0cc137110d06bd531350b1bb3e88e51bc73c7d1c37674395b5dc4ec7da51665cacf7a2e5f4d9f57a8e51dca4b27cfb22eb639bb1787733153765d39b899d36f1e7187db)
(br 74
(pk 6 23 0xdf62fec3aa9855359e5d63b95388b3ea2eb4d99e72fb9f633e085efa69bdb3ec5f0b1a1b0d9f638558b0bc9e727faaa8ce6058bbf6272abb476bd78f)
(pk 9 24 0x157995b896e6e0cbaa95547ba9473d7116cf6f56f837046da32bca3822262e3d3f05756fcc11bf83cbee28f0db55be10f3d5acaa9fa8ead7295bdff40bce5f67f71c1db2750e43f1469fa7221f04160fc74c863417d8feba9d01fe0ef96b1b3d9d339ebd42353f0d67daf35275bebd4d338ddee27f0e3a147061cce7f31eaf61b1cb75799a4ee2a9728bf3411fdfdcafba15b9e9abd2711b365b023cb8f12743ba9e9a6aa55ed1edf5bc0b4a391aaf6264a3c93afc4718c28f334d61a47eaf0ca855611caf3410d051a9d18d558f2b1d0586567f6faddc527578e59d8e0a6e78f0cd54ac1c15b057e229d71469e9abc2382c9ad14b6df4fc96dc6a6762fdfe21d539efb33ca5abe895fe66188e68b0730ceeb749ce5264fa8e34155aa76cac759fcac96f0c25e57ca4d8a5dfbc7a7556da5751b6c29363fcf6d5c3f165869e38e83860b7a2b7adca9b639bbdc02ef428db0b1f79fca05df95b1c9adf392ecd816a2fb76a8c3b4aff4771dcdce67b035e6f74d5f9ec5e4d7bf1c102a8e39bc7beda2dbb05e1dc30ae1dbee27627)))
(pk 3 5 0xf315bedbe0b51))))))))
(br 82
(br 120
(pk 8 40 0x2bdff14c9afb2318a8c0d6704dba927d72be4ed1ccda015f90c94109baff2e57fc2d8a69ab771d471ccee418c5bb27bb41107ff29a6d4d5bb3bd8ac6ce4d55956d47a4bae5d6a18f7833f60b02fdcc723759579f03dc7f914c4327b6c4b691cc9784995bb55b3e2309cb994782dcbbda08f46c5bacf7af0b946da72e4555f646b926957ee504ed7fd6a46b5d623111bac5e77be82f338d8ed7dbddd617e5e187288a881c2b61217c0e56fbc74cfea8631effc8d10dda77d5e1999b751d9f34a48bc77d123036a6559da16eb3e8502f8f)
(br 112
(br 104
(pk 8 25 0x14644ae11e5dd651ae64d920dba489ccab440f0a40b4f9225cc73279f3f6d1e7cc9768b5cb6469192473c10e63655a05ad39f0142ba57ed74d0b17307b74f9c105b3eff86d6b7d78f016dbd2a31169a8a67d551dbbc7311876611fa524478249dd4ab3f6e60a959f4958b2dae3b1169a8a6dd33e73758bc504ff5a9da28681696f4b252dcd7d91a393b42d14c24f788b0a9ec1ff59ce09266a60eb896fef74b70b1eeb5f783e8937fe1ccd5b3ebb524a122f77583c9596de3fe72f00fcdba6d6b178f7badd9ea8c2f3b88b6eb5d25fa29a55822365e908231cf168169962f78f24213)
(pk 9 27 0x517ed1c7e1cfe535ee3b42b47519c946a60c8580f31fb175f23f92d5cc7f3acb3e4a2737d9c82d3b83541789d7e09a2fc7e7faa7fbbd3a11d1eac178bea50e6a89f3985562b775bbc398bd254623dd8e59f72ef92ace69a058c8edde49d18739213bad6223126c9b434149664ba2324f79df530322f20b6a6543ef4aa84921af50d8ffa4ef12a328bb4d2e4ef51f59d04da17342517a450bfcd1ffbcda8d28cef13f255a84ab769622f5bbacdad44e8e333253a37d9e21a8daf2413191a09b41e0b0bf04298260d15ac7be96088c3c13027ba91e26b440baef758d963127bc783e480a46cf77f581a5acedd342778bc362c6cf556975a8cdcf8a879f4a9c88c9b5314dde10b4a845b0ca60bbf320adfa8eed2690d9f6daa97e44c1310e5a70444629b45eef1e4f75fcf1))
(br 133
(pk 0 0 0x0)
(br 155
(pk 6 27 0x34ba193127d822305863442a570bcfbdb275f625a55b65d63aa8c635dbbd59f0d9f2c1df328bcf3b55a57b9519b526a54d09)
(pk 9 34 0x288d064b3eeb119f40ae54aab058267407fc96223b76772b9273e5ff582cbfc151017cb9e608bc7fb8b1c0ecfbbc6b72a4be546ab33ee72a8989f20b510bce76c3108e9526bf2744b2ce5eacdae23b6d9dacca8ff61de246b67d55a4162d82db3eb163a6be77d23cfb4f88826dc6935b3eef7c85fdb2c648fb72aabe7de74c7dd946940b67759345e7d51ced1702a6a49349e92cf86d523a6d265d3ab7e57582dbb2c47df2aad9f75bfe93ee15609436e7db048cda0b0f0ff2b897f77e55fd308f1d54e53b047f74a58c1fbc3259549ed6225a95d64f2e86c97f3e0add49127df04abd71cbefe473f4d558f460395d46e560be49d0bb52c5373cef3bdd612e23b65b05f6e5475a86dbb55db3e59e9ac17d38b1cfea3aac880bdb52b38ab5d00eb5fdb5c8cd3d62ee79a42cef96cd3ff3393aca15b3eec4e5921b67c54bef94eeaa0f2b93da5d64bfe4fbc131047f66902f8969234fe0758fbc69efdd1c919f3963412e853e8634649d70c42c21b3265059dc89f6d9279cacec752bb410dc99f499a2fc3)))))
(br 109
(pk 0 0 0x0)
(br 74
(pk 7 33 0xab0eaef28cdde79919d5b6f1edf27dae3d705a56e4f1bbb42ac47fa3354e19af827f37d3e37fb54c5b99f59ca4b08cdda216058bcaf3bedd2750b1db617d531094d393b1a6cf8c6a54dab4a153832633ba6874534977be5ae27a938d35b9e5b6336733f46bd)
(br 90
(br 112
(br 104
(pk 8 28 0x6785e94d0b696da3cb77a612d3cd3820479847b75dcfa1d089749e310506acdafde3b6c413c9e91a6d1142dcf5682c4dd05a3dab696d6b4d233478372f2d7d669af815f7d127e17cf6aad25fbb43aab925ace67eca8167e82da66bbd64236067496fde39ad651eb3b49e3dbdf342a7d3ac74b5e5e1b3ec47826d726e84724262955f9a2f175f60cb934d1248bc46d73e82fb31db2a4dab0db04c1aff981939516bb9769c134a49cc19139a6fcbf223dafe684b4f0288beeac76d887305fbfebf9)
(br 107
(pk 7 22 0x6b93edd35e48348cce77ef889d75335fec23608e84656f969067e99af349a3614305ab08cd7a21b54d7eab0b6f9269e9874ee4ea89d4649be62335ea61b92ed2cc366bcd16319d25b88216c62eb55858f68c80b195178f72e144626aef191049abbca1b91da23599cb04caada3cf4c1aa99452668fa239d4721613)
(pk 9 30 0x1585e9a0b055dc6b6bbbd664da9aa873f905e9f3e4213d95c733a8477e93d530bdda5cd6e27dd64419933905e78faaff1fd530598819abf678f58876e0aa6f359b684b3982a44f94d5c8a98c8dc23858ce25aaa4ac77639930e6768aedcdd9fa673998d1062730bd26e5c570b27f6c0586eed1db34cacb6dac5d69319120e69a0b54d666b6eddee82f94edf849c176ac4566d7582c2a9a058bd7f471184d9d52973758542d5304728f23348bcd251e1a098ed920a8d63a9a8ebba111f4d42ffe615ef1ed5fbbdfcb9a95e60d2dfefe4ade8892ed2741ab76faa6f508616ecc2c5df335c176205a7e058a87f10c2d62ea27eeb26d4c8cb108e68d6ab61d435245f3d4c1b30981605acd749dd22ba526a94162f1901d7586dae57218269ab312e43fcd51cd6c4854e41ab175fc850329aaf9f42b7525deb10e93cefeb54df29302c6eed08d66f6b49da4ff30bc052ecd3b42f32e93a3bedbb1cc4e0ef820b5896334da2b8bd7e4d5d0a85499e5ed36ce67b36feccea524eecb137ab)))
(br 133
(pk 3 3 0x77d139c3)
(br 104
(br 121
(pk 7 22 0x11aac8c56e532db80ed21615b3bfe981d0b0a05dfa49663660f98169e7dd88fbd63b7e4a219119cc236b611d586f1c63fc8bb44c7d772eb731ec5d61b30436d216356f3d13d04d978cbc9ff2f31d1eed61b7581dde84b33bdd7e62f05d62cb27d158c92b6696575788fd9ca3355953e64611b9544293c08e478e5496b8f62690ef59e62f0d9521b512bf742d73)
(br 115
(br 46
(pk 8 21 0x269662393c696a2c73f6fc46741ef349a5f59daba06b2f96c05a27d91a69427375eb611a6a2f1dab111bad45f75e5799647567785e76b6c4782608d945cbc88f35279538217a5b75942eee82691b11abc1365e1d3e858fb23588e60b5baac9facc11ac4731baac9e96f95f24f46927aee728bc37ba3f4d382ba699a9b29ab21039847e96c23ab3f647a758de8f04757b952afb79aac467d0d07a0b69fa769ad9a5d13685eeb0dc9)
(pk 9 30 0x2e81afaab0657e0ba2c1ddfb4a9cdb93d8e4aaac1af4cfb519a60d785e11eccb7468a9a29f814b3233caa65b375f60b7441c0ae50bc3255f78476b7a4d6cfbd64d693bd1ae82c11d0e6fb4d396fd62eb7b7e42ef29c9e9ad6b3f31ca5dbf397585e4dc77b4f4c166824d06748d9b439b3cf97685eb32d616070471b27e25827d2ebaf9a566fa7240242e8d9b4b2f57d2a1d2785eab1cd240d721b9a8f906a884bc14a9f2e56b4b6b763dd60e9f7cc9511c0e1b075ab7a43b4476eacc4e26fc9c9dd6efb2c7a4722f18f55e0833d6a27dbada58260d132f286cc85eba1bef368d21111ce7ec9e7d6e9a68accd382b10d9820ddf858e45e609183419eb304dc11db5562d3d2399a7e4bf76aac463bfee695762598bc0478597fd6c78e54dbf121a20b02f04768528d89348cc13b59e4f5888c16ab721796b59965442f4d447e6697cf593de991e460d9f7895b39a86d2dbacdaafbd3a12be2e3d36dcfb3c9ad82c0b1bd16eedc65f291d9817cb820cb62ec93dada5babeb5aa4dadd7d05fe62866fc82faf268d96ef95085fd61187ddda2118bc361c8deda4e0a8f))
(pk 6 22 0x1c91a8894d5ba7f7c8edc5b947ca8b5c49cd8826a473a58e1b277aded27694ba7d2cdaee42dd2825775947b16c15296f3aa276974fef69f42c442f)))
(pk 7 18 0xbcd6fbc76cd4166b6c1121b289b648da14ac0829399b1cc4cdd6921291fbda090a3b4c4723605d771e9f660b951daea2b32885366dc1582dadbb59c47247fc41cfacdc05bed4751599c998dc31b70bdadaa826a509dd831e147566e5ca3c9efaab))))
(br 133
(pk 4 11 0x9e9ed256772ba8ec71db5354b3eeb39)
(br 111
(pk 6 27 0xcf947badbe52ccb97354c69b5c74c7de1b96dcc7e95893e4ad79fdc58e7d49caf15e23aa7a5427d6eafc6e0d56a559c9baa618c6bf43aae5823e5eab05)
(br 186
(pk 8 29 0x306a86444ed57a489618d974eb0cdd8e34c37eb5b85e11d8f59b4586d0b4ff67cfe925c799c9d29ea957dae421046f5e0d063bd51e9302edd8e2f4ddb25f96f9e5cd3aab8629dbaff99d7ef3c11b231d11baa6ed15244afb5bd4efd65f8d930dddbb0b79b055375a48bcac9ac1952f78942679a6bf51850ac8d2dc242f3f9737149dea7423a54e98bfcfb75447309652df85ec11cc0b36cb0e746ab0b3458b633fface518d8366e02b3f9fd667ae6059fe630ced6f3c162b25eab296374ebfa561c1edaf3916d7ad163a6952ad095a4d6ee9942d345a54e5fb86158ddbae2cb3913b5c31d5fd8b9afd54ce5097355c3ad)
(pk 8 24 0x66649593e932e29b32e12dc4fa11d2637799ba161e4a1d3a158bd3536eb0858e11dc73cc179ba9bbae6794efb5a53a1d9ea99eceacfd096efb3979bda9b14fba9d59bce1eac65cfb7a13afe0b2e79e5393aa2f6d7a889759edb732edd84b37920dd694e16ab06a4ca1cac2ba131834cacfa15b96dc165cc2ba138ebac4e29f26f2cb7bd1c61ce990f260bca751a74eacfee85638b9d52ad6df860de839a8e7d82b16bc386cb9ab64e5e1baa921510842bc135b2351bac2f2af88b60ac2b03a9f744e11d276593e16d7a0bf886d8eaf6c8e5cff0e12f5c259b8edaf55a8cab178ffc55ace95))))))))))))
(br 159
(br 178
(br 158
(br 127
(pk 8 31 0x58e48cb885b296d70f8890b77c291040382d2e83c53eb37ebe093af887e75e2cfd3962d36a5455590d5473b643989d69e7f0a69c9212eee52d7666bb7f9ca5b503b1d0bfaa6d1555b6ab18b9ce5661f110b6b5f30dfe314443e71aab54d81fad6f71dabe7f9bd6b9671a51895556d77b9dd6bb63de2a8ecadd2d6ba12550f1b2e2ccab48a7627a667a83d65bf4e43a772e94ca5f6ead54a31090787c7623631b7eee36e7d07612e23a6660f38fbb74222d8a58fbc7a19d58732ce29d07974dbdee65c38c4255adf4f1bf149e7d5585b34ccb2e8356a45aa6f6e9946999751a6cfaa5096fd084ff735ca43e22b71884aade60fc5c718a0f3eb5d979569f7a17e52fdd2fbf424f7e2d131d9ee661a7aa77adae37b47c522f981a50a6f8bdd34245b03fb)
(br 147
(pk 7 28 0x17586f3090a9f726593eec692c73f9add12b3295c294f05ede14e2c44abe212d275d360fffb67a29e1ad6df49068d69b5eb0662074ec5c0695d636e9872658b0353c0d6f1db3d6bb7cca0f3bafcc40c291d850a45731a735b035be43722adc4ac23af5cad737c5)
(br 91
(pk 6 29 0x57b677328ed26338abd1880d36fdfb36ebee3ca6795e63e67da8e844fb54eb0dcea7490aa1c15ae57)
(br 181
(pk 6 22 0x14ab5ec35efa8a4eeb318c6b1dc393af5b703fe9932a85ba14f2f3d5ba7717a503ddb189bea16daaa8dba22b368f2b9de49379d4e8a03)
(pk 9 38 0xc34906a5b0fbd4cab182b88cdbed6d9ef728b28155dbe2ef582f1904f260fd7e0f71293eb1d6e064ecc18a5ee516f17b8c38cf41bb9ee77aa7b9985ccf13ec37bc398924aeb56f9df161661a1d4d2cf7c62c5ad6656e84feefd58d6e2e9da852687fb53d2852771895d6ae775b7ca50f2cfed26e2a761d78de2aadd87ee6f835bd25067f07890af45834f3cc89c95e127a249fec6ccea1ca48d3eadc9d1fd3bad9dd541a774a3a6a7307420ee948d62cfa1f2c888549e17de6e229b3ce5357be19599e578df86290a9dc5e1ac2a8ef7111a1f3b7d4e726b6661258facaefbdb175d60bfda484b6c2aa773889c8c68c1273566f3f76f896c737b8806bfd27ef45fa7bc9295b8c4fa7f174ed4ea1e504bdeb47dacfdef4514398b885534660f3b9cb7d4258c1218bfa8e9363b8a8d5776f68ec4b7e9dc66295e83cfbca9d53818188bc0c56873ebed4b3667824cfb7dd36655a93ff615b713b91a190efeefe4bc6b638cb99b323b01b5b3e896abca0fd1af4defd11288543814fedd0cc7a73eec320dc4eec5bcc72fb90c1f8550eb51fe4bf54edf4d82888cd47b6eb2bc5)))))
(br 161
(br 133
(pk 6 17 0x245cb36efb82bf761ad42e6fbf3df89587c1fb5c2e12b54a88b8f9abe7d61529eeaab5c19d6252f42503)
(br 127
(pk 9 39 0x6ee84d0d9926cd6196583efe5ff5a5f63f5a98f1dc56e3c2112cdbb70668cb8f0eaa1a9462ab092fce5db0fb5b2793edda8ced6eb1f98f5a896a518aad6e3fc4a745d542dc57caf317e56d91987546193fc9f31f156aa50955d69151a13464ec62f709e1c3cfdc6b1da6bf62b6c9b33147d1842b70ced50edc789613c41899a05aab14332ea175ab5c42f5f21c62fa0f1cefeb512d0e75bdc4aacb7e20b999cefa13dcf025974383f2ca1aa18ebc545971e7d555088b1d0fee56b890e98f5b85f3eaadc554130e7632cc631ecbbdc3fcc624e2cf7b9d31d9b2df9d0ff9b8a067598f5193dcadd96b2b6dadd4a0f7bde848f46b8a366749d3b22b6d7ec78d3fd0193e5fd522d795f17247bca717f247a48f5da24f7452bfac8bc49ac79bb4f3766b2fc3406e52747faf52bdd2a25411d60eb3519c9ba7ca77112783f31e97ced06ad4768955bfc3ad3f57c9f65e27aa506848b8414eb71e2d45c1ab9ef948aa7be5c38d332ea8658ca4a13a65ad731e652109fc24623a60f076f8a529173dd15fe6dd680e5135baf431f2dbcc12c48b9fc07df01ddae27d45033954acb22ed83f5ba6af406b5234528b64f67ac23d74cb5d682f5235e624c4c83cb5c8faf6f)
(br 94
(pk 7 27 0xaf60f74c3e0d7a99765e95679dd6e1d6ed54199fd5627aac4ffdad51fdc3aa32aca5549fdb3db2641b2e343a2e7289598ba394456ba519c79463ab5056dedd6cb5cd12c5dab175fc7b958d6a38742edd8a546c5913225a7852ab1db76c2c34d9327d56fc9397cbf0363f3e9da22e2d7)
(br 181
(pk 7 19 0xecc451e1abc6606f33f7883d7e68618a78a5340d5689fc3578a42ecb37f9a6a21a8b760d29937b0c3e13ee9d9a35b7d6e0774c82434aecb1db0ea9fa8321dda1bdbbeec356a4e8e944f4d19d59e742db)
(br 175
(pk 5 17 0x3f59eee9b064fc3eb37a8521aaab705b03089b0877dc3bc7e7d)
(br 147
(pk 6 27 0xc386aa07035284243dbabd7ae29b33c49843c666b62207710796f56871d0cc174f3cc7425ad9431744700df4d0ea562dfa0f99da6c1989a1afc12565f948534615d0946076f4d)
(pk 9 35 0xaa1a18b57a51709fdcbf4f75a4d2f9678615294ed5a20c0cafb73f9f5c40300d5c432784b1608bfdf76b6a57115bacc46b74a1e0aca4cbaa319f55ab718b0e74f749dc423b0cfe1134be153e93d6eab2acc6f4d6def0e4eab8c7dd8665665c4ff0f8556aa3a1d9ee71d9067f0c53a4fb2d26e229169d2bdaae686f35ab1f855875451a5619a1b89f52f854fe9375e2ceb259d77a4f0187dc3ab0343c51dfbeeeb43aac9ff4cc39b840baafee5bf29730d3dc74f7eb09712dcc4fe4f56e0c05c0e07caf30793c3582fe18340e9ac23b87b060695c25e74a51c97ee75a3412a5293f5341eac6576fa47b3d4d4bab73656aeb65cea1dbc0370a9462ab7149abd3a52f9806257a25fbb0cf787199f5d62b9b05206df85f5563f4bead5e9ef867d187ef6e279d8fa57ca7b8e8b7e5c1a6d0eebdb0c36f3ffb80cf735ab46349c6987465f6c1da52ace9f5c46f0bdb8e34b830a4ac03bd2de1c674627946060187aaa4cb3a55e9f401b78b96ea55d716da6d830ea749387a111)))))))
(br 173
(br 109
(br 135
(pk 4 7 0x27cda51598b9b67a1dba03)
(br 151
(pk 8 30 0x26cfda5c3266dbb7d343a0b4c7a03d29077e65ca54f97e1443392fe6b5d9e4e92d8e4530652564952c9b02f7f05a60d8e93e532e0a25b7660ec42e99b1e9cbba4de7ab9835281c5f096b17f7397f5441975ce1e086fe5ddb0435d2c797b47b135e90620c43cf159a59241cca5fabb3d7a9fe8707a75dc334d84e41b3d86329977fcab306a1d7a7f96b03bd59e81883197e591f9fc65e70cd9e436e982e0d4b6cf7aa47a4b1c53dd0209984767d298ec38331)
(pk 8 29 0x13b8e0cb19958f84bf3fca45be1c30b3c21058e29b2f43b06aa27cc432ba9ad7096199831335042e3f70ac675acafc88f4d0d5c5718af50e2961b1cc4c8e994175e7818a4e4e127cca0f4d0930f1042359bcb9a4e14c985f09198a6e37eaf1fe23b067767acf55378a61217c329371bfb724ee47f9bc53862c984a49f0be72cb639fb5fbb0a525bb08994cb0d5e3a6686c727aa9fe129ab7172bd87ba6dd0af86b794cf60e84078d368b63e17293c0e134e0d7bb6162cd0c12e42ef56ea9c0c775fb765f8ff58cbf57fd27aab74f0632f5a27e38a645f30c6b292a999fa77638cc64659b1432e03e0dadb0f956315fed6ec4b293910cbf5299983b1093fa9cac4995f5b3da18bf6b2cca17922bb195efcfdcf6ecc701b0662e700d6457db00c4896332c7d67f9b)))
(pk 9 30 0x2c8648541f866199dabbd45e4d4182f696a735b7f98e0bc3cee336b6eb27f7e58f3cb20bcaeb76396534249a179064bd4e92b59fe4fe1ceffa619b55a51860d1fe4b5b1981c5e9b53ed85cbf03af4ca58dde280c02f4ad906a792fd27eb5aa82c397319b5b0baf56980d368aed3f417892ed874d58d837b42e7b6dc9a1e59a505e9faf44dd6dc58e0f61a4c242ae79b163d6e289f8181cf6edd890e529242cd4d42e8ab4dd78b2fc8367965fa050875b02e3aa9dc5f8bcfea72b8cdd7b6558a5cd6985c06ba21d35da5d15ec40ee4db494f1af4b20b9429638545d58dfa3f81e84c36b74a45932bea9a59fe2f0ee689a533a58c483bb34d07f2a41163d6dda72a69dae4769cd889f29e7587c5363f9434a0f6d826a93cd6edd8ee28a286b66f0656611cf8442e50cc43cdd2b323591a4f5e9f4dc7d7a9dca056df70f5b40b4b99866527cff53a75541e848c6b1b748fc35ba567e181c66fa62ea7c4b60cfe96d84c787296a93b6261b5be53b0cccb2d78691fae81cb9849879e9b1705e7e81e2f92c333c2fb72aa7b9dca67838c3aa258bb78661717466574d41450c2e8717435364b7ea0bb7bcc0e2f53818ba663dd731))
(br 179
(br 182
(pk 4 12 0xd703b7d0b42da4b0a2bd56b49aa6cf)
(br 193
(pk 5 16 0x10ef795518963aa6c1983e52fe4b09da93b1112bbd59f39)
(br 157
(pk 8 24 0xa9a8c14ccbfeea372a53e9fc93c23b30e0cdf03b3d57ae1db065957827cc569573b3d7e72140a5fd8e28d0ed4571789558fcd4725e4fa2b5d26bd6130d3bb43fd8c6860babecbd86c2037eab87c8331c575a97fdce51279bb461c1d2cd83f03c5356cf59783542b727c358ba4c071164fac6cf4fe06249da55185273ee49df1262ef7b58075a1d959ef14f703f039b00c29f70a4283f49a94fa0f15aaebe00c3f14de894248956b619fec72bbcc49e6eb2c84a34e9412958259b0cb883460f24a990257a61f94af707964aea7759c8ad1546930666c07d2e1b181fa6c8349bdd24b2df0683dce2f87)
(pk 8 30 0x67843870f71198535ecbd6e57eb5f4c722f9ef1449f79b21d3a2158c9d93eb19e7225ca767d37f5e9f56a2560d84ae9042f3dc24f3af61af403ebe12743cfa4e87e9b35b875a9d6096c69b5a85287cf3de8f7e3ce1dbec181c3a31ee7a556aa39fe9b7f33d84f7b19fc2f6b01d6bc58cf128bccf04b6307e170f85e1560ea612fa1fada3c1feb9959eb503a556b31eb16ae01baf7eaa6bfed38253dd4e57f7dea95d75a9bf8b3d41c0fc185f6e58c61d8dbfee7112b1367a95116d75b9f40ebd5556abc2e9bcfd286b8bcf312b0d36bd5b83c258b2b85d8349e95da2210ecf62df4d535560ec661bce859f53a6c25a5452b05fab))))
(br 176
(br 165
(pk 7 16 0x3d40ee59eb56d81fd187cc1eb82f5715d747f078ae67633f4ae652eac4c1d1907ee1d85e56f1e0fd2523fd5832756a65072bc756227575464eac87d26cfb18ff58ac6fe7eac62d90e96f0c5894d5c96c9383499f56420761d09ea61e7b0dac2ce19ba5)
(pk 9 35 0x2957e7f31e85466075a83f2cc255e74a456ab569f4d7c252e3ba6425f84c4c250db62e6171582e2952fb8fb870c48ffd42d4acb667d0841e5e91e953f969cd568222c3ed1e155a974441f807b4b9eab179afb657e8c9fc9163198bd256b4822b0a417e1ac62ba5205bc49075b0c6aca5483ae5289094ec6b85387a535e4ad7831eea55767a4a41c5969b9546570af4a14a4d1ce99e2e298ec87e9965184b291eb59ae437e9961f8ec565f8bc156a6bae946b58a9af8b0f95f3132cf0d359565eae2c7ee298ed9ecb4aab0942ed0c37988e5559a18bc56729514f0c525287e623d9b0c71ce5171ca1998e1aac71322f5eb4107ead4d8530e0bda1b0ab9ee571218b285287a314b246629c18b6578a4aaa0a6c29c76d8e805f86a37e82db1f6b05c753a59087eae76b98a844581866b1c50f710dceb18a69b0af299784d7a504a1ddbfa0c456bfe5738887dae0fd28deab05152954b05d2dcd82e2914d56e57b81d5c5e1fca45ffb893287c442aa13eab5363a328a4721283bdc532961d5a9ba32d351e0c9b2d407f51d077942a8707b9c16e84aec30305c07395fc57b4c17dd8e1507e7b854f7570503b894b1782f8417032c6c2072965701dfc5b100cde0ee3f8f))
(pk 8 32 0x30619ed855aea9ac629e3e9d461707a6c62a5090eea77103c567d5cc1ced9b06a3211e5756a5b3f82b5c1e315284855535430ba9edd7a8768f1eaee073f9da0abf6b8753a121506a9d4a1767ca412fb9b3e5c236d5d675f3c7b09dc250bce4536a05ea9b0ad76c2415aef1e8718a941a9d0b8742a573b37c770706b1695112cb3de3c2e150bd46d7e715dbcf1ec19bc669b07af55aaf43add462921f5cae123135e9562f5615a617b3c76779259a2a8d360fd6a150543b5de3c6206eb))))))
(br 122
(br 133
(pk 4 6 0xe279b895fdaaceea9fbb3e03)
(br 121
(br 131
(pk 8 31 0x1060e258bc6ba208da386fa1862f077fd979653b4259f389e23a1699e1a71038cd56567383bfeb5a259b1c8b2c99ea782f9a8ef5f31ca6ab3b4e7cf626ba05b3d8426598f8c22f15975d4aa2aa7f38ed2dad33b9210f95fec4fc587707f51ccb32793e775113f1659fa87f8c14e8bf5cf6259ca85c27ac58b4db768c90c317e2d858e7d807c32c87c97b76cf4ea84cf7f5512cc3032765a2f2fc2ff71f4078b26a31c95d30cabaa337bbec830be1e8ede21745da9c32bf3162f75a807366399f9b6c56e2dd0ae48d6591cc1a0b278e9422b4b5ef53166fb330c781a85cf2d7b82cdf82619dc0f9f)
(pk 9 32 0x30c1d8e7826bcbe32f430ef6d3ab134c8662f4981d17f105e11574d84b5f1cb1c5844961dcb7cc2b09a98d605eae2cf0df69244b1c5847d4178f98fae35aa60983709f60aea9cdba84accb29a93e33083115988bff99f6afd0f8ccee5917b0b0ccf61ae99ff69319f36e38bf3076acf3398734d567ae064f09fd70733312f5c1e9b09a92fd5df61f3bb9720cb300ea69e12d360f552e95ed315da644ec98e8d703c5953e259e0bb4c12b30e388ac78ca9977dc0bd5c2c3fd5d834dbec1a0b2788aa607eb0ddad483235369d71c32cccdee2ee103d42039da742c7fb793754c2ea6135987d4c35318c5e0397716b16b8c22f1599e39acd3a65c36b98ba985fcc0bd4276f705b06419d536c585cdef34b6ffbedaf822c6765a01c16cfdd2cbd40682d83843cf5ea2f5aae82de26678b99eea3d331eb41626755abd53c068d64685c5e75626ffe0b16d754d524da7567e6b17d81d10ead167a691311606806baa904cc39b6da74dd0707ae26ed07666f33e5a29922592853a22d5f2ca6caec3f362c16c4583d58c83548ecba22a3622eca8bd5603bcf082dd4c9ee36bbef9c39b0daf9f))
(br 115
(pk 8 40 0x60e48dd32f66a9bfe725cfddeaf33e8283f71addb234661d0745407099270d1b7ee4faaa541fbd42b82bd01c1a09cb5c656cd04f719de8407a2ab7987ccb9e6b7ec51f2663946aa4c14ec38c1672935a03d12fca4a2fbc11cf9fb9fe3b9d1ee17d6cd89ae20e298887d44e44e9d87d345271c5889cf982d88e339054abcec5b4243eddf0536077e93d8e0959ac6898f532fdf6923358de6c5b04bbc6711f04858c1a2e4e2b10532bf4e553ed1fcbae2da798bdda36cfa4becdc69abdadd89e568ec4b0a8bde6485534479667dcca9aab1cd889f829d05f3671769632a2e6dd938671bed82179fc2a27cda301c531fd47e6fb71b05352613d66d9cb94e61cdc79f)
(br 155
(pk 2 1 0x146fb)
(br 166
(pk 3 4 0x490bd36eb05)
(br 182
(pk 6 28 0x31c7256d1dd4d4b263a0ca64e5b183dce24fbbb626d26b4a3d351995cd6c272948ee57f34d1edc9ceca2f14774db29a98d2fec54d23d86f5a2774f6bfb82fa3093b4777d11)
(pk 9 40 0xa3ee7bb1d7795c41e335a81dba0d3cf9c2a590f82cca05cd3900fef363ce6c3f278bc4dfbc99efc67bb6d834d135dd620d738396336e2656e9e7c628ac4fee7e54f39e5c9b3cfddb72a7b9e6a22f5aa6dba1f28b9f50e7dc03974f6dd33fa547203b156826ddf757c5d9251f54d7b4164f00effa4d14ab7535638b3dd83e3e5058fba5f0a89633551df2f993dba9356ae3cc27835246b19a5f7aa6a47e104cbfbb75b747956a150f83f4f8a2638bc3e29cf1d8ad60ce5b7efe6574ae08f3cf0693d444b55afdba9571b05ea4f9cb0a4df401d8910ae9b921d0a8a6220fcf3cf279e7b672bbb76a67beb9c4ee2ba48557e0ed74d547069e75336f041eb54aa69e6fe657a8513cb120cde720be6d72bf582f01ce3f71ef56adf3019b6c5ea4f9fd820fc9f4656890968483937e64f51aaec5c6f56093ee5768397f70bfe60d3973172d68b2b52dccb0c1ae7071560f5260ebf36abe555588b518a26c36d974eae707a9e13d84ebeea33b5a64074b4daf595268e7cf053e18207725d2a9487fdc5dc22587ffb974af26bdc4c62e89df74e779bf926fbcad70911fb)))))))
(br 98
(br 174
(pk 8 33 0x2fd340a18c71eb9718ebd475ffbb0ff42e7b944cbf07c384fcd7d25b0ba6a0f7b85d282e8c574c7355aacc2a07316ea0a0fda2cfe7724d4c9bbe3685d2a1d276b7540cfe82d445349e3aacd70c66c0c9b2d023fa629ab459067b3aaacee9b27ca5df079fce47dd739b9cb752ed92d4f05703acc51329a6fdc4f038a676a4d892d7200e5ba2c337d16b2d7987d3629a4bdd6627d4c96e382cc47d14b0c075617ee30793ff7774963f0a9f477311cd35df0c49e170aa6863629fe50a251571cbb86994fb8e65b37d53599fe9ebd27cfbca8736f1daeb71cc162851969478a7dc441f80d26e29a9b2b93eab2fcaedba59044f7bf8f)
(br 182
(br 133
(pk 3 4 0x876dfba950ff6bd)
(br 121
(pk 8 22 0xe57bb8b3db60f26a667a641935d166b7862f54dee9ba27bcbe0a59199f5a2c83515af19ee7751b72d78e5ba7c33179bf533df3e94a9bb42ec93ef9888a3861ac073a51b73943409d4dbe7688859c40d4d58ef754c17ca77ab2dc16e1e88fc62432694056fdc14ff4bed2df0ca9b4cfddf38ddd8e7ebe95f03112782f5c19bcd632b93dca1e83fbe97cfa227bd13bfd95202e6a2f05ffad459e9abe96d56d711e7)
(pk 8 37 0x15f70c87a549c1a3e9ca9afd3b74e96ed7d6c05becd2683d9b26cc66b629678c6657d371aa57a9f1b60a3d61c2dce76a75ca9b17aa5fc929de226d2925df7c18c5f140613563f0b55717e95e883d51dcbb5b6faa6e34f14baf26722deaeb863bf09c3ed6c1f7fad655d16df4d3b90628fdd9fd866fb4587bcc318baa3c5e05f3520dbe7f0b3ce8f4a49f1d14e49e1a6e5cdb0a689ff7e4ee396e1ecf04c7f95d86594d798bda2f942b8bc66e5ad1c66bb2ad6df79cd5ce7707afcfe9a8a03390a0cc1f4a0f5be0d3927a2c38698cb5343c8228ebb7620d4b67a417382c9aef9c93c1ee54f8cadf6dcdfb88bcacf715ea6d341e76a4168b1a64fadcfac36bd592091066b73bfbb7cb77a67bcd37d06e501a6cfa724f55889da6fc5fb)))
(br 176
(pk 9 29 0x1caeb116d3520cf4cdb22d7558cd86fa4fd2d8c3afa5b27e5133d37b8dfa2c8d717aa6a62ad49c08f05b8a057205d77a64082535adea6f7fc4469a4e75c581675c2a0745c23c470dd32458ff9741edb52ad49f9ddc4834d534445b57c16a600fff57f08f1a693ce848527ffa5b3d30b6cbd6b4d7a8cae42ad754c4588c8f247a6c529a88b45319b636e380fc789326ba4296cf215298d318d6b623d6e3c2101a6a478477ac3807d445eba2eb3f1735176ac1f994ee6796287319feb19dd8b19b6ca3c144e1d75d4da36fdd5672b176314c59639e1f3fd8ebf454d482ab43994ee14c598b0fba8ea7762d83f77a6452207ec5839ae8ba870ab3cee41d28e9aaca57fa6b1d208ba52528bffa297dd0f533062898786244dade3aebe72fee57c5eab4d198a5832c76c44de9075cf7f1f243ff2d88b0a9f794736ad8476b88b8b6d20a05a48597ad60714c2f2d)
(br 194
(pk 8 29 0x21dbeafad416683f3f9d4ba331887bb78cbaecbe3199741cf79b2788aad149b208aeed031f777e5153a520cba224f1885e9b3b47c316df19741f9bcae592a2f5cf6b13fd7a9b558c687079fd2dad30bdfae59a937d4f705e053cbee0aa5c585535544cc5c8f3d302a0cda18944d0e4f35b31d4cf706307753b6c4db295ee57a9941453695260c1e9fca905bca51bc1d742bc3eb8cbea62414f20c63f732f5d2a75c876d2436e0bfd6883ed752a6863be7378f)
(pk 9 36 0x30c310b14d3d83679d5d05a2c699478c697fdcc5aed10cce63d31cf8d56df395dc443e6feb8f729b912d0b94d87d614d86b501b9cee5d0a0260d3e85b61873eb0594416dfa92996b5d0fd282965a952da3620ef860d31768dfa59a397b8c5be82dcb4ea96fff3605514b60b3958bdc0865a03e552a7e0347708427eee2a55b85d9618f5c09b164fadc9e1657851ccfa3ee19c6cb758e6d705ed9daab06dd4bad8edf5a67f7d3ba7463d735f9c6b98fdc1cc1baf2d00cee0d35f9db6e2f74f026c306f29cf620b31af84df2edf5e8cce4524f9f58fca171cc45d6d78a1749f44ed14c04cff90cc42cd90a7a2cdab528f2862c2e89064f71cc936c330ca6419dd8bd1351c3d30b8aab1d48307ac7e6d5aa8e14a2e4443ed702dba93dae221f3b9cac429f2b880b2d9d455705325a9f45544c1ead66d5a8a26d165d110fb5c29e1b1322c42d3a90b65a5305ca2639c4c4587da2daec396dbe05a7e60cff56aad6ee20f4c7a22c156ad1672df117ef394b5f179b7e3c1d35)))))
(br 90
(br 194
(pk 9 37 0xdbd7a5328bece1c63176dd9e6f3ab16dda293c31a98e745c520b9534443152f594a2562072a66d1283e1cddf7cc176812a514d10adda6f6d9fc2e1d37704256fd7aace227d9e2e7bee5e94456e59989827537ac6bf516b828629f4d768635657a88cc1463b6a11e9acc9f94aeac73437e8cc5d9aa6bac3a7b87025db482313b6a618bd4bad74eaa62e6da414eace280b1462a543b1ec78c11d835a36c57661597321e6a7562e9534deeb55b885c3a256e28c563831e9887056cc59ead60d17429eeccf4d147bd72cddb45c4c11260a7b162214bba7b09b37755ac535d63d36fc3095b2b031f50fcd4fe2f05094ee90556220be29d78b32abe96c2e0bcc757f5888e9e9863532a631cf08f138cd092c6c71157aac114ad84a5652ed85622dbe24dc18eac3e53ad94c35292b667c385d83310741e81d344d8857cf62f55aa66bae6df378f)
(br 218
(br 176
(pk 8 25 0x1243b3c54cac15481df6c1abcb2ea957aacccf4b42ef56d85e3354850c0c5323d4ab1c21bed411dc0612d51415a9da905836dac45ce37f99e2f3edb6af14958e92a91f42e71dc2eeb1980d96ab0532b9d7e2aa993acf5903d48f575982863a0a031485c66a954caeb316d74c181df626ac8452a91d2a6949de2b58ba0f9e5954caf8b247a1d2d59923f9754d8b50a416d89617eb87a6fa1f41c56c1d16b3c3)
(br 160
(pk 1 0 0x9d)
(br 182
(pk 7 20 0x6f8c69569a479ed261e82c7d57fda68c66b84ab18fe634d449d33ba30cc425db0e3d7c1059fc12b7e682501fd93f3dc3857fd8c53548f3fb6ccaba0b4d2b38d353d36b9fdba0f53c128f7345e05f21ded3424520bf9426f514788e9390eaf31add6b6fbb8b5a8f34c93ceee74d0bc836f8b673f8f)
(pk 9 30 0x12b7388c4072d62db6c75298b57739777ca1ab7eb0cc71dc49b6a5618c4c30362ced559cb85e3276ddceb4f5c9a4ebbb16313b5fac32b78f03d21c133a76eb9e9becea1895bc79ca12a543adc63be023eb97704c62ef189473623d5a0941714d096dbc7a413fdfad131d0d74f84c56752bbc7b64dfa3a6bea178ab2d35ceee70325bc407295b8fd6f965eab560d632ef18c474778721df4e7c333d835a9edc586fb2b85fd69aa78dbd74b4563ee6ac7bec5a8586f1e4f0bd3543ca89bce1d2b9ddd601efbc7d881dfb61eea47834c81aaeba41528adb6ddaac15865d6e86787a06336d8ad87ce039493b8330d5c2f4aac6b56fbc7a1c34099a0c5daaa0a3355b6c09abac64eefad42a43aacfb344bf51df949b424d16dba91e6ba943467896c586e70b05e02eb9bbcfd32950c7e56cc79d46b892e82d621762d344a01ef856036fb2cc794d499e936ed560ae27d0bd5a57188355f27))))
(br 198
(pk 6 22 0x6b8950f3ab1a52acc56984b0c76d4987660bd5316fcc17b978f9a89ad9db97e9e6d3d77c398386fa7b16f1e1d9aadc0e73f61718fc14d)
(br 160
(pk 4 12 0x1be13a96e9b523d97874ea968342ead45)
(br 234
(pk 8 31 0x16ea29eaf19ad3158ef860a73f8f1e56f9f7c9f8bb5218b062f04b0d4a91355ad5be4fc2c76894822ed1c3a50356e62ab49944284a189779c7a6e99aae2741c7569d3383306bca25d5481ee8a95d27aa89ac612a1cf4c47285bbbe21fee286ed12d7f6a55d45719cfbe0d05b56da65e3c6d8c4bf6099c349aac2571dd10fba0601d73af548a423a2b7c5f6630caec473a7aa5820b22517222d4a0b4d32b1a5f392b9efcc3aeb4d)
(pk 9 34 0x72188f762baa55a824c74389efb328c53eaa3917fa90fbe54e0c29033d5e998f15175e2a2d4ad5bb59bef24b70b44f45af1c4f179ec0687029a95cc3d13b539e9cb5f0c7d95a169ec253943abdbe11edcfe15c9caf31817c3bed20b0c2be53b41628e7c7d98ba7f58f58a5cf75010426e99b30bdd6754b696add97d087de08e60aab6968493d8e0334cbc79b7ca2e82ce8252d95bc374156951643ce99e0631efb664fb4784d5ee2c58ff5baa5a8b7143cd4de96d11caab67b16dd896db58983f6f1f867b1d0fa084bc7bcadbf61c17e7a3785ec15b9ec259d4b79ca3898a8b78f09fa217b050e13d70d3366ab78f4385e4f543211e082876d37989cb622601a75d427e19dc2f04de3c50e479e3c1678ffb0856f847b2f00c0b96befd40398bec252d0bc7d98ac426888adde3c5c590a1f9f7d271fbf63bba33c31e7df2a41b3a27b62d8328cb412b20bc54134af1eb11666212db5893df6c5ab9e3c8862a217eb803b31f031c313d55b95c45efb09094f6a5c133c03c1f549f75c6df4514bac3a729aa90d))))))
(br 82
(br 210
(br 176
(pk 8 26 0x528bf5c0e153ebd4251135fa08c61768b015c9d31a5f8f21688bfc4f88d086bc59ad8914532519d24245954d41e8fd0f41c95c385a61ac82efa7bf8f32bd31d0616e788778f1fd2f9a93569926a1eaad20844cfa4fac8444518ba4155bd425588c7847ae82f390e78c47d129b6313b913dde9852236267884234211f1e08bd3074b62d807b0b7f4fb220b7e3c8a74c2a3d3d750a0c85a4b70e7107b8246848265ac4d847ba8f79684628550f532c5fa0f40ecf7a8f64411913d7551378f21ea6a91172430dffc23de9b1368b609d42118c45535accab14b78b)
(pk 9 34 0x1c265d4e8260ec4d6e8738f7cfb9d0bde3c42d07ab3b4b2039db44073a6510bd71bf9782643fa95d62f1e60f165d770a820c2782dfcf351301cf56f8bb8b6c1e0bef6169f589b168735ed05d44507b595e125683bc7af50fba568434203ca94a39bade3c2f72e7c147dc5c2083b32bd22d782e21242b71be2f50d68201cfae5d8982d9eac64f8bbc785e96c90dac7bbef7caec4cea28610b8a84153214b617bad68209e7975ba874a8b60ed13f5f7dc41e0a8724296f8c32fd74ee7edc03eff5a884f5150a8cff2c839214fb3d0bd82f1f24590493e8982ee151ccb7b214829260bfc2485fae4f306759e90562295afd55ccfcab7417d085b91e10e73eb609100e9fff0687eeb71cd2f9155eb71cc4a750701f1f9f5ea17825da55f1e0a04bed460ef709589bc7bfeaf09a47891fca179215743b05c8bd6d82d625d3e9640b154a2ee78c68855e3c07225a7ae484a36e1e9b4b3fc4589adf8c0996a9490af55c9d5be0cc1ee80f250edf0d0624f457b896f94ed1cdc8882cd7170725bdd482279ccaa1de3c90b070c174c5ddd620b2bac69a826752eb75ae7d5b80e1a95189af8622f1e92c4ea42df7cf6ad3b5c59f0a85e5922d1085ca7fbf64bfe7353))
(br 160
(pk 7 28 0x14b9e12576d83c24172eed9fc6129b59fdf5bd2a89b52dac6cb3fca59302b1d06a383cb2224da33f5eeb9aa9c714d6e4128f6c71d6ca5bf079b4ffe70e4d5ab6d9e7f2c55cdab767eacab51bd269c74a7572af49eed3cfc7c928d6a5a03)
(br 175
(pk 0 0 0x0)
(br 158
(pk 6 27 0x125ee0a12a8d2d374c425d66e869afc69a65f6e11cdddb7d9348b79fa81afa00613058b8a1a1d23f1345248c4892536547ba7aad8354bed46a50952a5d1175a6b9c1bff61b7d35)
(br 200
(pk 6 25 0x33c0c2eabdd28fdb56d9ee191a6eb68f7ddad1b48b58c0b6a51f500c4a0b6b21059b55bbec184742d14a6a10e29bbe3d2a9a0d)
(br 177
(pk 7 23 0x278c414e60b2bad3073975bfd8257df280fea60c5e8748f01c14f78b9a07129369412f5b1f7dba62cab612aeb5d624df331c87f317887e3313174417fa9868751121a5b72684ab761a47b3d6ebd50e7392494d227a8256dd160c41df4094160ec73ef7c520ad168aa543bd49085eed78f)
(br 226
(pk 6 21 0x315d3a8bd8b2c6bdcb8a4eb7f8d72e8bc513b1849efe3fcccf399e3edcd7482ab7ebadcacf0bd5e4835f60b7391adf)
(br 206
(pk 7 33 0x62673dd3a98f44589fb5986d2d835b9a64ed58c83113db162da1685ea50f83f62eb0583a98b941ec5a9562eb087ee2d94bf6f358d0b56a91f4479c99d4d02d98a5ac355e7c759526bcc164f6fbec23a5bea0fa684cfbf1e0d)
(br 62
(pk 0 0 0x0)
(br 198
(pk 6 20 0x6d1b53eea2fb17e85137e917e6b704c0ecf5ba4f34b24a16b5167a60760c1ac4d5c0fc9b5268b671add9e9758988ac462b585e6bf985b34bcf6f86296a1c2ab14b7cef1efb)
(pk 9 38 0x588b1a44e47b89da96d9e3fc62ea242da2ff35bb949e572df3e6b997dbf19afbe37d9fcbdfa730b7d75a965560f72f0a2658f7d6ae53b4b22412c8f3d95c9eb10bdea7a607be73448535be573d75f1658bac6244cbc909e7aed135b93d8367d135d9f9e887d7dd1d72d86bc7c95908ed4b64b7f691374cad5bf898c584a5d92d73a8d327bf4df31063243d37c48d74fcb6db3160feefa9462acb98c649be731289fdb26bae94cfdab06e53b41c070fe26fb1bb9efb62c226b110d8314d128a5addac67a676a1dbed755a8e128bca2faf1e85a1305edf05f9e37db6b148f516e83d92ad4b70660c89f55627fdbcde3c92f4deb6b295c23f17aacd4572a8d7a0f5ac2523c1a7a6cf5b6756eac40ea3240733d23dfa8b9fc19da969be25189257496a29da12a1dbe9e33fcdbf56795b7d1178f13fec5b1258b2c8e61f27dc67d2eb062323d642c4c659132798ba23ffd56a2942d67adf3ac1cea0d78f0520e135ac75c978f018b6fb3d322c05f3c2657211e1572951691358d566d3b56a87116f87d861636b3f4587d8e67d5195db69e5d050baadbe0b6b8686736789562b4c44dd8bc96e0c6df1e0e8748fe7)))))))))))
(br 126
(br 226
(pk 5 27 0xdf04e49b2293ab5d5646abe39874cbf3e0d67bfec113becb30b22f5b9c66aa729514d2d)
(pk 9 46 0x18b3941dff4aa6b5c9f0559fb889268cfadd02e942d9ee663195b5417eb3dfecadb10ed96893dcc48be3c9d12b69b15e7ee49dc7847038410853a77738a26b2113d7f728140fbb3dd47942f263d5627e39662550c9fbfe6c91a7d4b52a16c66aa5679e0803a7915d4b3d725af227a3189c9f18bc79c85be20f00f3a13948f4dbb2704ef1e3135802f8f58b054a13244e7d0ba55542db4583db47a679b8c56e9f4319acb30beac9350c1e04474ff92148d27e291d5b23a6333faa85b60a561c28f2ce289d0b45133eb45875ff235820f550b6950bdb93417e33d34b5cec139df115e3d46a518b6c56123183dc4141a93b7c6b5ba1ca75302ecf7289eee38c39068aeb09279b291ed7241a111568ae68eb09158893d4335fe22bbfe94b3725a2c4587792294fc299518ceadd05e5a26e4adc624f24c39b22985b4a83d2d19aaa28622e7273cf85226fb84b745d9918d3a313ec530778f0cdf4074692df32b78935e63413a93ef713d1a60d4b4293a1711cade71345de3db20eb761c26c2d69d3087d7cfab5271a67d0bdcef1e6b19789c0effa555291e16dce0d553e85edcdd6d6095b6614ea75f))
(br 188
(br 50
(pk 7 31 0x1246612b956ac5af59edd93d2662095ca2496f12870d6e927db682c2f51ac54adb1b586566fb3f3e15d9bc7ee8df9233626d1696c51f6ddb1601bbee8ad2ac23c536fa9c2d9208b99edd4b42f751d756c7d81e2645099d35f3e104fbf1e72a5f707835ebd3ad17be5329)
(br 42
(pk 7 28 0xc41362f7f3b520a8e1280756b1dd0250348326a71718d2429db00f88b9e19676ea515b140bc5df4b4069685d349f19d16d9dc521f73a54bad767dbeab179bf6e72d99c9868a3185bfb52fb817e280c29f7e3c35801b7c2693ba178b8ccfa16c6379a9c175694c93c4d178606db80615e3ebe0f0a5e3c256d)
(br 26
(pk 8 27 0x2e92bd7bc55ea754ae571188483cb98c7f60ecb44b79edf3c83c24130b6bd61becac9dff91a0ba2af42dbc7b682bc561c96e9ce065185189bf2d3773e6e8a64431fde28ad440636eebfecb1884a5196f2f364e8824b5445661eb85b2e82d4ef314cb99262a6bc7bb44eaad9482912b925a0b8183c03f75088b61a54532e636f2874f78acfa69bb6adb393dca49b105be2f02e9684adb1583c1463dd36be8f79b04d9f5ea9424b985257fbb0c9b178bb74067d24853fe6236f8f4b547acc7d9f6b1094140d360d0bc3a768fa16b37ff75e3c535f)
(pk 9 31 0x55edd79e52d550bd3a1556adcaec73b520a6ceaa5294e5e6a362ced5ba4fec9b2bfec2f5bab556c72b84fd39dd6f629054bee4b425120bf0ceb7b989b7e3c718753c44ba750fb0c0942b5584a6332c4ec70c7fbc6ee278efbeae53850eaf4c3ac3a507d379f3dc52c5a94eeb4c2f3b75c18c4a36cdadcbadb073df4d967761f2b829361fa31d6d7ac3b93c5673679366d09148ef9e09ad4178c1d26f8e6af5863d695d6d7cf915daa3c3a88ad415b6a33685cf4d360f7b996c4246dd704f87e6313cd6adf67c3ed73bbad4a12bdf1f243157beb1368b01896bdc65818907b6d4a2b5b9b5dc1abd72bfe35c622effa6c171fca41a6c44122503fb7105f6c13b6ac4fbf1fce3b8f877171d4905ee99e3ef0c9045c09bee5a920b94f742bc662f618da55738e6120b7d8b81b2c177d30cadffdd116a749120e2cfa2b8b36d71b42efb454952b5dda14ca4e688904036d3bb6dcaf4d5ebd14d529db3))))
(br 74
(pk 9 31 0x5d27e096aae5557aac48629ba206213030eab7d42b8cc243a639f25b7a4b6c5277477fb75817eeeda9453efb05354496b3fea491d28a7c96d7df673ee5286367fdcdfd775889bf82f522bb42f5129228a6549b45a926cb11d11f336edccfa6d15b4513154adcf4d170c4dd109424eea527de6b53e9da722764a955f5a9da727d3be5aac494d5139f70957d8e7d52af6c56e496d18a5b533efc7814fbf985e571ccd9efbe096ab3e79d15688a9cee6f8d3f37ba8832afc138f3e5225fcb86b9b2c6b4214823ddf7172cfb2232f3dbe35b5c29ab3967c5e1acfb293fa6d447311556ed5a1064f6c9b6fa9d5ae33fd26aa790c93eaf67d20e38eef32c9175cf2657584afb3dd3e76a88af36226649c25a531d55573a2bfdc4aa6dd3e8c411ab33e54fcd4ed7483ee0c6ada8e5addf26e2813cae405f57142f84ed866ed2b5f4e53cca3b62f482127694862dd04c1a39b7d4ecfa41094ed55bc8df09704ed09fb08a2917f9a9c25cbb16227d3b425568fff9a8849f76ec65a36fddf6736e6dac544ed4d9f54afb678c5baa9bd05717a941a9d7d89e93c9f6efba9f0cfbf1e53)
(br 198
(pk 0 0 0x0)
(br 66
(br 117
(pk 8 36 0x1fd5e575f82b7f48fdbec1377209bbaff70af1f8fe2f94714c99bb15f10fec1294f8f6c79bfff2ac647fa5084a3b9562571ceb40bf2ccba41111cd6aaf31e2bcc9ee6b05ec1bd156c10eb775e208eb67dfe6e49152093c8312c9f51fdc97d4727116bac5bb242ac7ebf7fdc4321056a9b528d6adc733d67861231053dc04aeed775a8b764855ec358c926130d75f052354b0e43db9e7e3ce5f67d)
(br 216
(pk 7 28 0x43977cce24520a8c9e3995dbe33eef3422cfebaf54451114d8a579bc36ba89fd99639dd2676a6a1d49dbb5e811e5cd5add7bd28c75bc382af5995156b75352e6f70e89188f38be3c14f5bdc55cd3dfccf7e2d76fc51b6f59f02d2bc78c6a622f9b5c6212afadccfb6fab0649f52d)
(br 192
(pk 6 13 0x11fd6e9273e67e4112706be9a9fad778fb33cd35683fb24fdb328c820d60abf7e7d3ed44434c85ff43afe5a03)
(br 118
(pk 5 19 0xf7094627f92f3ed3afcfe2b3ca4dc5ce5581a6cafc3ac59efb)
(br 189
(pk 8 36 0x2f27c4ae35bea2c14d2d4c9a24ea4f3516564de9955b94aef1e22311b75cdc79d3cf8eb45bb2566c4ca2b36edac929a1a5ad1704516ebae4b7ea4290742945cf8a7a8b2cea5826e86b1331966afb2168b2cc15f45b88d99677a0be6d23c256276bc79527682bc784ba8b1cd534821d6f819531162c25ae10aa89abec47ae997fd865cd23fccd45b9d82a99d423a743aeb06b8ce515aedf798a735)
(pk 9 29 0x4b63ad08a44adc511588c5e3d212bdfabe4812b71521f31d186da13229d6757a509443a45b13a93c136e825b64b3ffa05326cc3b521e3db4630ebce4a2877cfbaa6a45a9d458eb78f3df5cbacf49eb5826dd2cc2fa325266ed7c8b2a57f6421245f44ddd778f7d974e4343f73f35f7be295ba12d705bcc46cc532cf3272eb7db7d2631c103fcdfb93a3ddee2915fceb299fe2593f88ff5672e39aeebad1fbef46f1e311168adef649fbbe4dcfa4ea63c7d4d5622dd3df8d46519b38f7c16f356b0e4116786fa05f44c377626a93a8c3098130d4db7c45fe966a3c0b91e39aa69043a1f03137661ac1aa2c74db04c7ac5e3c240c21c35a8b6fd99435688b04d908ac72d9de9d32fa9d00ebcdf796267554aa7ce3dddc776f944c5ae76fe97e2918d897eda11797f46b63adc156a7688e72bf9fa73498bf6d1da0658cd9c95dae7e98874489b14527b392785566d7a30acaf56b0db4af11c634a2e672fb95fbb990ccc551825bf608c6494c3172ac79de3ca27109269dcb1e34d95c73fd2c68896f1e31025b6fea6b3e9ad291733247194b35e6db5f73a4c070e528ebe3e41a7))))))
(pk 8 29 0xb37712cff4ef1a1dae9a9b06bcd79d3fbd8aaaa67b8bc0942ff767fac67fbd11cced15d464136c55e94e0bc254830ea375b2cb1af36ef59f54f884328d8b8cdf22d8cd54d9f1df6d96098efd66e3e1cf7aad6d7a5643896f6b5b2baa5d6b154d632ea4ea367d96ad555bd2942aa9b67d96ab56af43c5fd888b7ccad6c9ae7b8c6b29fdc9edb2c6acab570ba56c5889fc2f33c4a76bb8251d04ad753d4c15d9aad11967f31e6daaab095a898a5f763f36ac4fe6bdd86b6f8acc7c533faca36d8e610a88ad20a947bbc84715b5b25920b6eac39c6ab4571cf949ee4ebdebd5a4d93ec17b89448a779c5f1e31)))))))))))
(br 119
(br 189
(br 125
(pk 7 25 0x32c5ccffa4fea9b7c430d995270c382f298ffba15d50562fe2ab3edba250fa253f9b8566763c34c3d1db21fbc17bac2102c6f8417a5e55edbbcba50e0aa84a146d8ddf6bf138967b551b62fc3831bacfb0c4f469a859dc61d77974f2bd60c5df261a1cf225aa85c6ec153be43e1298f67df62ca8eaae2f918d56fbaf3102d20a8e12af58625b3efbf7)
(br 135
(pk 5 15 0xd20b4faa74586ef5549a493489ee56c19b5c50eab)
(br 131
(br 157
(pk 8 29 0x1346fcd7cbb44b619ce4e8266b0cb49777b0d5e53cd59c10a7ca17539d7596ab25b17cdf2ad3eb0cb9abd6349d1525be5d7abbd96ab171cef99a0fc536ea494b6edfacb638942e85ffd638f303e725c32e07c5865749779893423f2f577a4e5d456155b2d87f600e6859c9fa12cbe312eef2b3e537dc61fc8af61494577e2deee320c9f0963becfb2215d59f2a7df3925a360912cd0af07267d8679aff806ab2235ac611d255e019c7abd6192fe4362bdf207de00c0ec31adbff34e2b375f2e3f70437f14d8356b0d1525de13f4d963e4c55afd455a855de0fd344bc719c25c82e163a739dff67fea4fb0ea5cef1298442c19f3637109db15c622f)
(br 101
(pk 4 12 0x71818284abf4d0915aad14e5eedb)
(br 121
(pk 8 30 0x2a5877ecfbbcf2516ee89bb3e1b62dbe4bddef37ca4c9f1f4d742589417f654f19f6fe5485166aca212feaa81817f92cb8d96ef0558dbe1b5382d9f1d18b25be59629f8dda2ef9807565a02cd676b8c489685d86ed00cd64bb8d546e7cfda8f38fb03618e3c03a2a70949c14370b496ed96e7af2746ee7617efb8e37d1ada5de5565d1058bc56089226f62f158dc3ee77ce3810810beacddeabfb7bb76bf719e469abc131fdf637558be0b510bc0bc702ddee3a7036652749c1)
(br 147
(pk 5 20 0x4b58b7781a75e61f12b068a57569b59cfec293b2cbbf6c305)
(br 151
(pk 5 18 0x71abbd5d0dfaddfbb1c674f9c7a38f1cc4ffd33e8197f7dbbfcb1582d155)
(br 95
(pk 5 21 0x1124cd17ab4b05340f4887d9d96161b6fbe4ba7f0ebbd569684a2b)
(br 118
(pk 5 12 0x3dc440fe416ad15b3927ee15aefd89a0714f7c201d505)
(br 103
(pk 5 13 0x1429734e108f1a49b8bbf2fd4d34c93e0f5def7)
(br 102
(pk 8 30 0x6719c71e79045cea2ce8bf669128584b4996740b42557974190fda5f0dccf140b7f504ab6b53feafa38ff50cb226994585b39064b974fe0517cfee143ee8a16ef2ed10aad40ba867bac85fbf12f82cbaa3a2fda7c38f67f3d08fe86fbb0ce2233d08fe25fb08715facf436c5b763e19c2f85891226932fb0b2e6fa6df7386cba73016fd3f93efa6572cb16cfba584843eecf436b1b7625b2e1ceac0b727ca8bbc2436a767ce64c359d5cedf614d59f58c36572e9cd53edcb947b3e1b396ec732ad9f49f0945e3)
(pk 8 39 0x59427b9eaa3d5abf59b38976d67ccb81cdc35ab9eeab6c4c57967157a4529856c21674d4c634cd32121b86fa4ac8a9f33efa269bb6cfac4cf65734c85c444e166dae87ca1933c917061d52fce3ac97cbbe888af70858b1cdbe4f9fc2f08ce36ab1a42f86174c3ee70b30c973cf4a6959d04eb85f260f7816699a1f3eb75474ab7c837cb9dde2e3bd758f4757b372fdfc36e1d58f50b55edbf47e9a1b77bcfeab51c8b979fbe6b334b32efa6bf306885f2c8f63ae5c9f33a6837670be1633d5de72bcace7c5fb82b73a6be7dc424d60c4fd8fb370db0ea8b362d35f2a97efd8759f513958c44366d55491cf8c0ff3417d20981cefb30f8e6df549b6282cddcee3557fc21093cb75f225))))))))))
(br 147
(pk 8 33 0x4a1fc2f87d8b036edc46b0396403f95f994c57a0bc432e6fb54be9b7436686066b7f2c195384c569a284bce094e6cb39f0d2d1ce622450f9be4970bc8bde7d896edfa399587d98f9995f20062f7f54906c586f9d2d61a28e612ae0d897121673be69c93618af8c9692d8a0b3744b08e5c274c3be4d3353ed0617073fb0358dde17d13082749efcc7b325fd782fa7ce39d6ecc3860bcca6b158174421915e817966d4571498e6142a663c724ef099a1fc2f1c05e212b0cce5d34515a5acb3e4ff8e71ef0b98f5e69900dd412830152d77a2a6add9745617219d79c222ba6ac6150eaf2e84acb4b45e1f40bf27cd78182f571598f1ad24c41899d2d7efc95cf3110f95d2456e2cb0aca4b4871d0961aa4c78ad97f60bb1)
(br 105
(pk 7 36 0xf34bf8fccbd8fef7fd3557cea77ed8a7f66d05b76c75a9164aa6a73971848933416a957cc797453b13ecdae7493485b6d55fc57e975cb4ef0a7d988b4da7ef749b9f0730300ec40312050d67d2700cc4a3db673d3a4fc89586c192e576151)
(br 161
(pk 6 29 0xf701b9d471cd34d2c16236b31e29aaabf5e873cdfc24cb969dfba00fcfe43392df2bf14d962b6dbe84453753c807c601a1dc5b44ac192ec36151)
(br 99
(pk 6 25 0x1add179b8d25dec1ab596af3692dc2bd49c253955a28f2c18712e56398358d0f0b0c8d2e6c198a5a6d455eb2d26145e129af9)
(br 183
(pk 4 11 0x26bdcca4bb083f33b8d9f0be5751)
(br 87
(pk 5 22 0xd2b14d7f6967c0d157e096712889cb8b6c3985b0c976159b05c65751)
(br 113
(pk 5 23 0xb121cd54d661b696ebbd6a3a8a9c964cae767c16bf61af49760caea2db)
(br 155
(pk 6 20 0x34c5db611941c33dfc395c062b4b4bae70d81bebf312deb9319c03c2fe25f7493b9178166a9c03f9)
(pk 9 32 0x1fc36f1cc752d2de72e994ab67d189d471e5fa4d25c534a59103f2a6ced2317e9581fe5d11de1b03f3daa8eb1558bc2a147dcdbc125dd2c3617c5ee46d8bc2fb042b315f81d6aab4d0144b92f7517a89424514c762d524baff6c4b9d4af9ccbe649a72d4a2e3baab57dea7b2eb7c3629b4bf5de72b14d495705742de70704d682a9b3d4d51524e4536965d115fbad5ea0ac1da5ea9291307a21ba1ad4c44556a3abefd0ae7cafac8753bdce67d97612ed12887a58c8605b10be59197a38ceca12db2f38d0f3ec5b7c360adae96547096fc77d13ffa854d527506d1e767c1ebd9cea64589883f0394c996d4ef19f1f924c48984f6650898a8f2628a2b1d5f2995a9eefedf3a86f9d9612a1cab617d8307a65d27b667c26158a8360aa29325c59ef7ab7ccacfa4ab8a2db67722f60a6f5873dfa8ac451c156784062ff9d2e4bc2e63d9f33f4456c131288c43f558475b00fcfb615b93d436a26558a4aad5c5e2bcde3003acadb3b055334e7dbaf53ac832ea44fddad8afce7bcb4d2cfb1d8fdce31c39eaf769b315d11785f19f69eb14d0ec2c5875536f86d66fe11a0ef5614384748ac3aa9b7c3651b33128f19ca9d342c9ae7f9))))))))))))
(br 157
(br 179
(pk 9 34 0x29ddaf337a5438542b88c60b4512c1e9355815d64fa1c23fb83f7d94eeb671e6ce3723842b63c92fe10ccfce493b68876e157d14c78adb233a4d837daa5ea07968f79263c06f53fb9d5f0979888b9860fcbc3dd9cf7e757b8a5a7f8963fd8df67be658612e28ce4b5da8ae2f7579970af51fccf831db27084e53a5aae93308b84b2f558af94e751179ee51e7017d8f9c2a8e229273a8b393a238037692ce7cc8072673e0c5cebc6c91a92878a171e7633739eac0d9bbed261760cce3eeb3dcfbdc795cc1b3af46e816b2f509730e85d868755d29ca57de0a5c51febe480dce3df9f940af3d7cf29689461f28288a4ca835835d8dfe178a7298c9f73abe56e0c0b7a77e1a1c9223815f40bcb9eef21bb69dece0534c17227999d0e9098f7fe8c7292a45fae777855636fbb47f0f21d3e0a83c6e72ab9067b39677b8ad560181207ca2503e49fb4a4b4a5f5a8fe433838edf90b9e998f5115ccfca2258ff52a19fe545f6f351caecc848280c6eeb0f98be79680e3968f7fdc6ffba8a4a7ccbc2c019f68c16aca22f07452c63920da99865697)
(br 174
(pk 7 29 0x6f9c45c631b4cae128a69206be5be5d6ec6218be59d3557cae738be7f9ec62fe4ff6fa2f16edda0661cb1bff3ee4b4481f2433bb424f68a172b94c3ffe594c5b9057cfc67c92cc23e3912fe8fdf9718e984675705438886f6c6387ff4ed0ed28f73688edb73d18ed04c2dad32e9fd4a1282c4b498dd461f329ed2423ceb5875be1b6dee8ed11ef)
(br 199
(pk 8 37 0x45fd5f17f3ba194b32b7df6c1a4c534a875faeb49050595c6e01c1a22d8b4d5bedd7cad37ef39f6ae0b14d269549769d6e77cf18c31782e9596ab6d8062a0564835be574ac38d6ce76d4b83f3ca4b0663dca0b18c2f46614930858a00e175b7217da285c9f75a1c2ae4184fead45a292937ea8eab17b7ca39652c1ebec3a0b3f5cbad46571ba941fdcfb1b9fc21989da15110580dba6132b752d43b0603a3ea28fcd4a3e248fa55fae73cf5b7d9cb75bf53028312d3e72c6fe0bfadea65c21df35195c16721f6e8d8e392dd00fe5d625)
(pk 9 43 0xe7bc356af5d6c1e7943886933f8c492ae6d3d92e298262b7fc5e3b7746ea962cf9034ab7c2a72d5a8c01abf18d0c882aea51508fa5ae702fe3391bae73324eeecb524530d6d893fa1293658ac1fb6d5e8ac2377fdd46d9cbadbbd84247b7f12d262b0d1b87fdc25c6e1a1f39c3cc4ffd4a9688fa92f7a300d8b1db63719cb6c1fb7ccaaf115180756a9f90728d2af358dea35b3f994ed10c622b17a55be571baad461fef11394b5cfd0c738389430fec90a99cfe2995c1f9cb746ce314b798f854da128feed0620fc8855be573fa545e72c1a5a0373d4c0a753442c178ac671f0a9fdb60992edf2bbe41a7cf382cf922617277e0fac45229943e7f296e53b5ff52f9b6ceb1561be48a441bc1c96e9a3d83ef01dc9c75e0be5a03058e9f21d73a887ced113dced05b0973368474551b2d5661cc9ca2530ed8ac1cfd1501e54909f352df00ea651a5fb))))
(br 161
(br 179
(pk 8 30 0x3da2218f23d6e3438949784bdc16ab090fa8e7bae9a589412b1e0975b3be1c21b1663cae2d9de56419caac162209eb653fc6707c4ac32265a26e3374e83cb2720187bee7b858072faa8cef71233beaaf94f70dfbd2f82cdae24bcff462fd9c44ed159b64c0f39111b86eba593f5daffa1c1744a2af4525f113b54427950ead96857aad57bf94f71b850547ef676b6aa8755b8894da2b54cf3969eea30baf9e42b7ba8c1e12724f8cd3b833332a6e6860372f5a97dce769bf7e7d03dce2bb181eba2598b7f33d930ae5a0d55e519ef4670965695c30adb4bfab0067fe57f9267691714b9d6a3398197dcff48fdf4ccb9f4bac59b81a1e33f3896769ef26aa339fe2583554e5264f8188f2a1cf7ab3fbadc52d1cf0825a5)
(br 125
(pk 5 16 0x10e63db6310da22b0b54ccadf77aac251b6bdee1d)
(br 224
(pk 7 25 0x2be7bfcaad2ac1454381a560b1354984e10b07dd7406ab369f794ce8a7beed9800ecc0fbe5965a4d5423a579416a2874b4c42a0fb74e7d44b4069a9d5560b71abe7b3947dea29a2b6dbe152baed480e54ae9cdd6059736d9d55f18dba76d185d55f95787dd6db129f2071d12f53)
(br 204
(br 127
(pk 6 18 0x1b6e5d21701f2b8947a9782fb633195ced6fdfbc59f3858e215b23d669938d6f9d4763f55f90feff12175ce729a98f457a81bade4c7f0ee3395b411ef459d)
(pk 9 32 0x5d34915f84b7cae7536995b68a7272e5a63899686e4a3f387fbc9f0227df262d7df530ddb7821705ac6bf2c97f440ba92cf9c73558a77a28183ef5939e472f701be9af5ce11cb2c19e7059cd2da58c7360cf29383deac2d6dce75221dfa4e7c12cb2f8a6d2b1734b817ef7fd52591d3dd96cbc44ead6cba13a4d55eac19b52715ee86670c5074c27ef1acea0b7aa755f3bf164f9e7dc56391d6e9ba5cd2e01cbe0e1a59c0cff555e975476b693b2c564f4a30a60ef6b049f658dc2754975842ff0b385be8067bd9f1825aaa5c4f43a29aa52aa9b7dea17697782cb9b0a4e623de8526aabd6b69d51d272e677e119f2c57f3ca00cfa4f964ce229365b5b5e9df1794c13eb2d94f7db159d42a59858c633b6bad45fc0dcaa63156295bf49fd2a92cd0605be97309c690bdd19c08fd23d3525e8875533436f8d6f0407de77accc431f91de068aba616915ba8afc6a376872c31978c3ec14bedd7c82cfa13ca61316b6227919b880c1eaa6d15b9eac82d08f7aa6e359be4e4baeb7b944c4eadb87))
(pk 8 27 0x5c062510ca9e72c83c162b55a1dfa4b4f339ebce7552206f68232dcb3149bbcd38b4ab06ab01910a82dc6fd25e97c432c9cb9ccb0fc1169a8e6e0f7382efc128d206c192ec233453683d0e7f229351ce7ac1ff714771912c82cf760cda876125c06fd73b75f239a5f1f75a4d94eb03d10e657a5554dcda4bd7e5af2d568a65397be18722b8aa382d543e36f38c497aa4f245c18a1315527c0cb2ab498072d24f0947fd2d3511bbe461e7a90eb05baef0fb49475ffe89560e4c16a2ef6948994b7430fb75fa2b671fb43773897dc01b08dd5aa14987fdc96eb627c2c96bf983ef36b0cfa221fca3bfadee063c2a9b06568efb8974f986acd2d7aa9619f45cd26d2e754aa61d28ee55a0b72e4f9f6282e214be23caaa87db)))))
(br 165
(br 126
(pk 7 39 0x468b9d7e7fb6f0ab4564b83f4577ad5a3cae792429d10d683255f7fc137a85cf72ee7d9ea8ec58e659110a9d416a94b5536f86cc3ce4b8bc96f982f6d3cc7439bce8d82720dc2f9fe935fd2cd)
(br 155
(pk 8 26 0x8a4b8daeaf318e11b8741fa6a2b14c253ce49946d1725c7bd23d8c5a5fc92b98036129625bda4fb2cca873fb322bf92205fe6aeba094a1d2098af7c4b8f33165da65a038587fc2120a1d2bb6da46c32fa262fd68b6da6a2b36a1d15242f0a64895f480f2d518478c3adf0d84a1a1749749fd07ea33f82c6e3e01c0bbe9ab3e1f6260fe2cc542a33692e2b0941f99d1424afce094560974b321bc52bd0e138186e14b1e1738fd0358de692a515fc8152e96cd)
(pk 9 34 0xc245db77d15ad227c45d79fb8f3f55abbcaca21e8a583f21856c7a2ef43093eeef4984ae8621b6d759f071fe8e54c154725d9c5d52d19b66dd107a7551ca5a5f62cd3530567d11e82c5ad1e96778be2fe4ad4ce96b4828d8a27bbf51cc7a0a0f416c5a44d46e9617c437436996f8ce7f77856c97211fb165d055903f04bb62a2840f24661754bd5a584d2ea0305a5a4410e46c77e5ff794b489a990a3eeba4d5d414515d5082a8e63d113d965c7bd2d0db7d6aae36c1b93e6576fba1f1893de7b3cabeffbd54733ad477ae85f3f8298f709b59e9642a7525d2d0958b05aa5a5be1b116504bd8c22bfe8bfb1fdcb22b0950e22df5a94be72a6a28767dbe221d7cc969ffc20edf2be49ce362b438eba574513d95c6622e7c25cfbc5d21c5cdf5a688bbc6a13cc6c1786625149098495d189d7cc06150567cb2651125c7454cef7b9b24855258f4b16150bbd4d21649a98455c2b73826334995e6b1450f7819e407754b4690361a5c075d088a6ef4931a2df0d868ccd17eb9)))
(br 113
(pk 7 34 0x39ce6152c102e97a99dda0f65e030bbb5520f4d4150e0fdcec7aa2993e73aa7942c31fd54e8b7c363b7cc31f900dc9f3c66ee0c00c2ab55ecb3de2c5617ef1b6487476cd6d862977ba8c25)
(br 173
(br 135
(pk 7 23 0x568acfacc909ca9df20cb7e6fa55ec3714977a6842f6bf52612cb1bf4ac6ee86174592c593ee967b49896ad9a61bcb74a99986606174677e1eb9c2b0af76161b95f35c5c867e66962d534d969ceafee6b6db79b0d9692222b36a6c39a534c7b0cfa6da5)
(br 147
(pk 8 39 0x15584ea8a0304de61f039ecb2152b8073752d05a05f3a4dc40bde7786e16e2152cb395230d9a28f6aa23cbb0c4f5ea62c0d22616e502f28b3fcab67f27c174963690702f2d4b97e690b2b08d3be40391ef2fc3f23c52c2d9ec3e2b9a8ae1152dd40b6ebe79cdd2645054b789f397b0645b4c341156316ca8b77912966d3748f65edd60a6ac1c97e86d2b178a6422e54508e39886af3fc660305b19639312fb9c2e2cb1a5cd3207a1f9836508bf808fc9f719a4d87)
(br 155
(pk 8 27 0x187cdca90b60c44a5b1c379697fa4c195206b2c5bf46eb04633f8d31ad7e01e7d8e620baa0592c2f187f443689b2cce0bdd43ec16e97357910476ecb5869a94e164b73e621e0bc0b8bd4e62fe5e60a25ab4da595d6133f3869c20fdcec167c2f675797583db08907a524b234dcb9f49f62dfac10bcbaabca610ae7499fc66038a53a5a5d6e84ef907da73e69920a0b34c536c38ba313382c44213fbf58e17a4cf9aa56490fb48a6f9189ea650fa9f0d2855370d15b067f83dfa9689717b92950e0a96cd)
(br 195
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 99
(pk 6 30 0x2198be9842ef0bb77fa0278e96f3b0c31e2154900e1ce57a18e59fa564bc14ae8a2f2966d92ece931bbe54e9aa5)
(br 117
(pk 8 37 0x2a467f70780779acd6b240ffbc0fdcb9f296f6b0e28356acb03fa98cefc44fadd01d2e7b807f7efc221b9c71e4503b924fd32cc837a85c3205ce5358516c379c530f0df914cc97fa197fce10926f4bf4bb7433ad1fff4c435d2fc3c7ff163986145bda076134307ec7ecb63b9d9c65aed78f730bff9da524a5b16e2f68556a22fe11390ab4b3edd2e67d509941aea339d5a4bf2eb0bde28658a09bfc38cbf758d5e87610b17966d2447ac74b6ffa6a484b9aa613b065d5ab755ead609b80e06fbab8d3869c5da5)
(pk 8 33 0x185fe2bb30ba77efe62d15de219955ef6bd63a5f12fd2ccea985d9f04fc7b6877eff3755cbf6774b638569d57b0a5e0fce29fbbd42a227be91b649de508381bcc1586ef0371d6a0998f2f8321710fec70d19a5f38f339678457ce17e1ac584e061767de69694b8597fa4be96ab966efe9661f53f4a67ee916bfaaf74365f2496e641ad243f065995cce7b65311b425f9fdd4b1dfeeb33db3e53252c3ff0c97653dfd42a9222d33461690830dc3c2a570bdfba1a44ca8b60d9c623392c7b1384732e2a488ad531ac0d075a6cf994ae170af38a90b95d759f694b85952f37cbbd352fe5e7f80be93753e5a4b8bf794152074bbcf9d4a16785243c560a6d56a288eb67238f0a8bdd2cae373f644c31e252c2e03cbe259954fc61193))))))))
(pk 7 26 0x31d23ecc8dd14c5f3a8c1878c0da4c434c1a1dc81a1622a939bdc62f9dc766738e62f02ea659b49ca9f04a70be4897e249a50c1a70b9881deadf438a65d65a4806f0d9a9c3ec1313d3626176f8ba9754d0e7ff1862168ad2ed7786939d39cbdd4be618b9fe4cf9db3449dcb9c0696aae41)))))))
(br 174
(br 99
(br 98
(pk 7 23 0x2956ec5b459cc399d75ca32d618bbc66bef9c676f298ff1c366bf3aa60e6eea56baa6b30b34e796ecf6b82c1eaa6031172b0d452d4f317b96352adc14367f9fcaeab713919a4c6f209efde48314398376ec787077c7ecf39a94aed7569ed0a1b3973b8d537793dee8bb6694927acdbe590d9caf5863703bbdf2db52f8f)
(pk 9 34 0x61bef94798aad9edd9c9ccab2782cff01806120f49c446b43add867cd78a66233be4a412c2ace9abe4b9a1d8f44af14b94ddda3fa5a176193c16f20c625b40a448c5db2514148ab3185ebd251416c37b56e7343ed94462144528891498d8e9a796d9580618d5eedd733e0b8562e8d707aae4a7a698396ed36aa66367ca58e15e95b86c1fbd18252b75e8cdb61f158dc2d425cd5ac31882d2876d133f979c19e5aed55b1d9f13d44e67fb976fb3d7a06c705cd69397359a1c39db9f35e623b5ca8757e589698c98626e0c4c7c496a88d6e20f43806e54e98d6eb357bc8ed6d15e2f4a3b64828da39be4ac31dbdd36d4a22b33c8a5562b7193d0e6b98d1935ae12722b2d4c51417bdee1f25237026da220a7cd7b1dcaed5bab466bd43a5ae745396db8c4a4ea94452b72b8b1c6b52ab4dd6edd36b0ce3ab338a531eb8280caeef3990401cda69b59210b98d2db742b099e4a64feff8d60ac3a25739c4a1d8e3321fe5b60bd29cf8f))
(br 109
(br 135
(pk 7 21 0x39f6c9e969869d2b5b8b7f9070dc7c09e799e1636f0ba89f54c5c0bd214f3e116c229ad7de58d248b6eefd7a25133bbd5cef5ac5241bcd5ac313f8dbb2bb3d9f0ca8e9431b099daf5677be5c866dd304cf2cf0520df2ab2b85dce05c3e3c77d1dd)
(pk 9 33 0x21c14778acb25dcf6ec167277293283f3fcc749f19c7ce4e89569beb7778180fb6dd37cee4f2cad85d9fb6ee794ea4d249fe36eb4bbc5df302da66fc81c5307e7f0d975e6c33e78d5add456977959a47bddc11876c536613c2cba2ebe99fe0ac74d49913259d4ddd22605f1bbe89de4b7e54564d2dd4d3f95377d8894ef39570d60a7e4172d32ead1972d175159b0c496202d6626fcbacb27c52a2e32bbbd840c27b3d5b62c16dabef34d0da29becf4dc2ef2bacf9c6fb0d9a882b8d341294a6aafb9c06dd3734a5a3fca5128e94d24f66dd73998157a513b959cf8f05f9dce5cec5b6dc7a14c35cbe11bb4b05666903a687c23975ceb33cb0c06f9a23bee934ee59921ccdefe515b5c3ccf0740f621f0da49fa9f69278cdcb9bf66f360953a2c343add8b6b95dde625f82de61b9a678c0f7954cce1d6ebbc2712c561778f0dc4b4a0dc9a1b38f7dfbe4e7033913b1407ca2fff55c2bdf94c4d729b314473e76c67489f9b76c54ab3a3))
(br 89
(br 135
(pk 6 27 0x1b6ddb3d6ef1f14525651e7d6eab4f2f919d1085ce576385d84063997e1b9a5858a5ca33278ac3ab56faaccf2d13e94618a466dda4d966e03716b6db63aacce1ea3)
(br 133
(pk 4 10 0x15a4a9688edf96399912d2738943e1d)
(br 147
(pk 8 21 0x162a2ef2b852d758e109e96683aa22bc717f5e12b1ca3cfb8218d859c67e156e9018ca43b35834bc4ef0333c57051ece64f10c0cc460b39b5e6573d3510771c5c4394b08256d05159b8ccc10577b08ac52370a668cd69a8f38fa54d62e75105828df0e64b169611985d362805c33173f294b46439b49e72f7aa61721d96630c6f97b474ca3c73638280742ce738a4accf73db962ae0b19c1ebf6582be427158a4eb4421b3d9662cc89)
(pk 9 33 0x310279449f96e8dd96f2e784b1fb10250e0aee909f21e7294c31d219f620fe5c20e625db19e3131f6d35dc2a1601f7f629132c87c2a29b3ed301f34b16383f95ba29b4b099d0e52c2a1f18a78db43826dd9ed26cf39806db094c535bf826083998a28a42c12499a033ea5add1882ec5844e068eeb13387c1e1cc53b625d712d55b7427cf32889b78463c406f94c29eab1483ec46209db2c61d69818ad4dbafbb820be70bf0bbe4276fc93ea280c93ae664745325f5d12b75a58252c662222b5e2adde6070da4b3d26eeaf5eb3e257c8a41d728193e0952d0a0f2ea69ccb13a19cc141e5d2b037347c5afca69a19b51569b040d39f3b09b98e3139c0eccdb19f621f5988f2b9d531b8cd5ce7a260b75a5845fb6b09e43ecb33a8b88c55af698c771d3057a311704a2b60876ddb62fc31c2732ea44dd0cb21f0f1b425608c4ce1551053c83c5269db59ad30e8580f0585ceab514c4312d226e866516d3c9b8f4a01dcab58342972f399cfa879aa539f0ad32b8c5b7de1cfbef9149cdc4da2b8955acd349ea5a3))))
(br 110
(pk 7 23 0x5157276c3980f25823312b9c67c22b02551b9c23d8acc1a1d1ce68cf20896250f9971cd460ee55154caeb1db369b6a335121e2e733807371984773bb4e256719071e2a7422d584a0f72b085c536fb2cce576bb6ec48b20b07bcefa524d7c92243a7f203)
(br 202
(pk 7 22 0x729ce1359b485b7eb3ca30c7955eed0c6f41e33482f1e3b50ecb4994a14f6e2a3482b13959de3c682bd07b68b70f1e133107bea41035908ac0b15a7a4b489e8737ca41728adb6a578f493c8cd9db2f91cd0e76a8d96904da06ab5b8ad4a63d9f6dbc782b05242eb996bef)
(br 170
(pk 6 18 0x2879487f1e7fabc456e9040c728183acda2cd16db038ed11622ed511cc0d82a368b04c9ed73159bc78adf4d165349)
(br 94
(pk 8 32 0xbb2086163d171c83b6195785dce338bf2b04d6a5d6b67b1ad858e5737e50adad9eccd5602e886caef371b0bb94457de482d2ed36c6bc1308c2679076d5e7730f2b04ed79cb4171d0e734e5483260dc1708587dcefd34cd3eb765cdad9768bda932b9b693869a86d5696bbc2ee3bd2cd82cf8ade6e30aabc8d77a8eab128ea060e6cf4677a8e1c0a1828cf076d20b9c9070abdde76eb8904ddbe1b19bbc3ee73b58b79874a0bda0360a69cb0b5c1546575ea5a87e238c0966b0cceddbf4ad8e0b249aed24ddfca49571ac8d24ed8e5fda2035e9faa3840317015c7842596d882fff4ad9e319dd8e7793dda158f94c82635d13d95d85ae15f386361870184a176d9cf8f)
(pk 8 36 0x28ac5e3c0c9fa6ab37fc908a679492dc2cff4ed38f4737d312de23f6baac142eff8347d29876f1a4159a7a5b49397bc679ad252945c6cca8eff80ec5ceb31ce1c4399ed69080701ce75f0fa636b01f5164fcafd9bfe3e94d252da6b4829a08b5c3cd5e3f08d36bcf8adb59b56427688b6bac490a95b6c13ca48acfaf1eb37fc53a11a2df5660d490985af1327b385de3c9f6ba05a03af8d04c4ca6d5b6652647d46a770a5b13db41bd163a6139e535429aa48ad46c13d369f33c7b953520823c77f2abde6e31cd2083c2778f2d6ff9893d016271d1474ad6f1e11d82f37fc2e92db0e8267d053ca1d73))))))))
(br 179
(br 109
(br 135
(pk 7 24 0x43c94ab7a841622d6637e367c3ad2ef02ca4926149b334b28f61cad2b3f806d4c9f159fd746e25e3f679d2cc7e4b4f3bcd2dfb8662f5cef725092de527fe4fd34bc724987fba47b1941c2e8854c9292421f059ef8d66f57fc4586f0ad6c767ca583f053fb4bbf7c6fa1c6fc75f0df0ec3ce6724bbc65c28757)
(br 131
(br 157
(pk 8 34 0x1be0ab1ab56e1295f9906b0c6345018272f02515efdfbf41bf7eff9c71ef84ac773f2118697490b9975b88215cb49d0952f38d0655ae89771fd9ce27efd2696927248325b9efb1485eb745c22ed113c57e649f513f0673966a657c2c6f09e0b83c2c7058ac6cfb4995cff24f06f9ef0492ee4b7391cf6303f7258efc97ddce71bff55335e137cac57c3a0eb754fec7da5f2f1be544ebfebc0739717cb0cb4a98338b7856e1d391b051592f830a3f9c1526f3489a881fb924ff61d508e40d2aafef007c21b0582a86dd5ead4ea49e5f2098752a724b973c319d5a7f279dd2a39dd3c70f0b38603739577e338ce0654ca7eca9be42957144be0c8a4bd698314c9a3)
(br 170
(pk 0 0 0x0)
(br 113
(pk 5 12 0x1edef10cf6158955437895dd834b4aee34905)
(br 161
(pk 9 34 0x2fedf320e34d2737e0cefb592154bcdff2ff4e109cbfa3066e3bfc3084bf17cd2ef51acc274503034de35ee99de6f07e082f83c6bad57807e1e945116c1ce95a9384ec1abd3b5f3c80ff7aa76b27d52f319dfcd216dfb631bffe104f25d7b5c6c2af9dd5e2e4e9bc239e52a2519760c66591feee45932b67433af07bfeaf958dec219d1b3d5786b129e4214e85d2aa9089bfe77d7ca4613fc55481c252fdfba55e7901816f0aa56e790f2bec25263349c965ce0ce10fbd523c1e2b79873a62cb451e3f05f19cb41f7e84167f79fa25079e429c18e82615bbecf37d3c16b5a4e29afba6407f53942d48f7fd2614bd5be6c8427f8d6373380c6cd6ce92d79ca92dd2568a429e5cfe09cdc66274e797172b40dfa49dfe1fe07a4072b68527609ac74d3530561f2cb3dfb5a6c842793fc52e9942d498cecc05bd1742170195affaa64f79b5b6649f1d49cff3ca5b1982e939482d8a450c2f2d05bb35cc56ffd3a03efaa6d27f6f0a4de1a5686337dfe102ecf3c8e947a74bf1e5732b379269f4a8de538697)
(pk 8 36 0x7b0f0b9bd26aaf558cb2926504bd9b32793498c2d63149671496d4d8315fa98521b98f2de5deacbd830b2bf63147e1e11a5835f85975531d01e495f1159e82f0ab406af079e992165ed1e2dac6a15ac3ac315a48d861df49095fba45cab59b4e0860d6b16c2e2f4eafca8b68b0be4be0bd2c31483c1360b784b81da523d8217329bc2deaaa5954d97d17704baacb5efab490c562cf621a5f18d6e4b8a64927a4ff0184ac31bda52d87cb32d1793a1eee65e099b9a46dfaff81d2b9f3092e5792e4f84b669e57c9130a2e482ccb84a2b19f2b49610549e91671c6e7182a5c2967ea8f6e3c11edff058dc1ebf6893c3f9e54fccf50387a609b328a17665aea99f6319965c957bd46e7)))))
(br 166
(pk 7 26 0x51cf2bb16590be196b633b198f52ae31167f8ad6b4bee749a4e0da2611361a5f7fc0e5962c1f94b4a86c93be17c45b483d262b1f554e843694e964f4c22631ab48368b4b6cf0e85c061b57ddce497)
(br 98
(pk 6 25 0x719fc9e0d5581f533382c2f18c2ec7c1bf417d7be5f7ae41974d0d9eb16a93da493cb20987d5359be5a5d74417948c7f632785ed2a25933becae373b82c2eaf14df9eb979959e3355)
(br 103
(pk 7 27 0x3b8ff632b85eaa4387863ce85f635f2fcde25c854a1795d470ebd56abdd612afb2e57b903ead66376089d295eab55ec32b887ce2fd0e37128e98192629d7834b4ab4b849a3738749f0bc25b139cdd9e72b32c54c963830783a0668baf8251296869a5d8b3bf18ef44cad20b)
(pk 9 36 0x1c609bfea9842ad01af5bd4a0f339dc21c4b24ee11d7aa3df0254999dbd47f22fd2a5733ab64bf8dce4dffb072283f6777ca8474c86a33c8dd7e25173bd47146faa492b72e33738a5e32cdddce722f57c3761a299d261f7d80977e4bd55357cae6762facb17732e7cf39f256678f33f6be25fb4aad69269605fee9586931ba44c9252fdb056bdf04ace57ef08b60d98d7cf60b91a595ebf927c9592ae567c615c969324bb9cb9c5e249df4a5d33abe73d4cf371fcb1f85f6277599cb3eac49eb739bdf2c15999f1cfb3314abf12d52912467a349a2d88cdcbe0c9d10e58e29976185e49bff34660cdceffb03ebc297f396380dce17bfc1eacf37c13e6b197505bfaa31b87c2f45f7c20a1d4b6b04d9852fd5661f1be0fd895567fb06c32bb5fbdf292ca7112cb2f954886cc99d5e1f038cf73c3e0fc5ead1baa8cdd6fba20fbb5bd4ee95528e9a85fad709599ca5f43b1d82a989486316b1fd8de252f87d263720cba723355a8c8a7767e08adae57496561be4ff51d233d82179fe5709d2169680651c9f3760c56c37d99d5a97))))))
(br 99
(pk 9 38 0x19e0b02c3e592ba4bccb1fc94b9f5f81ecefd0a4197aba3e47d3d6a05e0c0b263325ca5a35996387397788aa6e296b9c251ddce59eb80721f4d8cc58e5fae70aafc2185716b5b1f78ccd6c97371a58b732d5981529d70c329d74f9fe88ee0b532bec287496bb9c6c27d29deac1cbe452197b58617496f86d56a9b3a944c9b88d2c2d649e9b16a3fcefad6c107eafb4bbc2922d8ef34eadcda21a4c36ad27894f93bae8eee76bab88bb41adf2a5aa5123185d84971983c1fad33958497495f8a5279e4fb8975aeede3451ca5a7fb970b65729691320dc62277930f8c66967f1baac239fcaa510cba52d7daee20b03c5793f4ad6c44fe93b71e6265c60b197e2df293c9a59b48ba4a557d9ece1babf2d006e0d7de652778b8473dbc6c7ea3d0a6bcaf6d3937b49d99e679bb1fab41fca7133129fa6972f6aa64193cfee23705b5ce5125da2779bc770e1c4a44b46514b4e6027cb542df5971a55cbacdfae794459a58557e21bdacf1baac7707912ad74fe7692f6b8482dc52e55e1fb0174a349be8afd0e96b5c2b9546e25771c826f82d7ad2af7986c459f4b515ce8739023de2536a5a0861f1109292cabcec459fe9351fb71a4125cac2f)
(br 118
(pk 6 32 0x1cac26f2e9fd847a5b03fd8728b7a7133968a47a1692165e099cb52094e6a9835ea9579a1c520a1788b0d97b6260a543a6ecfa41)
(br 94
(pk 9 37 0x4bcf6c10db94c7b3eb539058e3c9e1f2969562c3ad26bd9fd39e6e2572e5e857cb263ef3d97bf4e5991db1d474a9f556c3198b95cfbd7057183a2b43aa762e760c171b8284abd198e6cfaccfbd3464382bc4b9ea305d209562e5bf3719b2f4ab0629396a6cf8edcefe69768a33b4eeceb10191a1760b3e9d60c76128a5bceb0b5f5bcce552b368f0da4d82d749d27f5198f0512b06e3439bced14b9d9fe260d533b4522f1a4164f59b4588b48f54dea1397476330ddf656cf85f9689630b97641164ab7686e22ad5589676a8cfe671e60e9563f06b47a5b3fad6df2901a1cb279f3a4c4a3ecdcce2e1496995d98339115975becbd260361af55e87fbc134b0698acbdaf4386f47a5d0bb0d27f6ca7e9fe48eda9852eb32accaea9b055ec1af42829b10b974b38e1be253388bfb51998ed17b3ea207f0a73cdd4203256dfbf6ad638956360964e5533d85726e234315d10ad74e70a51333ed5c5da30ac6cb119e0ccf17b3fca49907bc588514aacaee305bd5e6b330feda4ee92176bbad8319e1)
(br 135
(pk 3 2 0x294ce112b)
(br 151
(pk 6 23 0x1e5273ede3b57e1d85520705d9c361bd9dae5d0db8c27715aaaef4bf0f1567656439dba457dff9d2b946781cba3b58b05674aef7983dca3e6107999c82ceee7)
(br 131
(pk 8 33 0x5e8061fe67f919c1d52a37a3b497168762de1f19ddc8319c8b971fce52e58ce7ecfb0fac4767f0b2c68c6634b7878164c7d3700c0a0b3436f3e83d852637b7025621676a7c58889c87d460b25e7b32e3b6f6b67d04bedfc4bc9b89f7631f4743bb71999e6f5609e31f676e31b9621657df58e92f93c99c13eaec416977b5adb88a4ac77cf8da16eab3685b13972e4f71a8cee0f19b3e4f856169312fb2c66eb99c6c25885a48d84bfdb9d46c24f9bcaee33b5567f0e776bfb0a74da1b7994b518ece52453627b5d)
(pk 9 42 0x1630e67dae2d7e4ebb1aacf9cf33f5f512ffbd26d30f4ae21631cc4303b3edeef158a6949769090f389128c76d22b11370e5efec639ad5263727e130abe076967d56eb7709ebd3ba8b1c564b84bf4e622ce7cad59fe7348882fdff615a1ccd663e488284badc9ae614f513f852a2de0fd66f6a7d2266535ff424dad255e087de6771de296f5bb493ff651ed168767578d0c64687470876fa2d167779886175babc778e7d8e8deb982da1df42fec4db0ec7018755e3b5ef10656f3ffc9b68cef35ec4894acc8ecdc32fca8dc80e4fe70482517df456e39b1d476f313ab01f9cfebd0e9dc45ae4f9f526c2149719ccc295107e7b6b9574a07e9f3b93c6efb110f037293fa4d29cb9d75da1bca539af5532466c101abccce110c4556d2b567acce5ce3624d19f4de1b1db09dc15c243f62cf1b9dc9e2c95c9a5328cc2e58d788acd9f7df19f62bc8658c366739b3d9f14d292eb30b))))))))
(br 109
(br 194
(br 135
(pk 7 27 0xa3fadf06bd4ca593f5745d2b3d9529ad4c14d1ebd99441c2e6f195faa3f204f74a9b75aedbcf33874db1b691eab343aeb47b3d038348a56cf2c9fc6fde51aac9e0ce8fe9755e51376fe7c3766eba55a799caeef1f0af4adf07d3d8b453d964662b0ea0c4f6787c56f920c41eb8dd5ff338b3d86ef6e87cba505d0cae330bb0f8f)
(br 133
(pk 2 2 0x115c497)
(br 151
(br 167
(pk 9 30 0x30a8e550781307bfd76cc433aa5f3d3379643a2b0943667d285d59571768c5d308df5956a2f607e65f515c579f06d9e0e7eb3c56a30a6ba09a1d832cbd4ae65b117fada1d452665ca0a554263d306a517f4b56306ae52af83f1976d66e8746518941ecf55d706625fad2665cde63dd7066a503acc631bc6d5a4ea5f5ca5bd67c2fd19b625079fea39062b7285b67aabf463be608b2a2e2c15e98a5b2990398b2cbac6c6962519f6f9ad6362c97afccac16586dbb5eab955fe1a582864b205c5d5717583cc7e62a297fa18aed0c2974b0cabefd6ed573e070d9aca38518c29138d9b771094cfad578c586714b9feb31a188aff5d2cd5d5ae960a039896435e0f0f2814d5d859786f94591d30bab762183d167165d43b1c59129cbd0decc772e3328bcb26638559886023f22b7c5f17497deccafd5510c3d17f83a398e1f56578847a0e03e0c430d84a932b1555a0b9f3fccfedbd5e61b19945db14bcdea4badc6209ad055b85470a261bb336eac5612a1ccc93416ba5afc633783cc7a0a65d9e6db7ea941d777)
(br 182
(pk 7 29 0xcaef195fe31658cc4b959eff59e8a67e87ebac733ed95352cf215bf95c65779e49779aa45dcf5dce27f158c61e03f256fa1bf73c24cc4eebacf4a5b3c1e3e3fe94e9954827bad7a212a8c3659)
(pk 9 35 0x10e8330df83f9efa74a4ba2b898f5d0d462beb556d8674543e1189fc2e4b87c9799b16519675ccf1983994ee09b06e567cae6781acc6a8ff67eecf6670387f949bb3dc5c19fcfd33db1bc6faa3e01f062e37ce8def22a79e9707fb433fb1cee6d9fe44fbd9eaa41314cea7ed4ca5bccaed21f67b16b16b99f08c28b3aef3285f6ed8b659fe292e80779908f5a58ecbc2a1db3084c5d298ce3e4e95819fead65d175ba748309c0f9f15c05acf4d6286b293a83d32ac58411311523cf6d1e775ad8fb663e7b437af7b05bb83374c1f78684fc7c1faa795b8c64bd5a9d3fd5e657eb0d9e8ac977fdb62983d58b176822bd4f942ebfd68263d34b2b85619f7ab568265cce4bdc49f62c17f53a0d12d530f9ba60b0fd60c6a94b02fb2ea8cdf4cc7ea08970a044ddc8a0ecfb7582a9bcc0729b4826ff3be84624f862c3338a61f6c319d0c4967293e4b8c4157a33fca2fa1d5312f3c62cc789ead20fc66a98352f975ad8513457750a75af8e30662fd3383f1f0334adbf4ce25a1f6d2fb74d5acfeb3f96e7f6eb8af586af56aa82629b49e46309cafa18316941834f263d039fd5338d50f19ceb876107ff7b481d061e0d54cc7a30bcfad5306a1c53693367d2d11e74b56df)))
(pk 7 27 0x7ed18fb7d9e2b35fcf5ca497a98526e54d4786b51c2e07db0eb0d5e34d6e4f9462520c560dd537a9411ae8d2a7fbf4652b2bc53f4250792e3e2bf28e5f3cf37d6ed7798dc3aa9989fa79f2e103dbe8ae5c1f1857e5773bd5e9d74caa41327c5625a8d0eeb1744a756ba2bd4361f60d5359183e527d8e316ed3a2587c14c21e67778dca9acd1b1))))
(br 135
(pk 6 23 0xe30b529fc3e0ea93a975e6f559be5cb9b69f2caa9f32da22a76d5f54f9dc40b8707eac877cf8f2b514acdbef15b2d37a94e78755acde3f74e31d09fb6b4c141fb0de659d7)
(br 133
(pk 6 28 0x117be880cde17dbe176157d544b890284aaee81427e4f3ab02e8997f4727f3bd54afd6d856cce773907e7b)
(br 151
(br 131
(pk 8 30 0x67c1d8335a5f30b79bf2d60f1b75a41aeab76c3444b8774ba29adc9bb04bd1aa6b6706b17c2ce367d464c2294d86af8741dff4d5827fc34a52a4b5846c6129b31c837bc25e8f98aeca2b8d6c2622ad15982cce7b39c70cb8a49774b3da868b7dbb05b3f96275dc4a25c7e8260da2e30710cca565985d6177158c4fd20cba61ee9d41e8805a03e5b7c36c58dec2173db2f8c6ed152cdd99d97e660ce3ddb0b2d8231799061d3a86d5f62dbe1faaca39f3a590ca20fd155aaac755997658adbb74b71b92fc160f5261960d86ab28e165db12edd67a655492766c34562cbacfb7c3a950d82dde3e60bf8ca31b1)
(pk 9 35 0x63abd9f0cbbc2fb8c154721f06aafd2663bbd06eb329fcf605578437f6154a54ddc70d86bc157c9df331f0ca2e3608e98b9877ca37aefe738c374978edd92e17d86c2fd3f4283f3b83354b367f8e884b71b299fa3af43e166fb76eb69779ec7389d682eb54d9f4b5621b6977b7f1c3a56b09bce44357955cecf84ec1518a719d335bfa651bd77499c64ba7c39d878ccbbfe687540e1f85fc74be60c2d6601695486686c5856c97fe98ab6aa14cba4e63e3f74b49ac49f504a293b3944fa693add7a3a605c599ddc07f55cbad26cb3069f3098945edbb190eb45deeb07ecf9c9459d4b58ce731f974c434168beca512af18ef17cc145df9d6aae86d265d8e71b061ce4a0acde6b199c96115a1d173bd562cf8656327cca0fdd60ce7afa61b7983354a2e4a5b166390d06016504a5e3ac60fd1474cca67a2ffb630850860994da566ef4bedd3fac88a0bc7296ddb4acc4b7ea0b5ceef3910ccabf5558c1ad7ab0def36ec8329bfeb3696e9fc4a07fef67cba7293b8c50e2abe09bfe96b74a2c30e826c1aa99cfe97db55a7562a3b8958de15acacc2ec1995ae0b31c565779d171aad9fa5))
(br 127
(pk 8 26 0x15bcee501bd5e673c38758b4533aa9dc8a378dff28a95e33384f073bf3877e7418cf3513f5fec1395aa61b036cc2bc2957f2a7b5b51c24e7418efa3cb5f59c4c8ea97efbc37d7b9d2718bad8e0a75728f80ae5595b15f7abe29b5dadafdb67709fd1ca52b272b5b2caab9d69b5cee4f33b905484ad7f60ac70db95dd5f2cbfe6509dd6b3299c8584f438dc835a6fd2e9bc21054e819dea9e5a9456593eecd7ac7dd00f7ecf672edbb8c5ff10de6f9716383f52aa6d72cbaf482f9f)
(br 165
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 131
(br 95
(pk 6 28 0xa257baaf87a16957ab04fe310d9dc9e5102ddc6eba1d67df291310ccf81d226950d875f27772932c9b69f1c95c97df3e7cdde513b8c4d328a1d6f86c1fb44ddef37c95cbbfa1f55)
(pk 9 33 0x3cd8b7eb75f61396aead32e9adc19b307e7b039a3fe491e437d30ad65637716e0b7cabc2f8acb2322b662d9c247705b74deac14be9534c83d59965e6bf0be623f459f9197fd6b58dba91334b32bd44360ef8f6364f2b9cb3e5f9ea0bb7c55baf25cae1d28f2d0b28f54b22efcbb9420f49ecf64cfd0eb2c3607cf8fbc5d983aaf2cb2d5be65fabca3c995ac62bb05660b121b89ff2b33e716e5de663c60e59725d524f59b74ba6990b02d14adf4cb29355a21820f4cf543c6a20b5d01d3feccbb3e1b339cf387eeda4c62418bb44cb99c64249fde197613bf064b8ac135113f9c5d933e5dece5985fd86d6367cfb5bb7f8ce797d8b391f0ac0759843f90e9bc83691b7e679c99bda46b0af9d74282e74f38fd43ad23a67b20da58de24afdd18b286fc74c8310d3cb24bccb8d7fa30f3ef9832bf6fbc5907a5bedb9e89a596165567fb34b94f861e339c4b3ea37ee961f3930b7cdc970eb2c9f0a279149e0e299970add5eadd052c9a18748302bb9b7fa10e4c2bcb38d5c366703a17bc5b99c75c65709720bb1))
(pk 0 0 0x0)))))))))
(br 121
(br 122
(pk 8 22 0x1667995ce7697fdb338af853a0355a22f31fad62f93e6ade3c00df795bb15b2c9e17b0416ed1da0372b1db8f75f16b9ca7f37b05b6a20b15bafec7d01be4ca4bc1355a542ecf73e03817a3c449eb315ea4a963cde03f5a6a0be497f2a37b96c58272fd9ca1d27fc8175cbfcff182f2a8fa2f55b4378f3ecabe571492bacc1df905bb47685db63b45ee5ccea38be3e958db7d4aa4b49dbb8f3964caad26e3b5f6e3c105fd61daa8527a039e604ecf8c289f381b82dd05f240bd24995fe4a3d6d71caa3aa8bf3ef1e3e4f9a1e52b87d2ba4f2f1b5c176231ea29337b6d622b75b07ed73)
(br 102
(pk 8 28 0x1c67f739e584debdaab57c9edbb091da9f18b38f2c85d97f61fead94a26fc72ad2f31c67afa8bf6bc935595dc76203b0552b36bb9c270f9edd2c25f6dd86c97abd56b132858c7e72c9da0b0db5d82f90958995c6abbf1b9e6fff98ee0e677d613cf458ef6e576908d98ba19ef17647e27e6a1dbc6792ad3e12b98ed1f2acdd8e71858190b63d12c671e377b1c5e1f477c63607dc5dab12ff8c36e5c2f63a882dbc51c727f9c0bb2fec1305f7ab1a47ebf05e37bb78cfba265b397fce28f17d8e1babca77b4be5573e11eb78f)
(pk 9 29 0xe33a1f39e6f6227185b49b60ca48ad99688329d10dbb3f9975892f51c365650f10ae945ef9559aea52babc2f09125f35e5d3df182dda20b4d2cfe577682d47ede3c2b77328864f3fb17665927cdd4b6af8bcc7370baac038bc442fc61d288fa5417f9a49e7622c6ac17db58d4543f208df95def24db695299558dc3e4f058daa98e177cbbc9f13d779c4fbf43ebf16e97f1b8953622e8bcfbccb9ddbca63b6cfe651615621b3bdce7b7ffcc17c9716936f7687276a89ff6122fd578cd3f64f4bc1905c11fb63f27c85eaa6925ff7473ed823e7191a05bef59c6ac77f5d2bc782e0fab848ab5523f62b853f55e1f2bb9de7cabd3f40bced7bf3482705dc69932ff78cfb72b8d3ce31782ddade3ea47f6e6add781c13e30687caff3bfe16f67cb455671bb4534b60dbfede15c6e49cba4697773abe9291e1f558b97eb7f9313d73e417ae86dafde2eb8c2f6382a882e947d03bbfade3c0757d246e0d4d5d6ef7386c3ed705d89c6f93385d5ea2299f2aeef758411da4682ffd5154bad8eded3e67cb8cd5b378bc170e3e9a7addae8752bacb70b58fde1)))
(br 133
(pk 6 20 0x4907e762c442b2f7f553661731fbcca150644b5c363b5cb6cae798185720814ed19c26a7e4a2374b82497ab0da579f)
(br 135
(pk 5 16 0x15b89e584de7f49bf5cb8a54a0a576baac2e03)
(br 105
(pk 6 35 0x28816b767c2c7328f489bfef1ead6564b3e92f0fb08da0617096972deac2b60fafd972ac8605b902d5fe32fc4816fb570d9f627f1bb9471c52a5438fb825599f5dd6b1)
(br 131
(pk 9 28 0x196fa16197cbfe1b0ac0dbeac715f67d9842c9639af67077f685a1d7e8e6f957dff3ef4ae856c7293ed970a37e77c7b60da164b779dcb7b19cb6cfb6f12158b1dbc77f1f6e30d97444ae6d149bd9f0592cfe17ab0f86f5bb3e225d338a5973a128b77ab6387d14e4fac214fb7de125a44c430a945973e87c9f2e9c9fac70a93e1d32e7d392ed8963560a33bf9730db8c242f7a013fb25aad3a720619ec5f6171b78e162967ce467ab01ac65d2e61dc4bc71cdc651fb58ca3c4f4ad2e2f5b6deb18ce256e5cd8e5d7186ea9f6a277146dcec0a152787d66e351390b93e1d2e77a32ca0aad9ec63e59d524f874a4fb8a7d913edfd8e4b975da7da85632ec983bb12c40c52db1da977d3451586d67c43ff7e611d85945bc4b58ed86cef65c2b7f0af88fbc65165aea4c8b9f0f8a53a76aa95d560a2f)
(br 157
(pk 5 13 0x24df6e224f6385e15fdb5cbaeb21f8c360b)
(br 94
(pk 6 26 0x1d30272b5985eeddee739579a1839defa09f098fd9cb511e20387e690ac96fe3fc38153e33bd8ef7d37814f6272ff0887bf7f0db8e3ed9b432a3aacae2f)
(br 102
(pk 3 4 0x96193bb8c67fb)
(br 86
(pk 7 28 0x2fdd43d179a8ed7496137aadc60bc2876fa72e702fac367590c769a7ac2f33a4bed44fa3b5277412dec2731104e7cc10533b976588b3f5417889c86c15d7c40a6f0daab0db82f8174a2e3b42f931b276aad82172e6137a67de6b329)
(br 125
(pk 8 25 0x7c8a38fd3df2de1d3eb170e1210cec2735c32df8643ece1b399fceecf957c614c989e5deb050face135e33ed89ebf35dda5d61aa71e38a13edf97e32b73b9630a55e7df785f3edfbb5f4c149dd583bd6608f9ade395636cf958de29615e849fcbad755864730f86db6cfbac2cf91fa9e0b67c3aa139b6cfa7963b08b81f59c39add101f6cd6f74ba1b15c2c2ff6c2dde1b2ce394586f44985af17e14cd5a43af36e9d9a58f0d8082777eb1b9083f0dab58ee8665f6c14d6ebce86fa0a75b790f8166990db49f5fc2f99cacb321c43f30d9f4fedd690bb099d7aef49d582ea39f179ae12d822f67c36eb6dbed7a4f33f1)
(pk 8 31 0x163ef6ebcd6b548267b378876f7265b3d130648fe9e3381657f639374d9db8f5497315874a448322e793e88b0974975e93ec749b5c21bac458e72f3499ec0ecfa4f185563017eb4321b3435e857d3639a6d052603b9de66f0d9d9ece600e7310d7a158ec2ef2ea4ce4bf2344776b625e59bb0ca7c4bd50e78d3cc70fc378c87474dfc5b9cd5a1563f43acde60fc4b81fb7e38fa9f30859fd559c611842dbcce140a9f551bc644b3d9733fd790fc4af3092c5c09d670e5202676e20fce48d4b6c10e876735ab8ce3af877d629b3e1dc901f486c7d21876d97fca2bf6b6cb33b970cb047de31cc7fe2972bdb2b8bc2c8afed5e0a924f9744526bd2bb1c2f3e92ec2d7ab)))))))))))))))))),
(br 118
(br 149
(pk 9 38 0xde085eaa949da6a8478e3a60896556fdee652ff4b2e2846cb56d1c9326579bc96b51e74bf37db82372c69dd44bf020f4cb9d8cbaa99459dd794ef579c3872a7d27b9198c01d2724f63bfec68d8dfdd77f38469797e37bbcef69fb0b9c4ecfb1397e2a6534bb9477b2822504b9edd9275ec77ba8b9c0c9700dee22ba83d8700ea63199497e131fb394ef37784a556792f74b01a9dde4684a55b25dc9545ce7b765aa5a4cec7ef68976493b8a9d7eaf7658d27d6a596173803ee877fbe1bf28f3a7f1dab56ec73cc0d8fc8c97aa754366731c2573ab406e2677b4495c0302a908e9517f836aaf354bbcf3a279bc9bb7b2b87cbfa988c27d68516192b99cf6beb7515fcef25cfedd0db485f0847613b5b3381b1c19665e6319e4ce3b09c45ce038765ad4ff51e41557f4392f6b6cb1d9742a482e4cba47ef5499735b94125c254727c9058f42b6a999c06af60d7e7b0eb8b1dae02777b4ff37)
(br 129
(pk 8 33 0xc96eed1b25c5ecfa8fc5ec8d03abe5bd39faee0bf49fa04abf2174e8edad0bd17ab88cca4be4d140bf8b38e4eacf59ef93ba9c832cad4054727b7ddf84ada938bf846aa1b00b59e4bccef9015f85ccbe6eb00cb96ee35a505a63d5fab5d0cb2a9bbcee2f7580fb87c8eb498eee1b7eaa78bcc3b6eb4ab4322f779169cc7d735d3e0dbcddedf5767c83012cbac54871ef1d3abd036b4c7af21f0805a670badc9793e88097bba20f55fee4fadc3aeb54ad4ca150d85f119fc2f0b31c6ec2ded67c8325e1518e8b5c44023aa3ad49eeb3fc5a51f6c16fc6898e3accbb41e98f16974e3f271a3854c74f25deeeb799fcdc7b96b76b28b0ad135c56c1e84eaf25e371dbf2a399436f32b)
(br 159
(pk 9 31 0x762b2c7b03075df69855a2c418538bee4b9576cf72b3bc498e25dce594a9a5aafbbd4122217ef4d4061feeb8425282e4a8614f0a9e1fcd9f6eadc9e24c06cb4f4abd40ec7ef6bcc23afcb5108df02a274263c4b28611d6ea7c7aa557fe2156d82f9592f4e8257e7d4efb8f6a38556ae24fb9ced095547684aa380b9d6367855ea24641532caa32155be38b8f7c71598e7b120985a2784c2af3c1827e3bdabe21bd5ba91e0d6787c1f9a1bbd2671b50abcc572731f0fc94ffa5535c3b4496eb5a2b5f88ff93b1f8242ea833b62bc7538c67113867bba93bdadb0a88a9cee2bc718ebc6e81bf3c476156d8aefcc7eb5c25a855ce2f0b8aa22770bdc4e2433eb0e3fb92609af4b8eaf761f3c69fac6bdfac77f3a8e8774b25e4fd69a75b65b8213d896adf75f98faac22d7bd5e1f7fcbaa3994133d965ae73d3855ea0655f300e4125cb5a8e932b7dcf34b9ef5e3b452b0b5dff129cef2b25ed75eb6c3e13571f82547ebfb)
(br 164
(br 151
(pk 7 30 0x16a55b59984e6f3f9b2af86c432ada1dea155ab972eaf0b9b27934b5fabe13e382c6e81c36e55c7b3f6ae7dd6555af3836689b9eabdd5f6b9fd7e9367f88afba9bdc53a170ef9857d73cc6f484bc0f4ecd3846357b88f5b5bdd579a4175d13499ed1a131db63cd7a5c30f3f12bde9ba4826625)
(br 71
(pk 9 33 0x21db645b73a86dbaed482d75bb6c3be73b81d4e6e84b9c15b666a21235d041b03554210e7755852f32c05af5f18cc713824b557db9be74c29d158edbbbf04e553b0918d8f13e970f57b03855c897d74a8421b57c4f49dcb13e9055f0d9dfda3bdfbedd0405148d18c75e6395511f90fd1249909aa3779a2e38b90ed773bcc977cb88ddfc223d0246e3327c569aac622ffbf56e913a39e160e811baed32b1fa5f25d9e1b0e8555f21956d526db0042ddc02221f9546efe0542d6aba3b44a0efcbcdf6d721c62ea85c83a4d21bda71d6b9e4ba5f1b8cfd2ca63d7dc5ae936d8084af9482e7cf8f553ee81cc7d2c2f94be772e994792255b7b4ff3fa8e49933241c7ee779954dee72e9afc907cd47198db8af47383faa24c7ef36db9c08aa17f65167c360fd208cdf6319598e97f7)
(pk 9 30 0x1b231d57998f0413b13d6ec905fcc74b897753e920e1274250cc69dd19feb085d8fdf6e7aa0964caa76da66384a9eaf28e483a5ced728bf8c665373f76caa05e38ccacc7790ec0bd205e727033ddb9eab2cf212ad3279bc2bf6a85b64bc4279879c7799fe7773d78cd20b6c4e31ccd84eab4cc74f365e66f0d874469599d0f144f25c046628e901cf8c70b49a4113b09d436f90395fe6058e89ee433d7739b617c4b739fdbb0386c9e4bfe8dd33fb3384a7c0df57759e85927e7329e49395957ec33617522d086627349c88c82011d27920f98ae36bd09f71cd5111bc6dba6a709cae1532a292f8e25b1fa4c6ed2f367df6d7739fa049e553909c2ae734c512857b7330afdce77fe225c2ac2f904e9eb1a49e46eecd26ea3b2dc493b64f263fb72a8254f6e9ed9617339b2483eff21bedc9074b1e37abe483ef5e7e9d8ed483847f31ff17d875faf78709f45c50e154bedb32b5d209c72c25c70074b0f98ed4b825ebbf)))
(br 169
(pk 8 23 0x2cfd91682cca05956ddefb649913957970e4afb64fb977f8e5eeb255e23dbb9e66e6654c66a7a91b7ba56f715fdbe4c7974c975b95cff713b9c8dd6a3e550c617fd1c799fd2cff3f52f0646e17448b5e6d7eb1cbed260bf9842777c9c47c54ef79bf59f390856a155bf39f6f914466ab8df8767fa8ea10ba74fe4f92f328ddcb84eeb67bcdf25d0fafc0cf91ba24a085f09d5a8add8256e09f933d2a3a4c131682b6aec1abc724fb766509e20ec3955f26ed3e7cd1c975a849c6884efa63767b9cba06452b1c464434399751efdda05c9fad5f6e742d4b672aff98ecb4db2dd0dc7619f97e9e6bf0cbe5271d85d8f3480c42717deec8a1b3e6d6dc728b168fe25d625)
(br 90
(pk 0 0 0x0)
(br 174
(pk 9 29 0x798c71724e66035e82fe714f3af98e5645e227d4342d2fffe01bc98f6e73fc8feae714b92098e3eb71ff2cae41becf61b0ebf4f2128970333ce8fb8accb9d270fbcc199057b8412ed9e6fb7cc385624a26385b9ce56e769b2c35e5aced1271986dda7ceea2d15b8e39840c3b40ca3d158f05fec4ee92c9c98e2ef931ee7388ad0ed72eb756ff65bb64173196f168ed4f38a2eef1f847cc0bc821282d0b5ff57cf2a381cb4fe48b858fc7be2483e63bc0fec01fdf39861cd2c72b5bdf82e20fe5ba59738c68701a2d7993c4926e76bbe5c55cf31db86bea8aab2a58427f7433d8887dcef920e8920b93fcee39e74ac0c745855f5bd50f85a8e3e4ad27f65563f7ca4132847cdde03331c82d2e31c2ebcaf1b1fef4c757a1d6ef34be1389126a2bd79c9df2ae390d9ec25cb80d7eaf8b425afd8e5b8ff1f7)
(pk 8 30 0x3bd84feaf6e8861d097fcbb16a8e4f690f9dcb222a9bad52e71a495b4898c87cb25d05b9c9e6f56a6af52b7bcef9380b139f24109dd04d7d119f145bf48328ffdbea10daa6a957ccaeb3bb9cac3db915fc9f2970a1aacfabc28b7385f198c603483452fb74f2bd0da8e2f0e68514d0dd67731ceaa9875d6591794256516751c91e9986627ccc7482f545ac2f922d79aa6e73e68d50be670f7fa6612a3a4c17e0d5c0c998aa256e1787d846e3180e88243ef550dac129707c4ec192084d7816ef0fc5a4832f826f497c6f3d02c2f7e85fbf))))))))
(br 160
(br 149
(pk 6 26 0x4603fd3bb0bec4b2bacd1418ea84b4eb4c12f999e1cff14f57dca517548aacb7fdd0e1f1cab83693cfbc05aa01a0d6a02fb127ba5cf790412904b212d580b20d124137)
(br 161
(pk 6 14 0xf82db697cca1519afd26e71b687aa01894137ad727b65546322f15584a15199e4ad26699049052f4eeb)
(pk 9 38 0x24d3a4fce4b93ea14e8ac5336a2a4afc241fad4250eb5cf663bb43dc3b6c8307eb515849b43df18a4b918973180b4a57027bf785c57bd15cb2176125d6a9074877d2c754f67ccb3fd058c3e67b5992a5295f3c3aaf83f2457e76bb7dbb0e37894bd4bb063ded8ae660b67c5e094c189eb1b6a757dce129d656670aea5831b8ccc287024b94ec29f0b84986f48a9eef29f4f98a80bed4f602deabaaaa4252d4ac128ab2c2beb15d06db0ac8bef8e5abb2665ed2846249042beca7f9d68bda700e92946c02de175aaa46612097154b2c63639e62a334b90e4b91b7d9f2854a318484e63c161b04d0eaa96d3569b314eed29c8c156b2d3b3241f721c5efd14be7ce0fe7dd6332bc90474a57198dd4fde7bee818176e097bbf9d857eeb638e23ecb871b92e590323327fb95986c6f3599ecef905ae155a9066d923782f192ad2927a90cc0d8ec18dccfa5cc1bd867fa41ad4b2097ceb75482b1d55fa772b30d9855209b73c8abd36b092e31bda3701964137fd0e41aa596150b21de60b529ece7613cde94a2e36a5c2b7b92b6099ec2ec71f12f20d38cf03778cd3aaaad43b8892fc37c90b80d86a81a23b)))
(br 112
(br 202
(br 174
(pk 6 20 0x192b3dff118ad8fdce45db7e92f1b6946b76466a29efd5988c5610827c6ad6d235865beb213186d76ab8743355f70251989fec12aab2fe527)
(br 151
(pk 7 34 0xf704ebf8a45aa248fe0c13659fcda9d3799feb4437d10b6b9ca5446df6957dd91ed967f528862305b71eddb5cecd949cf6b58688b3d44e1dabb8acc2be79215abb2db05a4111b5d2f99452d9e657be990e8fdaa1335f56c27e90435ffc4c1d86be81a92de27e575ab8bd654aa553bd265b68482df573e116687ce033575d9fafe34634dfae956f80c761f67ceed225)
(pk 9 28 0x7e81f3920d1119c5c9661613d956fbd5d913a255552e34b310a4e1935c0b3b4eeb3765b4d92b87c96d15666da20dffcb572120308748ee2979d45ff764d96f8495c3e729e76554043e728a0d3d974216788adb7fa41bc36f00b510901aafb749cf7e10817d90fb3cc6919fc4fc3cf9a4937e3a692b9fc3ea20b1bc066d498cd7eaf88c0b9c2164ac3fb09d61a4b79411d30349957d992fc04eca3cd92fdf411ce8758fcb8f198ed86f201139471aec99cae19f933f8307c28ea0abe6c9f425831d32d33b0cfc921236b9b5fa8a0b13e884a1b691cbe4aa25ae34c6648344239667a212d749a4b6d20971e231b9dcf64f7c9d9faa2271dda5824ee16af9546fcb0ddf8f96f7d2414567dae1286cfebfd2659fdaea251c4b6e34939b5255c7a6c6a4d9925d32af84a04ae5aea227d5c6b7c064823792e38236f0fb25512bacc3679691ca8b9caef91ac2790423027c8b31246f50de0c7ffd8240cb7b64f21f27eb30644e376195d834eabe673f8580adf7e64a795f80be86ce9330f320bda7fb972eb3c15d2c0416d2125703f7)))
(br 166
(pk 7 30 0x3e492de2ae9739ce3fbce3faa6745619fc5e3327b1c6feef95a964e3208ae4d128e5924543a129d6f569027baaef897dec247b1f1de941f153f965ce8ad72330c533db1c256f85b57db4365ae9c570bfb21de4b3cf6093791bdc16179ceae2bca8129e1d1bc4e129dc12fe85e4856b0b66d3ab90113dfa3636d3890d7c129b2c4caa162b7cb5d20abe121b01d38d)
(br 214
(br 126
(pk 4 8 0x7580b7d9285e729abec8d)
(pk 9 35 0xf97bb4964110db7bb925df1a29807e596c30512d20b1c635dde646135c6a7bc847ee1186b775565c663b7b2a8659e2113b8bc24b7bb80a41c952d82f1edfa22d2b719941c696e04cedf7ceb8c6bb9a40a7e1db8dff8b1fc9f246ff99dfadf0d85e3e0448cb2178c60bd1ab5bf5eac943602ff9f3a788cc9fb902b0213a417ff493cbac95b623fb046c36f7bb250d8085efa2fc4a72259759e156382a4106f2507cbf09d20e592158ca5cf396bb253abd5fa4607c1a46b59479d48d7a86da66a597fc23fb0bc0c12a100c963b0c7f89d6e11fd86c03928d67daf8f23f817db1d5424e43e76198042fbfeb0ff9272b74abd404c6fe807487c49fd771dcaa059e05fe646727ee4a6be398d24fed4334cd6168218af58c77711b5d6e17b3cfdeb390687c63856491aeb7119f98058d1b1d5418a2496a97cc78d0693fb2131bff6f8c772c5809fc44f24ef17fca3dc327423eec6afd6e03642d775bb3f23df48cfeceb671f2b217a86c8d61bf42f765f6c95bdf55f18e46334533bd554eb4931c8adcee95c6afd5f0cc083646abffa75fd8333b5ff33aa84ab563fca417db3f48d36fd92a8bcec6409c0c24458cc56727cfd8473ab1ac945328fa7))
(br 151
(pk 7 34 0x3083feac93b6ed6aeb2355f7395c458a672f309f1a1287e6a033689a9132abe2988d2661f33b87de999efe1b4f3e7d930bcdaeb50a9b5a2f4b7dd40cb2daeaf8353a129e71afa01b35c69e5eeafbb229b3d3eb07eac34518cdeb3)
(br 82
(pk 8 28 0x13fcfac440692575f9da22ca3de73bb7dae1f1b0178d0ab5cee1f554a80d97169d8c088c73d931a766860540fddadf1b3ba6a720987dae93a49042500b2e3b91b880603963bffc07aedec87fcb69c775fc8250891fd8f69ab7d256411624f3f9bfe72634f790404ed75f1326375dd925f7739c2dbe1f1b1efec46908cb713231dc85a94aec1afc45935e70a9cf2473d65a93c1fbc7ad3ae596f8dbec4671ec87ceffa0dabf483ce1297e76366be38a64f7d88f2551)
(br 208
(br 126
(pk 1 0 0xf7)
(br 70
(pk 6 19 0x9e29ca7fdcb13e540bee3b53fa5a2b5167a69a8a6286cb0858fe61f3c9b63b12d7e6d5ab5c2ac764a7f19c20ec6faca764a06f5)
(pk 9 36 0x7e28eea72b87d445133d32efe848da05ee06dcb828c9adb8f084fe57f712d96539e9db91adb06715e40a741a2c6a8f2414f209909cc76d171e79938ed2d61b7fc68726adf98d6588ceec76a2c5339513c96e1daa0a6a22c3e6b6e3c50d2709da8b14d2105826d5b04783607840df39da2988c162ae4a1b013d305d39debe4d57ff63dc6c042ac757c532b80c16fbdf3478649a86ff4210891935fb6f87daf2a1171b87ac07a953b49789f2520997091a6d0b64d7ace7758d8f2939b6be9d248848ae82d45bacfef7550848d57c2da748a794e86c11e6d0317eeb483853a53f322bf7d45fc55cc1b06dae77925bab9354f09cda2a86e483693fe826738b613afc3e02b98fd31a361f92237642d95e2896c27369e987c161501fd75fa9d9ff9cf5f15ff5fb6f80cec0dabe49fcd4e1087ff351e35e5688affb81c26179819844e06f0f5b7deba2c78f684f302c095c25dadff04d6a1522c9241dbc2616d1ef16740978819e77e0ce29d819c502ffa9de988ab77bbcad84b64ae035f9b54eb981324fbf304a45f3613b55f02271570a2bf81e82c7639f32e66d32b2fb2094ed7582dee0d538de9)))
(pk 9 30 0x1f618e9d243bc95f95d9e5524c9ed36ada8425658644f7e46131a84bf11f4924469d6c84f51a28f4eef57a615678095c908a267be17e89e84714d6ef230d393f6b84a7957c05eacf3bbfe9d0914c2af9d160189cddae66d08fb21542863bf49e13dbec241f02af8a6792e61ae41095eb9296661fd092b8ccfe034d5d903e2395d6a9a9dd66cf49d27665ef737d6ae5d4a797995c0fdc89615113687caaed3de41c20fe15879d20805da72062dd20b7ced0b6b5bfe77492bacc3ffa0cf39d819f13f9ed7e3b52adc24221552b6b080c3e074892d7c6acc1f87cf672f764a73e1694f1c94c15096666cacd4a121f3b95c06163601db95abd55f14da3daffa6d1bb8e35ee3657690fa488c047fc9f23b033b84e0de4a39f351c70eccc1912cf7b92fe38516104b222e5cd92783d12c7f318acc6dfb487c6c4309d277d84aa20b11f582716a7290490bfe593b42ad16570fefb9d1586f54f4b6eb7ebed45e783)))))))
(br 166
(br 152
(pk 7 40 0xbd4ac527a8eb4d6a1b3d9959e1d6583f33b5cae593971d215d284a095ee2bdb2dc285ed50b2c87d4e255f29fbdf2378b8f7af5ebc9b7d93b3d60fc924a86b45ec957ddef95a61d6d9e42ebf39021ceeb486cb29212a899816062895c82578269dd9014b9c5ef83)
(br 164
(pk 8 28 0x2b0d90baddbc4a29f4d7393aadc6c5b890899fcae391b3ba94a6a115d4713d2b75295ceeec93d2704edad57e151b4dc632beadc5ed961b2244e513f9ee48cc7bf38117e9ef558c8310d2f83f51ceecf14d8e233d9ca9466122519784aaa0792af14ce27f7ba95bb492b8484e0ad701d237be856f21dedd4e07230d9dd737a6daa945eeaf5b8a6a5bd095a4669d178aee20269135f7c87204def388d3ade1728c5049dded96020b2f6a96f5f1b8276c13f25ebc8abb78e3317afde705b1c367d57d154e021d2bc339d45c5d93fda4ee9336b6c6e020b0ba74564999b1c4657893aa4e97)
(pk 9 38 0x154138ae92508198ff0cf3ee0c8bf3955ecaa1fa74256a59154642c7be2097257e38dd2096e6614107dab616c95b2cfee78e99fe5630c4e0c1bc7ff40d10025617a41a233150e88c1f197c715a959608d2e244b810b9637a9ece4090a93f7145bcaf0c2b56bc99cc3aa118492e06619bb4a410940333f91ce2b3905b1d208d33e8e98c745a52757c530b92e236d03e259ecce1785da68aab065705c63f1907cad20b06173b9b27b61aac439272510af3f1c17a413905ad61f99eae1b01f70196f437a4826b56a4e173286c06480567dc4349aad5e676380cf6c307e720b5a91a6d0aeed470ad7a72b5018548d36a4c6fc40b330e84a238a0ac1b257a4149ee215f3c539fbc6b7fcf612c33740d273e8574a09de4122e453302d8602970de41a2dfa712ec32baa8cd5ea15ea9cda8bb661bdd6b27d255f65808dc36ab0551d8ee272db3d95c2f1992fd9)))
(br 122
(pk 0 0 0x0)
(br 178
(br 82
(pk 8 23 0x4a88ffc70a8d349dbe6739cf323510a7b0270dd67b49fe4ae5ef65168b575895fbcc57f65e88e9403b1c8dcea392857a4af75afdb67f60d158592a2d497cb0c09f68b4167682a415faa84e9261d5be40c551293b06a2cb63b4b250552b0bb3c4a2eb36c8c5e28e78140be635aaabc041bc942fcec715f44acae90467d2945ec3aec858ec8b87d20c5a68b27bad5efd3934b05918ad5e289bf5565281919c99da3c1f947c305a2d513d95fec45179c8c4c3662f99a0b0c74d7a52b2509a1231eb45169fe1b7b42ca3d905490705d92a2d4915b060ddf229164ebd2b874d422e1d39212df02e2d08f25ad2fc45540b4a2b49d5aecfc95649c2e67886ab6c57c9db75a64ba4d162302032aa41cf4ddb1d45928ce1f7)
(pk 9 31 0x5fa4c6b25ea20b3385d5e3b0c9da904f7ab33dec17ec93ec70fa7451f7c19ef4e5a60a59199c99e9e8b54457c194b7e3e79ced9219f649f53b1c2faa55e2cbc26d9b9832b5e96602bb53c19fd02d5690943e8b4f70b7d986f35a6e2463b55c331d93bb3c47dd2586596bb893e0a5fbb49259f32fd3d20d134da986904255987dce2a38bce8e388cb18b1b65a7dcafb32c69e555783f6b82c2a9043e46a9d74caac79a68ad58633fb2b0aa051a27e467b1980d8e798b8e99e03c9178dd958e72bc351cc3230f8cd961b0958e03d67d82dc465c8c3e7b2881569ee03fa11e10acdcf31d659845e7df5e0cfb0cdee040e1d00b5dfa2e5059eb33ddf716bcd6a92e72784fdd918070cf30169bf638560149f3eb1f647830cfb2798cc5fb714e760cab172509))
(pk 9 33 0xda9244b6b82d522b7ec73b23379f58938d696655e770f9b54e097cd8314dd4c69427766f72b2b9ec8b46b7b81cf66f02dfcd2dad16b3bd02fcc96b7e71cf53aad3659635b1cd316bac661fc16f46826f843955c6bccaeaf7398516998c266046339f07b600a762d00b0c50940601c18762434b2bace2d764ee7685f242ba71df48574abd618178a986e464cc63694829d4536aad4e795563f36c2c6e11f72b839fd6933027695e255f8637f71016e49095dd6330a9fd667503b0d5f53a4b5c48b4c17a4c2e4f2afa4bad4eb3bd1db4b8d248b30f9740f6a1549552be285e35a94ecaf6d53aa4937aad60c062aed95deea51bb7c3ead60f0f3db87f36d5f09b55a37364661d1dabd8ea14e866f72b0df8d79af70cc7a7019ee2baf84a1dd2877836ebe892e2eca4c6ef36180de9e4da1229956e206cb30b917b243a7901b2ce58629d53df7424b0c50e9e4da3781b0d8fcff12d56f6fcd939cec03a49e591160d8e907251b))))))),
(pk 8 40 0x1f4f04f1ff7115ab067334a54b473f2afa4aaf1b2089052d1f296afb5b5f865cee35d295061455362d5ff7279b4dc834e92ee339a71af2085036a5906b42950e33112e9764bc824fabe673920db75305a30df9426cb64149572410e6411b0099bc829afd48999ce5be4f1f2410b7395807b88ad343617e411f73969d173b1c3a6e727f5185f6b6bf4d3c9948aad5f20d0e67057282e6c374ba10be5ea6f60d7f45aec6c829351b94906949e92730560a0b57c830db5ccf20d515c8d7a1285e7b67849ddd602ecac58631),
(br 160
(br 115
(pk 7 31 0x2c714bb3c9fc4ebf0b69a8a6db3f7bc76d6de6969bca74bd12aa8d661f723fa2aaa8e104f26f1daac3e9e3fbb4fb0b24f1925b7ae1b9bdb61e1b8536e68f7db6707c6ead697981f558aa3f7c50e3cf6c8c0376d6697dc56e8771b5feebe6d88d061b)
(br 118
(pk 8 24 0xb4f08caf7f332d63ef31754659b8a846a767a7846de09f47dc3a32f7eb837f33b32c5b29d2e79d7cf2419351f26e929cfff6396ab1c9e87051106bdc6e9ace17672bdb933ea467fb10c1f7f32b6c22460eb4ca8bb39119fd7ed6cd7fb4ad68ad393b69c76dfad59e7f1134d4a1c6e1f9a7bbc9de2344d733b6c3ed27e852797605cf4dbece4328c9109edb722233fdf29ae37658cff77fe6393788cff3df6f8f251166b2d8e13d3aa4d92350e9d5bbfe4fcf2afb8f25739bc9b6dfd8577c9a30d396bef37829e1f30f8157679f2e4affb9c169b1b0e57b1e74e4637256da40b5f58c72ce72fd8c2cf2a7f845ef94f527beb94e3637f18fe1f9282322d7cf3259bab)
(br 122
(pk 0 0 0x0)
(br 161
(pk 3 3 0x59759679)
(br 119
(pk 5 19 0x8f2517f1527cb09cbb089bab592a1d37dd6677bd9cbccdb44673b55)
(br 97
(pk 6 28 0x9f4e92dd690b98f5085463368ecde728aa3b5d97929fe6555529da13e979c16a33250a33)
(pk 9 32 0x327b197ce9ca7938f79e56f387cb1d7c3667f19899c2504ad3a63eb3de4cf176e811d34f2cf413a21f0d8a6dd49b330b2c321f6ea4e9567a4a47aaa5d8e99ba84cb0373fa69e68cc2443ead0d2ec373cbd9277688ba796b6377b4fee351d9b3c3714c3a4db0f987cdced250436a16f3093d35cfbe13c32b7a8345a5be3a66b6361f36f9c6f0e4d26d153b9f728d0e939fc36ad55729767bf11b8ecda7b85454f80f1facbe6b3f756a9cbb10fe643f1918a7f70fc6d723bc1fa9d67eebf6e9b4768a1fa263cff01fee2ef5b36a2851470bcdfccb0fe234f62cbad714c2eef30b78a70da227f9996cbb7651cf5ba14cff141987f75a97746454386c632ec1e34b57d54f65dc2f320ce5c663cda3b3707dad378361a3937f9fb8dfcb8292f1be8483368ec9fdbc94e30350e0f01829b47659ee85b779be89fc830b08cb332cfa0f49f0a1c927b2374300f3c6143a79fc4613dad9a61c70475d9ce14939453dbae5d8b6782977547f6ec2fdc1f55539442d5a5dad4ff31e2364a1f893867dd5aaa6edb36d29ee05c5f79afddeb357c4fa714fee8a467baecb3e531e7f90e1476d6f2521cffce0b21dc8fe6e33ab)))))))
(pk 8 25 0x7dacdde9b7b88665117383f13d66ef01a75ee0fcef11e89866e517fa69ee323fde4752932c8c2ed5ea70c9e583b77b945f6a38a50e658c977142725d34ac870db0afc1e43cd987dd4e1725d5e8b2721c22736f268893cea4bd3ab377a9446f73dab8a20a9b0d9fe6f11c3b7d4b541bad2befe63465f731ce627919b6fe1929c0e9b634b59ecdc37fb29c8ca7398ad36886e0d1cd9cf74db8d8d1b8e6831f7ba14b90eb7c45b8dae232429b549a231ccd336ae0dc9fbec7fdb32d12bf78720f9a7be7b1aef1b8d807f715a692e7f1cc761b57d36f32d)),
(br 118
(br 127
(br 149
(br 178
(pk 9 27 0x1c8e20f9e1500ded5f69608ce3b8f734191d6bdf8a5b4302833639e33c4b8f4c1d20380ea08353c9d774d31eafb3d626703b9446e37e6c97f5a0f57f41a701a750eb05a4ff01d3852e4a1867a329a1d42d4382abc529a8a1bd5bee4ec50b7dca22750ab49fee55f609ed1a3d94b67a7e49b5b5f9dd8e60c57b48d35bcb11b531be1c14a39cae41d5e03f158c7b31305533baa29c24170472391d91cd7ab1d9e658b44f54d5f068598b4cbaab44dbab58c4ef82d758afd6b9789f2a02c5a31e525fce815f4327f9c80b3a2104bd8f75e27db8435b96748a86140cd29f9d4de0401f10a4c1e21271e1db39c454ab699477d09ea3948ed361227b38c7e99b8f37c8d2da2d3a93f57d6ea70b9a4a53a5d047875a60f2a9824452df53a2d09b503c255a9b7b0382ec1030a6bcc11db3c06113109d56bf6932a78c1aab5a85360fe5cb088d27671e4f5fb955a7d19fe984b90ac48bd0d0f343100c3c526960f100dec8b654c11480b4d77aa961883ed33d445a66c0f67115573d018061e6732ac66a1c5ffb)
(pk 9 32 0x4be76cb43afcf675afadc062909ddc7fcab169e9e09766e89c133765b2479d814d5c17b3f47c7527eb5b1d1684edddf1baaa755af066a33cd16e1bc116d97b3dcad4dd3a9bb6327eb5b3c730a83f67721f23454c64abff2eadccfa708cd450eb749bbeee3b95372246085311bc8d4f24c60d5720ab51dea4a9cd096793d763bbd996ca282e54d3db3c319102d8ec23a843aee15fa5962c637e450e95b4e10dbc73ff32afca9cf3d8d8e4b577278883f0a5ef5d5fa4219d4133d84f757e9105dff8b4aa3acbf1a26bb834e514521514c2917b10aa443e9ab54d5aeafd383f623b679bc8cc6aa63b0fafcca8b56aa957c5367a688ca8177fd557e3b57c1fad552c1690fb5f77d40b81217b708c3c14e5672ed63baa71a6e55f69072a653ee843d223f604e2f88d28e2e138e6cbd2a635b2ff5e8bb3b2bcea7ecbe954383dec4fd5f2fcee776a57d8f34fd8750b87eb5955ec3ba954d6a521a5875a94a87c735090c3a728a4f13dec29c6e95a92deeb7954a8b65e16d2adf1bc6e2d1a6beaf143450b69d0861acbc1da954309cd942d2d62e91ed16b515f290fef876290199dbebf0bd4c7eafd552a93a299748765b2d645ea4f1168b6681))
(br 121
(pk 9 31 0x562037393ce5bb3e552bf6c9f62f8647d5d9145c1a57ae823c4ea218471c7be98ec03a73e842bf0c9761743e7957970065db2c3ef6d754d62cf14ded0bd6b176c693c533ba2d77fdb1e7ca2d078178d6f3fca71f354364f6ecfa0d45acf5df29f629ddf9704ca0ef94280203e35514ef772e9c489bf8217aa60b27ac6d57eab38889649eb16781ce6d6873054145a170e583541fafc4b32b2c2f455aaa6a72785df68b563ca71932d41f89617ac553059cb5d7e9372be49f1932f1a0f052333d96b16b8edde02231bce8020bf782d5353b9d52c13d86da55e060a2bf3a0bc6a2d713389047e58fd9e0e91b3d3ab7d5265fdb94a7b13e476bf69635be220e63c0911bd5f207297f6229d51d26dd96596373fc157eb557f786c5dc5a38f7a9dcad27f8262182a4ccab57fd520fc1ac6a4edd86f05530be6c09316bb5ab040e0f4bd96937da9dae4529be49f1b877363e4083f7673)
(br 157
(pk 7 23 0x4099def7abec86a736669d40b07135140fdea994935a586eca57c98779d892301cc60a58f345cff26bbcca5d2c93dea72dd1185f941183b78039b086a97abbb9cca7f9ca9c0572e79c9754e0edd9bd7e1dacadc52d71bfc8e59b7c8a91403f9cb)
(br 160
(pk 5 17 0xdf25f02fbd2729526fbc9bcb05019b63bda299b2a73d93e6f55116b8d954552623)
(pk 9 36 0x8c21f1691fa267e8b65ab2805a97c9b2a070ab74c5e7f1ef04ccf9d0e39eb4c1ee860b1b857bcdf960cbcf4d03122e0ea246ee5ef609761554bd5dc72cde91c4467703b48543ec7e8b41641b9569f7d504a79def6169e2c833a8acf6ddefe718257cdf79a5916d57288c9ef9a70cf48c9b9e719b5680c0e5aeeb942e9d5a67b20c9fde441f852ba09c138e9ab42eb720dcaab09efdd85acc5f2d39bd9e94e6e4f1152f710972f34e22f89e57def918d9fec0bb4bba6ac733e9f1a5394f552acb3d826a903b769ab49a5b74ee5aba83f67be447ae27c986c030f9b54f807545d9da2a4e7ca9c066f54dbbbda4c6dac8ad24ddacde24f1ec62d2f71679e628c6d7115482927b9754b756fbb37e909e6e77f1a702ff1696ef9084569fc8dde23b3e6a43bd2ab5acde9b27fb0dc9eab62d9ea3ab4298a03399f27f8e6a38bb8b4ce9a4f9326a7554de1be951e93c063985029357e763dbfcbf8b446b797e52378b87b4f232bd76b71205f09c7e031da4cfa3704bfc161c09f2719a03694e9bf8fcef120993049ccba4f73bfe0b00e342ea70382e029a8a46cb08f0423e504b05f2cec70ab5dc935de2f)))))
(br 151
(br 129
(br 178
(pk 6 22 0x38ab4ae8720ed602e55f26ec5ae7754dbb664a6d2c9e7a638f10d5adda1dc975a3d5f3288ac5537b22e12aa1c153f0341c162b)
(br 160
(pk 6 18 0xcbdddcaebb93d8b0a5ec47493f3cad60dd495a69755ac9f93f7d6a4be16054dd734ffce55da1c1b95)
(pk 9 31 0x6783456137526da58d2c2f4833bb0a4cb0e5aed32ecf650f134da8eed7329ed2665f194b594a1f7cd273ea699a4fc3abf4aeb58a67d6642b7c11c56bd6ec0bc426173d8138714a47bd41b5f309161dc3ae7826ad190593d2f955ef49c7d5522b74eb9a5bc659a2345cbb1de358b74e2720436939067978ca9771cba9079ee2696dd62c28e4a4773953255d7389dce5ec21858e2e43aafaa5ea1385cf6df15ffc651161d3ab75bb7fcf6b72b794537a0daec9b3dc3e09344bb7dae937b43601627350e2b3fcd75d62dff3d9a5e937f946793f026964bd8b49b5d0b4f2ff9edcbd4530ab75632a1eceac76269aaf2ad7c9e0b2e9c5346c832d6f4e3ae6782959ae4593594bb229caf4cc86a749d7b5e483291dd370f1b75620e225e9182195668506dc8e47407dd00a0c1a4f3d8e41be55084ec2bb01046cf6e4720416324ab949e1567b1da59848b3748c02ca02818738cac0e9bc99d264181d26655ff4d4a40deeb082b134da8e714b93c4ea5c345da0dcb911cabe2b01bd30a686d820fdc61503ad49e050b63836ae8772888adedd38d)))
(pk 8 33 0x63688c68ccdbd42b332cad5ce1f0cd5c1bc24def81a1c7c5ef229a78ca41deeb0aec62e8bd8f29f137a5dcb5918574d850ef8a5c3671a8f698412e95ecefa677498131bce010b93eaaff54c0df3834cb820d9dc8823ce0e013302be89786c9a875ff61014bfc5827181c65a4533b8cdc99e05c23be9bd0bb0db902cd457e22b99837c6af8a6c2d24f6faa67b2ef284511329ef1b6ae51d52aae17076749affc1aa9aa5bedd6915c1cba771f01a02ae46119cf7915e4c45785f39573bbbc9d0a2360b1c52a206d1a561e0d965eadf5788b9a0699c04debf04c1f92e29af5ff67a1199ca3363b25c137fd9e80cd6eaa49d01738d87c772780958f64d0b86aa41367a1d3bbfe1520dba1f2b8a6af86fd4636201d7))
(br 157
(br 149
(br 174
(pk 8 30 0x14b5a83ad60f74349d15ae579a638d9ec44ea053fdce63d50c3e1b5781807360eb9f945ae1685f3c03050f83c16f953fbce515c0df613ba15f77f4af85ca4030489d5f14abd5303837fe63a284cff9edf6af0398875038b98c9b3959c9bd914b88bb3707ba581e03766b56e0d988625d810287d8e9f847283fcfba0c850b6af5686d9ea9d497e0ac27133e6d42ab2fcc41f34ccb0232e1ee726cdc0c17052902827b2e59a97)
(pk 8 35 0x1d316c4c141e97444ce4fc23170d1dfe9add4807d3228610ad5143e772884c2898eee914a600a2688261ddd5db081e85c6e41d7ce772fd8382983aa4eead5aa8eb83afd43829fa7629235ff6167a754d55f7d92f2a1df742db32c18ed9e576125daecf535568755f3d87d2a9e03cd0139461229a79e722811cfcade0f2be25d92be0754e8473f280869ca570388a2ee8e59a955a87d6e31a2b3d50c8d2ecea153d81c45ae723a0145af14c6c07cd28ad5ba7514abe7762c46cf2c890a80b3a368a03a0c4b60e3a0ea7e572b407840905ba207967b01b34f6bf5a83cae1b6157ea6039444854aec28a1b57c3a7b4f01e9ff65593d5f07811bd3a231f02bb2fb610a9ec3e6557888a4cecb2b826be6e54c0e09a27b016595d6b397ee6cfb0131ef))
(br 161
(pk 7 25 0x53b96284b8bbdec25843e17714abd46ea277b940f34ef4a8100b280e4403a9865c0c03e5f965cd805bc0252539582516fc8aa9b729dae9abd0149a542e65055fb44ba01221bcd9edad3782f85150e4d37b0a280b2dfa5215b9556930ba8404ba8a87bf32fd90a41e957ab5d9e4bc1fa699444ba258540ee54f)
(br 170
(pk 8 24 0x568062867437d08189e871e69a1ca3fbc0781db9df5e3d42abc472dcac9d5d897104832c48505ba21aaf2684c533a65176564844597b88133ea4c595d9c0f941ee23700c2803ef2300ebcd6dc71c9b0e2b12650487406f7cd33995535a7784997cb1ecad1d33912b535746e8340dde01abb2dea04ad578095dcabb9b26c6789def0191892efe9215488afd5a1761aa90204d363a4ed3b5e6a15e4c2bf7d681ace7715afc6e2b9893a052f1342b1d4237316a71523b7e6278e1dabfbc3b63d098e2e0a9b8506bd4e17638ed76240abfcb18e16b4508171cbb6273a790d13f6702e102afe1fb20a7bc06051b8a47542b771bd)
(br 192
(pk 6 20 0xad25b9a7bad0d6165adc830f854bffd0d4d5ac45bfe4d29b2f04d2a0e0fca2bb54874ba4d4db133b8643ab502af9de36cf)
(br 122
(pk 6 20 0x3e7b519a0f3293d7eec8c456418af0a1f26cdaacde3b29e745625350a8039b23585d40d1baa5d9dd06f355d960295)
(br 226
(pk 5 17 0x120d3d94e441f9643eff81a02dd750193f378f676cbc0dcf4ec84d5295)
(pk 9 30 0x29c7054389693711b83c56d1e4ffbdff6e82a02a7b88397aa09c574c234695b86fcbf6964b7364df3803cd8693f27826539181807d0c07711b80cdec271dd079a5ba1b9edca75f987b2ad11aec6ecd98e277e84765e6f34b7435fd48a9dd39c4bb2c2bd0fcb5e7ac1805ada73c83c45a85ce1387c243acbc523f66c6e56f6493f386f6e36426bc22f62931dd9bd29c0617148ff780d0700e241e223714b3e9cefe73cb967417099ce0b94ffe54c49e6c6ddc7641dbc539bd97896ab2ed2646f29d90a7253d4c130e85cbf293d8139b1bde43e373bc50c3536ad88b49d6e375fd3b9c273caf4243a6f34b1488d489d9b06826ff8a6a976553cf4671bc91e5aca60d68fbdec8b712dce269c1e60ccf362c8367445bdc27b3c87c137fd534668148488dce1b0fdacde0b87c624fe2854232d7141e9be55b8759fde510713d5d5f54c9bdd95027452243ee36b9a9b57b080ceeb727fde5d921549bc1353856eaa99dfba04020b615f16c3ee2ef531b9c40b479c9bd5e8a220f8439b26f9451b5f6444e5edef3c8430b87dd954bfe7762cf222721d079a4d00cdab82c1642a1f3b93fbc9f976b7127b017fc3a3157d53233b)))))))
(br 160
(br 159
(pk 6 29 0x1ca680318d54bb09cbfaefa726dad3c9a15c5ae652e98fc89373c02abd39eed4663bcd9ca12ef1515a179a7b2b52fd9054ec560b71a55be6f01)
(br 149
(br 167
(pk 7 24 0x462fd3b8506aa4ba43d21567821e9b50eed70a1569627cbed1e76668629f8cb0aab18b47bf585bb4993f1f02d84bef4b0a694b3700534fa796ed6e17499658e4360dfa97d843cd24509abe590a9ecd7c2091f2960de79432a4fdd48a3b09d8b0242b7abe3714c4bfa45362e692ec25d7f897c2a549e0fc2eb4c2ac2e461d336b588b)
(pk 9 29 0x3974af4b272ffc77b534d7cf6691203328005bcba4caee52d837e83f5ab3c9f2b889ca79de1f9a0213fd29a4d0222c53117fc29372f2f5defd14d5f0100cdca9dfae0105310ebca72cd5aa2bbda3c44aecbc6cef393bdecafaba6bec1325dffb58144ad685f9417220fc9bff3fe2a790747c06bf5bb5c9f99415129b0dabeb50d00afceac72b976cf08e4fe742889ec65fb27816f4f292fffc4581395009496bae6bbda7b0f842972fc2e955a93c3446ad52a6cadcf20f0b64b9bc533505b85a3b8e8a75207ca432d74d391166922b5bfe29ef82e1edc93d0eb51b80b5f0955d9ff92e0d8a64f0376bb56f957fe146705610f0284dad0a97a913d967f97e042763b88ddd96ba1cf2b703c5ebe2ed84c2154b1767f9842989340518e1d26c97e2726a9618c526f64f2875b85f321118aa73c49e125dc856a25c295fd767808dca42742e93656e2989e7572240358bb59548cd5bb4b5c0a624fefa7))
(pk 9 41 0x16a14828520aee4b9e56e148b92fcd022514c7a72e93eef6b9cacf5f9655f9b6b075dd6e4fc135397627ffc9b524ddf0b9de5227bd93409de296537804fd15f89373dff0a3726d53de915d4ee53f74906dd9767bb5008a4cb2a3954896aac749a7c02b7cb389949ece4be1605714beb727a6976efd734b8ad56b54b7d6e6563b5cbb69614cde4bb2f05a548b009fe7233c29c90c2e0b948dd8e5d9edd7b2097ddc10815fa8f35ce952769c29064fb3dde37659a5d4f60b9b3b27fc6c9e55f7b5c8934cca72556a4f27c16672ebf54fa5de22d70f0190b0856abd3ba4c4b77b5c6ef6b0ab74adc9e1f338cf345afb244e59b018abca1e45333bc76e29ae576449a5cae222ffa6804255326c26734879a7dab701b7fd86bb76fb19066aa4c6e4f5bf1976ff89f08a7ff641faad9614c983c0bc74abe1d9bf1adc4bccd6ab5814d92e22a7779580be7d5093e3b07a6d4717ba7766eebe04534993697717642843f685ce5fb77846dc0d7b538d21433e55d9fe623ecca722456e315)))
(br 169
(br 129
(br 116
(pk 8 27 0x16b5a85b3489f29e3254538d08fa93f00b634a4bae5c9fe9096bad5523a119a0a5d58f13f2d845a77454d795d36be35ebdc7f61dc62ab1584ad4449f6e8db5c8b362d4527989a7dc6d6d6e41a1c4fb928f63749a66a82d374e5354afa9b2104e2f21b89c292b2dd1a85a073e3d2b58890685a72b57aad3c2a9a20ebc6b543aad6b3113d721279e55a618aa23642fba22d171d2d6e455c2534e0ec3b898d348f15e1dc6ad6121ca7e4a723)
(br 81
(pk 9 32 0x521aeddf1ae88d1685f5a88bee3213db88f69eb582ec2f9a738df2fb38bcabbbc79b71e4366f77be61c244fc68f29b63f0be7b71099a63689360a6b88614ff5aab5969334fcda6619b0a62de36ecf61a70be6d356b76b545a935777869e30b440a3b7d86d16995f4cf6b556b2d4e24d3ad9ae93116ed967fb1a1745a62438fb474f04db93649ca547093dcd0a456f2ab142159c7b3ca6d3e6156864dec6b2dba870286a8514d0cf2c7e45a3956d6eaa6ea7f8869c7ea3d4d7882cba1ffc755bb10dad969b3a8eab1a5959c6a28b45714e2a97cb649b570905d6fba3128e9e9a1a6938d3c69ad765a8ceb885f1868f69d169ba0df1e354245b149e171338919c795e5751daea777bed45c8527112ac390ece15c5a3393fc4d24f8acce572935b33cd1a5fc8c4410155c1e874447df10551c240a1921aacf614e34626ed3f48a90a08da95f2deaddf96106449f0c5adf7c825f3a5564f7dab69cf9048e8342e9d569ed4585566876fa97)
(pk 8 24 0x3b116f1438dda597835a3fbc96f1a235de8b4136fcd3bfa088b4d92ba75f4c3213bbebc8d4d4398d7a8c46304c27691088ebe2bf6f52a709f98daf28ffa764f3b9215a65d8b4fa6e3526f2ac392f2acd338af576e71234d98d0b8428a7fa408e9ff7ae669634a40ad2973494516a79971973b6b9bd3a0e8594adcca519b25d5a9325f2726c4e6ba2d31339c7342423562e155a55f65b76af19fd2dd3e232e9553d14ce9b25cfb0931e39b73705dd074122917f9)))
(br 121
(br 116
(pk 8 23 0x39ba8468e9117f869c139b296dd0774b595216cd97f8b82d8778cb55529cc6daeeb2f06fc8d92bbe654c2a75083514c21071a57b1a1d0906a2a850fa4ff13b85428746b752d8db91ccc3c612e21bd1df4c2119a84b71d3fcce5d086a72afe437ba51df4af559b30c999284ef26ec52a40e2d389c623f2f52318f1c664b8d750bb92cd8e65557c27f9479c63a3efc99927a1cd6a74c3733d0b8a4c61a71389df945a09ebdc592ee986285)
(br 102
(pk 8 23 0x1c54e1cc6cfcd78458f34ba86c65f8ca94ea2aab78431229ebf082e4fc8d65e750466ceb698264babe5a7f222f1a7c88ddd9a5d44586c9d6ec69833420cbe51a43086d5b2788b1154832ea1b63c57df9a53e971f28d0beae45a70773b84293a63dae667c93adfde29c65fbebc43094db1a57fc8cfec77ef8666f8279e1f1162c6f2b84abd263b19aac97e2c3f27ea9ccbdac0789bf4505f9b1754e5392ffaea2b9cca74f2d327f191863dd4a3d85d324f2d6212a8dabc1325d52c95543a27a287fa778b92e794d9de20a2abcb7bf06d396f23c75a106dbc8bbe0e9bf36a726a570d1bfc8ab4fce0de362d)
(pk 9 31 0x1ec217aae3d9bb5c47095fea71ca84edf2bc75baa11bbe3c69845c46791bbc2de12ec25d09cab6dd5ea842e4b7e45ac97bc4bd50bdfbedea39a84ca1d6fb7556bd31ecb339e4467fabddffa1135c29d8bf5ee18a49cdeaf07b0fc871964c783276dd9855c299d26059b08644635ae16f42ca35fe0fc0bf2cbbf3d8e606587254bed707e570861372e63d96931ddec21912fdfe31e732ffe4dca9fb076a75585efc9f4ebecf6dd9bd7a6749b2cff10e90c69dbe42b2c737d93716816ac05f0aef1c7865421737df9fe4bc211dd526de5260f3388c493697cff3da2b2d5446662788c3b888b472e0cd4d393ddecbdf3852a6feebd475d27f98f0ed51d309c7671616f275f26f1db1f9b2dd9fe9f38d940ef11b93d85a4ae4405ba93d93f6587deb555f1cfcb749e13bbda4ca1a2b9f316d08662b87b3c3e1925e4fb8cca936ec245cd271fd1d85d52616f28e441d4ff250cb33718b628de1d70d79c61c505fef919448de4fc5a33c682d81222dd4efc9f34ed7aa9338d586714b51d3087e7ef18e7d4731f7fa130e55bfcb51cc9e4bd3e0f23b7)))
(br 119
(br 159
(pk 4 11 0x5d84bbc7d874549c2e957a8ed962b)
(br 116
(pk 7 24 0x3411b1a69acf2755d5aa3a1c2b1fa4f09b213817740d82e345a78ddd514df50ec9e81b3be4226a8d09dba4fcce9b15421117045feaf49a84ce715085cce63c5f2af213085c8d1cc1f44bf07fd313b8999d5a1710875aa9549b75c84766e3fe1cdd0d95847ef49ba39b2571a6ad55205a745a953a844ec74627bafb36542c7e6ed9dc68751f9)
(pk 9 27 0x611dab51689a5b90a698f0e84eb09b8cdbb0bfcb84793b7d16be449d35d2ad0e8ac36e20ec75261516b08850eaf12734ced10e3c295ce266794557d0e4bb0d13eebcfb67634a21e718a7b2ebd4f2ea7730f18146667111b1a7ec2edddf3ec458d3d85c74cb0509d276ec31f44ed85c4ff077a6bd15ce770cf8cdd576f95e366e058b41df903a129d613da1c2f2a45df57cd19ead57a9c1a9df91972c9f9ed0e75516129c6d16bd41bc69068b6a4d229b2177cb0ad4fa6907b0ad4dcaf44d2dd57df27b679d4830eb2f6f974aff6af3bf780b14d957aa85d3ac233079066743a8ee5d9613262b996c24683f2e95dc65916448152e0cd799d1909444111ac25d225784fd8610aea37711dbb9ef483d0f92df8d6dbef902c5a9a2276173cb97613256ed9c370bf5e27aad3eca1376ee284fb1b5e9d142326c8eac7b7c2e104ecf2aaad02eec2342abe28ef370ef4a6b0b3df818c2992b1ead51bf578a13b61451395bf4cfa33376a384e7b6149965e6e4fbfcad5083314c96bc6e13260933a2d510f28a4da4f68aa3b3c0ac944f43676df117dc38af33b76abba57c55161289d89f10ab516f103)))
(br 113
(br 149
(pk 7 19 0x19a26725f5bc6a9dde1f39d8da3b9107cb983394f7215fb2c4f652a9169d9761f4d1d74b909add081eb2a885f8c9ad245b7e1710c3c10b2ca4a30e3bca47b07fbdf6e79d3cb1a1b6655a195b8971dd7877ba872759446aeead6b0d9dfbdc6756f9bdbaa927e4bbd4130eda3cbf3ab47b7b90bd4dd1093406656e8a58b27e3a019cc218274749bf1691692f4e01e34313d35f5d85)
(br 99
(pk 9 24 0x27577f2fb634f62eeacc6916672bc5334f9b72ae2d0e34f14bd92f3e4288b5ee687f9705d9f37e14f6dd7de2c16c69f6ea2ed9cc5dba2db4cb72ec1ec5b48ad7f260f9a5dec6a7afd520f858b89ec68aec6e977815c87d26830ec936f871edc67efc918a38def9dd8548fdf4dc850eb72ff5b029165f9ff16a4c17bd24d9c0c0be28eae3f1693c3b3983ff61df1806de2ecac5de90aefc693b379edde3363f45a65d7ed2c03bd0280c036f0827957b5b1cdcbadc036941b9df629f4a2d4f39e1c8655c99a4a48b403f92ec8c0a034a997059e53a6f38cac461f3949aac76970c6ef53be4cec68be79f22dc1a33de399e4fb031435382098c973745cdda90c6b70f3bdf2cc8ec2a6815de8b4769e2a7e7063cadc23d795a9d3769dea3b5d9ba1720dcbda6b5ad406bf25cae4f09e8782becf7fa22c0b2a9137187d371b44508f92b3e74db9de066b66333d2ee45dd58a3f2ef2372e6b70e5bd4946690e23bf14f1)
(pk 8 23 0xed26335b8d2cb15217e49e9a4bdf86ebfab079359cab3784265c56a3fd97ea2f65133a6998df1975d2a97abe40fef0edcd58ad9e52504cf26ad0dd83159febf0ca4d4755b90db813f383c4d4efa446b7be56eefbf14d796e460b866e5cec208d3028c747147db9966f1187ab45f85af18d0aafe703d9c0e74498be2357a478d313d365f4c213740cdd870b62b4d55a2bcac2e2333814e6fb029ba6a2d3aa5474cf4986534c4fe446951a627a8745b5f0dda33a76438daecbf1277e18cbf4bbbc27af14806ad558b9c8f6473a5f93d2ae1c9d5d95f11b3edcfbe7a70bb0abf659bc5da8959ed7a4e879e56e3fcdc0a4ee599cbb0349a2d71a1)))
(pk 8 19 0x378ba55436b5ddaa55b8d09c76a153bbdf208e6ee9aa6f7c92f3955af6a916c5b71478d42132fd6a22ef3c87c2155b1bf65128f7b7476b545b6be269330270c8ccdcde1088ab55f57bf4533a2bf74e5c60a55fd267751c998319b852ad384e7da8974cea153b1b143b718daecfb512af15a9ae220b4e971762ef76377c622af55779bb2c93ad25c979f646bbd5ead0dea8a68a786e1925e931e43c66cb6ecb78a5785568424b9bc52731c6b592e8bfa4f23)))))
(br 129
(pk 9 30 0x6b827c7824bdbb069749e71b4b116c6a9c460cb922d97dff111ce2c073921813822a45a075708d45a223b3395ca6fc2312f21db829d72ba5f2792f9be133d55ae71c5a291188aec0ef160de5eeebf7e8af9e278a94b06a5f11a3812ee45a36c2df0a81c44aba45de78357f3606e0b97b3d7a8af5f4b6b5b5c2b83de05ac7448a72fbdff45568d253547721964ae33fbf7c5a7a78cd3520fcdd1883b1a10c27509f462175ba4ead451dcde9ccf5da5f183c6ef07a696d2a756eb843872a4898d56e1fb049ddae7293aa53529620c62c49dc1ee359e2309d27026ad7ee8261c6f0a1dcd9569cfa2203b48a6725d8dd35539594f14c4c9d2ec1ea5f27c44fbba22dff3494d52a72acda1c152709c343b15b5dea0f56e6f671bef46960d54ebfe1543748911291ed129731b855a568d2070d1d9f79ed7aa0cde927159411d92f27d15bbb70659c3b1394f5e5ae2d01449195b87bc578967a555da6aad5ea1c524bbcd1)
(br 79
(pk 5 21 0xc396af45a0a82d65e5d80d8e6ee79b6baa9e59ead07af43623)
(br 121
(pk 7 28 0x37773bc89941fb9c6ed7889cf16b3d0e976d2095545a22ef8d097fdb774e038ed85fa197ab1aa704da918288a7d4399d566f57e0abb2fbc8b46c8a1d073da8e60e348b78ceffd27aa4bb077de72e3dd84fc6f39dff6d2659153e780723d7)
(br 181
(pk 1 0 0x51)
(br 190
(pk 1 0 0xcf)
(br 196
(pk 6 25 0x158540e423d0f94b223d2e9e2d8e33659fe0fc4446cfa745af54be5d1162d10c6e220a232a4261d63b76e353cd83cae0d)
(br 113
(pk 9 30 0x4b83b5d8766f0bb973d8c954e46e390f57b1c25bd82ce96f0f8d1eea42874e2d0e595483f67b1d4f360cc8f0299d133d5e0a729b651420efd01dc9643e15230bba2b52c886c18359e11feaa45d8a8a0a782ae4a30e1ff503201ced357a83cf38d31a2ea934d3d11b2c16f18f442a9e0b916ce55508a1c5a1ba46672c8a423cfc154994f5c6865c6a87496e0fd9e9d0733e2d1d34bfee96468a58b339a6bce43c6a3a6a7962f49ed3514854830e91aff83f5a93c4fe310ca3cd9aaaf8a64b9448368f2e998f42a532b507e6961d3db97235c622c4311b1e6ca3521f45a72e7cf4a70a82ba8b29c866e838e4340d67fa99e8b564cbfd34da80f8b22d1fa0e3f72d828710ccbe5c148d9780f3603fa93716d133f4c72b665a9decc11d0ff79826348d19d13beddea4f04cbb2ab3bfe1987e7781f3cdd8b4c12ec4373bfe0fd9f357198b7b54ab8ef9b0a915dd1a5989a1d8ddd9b26f3d2ec9e55fd12e1f44aa1dcdaf5562e4d8e8ef54d52903b5456ef02652ad0190c4f0eb2e2dfb)
(pk 7 24 0x77b9ca5b48ae871b8f9def67908d6cdb8cc5d3b762937af49b17eaf45d354bf17037088355ef2a72f2a79d8e4995d8833b9b31a9e0fd7a6e033cab59f4467b84971dbd40e97c29361e23)))))))))))))
(br 112
(br 151
(br 129
(pk 9 30 0x1bc2f1abeb5b3d61453d8a4dab50eadecf64954a6fa6ab0aa6a378348336ad427496957c37c9690269cf71a6591814de4183f7fc3223529ec2ad3ba395520dbb823771a164d0562cf6b5279a5aac166514ce372c17fd4a15119e77cfe3d9114a068a5d43a72497b4dd2791111b74ffae107546f84f0214aaff00a0c4f7be31ed974a69e5ba22233fbb804dea12e9d4ca223b58854eea53f88d4705f78a53deb8863b3fdff4a88b20cca77119fc44ceab396ebbea62ac3192c9d0bc4daaa457f9f48af205d23b2a6b994aab3d6291ed16c4c45350aad450d82c3634270157c5377b882d1c40b5d2cf214daa8f5cda6ba7b0450d47113eb1ad28afe268aefe14d294a27a98558661a8c8d8dfa61fc8c9a85a12be02233975092460fd62cf3bbab45a47b0cfa91faa9ae04e496e2e10320475233bf0974ab5336cd857ca555759e6960a7d355751df09b5c43a93d2fc9d7e3f3)
(br 125
(pk 8 26 0x753d8ce9ee21dc9cd44fe114fcccbc362ccb0b69348ee340bef9325d445a899760cab5ae55866513dbb9ecf58b697782c7d62df54c6779b8b0c8362c273644f6ea6acf4da51cec533ac2b105aa6df77f39e7ae28b2c3e0b0eaa6df62f3dc6375c6939e3ff9bab973fdaeb1190f7bbd2c7b1de77d1a114da479c23fd736343ae336aa7e665859966c7f39dc71a2528536c6b4aa612a8b7e69de4e82558c1e37e3bfa4cef069899e993f9d48f571dfc4f62b07e5241829935d3681f95cda4e819b22b89c83a98ae156cefbe6cd7333e9936ff846c97f4387e677ee9deca3a9bb2ae960fccb650f875eb8d3bc2c19efe07de0f198076235bd41faa64182d8586dd62cca62df23)
(br 167
(pk 5 23 0x33c319219558eabe4faab2cf60f1d8d669a38ea29df19b08ff9b3e8132a6a8d4553)
(br 123
(pk 5 21 0x2c40d36ea6f67aa9aac3add6f9c93cf3671982da4fec13078d0942ad7)
(br 107
(pk 6 26 0x1d5ff1ac3234ca7d394bee961903e16460d6233fae8139c0553790e71b832489dc584c402ce0f1482a4daeab4d51)
(pk 9 38 0x9b3fcdd127dea1f2ecf65cdf4daeab0959631ca59e4ecbb930ae29062b9102879740ff9c2f83ace11ff93c9bc304a5733cdf31ff09873d6f8cf04a75693e9b336cb15964832e9ea1fe6d768b626cf49e1f5109212cdf983c566724d168f14945bd6b5fb2cb23cc436f4dad6b7018d6457b1482f852b2c7e25e22acda7e38f9d59745915ebf78250aca14965aacec9fe6f53db4d7c6f0e8ec1eafb3d49b49ed34b9a8e5d55e192407ba6d2541296527693d994cfdfbe65ef36957dba797aabb0813cc1ed96e8622671d3d32e965ae1f27f9c926c55ff25f2983f44c47b84aecf5badf69770dedd4d4531d9b49e232ee8b90589b2ef99e5beab6b87c14e41f2b5f93cae77a98a1097746f952480dd47b4ad5abec38d609a4a10ba3f8edd5deaa06679b17600fbd2af569113bb05fdce97d96251166e8e6909788aeb53056afeffb79de7d54f0805f4f0fcc4dbf859e65519e47ccfa014f24bce8e138a601c2112374b0584a0740e58ba3201c1925e64fc32021d04dff4b63ef5751ef481f039e98453738d31a9b6531))))))
(br 157
(br 170
(br 178
(pk 8 21 0x184088309c71668ca27f9a93e37aafb216e27f462ece79e67b528410107cd2689a3a7bc7085856e41b7c06d3048536f2d3529830b6e0561d0817b23108c3d26373cf0986f6492965d8d362489347a6c65f4325698a4de371364965bf4a0dc4e5b9ec61bd2505ae3fa37049881a3a1187cd431a30c54b5606049193623411fbf83df7633e99e9b344c8c347f4f81b899dc03699e9b2c0c0310adca3c6ea363894ecb3d46c7515bb7c25d7)
(pk 9 28 0x4b9ab4dce6527d9f635383d4d93569944d8ea32684b2d3629bfe7ff16c73f77cca4da720c93a5f773908a6f9963151dc5648fdf538a6ff93e0f429ec8c5379e3a01ade7f0a99dbe418ebcc04525762633c7479799ee68a563ab4dbf583619502be618bd834b2cf07b7cecfd94b8fc74312cf60d678ecd95c9b2a6c807964d4aad537460e9e74afb2ec1a0a231773635b0b133643d5d1e6b51d37cba22e69e995d85eb5f3fedf53a68d0c884d6f1d957a9b24aabb0b1df4772ec2d40b1c74d32f557d2f97669e62fb0a9f4589b4963f16a7bdf069f4ba64734139e6cb1c67daf9b9c29a73900c55ea250deec8dcce29895ec8a6520a09b7c830955f53834df031dd77efff3d63338dc1ea762dbe6504c75d92ca8c1aa50f74fae7ffedce62c49c9d9f500f3d35c4a6bd7caf3551))
(br 176
(br 178
(pk 8 26 0x15c15fe52c23a53910ec634cce371108f08a668ce9458ba792bc7a01cb0ae2a6c64a763109d3fd24d32fd9702250c53e018a58e945701cb09e043d8649078ff5373974e6c0d5a9940db4c9b82d2e9b2c0da52a2cab52c7fc4cc2a50299e242761a2b5ce4ae4fd8d562b834c4c7bfa0f23033f409279ec46693f26e14514b2c5d3c96fd36f4ca98763f85149caacce374da2cdec8495a60d9b2781b5c56957aba650b5d9a251118ea156b9c8895dc7f4a19b08f3c0f4ba6199a1d06629453c9b12e3985860e99c5369853899928df86377aabe670f35cdf830de1f3a614e81986cc8cf274ef649d6666c4ad95d8ec944667491ff366f23535862d183a51b1d9295d4263d133a6cd98a51eafb084253)
(br 160
(pk 8 28 0x3fe4e93a2bcd59e1f1a615c486743652be272bfa3c459ff226c8da6353a2834472f93cb591e49c5b07a792febe58d3f0fa55544c5132a2c48f34e6a64ade45714d49f85d30334b1d57d2a6776415971fb343e95a30743618c51d8a184b9d055d9273b250c5200e6a2094b24e51327e6d4ea289fbcda08cb8e2787de9819108df460f3f9e98d3176fc5d3c7d1e65e4f4aa6aab019b452b413c9bcba4fd4e0fff8253a3b29d3d15d927e9b51e59c5355513338a5d92ed46d91bc5a735030c71437ec9b21b24a331e29b4fe11cd764ce9b57d4e5d94c4d92d2a795f9f64de4b4651c526c76b587d7603655fa1e52b29253c22ce51a4ecc9483fc407d1850f2bb3e98831c9069bc36a31d81e1)
(br 208
(pk 9 36 0xb5020167ae98184e29658659c9fe22138e93e060f116e246c9423ec85d323c708c05273cb888e4852a02a6a2b63889d89d03af971e4f9d91a0198d273d31115aad8efec19e4afb395f4fc1d138a445b254abb20f71fd2be9e0ec55106a9d460067b2308f1c9f288100a798e432eb9cec5130a5fd3fc9f1d314be765b3c1e06f20197f4a192fc437f3257654e155db1ca429510d3034fc9b11b6463949e68c3b7109d92bb22b338a47f4f0671c9ba2764462ed184736313f863a109577145da29e41563197b8996794b2e9bb2049f3ca94ce2b3d312c8a9ee731805b2a307b1c2a36086bb3f8272327b25c199652d44460121b1c444f2b0478f4affb7c9229bcce7f28aec3a72710515b064653147d93b25266629fc8a62e21fdff364d9fe76247e62012ec4b9b3fd26938a19bd15f451e4a9b7db5b379fd56e3963c8a5b3a794629e38199b3c8c43cd7a519dfa4f764459ad180947a8b3f6479e994e2d8535da5bc4ca54d83cfa623a36b64dbe8698194b9652a8f1ce96de51021ee1)
(pk 8 30 0x4e8d809ff9a8a57f1c272ed464dc20d2682510c6c1e5d20ded32b667fa83ba3c995b7acd1ee54a3bd3144c5dd7ca8b020d1d0e5f68fe7088066abea53f94b2ec06e72a2c9fc8f26d6318b2576403a3c4b0a83d4aff9e9e10766a0de38feafebc9268772ffd8091b64a0f648554a5700d8486f506b0c52b1bfe229abed8e9e6b895b9267114db0c7c1d72247946b5013b2b57f12c0a9f84561d1b0f88c52ff8369c37cbe5a83b24884656d16699393d32d43d33b1306abe5351))))
(br 192
(pk 7 22 0x1fccb29084a4fd7b7d310dad88cd26e8814b77f61b5b14c49f6a29e32551d141686b0f6584a150eb79f4f1c4fc06d192461b13f0bef3ef5cee01b6b64bde298556e6f04dff725ccc957657)
(br 149
(pk 9 35 0x2d82aca7b65e22c1ab59d514447a6a398d276392cee4cad896693d961d8f84d85038411de4c21fa98eff4c831b39fa58318eaa2d9e1fc09109c3182a8f60ca32928d5c02a9bb31648e793ae5acd5f629a881b27906ffb2d64222a20629739210b4c0d4a632ed8ec582537454616c0351a2948e26311cb7cc89ec5e7ba9476b1ae633fa2b681ecb065ae0a0f639d9a34d8d9064d8fb0d2618e65d2cc7292ac0936a59d9a218f3e103e5235dfedd26c72e7be1da709e15deff424ee6fb16251104a2d987321fa765ec1b3c76d16cf43a466c81d854d46e542c94654d847d97711483d8b51ebe9a942a01224f6795d96c73bbb325356b88df629a8b7836e49a268ec9f0ebf88c0d6b61889636594b08ee1fe6814a9944b390a3fc98a5fb010504b4e9e1c93c4a2781590659cb216fa9da3c8d0ec41e391b5f125fc4601adc38f9dafbeefc1993096ce2d36fe24dab3ec069e29b0637b899d631fe6948526fc31209052b88a2a49b996126fec80302723ad3b0bedce1e0ea28ed85d94fcec93f58e88464fc1d926208c0d466c6581626079ac2d9949a208a68acbd833d8888d4aa988658fec29a739703a3ef)
(br 160
(pk 7 29 0x778a406df013c9b4130f607a8b296d1e930511a4e7394bd35a8a267e8e9d94dc522969aa2cece75aa2f4304a794e3b5ad97f7836e7258a58272f5906dae1283c46d9924938812204d39dca614632360f778a6a76bb1cd93c8a4463ed2e10264ffc7f097644546727714c1ec2a56388dff6f9a95)
(br 82
(pk 6 27 0xb2fecbc08ac627f41684a7b0f80424561286963df5282302ae3f8d83c234f228eb1dcfde49ae805e59e4d770ac914c13)
(br 191
(pk 4 12 0x3bc257dbb2752eb5c467714ce41657)
(br 198
(pk 6 16 0x94c324c24d023ba265a7e2930d37efbc65ed767f7f3808ec5212b3c2df7becda299d53c0dcddf12668ebfe0983b5f)
(pk 9 31 0xb5877dad27f546696b1383be6daff7458236bc4c0d868b64fdff3bc7417c2a8985f43a7f984884e6520c09e5ff6be7a098bf02602b1fe87b6decc957dff2cef8a2ecf7b0bfe524508b69f788997f40f4f6647f1f2fc8b22949275cefecbfeea06e5b8949c4b5283e6b2c039b767bcbad736e5e778ef7fdfcf1becbd466936a2a5bb98545c94214743deab3c9de68964fb5cbacf39c1946162d4247f18cab7fb2ec1b89914c958c7a6efb5a9429485443cc9c26b84cc3ff26dd79c0d3bc77da622d73db1d157e4f920f7530e59170c0dcf597b07350a2497f9a3f66bdb0b5b5595c4409741be066da669918907365a6ea5db1dae04f1b35c36cbcd92b18a444ebce1d409c78cef25a69f9d965197cf7fc9a65f25be577713f720b3b005fc04a12b181a2bfa6dd904d193d6bef31fb2b0c4fc26888826ff9b7ec5322491b449fa6c92ae419354c8132697bc037914b0980594da4980e12d62d974459e1f09452dec924912b133db45b1c3e3bdf0e926be4613587bed6c72ed6e03369465b268b62929535d96160d143e293bb5c36129e64836ecbec47be0dd7c136c98429785d524dacf42db2f678936b1b0e8277ca712b0653)))))))))
(br 160
(br 149
(br 159
(pk 8 33 0x57bcecb8d8e16cb701d8d46cbd9e0faecb2b4dfa7e8ec9031ab4ed0cb52ffbc3eab6fcd4d76c825c862df2bbf536763d87dbcba3f69d7e2515c35c90aa8cd92e9bc76c752ee94edf7709f26546595490a8960f4475c3e21a5f5a6cf3da6c3a5920c1fb8aa8ecee12ec9c9de253084abb06fefa34d11bf28c32cb5d197463b52a6fe8764ae13133c6d92a77eafc922103f3)
(pk 9 29 0x184afa6afe1f4af9a5b09c5304c3a57cae9b6a2cf64fd141309d2d8740b8ce445b75bea704a29fabf5959092d3a70ab1c6e67528c4591f12facf99e6595d00ab8b3aefe2cb644522a9dfc7f2ca3952547f1f1101efe05378417d855f6b9af4e570dfcd2b47a7113895a3e31fce42f3cb26d38088a78042507fcd8e614f4aa29a66b9bfb227ffe495f26c92484bc7a671f07d3d9e799127c69bfe093726f6471f66a83f3601573ce6a0dbcc6e9b20dbe1388b2ca6764c2e829d7672c6e932031daaeb805843c9a0192ff8944e8dbb8ff9d8a6e40328c23e109a71965d93ba14679e9b2d2daace89a152a1f638c4254d9d8d6b709cd903e63845d8a2b9e6ff46c194a576f13c4d767cc8fd92afb5a69f96982bb935d973de371f3a5cc1bc08044aef9a65a7c91273cb1304de7369d352ff092104abffd049ba2865f7e137996378118dd2e48e9926d909008954f464d4a793ff009dc12f99d9ae5d71a9c24ee73d91d2c253ce9476ecaa95d4e1f92bb041779736b9c974a5ab0effe1d8e95cce4f828da9d1acd31b69c6e71e1518189b256a957fcf6157db3c442d95ca7d74d58e7277df29))
(br 161
(pk 7 21 0x3b2bac581aa8bb264af646ea319b2c09569e7d36712f53859356a57d7d23b24d0ddec1f89f8e83b95f31ec347faf813b2efa56b7fd943b20b33b47994a5aee3d2e79a95709a5be950587c8a6c03798256580c9ed23fda91329378fc2912556f53f789a22cf7bd6b2c9b5ff6f9d96522c09abe22dceefdd)
(br 167
(pk 8 26 0x38c95524ca5472a9d80c931429138cc1e048b469a8a6c2a5008cd3e1349fb5f494bb9c555258b49975ae3327c1e29b0a8c28f6cb67805967b0dabe775a9474fd29a9cb8bdb24d93dbcc36fd3e97f967906e6aa32fe28776e5d9a5a593f5c0200eb9aee2ca5201659f4ab61402430a5e49e27014d67d10cf62b3ca95465dadd142466abad82ec9248686d4ba4d725fd33546de492489b25bc294c09b5cbb52ad617d91892a0192afad4d7cf6f89262652427a696d2ab4cdeaf8f83ea3576393d344f76535ada6a246f7723114463105819b)
(br 176
(pk 9 27 0x1ae3b2e9c88b4d3799449d36f6898dc1e7a641b2cce092b198c4ff2d66c651b947b8caa8ce2d92744e4db5b37e127810240ab827c93b875de6f7fa519e3a6d539ec037ec95fabe951ff08c34abb159ca8e3d810c4cca500cc407886fc253007ae57c7184f2134ae20fd6a1f2c9ecae7334ee465f996e25777834f6a39deff1df493d46c1988dcde6763910c66f34a5f4912721f27a9c465d08c4e9a9275c5377b093eaaa30a3fc3311b4816b99c8c85c5fd34da372aca58e5d37c506369bf084cf3db2dae222867a60565df935ed198b6293b1364bc83b9a796be8b195f4bf6bc54d45ae92997f2a369262ad3529dcf2297f88c6b8527f227f995633d8ba9e9b099a45230cdcf7852d9255ed09391ff36b993a6b9b31527a304e494535ca674699c85234d1a7d22bc8271bb6866212494cab0ccec8d77d9)
(pk 7 27 0xec5909b2f34efa28346516cf6058eb511623115acd6ded27378b225518dc66411ff64094ddd9d725f3b1faa8bc58f6995b7664c1d1d8df4913255b88f8192494f67bfea50cf24cf115acfab5ec84aaa2bf275d169c1234bdf7fd14ba1b0074f654a231127ad6ee1ad9fc4725a4eecf7fc166cbad75193d4e1fc237d869cded25314b4e12c18ecde8bde090127b9)))))
(br 127
(br 169
(br 195
(pk 7 23 0x1147ee4a24cc4ef97c50cbfa79265634fb9286bcf3bc4267e907fe5fcf92209230494818476652a635346f6965e2f98d29538c96493f4db3da7bc7ff93251096e034d995f2d9023fa2f9d43bdfefc0df3e63f9581d295d8bb23e21885293129b08e234a8acecef7f8b54d17efedfc446399f4063b4d85)
(br 217
(pk 8 26 0x13a10f1050a6a93e1911a491534a5bf8ff36b73fc6f931facb95f03113d9a2754e52b92915a4dca77eee8526784e7fb9c0d3554e222b564a754949b78df1a5aa68222fa4c56233fcfa9537b2e019ba6fe412c94f2b536aec9a12933326f4615828437f6516e5cfa7fdf83fc945c946ef93986b04888e697d2accb166e49c94562ac4e52097f9de466c992c98266c29aa0e725df148afa0481a552779aafc82526bf55457934ce5d2610be4feb773b5c733b2ab253c84e7d3680dba379fe28ecff5f88fec6645d336b888854aa8cbb3de4a2b3e8a4399ed35fc937f8f64626f1159fc469b3fc775413f60ba3d)
(pk 8 21 0x364a63037c9a3d39c94121dbcf2513f34c131ff488c0c934e909244e29f25ef0e6c96299294869a2f8f4c585f6ef10da0b3a8a7f88c239b7fa694b67b5dcb9c7a505ed37bf9267300d0367cd8488dde7a6a383dc4c4d3ba018ff36dc134677852f609a5b34c87492909df4606c86ba6f51de43f30dfde0bf25279a1cc2fb8f4ef7201a8d55c5c4c83736df2565c1b1bc5724f27d3fc799ceee7d391debe1f67819574a8d343d317c57c59705f3fa2b3cff28f1d34a915d4f22b3ea4c6d139a6349d59729c689b0de06b712d29a0f14ae9a543eaad73cf8fc9e64bc25dec95f2cf7134c5fb16a1ce49b75d993d37c84e25e5212c5999935537)))
(pk 9 32 0x24a603c97cda47d08ca547a05f14bf69c0cc94ecff37843cf1ace2239782d75a6a3278ec031237bf98bfa62b10c292746ce5818ecc16f1d33077d4792825fe7101cd9974e0bf92b5dfc272ead34be9b0c83c466863b62c257f37ec29086fba732bcc3eead2df0aa6d34259e2308f1664b967f819a664a05f65e4b4e158e17ecf756fa6d38c4766f1ad2a7f82855647708f253fc1ee2cb1ad8e0b26135c4badd658c4eb92e09ede66526e7b9ef374c97bdae5d691b09aa7fb09ef242ffb1dae0a6fe70fb7f12d711b1c2c29fbcda3bfb373ec9235ec64fdc4c8fe3a297433ef2cef9edf0a9e984b590be7b059279d8206058d93da55637011e0875a4a3c7bfd738a4ff2785596fb6f81a4c0d3a7deccd39e4dac7a53482815f57e1f53b9cd2eeaa55791be28e40d5f1bb9e52dfaf30e89cff1ba6bed4a37bf8a5271a3eca1a533d770f88b169ae27dd51bb1c2f9c9ecd1e22c6b1dcf6fd7da68ef8e76cb6666c9b0bde609ca694826796ba9d8df9))
(br 163
(br 164
(pk 8 24 0x92bd7c0ba44327e22c5205357fc5315c3662c28a58ee4299fdd9416bb80445bfe2914c1b1f390ab3863ce7eb493c2a12233dd39966e2bfd94e1f60d2d85b0ab9c374a05653cf390a88b2b99c9f827fe22fb20c6e0344764a0b69dc6e8a67188eeff3f48c1b63855ca946f3047fd236db8904f36a33e80d4a52d8e0f19a9c12f608b13967ab38dd168802ca21a94de26a27137aa97482684f2753b29b7fd96ca152963bfd8dcff4412e55f348d94536af9d4e5ec12c1233b0327a89a21388b3a95c3625b6f0293806bb079a59d1444623734bbb64051be7dd)
(br 190
(pk 5 14 0x577f0fb1782d70ebff48f3bdffb20521b09869cf615116220d)
(br 158
(pk 7 24 0x33c14f6544513a98c4e90a4a614c528a96791135d9ea51f1dd443f1be25bce707ea73d507860f8a5b253bd81f95c2ab588b0b69aa88a64632fefee16d15388b3a96b21942ae0ce8833964610c22e6ad2cfbe8665d58de35e2ce866fc1a8c49d98a6266e07ae8fb123e07d5cc4cfd7086311bda8ae16c32b5a9dea3707975f64fa6d6b4a2d74e3b3799401d3897bef)
(br 206
(pk 3 4 0x3773def75ea9ad1)
(br 202
(pk 6 17 0x1ee88b58104a9c37890980ff41e83c08feb7cf33e6e8e901b47bccf27e460cfa2daf53d9743e75211eaba55c015b46eaa7fa727d137bd6a18477d5f)
(pk 9 29 0x28d6b28e968f0b622113fa95ea1a5d38ddc1996b4a6701455bd116ba3d92edeb9e4f196bed71160de8b065d11369ddae4f57ca608e9a7194266f13f5183c068ac755c20fca537f49212ec9eaf826f5573c9c67640d06892b12d6f441d89cb01b1ccf515bbb81b14440d97c1967289b86fd1e0f0b6b533abb160af8d4e676395d05bae04817fd253f78cfef29d64133b9765d57c441adf4fc77b4892e9bdbe794dd28a36b57fd5d4123e3bc04fa0f3caa947866d451bd130f088826ab119bd5f2b9a77dec2ad3dac1e37519d5ea6f6ba4785b0f826510d57dbe2a3129425b08055f290f8ebaec5854f621a9749554f360a41ba6888b05b53a28c54a51a30960c6c94624a451d21f57c266c194d9377eab6bb2d4a0f5181f796b06886a565eb70cf03a4fa3b14b2fa203c9e81e1944d70432902766883f860fd26914b0627f861fa328d554a7f2ec9e31c20fce35d0134587a4db3657c754fc3e09ba19767f93c437383f2ecd40d22f3d3b25161834526d0f9ddafa5ea4476409ed12c36ffb))))))
(br 159
(pk 7 21 0x1f206c23a947f7de7cc94d8ccdd39b1eb3d46398cc1fafc3a09b3d5bb775c033ebe78cf92ba6cea8afb1cc66dd6ba4ef94603453ab5d36b984ffa6be12af884a4dcb8cbcbe96c922d875f21f0c7559977d3984fdeff51840c15b098e9d213cdbec37b5995fa54fe8a79c9164edaee8611d27a115631b0bd427757caecef4f)
(br 102
(pk 8 27 0x1dec2a11ac764b6de309ccba665dddce35b164f069e7a465d5cba6d74843e32eabc6738ba1d5ab8e8f4b4c7ce75d3695fb3f1a1dde9fc865dfecf6b8d613b0d3836f3ef9209df2c959ec2ef6b9562f9a672371217d35d9453d55fb1fa8c6f65c7372efb1fd3e49e31fc49c86b0fcb142aafb67b2c737ca6c25ffc7a14efec325be13be5a4d96ad8427d3fc7633d7e3b37bfa6c9fde1ff362564c94de4fceaf30766f64ae76b8dc6f17caf2497f4976468cbe148465dced2cfc6890f8f4d3f63647ce5fe420996f1fdfe4fd872ce5c90b2d9ec9585ae6999efb64a9e2fc354697c9e3b7cb4ac91)
(pk 8 27 0x5ce4e97b5cec32fc2fb25636dd86bf92de5bf8f44fae3c0951dc5bfa0aa18ea9f8d2de57468c363f7f9b314fa0d3564ba88b7ce11a436c95affbba3786de4d35f08dabbcc9432e1ec3923733bec661346091988b8e0cc227cabc6cf64a121f929e24964ec3e9b6927c637124d091a7c89cfabb0e61b77b5d9e35866249ee5c6e1f7122aeccec94abc237b930e6d94c269aa7b72c669334959e4ff3e9a62992be7061a60f093fc6b55b2cd7c3338ce8c2b07aac3e5d7b4698cc8637a8c1f42159d86f610f2ca78760ce15d834c64a3c37119b2876ab378d36165addc4bb19a7ca19b7f))))))))
(br 160
(br 127
(br 149
(br 178
(pk 7 19 0xf3090b42aa29035b84eafa6c29fb26df416ddc6c8a69c4fc529514d991d9f474ab0820652b16b63fe5826b52609313fc9f8ed5f2d39b5b8b8e5967dc73cc53a5460c79ed27252d2a097fa8c030a149db759e9dd6ead6f)
(br 116
(pk 7 20 0x31b759f2446153bb5ca7750f8630aad6a9096783cb9a75cb4fba2efb249e9f99e61dadc04a7d732c92e99217fc3f3517ea7037987cd3285c82f2a23452274c61393a2e358ec0c4f56ab728774360b82a8f0a4d32dc11e8525b4b795d2110db1c15f40a97d2a53)
(pk 9 33 0x3cc3c52d206490105bd68b14b5ee94d2c408a585242523ab932c8b7fc751b35b0f4293f4ce11ce6f54a9397c393a94e781ff35f80893cccb847a37db7882daa338481af546690f18afd26b9814b1ac5bed401290967af4cf2740265bf948d6df256628637b908e10cd4052954bec72fb58bf44663ca3daea936a8fcdbe1b9504bc82396a0a63ad13b259e00f48934ba91a49170823d363cfd790f84eccd386d275bca084e010a672771caa02a36390623588bacc170e82d39c54f6a1adaee4a40b5a319392f8eba424cab5bfecf5aaccd70ab3d34474efb115e8257ae4270fa5684fa679d40f02311138de8047ca1ad235669517f241ed93e81ff6139c85edc0bb3b8828dea3cb9a8e03021022436b31240cc63102896c5d08b3036fa55274d7249f1cfa01b732eb4ecd21f5e8ff9ee57fd66230a806e444a7fb4aee86f5fb8ceac6173d309dba61044f4b98d333aacda3b05b0ea69730bc9c90ad4b5d167b65f018d652b71cd0e9074763604ef43783a06796f964a5baad43cbdad7718f1d8db7b5f1b4a619c921210232468d30a0c7cd4e4606338b8075a3fd3ecb1c40f1d279b)))
(br 161
(pk 7 35 0xa5ed5aa8c2ed70907ad2d966d2e65d8d6316ee93cacc9d0329e6da3cfa22c69f359b2c894ec78ab6aab4d8480e6852cbaf87d14835e6b34d031c866c8b3235a8fbc19e7f8dd96ffa40d6b3cabeb3136ffde2b51a6d094f6ead26b2f944d2229bd0894c015ee96f2f5c406b165)
(pk 9 35 0x267596ff9731a61054a63c9d0192678f994b225ff00eb637d29741ed20a77033e94b271ffda52a7cce3d9b89d54c96655f0b9f45324c9e9c02563b8bc03c73ff4611de8540305e9381466c596a59b294ded229bbd470b8ece4158e9baa119dccaaa024f8287d7a6d1580a07365ccff1149c5337d686f1bf897afed222ad3387fe2b10a0ffed1dadd5b25f4c2f27498939486c4415a2c1e9210f8ed26e26e0414c9e941484a84b9c949e9c1a2f48129af81f92461194c0533c491b9ccecf557bc05037783f3db3d5f14cee22a549e6c1777b99a38a6c24453a059e5fbbb1d552629a9c2e673952800ce8198d8e7f9c4ec9252a71a67d29749622e7218ca7e65511dbb757608f3ce445543e776bb48093eab658297e6e091fc3a25b9731e0a105a2e846ecb7fc2e760f0feab499948d9d0bb5d5f1182aec67b2c46d5aee223053669d990edf423bd14d27310593b819755f1114c8d346e0b1de9ce452f9ebaf5bb662f6c4775523e5)))
(br 121
(br 149
(br 116
(pk 8 25 0x3b0ed429ab5dc43725cafb118f69240dad85b0ea856998c8d275e42e34fcc14f30bbe863e338c044e12cfa0aaa232e61ba714c49f32358ba9e72f829c8e748fece3af12bbecb5da8fd923e3df189342d6cff2b853f3339fef4f3952c4ae1f5ac6c11c91c9cabd3fcf253248dd533b64fa493b0aa3f4e0a4fc37ba3382b886c760628631e614aae75d3ae9608e46792282fd33640a210c7adaac319d82f4a49372485d4e8bca1b82bee1)
(pk 8 33 0x3cc0d8f9ffe6443b3772e3ad507a06da9e789acc23de11ab2ad3876cad765818a64badd835eb0985c9e7464f719841b9c95dba9263dc40693dec8fc433fd470d332ff4c6b778cbbe9cd936bd01eb60d607427d036cb9d97e9bec8e7feab38d852e141566c0d15c75b04bcd81bab5df4dde72cb55add4646791af85fc0332718c293afee5f0846aba51b96f96247e6363dd2cd917e63791ae16f47e8298f4eb75de1d54bab8ce566cb2a48df4aa55034b97315ca7aaf30dadc7565d47518a6d29d12e14ceaf955b2374be3f92e7223cbc23a557b4228dff061e07c6502b311863678e9bfe3588dd5f607f19a5c8c7997adacd2e25f23b186325cd30ffadf781a8c118197f96671d9c97317029fef5f4d56c189))
(br 161
(pk 7 22 0x62c462844f330d3acc1715aebb71158530be79851466ef068885c32fe611df96dc61754f38c6746518784b061db952e3fde81629e852ecf2ec6b6b88831d3e929f7ccf775e94f15fc7679b1ee31fc24cfb5bcd6a96fbdd56eb30312e45017a712fa49fbf81b47a16af4d3523cd193b2db0607e157c3ce5b57dfc249fb0b8d761ff4dbba81)
(br 167
(pk 8 30 0x633b5bbb20d27e06677e64fc3abbf2c505cbb54a4f89e97b4d9105a3e374da84d90b9ed96a913acd24ec8827649ed76784e530ea1b05aad96d7367484709528ccc79f42e22815dde83d5f006099b0a1b8b9c594634b914977912f8333355270a7b52b8b7635a8c06ab5b9af144b4e99583364f21949b2cd73700d6e92e5cf2cb6b6ab63f5533078053e1707f848a03fd720d9e654ac930d495f69654cd80dc2afa4fe99eb224810eda897ec88357ecc5de2cb32f4bbd74f0f2fd07ec599553256a952783c2dabe29ef8678103f164b84ac6bd928a1f6f9a5b56c90ad33e9634f57157661d7723)
(br 88
(pk 1 0 0x77)
(br 176
(br 94
(pk 7 27 0x2eccc461f7385e5057eb13b93c06373d99cd6e9c375735bd25f97784170cf5baa19d1ca388d7306c66043fe48aa676a22cc190d7a2b1b88fe98d2bb14c76230b804ae8492012ed6338f02ad8185efa61d51c5742cb31e0b2466fe5702e26364ae224183d0ebbd6a51ed6cf6b187f48a60bbb8170cd87692ef0cf085eac14da69ce41aef02d883a769223e5)
(pk 9 28 0x389c4178c8d32b809ed3736596aa00c9ccc23d70c6feab17f3a1e18c1e2e91f84105ae3a6ba95ca9e05e46b9849276107bc805246e3f9cb23f1189faa7151e27a339c6ac90c6ecb5ce4afadaac4b3b248dc5cc21f39d2496c93ab9846247d7914c9ddd31a64dd3aec17c6f4607f179dcd85c3b373643631a945351a4c1e67a11ff2310d633db5b0b98431bf89e8c33a82d1b0e9b21225d0bbcec3fe74410c669bfe61179b0d6dfe25ff1a6170527e9d9627ca1cb0f0248d96b98f2a127b2c3e6526d9e94a708c3ab367a9c36a577cdbe9de77d2eb89761ab26cdc7419d539b24b9980449012787cf217116d75598dfc460a27a34d4e4d5f57626c249eb355364ed56d740b54a2305b77acd56d7249191a63137de1a0917144c024f05678e83a19a904a6cd33eb1e06248197369778fa1a51eaa4f7a276fc9f83))
(pk 3 3 0x13cee2309))))))
(br 149
(pk 0 0 0x0)
(br 151
(pk 8 31 0x35c0d853a8a4ba4eeb85fcc0b524d5326784c36b5cde970a25e6a740a5217f304dbf6235976764569b452ee492a1fc205e75aabb943a0d779bdae925d14ac64f07e9a798a4f3e2e57d337977d90f9e5fc574d72b8976c5d53d9634d837262a0d8aecc165f934a55a3b0873aa3b94ff12dad95a97b76790142b19cf639fe574d729a5d524aecd7a305297e2059365a6c1b359ef8c1bef416a31ad96c18ed84fe15676e2b4287cf2cb27c2e9d49b06a32ed842ab305b9cf6e355ab0add917a92ec8db065d87e6995aea302d98e59a2b290b83f0ab38474a3ce6cae4ba6ad7559bc3e295fb2c0c1e33)
(pk 9 32 0x12be113ae90bbecac46f25ff9b3caa583149c4abd20f4143ebf3324e34cdc5c700d1bbc9e691d4a466c728e4f4a08cced2634dbbc69a9c52240211d1bfecf1d9b58e6755143509dc5327b4a2af5bc37afc266d20d5f4abcc36b710c76d6c97aa417e4c249e14f35536864a4cf6baec219772ff65960f711a6754678f62add7a4f0a5aea90d92429211a63336aec7b78bc7b548aaa6d54a6a552913d760597fb24514e59a48b24e252c19be4c29af8103b2ec2614dc1b4c7252f84e2355abe298cd42b707b1dc55a1b7387cca7760e9435b50f10337c610c0112a7bf2ae394e9ed70678c6671a359a5c049dc8c365d24c3c66aa49a577bf7cd66d2b7518dc9ea7150a47f0dd9424024434b024bdf88b963757d5612ad19f656e7b44bdf84d522bb3ba2d3237ba493846a99d23dc4ca330cedf3c8b663aaf442798031416d56b532b8f9af55aa15b849ed456dd2b15d8520a78c29d75ac8358ad4440855df4655450799c45ce1f6ea78277cc1ae3a4a552a35acf2b1091166d20d5f296e76e8a614f7a855ab7a7fb)))))
(br 178
(br 127
(br 94
(br 115
(pk 7 21 0xdc045447880594fbd133ed8f40e4bcfbcf278cbfbaf08b3c0e15770b3c1fbd700b5c979dd820ce5da60162cc7bf4e416075993c979dd822321a480536d7b52c96357d889b11aab4f98bc02d326c7)
(br 110
(pk 8 26 0x2d5e6c19a5a9b9369c3734cff0599c6b45ab300eed35e66edd8960d66437a7333461bce86ee3566bb8d51afe6ce35acc33e2dbb3abccf621e08cf9e5791fd810c5e046b27b5cd77137679972e62c6682cffbf00d18d36ecce1759b071f87527ff62a1bbb8374d5988cf7f6cf0bf943fb8d399c6b5a60b0a9cad6c7ef30bd46b349cb0dc2fc72bcd91ed9a8b78bcca095ece2321cc99739009ddf6cedd30a2c5c13cc6f312ccb941bf2195ecb7b2bcd3156c4e55ab2bdfce2147f7155d18ee653fe3855bf715a9ddd04a3d2567264d7928c95c43e67b341a27acf04e9e3753fd935c967ce0b26810bc75b13071d8f)
(pk 8 35 0x1624fd8fc494d9360669b82b1c37374905015f8543e179375eab71b163aaf980a07d4b4d9c02ba10cb2370562c457ee55b974c4fbddb2c49033d99dbb1badded9326b90dc2c4d9b89f8388add2663dbb0ab1d269c5e814f05ccb9b3de08a711fb25ec73973af56202ee4d06a4d980263d82cb73a5edda9d470aa4a4d367201e20b639762d0a5b9dbbbd539dd8293598558eb1d70312199c6b2960ac5acc022f45a7dcd7ab1e6ce5979e0f4c140c2e048d598ef82cf0a99c0e2233fd8ef8e8b40b5e5965e4a6f003317e8d6fb3d3017d351cff58c71e1700c9807ed0c45e197e2a3b257b4ff66476ab5e3ce48e3c53296075382ceec5d8803c95f617df80735bb9b3927b2c8c9a38def9b1c06a7a3)))
(br 119
(pk 0 0 0x0)
(br 105
(pk 6 28 0xd34e85f9ad2f545af902aa35b1dbb498075c0fa503e8f47f1394f5a4f9f462a315af5994a8359617)
(br 120
(pk 6 17 0x46290a5911864e5470bcd6593e03c2edf4a2b0a827cd6f799dd822b5099c0649f5cac771)
(br 70
(pk 5 23 0xfd7d81c2a6cb9d429a64a16dd6b79acdcaf90b888fe464f81a4d2a1ec7)
(br 74
(pk 8 27 0x39e94a4106a83d357e33eec4627d2b5c28b49296ee4a64b4207d899298817c8ce582f94a82d97b9dfa02ab6ec4addbcbf93638ed5a09799cb769213e96aa4c52b795f9af6ad6f33a85eaa4609673e535e622c0cc9516bce4780b23550179ce9ce9f268de3ff256b6f902c8c6b1263638a6bc0c8a40dcad6c9f55b2c2f82446294d00562df928781e041f3290bdae237284e5f98ac4eea173a953cff2964d8e3b56abdfc6749b1d5b46a7)
(br 79
(pk 6 21 0xd05f3a419fc4659325bf51c0d2a11c3c2903ec6178c6a9fec74989f4aad15b2c51dbc6b05b9cb7027fb1c535e14b1c4e64b4e19ea9d99299d5a2ba3)
(br 92
(pk 5 19 0x1cb62fee4265c4b3955b883a60206230f63992853380754c968c50c238ed3a2b)
(pk 9 29 0x211246cb0ae27d8475f7e1784662b705b9df2de359c42f0d4999c05215bf3a11cd97caddbc2f338c526358340b1cf345acb7285566777cb05f6f6973339754a37e4a3149b1c4f4ecaf64a51e63192adcba8b462dd27e0a044e94b2518b2d4a3a61e770a79df2c163c953a84655ba95827f9fbf24fc4b920759bcc7ffd9f35e1085f32b2ca7cf7f728897e09c14d7d9c5b21afe472bec2f8977f6e3fe4caac8c33dfd9625ca7f85142fec124f99f76e60e26073b08cde4f2c85f1974e71ea13293217c11d389ed099ca738f0846b1209f33fc52d0e5e1ff4e14e45bb2f0bf7e040192286af9de4ac73cca0a9597b7c50c6b4c8568296c2ad1e7703847f64ee09fae4021667325119fe6765e35a5ef92779c7510948189d3f896b76f51e85e5cc631883c69a8437bfb2e14bcdbb509c82df2310a6708e9363a9e8c3ece48c65ebcce11ca50d0aa85bcaccb020be4d6b72a1d0b32de6c8c49a299211c00f255bfd9c8de62e70596f433a0e4a6c604a5a71240f9d18e4acf14308ea750a4c2b1ca52b1bcb72baf3ece5f2e42fd0be7f6901b5b33a6b9c163894810549a8462767117d5)))))))))
(br 121
(br 151
(pk 8 25 0x22ab9c91887822b5a83d366f8d816e20f2ebd93d7a39ecac525cec207013945d379198272e79c4aedee733c8e09edce02cc8cd6b0070c5c9e83c6f0358e2645c21bd23c9ec47e3798c6f7d009a6728ce4823c30ca8e7b27d28c4f5b18fc30157cd8046c4549964af360ad6c2b231172a94f605b127937632743c19811737af64e3780466932eb3d96a558e15e874c2fa57e08de560781835d461810d9c9d5c4e50bd9f3)
(br 157
(pk 7 19 0x30c46a7053d9d456d75e86dd90781c8cfe7b058e2de043ea72af2504b3c6c6e1bfe6f4c38ae700cd82312c941e9b619f589f981ba58f9021b2b87dfabd665842b5e84847f2e5626ecf986f4ec19f257b73e82c7fb97ee8c15f9bedf327)
(br 126
(pk 5 12 0x64ac330fe423fb678ac0b12330d9493badc0c502c744536c1)
(br 169
(pk 9 32 0x1bf3b6a57539748d06853cd41b6a219aeaf5f2753f3d9c89d8b573043fb1ac3c14ab928dcd7d24f0308eab248ba4ea313a1e064e4f64faac33f50dc3e2db70cf2f15d3c16f486696dfad36b389af6e466b86992853fa6f081e6137199f4c7b5c462b3ffcc4fc6e7d9da1688b053280725a3c31c5ae82175ada546f31d325c35e86e0a3df67bfd2bc5b6e9b64a06d2416d3234333da4daeb57db0d361d495d3f6acab7f3254f02de8184681afc2ec264a1748feab3ef5c0aae5d64abfa3136067f691bb0d46164dbbc513a5cc97b9710d7a7f27434d711d2da8c21e18af566b8b8bb4715787f6136efa7f2079f2a33a8942d68f04e902d1ccf4740300c1ff2d3f65185f61b3d0ebcc0375456151d27920288d270ceeaa7f0846b28f2df6c2afe2693d97ac373a2864faff7e519587f3ec4fe9f3699f63aaa518b9f64695ebcf92b68f765a6dc5a724fba3695b95dbf928c22189f7f2bbefcc469e5b87eef87a5b0d864ff518749ecbcbabd391d5fc7f0acf49f03612bf25712dcad162d6f)
(pk 8 27 0xd10cca7b3f9f66e2b078289baa0607eec4df646c9b1f0cc07664d9d819f674ab986f467dbe194a4661b78ab8655a714308ea3bec2eaf0ead69b26c5a969abb3d7a91874eefd5782a9dae6619a0ccffb45a21c532d55bc9b06f64c3528ea66f6578cf8b168d621a94dd819ec6c6188d556b1b8d6219ed9ec5bdc13eccb23a3304cfc374365e418a6fd3785ccaf55aba5a05abd2c81c3a46777d9eda5476ea74d89)))))
(br 102
(pk 3 3 0x2f5cb36a3)
(br 74
(pk 0 0 0x0)
(br 113
(pk 7 23 0xd0b0f88b11e1af4045a66183abe4fd668b6dde652e08a7fa5798c5881df6160252059c8df1680ad6f37c8e98724c1c19f3ed2543e9e5b9e762d6c9e27f6542d38eb779aaccffab559b051682355ab5bfe425e2cb11f328de9e71012799516b918c2a61de92f7dd18dec760ab49e7cdea48c6c1abdfd36a7)
(br 163
(pk 8 38 0x7f26cc1451988bd4b2c358cce4529c112b60e1aaf11b2c1f44cf1545a2b4938a4343a11331edd9fd5e332af0cf552ce73faf4de2982dea7fb3165d10c2a8b5faca5a67de0eb8ad65b3cdfd91bb1307be9dc55bfa50671407a1aa507aaeb4bdab6e3b02bd9038dabe4d99e2a231f15f3b148840ab7e432c83f4d137a2d02051c3ecb5d8fc3e1a152e8fe04461b8a2952d18a5cf513b8bc67c71d928b7a6d6a0e4fd9e3b0fabe29b13ed4b832b61)
(pk 9 43 0xa8a3f3086a3ec906292bef5863af4358c79bf8101c1ec357b06b193f0c9240dbd10547460c4b27eecd133a4e29a5679279b3b89fce1b1e61ffcc2cc5a160c088969b399523f9b2e6d7379443c21949978e3f839f56e125fe894b618a4b22286f45f32193f57c52df22ac9166c0f128eb9758e618a5830dd287ca55ad3c014563906a3e64f61daa5f29929625b1c524f5152afc1ebdb10f975aeabce52b28a533f8964ba1f7f556724ea52e83df460c0db8418a5e7456327964ba27f3aa839589253205ae2924c8c0eb7555735c9b15b081ec82191bb24fcea5d0fabebd0399436e22a7b157087664f998f236288a7fd0e0cb1c8fcfaafb1d6ed7149bc1f34290d82d99dc33e948ccee7079942a574d86d555abd1acf67760d1537048abd14f28bc0694605847abecf27f86157981b7a939e652c19c6c69bf908dd91d9a202d2d6c9e7759b051686cad34f6a3b94bae4073ad382ac30bda49e9a3b214cee5667745ae51ce0aab9c9a04f6a7ab30c9e7f5783d4e2781fb123f02d6d565d329ec2a0759b04ae7727cfac1af41e174ae6d8546e5554d6199b25146ecc537)))))))
(br 104
(pk 0 0 0x0)
(br 94
(br 196
(br 127
(pk 7 22 0xeed718ece771b949cf7a92189c4196b9ed37f69301e96b66eb733ad57acf0f94caa8ff46e324d214371b348a495170a5bcd7fb27cd0a534f60be4aa3068169f9bd6eb5f545a04372bf255186d257a9b298b582cba1fd21b0a81dceb3609dc4693491cdaec7392b052d70388d83c45e135262f4e230186ce5ca6f0a82df6bd6e806626e95a6af5b1)
(pk 9 39 0x17a24eb86cd2248bc1c459a59d453064864680e52a711a2d2b51d8be31ccec99816f4b3d6ff618e37e32ba3056373b8d6330bdd02cec012b4d638dcaf361485e8b58e331cc3ee72b82f7711a9daea35eeecf61adbb931d97d9e55a070fad367af42a57639ecde290b7f0524d5ad89b4592107e5729927ea3199fc0ad74aa88b7ab040236b311119ec3edd73f10a7fb0163b88e69256ce0326d7bcac1837621764a6b836d2279a75c7b1b398fd1bf2b610d6b0f83f4be13075ecf4c238eb24ff71d2955a8076ea385a2d64a7e3afd810ddafc360ba408edfc4ff743fe9c109ba76793d476cb1f957ecae4402221b67b07d5ca018b4d7071ec46cc1d16b27e170b67a6860fc456ac595c759239e911a9edd59b95dc0b02e9f9c4693f519c62edd6081d66228b5cae40735d8272b303d391982019b38cee1622c10e6eccff1118337ca236e8bcd70d8218fad516b8adcdf2524b762b7388c0e0b3db1fb95f6c95473642e5af16f1c616f534bbb9421fd86dae6f491cd9294c370d8a65e85b131))
(br 127
(pk 7 28 0x13b249b2b45a631768b56a16d847af2b6990bcc7324851ecdc8b66908f31ce98d27a57459266a799d46827f469f42b0c73674c0a5b598719b1acaf5d8100dfcb5e512c0e398551680429c934dd96b33b16e75937a492980fda72579a69dd967f1d373a6c5637c10c476c10b06b1891a0fd3a7b1d8e6058d6f)
(br 121
(pk 9 28 0xee6369d2b89aedb2750519ebac90652b62be4bd8cd834b6234bb5bb1a2ec66af92497b17e165b60cec3b7f0dcbbc22ecc2370c6bb92990b47b1a1b8cc06ae85a1d2362d0222d022ec89ec034e2ef1aaf72b9038ee275cb80674e48bb1d797d2c2c1b74c1a2df0abd27626cf50b52d874e431bbc5a047b0716c158124aef9c71e93d9ce09a4388ce2d5d813c985fc731d8bbf327b9d827207d7019fe87769992aee4b4a2d024de08bbd731ae40fba3cc735d8dcf63310c0b3cf5d92f19c81dcac1a313a3cc0b5c4b2ba9c0d4693ade48a32c95c2e1176ee64ae4bd79f29275ba34176260b1ac94a66145b662f6fc0ecb57aa8d672c7e63cf66cb958239a8ee279d8b781ed89e34cda42be37280cec457a3132195c23a4739dbbac66c0e33f1abb0ece76265d9fdea07c6ee9c67ae36cc71b8a552750a5f5ab481c1665113b053ff645307b93c60b02f743e721d3f315c084379eadaf4b3469c653086f3d24de266311908505b97098d3f9ddd931a937ade2f)
(pk 8 33 0x7e4aab4ad2f9b2dde081c459275d8335e8ce3b30f9e434f1b0f65365d07e5737f9b2cfe4df39359cf6055db1a33086bd056c3c5c6cb634ae1f27c969349bc764d9b1166cb76a33d977d93cc0b8d69676e8102a49e43e0297d8b0a9ed96e763594445ea71c6cf37a6cad66c2670395c03f1de83f60c8b4cfc15f81caebb63a8c2a7b53b1acb0b0569b010587c9ec6a6b1cae22c2a67111792f05df1ad4735395a699f5cecc9b2d169ed8319d5019a5621df1a4b1a39b89b8de3b60f2b25))))
(br 127
(pk 8 26 0x17e25e25bb45a6304b78476659e10cad2a057aad2ec495d9d80f9a5d8ec15169dc9e070ab958ec1aab30aaa74e818100dfec7248e9811f679dd8ede9a865ba140f7a01d7cfa25e761de0acc6fad1bc8804033a0d634faa75de4a004471761a3a6030380669b277c958ecf2f516abdfd3a370c74e2bd731a3b0241408ed35bd9e1560acd5abd1581cbb53f38d38d53859345e05d286f1d810760492df929957a720b0a8a6e5b1)
(br 157
(pk 6 22 0xdd5398c6eb1c9615e9882476ce50ab94efa1dbcb066d1247c9205ae85aad234da07616f177ca77397642f0a8a60b)
(br 174
(pk 7 36 0x24e11eda4c67d2ec1ac6f855e5d9f62d325dd3100f7c08ee416e10cf97498646b03c91fd5494d62d1598a84d29798576b2168f2a5a2c666d4848b434c34645a9f1ef7cb57d02a500976df0957f645331e7ff18eae40e9a7671a30bb2722b6f81cff3eb1a6274c033e9760b6fa681c8832557e119b4b745662370fbb20546a54d39d70bb1cab8e98e662a503a6b38eaf2ad)
(br 179
(pk 5 17 0x30f2e349e67393b9f5837aaae73fa4c063b60c660f)
(br 151
(pk 8 29 0x5a8df7a5eeb95edbd9309ad5630deb898f18ec2ab360cf63d4575414da63c2add83542c75d815aed2ab3cb067b1da7d262bb38bb9d018e449634c40b2cc7af4ce0d49999963bc915b1c0ed759878c38d3e87d266701acdbb198c4df46390cdec2a05e37f81488ecf18357ad2ab4be674962cf6e277e500f57039742b1f316ff59889e4ee63ce379d9c2fe31a037282989f41a9d3faf4666d3783f042ba5)
(pk 9 36 0xc1e345a1984a2dc6b76370563a840838d7eaa445ca39b2503b5c52e3445b24abae20c93391f8ae16d5b0cf97396902e3491fa79cbd181010508f1c9bb3c91f8b6d2043ea50d03526f46342a5e0595c895f92806ac3705242c95464f6908e5d3972ec6a7cc6bf866059ff1aaf4ea943cecad75b72e101623b1ae5529c81d928ea84e36e866079134d782865e7557097e0f1b875c846b27d8d710ceaa859e131697a120b7f02067195d4acf6f8ac25ba23660ef1b820fbf41605bfb3c92ee221cf5caf72e503acdc6c158f9c38ea864ff39c6a2d0e8884871b1fd571364c798dbd3915d78aeff1dcaaaf16916ac8ccd7398c6d7890205828681439b5d92b0516834d918c6fd97d028649f7f50aec1981048209dc960acc74d7a299cbc988638331ada62c22d634d6a92e9a757e7d578e45f235a457234ec0916e7b06495569548895d5e7f3ba75099c20494bd7e0f23521c94f6a86e5cc944974c46d7992b1a9f027739bd0ecacc40ec17299284857afd90c694afe2ad6f)))))))))))),
(br 160
(br 118
(br 178
(pk 7 26 0x76b59db132cb3c3a29a54eacbd5a46b47add4e7413a64fd766c9bc08c4e885a1d55d9bc245c9d3d8ebf61b1edca9cb22303074345af6ccefb0788c7b1f2c86e699fd65a9eccf7ec06cf3968f4d569bc4748bb0914b1d7ee27f07e6517614cfb157c5dcd99ff667f59d61d311ca6964143e23a47d1d328f09cde96d50cd91d818bb87f3)
(pk 9 24 0x2b2fb458c6a86d723445c695678a66c8470b4a64fc45953ff0d87615af877d326c83a6308c4e14fac443b24d7617111163e14e6872590fcbe07e61765306ba8260a75f6b92fbb956529d2c6fd07ed796cb2390a47669352a935f829dcb23ae7ffc0d6d8a555be9f95fa90c5ec7efd9ece5c6e9937a5b79aa47c41852c55caa87c0632fed94b237ef963cf2af5c74cb5c52ee55df6db3cb2035265906f671bf4f66966501951b6e55f3f80c1554f6efb3e684c4ef29d41a63d75965f6b1809edc73667b6cea956b91d207c729d1516eaee59165959efd3d86c4748bf9d29862bf01a6ab5abefd7fcfe1a695fbedfa296ef343b85a3281b50a6176d1e297587cef2f9fc2a9ab56f826177d85df9ca9dc8f0df1dfed9eff8ba45d46f38c35cab477a41ea6815ffa6834fbeb719b6ff015ad52059b3286272440ab971caa1c69afefa6a2397c08eee9b5485c6962a037e8e488d35f9d26869379e9511a6a036a6c8a62d93a3a8067ebae908e63c1fad6659e2e5fb28bb796384b89361463bb89c0bbfdb96a524e9192fb65b687a7))
(br 110
(br 112
(pk 7 26 0x2be329fcf36f1ec0bbd63923b12fc9df25f09727eb2492f6d2c8965d3242777da74cac70aac6cf6b85b7fc45be72b39aef4af11343e0474de6e3393ba54da0aef5d8dea312ceedb552826c976b33c9de273bebfee0aa04ca75e7a8f1c7804c971e3b041bf4ec977819546d03a7)
(pk 9 31 0x1fc5cc55a1335474ead16650fe722f8fa52d81547d5f3abd33285b7e88b3dff118befad648d2b9ce98f664d58ed913a10411fc41d0a104c9fc763aaf88ccb98feee29d5a89c37c137701ce80a6a9571bcda8993a031d32777cdf9a896e536aad2f8d2dbece01e241fd8cbaaaadbb08985467020982f96c719712559ab8b7db6e495b11caa5e6030a1d300dfe76275d43a485a89834fe7b77b8c69752b5b8a6adf01b5026fb0eac5a3db6ff9c5b67949c1ee40a7617268f61354805a0f4f24bea9fb9e729d31bfa6aca18ab00efcd0fd9d1d8107eeb63b8b513338fb2c03bb6bb6d2acf1069df333fbe4b789a6f24e0a5db6c093bd6cf20de67e819beb9c93b9c817bceffb02d9a8f0de2a86b545b3ad4ea3a37869b4728478ec75e209d35d163a63b86b721315620819bb0aa9d251e22c55053d33feae48e3567217247af2e423a63fced9e50c0faa56b240691f661c8e5fe2092f27cfe01fdb74c273ef32358ceb8f710568b1db76af9478474959f798e4afd623a665ded27c9f9dd89bcc1305659d4f4d3557c90bf566a951beda4937add9fc2c6df678e82e31b94d452f56ccba4679c8ee39a596ffb7ce5ed63bdc29b251e289c9cf29da7))
(br 102
(br 178
(pk 7 17 0x196593db49bc799ff249b5db49d876fb175a8467b773478472db908d39e56dd412c62dd392365a9ca77f04a9c2825bf3c8d460d37bdc923afb3933d9a469babf22d20a07d9d521c5992fb390eb9b4d5a9d5460d2d7ee2e7582c92205648ee5e7d94b17e6311a4acc16a96b138e98bb4de78ff50e5e4ec3a7e493ecfa441262bf1d92736496f07acc4ed98567)
(pk 9 27 0x44692f436feee11d708d397be607cd4fa75fb862e4d336ea3ab1e1dc7fddde61d2353602ea4d09e9cfd65d2873d30a329d8cb66195fc3add695965946de152e8dfc612cf5eda96a453658f9bac149bff3d302d9c91354ee367c97db747b7775937e653f2e1e8446eda9ae24caeb9246375973748a5b1fcc7cd4fa6f43bcc36b30e9548b013aa3db8ed4ce53d9a6bcdd66f2d72c75bd35afec91c725ba49a7231fe8765063cb093ea1c876f1d8c4e4879b0a5eb899297773c7ca13ab458262199427798270f8ec7baf60b489fd466e94b62c434d539cfd81a2d825fdb2e91194265b329e1d2128e13a87fd31e1d275bc6b5ea6d5725c67277499d5970ff4d5aa8e15fd51b89924272932e985052ecd9703dcbed36ab49baf485992221664cd9bc7701b57d8b39e4937b642ee9d21348b8efbb7e59b284d82d9c943aad52f34e85b059937e9b0857acf319f4b3772f57ede32ee43e460ffa165c36651fe05eb6788ce4f65908d0b56a386df7365d98fe1c31e5da4cd5bad21198d6e096f3b99674ec1c767241a7a6484bb350e96636059a3fc3d9e0c735fcee17cbe5f))
(pk 9 33 0x65c18c3d5fdb3a88997486cab2566c7054d8b705558e99d2d2f0f89e8e9888be4f8416e99b25ccb2de3fe3b2e4aaabf0e1bcfe5c79b2e2aa2c9d3926b21c43853aed90e9f3fa8d4e9310ede773fa9f1c629b49c4e046487dbe6ca6add3987282753fc367733afd42d2fbf70b57e87dc799011fba63a72421365e3d2860fe4bfc5ee950f89663877cc1faa37a572c31d3863afc383766716ca6e4b499c4712ade7baa9fd6edc7c99d06f65c9e235aaaf55663dca7f99d8ef243a755423a849f826a957c6b3cacd4e8d18f0edd59be80de90f7ba6c16b44dbd37fd26a70f8a2653ee8211fd0ee92f93e6765e8b5381449b7561b49d2555cca97d24c38273ae3a55760261d49875512c1d954ebacaa3edd90f36d27f93a72b36951d56f69941a11d7eeb096fe593a8758dff659cbcd66df310e65f58cbbdb042952ed7eb35ba75b6cb54bacab97c7d6d09693fe4c5bd56712fcd89672dd4b6ffa555f3ff125f71ad509d892e24f9fc25760d590a6a8cb9add8e50492ff33b51326c47569f46983deea153f78fb2ec5cfcea9e7ee3b3de4863cf06dddab5628775e4aff78639b63a8c62650917))))
(br 178
(br 118
(br 161
(pk 9 32 0x1d0300eaba08a69d1ca2edf16c2a8baed3b14aadead09328bf2ed5aeb5b997019fd998bc4e227284b51f3bb16f56ea55cbadf8956c8dcadd8c4a1172288d76718b41059ca19d1c72d94031233df942d2e533f590b516ef9d8aa5bf145ad909082236740ee5d7c1f5e3bbaceb2357b7657cda55992dcec31286ad42d08efa2dc23038b84745a7d0a99756e5956bc17cc8e984e650eb977e9a21d38bf1dd54d32c0c031d8e807d67d0743d4f0e3762878d1d8fd50cc78655a7d27d169daac1d3e2fe67084241e1753ed8771978ace12f69fd642555d9e676e265e50c1760ef8c7a8f0a6213cc3c23a1d3a1973a87aae21daf85062a2d1382e6d98a13a76bcafd3948db1488c3e1e6dc54da1c5a912fc9bb6ebc7e1f3b97edbf69d6230321c3d56d6f881d11bd52a9a3e1132ac77caad6ec317f19d4e9e60ef876b78b403020b9489e9dbf438cbed846291c93eb43ca0845375b2280e8f545f)
(br 165
(pk 7 20 0x231ec59050b60ee47bcf63f00d978edb6ddb7dc5c93dd0c1e88b3d8c5b601d8c1c7b291dc28b2230fe507603f945397b93d8a6bf29616d5f39415965d719b5d82da8f3a0d9cb9e52c7c2dd42e41d82293067489d0dbe3dd0a6c1fc380acf9d58cdf873908b6719c8cd)
(br 169
(pk 7 17 0x1be6f9bf6b7f26da618f431feac0a71e2cae82a9b6303f97c1505576ee24c31aab2f66e9561c7b7545a1e57d361d0bafd2fa6f98b24344cc5b82af2c5d0e683ed32608181e9e4d2cb281eaaf63750e651487d6562ea07c3ed30ca21acbb83eba09fbaee9132b12791688e2b6a3a1efa6ed96a0490c541af529951d2f8a497decc7a68f9a8b40a8a43c209dd2a4fd6497cb3e65a8fb9)
(br 82
(pk 6 18 0xc101845ef6cc16fcd30536d4218a81f2ce0f9b478ce291745a45af68869a1763b6cc177aa6fa68396f9e4d45a2d83b9a070fb3c0c9b624d95722686e9)
(pk 9 32 0x8263eaa9ca584772e8b4eac4cbb820a7f14cca16c0e4e9540c0fd3f176ce0adf8ece57b32abe07776fa54ad18e0ee5c6263d350db743e6503cf3323b13ea9dd2a075fb97053fb3f8893a7120cb2ff3134e704ce7b7993eaa7f0b849776d5e53ac4fe1f01b2f79b2d2acf55364770e0e8fe7b5fb7c9e0da72ec9fabeaf45af3679495ae5306dd429d4397e15e60bfb65394a555e1e05ea8036ec767430a07891df2f2294954ab26cc828484e0f5de0b901b5dbba9cb212f3579ee6c12037f3282b7e074abfc2d5641f87dd516b7f5c5fcdb040a6456b9b678413eaeca59e624b19173ded2eb5c3f2281ed4030f29ebc02f94e9c2167a12af678eeae6989a79177c3ffcca4172addb80099aa2e3a608f9e4fcdd4f7433fd2a3b9d07508e74df4cf3b5b83f557104e526cad61c4f0030fed3278380e172ed6836e0bb3a8b838e82f80fc477349a8b61683a8a8b53f269491697652d3417f8934489e1e11310c47c52d77040d2ec3a122ef04f6c3a6f9b90b56e83b91c94c077536fd5ae391f29e1c0f594bacf6f89f5f7723)))))
(br 94
(br 161
(br 110
(pk 8 22 0x3043bb38cfd7c845d97c258fa1ca593a1f297be218e42a3b3896ab55296e4c112feff21b5256c29e0aff7dea1d79997bfcdb7f2aaec6fedd5a54df97c225dd1983c48c364505359f908a96ac4caad97bb8a1c6b4e90e2788fcc138b3923f7d6bae3959dc5be3584eab6f1fe653951a1d2fb7c3e04e420f9df069cdf59b499ca3c3a5fce93aeacbdea3b3784ee27f1ad998b44ec47e1a0c5ab314331e2eb39479fc6b43ac854f321)
(pk 9 34 0xa3a6dae196656a9d26db8c5adb764f31782a70edfcba6a3d2e66728234caa2e6ddf87c3b25b2c53936a75b94132e1f67a548cd6fd432f6b395b18f53ce89f5f5427274ec74cfe58c239b08e9c11e5e0982fe67a76af3a1e9e253f21096aadb671dc60b1eafabae55305c4978572dadafd5e138e9a5f32b6cce7f33d3b2ec5abb36c33919b1773483eb28e4d65f7ce5176449b235abda7733ead967f7d1dc1df2c774d919973a1ed8b565c63395b4eb5b1defeaaed2fb9089cadb6fd59dd6259fc32a3995fe7b5bc7f9557ea3d5383ecb83f689ba194fae7abb99c52f90aec65c3d01b321c792cbf53b2847ad8447a71f6612b77fd6a38777fb94239557ba18cbaffac2352e6cb19ca463fcb591f54d5532a8e08de9df8cb887a3c20e8e35a96118ef7e1e82f8b99adbc7f1dcce7f65d55bbafdbf717eca7f2ab7d64213b2f67b327f12cfabf1d337c4b664de2d8ecab0ada8f364665d384b556fa9f6e1c056cff1c782e4ff16139948dd6e27532f221f55f737aac7faa855f4c468709cfbb66bd39557603a3))
(br 165
(pk 8 30 0xb349974de237132a49ed5e9d1da1c62d16ad4ea499ed9dfba198f638963b0c471e509dbda7287a1df4331611ac90c7763d471ddecf75d032fcb2239a2f32164edc98e3e23524075d01ecde6721f0a51e1ca3d79ee066ca396459e50fabf7cdf2937d0f4607e8ce252bf52c594994150ac64f3290622d6c539e00e9d9b49abd9720cf667c3803accf7368722297b40483bf0d6a5a8ccf721fb212840347518e5fe5d936ca518b80f7e0516e542ddafded11a0c7a603d8c236611c9799fe172824daec7afbbd8937283e5db389c76c0629052eabc6dc3df8ca0e0b73a1c7e793b4672504bb9a188596dcd8387d2d90629106cf0f8ed7e929b296bb124ba295dcd36c8b67)
(br 169
(pk 7 18 0x1f26cb324bbb5278eebc24eaaee2d22d05e23ecd6f9bc990916b49d7135a6f32e99414a4b4d9cfe248f829893a4eaee8c65eb24d1ff703e2fa8ca1176bf7f14aa8534eb2f1e9822cc99dc3e95365e6aa69a6e1ce869afa611c9bd2f7db0b55da4c9e2a7b1ee5f3a1c5af70c88b6aa4d647b31075db5df990b4ce21cd216da6555a8fb9)
(pk 9 35 0x45544358ddd0edb6266787ec4b1312d6cedf05326a74dba1b8bdc5217439bdbe3b9aeab1697c7bdb16a0fccfb7631dc643b8555577979ed2cc5a29f6d0e2d852db45aa587b36ed5dc3ec5975e6cbdbe152183edb2582987ea73d98e0b3cf70772112c81c93cf7f0bb7736ed653d536e2d4aafcdbcbc9df71ceec625ae1c59b32ebcccf56b3b85566af4a8f9fd25ea0767a78cb225967b7c0eca5ac65dbe52dee5ae1c069d1de0b3d7ab2f0399d66aaf3116b9599a2c8f622d20fc143eebae14cfe1b4907ef68540e4f2cb7e8c311dcaa92af5aed4fe7d0a6156345adb71666acdbdf65e950bb22650ca5b2997d37b9fe8b44301ce3ca5bda779b1ac115d9d89b62dae1ff38737ca43ecd8a5ca5a6b39e5a7663dcbb0727e1acbb27da627fb40717177362ce09836b3dcaa835ad56b5e96089c381f8db073153ad6c114d2acf58d0f8999e0fc2da9c35d985f7b8190e7d57ba5cd3d58b07e686ad7b597847665d0cb297c4f3b53b3d2a9aba6598f81d27b04c56313ecc07f70c974e97ed51cb1cd36f90a961a645353ad34f2ec14ba521896495b0c41debe660947ad0c031d6dbd56611870fb3c5da1d3cba27ef94e52eee4cb5383eff438d67da323))))
(br 82
(br 92
(pk 6 15 0x991e20dca791855350b45b63bac3b8fbee2ec77588e478a1efbcc55df3bac6d1e9511bd59e0779c927623f0ea5b)
(pk 9 26 0x4a8579187e97eceb157b94b343e7ffb06b23727db382e7fe643fc8e5417b733d8b4485793fee96a916f103a242862125945ab7055a8131cd92ae9436f3550571db1bbaf659e99bea583542cca0b4b2952af3e48358528b854b9a5b366d62d890ea2d5b9f51a3efdf054652b88d67248f6f94a234d6924784f16e55d3246b66d63b88e047844c7707108f1d0d82e677bf980ebc58fd85bbf37c2fb2d7f2405e95847e97c4662643696de691eed846afeb1ce087829463f62ed90ea2d0fff7c4d9e590db89dc149be6cb4905d3a4182e96399e6dfd9ffd70b426cebed50d5ea3a1691a8b556df127639306c66087779919ae06c66c8036392bfa102afc1fd649035242dd8ce98cff1ea4f112704b41b1efb1c117b529fcca3f918572c6df1286a88d42d67e585bfb12a627e6227727a56d821d68f63bad9eb30e3fc7bdf3a85f58859dfc13bb489629b3d96e51ecdf21a6b9047bfee07f58ff032a895bc11ac2a25b6c76dffb3af1c1cae70463c354adf3f8e477ab6da994ab76bf6b9f6836797f962e0aeb37e4b3858f056bdf79875b6bf23788c4f04d95909277dc4a194a7d9cce99cfbcf1db3220d3b7e11fb84e65f1123f1305286c71ae2d29))
(br 96
(pk 5 17 0x25afc0c238c23f17499fe02956d877c555ee493fd76ddb1cfa0f)
(br 74
(pk 4 10 0x8a2d7288c74d25d6b16ecfa75b9)
(br 92
(pk 5 14 0x65df6f6b2c3a5298d46726c85b09539ef55eacf)
(br 52
(pk 7 25 0x1979d65aa8c652918410848d65e9b08e852643a1393a149d29ccb0b73a87bf09ccbcf0e955478ffa12a884aa7f9f7ee726728f508be509ac8701cbedc31a9d4ea16584df865633d3679c8d76e51e65ccf17effb713d3a65ff2e29729c7942a763c27428b6b30ebe818476da5599)
(pk 9 23 0x133a557f599b2e5020b9230f5184924ec2ccd63151a8e9d65c77d606599c89cab3abb3889dcab33fa8c11d0a7471e1e65eb355364cbee2974ea87f633ca84516806467f53b1f3c238a523284d617c7622018545a11d1a0965c26754a0292a39fd4e5f8784eb31ac8d0551b1eadbb00ffbcbc761db903e9c23b329567a4d8efa45bb6df05b3da591897693920175aacfe79851d94806dd36c73ac767f5be58591483e75c8e8276c75518d99495b8066c5d3eb2c9411d0efecc73fbe85f8be3b2c87ad8f2492d92e98eb939650acc913d0adb975187dd6cf3cc8cba674c5955015a854f73672fb1067f0d64d9dad4fe46fb3af2cfa3aa3474504a40c554eb2c8c3e3a6019d9efd6118ec5244aae5be0ec0e6c750be7b39559363806509da946b5bb7c9e0eca7acf35fd896bb54d85052aabf79b2ea30224ced9e951fd4b5597f6e1fc0d5285c8471cefb1d6434a319eea22cb11aa8199614f4c03b18aa9a1f39626c711148186b7d99a70521908ea17d84e31b183deea7639f5c76e1c319540f65a1c3043c8dcbd9ecb8696f02d2dc74526c81e55027a62392286060e89c2393b9953b6d2be3d))))))))
(br 157
(pk 8 23 0x3aaedb6019766dc5799b653e35e9bf367d125ae15372715edfee1d80dc83c6c9b5756472437464bf340f4ff35a9562a33fcc7c3b7232cedf56e3787f7c0bef39234c4847c0bfe1cb7acc39beaf2c88c537717a037b9b6760f79a6ce78d899dc1c1f08dc83dff659659ed7dd1ddaea31705c530ecf242af6598f569143fc557ef89c1b3bb7e6c18ca64e00cc6da43b6e8459dd28c5e49bad937d527b8b9cb75a2dcba6a1b2982927ecf171d0074d4d48ddf43c57d07f87b53659e7d626d169136f80627390edbd3cd4a9edaea327b8ccacf09715b9742a1f01a6aaf8ede60f7afd8a107669f6858eab4d9ffe691e16d153a2d5dc09d98ee42e34cea38d5aaf1d0da294d9e83e7db9dd27436173780db807d488ce5996d80a2d717dee81c374f2d)
(br 175
(br 118
(br 186
(pk 8 25 0x2ec52310ad54d097110d2f82e8bb6e30ab7b6cb09f6b1c067febc776db8c892fbfc34e4ce26f36c342da7406e51fe1e45af53db95f8b37c28eac586c45be728ba8f0d30adfd0f675b8ec2b6d7bfb66d852d6df1f2d643176120b263383d6b6309ffa5d5aa4da3d636993f42d8d8ea6f8796417741b613715bab4d2d9c2e34dd32f4ce54f148556a2186c2dbb9f6ffa6d3a5d80c3e416a9c2dd5034ecb2f323821db947a9def85244e3cf02cd9fe18d3436070684ed9ca2e67b940c170feb01fb61b054fbdbc103f1f57bacb23064e34bdf9a6087436ebd1e3fedc1d7da7e6dee9b609a6a548d0b964643feaabc67295d81)
(pk 9 28 0x6ad9f5349e123be645a7046bb0705e5b2aba9e7fa09a2d4d7fd23ca59df041d076787d2a14d766de38ebeace0a55ed169a94d3a874d4a8345b114ea22933b93c255a8b50ee20aaf299f58e13bd77d8d04dc19d08e286de16dd048d0a6d9114a6776787c1e7d31976a76346c4fc0c6094f3d010bbaa48f3b67a14dd4de870905077823ecf00b1a1e2962722dfb24c8c8bb627514135a8742aaa3b03f51772a156d8d032ed2d8eded0701f7c18a2d6593dbe443a172ab6c97a5f2784a4f1a67c731a030441cf61f097f82a2d11b04276fa7fba62dbe6f8db3d0ec74073181e29171fea3c2709d298db161f2785bc100e170d94d6414c430a9edea9a290beff280794c8d6f6d976174380df4871d93f14a84270b9101637ac18d45aa75dbf55b5582ddb1c74c366c9178b3c460bed84825c4fba136582099d282de871c69c4e13f6cb04369d091b2dea865055a07baafb7))
(br 110
(pk 6 18 0x298e88817c155a5f554f05115a604ce9d12cb58fb3c97c9fd63aaad6b5a80bb8ee73d26091c5075b385e4e878a6b75e0a45c74e9a48886e2233b09df)
(br 112
(pk 8 22 0x763b60854da0cc51b1193deab309c887614b3b74b6c5bed8d53853366ffa9da3c97c4486ccb7c6ffb553d5fa0f2caa83f6fa9ed43e9508d6e7653ba8a12e9dd97826b73bc10de4450cb2cbcdbc68dee9ff0c1c6a85bd2d9ecbb1193f04f745362d2a14fcd4f89815b6f50f976aa06deb2d96459c127e6b6f84231a9c219d8118d505423b5b9e429c52c822696317d80adc3edf2a034d82bbadf31a277a93f377fea71d)
(pk 9 32 0x4bf0502d211e46b5167a696d355793bd6e33b053c85b539bc74c0eb3635ee19c0674847b320a3a6b767a7133b325db131776f8218355764696e073411d3332af5bed9d85dbab3d53bd5b4dbb30e982a72980c42a8e55bdb65d8ee2dd8f74ddb029d6f8a2df4a478ec238754e9d599e4da5dd699eb04c4c765ccf231aedcb98f26c285b7b86b6f031b4035ade60714dee104f263bd11582deff8deda6ed76b30829d3ca6d4e69814af8afa1d8cb9bc0f9d74965d62342d16b22596b9060e09a2d25f51f6cb5fa846cc7de92cf6d4e23e500e2dbd825bac9fe99a8de3587cb27bc1395d73402d348d8dfc7dd5613557a5ebb6140cbddf76b59bcada2d25e7b3ee6805acbc4e6da2d1b7ee25fd8de3ecf07d0727eb759b8fb9bc8ce29796b59de816acb3ba06b0a1911b3231a3d0ceb70b5e596585cee2ef80669af1263432e6d71096a26cbd356586819b2ab45aad2ed5e4acea9c3c2d7ee6d85fec735a854da7bcb66ee35e6b323469db599e497aae2d1fe270368b5bc28362ccd9d82dbd9a669eefa3ddd617715386cdbbe7d5bb05bb7b141f27))))
(br 118
(pk 9 28 0x29beca9b45adb5e93c08e2945a6f86d7d8bf55096e2e22c44ea8aa71ec272a4ea1394f3a0512e2cbed4a7b182a1e3aeb83ede60ad70e4384c1fc5c9e2ffd93f07c8b46ccaaf835ae150bbefd47dd3bd76c4fd5f54efee9354ea2b741a16e540d0dbd57e9a889fe0f2c9d53a9bf307c3a9a7511eb15f5962c361f4abcf1a0b82fa6b2e0e8f88b5b51e4ec6fd8f63f43f55477afda787f93ce9bf8b13cd0c263993564ff0ea7fbfb16c683f71a8e5909579f61e11db312ae4ce2ee7d93a53c847db057ee252b72ec071437e0853166d99cbbf60f19ce6bf2ceecaf14a0b4ba151168b2ecce030937e2828476ec64d10facfb3fd26123108217cdfdda749deb028f9649e71dd1ddd406ca2ec192aaec28492a731fe0aaae5c62eb032a8b954433602b7cec0a632352d8de9)
(br 161
(pk 5 19 0x21b909d0f8c1e9752fad4769ad70524fd363bd23e957a9bf8b348bf141ec6bcd5f)
(br 119
(pk 8 32 0x34c8de0aa5c67b57a4951691304d35d2e35498f4f6e25909557bbd5bac156af42bbeb521c87df1f63487f321de47f80e9c2362ba892a743b491a9aaa18d84e9398c6f9dd7c8734c35a1cf3420ee1c276faad269387cb263cff556d0ee76afbcdeec6a9df40d6da039251e8ff5a8e6cbc55082734c36c3c9cf75931e8b4e9835fbb05ed555a85f1fe34db6bb349d30d05ec3e305fe7b4951ded5aaaef86998f1d3031cd0e1dbc9ee8713a2d3eb641121a2d17)
(br 186
(pk 7 31 0x24e2edd93f04d2abd66582f690990a52cbf0b9ad376d2605eb5a6d733b897eb255f73ad35263e7187cb2aaf6a4d99a3029886628412ac149adaa10da8edd8646b18a94ce7f4985d5b3a0f09)
(pk 9 31 0x32ec781f5edb2ec74c44daad0ef76bd3e8eaf71daf4fadb8a1d5bddc6c9da70534e2729e44c297a8d6aaaf5ea685b3784c0d81fe0b7c3eb5b78c6d50f6cbb8dfb8d9132e87ddc776c8cbe11e82fb757f6a156b83e3610dafbe7bbf477229532a5fb1c907374cc95a982b1fa9d6cadb509d80dbbb7f75269551aa87cd0dd7c4c834cb1a3ef574371327b58d971cdd6656d8555f96c6b9d7d4363be643b1f0ebdd23d2820dd550845dd1b7afe8d73b7ed7c696fd545809c934310d2d93cf4c452fad72f1d654fd13b7d646f1db7c4bf25be1f7aa541a96c32efd9295743b54e8feb2d163613cd0df77927a667a1b6f826cb837ba6506a545b09dc135f1bbbe3d06d319fc0d14b19ac13509e4d96f9a607e9c840dfcf2078cb5d4ae5e48be1d6d8428a633ed38823f2c6823f22642736bf547110f6ef226551ff50c74f2476d5b27859c691324fb52c62d81d928b9e94e1a7acab1368b2bfbe5207982ee05a73771a16dbe2975a6ae9c38299134d01b04eb14c50ea909f4065d34b6a70b63a248e9245f3eb8994a974c92b32f8455f4f1671306f45affcc775517))))))))),
(br 118
(br 131
(br 176
(pk 8 22 0x5d0ec8c4f4be7b0ae1110ec45c8460e11a21b2c7ce4da0b42e0f510681c46e7a72c6d0d9f5f33e5b3dbfe950d9fa2a2ec88de9e484e54285aa90eba89e674a8755a798a0db2cbb1dab7067b88b3c2ac58ea520d6399f4e7bd4d5e4de20a7e857090b6be0e83a881a4e8bbd40ea9aecf5616788f131bc6ca6738f61a0ba6fbb1c53110cabba982b44c1a795e23cf13d37ec23717b85335f6223a11b9d5e10584de34dee06cd26fa8463a1b03ef)
(pk 9 30 0x17fee1c838ec3aff994458308ddef6afaa4237783e9c5791cdbb2157aad72c93cf0519646ec9961f536d8ea72cfe70476ec27f67f14d3b9eee74d137dc9e4da203f3869438e07c9c6305389db0a6a395a6c4d849f81f5f39c28721b533bbec299cbed360acfa729c7517bc1718327bde17c631daec510e69e87dcbf9a77aec0f6f3de479fe03fbf1c49fbc9c67e5c72fda98471407af2a784768322d3eccf4dd3a89cb56c213b889df23d352424f597a75841303374f63967aad835a93c9f80c3a1aa9db89ba75ab3d3537835ceb7a901524fee2e27a4693f0548f6a262867f68fef26f3a2b8bf4e78b41354a74a5abeb795075ba173d8268beb5a16b26cb7df4e53ab79c50f0a2a5b0722d63c7549c425b94ed9a10f74f3526a349e30a4e07a72d6b6be3132b5d2c9ebf93e129832c79d0e9de31ed75b5300de7ef4d4532787516b7aa4317879ffe29c196cf7bfefd17c039d70aa6633ffba01bde31116d976b7e7143cebf0a1d76514ec3b6ebc94f96360faea9311a8b1d2ab701c34070dc5c2cf4ad0f013034d5b60d87b7875524d0da8b76150e84eb74a93ea661fb1843c459e2f7a1ed9cc7e4414cba9b74c23cbbbc2af529))
(br 119
(pk 9 25 0xad05c507fe763a66c883af80fba374883d47fd12f54f3bfd263bf125ccec70b84edda7493a38ce978ce209ce9d275c4ed473733c7de7e5c31fce62338794777d79522eb1e6745aaf078769756d58dd072ba8e5a8f825dc31177a9c52f54c36cf33fe819de0c9353891f9b7679339d876971e6a44bd6b2dd931c483fda6e86e2e533320370ae5ccf6981ce9fead49a4eab65e133201b2ee325c93ad43b0ba1847ce39f0aac9709c2b6932973a0079ce7223200e8ec749856d96a5874cbcbcdc457f88e012bab43cef3cdde1b238303d831fe4603ca95c23f5088d846a6738533fe8efe732de6f560c9777ab48d11feef08ef68a622ad3c9de469355aa4ce1d666bfdce2018dcc28a9d3b224ed080abe65d59ada5e01d68468b54e11dcba5b25effabe2e53bef75bb0dcef44231459e48b48b52f3bc8d5fce559e4f7af2989080d8b4ec836154b97296c1a8c98f6864dd8eabec956a2790f1cf858edd33ab423f6a2a4d5617cabcb0abb)
(br 111
(pk 8 25 0xc2dde70cfbb1682a89ee5338d9eaa6754a9ec05e6d73fc3e7f05b4ce72330d5823171d074c191f786e29abea42a79c0d2e1cb2f5bee9314935eead67a2ea92781b7e279184672c714d58e78c49c5c29b7bfe4b81c74abaf288066a4ded5584db9eead098010da9c9f847fbbcd25c524d72125bf1b18ab653ba5826a202bdc2fe57dde539c8d92e7beeaa79cef4be124dab3b81cab0a9bdca8ee7fb12a5703854467773f78faffa9c37ba63cd4208fb5f278c6394bd080dd6e109798261d49b88ff10e0c4d378cba595c9ea39ceffd0aae1f6c09ab30a824d4f29c2b76399d5493689635d2aea607a11d64c2722a79a9e8e2b40e799a6f4eb7552953d975eacb0ab2e0554f8c9bf6719848d5a593382611d42b7bf28eab4e9be1c65d4596726fd9)
(pk 9 36 0x2ec11c73ccf5c765dba03de847880eb255892ae9cfe14cf3a771b077e55abad54422bde73dd8e03f68cbc894e3ee71bef42429196a3609a905f5f9ec3602fd6ed7a67714bcbfa39856abd0eaac766e31c41a6a5f94c75ee75f314a883a9af7e35384d0d235a81c830b609a2bd59e86f08152edd1842b3d0b6dd31eb497e70a45c5685125681d26bf26f19fef4fd29f9c0861bd50a1c284a789753d49ee87b7db014dead3dbda951d86c890e2303a9c7424a7c599f5208ceea603ee876bb1b87d0a970badccfd9268885421f1ded1d04d6bdd4eb729ebd143b4fcc7e26c9eecf4f39c5c53892905cabf7c2c198f3a5583be6e73103a240c7396049895d42ad5d918b19ced8d9ec043fde5fabdcfba75441f92fc732854ae9abf58d5a05b5278fd1db9033d919d94bb2c317f39e8e39772de4ccee2291ced9d97b93f098b098463e0b59d0bd97b402e5ee035b85cb21f73ac7c650eec66709bb06ff))))
(br 121
(br 122
(pk 4 8 0x9b1d849ca8edf3eb9403a9)
(br 160
(pk 8 31 0x23f3439d83d7b95dae7554a8ad55f51cb2b772809e52abd60dbea735e29168c1e13851e319d43ee990df9af4699f52dadd0b5144e8da883d8b7d8479e575a8b6718104cf36d88ebe1210685dff4d56a45441b5907845c9350d8f9ed9f4e311efd9ecae2985bdfc200c8c041fa307b957a09b7c9fabec1a5774fd7188c67819e5c5ee1ff32961c1fc238fcf6c5a8fd128ac6576b9d83e871db6dc6041b7fc04b571d14db3cc23b01f9bb282d0a456d8ed636fad4b50afe512547c3c233df28061d8fa1c4c924853221f5a8462412b2cf0abcf1d2cad545c95c22f6538d85919e5ef)
(br 112
(pk 7 23 0xdb51c9e367abe577dbbc22078fbbcceaf9761bf9b1f9ce772123cf6ca69b1466122a3d76563f31ac24ae793cdf56a5973b7c8ca1110eb3cae3cf08c646134e73d5a42b4c1ffd6b6258a6f567889760ce3849cfde7e8151caefb5abf825365d14cf66f138bb077bcec12dd58e23394d8ebceb52c80f58c53755a994b34ef531c4b3d1dd1)
(pk 9 39 0xf7c22997a0e3b364f2f507cdb0ab1963c3465db9731eec964ff08ed985b27f8a58f0d5e2be16f4a365e0611dd09228af856fba5e1e70a319a76be8b28fcc2ef0e797a52cff51d56cbd2fa55b6cf2e964ae08d1f99765328ee41955a4edf67b6c6ea93b28c3b25d3242db3387f0858aa86dd57dff57849b20350e38637903f870636014323672db8af561f28db73e16b87d83397fd52796e87832bd14dea7b013c89c072fcb1b7469c5f700b8ccef763bb38667ed9259e24df6b87832bf5abfe1267c1834cb7c1cb5e35ad3545a36e4b557799868a761154b97299ee0f096efabedbc37c0c8524b78ee2f183d50dff391b7284efb6ea9c754429a9dce461ba3e46023b615799deae56d8b81d72a303211ab08d191848475c22fea52bb3fccb4c7cf651fda9c6389e7049d2fcd763ce8c6cc1892df46e7023cc0e9d4a9191a7fabe92df67a9d6a121b0151dce14cf0463a5da888f9f2f783203976f70b88c119fea387fcc2771a8475ba0e47c1f7cef020f86c4b08e8b085dc6b56e8ff025d8378fd47b4c190ec0cbb27e7509d442eba73bccbb14c76c2cf11bc98e79ecc5099b))))
(br 122
(pk 6 25 0x1f5113ac629d188c4f4d9079c84706ba79b7d9fc5279378d33d8a9ad6595d2656c913d28f1a67737f28238cb6f10e1197031be751ba4cff270b80ef455c9127d)
(br 112
(br 123
(pk 9 25 0x13ec588aa69aecbfe57515a93cb209b7c7b0c7e6051b2c62b93408886ea67526efb9dbc6d0e3c6ed40a1b74b5b9b21d54d2a7b659b8d90a61df357c632906f09811481bbee353b9de63e799efc6a21f4e9b25d94780a9c6e6d3cc4e2493450de0c49a6b78c618e9de49a6b9bf9d9657112a797bcc521d0392451e6536f6ffa892ca2236c4cb1f39cf2dd394e9e39f5db659afb479fa9f94fff04c23446d97e533dd3b0cc5d8c1e93604c5c96b97e47e611fb0cbfd0dd380ad49eafbef7c7e8a5b60259a70dab9aecbcf45ab6c093d4e29519a056588cde52d994900ef97526cf4ff8d8f8790da68a657f30849fbfe7d5b88b3d2c75f6fa48272a126ff8c7ef9bff454edb2fc3665220bf631357ead49e4622db07e486dbeae5fcd0883637b7fdd4a0fe5bcce3b188b6e49469c093553fdd4c79f1fae1050c34298a5479643ee72fc48a3f06d6c29d09ce06538d9eca1fb39c528a04bf1b81eabad52fb7c9ea737c480c0a36593cc89698f9cef65a6041ffb38f3cd441a121d60cbb5b9ae6e030a75649d834d9f75b30e84044124b7c32f32b832044423cb764b21f6f3cdce4d02a2236587cb2fb0fef)
(br 119
(pk 7 22 0x1566daecda499ada4dee1f27d96bb55e136ed4c2140208ec7f332ea1096587c14eff4043eab5084b2dd925e25a4d3a0c844f5de0a3b36d1c3b7b8275d8e876e5de4e71d98fc8c7165c89cfff0f247840b4707818f701ba8ce9aa4f38ed9ead553658480d1)
(br 159
(pk 7 23 0x2e9a9c8b27bd4a6d611ad6e033be6815f423ee4d5765c4843ca10194a24d93e94b868f47a6760495f6c121512f85a59b633ce89e6c18f9deb27183f2ca99cbcd4e296120d264f11659643bab2ed17b20f98f4773bd81f73b0dbe1e037903be614bdfe6779a74b227b3cb2d6a595167a753695c9edff5)
(pk 9 32 0xe73cc0f1b9a49f72ed149e37816faa67a6e35b814b5031992c333806774a36926dfd2de3d1b737bc0c851db0d159ee21df3a4ec64904d6314c437b00bcf42f1eb8c767b3656aa3d74b25837b6f39ceb7db7b890010ade46abe37e0ce70314c6f128a779dd086edb1d8c83df6c2f3a9ffee975649790c6719efce77197a779852e9995de3e58c1225a842b8c31edb066ca2817bcd31ce0aafbbd4e7781a2aa63b65f1d9629013279e8836c9558a52a79091da2a8cd77f646f295fd641b718080d0bce4f07617b2248cb9cae832684d8631d86e31963f2827f499976b64f20dd955b0295c50c5238f0bec7a38cee2a2936ed476c93e4d09f9a0694e7017b06d36d419259cf563a5f38f9ceb2147cd5173bcb2d17092596e727e73e11480ca276ef0f9106b5b8f70f508a7473685f2ed57b637515a88a28ed8e593df9d967b0f9e4db120314b9))))
(br 160
(br 102
(pk 5 10 0x3fe6c149e1f7daadde3713446493cca292c86f2f39)
(br 120
(pk 3 5 0x2edd710514c5)
(br 113
(pk 2 1 0x4929)
(br 98
(pk 9 27 0x11bcf6cf6790d86d9f4354e791ec8e6963fd1365fe31f47c02ea0a1ff3465443cef7211c5658236db8fa1a8cd8ee9565a743e0cc99f7fae23b853293d34db3d919bd7e44b22795dffe6db5685dae29289247f912ff5c1e27ae9643c84b1abf9b7926be49d5a291ae28ca04b200a7bf4af34afa693629bb4584b7d2fcdc6191b9e4533bebe02599132684c6f1f036443e11c925bef08cd308f36032de9ab6dae1b93be3c86404b2df38f6fec29995beaf84846e5f11bbc1a02cb2c87e9c0fd3b6df61b71bfefb4651118b1a8abf257f34f6770f8dd96c73e94bded1637854899bff60dffc8a9f9ffc19cdb8239514c95ef28b2847ed356e11922eb94b62b76f5b29f7c9e32e8d64c193dec5fbd9752a09b7d243ca4eadf304dbd3a96c7d0d3f71c3249cd6279e4d3036dc3c95328ba234f3d864fb596fd7ca72cac65394c6c9a4168da89c9649eef77e5)
(pk 7 22 0x1fea3053fb8a5b6da5537cc134d29cd746236d9fcbb3cf94b3244da36d8dc5229363e0fdca1b394d3da49641bdeffa6aaf9149f12dc67f7d9e4a32363829ece4bb3643739db2906c92bbb71fa0ae52568c7be42bf3f8f646c1c529f6cdeffabe1b06ee8cf4a0f097364f2ca69e5ba9d397d83f460c9b94fbed7395eca3021b37c507a955fad)))))
(br 119
(pk 8 33 0x6ce722a74949e11dc8c175715fce0452d8311a9cae11c7d428169730e8194be1b31a47a42c1bcd6392d5b2ec53efd487703c91739c4e1b94cdf14dc8443d0a7f649f18ee4653ab8a5837ce3e58cdf60dab785520f49f8a61388e6a2d3df2ec2e31bcd52af09c177fbe8298d8e71b16e54e7248165cb607f7ce54e3a1ec4be2eefbecbc3737c65a2d05a0a7d5e87cd953b47f39be05834a9d52dee807d5447f87bb5a55ba5ad0632e5e0a52d8351dcb698476c1f01a307d6b4fc22e70fc1f14c91f53ec1fa36dfb4a1299eaee5698fe652c360e3b81e883e22b1919d0c46ae0fb9e48951fdfef8a65163a645e8415bb242fd548a3c755e27a57c47f86036e505ef49e703)
(br 113
(pk 5 17 0x14c05f617039fceeaf39c28354ea2a1619760339ef)
(br 178
(pk 9 29 0x14fb60a8b4f6418652f964535fa888d24abe708c3a1810d53bef6c6e078f964ab6a2118c81e11edf3e10a3f43038cf2f87b99a6d934141b722351c440f73d280e107d5b87698463a0c20669cbcd3a590f874fa230fc19830511aec5b87d08de61ed8dcbb5692cfb031482bf991c5032116f8516b78dc4b32f7fa852421ed82845076ff3d8c1aec65694c8c418351687e9c2258d4f843e3622d07e7bc2654958c45bf7ce4ddb0212c143e0f11e1963591e60db1a852514ff012b8889659a21183f2da4edf069ec6b3eabeb72c83e3607a07063087f9c0cf685300d8d443ea72cb7fa594d1844c232c7e15b51c367b0f8dcb202df3ba9cbb07bece72c2bf9ccbb66d93cee1f2365a88a71c2b92b349fe6ad3b92a0fdcb7c4ffb029128ac9ec59396f95af67ff39ce299dc1e590696f5abb3ece4de064d493dbedbe0ac19486fedc514d380bf9bd708343a7753976c32c9ec06c194f975f0ff14caec765e103f0672df1be5)
(pk 8 29 0x7383e3977f06597fd32142d68f4b68b403632c6d77384156b1f8c9e4d9526e8b31dca7773a55c8b1f395cee485ff034471fd7e158eaf2ec6ecb492787c1cdbc3c21fec1856d2af5050af3010de48dffda700ac8fbce07e4f2bbcf946d468c9f9ca2e0db93b8ea3e6f92c5906f8df6775387ce47429e5f798d83d6b8744b06c7cc1f1a55f6a2727527f350289ce353b0ac617c4b053f95cee72f52329ef402525d8e3051b0eaac4b5093ca134c6cba807a59c84eaf20c73caa21711af76c0dedaf71e2858caddf9385528b5ff639f46f7925f0368ba52480117492cb2f7a95f7c2377639b23ef2b0601056f7da5b2ee2a8ee861d1963e72ec3e52e0cc1ac6372795d5ad6f6dff2ff2ca5419835937e8e58dcedf08357858e49e55e9e5bb5f)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1.result

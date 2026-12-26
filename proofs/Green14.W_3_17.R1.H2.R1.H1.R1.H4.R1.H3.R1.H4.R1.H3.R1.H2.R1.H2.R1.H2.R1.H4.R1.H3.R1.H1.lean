import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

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

private def cellTable : Nat := 0x40035a000807b9ed800264000fe001ba7a9e93d6f41ec79e000b5000bd3caf21e678e00183000d980016c0009e000430010c8000e9dc76ceebb5000e73b2ec1de75cefbac781d5800271d474cf0ba5000bb8005f40034ce7b9c741cd3a2e61e272e000a9000ee800759c871e00034719c58001b1c470e00102709c1392e040029e000ce6f9bd37ede40025e0004900100800199b86dcdcb6c6e9b5800359b46ce00131000bc362d81b26be000b70001e80087c0042cd5b550010d352d4400416000d0699a534ed21ac68e001f8689a18007ac003c4cfb3c6819d8004399c66e00092669998006619865cd6b2c6b995376ca1ca64e000df000a5322c8400176001886398d31ec6400156000e2629898004fc003aa000410010830ac24003ccc1b0500037302c01865fe0008c5f97d30ebe1885ecc5af5000c5800321785de000ef000b12eaba1765ce0015d0005e2e2b8400356001e9000db2dab616e5ae0019c5a9698006940024cb3acc5a1652deb217258cbcac4649618005ac0031e001a05795d2beae40017e00172569592b6ac40030e0007a559558001cc003b600031000158000a15053e002065394d800014001b20012b00007292a414a51e0016c51945296a214c50ca8a8454941800749404fca9a7d000da27a9e1544ee000cb000752729c13a4dcaba6d000cd800631344ce000da4c9318004a400392000584b92d25e9640010c95a550002e8001a92849e001d10002f800814004120002c489212469040008c8fa3c4911d24a8e12646c94a344c119800294001a48ba2d000c98003f91444c8aa244611126a88400166000f1000e18006e4003f885a144310921a8410e41e00097000b220a8210640e00147000b420280400172001703f8fd1fe7e1023ee000af0003b80007c000287b9ed0010e1ea7a4004060001a3c8f11e678400428779dd0000e8008940041a001f23a8e91d6740ec39c769cd000f88000d8e438e00038388e11ca700f837c7c9bd000b01ba6e4001886d9b5000838005f8d835e001b10004a1aa6a400160699a4358d11b2680fa33c8799c580cd80031c002e865995000de8001a0c831e0014c318c5800550c430e0019f000d4800208c02fc6097c308bd1925e4003220009e2e8b98002140035e000782d8b516e5a0b82ce0015f000508003a0b02bc5895c2c8ad176564002a6001c5000178007f8a829e001c6298a5800180a428c5494500032142500aa27e001662789d80065c002804d93500045800154000884b92c260958002689424c4c924270918003cc002784791d000ca8002388c22c4691500010800064001f6000ac2188580009c00024419042108180002c000003f8fd001140fa3e0801ec438f42207980009400442002121d87580083c00010398e41d0718007ec00018378dc1c06d0ee360781ae000501a8698007606819e001cd000858000cc003ec318c4190618007bc000942f8bc1805d0ca2e06616e0018016859800224002682b8ac160551122a09014c558a50006e8003d05013e000a21384d8005140026600070128490962440026e001cb0003108a22400120218841184108e2004c0fe00143000e08007b4000ac1d875000d10721c03c0de0013a0d83507a1a4000ea0007c0c831800298300be000c00b82d0661603e0ae0018500066052144001fa000e6098258003082408c13845000a48006fc003ea0004c0781d03e0e4003ca001df000118000401805e0022c058150320a4003c009825000298000f81003c0881c0680d0360602002e0016e0280980055c002b40380c020050420202a00c2880433001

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
    ClosedState (140 - 7) 279 (0x40001100400000000000000000000000000000, 0x1004040000010000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x460003100000000000000000000000000000000, 0x1004040000410000000000000000000000000000) :=
⟨(br 149
(br 169
(br 121
(br 147
(br 152
(pk 8 27 0x387e29f73bfeed9ce76ffd36f762d39e26317120a33db4c12825b19c8ebfd28c75fc133c89d522f4c5b70f1f2747f00caf76dfd0635489a28d5fb0d1140d3b09bb7481c60b83f83fb9620c906453307f76e0c629d63bea68ed7f06ef88226b98321fc836fbe88a3303cf2962f37d9d8323a3e0d3706ef720c96267141a09f6bac1c91bdc969b7689b874fe9f0b6757b6c2d31d87f4d19627041960c5b6abb916621ee087fe105903237df4471fb69b87065f40340c8e4184fedd61fc7fd3baa9bc715ac7b49d3722dddbe3ebcb89d856a3c7d2719ad155)
(br 103
(br 116
(pk 7 23 0x63c3debda73065f48b3d9bf8307c9b829f4c9c3351d6a97b3b2bfec991246957b416f55ef27f85ff05c19254216f8ed39a09d6fb03c7516cc9056aa6d3e8f9b8f5147a05234d854778e459ebb4450a9ba5)
(pk 9 26 0x8b27de91c8a465963dd31e88dc51ec2664f0916f7d53c9059f529682d46f740f638cc263d2d9e1ec5d966491f09c138ce6d527deea73cda95f745c5b112299d366eee389d63d81e464516d1d658a919a65e8666e423f81c87de82cce0cb55eea65368d7e37ff93e77154ed8ed54db2b1ab32504b566f3a25b3e791999deebd9285cd92f596b879c5632e2f740f587232f58c91982d46cad5abf81e465967162daac74691539d788a1cdecae1288d3bbdd171ab2560ca64277e2d9dd1dd8f3c85536cb324f7fbda25b16ef62efa9f23e3382d493272f58a947d1d4fb844672b117fef4e3353a42198e2f691416fb8e7d2651afc669b22a2b7b99c4c48edd3713b41446edaf338cef2d51317ec397a9970e826abba69c28483399de0f7da758e12ab4c95519866237a762aa76bc13da19ab4aa36a38d18323218b4f8ada1476385e91a3e9a9d1dabdaadd48faabb65a6725a663cfd9dc7170abddaf596338d41bf08cff42ae66725aaef7eb1))
(br 116
(pk 7 20 0x3d70887e8b29b662544bbd9f4be3d822ae38bdbd3b088b7881141e2e1b31f495e92c762c32d2c57163a082d12af67c99459ed28f5193ff64f93f8e3d8dd14553d2fffefa9a3b230b5399aaed82d2fb624f82faaf185)
(pk 9 26 0x13ab311e3dbd622170e5f3fd6ba2d5d7f239b439d8fda7155c244f212a49f40ac7a6296539247a0557ed0aafac5a2af1ef0cd8960b24bb89bbf1e81a3ed4a745f2ab5ddec716f2283296df3931cd5556238ad56b95f9df71bc4ce3d12c94299b26d7e65b122c69c265bda51e8df1c9684a965b39d248d670974ecb11479248afb5fda285418da629b214972d6ea3733bc8fb36e76b82c92db9f05174b24bd38add53ad11bb7cdb3393b37a412d2d4d933668d36d7b9f33b52f4ae0519b2462ec5f40e82e268c7a09afe4b5eb44af164908f451f198a489730318c7bec3de29d478ce08c7b55a377d69f7027ce693244d9932d4cbd16c13e20602762839cb47b3b4b68e9b78a5c4cc6ac578d13ed2991ef14781ac56fa3a8c037bb4a6a7d39a08f69b68a3784a74b4d78b715992cb322dfd950cc2cd54720fb84be2722b6da65910c970f38194e134616d9c6d198dc8e6ddc2311c1130cf484667f3ca6505e8f71c99fb6271391ab638b61dd2d2b3c9efc2fa153391b363d9afb4af91908289))))
(br 127
(br 117
(pk 8 33 0x378f00f497f366c8359a657b3b679b288ca0ecc4a056b483caae305657c5d47b3fb4afe20ebdadc79a792018b4445f6c8566cc55addf93674150be073611c557ec1b55b22fafe1690623a669face348cfccff4d0b45e226d24b659617016a0d3f8945ecefa8cd24dc782ebd86f33da79a6c4892ee1b88b90c37edaf62fbb53a493bb90297f11b3acc5f08c6b2a7fbcd0a9d36848939585f799a795055949b3ab33fcda4d6923fa06179a68dc996356169c9062f46bef688ddc19a305f7)
(pk 9 27 0xf322b21a11e914df1c255e9a2f22a9f398681a2d29cbecb5ccce17b9c7b3e46f36249fa574581a9f658442f8da710f842fcab899502cc90606f6c9246b38698918757e753c11728c9f1c9159b10cabd8f68519f17097e8734996d77128844221579ca687f5ed326e1aa7a7c928b69a7f33b7cafaa2111e3cfb7aa4ac0c3f43439eb8c4a9905d1a152bfd8e23dbec4a8f45bcc6fdb4ca7cf30d630b38f01b121567c54a450b5f60e95cff3e9ccfb10c64562fb57bb51db21a7d6d36c53abe5847b5b5c7a97ba02b214fa5a637de212ce6ac68715527d8e682be1373bec89f4ad8f106ce6e09397d0515e9e7784bedaaf74b79b655028dc056bf4615ac81a1ec330d36cedebf6a80ac45cca437ba67f32484e91abde0b5dee4ce2f08c15dc2f45f699457b8a7f3719e750a06338bd3a43239ad23b8068f6576d3c4ea300c2ea7a3cb9cd02fa445cce8d02893b61c90e3da755a699623bc14e5f663428d5b9c035569abd3424c9107a59585a2f53cce33b29e6c7e866d31877db2c2407b3ee018194612bf6b677313ee59a5947722e7d16a34ce01d3c5e8b9b))
(br 119
(br 152
(pk 8 26 0x98248e25a4b93bc58c7b6699b88e77d10cc321b90feacc2289a2e7cf77593efa77568973999f1c3308fbb9caae13adc56677c1827a425898dd8edf22d8e6baa737bbb64fc7d966560f5443776a47722995ee8fe8af6d33a03ac4ee7916d4a75af6e26d46aceb2564eeed925c381ec191bebdc1adf08facf1555293eb56ca22e91e4878e7163864f7339a233cc56f71641752a41935899c8ccc13759da7113cb274cfdb19c5a33b8a07b9c6b32d2826ed35b89ec334561a45ec863973e23d10b22313113cbdf8468b644d39b062db9daa8d63bb812fa22430cdcb9d3fc41a65339bc1)
(br 161
(pk 6 20 0x6b99465427ab8cda256c296d6d067c79c70345a463ecfa0b11959d965712c1d6bb4fdc9f47b593edb)
(br 116
(pk 8 24 0x599dc59a1354725f05a6293bd5f2f70a17a28eedb2087b3ad922b15f35bd314abeaf891d75b39f0bc95077e9dc83469feef05c2a6d3588918d37d12e50a09bd9c2c4b270a0cc89f1fd328b0234d7b0b0c11245012affd3ef5d48acb263be97859b3236640e855ae2212853ffbce145885e8153a82c734ccd18c78209d30b366994f8e42aca6e20895fb14b1098be9f5a69655f8ad54bd86e017a59f0a1698249519664559a32a2d6447e39acbe4e89fffcc959af16176c567ec628968c9db7d4c9cce623304667763)
(br 98
(pk 7 26 0x9fc4bbbdc046b9d210e793f04aa4db6fa649265c789fc18ad6ddd3aaf3d34eafb7ce3ee69a7c09a64a7bc7925c8d1358965a5603ae44296830f4c6968901259dc1d4ea66b2259be0ca0c8826fc23a5fd12d9d360174113569928d124195472c635f791e2d2a912beafd889625d782d22112547907ea64ce5e4fe4929)
(br 197
(pk 8 25 0x625522b1c26333196737890d5ed31ab0f5a6eefa16a0925973e6b670e63c6b21decc0ac6259fd57188856316451995d34944125a6d9ce8aeacbeb6c9fed1df7cb30d5a367d342fc78b21fc4a6ba59e55ed36b20a3c45f4b363ee3b92da902a691466ac95dee8f7d648ae63a5bdc96c1115e8e50cf222b11ed9877c27bd798c02c1b1431e0c698f88e3040ae131915596f84cf6412bcd12d1ad59f12b68b2b9922d3ee292327e89)
(pk 9 30 0x564ff62ef5fa3da6cb3529f03e9f9d3accecb52a611ee8afc6b6a41f5531c9f5562564ee8635b256292b35e245f5fa642b734aa026721828ce348f18c6a7c5e46cfe2d2b28b07cf2d936c44dabf17a3d96d365024337592dada2294ca612485a653b88802ca7709848dd9db28ff71e966cb65fa3b8efc3043b5dd4a3b22a82b70826b2262a6119c690c04ae8b04d7847dc6be98498a5b2df5c8c4ce33afc0a0cc615329b60eafe6d20cd64cc6a38be59df82bdb6993b04ae13a9675a6c54bc62318d221af455d51e46fb866d11acb0892fc45dff4598aa3cae222f80bebddc85e9b21b45aa6b0859532e13ad2c3dc19f3e84a653dbd8c261cf56b109458ccfbeedf17a091a0b83a1282336b0b4e72c2a90e7c6ec77710bbda7b24c87bb5998964a63ed4fb644b1301592b2a948f7794699c8ead65ab270bddac7aca099b8caee7096ced099de7409bb5ea0cf73327d547a418289602c1290afde8f339b45f3ba6f65932d))))))
(br 111
(br 155
(pk 8 25 0x96466e2db52f4251f04c8d03eaf1b4e6a53245b1d9d6fb376580bcc520646b1674462607c515bdd16c4ba573a6a3e099db2c5e02fb47754d54de1054455ee74afb2b17b87013ba6ef86ec66a89626019a63624d1ece9ddda2d2bc96fab36bbec051f018a54aed33e884a8d00a5b2c164dc88bc24cb0901649aa9bc209f33e9daf58883d118b1b2832b41f7abde86c5f338bc2437df05)
(br 163
(pk 8 28 0x8c2faf1d84a34eb5cb39fdad95413fc0751fd02677cc38792c8616a0f38248ddc440225671e5cf959ce22bf80bcd966b6539d06569fe41afe0570acc5f4286796f373955db3085bc49e48f12a320c130530802bd5f34fefa220631cbd3a8277738c97a56c46894092d1e672a8ddcfa223e3420de7730ea19c68a9ea33cc88bfa3985667f9e7f415670bda34e854dd5e43632edf386515d11b00644031216a3c7a8c03fa5ec47eea950466d7a4460282cac5e124b3d7d6208a2633370fe0de93b50df639ed9a588ce45c186f1f1adff9d0f22647a91e5fe2307813d501e6f043146aa35bed0784460446ee09ec826771d88f64cba34f)
(br 171
(pk 8 23 0x6489657d1126ce8247a4414229aee114d9846bd9235e65208a6ce98d0a16992e1459e6ee15026061735e880646a745224d502b4b0dc26729d3bb39aa9d319ebb4eec4edb459d94ede9d319bad5a6b0607a3bc476fb32cf2a53188f09aac452d938bd12c0f45f6f38d58f83e5cddcd6c14773300c4df4b9f9b64528cfa05c03ed126591274b635f08258c0ba359401ea92444268f4b088b4ce12c173d85ac7486e13096663fd251e1303117995c3a97807f4032f9aafb967d1693a8c124782a968d7ddd50acaec5731245f3fd6ad4a9dbd832b9184d9cee09a9784f3232be8867b34f)
(pk 9 31 0x1de171e5ab4c716997de0155277928da39fdb213b6926d8d7f4edd3d199602fbeb29e074022b71a14ae0b8d6e7f53c61cc676f07dab62fa1539a2c2adf015c792449160e9f57b71008295da2d28573908e48ca4f6d4f47a0dae37c3e76f096b9251ea7b389245b92f34a2d1ec40bf54d59d6cb462cc641b15f4fefb213b79880a584a46b4a48cb0fa7f074aa44c512b7c9dd5460acb409fa49ef2342949b8c7a07d252c3d96910aaf46e45028cdbee74e6632cf87325a48d5e12ce212b9dbdab1e04d2d0f8ca6e4229116f85a5e4ebeb11e98c08d5c72744d1fa79da74c4ae0e92daeb8c5e151528fa95c21fc52195258c454ea3ea5d5011108c7acc256a924ad8521b0aa765a0bc246df5ae9680a3ebc63a9748de9e61c4e891246c067dd2853fcce22b32cc5a6bacc954f27566e1df5aac49d02231153f47b7340fa3c9d769884be95cd75edbd6d7005ecd5ed6657ef8f4ecca1c3d0a1866167ce42621f31f13c918bcf436eef3))))
(br 103
(br 155
(pk 6 21 0xc71bb28cb1f8b1ba6bbc05ebcd2be75b870b4269f0fe46df08a5aee3ecf868c534a437630f434aea9a02f75c5befb458a4360aaf)
(br 163
(pk 8 23 0x3fd7ee4f20ab382ac52d6642df7d0f3a96b3ec78973e85620b52ca362cc6ddc6a9fe0ba356677d4869f489161b1d90a9e333b60a7ef676abc86df0d8ceca49194f5a90ddecae234f9257ff422b2b1de41099dec346ba78ff338ea5719bb9b9deaf112320bae1e3f8bf3b9ba2d954e91857cc4b1c8aacd050ad7e47cfe76e55be0fef3069e7e9e64407b65dc33d50dcec8b450768cd63676a2c0885054a79e105)
(pk 8 32 0x2e34b77a3c45c65370ecd60b05a92ffe80acfa1d06862963f84572fa1295f656cb0d95e95b7c3f85a6531a4805259bbb9e63325657531b84d625b29e8ed15256fb1b8285aaa50c212bf4d8ca365701a970ac578f821fc0562fe965786bccf2e1d7ff402c6bcd1e1d48eb98350a7f8952c1d7d0ff719deaf87239329b834c4521bbb5c2a7eaa3c2d0dc10ef4f490fe02b07da920ae7f50ca78fa85b2bf4d9242d459cb7c1b5f3e04f5405b8d96fabf4d92b53ecc53e09e84c6e416b5cdde020da285a333adc3856d0b7cee6306b2ab39a390466bcd7e42464b4ebecf5eebbca7d28f5c20a7dea8c6367718ca477d9269ddaa856a7bed5e08964a57cf8371f7b209dc26633d155b826e3379afc77051ca320a16ca3cf3fa79cf8947ba967)))
(pk 9 27 0x116493691c24d315006b34b118d42bbc2d1b435be45b120e5bccc76551825857e2cdadf6598d78acb1ed966ae0fe42bb40849de6b08b8947c09abeda1666ce93b399d75726cd3cbf77a7318735ae1ec5dc947a7d0602b48dcbe214904a7c6ef2026afcd9c93604121a853ba37c0d0a419ca3de573ed91f475b63849483cb12cb9b5b1c6c4b6703e2157553cbf8f3b7a49d9a9b068c3ab8432c90b48be6736d881fc1a6e024262ed057da96a82414d5e173a9f5953e9fdb63a7cf2acd7b2a41908887941c2957c4ba7928f20c253d7e6dae6422522e4fd990a123b6aa0816158c72cce12909abc3f98a7b5a494f36c835c64959b9c44860616555941798955ced84bf69f47d0acc5e6e1cfbd5020cfccf2cb17d0a491248ebc6f4c9d3858eaf1286acd732499cdb2b8afe6cb0340843f3231b0377c3fec6e16aabc0461c348eb231a091b199fa77))))))
(br 111
(br 135
(pk 8 22 0xdf0ff15c67d120930ea51166ba7d90dfe430fe64903e960270978d7c4dc24185afb317182068049691738b6a71edeb7dda371ee39ae663b7d81ca51117b51e9ab6485f7c4c643353ca2b0de3a46d92f45906356b08d9847966b7b7b1f5f1ab5ff30ff039252c7a376392cce0d35d380aa8f3d918700fea4cce454afba2ecac9679b506808dc2d20cc6e1d101ddf2089afe620ac584445d719caf6df3fc39e9d24f99ad9cebe9)
(br 127
(br 117
(pk 9 35 0x4e47abbb69ae153da6b9bb5f5066d65935245e253e66cfbe61b9ec684b74b7d063aae6298a839b2610dc2839d3b6696b161a57f49798a5c2df4191a4a9d4da31e9be6f661bafe9d47db2557685c6a35f30de2ca62f6cf35bc2371bb4f39d23db4522f654ff721251ef349be8337a585dacb418832bd4f2a9ba3e06146bb6dd362f1524c7b732cc5a29179fe2f8284919ba64d44a43696a8158ca3d0a2c23aa6906671199c82b0b41726c688e4cdf7115e69e8148936dc3c5418155b4a3c5ed3cefe32f2b364d32d25a68b05c0aff34a6a75be7f949b4ca9a99692851d445c7a2d47cd2df856431654f339e68cb38ffa06118d59dc409e97adeb8506b3388ccf5af84fb61bcc8bc258c694d2aa6dc9936c9b78ba9dd0b50af923e347b961ba34b2232b753cc91ce3105625428185364946bcd36b48d20c170aacd6e337d0334a6b847a8378a2ccde2c20e6b1893caa9e5e69354c94b28245e46359a4d9b016e377)
(br 162
(pk 7 19 0x35bf7f47e675b927da51984c139599ced2f00d5c499bd50a4fb13d235edb7cd42add4138b3fd3a030f79be920b826aa45be5f7b4dfd3aae409e970bd0f7b671ed179dbce3aad30be2c8b6a39550bc1e3304949aba414350569bb80dd533b84f4edef65)
(br 99
(pk 8 26 0x17f4621924222ae71cbd654c766d26323759854c6137d8bff7ea80ba4418190606d3318b29fc2a65697ba225bee67264c13331780af75a4aad347e62e7de2d2ce686491f99e61d17f41f117c75b70bd9c1504d18cc439a2f1a46e13419197f6d556d5e3317a68da442d0dcda038ed5e33fb93a783701d34067bc42d5fd4a331ef0b4da54f3298e5870a9e13469a8519988766c6491a6d7f17b9224bfb1da9096be9b319c24ddfde9a77523f89368ce4b1c0e26d94c6a7b4cdaaf6566e55199a5f62776d3ae2d490daa12376565fc55362679979dec77b7a3ddb6326901fb46e1bd79e6ca2f15e833ae9e22b52a8f53a2676d8ced998333dd360cdf636a5db2fe673736c44372f47f0e598266e4ee4854dcdf9)
(br 81
(pk 9 27 0x24a0ced9da70e57d22636dfc09fcef81e0bb5106aa4c6506bf8839356b7d966328f482e0331d3106df3d88da6db26e147ca9e8ca757f5c7663489ea4a57c98bfc4657f6fbe5368f315ec86273be5469f911bf28fbc9b5c612e9acd7b4b5db26e9ea503ac4431b857c4e3dadfcc46dfe21ea3111a8f7be0a3d61bb2b1e24a36a0af945c45cef471accaa4bc8f916eda188cecd42dfd84eeb0da8f06330868f5ed9443c1a9e6ad370f4a1162f7c52a321997b7cedb288efe4da9f3a295972c8be26f9385b5537114c1a733316cd3a54e8f6431173af484e3b37ccd4aed4d9a95417542f6934a321abd06b9c8d16ee3de2e49a4465e2646b4876ed7a46aa1b78dfccac6e0a26fe463959b7842f05d96460d6b65bf13e45e44f96d01a4c8b91f7d8cc6713179de9e60c5e0d850388b351781cc6275990ddb29)
(pk 9 24 0x19616c356617d8a0355df6ed84c2ab7121b9d433a7807c49b6d193e6630450badd2be29f317a6d189b0d14fc87adf1485aaf7ca7406b9e9a0d4683089d6ef17c758904ab4440d4a80a437705c648b4053acea1e8482ed264818a5262f5fcc7962166937557f1482eca70b924dbd5680aee651496c4db2b387533268dda49bf2156ab4d4f4592452bfa0c4dab40c8cb5b53c1d7ca35decb339dcb322168839a2f46b785ef9a5311f33a45ad99deb4a3c9215019b4f99b5bbccf3114bdc262e20319d285eee2766b189918a667788f4f6f91ef087bd2e48eb632ccbc7a2d3cf4c466aee21331304ceb17a685b4f027263cc2d419105d663ded3ba9b1784a323bc3b7f24c2211f341adce147d3dda4db28d3e6c42417234c4168a978ee3bf242d69a9e656d3e54fbf8ad1332814667a9a078300e1331b8a644eedb175ba733aca67f)))))
(br 181
(pk 0 0 0x0)
(br 119
(br 152
(pk 8 31 0x26d2853407699889212fe96574d8f6079fe8f4988ba944412378d76ca559cdd5ceed81ead16d4bc209bb8240f2314dd943371608824e2903d4aa55c901dce9d013b957066932a29046b13d91963e1104ada65cad4a73eca57d1e318d3672c2326461dd0cdadceb4312413ae462facfe80fa331478d726b724dd6ad6b9aff5064d1189b1ccab9e7f8bee4b5d4a4188efead498b446b5cccd71363b642d04d196eee6517cc413dfcca8517d4ad72c97f6be597fad2740b917f47beadd268c964655ae48a45b2a88dcb5dda656ca9744b72fe96153fd0a428903a445f6cb5cd76332647fdbc8f6ba19674a290d)
(br 173
(pk 8 30 0x8e8b4cd1464b338498be876e1c8849892f4daf9da120a22857c7b338e44c9370ce90aebc234b468499db46d1cf35ecc8db8d2d27509a33235f4fea6bd1aee43851d9e88e74c7a2606dcf22f06d6359b55e0520c6645894076588a3fda3ebd9922af69a297581a724622e9a06e88848be84cdb14a5a8637da272d343550cce499266cc524b4659e881399969aff58c4612096b2cf856e677d11329dba66b99885374a29d9)
(pk 9 31 0x5b8896616f4c56c937923d91476d98d1b84cc61f03b1e553966c3aad69901da64ca09c9156983116211ef35b0d05a174659fd1c5b53603a6492fad35b95c44173585b2677a599c62413198bb45f3fd2646486673295cd4a488badc451fc53203b4834a4e27786c29de8f1121995a4db42b190689a8d69939b7d1ec9667d70296296b842622f3a334784bae9ad31b6e711734c8a6e084a456be274b40ac9fc8f82c96f81469caf6464bb8968c82625bc1f478a53f916342cebc83b21f7b78a534d9df0dd34c6af2743e296fa30842909cfe6480ad3a934d93f928848c131b7e5a0167f149e91516d96bb7f0621d2211cf5ba3c83a6d64b44bf44520934949baa276b9b611c7aff4d74542464df294791f6e19e9868466e3598137a1cf068b6ed198dc9cc1443a48a637b7b7db2d75bb58c642af6922adca4d7fa99135ae3cae497589)))
(br 117
(br 175
(pk 9 29 0xfa05c6766161b369034fe933384ab81cf2cd5d3fb5699b531557c23ad8fa576b6e0194fb303e836b70c26953dc243824fe41acd548f4b35722e006d10290563357d51a866d854f4af8f6a7c522b7464833270eedb8848d675a504a4a788c906e2d5d5235995314263c73b698cf5a48fabe39c61202b762be69228d00c73c8dadef99675d63d05662a1939512873d57d8af807f50c2cac18a292a949acc170923491e954bc9d4684181a4da41715ccc8a1557dad8af0c233db9e4b77df90a82ae2d7c4ea78dbada15958f094a48f49a49955b85492a797879c7198913a37e207addaaff9e530a95af8f63308cfe1e5b69ed10a9190ce089c522f9b2094f038f9c784419eb1b28d47ad2b721864c39e630ce084a5e05db4b755fb98dbf49315492344b5b0930c31e0940ecc2cde81691b9e5056e45ac0b95c16c30be42a85092afc133acc45c2f3c9ea185f2cb23095ba3236cd8af2d1a9177)
(br 155
(pk 6 21 0x4ccebf84a344acb03080bc97a3d030eb031347cdc47abc123f44222d0178425352f00dc3aa04c88bddc5209b5f63)
(br 163
(pk 8 22 0x9886a7d2c79dbdff232654e8bf54ee317199e44c791199e38b647926d69da532c8e3e76866263b232cb29ef22d8e63f7f373b5ceaf6bef4d579889eb1dc7a94ff6a6be04330ef57191e7dd60d4aaf13145b37115a9a2eb9c663d612ab64a2ec6404f5c3be7688ad4763b5a85e6e3bb30ec1e2f8488323673061708b0f99ea88cec9be2f4755416811b78433820a21bb47bbe76915048f7a763d9d0dd96557fc2dfc93b651eb5118774ad6099e99daa124676e3231fdddf31976f53c8b8bf9173d33d22320ddb4e9dcd4ff3682bf46fa36b24c8c9108846cdc93957d1)
(pk 9 27 0x6a86db30dc376b4d90c2d39232a7895cfdbbf86e056d4846d54999c271d57c2d6c80957923388346251add9b5829f4028d2a920d189cc69b23267d11fe63290da630df1db2d5ed8c390f481f11a9fd3a930187ce6cd7f5b966926894b6c721bfacbc1c4ddac374191939932fff252b64be430b46370e2f66e6631ce8c64ec18c716556c95ef42f9b462320cda30eed949eb52e4b542def9db1304cbe09fce312b591aff1e81588fe5364fe6dfa46573d2199c911dcc066492605e8a54a0ed4af514bfa0c5f1ac48d62f0b88ba47ab3d9052f62b979ebe5b090ccaee23dadf47d42b927fd9f995c8c9b4171b66f444641bbd20e3c866323cb87a32f9015e946894139b34ce9fe3d46e880a5e47a301483531418a465eb76da5731794b38f584f45af8ca2313528094aa7b64862aa9e61d3ae4e8d986e7a656c2bd9d9c90523d8c1987cc6b989ddb0947949f236d3f151fa4ee392f22d46ab92d663a3eca2339c624f55b4248663198077f0309a9e9b66591e2d0548c2d6b2af929b6b349355191a9493605c4da26a8141768f246d9484ab8bfea95ddc69708057a2133b9a3c47a0aae4446430b58ceee654788ecc65570148966774646ab5a3dc97c1))))
(pk 8 22 0x2952f3bc07c4a7bc98ff28500f2de56e2db7ddb6922b2c486b04060a09848bc67d3f4822d0cc8c9c88c8185ad2b747b7eb41680dae72df76c8a39a7b9da5c9c182416e5c7c6bb4cff14bb42d56b2d0a82661301a2d06656cb7cbb4fad55417ac520c4c8de2c4df47f8453c338d73a2f8e89360482c71d6aa8f8681d69a83f9193f4271e9b093b9891e062565404f9710169a65c2ed3bc0ac1f6f80c4c9566c694ba488679d65ab5833101996044a850968a6f5c169c9cb70a15a21318c580bfc64845f2d48d62d72349422ee119b189dc62d59c4b45a028b3adae46b19320892f0bc8d124656e4b4786bd))))))
(br 135
(pk 9 40 0x7d6b8cc353e9ad7d040d456c9f2ef0d0f9e5157e8560c855aef77e88bb881a4a6701bf40d1622cf9fe9fc8e0185154a8950ac73c9fe9f33b6906638cda5885ee3df5c90d0a934484cce474719b2556a7ca480d5ec2a24ce4920d8ce11cb1858764bc09e16cbe45f0431c7a326ba945e7d9ccc6b8c8ca2c0702964d3916863a43ff4acde9065533ab26db64d406df0b48807cb2f639abe453c99c4e8270b1fb23c4e156be6920e09cacdf5be6a23e63853a223b4617a0a59c2593563882244c7a8b57f698fe63fd8cf92f916e4630b635e247128f8bd8b90a0a94f466c7371159793ec662aad631214e8540635f088ba7f6ba092caab8cd56649cc518c8f51426423d8dd4a36a3eb2ad10f687bd2032bc04cd04d4137d2303dc20d4284eca58880eef6facf44e111e219fe101c764311249891466ed12bf81a62333c9157f0b614130210f0d0b7eb7c1ec340745a7d0466a509b7cdb3688e891f66418dc06cfacd9603aa9666b037ed6425c588a5ad6c193fd26bf8e434b78c615f4db6b85a43c83d23167a7)
(br 133
(pk 7 33 0x12d211da6a334fb544e6ebf7b7a7d4a55237a3fd8b866c95a3535a42a393f7ccb7432de2c6a4a4f89d1f03c8caa1345a6a9ee149155a58c6313beb3ae320c556945b87e42c258204a11398d16d712e541216924e5acfaae35d13452c41d1b3)
(br 127
(br 116
(br 110
(pk 8 28 0x4781c4e4677c95bed8afb4c01f7caa5a6eda312b122a98f1176c26a64849b419fa2545f23e68a403a151c8f2721a350803b97f82a121380f7ed9231be07727274d3244374d3ea2ab5a50f32a9a4d81db26dbb823cdabc1923725e1788c0fde5c601c478e373b66665fab310c6e5e22df8498fa613a1e7d556cea86cafce1d20c523065954e90f32adb0abdbdbe273bb7f111795466638bde2fd36f984e179e81c25331610cf4ff065adbb4db7da34e48bccc65bfab59)
(br 103
(pk 8 23 0x3b8e40eb71dccebcf4663dc5c61c173bdaa6a731c81c2970d29384eeb055039dd8349b2b1ab73ac67d7511a03d5f4f90c4e57f0a686eed69a7c453a85b3638af7a3760d8e9b55052cd18b3d501d885bdea155a33235cf313b88df8a2356e1919919892a1cd5ffa3d115b86af829f72b0b55a23fe9ab4d1677395699ae796f05ced53c324d89d66228c6999b109e144a874271bb1cc6ad4e6628511239916f5bab4c5deca81d7222e990a90a17f32dc2772d5198763d773ada909d0c660a3b49e3a77e54edc184ff40f79a9efbd9)
(br 113
(pk 6 21 0x9b1edfe2a7a3cc6b71ec4a9b6657489d32fb22725fcd934ca89253fcda014f177d59f3049485905c7a077db4b1)
(pk 9 30 0x6910fd697d9cdf90e9e2eaad638aa4e8b27ddca7afc0e4d003b9276557e2a390f17d7f5fd997e8c8879290a5fd3c2abda654e465b42caccda0de6efcf15b2053d02a9bfa86630de2c8c82a45336e4f807a79c95fb1c45e6e4c4303a17ece7fbcb73eda4c64d5fdc92c89c4afd115ed328c110fe11dffa3d8be465de25392038891945af62f9dd5972a75b8900ea3db88d2603091c72464ee4b2b6659818db3611a4e9e2a23fe1e2f88566efb693d31dffd26c848e41b9c7b45ab20ec29f6abfde02b7ff5de723b3becc0c2935ed324648c899523a6afc4c794f3d459fe3701adc5288e9ff42abdbbd32a7bf84b6c7237f5406bf3d318dce4a33ec6e93709c28c2a1b8280ab3056fde88363364e105d7efe654bf8e9a8ccdf8fd3f4da77acc896e8e467cc49957feb1d34862cd3dde8517d7e2d0e5e621d2b49f70aed45a6cb355e48ccd5199fe07a7331bc5385b676daaf37d9b69cc76abe774da321147bed9579a6da539e03a394e242d0a747b32fc5f164879b4951e64a6c55462568f01c7b325366a8c9da1d79bec9a2d36edd896e9a073cdb36334cb4dbeb3564ee896c954066dafe8f79c6821d3edcc6039494e04917217))))
(br 161
(pk 9 27 0x13fc7924ef11fe622e9d2fe1cc8e8321e73f40e75a798902b7322a3c01dcd1a4967ed95f365b2b4201a3fd468075a79893ff7e79b99b34cbfa13ce6ce4259f142e679a196fd129253e1272a2ef58133d1b9a026456b36799cb2c8377fd2f98c8fe298a61d3b7b0a56a7622e9a2e77ffa420db1ce44a0dc7d3cd31206e5aef07426529dcf827b2496753873735fbe85afb26ce514831ce544a329a90d3e431e0ebd6ef221149b8e360db3e2935aeab87836edeef7ada6ae0987f5ed7317ca59f14afe3db7cf47a4739129d27d5412a7f087aad096af0a6c23d3da955dbf2095fd0aad53c1ccf9462f88e73c70d4dc6a22f47bc25514ab4ae135389506073ccf39b4eb06573eb9621a6f320c6e5a255398925eb026d4c5834eb7cf5a297eaa075ebe4539151d09fad24240e9f8b)
(pk 9 33 0x392317854d5e6759ceae310dbac826ae99110ad38ee5e2484620704fc873db01c8406ac89475a0cca6e47ab29d6552d10ddc2a09f99a0cfcec6596f6f6be1376832131e7a19e3da83742c7fc8132ce8f5ef6f24aab6137980adadafdaf84b2e3d193494170dc8cbc99771b1069a5217841a34d36cda6492b6eacb5988caa566ce2f1b6c8e754840753dfc11090a546e3ce59c1b6af332d18365efb6be6213e47cec69d8d3ad4b548407fa05528aada340647ed3b4eb1874785ac65eded4b5f5fc269d6a95daabc55622711f09f764338ee3d949f25717c9b4aea01d92e4769d5790c8461c05ed8072c84a3609c4ae4373f80a061c2072f0d8b4e2324155e3b9a1bb284a0b24357e353461c362a38a2e5a4b67c76df4d5790ddb2132d39359c01c94ef718064f80c6e3c03fa0bdc8e7e4491209b7214d3e8186c2f3b86c8cadd968e8f4608828e4dd4a9acb03df2671fe039c9d6261b9985e472d9c3a6aa82a8da7d739acad4bf46894cb72b995f3fb17a17803c6c47b709ddbfaa55f829f75f179af8988d55e96e27d51eb10c7e99e3ccbe606c3f99e69dbf6f057c5fe57af9d6fa8ac4e72a72fd3ed7c0564947a699ccbfa8c37f3639b)))
(br 181
(pk 0 0 0x0)
(br 119
(br 116
(br 152
(pk 8 22 0x1cf15fd0da4ff2c9cf57c235fe3e3dc583f8903a8e63c9957e091f37208b28fb28e3160212ffbb41f3ada46f159db370fe78a8562afe028b03c8b70afe9a1cf0a316d838f9c7b470965d6d21ba291fc5d06fc4b0831bdf84c169827fe7fa4c8eed8851675b069b6e4564a98eed9ae856e21d275bfe16517e9984191c5d50a0c82e4b56999a63fb84b79f0ce4d6ac20cb28a0388efb8f4a1dc8b349d4245f6da69f411982f33017239038845faf7b23e219c668399a2ec5ceb410a62c0af8dd09bfdb11c3f87c787939b922dd6c1ffc214d16c196f82e878e66389ed1591784c747d7b9f08ee0ccd8ba7c8c28ad6ac8a239eda968b288dc40e23b1d549c5fbedfcad7fa2b769d65fc7c75064ee9924198a4c6e5f0263e6bc981f38aadf84e5e82d233d9)
(br 103
(pk 9 26 0x18ee119b4c1d21efa8f34f5c3ad055ef53a453eadc070952d4a844570810ddc5edec73ad3aa53d8fa689be1199d8a6af8fa05198dd052d4d1d9dc03a5d5f14a311cb3215ceb4daf8a6afb29ff23199db1fd9076258ff57d54ffab48a0f8cd66434fabd6e77630e1318750288bc11243ceb5fcef21e8d66960291b93fc4b01d04f42aefeba823deaa42afc172d32af9140e428e8f1c8c4750390a3edc4f8cd2d5ed376a3c8bb7d903e4fa5897a7ae10db80f277b3ffc21f1edb8a96ab8a6d39a3a3d3742b1d1f228cdda2926a7ddc0f93e8a55650178245307ff5b8dd8ce219a6c1f7ab7459c20a6a9541f1ed6ee1c5c0f8f6eb1567331d78c48d36af4d259044adc39eef6ba73ad1c92d7a0ba0811724662ef7d22f0dc3c54a3a372a92d0a58b5e8f98fda9cc0e0b4f1583218328d499dd233fc6621aaec93827c0ef48cdc4b8b60c75f08f58c9f77216955a09dec199)
(br 109
(pk 8 28 0x3907a25b2466ff13fcee9a55271d75293afe09d18c564cd6b641a2c1905caa51e6d6b90afea523abf662255f3ba23b946b6419578751e28f668a48a7743ac6b255a0c89b72bd57db60221411388f3e8f11eba8458d234105c39e0e9b64a80ad7708aa8f5c65cf47eb6220c8a5196e7239e1c89825bcff2c864eb8592f735ae24ff1cdfc136e2b4f63719b65db1a412952a597b5664c1ec1bf258d4a296cf16397c325183a1552a22ad0e7895261bd651e41824cc5f6c904e48a51ab5b28ff138b553eaa59bfc1207dae8c0ec7a95198889520d69067b5bf7821d74b3bb7c3fab2bf8bea5d3)
(br 96
(pk 8 22 0x17b858296445f31c0b324726c06cc290395972565b627c0777a59b6acdb9afa6457b20f6e285651158c4a97e66c7317428882b67e8d70b8520bb4efdf5de93429dedb0e30cc0ad94cab5662fb4ddd04a967741564070e7adc4bb34d49832775368c4b4169a2d66469317c2a4736d6e8c96e0381cfbd80eabe3da5897042dcc93715f25611ebe9b68ef660610650ad31b65f1170dcb2d5161fa464dabda651a7756e0b8a77cedb4dae22850642a256a88eb2d941210171e3c466305d8edf2288ddd3c576ab4526f99b1)
(br 98
(pk 7 31 0x114d72afa3d599b09cee0c906ef25682aa4729b470b245c47d798db9f40885b647ccaf6466ccb780e32571a582e27deb947addaa46559073198f66323855724e3d021fc8f9a7dd735ef6d1b33929ab7b4862d7b301e2cd5825f94c5bf91d268336016bcca1ed316f2f6993d9c571478064dad9dd316d00e522deef5b9891)
(br 196
(pk 6 25 0xea47a3b5efcff17536c833bae7064bf936880713db9f5cf126d6f26e5a4d9ec476d1c58cbe71ef2591f32bd919)
(pk 9 28 0x5fdb9ff66826d905dc842a9d17f7e8f2755f4d1171ecff00a4e5511753151ecc62da020c8e2878b246445d57c278536c69b67712a239c37ed2d92f8a4466c70e889f9b76bd06485116ccdb7e59c1690396611f6647a39dbb755f4b4ee0eae336c19e33699698478be7fafeb79be22a0122e017223590085c27167ada159548bead5c6636388cf8328dd709c8e5f93e63e31ed72707fa62cd9fe4dd5f10f0b5c93eee9ae45cdb145c091e475fc541288fbf161bf85b36419c883629688ebf43cb303c5608a116e7f1270a9b6250757f470b4f60c82ca0c0ad9064074b37ed36e6bafc4a03854ff5b92a2390a87cc8074c43d6f0090b7e2c854897e0c9b66285639fe775b25ffa0c6e2c736af6aaa55fdc2454573e22b45a6466b0e632a98df8c5cacc09dd1cbfc7b5ba58aa259540935b4fae40122ff0b6171163cfb1597f7f238dffabf4146894834d23856cc11614433d55077eb49dc475c42fd6b88883634a2cdaef486d2635644a776cb6cd78b18eb436c099adfbc8d087b18e71a73c0f5874d229557f09edc45cdb38dec2a465ae5ec0a648f6d17ecc9b5bc441793)))))))
(br 126
(br 100
(pk 4 8 0xd4afdb2933b84d1ae723)
(br 155
(pk 4 13 0x4a251e9376c768fb7d1a9f23905dc8c2d)
(br 109
(pk 9 23 0x9f59bbd1dba746ba37225f5d44babe6d8be258abfdb4d36c2f87c2fbfd55b77dba742a395bbb77b474d8854f1613242a9b114f97b53c9585a8e3c1ea5ad484f88b3666485a630269a0feb651725a74cbed88af68c17ac95925e99161eb8a384cc91651646df9f22f545f4d31bb88bd6cc6af56bbe3c1f3fc8788b896dd36aca7f3b82e4b2de4e11bce42198aa7dd46212511e6daa6b75911c5447a78ff6d1dfadc795ecc334b13841a36ccbed253c882f041d4f6f051097d963bfb6aaddec9abda3b70a88d9f212345bb91ba627c2a720b89838ceea9e218b3b75e4ffaa29ee74c0a5910ce93a3d88a5a9a62f4f329c35e236310acf64d5d3ac81757a6b9da4edcb536a791f3e1511bbb4c9514f109598d8568b234f85b96b9cc61557c793ee53f9dc9c25096e30b2d38d0975b5fc1d0b22a4f8159c5a6acd5f35b128e789d2c632316c0a336c826f51a650cc52d509aafa82bed1340b6acf4260b9dd7be10940a13110fe776b6474b0be8d328b6bd895a7887489e08903e8b2bdbeed1db526dd9a5a1cf4d2cc7f2cd54b544f88ecc521f5796736847ba6073d0f781)
(pk 8 28 0x22ee390888f5d35dd0a3902a52c9a6958e51cb8cee3f8a482878f4bdbbf68f5a68357c4e09defd35cd224a5d494b4f650d7a7df84f96d4ab28264832b712d6e5314aad840eaf7242aa908d2c873cff21ad5a6ab2f485da82448e6d813cfd3d05dc71a7b52523b826596d17e25cada48e4acd95abf365c97c463d3b8befae45222e6d9b5662d0963cd71394f138beee32a1e2947c98ee461fc7721ee4255e53eb20221f6e4f93a3f7dde4127f224da350a17c4a2d049bb345643fb64e8104eab7d5e72271643f36e40557c4a2560c27f82e4dc9873c1366552a536dbe4656e1690488a40e3bb2d7e65d30e4521312e70b5371e3b88803ebb932e4c2d21e6d36c7785598a44aafd5bde0756623f4cb01419ae6d4b57))))
(br 161
(pk 9 26 0x96c47b31498b0b95fc96878c52b2159463de1961534eb4535c5a25a4cf91b7c4b424db6c636e5bb581cfcb318f0d36269b5a5b5d1eb707239f6fdb4f971f6d39b58cd1e4970ed3412b605d50b5ce93f9c81cb72f81d1ca5bc84b8215b69a0b58440e959168203b5f1908439ed7be01d6ed72135cd896d3bf3068565ff6c85685944851717f651296df47adc2d1cb104b6c5ffa19484926d117798a5a3d262f85a5fdaf9683183d6df59c01c664b74cce22433190a093ad62932a68e7e9a6962483570c60abda62da74863333b5d348a42ff833722fe8dac44ffa75c2ed1239a51fef2b75f99d2cb71cb5c7b7c72edfa3910dbec8edc71ecaadf5ec8a727fd057e25831ba7db2ca4fadc63f4ca2d1884896d704fb4cd3aa570afe42072690919ac072abb69f09b7cc5074f)
(br 101
(br 109
(pk 8 26 0x1388b9b448be984c62a9471ca1e39715ffb3228e45ab8c45268f1c24622e1353d70f3b7a73824501114985a8fac9045f31bb859cb42d53ccb599a0489debd62fb56bc7bae2089658098c879b438b04c66d09faea55f120279729327f7fdaa45324da933bb5cbe598b4aa51e861119f159b303f342d1149b5c2772794795b0591216a4d96d710bb8121f273cea49f4d2cce5e9548bea7b551e1d)
(pk 9 27 0xc4242677114fa3c14d996624cebf9291a23b667f85a22bf729a5e6526939acd948b727681c5fb11318ce8c79232b8a528ce678e338b4657923143da6ce6eed90f7c34f3884b0e310d8e75d2b4f3251f02833ed8d98436b147888dc5e8c1b988c5cd3d5909784763922e59bb8d58ea328b51f05ac9048a5b2375fd1826372c120957f6d1dc8b93c9922cdcbea57f2c22e4e00e368119baeae4771fc33bf5793e96272195495d3485f75cd76da3c8f09c8c88a3499968fbf1548d3fab63557cb36d3c8ad1312c4bf13b5dccf80a2c764357a690ae316757e082773a95f8a712549deba8443e12bc82513b92141468f2f11a359c426bfdb12ddbd95e82570a2c4b096cc05b1846ad57c24dac65a39af17cee6732b189f76ce6ccd74d113b9b45ef24205abf232b703088ba342519b4b217b38e45e4536b5c6e674d3b84b18728d1a2f17c73ce2cb8f6a9954fdf))
(br 224
(pk 0 0 0x0)
(br 165
(pk 6 24 0x4e6d5729ad7d3e4f91b5b5b369eb229917d4159aa23ce4918a32678273b555c6ebc46e634f2ccae56dff6b9336e45)
(br 109
(pk 8 23 0x13e2f07482ac9095c8ca7b1b36b825bb50a314150a4cc76d9d508ce656f7a4c9a13258bd7b14a4d180ff0bb54f19b4f9c155688ecc133312d1a522f88c2ea7b11c63e7a3b098bea796666310b98afa14dcb82462a315948c5b70b9db2a7996665abd58205217fc9c388b72d4d4f928b0994590991833d5a7bfe27c7013f14653e5b048fc688f9e90a9f04268f4d4769b7eb2739d68a242725b36dc8253e5a713d19b1c8c0a60da6d55662b2b23f89c434f124d13a7da67a3353ce2849a1f2629156e6e08e0251d989c7a7412a3a58279c131a091392c3e53c5a09c2733969798afa3c9653046329e25ce7fcf83ad75b9ec582746330108f880af62ff6d3e49af15b)
(pk 9 33 0x79259192a2d592489644db479196a8f6fe0894c208c1e704d3dad85a7fa95ae9317c06489ed714983eedab26321ed596b9cdb04fb4a456bbfeb757ab9061176710ab739635640e8ad254b5b8e63c456705ce25b044955a2f8a4ae6dab28f39791211399844c9295b23da6ff9e9dd23c3a4796483778a445f57e43c2d462655e9a242b601c60bab5de2495972d21e57499fe670b609157efab72aa612f0bdc28f3690f0b5cec905e8c0893132bb0667112585a7f81ee11ee9ec47aa7b2c8c91456dada4d6e2fb9cda8fbf93e9aed9c88813ab9cb068520d172d1d8548ed529ecebf94f39254af82e65f797a4dad9192115b3394f57149b653e3c72440becc95adbbfe837ef648929e2f07824cb1981ebf2f63088f7c3040672531b85260b898216afdf4ab2d528f4aec96202f828b12290abb6417207954944ea7908ad90f1047b96a6bbc8bfe1693140a8898dff3244d648a1784db8bf826330b5d9412e76b8dd7f2b88c249f7c76a59da3a9781e9323529887be1659061798a7c4a07b2c592353c8378a7f99c7697dfc2d8d))))))))
(br 117
(pk 9 24 0x470ab6e891827a49d41eda74d3f286b334f991e398fb09a24b99344260f86f8f349a61cd3b9adc26c15fbfe16dab233509adeb438c7b54eafe12dd44fa766bd63458564c76adb083719d8ece6add16858f18db6e10b452ed4e8faca24943d80c419a5e878aafa23cb6918ce8e31fc8457ccafae37e1eb3bf8cedf76be4f3ad9a3c924da4a7db8b457122cfe5a5c909496edadf4526d617fd2832582fe96b0d2cf1f6e2521e2759e39a6e7f4535e00eddf29d63ae6b372486a7b498e6c0963690d62f89d32bf21ff56e4301acd5a8b1495ebc039b491e8a54a8f8f55dc37b3b9c8ca7a1295a2532b4b355cdb2bf3d12d2b12a54720a3285c050ab58a78904a9ee294f154d59a32135366a265b963b9acf49b337d461ac2acad991925a56c6bc7196610c38ec86ed3ad7ba7919265d4e63c1aad6d589afce4ff70ae67716c17fae1e02b76af67935be8c3a7557c2473eb4d4e6992e78b4968d53c86d5af25a6ba92f)
(pk 9 31 0x9a7139d16933882260915434f216bfe75b7c67340d6a68bd31390f5de0c9c8c91ec486a4c82c4cfc91e9888a9466035fe9012d1325e2819cb4ae66396096cda207e69928524d0f5cd3f98b49c830fd1c4879cafd5e6df7a486a69a8cd8e5509a657b3b9676e4d46cfe07f9db09f40ad14caf677969673a06a5abce4c4878a5ae49418e119ab505ae25960363cce8353e2c7219b513a75c29a7d0ad9ab194b532e31e0fae359a6bd3bfc8db3d57a3e7241466c7020250d01b7c88aa11a783264a4d96e724a65be6a339bf5a6d2624b33ab4069a9e84c952bed2629fcee257b23201ebbe4e5179500c02b30d1043418445c39ed20ba357eb769ab4e46ffd6d9c9cb2599c8cbe452d745bfc0612bc43c0d275b9d63335319a6d96663d3d085f02d2f9fa33e54448c8efae299b37639dd0651f708479264914aa13198af0d11253be9516f498b443d675aa53c9372c557f8f5d64ca4be46aced71defcd7002f2e47a6a8f8b4b3edbf24ee65cd9212a241b3603426bf82ef623506c798e452ab842647929ff097bad52284c0592a519b2df262097933afc93f477353106b7d1efa5547c8b4f2f)))))))))
(br 160
(br 126
(br 131
(br 109
(pk 8 27 0x1a82bccee2710567fb173ee5827b2290316d1f17dc28398c26d6eed1a0985c9707b176ea6f96cdf8f9961342d527f8885f050b7b25deb864e59b2dbf5218d06e473f42b6f37ba7ba831eaac9adbc7bdac5dba8ee96d94d909b840b5a20ec6cb4d4b94f78e7210301e5b6ca3a632ac266606685b790676f391b84c5f1077fb2b1fe66bb77b187f86a35a920c6e13166c7076561b7d17dc2c5c0a7505b01999ec7d1c7d0336f318ea8d0b7ebfb8bf364f808532ed337fec8d6bcd23535bebb2389506ba2e7740616b5c8dd52064d584c8d2ea6623e6b5cb0ef1483356923fd35da7a918c55ec90f694b895ae76dcb68e566428d7d89c5d41931cda3)
(pk 9 29 0xf57ee48148c2a1956370a2de85ab300f5c31f9b2a9e6bb914fd7775d8b3636a6bbeb68c609a33a82770bfd1f8d9b1fe0302afc2a8d7279c211df5d1ebb018637dd74736e720d1c30565b3bc7cc6df1d5629929aad41c830297dde7dadc63d779a5c6322e7789dcf347ae1b320e7547c418182a8532bccccfb20d188f765c6479f17c31fd888cc6ac415bd69f23866068517c23e77e1a09e6cd79773a9c1a528f21ed3f4270377bb5962f9aaed1a49230a9c9b6116945b6919799562313148cf1f6b928bb9b232e482e6d17d1ab335fbc36cb3b4a7648f148be15bd841d8f5c0fcd6b68d338837f81714f9a8313015b49a634282efb099ae83e487a83798b6274298cdbc28f8cc220da54670a86ce5e6e1ad00a03224a3a9072f87a0f8d58bfde273bb750112a346601cd1d4abcb35c0bfd80a3e3a8cc2603d9106676c83492523388415b23563aa9f362ace566496b64185a674d1062906bcd5a036c98c4abbc9441efbea3f71debb42b2a3a92442370982906726b81a3e36ec84b966cb5f45b4b7d351806362ffbafd1e47d3))
(br 133
(pk 5 17 0x666347cf48cceca8fc96599a947c7e72ede999d37f5aedf768edf6d202b7)
(br 119
(pk 9 32 0x11df406db99647dddc91e1f21b94933e012247df407d71b8cc6ac0f654dab731a323b666c466cb58646b869b6958390830d399ffa0cb2a03ebc2866d923f711f0d0830d2cdc8a5955b88bdda901c2a490675dfe01c8677e70340726d1f48b36b09c07720d7d250743581128342e00b9c8f5d766505c2302f772494b00919b6148d64abbb32ddef966a4d6ed3d58a0dd98d108d58a51f46809b51e00759cfb29b48347bebbd6ed3257390a02328b60385453364b0d1dccb962ad18072262f7bbf364ef46337fdbefa7a012ce351f36bf12805959cbb117d658955c8f1feeffad920c923877fdc17064dfcb1fe76d3e4a31eb9dbd96ab7dced635abc7e4302d466b86cdce907218d034af6bed63b1ac9da6df46b176ea6e1c86a740f21dceef0375c61c83bf35cc69b7723466ce20d7e8d12bfe9b57970b64202653b8437fba84af698bc69bae5ab40dd937c4d7b00c1c1357037dcd63ef0a0fa48f8b66e41e69074f)
(pk 9 35 0x35bfa78d62ac576c91b51d447355b9cccc956857bb0be99a6ff11dec464e59928c92f8322ae34199aec895f59c09aae7c35d3af27f11fb8d64a9b4f8d69baf3fde2bec29990c58536648190f128f6bc0a5d85c5d56e771d55a0ca345f41dc2679a655f79233a6c8c2fb5a381747a15960c91d8c5d92c92e4e99569a154f91894c69b5699d6f7e362ffea10650335eff9bec0cc47b2d5ff3ad3aed32fbbbc1a4b1ed4f35a2c67af23906bf73a7c84a5ae00e6b7e46d900fd931b2ddfee9f20d3a7706bec636b1dd1c46ecb2c8e31b5a7566773fc1a41bbe0e0ce3c5285af2e6c806858f0639721b85c9ef47c04663f3bfb5ff4e8c399411f0e439743f463f31addc2a1991cd88c6c338d29e92010506de8473b90b644d355e7d8f86c0a7d06e5ccc77b5bdd312ff5e6419b4921b05cca727723bf009103776faf36711f31dd93e84fb07479dc3f99d2caf043f7ade00d18155b5b654da1297c961deabbb05c5f673c5276cc528f119142b3d04b763602f77ce094099dae2a017f9f48785094055c032320c6ee13d8d6911a345f319fe9211ec9fe41d3de7ee386fce4837791abce19733867ee07e5))))
(br 116
(br 178
(br 135
(pk 5 14 0xd9a702ed3d7393ed4df426bff6af0a98cdf9a6f9f93e352f4b69)
(br 131
(pk 9 31 0x75926c7f7164c9598ff2da142ea83016d7f722238f88f9c06639fe9ad6717fd8c72758e49d1c0b02cd6e65c9a46f754f4280c448e43423ac44de0ab7c8a6d9a1ef5a7df697059acda31eb0bfe4c23e95277748faad81547fc3c4a8f17dd0a26c78188e737641f947fae78ecbc37bed6e9701eb927e635fc189cb23c54d0a82d3efb36b945e775ae8fe81d2ce3dae20ad06e26bc5649e3b94dbf4460efbb2b1ed1f5d8830b9265eaad8d59f7b47d729ad078312a7d7fa1441c68714c1f1933ef6a3e851ecea2d08dd6787bfec712a9ac1ae791cff42be88cebf23e992460a2550a0281be764f73cfb623bb89c05d902e06e7211beb4bb3890f18cd58a2e0a970b3caf3fa725c6d205129aa5d7b698a4279ae55d9c594e4de498b235622558a406e53931a300d1d1aad459dc17bf)
(br 127
(pk 9 26 0x35c3f718fc4e77487a7c0c26bd98fbf37a20e73fe9dc83cba2d1a6bdd97e8545a4d1aca806ff029ebce6c4bcda32115712fae2ff5fe221f9a7f1f81f638fdea9d39efb696222e5c3fe2c629cf5278ee28d0a9d63b81f4fa5df69cd57c9cc6f7497af11a5dd64225595ef08d3e4eabe1579a7f46b4dc48526c1829e6055c60ea6c44750aa4d831ca3f72b4ab59a4c753beafdb8a564c728de67750bf446bb3d075aab760cc6fb468eaffec979e677eb8b0bfe43c7e78a465951dd1f979f5fe853be348d9b389afdf7e5fdd9ae4647e4477e8fcca5bb193fffc4fc771cc7abe7c816fc577bb9ceec71df13dc869e1fcbcd3bcd5975b88cd5b896e833fd71abcc76a4bb18c75f11fba68874e39d252218dbce7b69a3f1787f53d1618d8a6d8efb2e21e910bd0d5b293ed37711d57b4fd05e5)
(br 129
(pk 7 21 0x5592f4cefaf738f66bcf9efbe471495fca0b9ef2e3df563a11e3d8c7ba5dd8fba60a22f4c54e297110125ab50a0b8c697ef3101817bf72b1da734d31cd7a68ecfbf29fd23f00a5c52a792ed9117d9f6a92662e54d11319b6c77a3dd3a7)
(pk 9 32 0x432344331461efbd738c8d77ea9973e97887da650857ae8573895e60e8bc7e6576b87fad372211fbd37f2a1fa0ec631396542e29f5ecaafcc6d7d8e7ae7116d10669ead9854420a21d24bcd18da62f77061e5e3ed95d9b5af9c3874878898b9c763f094c3cfbd6e514b890731026b162bd77aafb8cd0b160e7a868f81ef950d0b8861e7ebc9f3580bb45fa639d34f41d21ed36f839a2bfa2735f6c3bf5d3e970747bfb8e71116ba6d34d629f72730fd34532e129125cbc8787eedb91b2c1cbcf9ee728cb189f72bf13bb622e77b80b8a737711e3b2737cf6bc7a475697889b63d17a9e431dabdada11fbdc3d2f7735b31cb8c67a6b1d88a3253c6343cd646445ee8f73a5e68438f4980bdd57ca6dc7db7061edc9cab6982e72f777a34ee6329e5874d39aad304ed5a731cf87e043569d0d785eee12c588d5e273fd1a056b5b8a746634dadc8345afdf5b453c29feb7bb1a74efa275ba2e9e53a7da67afb31be9feb746a2de28a777b1dc4d6bb31cf80bed16438567d2131abe68d5d37d8f29fee18d1be9cbdebb115ba34d68f45b4def666981be5e6574b35)))))
(br 186
(br 131
(pk 9 25 0x126558e4c642fb4eab23788eb926358144a987993ae7fa3e468e7787d0ae4afcd7029ddc9d91c859deb79ae50eb7c8440fde01cd970e75817076a8dc8dbe4ee49dd73688e4cc3cbcffb1dae0a61e72bb5991adc2fabeac8ed1de673b93de30f59b4b57c80d7e4f9ab871db7c4aebe5ff09c2d4b873941dcef92321a14d4b208383e39879a80c5e0576b92bf039076b91caea9f3190957e3d7e37a4cc3e68d7cb3b24b40fefaccff8be68ee8bd342cff90d39897173512d5fa3bed8ee17cb648cedf3e6b5d93fd3bcd38e66b8887de6fa8f85587e4c636f8e5beb780fad9351a9fc8cb54ee72df6998dff12ab4ff79b5be482508e9a736a9ddf56efb4d5d87d19c915735ae16075ae6a2501b4d1a632b6ee14367bc3ef313a14075b83a932f08adc830598ce5f5ced9007936a35b312a3da140748a35ae2f5bf79df5a4d036d02c5ed57d90b6535f5aebbf9f7)
(br 135
(pk 4 10 0x96af354b4db7daed166b92cbdee6b)
(br 127
(pk 9 29 0x1343e78ae142b2de6df147373b65a47ed33babdf6c5c4e4798bdf93635dff21f58f1113bb19138e163e6a7469dbc5d76d3d71dd35f4f7ef01a4cc5a84f1f3cdf3162bc0735f9afb351f89d8db97e5c620acc631848d1fef0b4ff569aa3406931615dadd16251e6b74d691faef5cf3e481f6dbed8cf8c7d54d13adcda6db48dc0a758fdb25bc068f26b1c4ed922ae325e6398d4d47cc51efa930195d6f364588c05d93b8b7adcfc8f9cd3e01e75f2fa1ff9f780a15e35e68be4956a559512add26ad23f701f354b49d167fadcee9f69b911b4e038efb346c7499c9ed6204ee53991ae3ee7752ab32cd9216f785616c87ddbdf7e29e29c52de6c91a35e6edf9118fcc6654790b11fef9fa0afc7bd76f953d7adeab632b26af6c99246558554eb8c7e8f4f90f399b2f23df5e64da326d980db26357ab2bfe5)
(pk 9 34 0x1c5a71f557349f57b2a9cceb12fd663ef8fca79a773bf5d6e7d936c9c978ec20ff5b25ec64d26a5adce4ef57c7d9a59274ee038ec7f158070be7d37eca7579bc13b57e6f2b5f6b9cadc9637ab249bbb844b1bebce5e716db28ac9ab710d64ee37b195ec78fb17b308d375f1601c433e8b1dbed36f608d92b320dcf5e2af1c5949af6378ecee9ba601ce4fdf923e2118e5bfa4785215363f2f3ec56b9e462bfd1a77c3e4cc6d910e3e17acc96c422d7779f4e621ff8436c979085e46f6316a92f5f085947734468d0a9f42fd56b69cfbd26bf4dadf4e6dbe4324bebcf9fb459393eaf6a7d2ed2624d92229b60d0a5f9cb851fc49be4d997ec48f419379406c703b65ae6d1bd5ca715ea7ef1397b8ab55946b5b110bedd35364191aef3fd5a8e57fd7c80d2657356b23c939aa74580e77b925e6b6980cc7dc699bc5fe9fdf3))))
(br 194
(br 181
(pk 8 32 0x3e8847fa19a3b03b1ce5159f4b6c1cba7de657b19f4c6f37589ffac7d52bc9630fb27dac843973b790f08fb5e04975d8155ccbca22f9357b9ee0fe9e01fe9abe6bc16c1858c03a56c6476e102895cd0ddefe625605023e4fd1e25fdc711378977d01c96a7f2b655af96badd266af72f2ddf283bccd480e847647abb6116d1623c7fac8f0fd907f21eb6d54f916d4974595ebcaca2df2afed29ed51ba2c8530a5d343dfce38e784ed27d0a2d6e03b1cd4eb6c97863c95f96fc263b93545b2858fae58e422f85534cab8daced995be2d93509eb25daec9b249a1631081ceda680ff260cdced9db43e127db25e1d8dddae131c59af81f9aed3182dce262a7d8c8ed4f16d16d85d620dce9f5da9f8e3ea199526e753db237ace18fb2e854d13faf862f5fb0f)
(br 176
(br 68
(pk 6 28 0x129f65c7bef4198a610aaab689c6ac2dd561c8c2ad258d58ba9f38c415b2b2de6df457c2f7b92a1ff68c4ea1abd91898797c9f7d4d98a8afdf897eff90c1b14f8fd34877cafe8af9878bdeebb43f15ff)
(pk 9 24 0x35fad35cadb714b0574ef94788c525735b196f91e5d40235c996f674e2361e3f11fca0c292f841db9afce69d4f8d6b4dc47e51875a30f5df493b317d3a3cc35791a9caf02830bcfc5f16fbb23fe462c3e31461d3df9862f479878be6fb5afc4185b94c32924fe8a9ae4275c56c18f63f11cdd0614aded917cc3d7623d695a9f2f11fc9f6fc2f7f967cb2e0bf66b76183af735b751780e9bc16a71d7ae6b6ea37930bc63268c2fddbe4c3cdd6fe685ef730f4b3dcc3ce55780895b1c7353e62470d597db27f9875a47ca494c3f33dfe435be91b657f865730c2edc03c90953e3f232d94797f291c1d5b91fae31bb7c9ab0d7b4d569879ca6f2b9b3ee4d6b1879aa2caead70a4cbc3f2356b1db29d984236b83a254aef3e4ab530d870ede7ed94e94cbf786a8d2ebb30f4d0dc541605fc95df5b2392390f4d30fe4acc578f08f1e1be6bdc7ee52b9879c97cad5d9ab0f0ff97f84bc79c8def32b90f23f15be022f91a7f17bc3dc261e59a5b17746b12649a0f1c66e20d188c9530f5d843261f8a7b91f849623f903e6a8391eb4c40e3726fdb3ff))
(br 175
(pk 8 24 0x44d855929d0daa57a1eac9dd0daa2b643d8966636e1f03e7627d4fe5e70770fa1afd3baa4fa04373788675a755e03adc7ff275d5caabebd8ecbcfab9e964fef85e5647ec73ba1b9d4f0de5dbeae76c05aa37b7dce77f737c376f8de855707d3aed80ab2d453dbbbd7b17cae05fd0882c0e01d2ed4f293b8e4d97847e42fa5cde05fba1394aed661e13a84de1fc871d86f274eceb6be43b06156aaddce77dd4878cf8bbe1b93a1fc739db4110fa186ec19a87f058ecee9d07c467c43dee8c3b03ff4bc3791d1aef2311bba770a87fe539c9d6d6b30fc3)
(br 173
(pk 7 28 0x9d4b8767d8fa7509dbaf17b1903faa4bef92feb20faff2a4c6c87fa79f17de6bd93e52178e79db22862ae2d39bdcedb0f355ac3f6a21cde6b8bd16df2f605568be47ee23fee526c8451fc9eefa054246889f51815161fcab0a8bfca3ba3e8b17c836ead56b11f7bfd43e19caaf57)
(pk 9 33 0x156edfcb4e6a9d21e735ed7c2ba1370dc0e3792c03facc3c72c5eea30f356b02fcc8b30f1fc0fe193a0bc19aa61ea73ac6f1ba5c07bd8c3deb5ec0772b0f9c21729d75f3e0dfc3b7c8846b203e6bafed8d454b9c3fb7511c59adc3b0661e17e1bcd3f1f30daf9d83297b039791c2d119f5a5daa9f56496d46f35a9daedf72bb8164ef28f6d7df2077d61fdb2edb069f25a9de6379161f218ecc3c44fc4372b0603a7c761bf0ca40187cee6a8fab5ce3548e8ed187c2cd635293975f10cf961f7c0b17c84aefa4e71f235fe93370032dedf4fe8483bdd05b5371d88e87d0ca2e1d96d06230d51859acca2befbdd4fa3a6a4a717394d5df0fe6b1ac433a5f49c62a4fbeb259bee5aa5db275dcfaf5b5f3b14a3fda25d0d1d07dce11b947b51d9092e2cad17a2caea73f37d3e35b561e237782dce0e56bfd7b97d0672be296f7e1e6e10cfeed92ce6b58b988ec0b7710ab876528f9879ec39fef28bc6f10adeb47e3110eb5ef4e8f916ad3b2cd5c37b527d878ab292b46b9335fe5161cd691d193ec3f0ceb8e1175e57ef9ddeef35ed3e1fd868784ad0ecf917858f6436fa7d8b86f3f02c0cae1a97fe85f624661dcf30f49c78e8e6e102afd15a3e87)))))
(br 162
(pk 8 34 0x1aaa7afd1d47352a8f61b2b60d5a6a48fbed86b327d2d1d19c61fd27180d3e68baf6c5c1cfdd4badcf9c6a555bde8e6c1b2464ffc23bdea553ab0ec5d1a42ea4f148c2ad4da9ec976c1cd49d4bf77a398fc763531f8ebb5beaf1cfa95ab3fd1d49c689c6f6f6eac1b7cefb0e8649ffe9c2de7d9835ab59b0c61e06b797fff3ba648c3d4f2677ebea57e2926e2b7c5f1f345cf152e9f3957f4f1457c09a89c52f372459175210b56f356cdff53c5eb0ea71fa0f1f345cf14f0f638ce2d56d5a8e68c633534ebe28556e9b7fc0636f4b11fef352591753c53ba03556d4f47a7d61d18c9356233a9260352aff75907539e28baab4ee8be3a9ff6286b839ffa72d9bff205)
(br 154
(pk 7 27 0x273c8f43add1a5d86e5e58422754d9066b0b68c064d07e7c574e9a810fde69f3d91cb34ff392c76b5c973a4e978399de3d96d73c067b8124cdee72387b274f875b7420ea23c9b5f6ba147b83bbcb79568330fcc07ed4d1da8fa911c752f107ff0189d3e619865b6a47b17b5480ae7af8a870834380d19f8787546439bfdc75f84e0207f0c8baf17bcc9b0b1fe3df79954659f38b6eb)
(br 98
(br 176
(pk 8 26 0x630a4d862f05dd6b566a53b5fe118c27feb42eadbd271addf220ec38c3c95745c7fe4cd596c3961e0b1b98a4f1c2730f68bafcf91bb7510eb7add30a3ae4a3fde1753ad1c654357c93145b6b5b20cb7987a3eb56af1f9d6c73d8393dbb0e21e7cc3c376afb47530a3fde4bffca778a77cdac231cb6f90b7db30f258c3e7cc5f5c2e49f28e03bf5f878bd55b6b71e6182fcc2d9b4c592639f817af77463ab5de1d259ab0cc3d66d71d417f7b241f8a8f8c3cdc3ddf8a4305dff0718ba98f457c53a3c9a3b07)
(pk 9 28 0x8b14fed89f02759f80e2bc0987c588c3ff4e8045e9d4fb0d4f426eb6ad834763e10ebde7ce77c1c778c9c5c078f987c901ab5ff69b9c851c1dbc0c7ceca79b9076a10f0a2cb6d2538d70c8fa14731ed62a0e43bb86a63e29728e630c054f1ed15ea4254701c6291fc15b5c3703f86ac86e7b7ca39a4fbc8fdba5daa1bbad077390a3ab1405e8750578b8d5b5d5e8ec7cd68adceacb54eb7d90ffc39538dd4f5fb543e47d862faada4cef23f3fad9f454c3b735fcc9f4b30dacf3354face6df2972d939069a0c5e3e61ee4f353cfc171f30f7989dbfae356f7638c853a68b80df3a95ab29ff48e58c2558b60b798fd662f390a88838c8e035bd4a85a985aa5ae83f787f5a419f4fa830b44185d5a6b6c3c0b9d0fe30f8b14eb7b7cc4c3db461e4198eb8f3037f142def34b84fc6e7b18e3d483ea785b26368c3c3e373101f8ff7b54b4a2cb184373a86f264756be483106ef368dc753d81696d415a0e93c5c028f9fc74fa8f49a9c3d81cad168bdee479b0da6a07c52e745b942c6dd7298afa29d6cfa55b0f35c2e2b42e6cb68e8fc6e87c7))
(br 103
(pk 0 0 0x0)
(br 110
(pk 5 9 0x16c8e9858b8d5a346e1cc6f7092d1ed301d30b17ef)
(br 66
(pk 5 15 0x39474694f6203a0dca0b30fcc9beebb6a5baa6dc203)
(br 102
(pk 7 35 0x53cbbfef35ed8d5927d2eac858a91dec64e539bcae7725962a9d61d1cd2735ee4bb52cebc9fc19efa5aadf31e2c42970279b8a07feb4dc78e98e8635a79f60725d87c1cfb21b9d4f1d98fda9840425717778f6d4bfe8756132b851f)
(pk 9 34 0x1badcae439f38c066de0191dca6a558ec05629940b6de3f79a7da63fcdd5e9a97327e8f610febad7616d4f4b0c375fd29e97c229e3e9f9b1878a70595df641dfadc27771ed86973ebb71cb6774d68d161324953b6f8a09605cec37fc76af7d4dc7d1cc6e29214ddd437041d39a9864f7e3f1bb4a6fd499fe6b127db8e70c591f570de5c853d9d449927f7b56ac963dfb80f148f86efed30f5ab2ba5d169f1de9f2d9879ec7f0753d0611e0f5857641d2d830de3a4996136f2146e87324cab1406dd4438b6df75d2a3fed57d8fcee8b2b89bd4d3cb57c22c31f57a4dda974d7b8f603c9186b71cd3a6abc166bfba147b30f2de833de9536f12a7bf247ebb6ea3dd18e8ed1742a4e341bcdf87b2b2de64b926de6508f76ecddbdf7ded749afd73d0649bc52cddd2de42bfd1f799df8e696de1bb28731b7eeadf1c92dd8719784bfff8933ba724379b5d076e59bbc86ff9ece1ce4ca0751c0fd0af9fef3545987a5842d3a4cdaaf232378551c7e9a5bcc972441d8705deebb70b753a811d07867747e5757987fd05d76f777b752f85b9b63)))))))))))
(br 131
(br 111
(br 176
(pk 9 31 0x9305c83bccf5ac1561def059e8ef2c5e3890bb6d7c36759baecc3cf56e252265a4a6c8386dbaa732ace5db3adafe582e6e852de79b9d30a0cf404549fccc838d669d439cbf90d66924e5264d9fd0717a6c2ace35d09cf357b2dcc3c89079d19413effb1af89fba26bd459ab7524be4e7dbc8b393ff3a6bbfa42203e83372718313b3aec9bdef330fad0cc2249cd4daecd6e163b921306132ff8a438269bde199783e6d816e1cca9b5613acdcef21f757cc74419adbe07fbc73ae272f883714b89de6cb3935219484774a7f4189daf83e75a745ef971275e96c931c9133be9c77cd25249998f4d59db9fe9c6bd9268da36b935f1bbec3e9a44520a43edf79bec177d3be9c2336ecdf0db50ab0f858f33941998cf3604dcbb8d483938a40485f63b4d79a6d265e16f0bb5a3)
(br 66
(pk 8 26 0x2680f1a4650ac6a5b9adeb93ff18d3baa5417028169d1553b39bce52e4adf60265654835ba9535f92dd244dc68d9362fdcc5bb6866528cd73e4de8405c2f640da36c9fe8d53a6908dbf5c6f0a83a2fbb74c09a681a6c85ac35138a58e3305925c8cf6e6b216f83a37b5cbc4dacc4c2a0ea156e7f9ad1a2329725ae2fb1c5fe600e06d9cb0840c0a2ea0285c9fe9d962f80bb283973307b28c46e4729d03dd97300566d46257387c3d0bcac845bce75cd60a51819abe64eb5fb40bb5c1d695edc26b6f8084dbadb8be2317ec8e6143cf5cd96b2ae76efbc2f7db0f)
(br 56
(br 216
(pk 8 23 0x137e81b5cab00c3e47f4c036d00c14d78d16f7d0abcd6ea541d0b1b6e6230b6a66078ded6c5b739edef46a8c9566bdcd06ce19b8866165202be97c6b87cc3d1a558a4260e854926d5bbdd2def2166b788bb5c5f03d90cd1f0bf6e7fb657326b5fe82c46419879d6fa155cc5f01e0ad922236d3a91bc908cd9d6f523320d1d11c699cda23b98be47cdccae10b9f68d16f0b5b8542d7e1ea55cee48b084c228d1f1d4461779b66ab63380a0b6cc6bcc254b6651ab36f3ca9ee4a9c8e6c8d35d1ab79e53f8ea9b5ba95233ad7308bea6dfe4d2faec5220dae26d9f91e9e4268fa6dc941db2a785)
(pk 9 28 0x6f9c5460780ee7c720d1a7f8ea2f80c8efc883a7b2ceb58aac20e5078ebdb2df5c9137be379b669be761331fedc3987f120e4e5bb5c369b62e01fd30f7916c8b13b92fa61ed73ae3e469f72d8e41bbc05bb5b9f6ce46a31cef9f5ac079a6d407eaa3e6385b49340e776cb6835edb6f393a32b6aceb4b5b9a8fbec3b2704c0b8b47cc3deb6591f3936149ada13ebe6bb54e713216580d8bbedaf8ef4c4e735a88f64d50db65dcad8270b02ced2d01ceb26b28de4ef138fd84e3be710c5b549ada30fdf00e1dcdd7087a91bd39b1c6d51dac532e98b79a9fdf661ee71ae9ebe11b56aec82772df69bb87c15bd2e2d579aed36a702f0bd013e9a9f3b2839879d68fa34cc52339a646b74b82e0508c2c76ee118dc70ceec9d1568d0a2fb2cebfb473235ac770334ef6296c845f66b14be4254604e279277ef840d81a7f65be4ce4646aad4f55f00fe88e3a5d87403d246bbd94257c7925cdf5a5b49b697711948332246d73775))
(br 162
(pk 5 23 0x268d3c56ad7c2a275ccff3bae4995aac8d3365a1427a76b9affcbd1a818a507015cf)
(br 98
(pk 6 25 0x1c41622dbd76778a85e4afb3ac27d6c84c3ccbfab70d87c06db79242a2f0fcd3bddc6635b220b17c987295895b4fa936b0cc4416abe61e6b0daac46c999e6de82e03)
(br 46
(pk 9 31 0x4d1278e779d30f7d80f17d00f2618ad6f713fd6e2ea1bcd6ca8f4545bc89195b8f5c9724d13bac726e35b9f780773cef3edd65f62ee27581eb9ac509cba9dde9c54d0dff4728ca6116f0e30a90ba54f93038d87a0c77fd10914b5aa4e28837d257763569b2364c419cb5006b7d38cfa721b3ad629b8f4fa83e480b4190e93bcb082887391ccfe1b0b84ef264c06b98be01fa61e058089d73c5ceb12a9847aca0e305c87be28015ef1655719256f17c1d4d9dee4a6cd71a0e36912a2c2674290ad4ebb35a68f556058be44d7853fd736b6456fb6ab8bff26830f7bcd5f6bb456e16a4369b76b1d94bb0b8f45fd52dbc1102c061faf4eb5b9c50b50b308d59c61e6b260585daa46e2faf8a65726951ce3b9ad246cd99c61338d8aed3bb4c9ae4a3a3763bb5a414d7769c99d6297c173492a4de100f9a06019b78beb75d99e953e81dd48d3bc396a3d9946effb8b3a0c73ba895f90fb364c44e7c730f3adf22724f4cea49a3417358170324f4cab27fd71aed6e422cd4075bd3fceadcd772faf4c700fea1cc3d36f22c562e83338b0be4cc727929)
(pk 9 34 0x111bc4f0729c53c9f11c99b3f82cd62f52ad3139b9b789ff5c951af07984721701da1df73af3078f6c1a3a6a6b05106374d9b7b06e49089cb653dad9d458c2f21dcdd3f8187283d21a90e0ee76a89521c93031d58336f3c52de01e21686d43a4dad828a79bcd9ffd52260082bac3697d3fa6c753adc933fc9f6147d05e118fc63f73dbabbd963310bbdc3af620f7cdfd7cf2494fe6fe59af76499780777708e74c427731e4c43e9b84140b17ea81f69af74e35c8a4c6bf7fd0db5b9a34fb54e2769015bea345edf3fd35acedc703c268ab6b34c22ea0746f117e1e2c2b3e3264ac257276db895bfc4a9b7aab6724db1a1b6356f1f64e9cb702b3b46d652dfe64d13eb64dbb1fed33b8bdde5b0e284c4bc96ba692b12a2c2e14c27735eed1b0a3bf882934e5e7f8a3543ed7739242a6d32e14ab3e88b928b4192b35e37e4d70586364c92f39b106a545e62efa2f0d96c5842a7140a9a6558a0f8a839988308322d71795625392e49220f5b0faafadc2a930d8c184c7b7cb6f47ccc8d9b36a7f6701bd)))))))
(br 109
(br 117
(pk 7 21 0x47c982809d60b855c2131980af47a8f2380767f4052d9f4b239f92690f9673a69b7482c82f96471b997c58ce70ea59aec1947633c8140edcf05ced2f85a8d21c598388e23cd01d6926659bc7db24b9878c3e4c4e02b0185ab31769730f33d947cb8febe48fc6a3)
(br 99
(pk 7 19 0x8cd4b327478838adb19db3691dab69dc182d9b5cf09f1c667b345d93a6cb4273b66b2649c7c8d71fd9073cbe42b1ef4e28250c532bbcdc9d0502d7280dafada31e2c984f4f018bca65dd40edc647a3a4422d50833272f10e63018dcbb839ca8df623c9cb92620fada30ab0f1f284f15c213729262d369cac6e71975ce58be9)
(pk 9 29 0x1879675b16f770bab689c870642fad0ca6e776a9429310fda4fe3879775a73111af0761e4b9adb0f3ba308e5f54907110bab4f376979958c3ae5c8e61e93cacd7499d6257a4e90e0a1be23c42b6f4d40509ad8f72b63179adb69ce528b3bc671a7f23425abef517fc524e5d66168c64259018ef632d8660f26f0809b08173b79640a191c3cd0fe8b0cf4b8404634389d4aa5c75cac630ad939b9c4630cb84beeb0594216c6fdb8f89f8f887ede2e73bbdb9cebd9a8bcda5683d16d2e1011af3fbb8be97126835688ef333237c8bec7834d89f9d09d60d2d07a7353c8eee2773bd74e154789f63d2235198f949d6a2929c2531a3be51e469334eb9b6f6139b62c36f930a9a80de64717f4c01e269a3128a4e7149ae0f6fb171318e0e49b53c89c662fcb8d746b9e632f1a88f1c2c8161e13faeef273937705725d84508bd3a21a73bc33133fcb3d6cadd4bec9cef6deb9e01cadd63dbb642f5af6e2d3014d8cd0acd596b9e31d68e63c47ca4996f217151add5f32e3961e38e0cf4ad1b5edbbbda6dd4460472dbd73cc3f546a1ce0daa8c7a4e637723c0c35b70177b5f36f72acdeb69a7453e0cef7aeeb9e0a60cc65fd9)))
(br 110
(br 147
(pk 8 25 0x1be3b0588aec5b1ecfa871b6e7639bb0659479db47b2a6cc1ade344697dc91a61e28b2f6eb1e5b7b49836bafccc3703dde673c9aae673958d49dda657c2359abf22468ace45b02d5605e391e1f02fedaa11fddf2fc8ccaed6aae7ae13a6a111998fbae2a5166abdb548416c909c22270b8d11e4fce47a5a227d0bd21fe1603e3785e9344e353363bbd39a3d6ee7696f8d79d694689cd4db17cda6fad173d75fa6bb82772b75fae6758ff1139769b46f03c9bb9b1c39cb7db57e9f6dde83b272e6d5dc2577673ae02d1998f2324eb27e12f)
(br 161
(pk 7 19 0x110586d1e09b1c9c524972558839a0d97523e7f089b479c7d48831bdae842df595b4c6e9d4d46a6162edd47b33b2c5cedcd51bbd66dfa13f39367de83dbd1ef698c6f8e6b8f7ebcb284422da18a77)
(pk 9 25 0x2ecee05b64eed714867a61bc79c39c77cf4d5a78e09812c90e711caedf4670b6b8a4b9a3afd1a3dda77633ecce3be546f17cd7fe9fedbc13b3afda61bb9e13a3cc7958c78d3bb28ff5cdf4195cf1bcbc1cfd1c938de1edf9964e3546c736978fb7ba66ed9ef26c375a0bc10f0b277a13bb8f46de8c5f428b3737211aac8efaed7d90cd8e6e79df958ee0e8edada35dacac85368f058bed7717d9b96eef04ff405f62ea29699dd1a0cef46b28ab0877372297682c64a0cca2a05b5f9c3d2f214ba6dce6fd519c871eef3edba7f6a558d5b5246273edcd2e35231b6b8976b363d426b85813bc90a77ef39368f2ddebbcba85f1755f9b786f9fd1e4ba3018af614d7ef0de856e1176d0cb9938bf2c91addae422ea67761b6e6ef2dc6f41b243787a456e85af1a18d73139bc851afa8f232f0f33ab35f895dd86c86b73933e218d2e6d41b6ff389cd7c2ddc7fd8c169f21e1987fe746b7d8e4fa11ae6f558d5ce7a9f77083face1afd791e93b2cd)))
(br 103
(br 66
(pk 8 27 0x6f25798ea039244a4f4e3331dfb1d1683a952320b94ee53baa548cdda3c95f0c854559cb2d1e159fd71bcc2c1be9c4ee55b83a05de5e7b241d1c3b9946af4677e0b837af6b7bf6cdd9ca19319923531a46419252ffcc2a6742116ee7081c0b7ef346992155deb8f30d415ca3dcc3793eee02d92488d5fbd42b649cbfe12ec4ae5c726887094df4ec623535e80b8426c731855ae4647ad4194afa104e876ea3dfb31a3fcfbc0b4db942ab8dc48e9af3368191a87c05d91485b731ae98ee049bf63a9dec677e38da4a01ccc03eb9de39e77a10e5dc0f9396f72a6bed8e632146b5de63312e5413bd213c8d58ab137131a3c756bdfa31ab0f)
(br 36
(pk 8 28 0x176e4931bc04ee774ff065b54f1cf9b5c171998cf28d1c8ab46a3b3b6496929fed5256d747c5b4568b699c8cd3e1c81dc27f82c9cee0798db23b9ca421cf69b2a4ad7a724c92a7faf4250ba9e07182d9552a46d3a3c3281cce8f1d4193ad16e57125256d738b931be9b87bc414fbe77e00e9b13a9efd4a83cc7c19711d8f66956373ada60277bf37bcd3f816e1711bc04197d724d6341c5d47255be82992c75cd0e5fb0f)
(br 176
(pk 7 22 0x29d7b6c8cc050ac2dcf9e877e48ef1f83bedb08a483b52dd0886fb2132419353d19b296f1e3bcd1d6233547945dcc59b25df7afc934d1d53e9fc4ed96de12d39bc6de1505d36935d8cd6ed90649d47a6a1419bf17e95d3841dc93a3ca934857e12d38dc8fe9f4458797ee29acb3cddcc3db2ab)
(pk 9 30 0x22255bb95f64d073da89d1e6f1dc3fedc4a0391bcc7b275172751e259ccbf26bb8449de605324ce461523a146fc184a0b7593577ae6a81764fb6cadc16958d71c1c5a8b6fde6c70ab65c247236bfd1dccbbb32dcc0591ae61f037e1c2d977e5cc0ac272572bd607b7c6f1afd6ea33bc9dfc207f1c64c298edad702f4dc8bf0b4ce64d2a5f829d6d923519980a5ce3edf32b8a6908efcad77dbcc8d393fd73029bc6bee8721fc715637c98e37fda09d9cdab2c056ee4ecd31727ef17e65cd7717513b1c73739b2edd62379fd0de253b6da4c8daa9a4e51703c877e8b3380e7df93dd88d3ac9c2cbff31aec97eee32487798148e6723b99344bae7d45a3eb9bbd15bcceb2addad9657943fcee3790f2491a4db267479c4d4a7771bd268f16b5de77f363baec92d74dd32e601dab7ed702f08ee8d3edcf1c6a22bd95d4769d01c4eded166a0981dc2c73667daa477d0dee60591cd88f7c9cd9378ee0a4ee9b924de677256d70b4c9338a91d90c15f469193ed5340a66f5b78321eb95fb0f))))
(br 84
(pk 0 0 0x0)
(br 101
(br 98
(pk 8 32 0x1484dbee56cb5b11479b5db2a955f117724ce93f307c54d1b37e2eab736a3caa4527293ca8174e0b75c73f427dcc9a38e72c2a2ace5ba91e9a6d357a473bd9996c929df50e32459fe28f44ed97d8cc04195b87216d747accb223b511c6cdb1a00e05f25dc73be272e7347b6e8e8db1ab3655597d8a4cac78ee6569d4f14acf642947a342d5fb2a473cb1da9953d3ba6a346eb4f323a2c16fb01c8404eb19a3e3aa4c6e67396bafcd76d7d03)
(br 90
(pk 8 30 0xb00b8d7a3709a5c0ea7273cb9452dd4c19981e2fb8814650b1121e973ac4ed57fd661b29edc379370c68ab1384d0e11472dc1efa11df109c40edf2f83703b500f8d1b99c1cc6ad2d1da3affa9edf708be7591a8702dab0b2fa439e9be6837273fc8e2972b7ca7d38cdab1f269975c3533234146adcad7d904e3316d1cd7184cd5163b1fe0a16e5211aec8de4d473969c2ad76fbb94e6a438a5ae219a0433f323cf49b3f8b698487745d0a931ab390aa9c29bb63)
(br 206
(pk 6 19 0x1d809bcee75a752efa2953cfaf3344e5dc7806636b80a5f4ea34d70b3c9cb380adbd1f09d34dcb98beb7038b982c6ece2747cc65bdf4554ecb)
(pk 9 27 0x728e0d40ef8a49428e79223dd8280b660b2061547a142d59b751ab2f86a6e3342925b2dd42a756bb065f9fcab5cf13bb51f365e9b51e9d03065661b72405378d11af4656f47a723955f2788f77500af595b5d66c93649c04663dc1c9893656c76a96ea03e233a79345f1380b1cf4d47a6ade4038056a7aaf9d73419392ad957249a8ca3c6ad1a2959b5c8f967109da983378d584f730da9e498d5ecd06e3c6602ec9e40b63f2c9a6a16fd235340bba855b5de9e45f648b2dbc1dcd0ec9a4ee55c66d0b11d9205f685fd7157b24e9e91f84468ec2c85ae6617e3c2a23d3c00f730281b65073cadd1e05e59242a5ba16b89973b363d692627248becb6cb5ce5309271ec609c16a7a5dc808d58b2ad11edcc74e6b84e6a331ab55ae27d9498dc0cee726311d97cc058163621a7f149a3e631bb928f18c6b34b788414065f391c81ce48b2a79b53080cb79943981b02cd3189ec5016435a664d5ccda8f98d1e37a9e53e4cb08d51e5b0be0b6377323508cdae4785806b9b54846ed765392357a2d8de75ad92a6bbc89b733c8bec923c17e6a767))))
(pk 7 21 0x667132d680c5f09c94277285cd16d7182ae59a168f8ddc92385ab995a5f2b42f070ce4ce4fd23df5e433725c91e6385c8809eb5cad36f91e3c1783926f2fa033badfcc4d15019dde679bf11eda738dc2c45737d1ec997fc93b95b1a7d3d7917f48f493e25da1cbb2f8262a3d2c8266e3305096fc2d6ee226292a902e7487992476ff99dd734985a034d469730fa3)))))))
(br 121
(br 176
(pk 9 25 0xeb10fc66abc5848ca737d95d4ab232cc43cd7df6c928f45b5a9cab2329b5d854726f2568b3efd92cee23f75997e8711bbc756ca14195f9568391d24bc3e9eb42734efb6be4a8b182b39251ab6f9f9eb2b645a48429ae1713592c534ee28deacaee7c0f68cae41fd648633e53d9f38a79f5f9197fdaa5c399c8f48afff8bed94f8dbcc189e8b09f55d7cd0a697f664644a8b348d93a25ed966edb91085ff6bc423f4d9f06c85de4d9f23ac8ef675fb491bb8580fb3a742fbf3bd1bb67fe6c128ce53929cdf8f68726ffc84765da1a2c439f81f330fcea5ff24bf7266c4792be81599277873d1fe6cc507bfaed9b41ffd63a6dee6d727cc5e2ea649e28cdff4782e8d89f4ae2aeec171993f4e9b159ef8f17c0cbea3817b98bcfad7f64f37f92d3ab589b45f6d4e9a648bc877797)
(br 186
(br 167
(pk 7 26 0x7780e435da733ea752cfb1ecfd4ed36323c9251a6f3552d9f2699935dcbcfae4ae68f8d803a3e6ba8deed4dbdc8fce7a90df2dfb34f64929f4695c1605bb97bb61b6b90e2c4a8d6329d53b7c190a91b1eb9e9b25a6f2b5b425f7be9b4196491c4b4912da6df6b3ecf8920aafeaf95b12ddbc3791712c4a9f4b6ec9f6abb97a127ce5efce268de9)
(pk 9 29 0xcc1bfafb25a3e660af9fed72bab7c76b995c262f0d5e733057d2d62ebb8b10ee73fd33edee3da5ad518f6d366b2ba3eb9a2c96e3af9733793eee73918eddb6905d3ab20bd6675becede379f71565a93ba11166619bb5a67cce2a486e721c8c8b3b0cc4cae3d8d59f773cb8bdc0e9d06fd32580e2774e7d4e08fcfa125098dda97fdee0b237dbcdda43fa3cfb4f673b8745a9df6d7f8816766be7be9a3496a79ccd7773cc167e7d1f607ef2e64712885a603f6be88eff33a6e747dfd3f27ddcbc790a8fc76fb114d9b54e2f2b634ee460b3ef9865a40b0328d1e8d4fbe91c4a378e194879f27daa1fdff07a732b96627daa30eed8becf88cc84eb5cc7e9b7d0b07de232a592ab2211fbd68d56539cb4174eb9ce94e7614fab3ec90c4bc8e4188b5c861bc7924128188643dfbc88e118d2e72d8385e9d0b59c43b242fff85e767dfb0391e497d1b00e4fa118dcdaed55056d7c768c218de98eb017c5736ba5b3a430db3bf436463315d40fee69a3d4fa66803d8376d1cf4cf3ed10d3beccda971d9))
(br 66
(br 196
(pk 7 18 0x2750d782ec2cbc9db3e27bd3c3fe7195cef24d8d9c436ef2f8ca1b20d2e47079a7d828852c0f9d1d45f059c7dc2f4eb92777527c6c0b0da5f190bc14f26aa5d19ae0b43ce243cff1c7b8bc1677e26b38fddcc5b)
(br 174
(pk 7 17 0x4391fce310b0ccbc2fd5b14e9bb68daa86051e7b4fb83b7c05131e79c0b0292ca781c5b41c9a03b4ca7ebf388cbd0e2180816f747c51edda2db9f5487884317b19702cd372976a98b9d189dc8b424b3f0968f03bcf4847a6d29a6d07c926b25a348ef717a7d2e3623897ae19)
(pk 9 28 0x2dddb54ffc0f35dacc1b28c45643de0d7eb3624925f5443cf94eede6b9ae1c53c0e0b7b8bd94439d93508ccfb05d7f15ab0fce3f6f71db8721a73da6ed90ef807b551f15ff60adee83b54a739ae71dce803e9e9d6be9f4bcd10f545b26f39bad7bcc7642efc775e753c190d9a67e699d87e3b8eab29d6f9c4ca86b560fe653d80f6f91e7da9211a60b4b90b89985ed7771dcf61b237d8177eaca75c53fcfb2f886e637ebf84878b39cf3fb0857e83814ce2c334705e67de2f90fda0fd4e3b598cc5657e8685e6fbe27bbccbe21e7da604ef22c1679b3a5cefbb6f85bbf5399866067fdc40ad4a7417f7b226fd89aaceeaed029374c66164260c0f716f9acee19f386d3aacc59f6e2a797cfb05815be42f3459f7a77310daaac817a6e126f3bb5be8b4381605cba7f53ce49baf4e4b92bf4e3ddb9a5cf2bf0de98cc083b3068667b22601d4eed779199cd6f779a9e1b5cd5e43e9)))
(br 56
(br 167
(pk 6 21 0x3ac338f90d0cff6980d071f9d68fb53ff708df752eddbc218d232488e9eee4bdab4e89d3177a0e055f908fd2fba887880b6467f67d1b06f7c1bf14ecd69)
(br 226
(pk 9 28 0x6902fb8b64b5980efa85ff99dc5de712ba3e42e7775390e758dcedeb569d1ee393bfecb886340fd39e7a6799f816368c37d235bedc4ce39ceac5a5f4ee660182c2d53a5cc4ae05dcc460777863de03e283a1cff17f1ca540f65085a6d69b029dc071f9d665e11e6a7b9cd57753bed1bc5c264ac5564ca2db4da46e838150bc925de46901ccda64b0d9dbd6ad3b7e27d4f0199267b21286ba79729f4c4bfb23e0610e9f544eb5fd77717cbb53bec8598a0535ab93ada53cf94eca12bcda6135d86c96f7199d68f9acaff48fec811f4b7a3c8407e2098250201e5f8df8bfe3ced2648ee21c6ef73ad772e8cbb10ec56acee2fbbe14565899243ae6018039d7913a78266275d2a218dc5f73bdd4f5cdf4e7575ab693c9d4a7e397605bb8d9c5debf2370f244271970103d730dbbcdad62353d584eb42c1c3f7d90c076bee7638b7b398f660a65388fc3f99cd)
(br 216
(pk 7 21 0x13e474ccb3ed81ff4661fceb3b79beae04d32f8b671b9b9c6f99ec85381d38f8338b650ccca1647db29f19814269cdff2482c43eab9ddc0bd23bb8b84ca9d038460105131e7fe83994e2a9e218a7fb4f7b9af9adfdcb854bf85632949db025618e9590b4e96613e725ceb9f25cee37c413d210e9e67340cb4f27c0705cb86f8bb675cd37)
(pk 9 34 0x1590e2ae290da754a8edf72e79239b1f8de4b7b86c70f708c39ad5932bb657fa719f3897c6b7bbac09f77335415c6138ce64947b9c3f0b0fceb4b8df3bf16a9bfeee1c6f329585d63acc3876fe3c20f5ab11aff064368532441f7919d707118174c0b07c9d7fc61dbe0f1bcbf773ed2a41f4c8c2759c7bce20ae75ab2f82627c4c878bd056388990f548579738fb99d4adce692efb70e6bb8925c34f38cf9563bb2bb6d5029d68b39038d74e82dfa4301b13dce7629b2b90c790397cfb233de0b1ca6d1ef33ce7377c1c60aeb0ffc584ac279a54c1580c83fba262cdeb2320b52a0eb12b85a3103082bef18d5f4d8b0b38418a55075840fc1febccda471a34950e207f4178b8a779709f94e7d793582c06a54ff4d8955bc72570b93e3fb986ac7536030f9c41e475c42cf3013f1c58ab6e8bb9cd779462311fd0c8f20b1b34d3af34d01c171c355f67c0bfeb568f7ba74078f98ef7259e40741c5f25fbc0a028d8f2473eacafd1cceb2d89f71418368c062339d4fe29f0dcd194a7e3c92ec830b34d160a53cf7e2073cc4e8148ce3d9f78070ddf8d67669a0eac9d6bf02fd8063398be3a7506d326b1700f1d1e1b058ed1cb8b662e2db8c7cddb233))))
(pk 9 29 0xc701f1a8dee8ea64906a7ac53ac677dc1ccaac2ed0d64bc7538a7a59ff6de01e5cdff74fa6cbb1b10ff14d62f9a3a90dcf0385e163f110aa9e774759a559c816197d86deef36531fb48f898ee2658f8d31fbb5a5f67721cef0b7b99c07c70506de85daf75fb9f89c6748570711cd3ad8b814375e0f74b9ac7e22b84b2e0779b314176969a95031ff3afeccad25b0be72fa7dab80de61b1789a41f17dd7867c720d95da12b58eea308fbbc88d4220cfceb23028b6ed47cecdcef35212fbc9a9f26a184dc3df91a764df7439a93a9c20b38bf646f249d35829a9a78cbcfc5b202a6998062cbf6a52e9f53db2e146994e286643c774c4f90efdceeda2ceea786334bf77018ea4bc5f17bac526f242bdf8edaa037fd7373ac5d314f3aeb3ef0935acc919995b3ba875cd3ec43d98ec26dd467c4338b36cc1d3c0e0142cebd25f8060bbdbda9028023fdfb65cecc517f065ff791fb427e746ff1fa3f4e7debe2a954d86cc71c00df8cebf01324073ba0c85a8532fd04aff538ba9dd428542d62d5242906356052497c578d43bb4d717e7d42b1d4ab334030e318d392ece9f01e271e16cbc90abf2b)))))
(br 111
(br 176
(pk 9 26 0x3617c7861c3fcc38dcd26a17d91f39817b235cb9cf3a25029d96f987a729dc934315ba31b85a5c0b57b926918d907d93285ed95dae79356f421f06c1b2ce5b07017d84a7b349638d7d394e84a7974308d35f28b4b87cc1b137c6ac774e05d5f2560885b7d39b062745a5db2969876976f19d769b7c9888bec85a52e218f378c475a5c8661fcca723cdde60247a4b0f1a5e8ab1b21c9a1b3798808bc1b4618a1f30bda587837979879291e02474e05cbfd1563e75f1095c579bc4466e8b1eec9d6256361609ce66b26efb486ec3c73cd2357b490b5de76e0d919117d9bcdf02016bee739f5c46579ad34e35836ef2fdb5586d7660d062935a7305c17bd6517db098ab0837c436e2b898cb9ffe0dcb9ffaf17a2b7ba8ea2c658393fb114998d60f96c2f799f46c0e86cccce8c17c6da5f62cc4dcf162d995f2e205fd17b90d216255b9e68cd69bf7bc1b4d7afa34d9d27f4b0368f64d2d9478de9cd7641d2c15f35a109ce33a6e05b3759a369429fe3320cc5de574d7def9071792d87b5)
(br 186
(br 46
(pk 9 27 0x1a792b72b40c93797389a8c9b9f63db258a0a39017ae5ce372395741883a55aa4f201e9b2485d686777b94fe22bb5bbfc5da0dd63bd8ca0fe807579ec0bb988d4bd92dd5a37f2624d03e455b1acff34e1d2b1ec0575a9cc3c6bf47713d7c43ce4dd701c4b129b6728b73b876b90d7884458e7701f7c498db58d7ec42a77df09aaaf6fbef678b1725f23d9253625496bb19a355ad95cc1bfa419351e06ef18929662d2ccc3f5c6aa730fd50dff677a4f4cd38b8524d76fa49acc169b7d9d02e5a1d8559d159340a4e0df3935064980f6701a2b8f30f2cf640b2e6577c9e4d636e74b749270a3569a59274e36a340e29f52c69f8a3fdde70ed30e7548dd74d8885807df3bdd62cfc8ae7b19e9cc3d7c522b2542d19c6c0a016cc0c1f6464e2cc2b70daf8bf2ce051280e9515c77a0d1bc6140b6210766f97902ee687)
(br 56
(pk 8 29 0x84af7233a351e55b92e42dbe77a15cc41ab92d7646915b9e7e4f97597c556d2a3e46f12a226b368154af7894737c57e1e714ff3c50b7e816063bc9bf42d1ed73ac6ba3d1b55b369bc3782f5b199bf162efedb9ac2eb37961ae83f9215c68f8ceae758836bfd0b4f9b30a894921beec062104f5534aebb1df960702f1359f296717ccdade22c066f3e7492b851ab57640377937164b359af1a4640b57f310e6911f94d2bf8908e52b249f3367cfd5bbcd191a46d9a71be0609b5b0f08bcc92338a8148c4abb237651f52ab995a2d7d1b4ae72d97d2f66d255b8b7b281a147f937348d1f12a1682d035c652aca09a6956b7b872caf6b1b196d39d7d7989d5ea732d878cc22f31291936cab69c281f099e63e4dc1b1)
(br 66
(pk 7 23 0x4d6946a6d6e2579eba3da48fc189535364901b6447b38d813ef479dd1cc685a034d0da331658376e310191bbd6fe61619ef88dacd75b99562f30281f466d428d53bde77d7b7c02f79b6f96bb2deb7db7cd7b24b2f00c9b55906155ba1124d767799a8ff2f12aecd3626ab934f5b34f068f7386cde4da70bc4a17ebb0f)
(br 16
(pk 8 23 0x8d30f6ca175d1e659f3de25fa2c29338dd837fcb191ec8cb92252561698d2a36ade34e5e992cf902b38168f36a9cce9ab746138e2f90b3b89bdbdbe75aecc3fcc0b4e934de42f33ace5c2d36fa9cc3db27c82ce49cf949bbc4c89b261ef36b2691973d278a774fa163ffe46b8d3491b85a68d3baf922724147d79a37cc7996b79e6468c926ce851b389adacd3ace4cb8d234545b054171e5bcce65fc9de6b461395f07331972646f97918a586bde57bb99c145757a77548f7d909d6df3690ba7e661e2b8e4c695c4ae4b7ae62bfd1ca326d79d63561e6d0380582f791a4df2d5d92f)
(pk 8 28 0x4d08b5256af19a3cfb8ee724cb6d31d6d38b3bd96d2fa418cbd49f7bc3bcd59956af76d2a8b08978ce95fc85f26052bc668f4980adad9de835c60b7de43c5a31195caf7235c18479c6a9ad79de2659fe71939b0b0bda6966b1f7b5c5366ab28bcc749b1236b7e601fc674830bcadb7caef9219aed3bb846603f344a4e1d735be6bead79838f693b74de626d6f49aecc596df47c59e62acbc14f96ab908f39bc6be95835e3de9369a953382ec88db2e126ebcc496773926b588d3916c737cbde63361e34ccb96bb249ad5e46cd798cf1e24978149a9b392d35ee271758ccd25b76c99a969851b)))))
(br 196
(pk 8 23 0x20e9d83d3da958ae729d09a7eeb7c83fd88c9dda7ba0a3a9bafcb2b4341e9b7c85aa49978052b77c6d6f1ec0da3dd4df23d20594636d738a2ff31afc8833788e9caded32e3abce706e693a6f579eef380fbebd916161bf549b3a6f817175e4e86ddcbda16a3196be22ed6a8f1edc3bee0caf6b1083e77a702c9a36764d7d132680eaf45fdf12bc0792da826426520e689c7f80d1a24f9dac6afb79b4c966f393e508bf1cd31781c03cb15ed337d6995d391bc807117da9c16fe2b5d5a2f1d995da6ace607f065b3bd8e1aa6deea2d8eef2caaccaed4b46a435e3d80b6ac7e2fb35bcc5f1f11815d617bcc85960fb0f)
(br 161
(pk 7 19 0x29ea7bcb75e7173031b1884c2c1b8d22cb673ab4f60b4335f9d1cc266b6f9ddf4cc61eadef4986a876563dab5ba8b144ccfe4137580503e1026e743bcd4f5cd5e3da4d18761ae0e772313709cef23de58e702c4eb7b4a7b4dedec641b43656337698e0b579dd7b76a14c3f5cd7699abb6f6ff31879a78f1605e0d968e60570b8a198dd676b42677356fa1)
(br 191
(pk 9 33 0x11a794ea2c16f3010298780cc71b2de871e7845b0bff2937f147522ccc7b0cdd6e480aa7ecbbc8d966a43d814050efe29b799c29e6dcf1da0c03987f78c3fec9afbe1194d4ee1b09a6d169d0b498ea6a4efc963ae6cb16db2423323e2318f89afb7cb85628a4ca0f1dca7b2a74e78a0ee70d7c3e8d4f1f3cc141b790362c21f4684f8ed71ff366b86db4d7a703e9b5396c967d11d3ae3419aafa1b570ae365bc96d77ca3ef2010543826c7715ec52276bb55f6433f8a7a78efc46b166eb2e69ce81db247db2c74fe4230e9a32a3bf5ce66138cce3ff759f6c3c30e4fe711b1db7e689d1f6c836f9e75cc30f53d07c2010500776eb036d330fd9059b4e4a0c0b9ab9a3c19641b1ddf202fb6c8cd5d3b5e21c0a937cb8f68c3cbc76cb78f607b89dd8ee114abdaf858edd31871ec1f14b5f0171579aceb9d3f88c6d34d7df3cc0adf2f816c7354bb5f6fa740e4ea58dfd94217b0f2692c03abdcdcc7c85a75daa727ad)
(pk 7 21 0x10ea2e3310e7b13b855ed372b561fcad4642d7e733e48f067120e67b221cca0370ce88cd96a266998f3afab9e0389dc27d9a79e0d95b13ac106e6b403c1dc55efbda166c85bf06d4e3343cfd6ea33c7499c49a87ef10ed35ec44529d0170b913a04144e7d69a113baa0523fa69a6b5e5799776eb3665cde57b5f6fb061640b0f))))))
(br 101
(br 161
(pk 8 31 0xcb353a03b844e22759b6b7420f989355d8e4f9485b32b1844c6e69daa5f8667ae1654c62285aa5529fd595b8a4062f95c96c78f31fec11f2e9d4faf03dfd81c5f5cdc26321e1321888a5be774df900ed409f5cde925cc6de63ba0efa670ce9e8500f2602f983633c706ee63ed3d088cf65ccd4661ef1daa21e9e9f3ed0859cb29e3303866520611b91987396468d4d7a3b8d9d6ed211fe3fddc4a98c7ec5c368f1fff4eb4e8d5bb48de62adaa03bcd6fbf17c7251dcfe4d53197f9371c66ed53d3eca355341d17c7b428278bcfb1d8858cb1fe660f8148d3ac7318e413038ec7ed45f215cde6161b0137f9653a55cf8d4da435eed97f1eacadc6f7091c96df8b27dacfa33cc5)
(br 181
(pk 9 36 0xf49c79c742b981e3b26f11099b65c2632b4ca87016f87a0ffc46619e381d718863c7fa765c2c2e7340ed96be1fe873ac85af8fd1622161bde1e6fc1d8e2a53ad7c87be44393a2c0e9731ced8590e731ea770647f0b65be03a90889d1ed92b617a346f721f19c4d45bfc2f544d0b768bd3adf1121e732d25fcc6a71c4e2af5507768cc04c696bcd1c6381d3b3e47819b7466be629d769940487888bc71a7a5d962f199d643d16076fb68072b71d16f3236c95b2e473685b6321edf016a5b844760715012eba734d53d3094fe233038076a96b84de634f8548d1f5e4dac885d735c3272064f9728c5f118a92f34af4d499caecde470948fa7b6b7d590121ff4717080b64769a5edf01bb696bebcd3e0a1b48729ecabb354d03add2c2aedcd5af564e40a4b571db19a39b8b8403a7b542d7191923b7c86bb1bc966b98a6b)
(br 186
(br 133
(pk 4 10 0x1f4863542333192571b85e6edb5f)
(br 109
(pk 4 10 0x35db2639f2bb5f478ed34849b59)
(br 193
(pk 6 23 0x63351afd5936ce56e5c7f45d573cce93428f6ab24d895c6f1ab5dc796e574990e5e316d10e17c7a6995934e76c8a2c03231b0dff2f3)
(br 127
(pk 8 22 0x1efcbff31d855f99171ab2fc957671111da0e279a1699265eb9960c85a8c1d7378a0e334fed739238d0ed71355a81d1e9f29edc2765bf32403a341c3b84f3f7eb731b1c19325cbccbc6dead019ec490b0b936854f346ce2b7cee635119ff2edf72cab0384c586fcda673ea353ee46baa46b25e679bee39c9b9fc87e3fdcadc8cb7f36be17cfb5b07fdb8cda98d8e3f13007232f16432b98071b64ff239b8c17a741f03e5442b71504e07d747c582dcb2ffbf79beb1d3f919c91b4ec447f4aea57e1ce5169fc0a465719b5e64d8f04c0a8f08cd19b511a6d798175f3970a7c8fb6352f2e68bd90d7ea6bb6760cc148ddc8ac549a716a8f23af1b)
(pk 8 23 0x638599bc255f9117f14ebe407b50dec921e3b9a10cd9f08734cdc21db84d4864e4fa59347946b84c612a125aecef3e656a4b34f8cb938d6b93e44db01c3bcd319c97b6788b79a2f6389c7b028c7e95d1f3b80e3b7ad0e12a61238b6797d479ab0fb3e72edb523b6bd9a690ec9a727dc316c5caf34ee629cdaf8b2150dff4e34e8f350de664fee4849cc9c9a9659eba2ebc16b89d6332189c359fcbc968f1b0cb4990f9f0ef88f64fb95642f226dade9ccb47d26776336934c6c49f139080f5e53a59aa2df20346f3)))))
(pk 7 22 0x4c2c452376b88a3c5e5dd7925db2525cde2b64b06c3fe9c523db7d88d5a1ca77706d92564ac86f339a42df231139316be296a1b43f728d1e65e549a2a26b5bb04a870cdabfc474e165f935ab28199484c6ae42c1b8f5988b5c8e3792dda776ff988dac4607c8feb8b5fcc5))))
(br 117
(pk 7 26 0x148be5c933d9a150deae6493fe6d249a306444cac665e9a342d768cbbe038f08996368a5345efa16b3c79a6fc92b70c6ceed90f24b4c2d658bdf4545f1ec688c8cf1e8c3be9571181858f30a832229a9d49afd8d3e7fadc299765bb406497d0325eaf251a71e47230518d2cad696b30f)
(br 135
(pk 6 21 0x198afb1ae7c7ed2c69a53cbbe8bc7117b1a18d7b21796c9fc737ebc6db38d7f6b38f27d2c9f04dad5e035d91bea1596f36d2e477db314ceb3250135)
(br 133
(pk 0 0 0x0)
(br 161
(pk 8 38 0x5d3dbe436590bb6ef55f6b92b2370e3f1aa1e05a1a741d17cf3f5e6acbb63d9fd7b6fafcbf01dc20b616c7658ed957abd82dfdac91b7c85d38f3ea4fca4c19859da7a6363bb6df7daf626c4039491c5675cf9133e55c57d379910e40e9cd96759192adc3a75592179b7c8e1eb0e859176db427d885928f919956675642d01a4c7b53d1cc2c8ddc20df4271e29b70fb0f4b7a7f27c9ecf9a798d264987c2a7cabfd09b610d69e8443e6495ec526f1dff2579a0e403df9dc6f9f2bb11cce6ff8c5195b832313d1693f2653d1d1a216729e8ceb26e38ddaf4e3965be5595b9b50af31bd3e292391c58b7a7d683781d5e9f27cc74ef3238a5352c03261da74f6b)
(pk 8 29 0x65c1d352e0bafc39855669cc93529c3e35290ab5c0b4bab8a762650a9edb8d4dc7d32bccf595b9e1625458ba94edbd76831ab6cb2c464c7a72375ffc8c77c5f1ca38ae971887fc5b27a0999ceb6cc1c579a31a735f3eb17ba96b2ad95f9cacc7b5ec4e0f99c8858ac9942cd72b38ce67cdb9c29b5a1aabab48eb73292f7916df7c9ad7802f2c9e0e53eca4c4a5390ced39b7c6aae539acb9bf34257ca5cd5176e709ad7978c5f54e8c41b2cefd9396b0b21cbbc87d3d6a1595b2d262fafc44a7fa02b35324adf30c81794b50d65d56ed3294e9a3b799928b3d1fb16fa7c44de4b)))))))))))
(br 133
(br 154
(pk 2 1 0x11de1)
(br 152
(pk 5 16 0x4d6bd29b5d9d68b01423f21bed6ee131248de27)
(br 105
(pk 5 14 0x19bea740641b5cae5dcafe8b1cd149708c6c3d36fb)
(br 135
(pk 6 38 0x18e856e5decb1dbcc7e42d49adc3831571fc8e5257e52cd13dc215fa31c6643f4889d3e6a2531a4cce0308fa58826ec0f59a3ed7011ec1)
(br 159
(pk 9 32 0x33018abbd1e1dac4dc7556c6f59ced49fd7c46871f9371626c6eef05d7b6327118cc41cbb33b31bc39e496303082e2db52471268a5635168c6ce4dfc95b3a5de38c60cf1d3ad15cc4ac6e1333b1d8cfaae09e76bf64993e67a62311dcc2fe3bbc33cb79afe08c79b09031ad661231ddf082677aed4acb2ac8d7ff41723a4dae6d419961eb1984f1de63f13b9fe432ed5c13b6c62773a148379d9bece4bcfbd77f425d6c126f26e4dae23032ed9dc88cbb24d1992d55684a2d1b36c463b18c60b6c6c5c63fad42d81a766dc2418593ea56bb5f73afc8c1bd8c835f91ffd3ad37095d0c7dfd317cb9caebb458c398ed4d6d521a7d6649df2fc42c731bcc13f1dc8258a2dab5c62bf5fc92f96544b6ed6dafb9c72ce572561c90fd315bab44a27a0c2ad0646b9add96d64fafe7d3fceb5ce36bb8717d265707d732131462a6cdadcd67dd7dced1df14a16596bdb90628bafc866db3eb113d5a252bb45718fe357db75219154b3a39358260ba53cafcc7c2638d7e81e9)
(pk 7 32 0x821a3a7b6e1e6bb4db15c0f33928f4ccd372d85a44f152f5a7c27ceb9c7630e83e981e759165a68811fb7cd4c7eaf6437d98d3606b332399bbb7a6e2dd4872943e52a7668271fe868904d6dbdebd32ba4ddb1efe9a6ce090fbd6f8d46a6736437d98cfac4050a2c3543762704766cf58ba3e8d798eda67d669a41af616391ac4c13ee54ae8be1236dc6f))))))
(br 157
(br 176
(br 178
(br 131
(pk 8 33 0x3b6b7b87fb088a3e43c2795b6cb5c4c50653e1e0fb06279d835c39ae7ebf365c92e6f1102deff2358d9efa3ff3ffceed394e5ef04833e41d20c4fc8bff06566d13acd603c6c443bf7419a5d9ac8e6c3f314d5396e1a5e6725c0b1aedd3e8f83eed738c38bcecf3f702ee48a6c9bc83913fc970de8918b044b7dc77a41dcb8fd6735a80d37b45ee04165e6c1a2b3f41c83a2414186fa70de1a1bf9c598aa699d1e37addff41d1ca7ed07e83a3c7c470203fdda403f645650de7be9df)
(br 127
(pk 7 16 0x2110b2add2ebb393f9b0769348d89fced1b884dced47bb532837a47b45bfc974d989c995a50f25ecc2da5dc40f3fd6659996687c130b67e868f88dbe6297069a8365baf07e75a1599cede5721f2e65a7)
(pk 9 26 0x13cd46b15dab9ddadf79888edafb06650dfb2768edbe2a5aefb13dcfa437c58633797dcf74249e8a7c9f1ace58f1b35599dbc8f4f9bc2f727fb5ce52ecde73ee4fa6f787fffc3e0df1ece11b5c5fff324d7e4798dcd8d5ee396b1786934e588eb09915c4862a4c436ae219a8de574da6177a2cc52447f29fe57249dbdaebf4990cce0dd1970091ef772d7b64769672a3c767e09e3fb8b451f4fa5deb7390cede25b534ab80f65779092e635e7235f1feec653f06c105e1a30e85af8a970e8f91426e24b6b1ad24ff93c236b06d791ebb4ac6b0688d5d66812a85685ad1f2503fc7b06c5da022614790f24d7ef9169a575e701a24c749daf58a903c7b3662c96ca229b30718720cce4bb14b5be3f0dfa44545d988bd9421bfb40dd103594670340dbf1092aace5495b9ac652caec8c5e2780acd2c4b7ad6fcf3e4d9184a89479947e5174e641a2dca0d1107f344352c9fd22cd966b624f0340f817104c8b9c66fb81a4e68c84fcb1f9948eece26523692144cb26907d364671f76715c54cbc1a7)))
(br 214
(br 162
(pk 7 18 0x9f6b4b4860274b5e18d6ae02fee37b527e5cc31969e6c8f991c859367e3dcd624134e227f8b37635bdbcb609049fa9cbcde8f215fc61d628b29b6973b895622150be9efcf329c49ad2c6b05e5f5b5f90c7e221f86cbce55b6b7ee1fcc92cf7e5212ec2c0bdf1bc930936e9d19af86ac356860e656fa3aed0d5fb7b4483b445f254ff0d)
(br 194
(pk 7 17 0xf97e3fbba79f2bbdc3f3ac61e3c9f7fb5f1b6a7c311827afb5189aa7c191afac853e1ebfb31ca9b17cfcd30f4483b45ac8f9fb7d3a3ad2e6bafafdb69f27c93cad137d763672a7dbe0b426b1674ed7d32f7378f5bbb36bce54b11)
(br 210
(pk 9 21 0x359db26f9391f8d7764acee8e41e627c8bd768e23d7976ed35310ad98ce30b085cdb7f8d4ffd12ddee3574e7c91049ad678e9949b2e9d6e1bf0c1663fb80f7ac769d10cf6361fa6c162615e6f539fb2d89c38175e5be190dc915e887b459383da3cd0db47758161fd3a744f3ada21b26dacc39fd202e6d7675b2a352f23f949d9f1bdf2f703744f36546cd6d8e62ee8639bd195c69b655c9ca0b5db0d1c1385c4f213ada2775ae5d19341b0b7b81eca728886c75e1bdc696db0d3e1f9121f911a7c854e76f0e18a7ca193e229607d5e3f0b9eeae12cfc4fe72f39729deeaf4dd24b2363924f609dcc9fd083f138f60d88e5970595cd5a5ee4f3d90f6bb87109f9ee455a2fadc9fe9c45d7f1cb595c961ffc8d6f90cb44347221fc82deeca02ed66d988895c4f3fc65e938a1f14edd11e283a1b2683)
(pk 8 24 0x4f90f36d86874db7c96d24e8fc16c30fe65b7b9293c735d772e0953f420feed2b12f355606ef897a44bddb4df85e3d8da319c7da21c2bc2e7e976bacc4335afafd184ae90ff7c856921229dd7be5b06c46de0bbac4fd7b488b2ef77230f5f1dd9ad2d634a642e61e59110986976db44965f896f9394357ed7395cd36c33f69688e43871b61bba2f43c8487eb0e5a5ddc65263961b94c4831bc3ff96324dd7b481b4e09f5ff71ce8b6caf4c92deeb306f45871f460690661dcc5957a9c5f56a14951549b6d2ff3489949af6428cfd4e433fc892e7ba5c735e0d5fa325dac47a46387bb99fabc5903d0a10c2bfd88bf39e559bcd2c4bd117c2e5b1877e0b65))))
(br 127
(pk 6 17 0x10731975790cdf0d8c5372feb10c3e7ae65f67b20ed46a970db755383577b27ac627e651cb531fedbe458ad7e32a5c4b660f7eb4257c7cd24eb7)
(br 184
(pk 8 27 0x4636e5394d723311387f6e676fe192c2e02f876600ad19ad9ebc3347b42e854d259dbca9bf718617bf1ab7f88992f57037a28395d347eef2125898ac73172c786a83b9632029adf63b89bc8393a6b0ba3d05bf4e11ce8fc969a41898a4658c9071c92e5bb1074d9d0dadc83b503ddadf2592e4e8b618f5c1f1cc76f9f94e97d114f07d2389cbd6f34589c963f621b82396cda4bb971fb444dd3dbb872586c1b696a4b9bca7df04f67185f667c3f9c3e753ef590c0f4fe1b70ee77d9c3c7c387bac6f9a5ffb7adc4ec731d341b47070f6839f883d1085af4869838bd768f6391e1b887f724c80ef9a535a8e41b1beecf78f2126e7cae5df29efa4f78277b588745be32eec4ab74fd3ec91)
(br 190
(pk 8 26 0x1192d71e1d36b0e8da88e9d7b1d90c27cc825635e41715da759146eb072c837e41d12bf7c6d810966f0d2fd944b4e89cd6fb68adc8a8383627651cc58de228fcd5a35e4e87e6f410d92cd78f3e59bdc59ce87ed519c937af61b3acb3bf6f90c838129c7f9607be304c41ab7351bc83c3a0e451fcd2fd943582df1fe8910d4999d0fe827bbef8eac241d55b12a3dcc2ed3adbe63d787b8ac8e9c522bdbdafabcebdd482b30d914d64b6bef711d78ea43ade5b9ab3fcca41c0907cb20f35a217)
(br 97
(pk 8 24 0xd829b0d9d63fe2df35b8709f1c15f52a4130e9cdb47b940df74d9777331d9d19ca35e1e8863dc787a40d20da29a128576a613acff0737785cc71fa3c195dacc360d80b1f0c0ccc8c4461a5f071051b45ae3b5992c04c706c1c2741431bdc89f7ade6994d7bb197381ec7090690e0eca6885deb59ceaddbeb14cab0e35f241917dda3a88f2c84b79de3fe29b11b3865c335b7dda9b25b486dc9de24edf9d9)
(pk 9 21 0xc33781bca5721307ee993ada282ed0db7db241d9420ec97786ca53b5adc2746ed6f88c345f00f23218383e43a611cf78f590e0e70f13b06ad6ea82c4f5b64485c9961b754e99d087f219c87e0d8239b30d86a69d6b563b0db2bc30ffb5a299f59c6b0b7ce3b26cb288dac4776ee8c5da72bb4777ddf2570d8eeefb64ab05d3665f5906ec07918edaf2c46e721ceb4c2dd5b22749d973f656d6d36af4c9070b8847f68bb42defb643b65f5c561d96ae0e3f3292dda06d9664d935939079b6f83497fb25edc4326cb9bc1b4c8de97af1af45a49d692765cc424cbc104e967e31379db6e71d93677c4b8b6d67fb640f7799f442f2cd3a82d6620be59ce83a18058e0d416ea59ecb2d387e41db2b15964e856c1a6c86026be883704c78f2f7a5341d93b446fa7c39f)))))))
(br 152
(br 158
(pk 9 28 0x1b171f07d3facd7b1f8c3bb64ff260796f4ec7c196fbcdda8b22e19c85e93011b00d252de7fb5b21bb6f78fb5c8729c3ef95db889cde4de703e3f0982699674eae2380a684ab4830db8b0c7683ca69e888f82ed352b89c048710c1ed4915a2fb4222dcc9a1609e0ea53dc1b0b73a7d344e8242660de721b331142d3aed89c2505ede8e43b53a441e3a457b83475107f2622293019a45782f702e3635838178623dfd26660ed071581c7aa48e99daa5baa4c062412a71ecff5cc16476de338667b22a0ea5e20deb3330dbe595a3a418328d3dcb2477b7a2b2549f1ec5e8ac854e5bc5b069b784988953c3c8a8713f5a3dffc3d916d59ff01bdf524fb9d862f22ae6238597f9341c870bfe4019ed8b534a95a5fcf7c93e4573d9ef86f220d38089c8a3b6f80df6e71ec36c35cddb21c16fff69c5054a0fc7)
(br 174
(pk 8 24 0x2372aad1e274f98888fc966b3ed5c9a4bbb08fb70d139cb3b4e05f0da7395c9bc5725d99249afb3b60b47adc61c4efb6be4317ee00e69180abc6c331fb50920668a8adbe3627b547a2c2c26ed8fc4e42b7258d4de310df1e6ba7d205847f72eaf7b97bb51eb569d06ab8aef24720de61508be91f918472a3c97c13933ee946b2b9253e0d7980d1e962bb912eae3603da94b7382314e96e1f97c7c166b0d7cf2e19bfc625f2dc548b270fd6f1afb93ae7a73df49ee979a095fdbaa757643bd68b76bfe27668ed0a8f1f9fef35bb7dda478f888be119b1b06c07dc53f4e6f6f1af682e22b56d484c1989bb448264f93354356ace6fb4d5ba34f926360f24c9f6b7386403e4d3e338201e8d4b73c3)
(pk 9 30 0x29d6ae09ca246bd15721b7cbb41caed4d19f0de4e8b2ff482305366db45aadf139abd6034bbed0934852e8b1bf9c07987a6759addadf39d7087030b21450d65b7c86bfa73384ac4af9b3576d6672711a85fb9eff653dd87ef7096f8d9f65e7bbb63f10a5cd02c1b4d07f48df86115aa3c2aa74d62efb45bb60d769d6bb71c18eb270869c3627619a7f69b2e0d82d4ec1abddb4789c7fcd35835c5762f4bab8ce574bf280b99cff0691d66bb0d7c5daaf4e8b35390db0e094e53fb92f8669f6c973f599eee44e093dc3e0d378b3f71af0dbeaf178d8d6a706a95715703ee73defe429cc1b0460c6f6f84dff41d2ed35bd3883370ca73f390de822a10fb8e6095c16c38f0ead346a3d7e24570bbeeee4ccc130665782419f22827cadfa706bb609b53446c0dc987d730222ebc1f97b94260782c1abdabc4f76d3ba67da1352e3ee619dbd7d4ec181e429d43004ce689a8f4452e9a1c4f1f)))
(br 184
(br 126
(pk 8 23 0x7ba082ed34ed6caadc7e7ba7d6e59bdd0bb6d490de6e7ed4986603be37c0c0e6b895a5f64349a7504071fa35f905ee03a3e6c19f2b91344707dc1d1b0369b79ac5478cc0d9c10d19acae364d07484d6d98f4fb9da89badadf66cd3ed71f8cc1708dac1e1ad19d4468e23935f8d4c7d9c6a4135d93ac460f21e6c23ad7b2033acce43b246a227bdb80e35675f8ff9c69b513886044307917dad243937aee429e4c0ef93405af6288dce6b41e19aa9f2cf5d1ed34b)
(br 96
(br 88
(pk 7 15 0x23c6ce54b3955c6f15c0e12b13952449d29b0cdca4ea65186f5cc145723039c7ecf3ee029af8cf943bd2fbd91344ade4e57325afdb3cb67caf762e9b1768f1c9d9ab71f38c9c755fb8a5c05471a9d9fb0b0141679cd8ea37b5c054777866bb02b49aa6b592e4dd3ce6b6b98120cc84417193735d9be33463a9e4073387b76f5d3623199bc02eca0b4c415b876bf7c3)
(br 97
(pk 6 20 0xb9ab2a472de438fdf6379c93ce19072cc37587fbe055f967b261a4dce7cdcda496e431c3f30bdee39c31b3dc4ebdf670dacd2055fb649dcbe5)
(br 61
(pk 6 16 0x11dd905aa6dff3942ce5f36f8166bf639473ecd4de7e57415cc1d6badd3641f3238de05fed1ec44900e161bd26cb9d333e4c80b65051e19abafe0e8de55b5d36dfa7)
(pk 9 29 0xec1afffb25d85bb496ef1f80f1637896ff8e58f2807573b4d61fe7317647ca0b31426cbff830bc6299e53fe968fae631571e59c161b0dff24a802eef0c96f33586c8c63ca4157339b19c0b33df075279ad26e29a1bd0905884f46e705fb8ff90ceb5fa3c72bf1fe9a7d049cf42216719560da7c928f059c8fe31c1877be21d93321f4812a7e8219e0dc5886dee02d95ab0c7416ca9dee434c533ed4efac3e530e0cc650ceb71739ee84b382669d21dabec5cf61064eca3a0e74e42662ea7fd5d5afb20f286c6190737aac36f744ad47e1be14324cc54f755f7295c878553a851f99c96991bdc9f31ca6b2aff9b246f723246ca4ccc5d50721cc2255c93ed05b243cb1ac6b974c80edf6957339610de1994e2c21d664f75733cc28fa561bc75250ea37fd93f86c7e75b675256ffc4b19f99067eec39654cc878de8ab627c577a9c67ce36a5e6c1ab4dbd89b257bf1af8cf0d1d1ac6c6be510e9179b28661b94fc1d9fb1273dbac12eefcbf0fe2e74c33586daa315d760af9156e67353245fb0b9daeb9b7d668f692ef0c1405f5854bb35464fd38df3f6217eb41612ead67ad7e9f76e588e3e0fd8bb4362717bdcd6fb2b9affd0e17))))
(br 216
(br 56
(pk 8 20 0x27f9693330c89a67c96023f0ae040e35c0f3a19fde643fa714f7e57738fe5c21b5699a3df4a5d1602bb7d97c6af730eeda958a0dcfbfe8517f4c4b19f280b3361a6a77dcadafd0ad501e3fe6cd8fcd705b4cd44a0706d371e4d4dab9f6963ee7794f726f2a2c4e8726b0f4818d402ceb5587c5a4c32755c0e8f23e8758aa7820be0f47dac2afd9c1395e77ec34fea54039af86e4f3618ce15ced221748591fd4b1)
(br 178
(pk 6 14 0x6f83c166fe91ec6fe1b5986c402d31635f29a7fef9027e1ecafe865f807df3ddac83b14980d8a6c845a80f0401e0f1)
(pk 9 26 0x853dd9dad89cf7608d734f7748f223ef305c5890b0734d04fc03b4b5dce8fb0c16a544ee283b9115806169903d06e220e086ace624a7f9a5e485d54b8fec39a51e5f23c4b0333cd86b86e22f8c664ae01fedced202bfa42cc32de6fbf04b0315b7cfba9c9bdf739366723c7db2474782c2a9bbf538fc01efd377641b9c0bfb94abdc0df3864cb65eb6ab9d37ca20c877c8d74ffe6c93f048e8f82df2258193804076286f26c0dca4dfba4ccef9fb1aa6f481700da68334d5a5f28eb5dfced91d61d2b9516fb1b09ab05aa2c7e871e516d4914055281bd63dce9eb27b7558a8390789b0a0ec8e56181b588f7b98becd6d303b5645bd61b17c865705b9d1eed8fc956ca7976cef932279b37e6de649062f8fdee791798b7558a8b41ffe0d92fff18fd938a7d95cda6e72b92cd625c0d3201ecb97dce52f84ec40316528d78c1009aa0face1e0ee6c70f538f68b5f9aca762f5b9f48060282e28e7afe4d535209adcc96e51f9734dcd20d3b7daed2e79fad29cd41b6b1bc9a02fda09052675ad5b7d16e77d8bc0e7121ac56fb65a91b7cfb9ee9bff0ae360dece93640f9f269049b732ee66756ace3ff6cb4b9f94fb2e6d5342f2b)))
(br 226
(pk 9 25 0xe02d301625e980e5703c8e667785c968101fcfda0146e2d48033e976943bec43911ef860bc71067c4dbf356e0ae66d8ec47c0b9109367e5d0e164cc029a9f25bdc5703e0d8a19a0e96a4bf05b5bda297b4fc236ac9745bdddb211fef8b9e877bab56857254a3ae3b109715b43b1695ab474b15a69ad529cdca429303ccc07f6b8b67fe769a6019f1dba60266d93b60f2be4821d5f24666974df738bb6d589ae3cbff09f02876a50a3f118156e3f9973be4678edf4ba34c9d6bdbb6a502b2d7e3abb5b24358a21cd7111f0b81276088603c75cca0b8c28773cfe187bec2463788f0cffa285dc417f66193a3ffb2e3bf1f73b04828661a1e72e98cd6adff30fb5b247224101e6eec826972b4cf731c3231652edf7c99b89040b524143ae68f833c33ad051f20ec987a443e58672672a3e2fb0cb2d485c4b4cda55c4724ccc8d2ee2028f8d926333adb3ff087d85a901fb0ce69f661d3916b)
(br 206
(br 97
(pk 8 24 0x13e47d053e3df940c70f73ce90c82d56e72ffc03e96f93affbe4aff602cea6d0b86d724aed7e8f1fbfe5cf490802ae071337e5e4b186ff20dee46424b6247bde9c029970eff8be8fa3c7ed301f8ee74d9a9095c3643df00d04e49663f633b5c4ec71f90a3df62f9bee797361b5bb46addf94e4c3caf241e201afdf69f17829f7be4d6a7ce9359c98fce4c8e4c7997382a089c0339417926789acd5a70c2295d6f5f144a0bdcf2b)
(br 61
(pk 7 24 0x11417d6167acbd732bbe516991c9bcc5edcc31bc727d090b4e02f1d4e431e271198e93ed873601c96e1b2df21b1e74d32bd80ce79f4b9f876d36fa6566b74eb95762f4bdf816eb1333e031bdf2624dfad7e2f9aa2d1f2111f2a9cae043d73387c4d34b8d50b4a19733506c151f2b9093a1efdd1e072e73e4f9f807d24ff153c1)
(pk 9 28 0x1b390bf0d4ec4bf254cef90595cd62bbe57e36018954b34c07dcbffb9d35c7be181a9c877c4f8e1f34e49fc701d4f2e63a5e3c01cb86ce5c739ff9a69730cc67cfc6181af62f2105a9c0741dff47b97b463cbb7c0303eb35c4eb2d0a5bceb2946cc99a156fbb40a064f812580ef79b0070d32038bed7478c71cd657216c28fbb49c276382dbfa4974d00f4c847e860d86e64b65b8fba64c4e5a4e5ed21a7c0c02fbaba3c57d300c7e439700d09732f397d603982ba782137a5ee25e989704d3ed06d86f24bfba41e29f03173c34da6484098661c1f5b512e1b8f23d2e1b4d6935b4641a73b7ffee236963a69bc8b6941bf94e7e1a7ee6f47fd935a5da3f4fa3e0e53df85fcd62d29cdf683b1cbf721b3ad047e2952c07479e7b49d47b59ee9a975f81802b256b68c3cf6fac464dbf47b54ce0a3cb2de61b7b9ca14d6ed69fff29ee89922eedf71c97a3e339f932f217e582f99bf173cbd7e03d72fd5a4cbcbdce48cd504bf8fb10fd3ef580c0f4b99da6fb3acf26bce4ba3ed78617)))
(pk 6 15 0x23097da72a1713334f9c0541da9324e9ac71378fdf14e90a5df203a9c7b34e2c4e9ac7ff9db1d0cc19f9bee2c1b4b3b6fcce46173897e8dda61b547425038d7cd7b42ea77cc1))))))
(br 188
(br 154
(pk 9 28 0xedd85f61d61b19581528f646ec22e443f605e68e7d6871ef5ae3ff2ee7cc302875bbcc92d522505a7f3cc6c19395f8fd8e060d9989cedd910c03e1b506c01c37158ea76fcd869a19bd4e1b26c33ce914eb7fdda6ccdfb8fc5f867b859366b7ee70086e68026fcacffbb7948f833dc1be5af0c1ebfbbcc5ec77791dc3b94ae6aaf7389c593ddc5210da4dac3d75bca430bf0c6bb22f9a77e4760d260db39860660df66b4d21e6cc7df3064e53d7c7838ad5db698db0c9af36b06e7cf7cad5e4b53e90d90b01d0cbb2b82f94369f32a5c7efa4d901dee9f2f0ccaed67290d358f3210f2b7c6f5b80e2547a65aaf588b4a7e9c05a1b4b502c5bf6c8b3b3b739b872dcfdaa9dd921c19fbe9367ec0b9a22b0b1ef1c9a9f992759dcf8624f7139a8ccff76c0f2de934d807cd8e0b00e23c71397b647b956b144e8f126d9cb944bf3109785e1639d502fb676c1f7ba9e6c0b81e2cd901d4fc401c6f12f3397fe7cd74991ddeeda69aabc069fde672d609d0e013db8b1d5c094b34cde03fd93eb736cae45fbe931c79f6da66a9d6f90efb4e62b60f806f596f8b230085c76168761652cc9278e6ce9f700fcee3cd2ddb27ebfc30d)
(br 162
(pk 8 24 0x1c4df10da5a9c60bed3ea73bdac493e4e47d3f833060f11cd1f4f9d62df7b063562c96f01f9585c62fde6a09e24447deee2e5683fdbcd51db040be194f3ef59ab06fb6f8e29ec8e7a4ef35624df07c56357135bfce34a3d6d46a9d3942c3b1113e1a9ce56189c87b08b790e923e428b1ec97eb0063fa6246ac0f00f0616e94ffd4837a5a6c84ae43739af8de70f6a82c5e839fea736c1057de120e9860e92d1e0b0309d4edb2ec5a45b4eb8077f1cc8235e18ded2439f22d87eb1ef8607488ea2f62ef5896057f4a1ac5c3f8a96aae1e1b057d5b05db394a70d1bc37a6729ab3175bd2ec1becd507f7286bb41e25e2ddb0b1f9ee0b6a00f8b58a12e776c377c9cf1ed0c078370c77cfe933)
(br 178
(pk 9 28 0xc5ff354c29cc6f20c8e1b768364618e625f6a3a41f75077fe3ed719f5491f379867e41fb38e0c8fa0916fc820f8ed8eb14367db171db1d168e730ac273070c7ebf7df38920b5df68b4e63786c8323bfc5b0d7c37da5dff4c23f9a8b64186dda9307805a68b76a735784b1eb5ca41769ac45d1e01dcb56c62f07dd5ed341c38b8b5ad538e37915db1f9041d6a1bffe0c47f832e258dadd5c9725f0d8ef70eda8071ffd8592e35e3a9dee07807ad6ab9caeafdf1ee25aa3f3173a6c07538afca0b06d1c97c307fef30da808ae41c133b7cff430b78d78e3f3df7c0b474112fbcd44939d695a5b06d4e6b57d239537166a4302ebc966b25cde57fbb5f4f87f831ac329a69e922c24968fd39ee0493820167ec486f760c7f818e60862ff93188fc16034702f4a9ef5a498670ce55795c04c3a718dda159a7cc8efe280ca79b0afc4492efc469a390b4e63f4b94ad3817ca4b30c97ae72ab80fad2f0d)
(pk 9 33 0x39b920680b4ca5d73e505c2ddeb36bae61fd040f49e195ace8c3da0cf96c01943a096ddab87bd67b4d6aa4e3d5256bd7138c6186fb781a2382750fd9c61fcc25cd30c5606e5661964ef01d6139282d7c757ac8c490586d5095614d1b1ff005663865cf94593f4f9aea2e69d3dfba419b276bd18876702faeac2e77b78ea1fc5f4995f170569ed3e1b165eb3ff0c3e13070c48e09adb5d36f59c86bb5ff8f80d1e2bd6db018d8609333a0fb4dbfaf8c62b20a2be236e7cce8c9fc30b68776c58ae1dd3db556e4b38a67656256bb9216b1007e5033fc3c3d0fff20b5359ff2333a7c963f1793f4e1efd6f6f6b9af861bad49bc9053a4102d4f161a4101f8bfe72c561ecfcff8d81f1f96506027dd4e35bcd19ec21c2c6c79059abb4d602b49e18073ba6b3520da6a77ba7f94f16c3111648783e9))))
(br 192
(br 158
(pk 8 24 0x2fb5ec0f07c769f31df73a8f259f69f8b1f917a245a1803d2b8a124c4b8fb449c41dcd4a86ffa3ef5bed660d5faed18a2d8cc5ebd8fc03f6d1e0fab8ed9ab90b1a82c4e36212b80ef37382f94036628e166b7ac9693689992633bf0c51c179619ab88e0bfb0cfdcd101c330b49a77bc3d843de666b254ad0cc2d7f4fb44a742831ffcbd494a5280e16c3c710f9d73d20cf490ce53f04d39efa239fb3dd0cfe40e7c8bc369601f9e7360d7f314992d3a223f0968bfeef04abb5c8783a7c933b15c3341f4425cac190efb023509625fbb8b4b7317e66fb38ac18d50e3ab92d4c7c5ddfcd62203310921da923e587e6ad14fa1d3)
(br 178
(pk 8 23 0x8f9bc9bce3af0da24e7db3b49cc3971c5774ed14225aec5e976ab89f9dad5e6d321b2b7fdaa5db86e711c35a5de06f72d52d363dfde6d20df7007ddded3a220d8c98a5429cdc38bd66d361a5ddb6b24f06356f9ac244e8b57b0613a1b48bc6dca3dc6c1b7bc7ce5fb06d0da4d13542b14ff9ab0f9d4e696199d2ef31790f5ce729c4566e2aedc51f6ea59d780bac12ad6229f44340fb4c8661e93f24f064a4b9ff60cd74ce5fb01639be0db56b836069a623d835e66bd26981bee5eae1a67317bcdcad361815c807353f1eee40f0d2100f6e5bcd34efc6bc54eb31acb88bf7214bbeebca760dd66392d30dae9138fdeb76d35664309eec67e51b0b)
(pk 8 24 0x1ff5cda4d66a71127ffece29ff0d768d79c03b0da7ae5d8b6036fb55353efb38aed353f0e27b17916fb3569a685ae6af4612f5ab088dff1f8ffb6c176a85817b987b9fdd6749d2f82d8684c993aae72a5c7b6f9a85bd6d73cfee74d64b5388a7c6f02f0c01e22d83d16338db9b6ea6b5d8bdf2c36be07a2c963606eff260831bd2fb571eb0b0d807e55cd868b4fa4cfe944efbb875389c7b1786d34570391630f7c89db555e4982c3661896a95da8248cf71ed35cedf22a7d26f90feb0edf607a6e7c6542da6af02e6c7eb34faec07030527c0ff384b05616e617ac3f9aad436026ac755ed531f)))
(br 174
(br 116
(pk 7 17 0x8fae082e1efbc5e31ff817f20cb1707b2d9f986bfc986223866b4d92d762f7c9d420ffe2224c8be45b7fd1607bc53e6fe43c1cf5a2d87c4d30f142da5c84b046f0deb77be18c4254e8d25a0be5dd330f6e20382c33126b030cc6f7ac17106ffee22438332d9064385b2293071bd7de4b3ba04409bc0c05818d67b0ebeb36f19a82b7fc48294f1f)
(pk 9 31 0x1077f028b0f5a4c2f7226a2524a3cae2f3582c15161d822fb261837646db82c2f492b82bd663b08b6f30175d8beb7d848303d61eb4053fef0f7c317fad15bca1c2f930d97ff9239ca824ca091bee360dfac43c5b7c3ffb3dde5667b8101c0c6adf00a062f16cc4fc73e1bc862f33997fc5cbffc91ffe7c9eebb01c169b35a9d862f7c80643ffe944191d523e4f223ff21e0e22c03837fe2718f857fb49bccf7f58f63ec073a82c0cfb2bb5fc640ba1e12bff02ebb6de1d46f538bcd6726de442fd51c5e27fc0b9d57f11725ede83a6da4ba905eb8f91efb01c038bf948da7790170c491f0d84b1d1bdf2e2c37d8057db4a9c6f937784212c7cc3fb0d9d5db79bbc4b8be4c3388da0dc50def724c6d399f6afaa48210c1715715fede6f9208d8b6bfb0eb48d0e2c176df6471dd6a2d861b5ff9469b9d701b3d8c38971019138656f29a40c8af2b0b33))
(br 206
(pk 4 10 0x13a0a6c85ca2dbedede3f6a40f)
(br 178
(br 126
(pk 7 19 0x1ae9c0729cd6422586115b84a7d26572180e06935b89d16ef53b5c928f6ffbe54431ee44ab095fa3c84af07cc4da5b86d547a7da4aeef72655de3b694fafc2492428f6a2130fdcae6a1a08814d7ee57091ab4fafc6c2141a749a38096b21e65a7196fd6669d72495de672030da3cd52c1baf)
(br 116
(pk 7 18 0xd9c3f7d97bd39b3aa623bf651f73b92defc8f3795dca05b64e74bec1bc15db73a3ed522d76d573a66c9aed9d3717d9cbe4ae35bdcae5e961bc76577dbe56e2770e83b7c7b7172ce603cb7edb512def5e29edce54b1bd5e77fc9079f27de1e3d906477db881e8447d2cc322d29f7d8f63dc950bb68f2b80a42d2a7e57cc1)
(br 96
(pk 8 23 0x276b2598abdaad3353902f0ddb197dc3603873de0398ab496bb328ebca02c93a7d203bdc4e7ecade8ad1f34d788fca255f3ff0ebcb1d7ec7fd4fb20b073236b5263a86c2e35fcb01c96d25bc549aa2b79ab4b0fb3040bb95869b7c91efcc3350d72fbdae8d7982f8842751ac7f60c067229f4a0abafc9f1dbb601d266a8439837b0cebae618f61603e37c9b0672618f616dbc1afb9772d693a995649a67372bbf651a64cb51cd6ed26a0390f039c78deef039819866bd6c37eb8eb20ac3a8592a2369d86c18d64c17c4933edca431ae93ab070736407410590f4c2c3e700fcc76ced9d90a0e9cc3b4c3a4ea61a5bc46718de0b01a73d927781cd2e20be51d646141c76987ee2b05)
(br 246
(pk 7 18 0x72bf17e5c5b890d3603a6e737ba08e3055c1647f0641e796905a89383865ffcc8f83e4e1aa3f7f10eb48e46f7b5de6049b10f2bdc06d720c69ab9d2c6ea72dffbf64cb77b0c41fb8892d8be902c967be941cf7c31b)
(pk 9 26 0x4f927c60b646a861b6b9efa41b0b17be4468e64c1407538e5836b23bbcd49661896d3c1699ac7ca74201765dfca619fff779f3be439f0f675ce521d78dd69c6f7286cc3d9d206cbc86ed8963ae9c6b07dd360a2f65afc8ee73586cd582e2eda3e6cc7a9c6a05f2d3861794fee8473c7cbfd9e5716fe3dddb13b2daee753e1b49080e378865e4b0d7dfbc6bf2e58384102b4e1dfcf7af729095c17f600e1acdde624373a3dee7bc113893831f2ffaeaf00f05258bc6c8443ca4990be5e6f74561b16f485f8d5c9b4b2d39ee54db8a254ee92c42fbaddaa0632f78f68adf22753ec88d61b5df264dfc4b6fe2f27307a5ce6a72f98952fe1d64dae8d6580ee561838cf147b457eedbc179925b92b9d4e4237bddc51a5bc2d6b92c6b6cf79e77e6cfcdfcc7751aab9a617fc501e0ad82c690d073c3c9fd26af3618764b1b20f3807ae3ba3bbf2a75fec85b50567b85bb64c20f1cb0702a6d864617fc0fd90d92dbfdd4cb72a95356182effafc1c678781c60f0648360acc4071ccf72ff0d05ca1b3585582a35eee27520de6d6d4e0323dfc4e06fdc071da7daed56961a9d6e0b00e6c5e3946b10ae0a0be283be4d28f83ad)))))
(pk 8 27 0x13e25ee032d05b4d36c3306f6fe522f523b352229f27738d537b9403352b87fb89c8744164db469cd59f1de6aa768d87230a74762760ac54a95a93f434cb55c3a75db77a2b4fbe45e0d27327da24ed85c393fdb456f593aed87c022b6c19de184e7e53a5966ca80cd6d52111b6892c8f92c7bf7827bab93e6ab31edaa515a64062247fdcde4ff2986f5b942c29c356704d44e84f7010282d4f17c764e203fb01bf71c49d36f7c34c84e5e57259324b3797e0bd382b7c40f3ace2bb60fcf82be353f016868471d18b69ecb7572beffed2af)))))))))
(br 154
(br 164
(br 186
(br 173
(pk 8 24 0xed9af0d7ed94129435a29b2089b23eff600fdd5d2d34d2de5139a7af8263715905ca70f3b6d9a73b6387ef90c7babb7d366f9bc0e1873bf603a103e38737e9a6cb9e1b5f15e9cd7da7ae4172ec9f456d0a9b21a5a5fd3d28ede84d307c2b86a6cde07f5807bb6a75d90f632bfa3a12f73786ceb72b8b7ebc2b237b5efc1afa725925c3d1c8303519dfa315843c9131598ac6f8e8846f4b14fb2424e112151722b6b7982f9b1b9f)
(pk 9 27 0x1ace54589df7114bcc9429b791f0c3fd0f3661b5abfece55727ec522c0e0b0be9c03d9b0dca9b17bddb2574cfd82d66a718c24fb38c9fb14dbc9f22f584c48f3108bf0d7b1522123b64897eae0370e65ce7ac49f4e1e17d7fd80e0b53ace611d8c3654d1f74cafd1eaf39fb45919e6968e95c0705acd064b416e5772655e3b171a2af6e707cda9f459fe84af61fb95d6672774eb873b74e4301c16f5a3bc436389108f9970f0d1c3c1f137cbeb20c2f464b26c5e3625bba369086dac9b26c8fb844f71b8f2f6f5937874e539b77f1cad55fe2e46e27ae3d7f5d9eba717a73c49159c961aec072503c1f03fa27dbf816dcf4d59212b31efb9f089cb36c18354a8f4c92cd67afddce9cf369aa43b261bba131a2bfdd369f7da340707c0c72ec95d51d6a9adce0fabd3aa56befb53844e2bcd4ad7c1f2f69abc117b01d5e16997d2586c7243214c9b61f81cffe892adef8374a090f8ff81c58ae57fb9bc82bdd3877234bc874e76f01bbce423cd85816db798177301f2f9926d2c64c294e8f4c82c48ef1623c748ea289b0bd2d126d731b29e0cf8855ed6fb27))
(br 184
(pk 9 26 0xac8db116b1bc167d30cdbee8b695ba3c860382c0d3635983c3f59eb72a30d840e743fa9c07058fc86d2455bb45cee482bb17bb63b6cb9c36f5b5d4e0b2192d2ad9db01e1a9cb9b592dae21d5daa432ef4674d875f20cc82dce53b976434e76090da5ce0b72245ce08d7351cc330cd36b01d1ea7728bcaed3040461cd2b621e147e9b3878d84befc2b81f7bbef3a8f76deb5ab0e1f4a52ec88609cb95c5ce99fb0bc064d917d938eded91790c8c6b82d32d5a580eb985e360b4dee74c82e7c4ea3d1d3adebc321a7c4e4f81c03a69905b677c10e46edfb81bd615d87ee9b7e0d4e1b1fbbc169f258bc0f9082ed717887ef5ccefe57395d4ed64e8efc3439f7ca4b5ab41845c372b8e8904f14be2f6060f9181f7d02d17115b1f92deb4f82c5eb793ad12723afe2b3dcc3178b49b6ea7361d106cbe412766ab88730ee68a07c9c43f39cb327ad39858c3f59069dca2f6f82dce279a36e03d977)
(br 188
(br 175
(pk 8 27 0x6a9139ecff4eb48c36962e43a82b47abc4ee775c732bd8645e202e15be1d1e7d76f5d971db846fc7e9bc32595c0c225771fb00376f6a922dc6ac2fb713ba473bb1c3deb3877fdab0874ea49d0450e9f47b883f866c26f20cc3e54d9192c0e58a43a19a2ed88a0f4cb490dce0221cff7c699fd7622a701d664b2b97fca3f21b9da2ee03e27037176c83306ee434f9acff775b9258ba3d762203a7d6290c0fcd885fed7cda99c30e224bebb75812c303233ac342ba2bb642e707d5e75f2801a19b2595d3f7e3eafe6d4e6b7b95c96e523079c63985f359dd4fbdc1a4181fa3ff1f4d635a1c3146c07d0e3da75f4369b235cf7ba3cd60d0367c60df4363f3d8ea248e069afec1b759798602e5034873f0bfeda4b15d61ba5)
(pk 8 23 0x9f689ac8e4e2213858d7eb6972b4d7b52a2b3fc479ca6cdee207df4426f1115b5f8d73622ef81a7f863ba21c37fe64e557fb3dc071766f4dbdd1abf2b91c0d99fb093eebc27ff86b39437ed0979f68d05dae472ace46dbb4f92cd657036fd3676c2fcc46280dee4eff82c0fa7d4a86bdb4caee561d98f714e07d114f3f1621d28fd5ee24df9938874b957b61bd67b0894e433e6d37c0e6f85b4bcd86e55edeb7722df6d2d3058bceef5af6df213efddca761b10b448e379b4429cf6b30fe9ae5e03d0cfbc908e5403c5c431645d793ac3d30d82f03b4d5ced8ef3e224e7a18dedf2b86c0dafd915fc5a243f293ad9fb0fdbed922deef5e9a7cd647a53941f60da22f4faf69cf7581))
(br 194
(br 116
(pk 8 27 0x61bfe0ec4eaf473435ec5e4b35b9c863c9fac2f5a2b1ac088adbe1e2725abc07d115921c317fd966c3011796f0923f7186df0f14b1bb23db9cb3fb0422fbe50eb3b01e7e1dc56bdab27716db23fe169aac2b563d8b68ac9c6b219562dbdde6bd9c89c5ff62cc2df621d3d791a03395b6081f17a0bed7b3649c967240eaf3b82e7c82c317bec6f47313abcc30382c8686e1e7d0f9568af0c6f1d90d368d5ede661fb8bc9f39a727fec5b294860fa3de6462fd910db24e5d8f6160bd0dca9d1f90beebcd900fd0bd18b4d91780e9b7d07e09866d47a0af627235384abde77e7df3ec23bcac2068ac0e6d00c833680e166c28acfcbd9a2440887eb397ede6ae2951f862f1bdbe4614eb5f218869c2faf1fb066d95dce210386f278b)
(pk 8 29 0x2737fc3adb273eebf3dfbc8e0b8d30c94eb07c0f219ad956516216fae3179cfd8d5abc047ff0efc8f367fd0604e72fbf70101f7d3e8cb31097809180ef5887f7e50a7f772a317897e87e9aac91d163b2189e74f71789c9b0bf337c063637eef4406d2bdf091782cbbf709dc887252681887fb57ab8df217dbcf0d1d47bb68b68a9d3e46e501d5e570d8bcd12715d377e56c12fbe7088365f045dbeffef59ffd1114b1db097e9f69d4fa139c327c480407cda735f2d94e9f467dd794ee541d915f3e4545808d8fb4ac77733dfcca76fa94870138e9c4a2c36fbe720a9ce5e6ae4fa093b584ea108a28168673efcd0d8877ac09cf159b63581804ec41b87cf9ebf304570ad598d419f654b87a291a7e3b79e1a2c01c892dee9f2777))
(br 192
(pk 8 27 0x8613a842217f6152efe182e36a1887f53fa970c03f7437f0feae72d10dba2cc3acb457fff39258d6e51bcbdce2fe5e9faf27357fb539dc7b27cd609df52bcc5efb271ddbe2f0384e161b25a9f3dd0da23bf281e3baed2d218ec4422ffafe6cf241a3dde47c30490dde01cdfd387618db9c9b8e868d3a7c49b0a34b8d3e75b5284ee8ebbf0c8fe75cc078db580b3ac6f03d737ff0c7ebf27cf6358dd28eeb9bedca41a94061b4b2fe07c946bd702e16b988978870d9b7a35a20fb7cd62c23a906fb5fabcd)
(pk 9 24 0x4301daae78205f8ba75ccfbde38a06d55b973038de07d0cf8d583ca01a9df5c100914f9d9eb728ee64345a9f580e840637a1436bd93e5f5e22d08ec9fc3691ee050f7c825285fbe045b0dbd63b4c9f93e2ac8b5423a24febbcc9f2f20c065795dad4a2b0db8bcde1b04bea95e61bd24e2baef99c637d7bb6c1b441cdeb111174f3e7901906f30da94bb0381ba4a53b61ffc045ff0d21430d9380390a1a97dd86f5b942c4b02c37e18bc053e846a6749c0db59d82406022f10e9cf0defbe04bc8399febf20c0f17a7ffe6f9736b41c1987ca179f837ef8bce292da5ce570112e7d0cac22f3e81d112ad1abdbbf0c969b36f2317bdc0e8176c1e08ce626f8a469cf01c5e0e35d8556ed75fc8eef2c617fc776cc07efeaf4683c15b223b030881a0ac821dc683ed2df21b9c1612ddd05f2a21a332a03b563691b3e5e46813a9ca2f655fe0121ab86cd))))))
(br 184
(br 161
(pk 9 27 0x3a1ee6c8e2acd4f5cd1216afd590b1bc0b4d07c17a72681f0b4e6b71bcdb7712da724b3853ebe2608f725b4e2505cba6394d7adf641a0b941f019dcd52c87d158a4505b54b785a2c241a3a4df6b7cdb018dad439e7f884de45c133bcda6b79f29d6ee707daa5769ab27221d929cae8b4fc127db6b991c2d7796f7d01924d5ac4dbe80b0e92407eed445c1733a3dcec71fa098c8ec4f529b47b73b619a0ef4c4a6d1fb1dce6da099dc816ee3bf28d4db6987c96ef8d34df76b1a69a23efdb0e427b50b3bb9d04da6b9f114161555f07daa8f728af04b9e98944e22e9ab72491d3ebfbd8da96363581f42c75ccc73afdd42b5b65423da358b35dc937876f8e74c6f5647e35c2ccc6cb597322fb04e74f9083e35cd35f7c87b95ad9feb982ddc4b43ed3115ed7300d342d3ee71b006ef499dd0a2ce436828e7d7b8f66a9dae42ce23bfc3)
(br 163
(br 131
(pk 8 27 0x1e7736bb97db448a3f0b526465cf7c1d5f9aeb98fc6e990173bd1cdd90508e59c8301886cdb09a8722f2386f959cd731ac499c661b673d7d3e10e421d450768b2be76a731fd66d177478377ba9a11c190ece7f872b9888dc59671cacd1941bb6557e852e625a2d9059246c49b6d644740804cdf6450cd0c23da673dd79b7c76420b116a354cc9e01ac5d10cc83b224010185afbaad3ca6b1c1283eeaa50db16d52163283af6a576bd36fd486d02826a79a1438db274aead637916da79a13cee61bd9c9311dcdc8ed379acd489730bd8468b54ebed629e5c3b1c45774103e6f03c85df0f28afa1c3d5bc9537f7)
(pk 9 24 0x324bc764b4948af7794eed485e21fb8942beb9e4656645e53ec7faa09993963cf7038af0b8e1bc7704eaf2a949e7d0265a450493ccd0af736d388a337d894da03e71dc867b340319e885e334b446db110a90617c28bfca09a79cd660be5a47aa00e87fb6887a155fd59ed689ac958cc13e9cbee4b1acbb55854bcda4e956d6c2a8c536bb9ee061e9dcbc891732418f73f997609a772bec22967297afe1e617d87dcd84de2ac4526a7721075f0a88f2a732bab44f70389e68bbbdd3315c44f76db5c1d59a6425bb410312c55fb81e2f906006f4deae775db691ddf0895dac09a824d5ed0668c07afa951d169b433125285a170daf545c4ff76f866db11116d505322227b9c051908b54587bb6a99f29732159326babee82078af2d73bea3d738d4a6e08f29e282fe533499b406584b9b96142bfbb7de6d49194c8dddae73971cd424dbee9733680dbe933dd6a5719866c74d4b4877a8a03fee4b09358ae6bf4020f193158c98221df44f58a8b4b79c6bb27d33d11b04f8b1d90dcefa2bef85f2d22c66841b875f42445a9f4d7610be6b190b0649af449616b65734cbccf246d51b2080d38bc16ed9f))
(br 165
(pk 9 34 0xf726e18ec164d432fc8605b611bb511f288786c73245173b375df1f81f1b10c4e0790a74f6ac98642668a1d9be4f62823b9e1a6a9c08445f32179ac3bf7820595c6b6b87f1ed9558ac5f0f9c993573f69eed97393c4335f31afb657ef71f89c36152f7382be035db611525595d5afb5247c34fe1b5ccf70176d8ed6dceb987c4e2fab2d661a127e64f70393e861521fec2f70ddc4d5da2a476350f94e8701c844e437b85cd9eec335ca83f5f9783e46e7565b21b13e5ef59c3317dec2a5599a4b3dd5c2f6c86cb8de91b7017caa74c8260825191c62c216adc8239486e63d9ea6504cebb121e68cf2c585a73eed707b3174380fca128c50483e8b3d1fafc86151b89e27990cf7c7bcc8580753a6c3a72a287f0f42da8d6dcbcdf0237827b52ba80a6866f5596f8d97641f76b116377adc48627f295d4073522c6a6e161b3959d597390808dad86681637b70082f7c8b6f99c0c07dab9dadb650535af0e7335cc3e77b80508924e434d10f280e5384f229b2590f5da2dbe6d3590ab8d9e58227f65a89fc3f30afeebdb7dca9f1bd1)
(br 171
(pk 9 27 0x6c2fb19af6674987f1288c0c2066d325eb138bc1f4df74f8edf73dd07c56dca2f671b1da997ddda5a6c59f283e0da75aa250feac83ef5a1cc94d570ae066d4fb95366481c3d8445779f2afd36d917c8e9310e27b4069f0946cb30b53a8c512a7c2f12b0c6cc31fcb9fdcb4fb46e446648953641a6bdda2434e7121c7ac8ccbb443b6d158bc728917ebe327190bf0ce5370cfca661153b0cced509cbce286e50eb6ac56870adb9666f63579408c3250946da2428f9f195c31bbb6098ffb394ae4e77636855c9cb364cbdc6c0d91ef6064dcf92fccfa4d8bf92f75ece39526e6986992143265e6acc7935591bea9aa4e71e6adcfe532ae3f68de830627cc2d778cf94066ac99cbb22506d268c45a14b46af1d91d85b8617b95b31e24c93b9bcc8ed16192e5bc90179325b669cb32ccbc92418be0379beabb59ee6bfeb21c457e673dc272fbda6c967bf1846b2f9eeae61dd97b9cc1bfa6ac785bc57b9dec0e0db0f44228475cc85f11564e51e4b35fdb5)
(pk 7 29 0x64f69862f0967673275ac73168f02cbfdc22c3e1c711bd13dd0c0f9ee1684f5b87fa0d9ad3a8f338bdf50f037873ed443ce7395235572585e6f1c4d6e77a224e1a2d7df7c27b8889b4db42b0c8635f6d38167e2dddbc3111bdbedd54e7653b0f9443ac88732354feb73909f76bd99c964309cbd32acb7c84aee5fb)))))
(br 188
(br 161
(pk 9 26 0x1ecd07d7b6ca2cf61dbc9d1613d7afc1d1d93b346aee166737f4c15cefae722487a5934895ed6097d6faf66735b6c73d394ed3fa21cd29d9c1735a4d4a6b3e15c7b340622f5cee161ecfc48893ad66b8e9adffad94eb9c1f24c8c2c2551703b163da7d7b03e8faf0ec0b9a676ca2c1d7383e9f0b9efdb2bc669cc1f4f83ae436fbb9daaedbb8168e1de6c8df467afbf0eda69a8b07dce8f6b258dbecf74d6cb447e8b36d4a0953bb5266b1667c7bd3e9af66afb427d1093487eb1907c9257ea86d4d92dae1b739eddda224fba60d90db60cd8e3b6982e9a24ee41858d7e6fbe51088455b5139e84ff1ed836be339afb0ccd7646c91a5f726f3b9405b7d37dc6d1e214706d343e07d3e331ad1cc06376ff6c367f8be4f86ddcd4f7d97daf76e093781d3b7358b9a82c9a85ce076946b1b6cfd3b67e368de3f1b86f33bf27534fad4eee52adf6d72167c3)
(br 163
(br 131
(pk 8 26 0xd7da91848d8bed90df346733068942fd72ec6f77b5de6cab2b36bb5be0d990588b04eca4c0f4c979afc730cf942f024737745f5986c37df0191cef35cd1333fb5b598beceee1bd3e8422768743f87daab56bda681f03dcab6db3a394ca697dad8c7d7c5c720c542b6b73f9329ff066c28eb174565b26e88ec0ba4ccc8b6a4d6f80bcc66224d3583cab1b05e224523c71871cbb8184669a3b0b03eed6adb5b1da2d0939a4c446f179190bc721f6a4207cec71447eb0901c641b218dfaa6b8bddf64abe378ec448a42a2be6d1bb54433697dc3d73a37b97654a4515b7689d79c58ec6f6885407915bd3e2314869a4523f7d6c07b459c339fd32e7210657ff6179ab062f816661bcd4ef349d0d0bf55f633811aa13f)
(br 121
(pk 8 24 0xeef700e773dc57ccdbe0d345b623d791c64646f231d9f5ac7a996b8eda29605fdc332245aedf7ec487e145e615ede28dd3f8a912d0df63b6a875c65f445327fad583399c5b553fad5e39780f2edee857b28d23afc23f66b891ddeeae7d5dcc844be2334e19afc8ed84775ac5f3c52fe9f445e04fa0d5da34ee739ea755cff7d92d322fffc7d124390d4a0fb1959bcc4b8b63a119c67331dc89066b10915ce9cddb1fb463985ff7341be386eb3e7113d3b7cc923b5f84668cce417be893a2667fec97e4717c830b1b)
(br 126
(pk 7 22 0x1c824ce045faac6c2bd3b6c7e33d79a8457e8326928066711b319e7c6da3bbc3d1b4d19fdd32da2599d5e4648e9a923baef23a398dcaeb33501b589321c66419acc90a95c6ddb06de2c7992f43f6d956d7369ac18a1fcebb60ddc65c7830ed0e3700ccd3e724377fd7d93e84f707e7702456a56a4e46649479145b0347339d08dd5c8e672398090925ee6d47c5bed3e07)
(pk 9 28 0x2f02936f80bb64ecc82ed90e2bd36f5280b0661c7a247a871b15616915dceda1bec396cb387159e4d5a37779188671545c1b124b3786db9038a7117a0321af63b59bb7ae01f308858058c9ac4a49392325b5de6220ba35de437d97934be42499182d1ed525bcc0bc1aec03364ee3b0b120923a7005c81cd66383e0b016328e6095cf05c5b58a7142d1d80c9a94d96b231b4bdb08cc6e2c9af303e7637b1c0b43abddb9fcfb638c38ec6ea505914479ac9805b40dd99240de6433953aedde0b7a3240ed721fbee15c0de6df391097cb53e12812099a2ade2bd219bc017bc90ccdc03c5884133518051c021705a3c555d99f4abf36b86f8f04c6284b762f1fe5da4cdb074b080d7e6d05bf48e12f9859f52d0a82cff05c8e9fd76b325a3c5f8c98e02379ae3785beefb5ab6329fd1923d3f86f01ed5ea8662b81c457f4fa8cdfff3b6428b3b92c02079f35819894b4fe1695a49fbb91bd3437fd27fd57fc0700cf95e8437c7a70d))))
(br 165
(br 131
(pk 8 26 0x1836cb9473161ec35a33e1b4e7a3987f6548ee501c8a6619bd21995c74e66fcc85e6e6fb6487ee42033afb92ca90db087f2660e7da21b4ecd1b3eb0dbfe371da6b50e5c19dbca2e93654e42a66b7c864d3f4fb1d399168e6d473ef3672ec9af9159981e438a91ed8e3f3dbe7c86457288bbe3fe6b64bc9f35f4fb563b643439bb7280d7e471da6ce88e6fa6bfc25660b91b946c842c63cf9e86c6b9a4599f95be1fc860b21e7)
(pk 9 37 0x183069fcc89199956a0e859161917c0b19a2cd417b70ff548300edaed96e9d4901216f76c86dd9b29d5581606bf568120681c2a0e9066d5c6d72ac2c5f01a4dce4976daae477dba39ee45395b9aa07b33dc2f228cce4b02d3242bdd380572a6d6fbdd7c37d85eea703db22f924fff6c13ae2480e7b11cda81e5776f890accb3d59b0440e040b5ec960d1bb5567eb3dc1ee65db01ce29142c84d403eb25806f68608e25de162f92d4eedb54840306dfb9cf7b3014ecd049bf4e2b92e6e885eb8c2f048591fba74b39a2f8afa21bea81ee74c8d89b9a2259a692487ee0299379836c9c8dc03caf166bee77a435e6ad601caf45b7c8a0900f4e6720dbe6b726d3303c03bd21d76f73b78879a15c8b117062b6bf1f979b53623cd22e740ee7578589ce6a18e57eff0cf190b7ae1119abc61d15b9c6f81e2c6fc421a4a100e42c5c7e729d6399dee078279fb67b833231136b5dc3bd69d7390c1a9b0385b6c2499ec85ec799124ce9a33369cb546c9b00e43d8cb45aad9333b087d1462b643f9e8bc869a57a103ca6b80797cc366dc7b2f18cec81ef6f639fe438dc5e9a420ba701b6f3268817986c6f9f))
(br 167
(br 117
(pk 7 23 0x3e9ad5abb7a4b3ba6c9769beece0b82d0c86e591e891acbe3ce3bf1afd6470cc6fcae71ecc8c722af6fa9af42d2560bacdee1636f729ac7b4560c5394d693375691c8f727b85afd060e77c16937afdc8e4b05c0d3e7d1b58c9185664b9a8b5db95719ca7c476bd1)
(br 103
(pk 8 20 0x47eefb372edb790c7fbed366f1ba3154eab0666f1fcd4e28b0b156e21255ff731fe866963f01e57aeff76fbfe465dc691c7e0cb5d6e59cd9ecef01dcb1e29c6e78aab5da3cbb0b0df94471d4f6e2837bb7b87ae533d90647e6a6cccb5eb4bb0585c57166faf7ddda715b2075b447362beb8af4e06e8d335cf075fff70b007fa24e57b85c7a49bb06e16d5c9ca7da12bb8759adc4ed749a6dac13ab9c5632b7710fe430de9c45f2a10129ccdee7bdecd41eedcaa41ed39b1cb7a64ebeff77fc27fa42e56f87fb90b858f496577280e9d1fcd00efab77b8671ff61a399f)
(pk 9 28 0x1b81702e1a0329c6ff437f599c0736890e449c8903db2c74e6450366cf78b4d05c12ae169d354fcfad4454d03ef80601f1378167b8919decb312d5ab22b647e9d76c3f807165176326a470aa6c4efbdc874437ccde810cc177ac3f8f63d6387f03354b008043e2f95c84eb09f88afa239f5a692c92d67bbe8aefa166737e9cf76b02d4f360247a38dedb00b8ea2de3a5a9cc468a2b92e2c3d03e8867eee2023ac173540e7a45421982f344f288ac7b36ceb7d68d382c04d40d429a679f1e8e536b87211380fea3c0d0b06f12e47e7b0cc03ca676d9cabb3700ce806f67fcf41609c6c65c3afc0f4eb1d39ef9ca673d0101b6109624325bd7e3f00deceb4ec591cf440b1ec6e679f433e81ad949a2c95a69eb16e6449b6d16b8848e3c37e326707efa24ff9b22f556e7d1bc07f73944d02271fbd64b218c3b8a651ff55cd66a9ffb)))
(pk 8 25 0x265a2723da3999cf5ee6b01a3deb7d83f212f00fadced7daa991ef163f089bdced856ac439d0efe918ad6a5fb2f71e0defb028d3968849acd7eda3d173f8603fb445e76f7dcf8693ed64e45a65efbe7b8d97b5713e4e07c3d99b614fbb5db7ad2d43007ef3210c9e73713dc6ce2b0c2d162d9fe42c65c4176c27bfac361679ceacc0b229f0345eb34fdeda26b7d9f67ac0ffdafd367f90f0d82d561fe169d2f275f7e635910ff2f237da39dec42069fc31ac632766bf1607dc8890d7e43dab867b4a2dc2e64967bb3b500805f776199f82eed86dee3da500fadbe4cbec867fa7376c3416726be5)))))
(br 196
(br 174
(br 206
(pk 7 22 0x21f291982079158cb9c2f3b87c0dfb20d381a7799019ee160fe0a1e319436be45df00efb4cea885a8d63627037bed541462a9485f73e30fb4776aed9cb17739f704f74512d37f0d0631407c7bb6c5c5f7695dce864c88fdd187739adf7aa17cfc062736adf4b5ca36414c81b4b3fa610b0dee25cea502c3fd37292c6dae059ec4e165bf8c9ee8661d38363f8ee9)
(br 224
(pk 8 19 0x186739bd32a745b94f71b186d7f635726fd79164e351afd61b6103edf9d62e43c1b273ff32d7fdddda8dec65db31735af4c81e17a18edee727d5d57391532d75ab35be54da73d8c8a93550dc530fed18af5cc07354c81bf5da5e5846babec5ab0feab196bbb6d844e456ea1ccdf046c65df0dce96a186d163d4b5cf5e2769073e1c0f89d969db167a6ae7d352bcc4ec65aa09d23df4cd786846f82d2d21af79b0da5da6ea1cd39bd67b)
(pk 9 28 0xd62bd4ba657f2845e7499add82d366952fb9e46cd51995e8c6f6ba9447ca1987362ee1cf24b02fcc7f16233d80e34a0cbb466aa5ed866e561bcecc05d79381a867b87f5e0e6cac1a4615d95cd62741cbc4568c0bd39f01ae5419ecc9aa57bcd1a941a8b7ba0e679106662f39e7d324fa19ac10192f273c83f72388e6d05eb11f28d466f747b4695d39e2f2372b58d7a2e7ada54e23e51fc9cf24cbd6f0d7df2b27de4ea1f89d3ec42430f8beb356a0c9d12e51f95be605b0d1e0e21efb69d2b8a1ab8b8b9860e7aa5288369987ca4725107f67d891eb6f6332d1e71ffdbe2e635b0daa251bd4e0b477b8340def0734180c2504482bef74f8782d36787b174e63f7d064db59bbdbe430df2861b5b6f1ab7b80c19f3355f75bee9cabf8355a333d5bc0da0caf4276e733ce360ad05eb6ab7d4e33cdb78678bbfe7a7b37d8ba64ee07da8fc834ac647b3dc6c2189af20fdbc8b99caef4c1f198f38bbfe7a698d5e5f63790f632a52356f12c99aa43d8c83e1b19b174e677219ebfefbca46ef9950b7991dde5e0f7f751f26997d5cf0d36031ecc30b01f36f4dbddc30e60de797ba7a8f36f35b7de65be4cbc2f5710506d345ab55e4b17b4f2961ed)))
(br 206
(pk 0 0 0x0)
(br 186
(br 165
(pk 7 24 0x19c60fd7b48ec56d6adff689ca75d4bf54e7f34c9dae7c330c9699b9c0e632f3df30eb362b526fb9c076888bcc9c8a3dc4906462f22b52274220d789e7c0b30dafb452dd309f1938abdbd69f01da80762effb9c8a2730d190ab23f414fb44e2b6f0368cf602c9c6b3eaf1fab25ed3f044e63f73b878247ca0f6e1e0fac994fef8d75f45f1)
(br 163
(pk 8 27 0x15845f860feac5b5492dab38c8aacb9dcaa55edbeed8fc0deaab23f0bd16379981e9946025ac5d78760db5fad111e6bf50ad08160de1b87538d7ddca3780ea56f8fddbc719586081bcac5cdab176d3e998bc839f8d6bda92ba640f217148c557b467c215ab4e7b253ec34b58352b75ed1ee0b4e976d1e71b4cbb4b9b5d5be42199b6ed2f0cdcf5e62ed5218b6a4838320cfd8a3535e1282a530dc5fb)
(pk 9 24 0x21319d519a73dbe68ab22a5c38fdafaf72d04b073d805b8c564e9cf72b463a13e38c8a47a5a5768b8b94461607a646c3db8a2f879092de50daf7da22c3643628c61474c7182f8f3884fa3f2f3ddada8331b258de03a9c85da714d16ad7d7b72a0c37b7c5e0b9f39c23c395f8ac50bca973929a97b270be3a06d2854ea88ce323b0bd2d9cc2ba7c8e8962a7cd47bd7c55facb33dee64fa115786577989dac15b79f11db2d649c51b0d8c9399d8465073247562b0c76e21a3d76283c3db8a11c55c96c5c366be725a991ec58456c833578bdc3e1b786def2d5290b9c630e8f2c1186726d47a9d26f5c152a2c3dab812175e02c6da962a110ef962a0cf8368b4fa9cd64fa40da776bf8b9d77ca37b7cdb7989da482d560c4e8c834fab2758ccd4462f156532d745a3d39ea53adbe64e1fd8db14e37ef86d8c836ede3d9ef2d04f6825bfa493d115deed66aa65762f12915a3ca07fb671475b50d5d63db4b46f6236aa314d51e99769cba3f75e327cd87a9)))
(pk 9 23 0x2377e2d048bed91483f62adf55ed741c8bdf22c2c2ffbed3b6e743208bc8657f101c787b9c56fb48a8473f6e18e721c3f3394eb35f7380efb0bdcafb35ac573abbcced4770ddb820b22cb41ff5505be6d86adcaffb1bce280c837995fc58645463f37c7585bcc457f30fecd64b6a4599d3981ee72ed1ddf05af64157112ace1f94bde1bcc7e363b25a4223a56c3f99dab6d7e2c8c4c50efdd3592daf2283fbb4077de70ec6c1251e36466b24f0e2de6220d9f92c85ae98ede0db577c863b7102ef6fb3881de64e37e2cd339ddbdda430d8470b6a6b22f7caf06c2c3f1d2bd09ee1fb4c4ff467a77998685f6699bc075569b0b25a3dab886af69b171fa2ddbae05dbe6be53954e965b0fdbe4282274e62530c7fb1749ce39da46c6f42b53b7e4c84df220930f9da514d7f889c37a0d788587ca738bc0e01ddaf744c516c549a235cb6bc72d3f38d7a403910d9dba672869a9cfe6ae6183601f076e9cd7b11fb88d03b5d401d19e52361595ce24e0dd7a5a4e6e52ba2813cbce228b09b6618de90b77))))
(br 192
(br 174
(pk 9 24 0x46f40b11a3b5e360df2a345f1eeb9a91ec5b4fce8166a61c99d8d5c3354395e3b30e7caf9b731dc779d430ec86af3f18773111993e5fe6618cccedfe77d85eedbd0921d3fad58863317bb8bed7f7186f5a5a873a7b8bebcd633efa6a7cff81f03f867b8591d2d4fc5a6a94a5220debe8f6f916876a1173bda6a0afa6a7f7ba30eed9da6f01a7c07fb036d4f4065ddcd260b21bec07e71eea7ee61b4b3945ef5b7dda0b2ed2cff4c6724cce21a1fdc7b0e50cf4d63a8916f390306e6cd372f99ad9f8038afed5ced3b495be01f9c7e6a35f71bef43f8f49c13ce3f6c2f5d787bee851ff98ff9ae98cc06dd459798f61bf74259b4fb0fe86d73b7c9d63205a77879ad51c5187330efdd2693877163505bb9eef6ca54b1b3b64d8588fdf0cc06167fee616dac4722187e54560587c6bdb1b2186b1b72bebb647f306d675c3dca0b8d8895d5a8f46bbc4a8bd3394a5d34b9689b0b19b5deb2189ddb07dce7bce9adf64b3eabb92bc776f859f9f4af1b475e69d1f9ec4e9ee9a2b6b925ca72d7b9c1f21a2cee6f136e62dbedce0fa733bafe32b05fbfac1b6d9f4ccb983ee71ecebd6ce3fc330cc39d3ebd25a862b85d3e9)
(br 186
(pk 9 24 0x5ec5705cd1082e7cf737bccf71b03e0b5cc37ca4dc373b7c6605b0c8e7eb5390e9fed12d268d998d40cffdec4624e58ac330cd93da5fb8a26b274419d9a0c474ce9c333d86b7ff19e21ca3359faf13984a1d1d47bb5159eeeee779a2c1b274f8f79a21335fab28b3b95c46253e5fce8593ef7094e836daffd784466219fa7d226a1c8cee7631996a6a2cd4872e786ac8edc7ec3307da266c95fb52a56fbecede5115998917f1bf59dcd23265a1334d12242926120364e18668e019c53edb6e76b661b68954ef5893f73339f4973e512f5cf70b4661849b40369619c5ed68bdd08ab3efb9ff9abd889e2bd6335fcbff9d38c230bd9203f9586c1b44cc4ab5488e451584a95a91aabc67ff19246eeb6f1a8d5864e6f5a0effb07a4cc45db76816c35395d672d01637ca57c563b21261fb239e8a0c473e68817a5ee15c6dabcd159082f0bc37384c50786ffb1ac59375d3e87d3)
(pk 8 22 0x699f795c7edaaa70e5fb5fa207ddc230fe1987e61de2dbe1fc4afb5790b530cfba6bdb7c8407338fba637ce7d06def863dc7434c463f77e54f81d6af33adcf161637c2336ef830851a3aed799a7ce0b01b0cd53686359ddf64e7682d7b5396df63786dafa9c864dcfa3abdb4e5a7bebb946aeef594e0b0f9bfce3b90b067b956e5478db594eaf7ba7d2f483635d339f4b7c840fbbcd06c5b3ef69acaf3b9afa66b76bcf446b1572d4d60f7c698935e2c7b43178e7773adf583468b0887e660fb57e69a0c8be23af7c61ce334d6d3ca7dfb57)))
(br 174
(br 96
(pk 8 21 0x1a85b354361c7b1f9cbbe19a1d7adc1eebc34afb5661a1c2bfd60b464f243ad5ead9415834ae3f416fadc06968f64e7ebe70df16deb07ec39eb82435ab1eebf54937afdd01f21ec390c5e3d9adcac65ceed8ee746a34ef867ca823586a75eb034fc3a8fc08ec33c6443b7d7f3d9caf361cafb7d7c9680c0403a770fecad7a3565a86750d87a662f1645704af3ee740705919c64761b3ef5f1f915fba17df68722b3bae4b5c8ed58ab600fed8ba0ed5a71bdbc333ec668390a2d156c3ef6f0d8fcf42613abbae5499ec56da11c07f644437d9a67fff03e03791edc5)
(pk 9 26 0x10405760b7d80e6c205ae6d72272b93f70c33ad0d7871e598ce2cf7b73c95a0d01d5d0a294862556e9a6cd669df069a66f7d81fe9ab81c37eb8180186f2b12aa71a6d0e3563a88335a6eb50a1ec45b797c6de501deb7fd0eaf697f151eb72b8fd0af3177de72917a01868de78abf86f9b53c6899e51666d2b8101f4d36d2494791e361bdcbee3d9f6f36b53a587b4c2161bf85b33724bc61986d21f30c433af317abdaffbacc0701bd6699befe572fe16df16c5735878a336b2deb3c3006779841cd1ed759bfe33bb00cd82c44bf9785bdad4ed76f82c6f111f832177ba1a0677f7a0e63f178d316f6bbf8bcd2994d8bf95bfee761ac3cc2ed8b6df1b34de42acc3d705a3c36a5038db7a0e2b93161fd6349dfd7860b5b8ee906e2886fb22ad018d7e6112f0ab41cee41d7cb6f338a2610d5d82d06664c2365fd2c35c9a73c7b5cde85d62b47))
(br 162
(br 122
(pk 3 3 0x1ef0d1672c1)
(br 178
(br 62
(pk 8 25 0xafa75b95e398979af66a02edf12e74285a55af6360db94bc76579bfa5a761cf34335f579bca769b95dd12d1bdeb932585a6abd9aceeb9508bf9be7c76d6ed501655eebd86bccf0f691d8f0f9f1eb58ac7ad135a5af37b9ec2497a7cdaf305deebf8e4246c2d82239d39abcc6f0c88236062b81bee1b1d8323d2f5ba6c2d352a94f83a16691c9780825dd6e4b4f9ad05ce6a9302c2435a3de29cee9adee2526bf904f6038d)
(pk 9 31 0x73fdd2986fee2af617e0cae4b338dde821dfb80dbe56b5889a93083526570de981a16c5d072fdde030b9613ce36ea123c53e93786bb17895cf7f24da82e3c50c838d1a7741bde71a140c7bd5654f777395b9adbe9f4b5763df4d6ed4b15dbe55b32abb1fc6bc64a710f0c769f0253fd1b795ce251206479c625db358ac2f6f8f60946e56e742b7525409edb7cd3bfc197f0adc9d38c03090bc2775bd80d43fc3c2b6e7839d456bdf4d866b058365e79bdd868d05b4832a54c6142b1736f111ed4e12d77a0269d56bdbcdee6f81a3ddfa239351eda29b175459dd4289532ad7ad7d1bc2d0684332ac3d1120317b751adbee5178681e8ea2c3ce3bb9f5ecea473690e783516728525be8de2f52be63babf8dfdefc3cfc3f0617b49ae9c65b0489b9f2bbd6bdb9d7f3b636033a9a82c4fc58dee701bd6bfbcc0e85af6846b0a86daf9dda62202e71f63157b03f8ccf8bfa1820903c302d3e8f1bcae2c2f73586de6a555ba412ad1615fb4af64b348882de62f77fb9d8ed9d458476ef69e5049ade6bd8ed15a351ef752a2c2ef0188e8873))
(pk 8 21 0x69fd4d8ef82d632449ab6d486090bf587bce78b7c561f03016d596dec649ec5e01396612231964915978f73e6180d28e50695c5e0bb150a03bf10a6c08ec368f9f5ecbe1e9847e4345b7cbdfad326f858be1e1795b152985165efdc2f72a5a6cbdab9ac3b1fa7fd64f8d80e08984f68ac7e41420352b196be9f6f82fcc0236d2ea460d61f0d1e6b23995b4563b239bd1afd61d87c7b5925816ae018b05ed7041bdf6bc44361b194748c27ad1cc88fc033b498d664ae1fc6b1637a9dcbff)))
(br 178
(br 161
(pk 6 16 0x7dc32adc390c8f4b6fa6d0407d8ccf98cb58f70dbf4e35f13ca73dec21cff99ce3621f70efaf887e97e0b8d9373ee70b2bd1e72c16a9a8de4b35f4cdf0fa3a1b7d57)
(pk 9 24 0x6d649ceae7de535afcf759afd76362bbecf4942b81e34576a3d0b04a1816c643472fd3592c045e57a73941a936194e2ffa1281c713d5710cf6256180d7f8d25a842da39cac3e710cf857a7166afcaedbed26e74f87c4717b53dcae370416c8c23b59a5affab43a890b15d863bbf30c1683bde4c06d7b7e731a9ca16361a80eae9b820be7d08d7c2c07224b37f9c6bf26e75988bbd1a41a723a7360ca7e5216b044855dee1b3561b5f579ad3fa2ee1d8eeaefb2390b9d8cb7d3e0bf33ebdce7774c22d8bc764fbb6167d0273ab93e56ce760def8645aed7b7d05f4ef4762b6c342096ab0defca5ff98949fd10eec38d2121895a2073efd88eb9e90abdac86fb1bdf416ad2595c45832fe064b556e520dfa7cc37d471f407dff2a7d867df71e2c5603f065e6182da84a4b2bbe80c76327cce4fe2b59a92daf2617d8e2bc3f9c9cdf6821b6ea4c37f10569f01a0ec1b55e89116079bc5b059a9e1e1bfed8682775ec0b7b9d8d7db1e1e84458961f3806edac5c187b8cbb6771141359c97fa79f0dd3))
(pk 9 28 0x115893351077357992d720ab8da6f3c5394ee2b00e2c038c98733f6b1403083030ded7538071bc368361b956f038cbc2de98438ca5774061b222101a399e288d8a18c890364825b7c57a606f4d5fa4c1b55dc0ffa77f2955e16e230c585628c61255b30daf80ea5d315b5ab00f55593dd0c1716323b86da6d2e725a644216d57f1d907eef6045ab62b61fc7e3b23c5704870147416d7cf66993241773ef39f50d39a64b6bc6c0d7742f1169e1887468187f1e8b14a874841f394b736a0117abc37e9fd95ea57d0b9f31707868ad9ac3630e9f632a7093ba2d59475ce3b306d487387d5b2171152d2115cc3ca9b25a9d267d474788e36350f81c71d0af3081c7dbba24e1ceb4eab3c4b9f39ca9307d1d47835e68d3c507966f6f699274f7f3cd2d4eb5f73b4bdbf75395732179a3dce1b439873e4f91c0e080703586d7de661c7338b048ad0e7bc591d3f0095ddc8ac1a0661f381f3bcf88c582760b007958ca39a130f4d8a2e7ca5cf4c166a10b04d5a28305c99cbf608382ad4db8a4178a8505b5c41dcf0c83a694c15a6149c62a58c82cf7eb)))))))))
(br 163
(br 184
(br 131
(br 111
(pk 9 22 0x690cc379369216b0867f0b08fcdb62f14fb3ae217cc47eece93ad3be074ce465db5e88d912031c81759857640bf37790a6519b3f2019abe466f36d87672c4ff8d5c836669af3bb30672d97785436d10e833465f5a2ded903ba29fd04e54e9a56e96d1b2738f176d0d8ec1d08b07d205e68daffd383653ffdb6338da8f44a7cacf317c2887ed24cce49e9688bd76f9a52736fbbc6dd1694d7a306daf74c1d290aec38953569ecacfb7aed370efb26a3768873abce0e837a48534d90b33abe24c6e1b4c8a9010b9dfaedf35c4885b21d054bd4e9ad2f97926a3e9cc76026be1b53cc51f0187dada65ae23d97c9111f07a1d9a1f36e74153342b41dad926e4734e4ff327dec955b6c8056f22639abdd7da5cdc08b54d01639dd328c873fdaa12f92ac6ca74d42d26f)
(br 126
(pk 6 19 0x35cee9aa71fb4ab20b83a826d21106441deb918fc83216fab273767f8848dbed2d6c25ae7292ca9b2d76fbec557e2393)
(br 109
(pk 7 24 0x1dd4e22d7a7414afbcc8a6ab3369b3aae507209ce306695f1ce349a31519aee76fd3cb92ec4126bec83e2a53ee5111fc4eb57d8887482d98f877722a1dc773fa088cd1cb5dcabb6b69f0a88a6acc9476f2a2dbed6cb3822284d98f24d769a63a6cb9fe360de9)
(pk 9 26 0x134b9b6a3eb324c2e116e6cd3f956b999259ab7cc7a1699237031cac53b964221747cb35c726a78debfa32ec662a72448c7221332117920904cd7318e6e334f9fe6a470a8e7cc37b9996249167fbd35dc77655b413dc91094f43396becbfb55a93a83bb84a6afb370e4cc05f63b3f29c3a2308b59a6f2f27f19cdee5538fc1d5da5c1bdf768da455a9970893679acabed7eacb65ded7218f6bafd2bef323bbc95f6d42b6541d5d9155f4fe1bd2454b5f9f2acda95f2320e8ab9a8565fa14ff4b57699075348854bc23223b5cd165cdcc120a68fc2a3307d33aa09532c19c9bdaf1e6be3b39b32687f0b10e932a6abb09518e1ec5dbaa7c6f41499ddab590fff32f6d7c942a0ac2b739367557c252f20ce40379dcc161199fc048a156be9a7afb114afa3c39f76b318bf9c12eeb3ca11b57cce51e0b3c9b4929373cb91e089befc66492fe4dcebb08c1392ec2c8fd649397a762391bc4439168446c19b9673689546105611254485e0b6481d372688c2b0e4da970b216a5a841a3b99b3da4628dcda0e97616acf7887e111b5dceb9acdde4712a418481d6dd508ee6ef33ab23790b5f48ac9aaa98ff9))))
(br 121
(br 178
(pk 9 26 0x1adf58ba944535c74aed50d6dbc6df07b48b3a8c94b4366e1e6cb3595c4a21a0ad93dabb22c98a2b6ce31ee8653c3912bb2585d7e47ed33a959840b3b55dce01251cfda1f411db30d3cce46584218dd17da8345b6121a5a63e2ed7d4a83bfe16f6a5c0f1fa0a6906464f0e78b4c3da8216a5a2791ae799c59b1413daf44ed4b54fd25d89f831e2a15962e7a312079ba9d48b6b20d0588b1486c48473da9a7b9b92e166ed7f7ba7fe93fa403d88c67cde3edd8db446adb562c57e74d25d0b069f696b1fc2198c221c5809e639d0c6c5e5057aabd8dcad07b0625a0f026af6d6f1aaedb1d6fed0efc76ba35fc8e64afd4aed88c05e6836de2efdcfc3d8889b23615b2f3e95c094aafe0b5191e61cb32c36f7d252aef41cd5b2b6edb4c29b22f60d8e4349c6d52ed897a0b43addb063b4f9ee62224b4186c57d9429169265c10eac1e887fe660c27ec9140f461fb9cedb14360fa5c8b3089fed7a41426b8177)
(br 175
(pk 8 24 0x1772d0079705bba9ff96a746e777b86cd702491c2e72184ffcbf7718d3c85670f1d43f0611bdd85c1fcf21b08b4a3ff4a1f346d594af7dd4c476ffef2313f13aae073e9c3e9e1e79c4f7712c13777e6a84f5703fc2b9908ae16039dc76c7970efb094b3a15020625c7724d3c0436d2d11b85e0e21973129915b17818a05e9ee4b01c2a77564751daec0f01e834123634f60da23101beafc4826744ebc8d9a2128e5987fb087f02218086da5e84a8f59a742a1b3791)
(br 171
(pk 7 16 0xac93a6b572ed08e1e17c22aef25da9fb201ee62100fdd76d135fd2b34e2de5e6c8efa243a2b7d463b65a528179b55a5db7a2740c8d772e52fd0f9ac0f60cee7ad52117d731ab4b2e468b371085fb227b1c8cb9d281e5f0f2754f2e5cd9cf24b9f)
(pk 9 24 0x3dc2f8b34508f3b087f76d2e3f06e4f5cc8f82c6b975cc8389e367780c8697fa21df4c53b321ff99162599db0a1a65f621e0e41c9f3082de8643ffd3e5e8c35fbb4a10d3b1d529d44b81bfead11d22beccef742d47309eec1d4a8ea5693c44d54b52e27a15ad59bea496e902da5ed06ff41b122224b38fc5ed71dd2c3f0b3f58bce39e6779e5731de035bd0e118d80683bf8837f85a20fb4391bad11b6f23ad5b3129ee3cc5f98061fa1e6101f43bec8af315b1bb5595bb4bc07ad80ac364ad66f336f1ab69175768075aa559591c2dd4e38af7ef48b23cbd4f4b8fe1425111192eae8fa9c1b43fa2ba9f5ca5f73752f803bf4ab6ad3554ef2019168ee64573239294c497eea729c89ae8c41dcc77992646ca77925c7e4525a0ea7387edfbb088a9d1f97863f57317cededf0feed128873f42b3ba667c09be0de440331ef59854e15d85c0977ff008071173b4bd36c021700d3d3fa5dff4e7ee1b03ed21b6b00dff7bd687a054a4603a9cee4947b9c448fa21f8967c8b4215c3ffaf759810d80e8f212f5fc6f96d9))))
(br 126
(pk 8 24 0x55f00c236255c64953c41cb843dd893fcdaae4b339ac4bd92ed192d0445d22bfb8ec9a446dae6db7c0955c0dae04118203719bf3e35ec9c9053fc2599b092f87696bf41b4fb7ed4cb648d4b0919efb215116e31ec1708dc794ae7421f51966d6224b3fcb3573edd9dc6ccc7baed190e4195c753fc4a42d765afddf5a36f258068d268e199044b4fbb9c91f9fd5901c57198123892fdfe53c5a2b80ad590a091d353fa7d59ef39c6603b5f2ad3e475ab5fcb8c993096abfa1dcf46664c982d464b113c5f704a5d9dbf4efb)
(br 111
(br 129
(pk 8 25 0x8e2cf5a836d170aa3e517116e60e4cfc90a7f00fe9338c86f4f01dd56c23b023dd91e53f919f7b29612c8ddb211147bde10b27aed90b1d5ac1849eea5b11a8ecd5b117a0266229aa9e51747c0485b2ee53e9c357b343e46cde5c76c45d18ecd5ed03faf8f58b5c47c1da91732013eb59a01ef00d398377212589cddc0dc599a9f647a033ba9eef12da80ce92e466e860d9cbdd3560ca2e8b0ae9)
(pk 9 29 0x8c8f6b350edc78b7ba52b5371da6d1b50fcd3baf88df425e476f6c3a6b68c5e22e675d9c9142a1690e4df41d7fcff333cc3772b99fefa4398ccca0bd03a6b76d04ab11b5d276b9d8cb4916863b366b77c3311e383e796ca0cb803dd9892ddefab56bd87f4eb7c43c11a98b6960d3aef25a0bd2eda9abb210636d77912cbc8f6d570f46f8433126993735415cd1f2b8bcda3641dde8b976ca9eee420d9aa758cb5f3d1dd0cffeb62a42ad27fdac96d79a176071175736c2a9a1fcd5e6df6b9e919ac1b6d0229ee4769bc118e96f9ac0ea30cc4866d8409e9f5e4a7a58db9fc4613e0ecd3becd7caa53a12626bedb35f036f8ec9d19876d41847245a36d1ab45c7aa2e35a7824c4da06128bbe9e8cfafa4d284370e4d62eb54ffb3613feda459d9549b615c64fb4581cd5e100e60d0acdddc330dcd1c86fde333bb5f49849895a3603a6becb8ef6d6b66734fd0aa4cd236123398e36066236a8b8bc7afa1b3536ccc35f376b4f1e81dc23066eee19cd35f7d88f7e5eaf858c7413ba68dbe4041d3e5eb5c4afb2591))
(pk 9 28 0xc4a727cbcc4485a53d649f2506d9c2284458912a6abae6b31eab24642129d129cae663f46b539ca7d669623327e453892b2c48c0f17d4ab56b33b827646273f53b4f23fccc707fa7970439e51e333d575cc4a958c8ec8d7f4f81c479e8c737979767b34fa9625910bc2e32c2e0e4d03a0b6449afec7a1bce9e444960bab2bb35b50de13fda66acbb62fa2c0c8f5fc1f1b06fe4c437b93efd807c23d4fdec03c10fe01f7cd4969eb1d05db6b9098a9f35e80d96a7a7c15f7d90a4c076c2bdab44ae1412ba68aed4c4e516da7391b1c2d4d7ba824199c1f17d7e76f70e0391cdb36925daad498fe9e7d82728b2b92d8862e5046ec185b3e39bfb7e9cd7c074f86ee600d4f31c48fc43c646b5a49114ed3e36d77d9ae8407458954e0d80772fb70ab9f334dfac859354e5cd2daf49f60eb5de66a6203114d4bacc1bbb0de82b30b8469c07de9994ed6994f81)))))
(br 164
(br 190
(br 122
(pk 7 14 0x969f1f9fe1296dd4fa36ca093d010dab9ee03ce92d0953f7c1641b7bee8cd7c30dee50ff0d34f702a71a2e1c601ab34f3fd8812f4477e0b9fe5e53d866d95d4ed600edb368974ea780dee1b618bf7f)
(br 174
(pk 7 25 0x25bdd05e93ff6b0e7f85e0b7bdfc73bd47417725053eb56f741ccb088c2f4135989ffca0b0d975047caf77a72c13586df6db03a415bd7fc3fb920fb7c5ef6f4120dfd4efb4f83f8734e8828c6f4e607313fd585341e570eebbc03917aa629af303468e9fe726fe829f230a750c234b0450316d1ea80e9a230f9fe0b8be23471fa74ae6285a5586a5)
(br 98
(pk 8 21 0x6fd80e079ca867b804df1645564120d424564381e9676d4ed66a5abff1de5b2fc374442167d9d86c3f57cd0259f36d386e087e8ac8a4b01da26b219d00bd60ff16acbfe09179ad4f7982c874221ce8edf3e219d89677fd094de166743f0b00fb94f9ccd625d65a3f683ba8d7021bc9f3fe50935a73c35fd033ec7b44ee805a2b37984b9d3fbefb9ef3aac9adb9d167629c340e7b9f45fa9422b24a03c134483731b0fc2de87bcad13edac074d1ee073a7b858d19a7da105ffc7afb45aedca8f798bcd69a01f76880ba79e9dd16e9c343d02bf478bcdb458b63f058d83dfad11873462c872ba9a2070d811db5c5b05bfe9dc5cf73979a74bfe5837f)
(pk 9 28 0x1ca701f2d1e2d9085bfb352f316c6f7d9082d3aa7aecfc5f0d7ca961fa1c3665e88055c4b04a9605db59ab26a7e8055d3a1b1f4fe08ff397e81cfb10e0746fcbb2617dbdaf2fcae751777e651dd38abe2b553a8eb52fb21d309b6255764caf6428396017ad5cd4ffc028a4c35ef47512265f5967dd5e5208d8040e0b61996d60614f7fcb3ca2ba9e43618bc4b44d7343f3ed86262a615ec768eb9c7df784ea9f62a457a0ff969c84070849d25092bbd0fd4ee501c5f00d5c962dd2c117f04960390c785baf355923aa6b10d8444c9026d578edce27bcd1e2f6329a1ef7a6aff86f754f3546c872c96d116fdcbf328ea013d0aa7485f6affa6d0fb7eed8be048e62a536e9c985341cdf603a78b6f3434ea7f17c7e27b5d163b211ed7a647a6d8be72d7a72fe7cbfb33efcc3f8f2766817626f17e6fc3059ac8acbc3d53c8abb3683a774ffa729c0e094170733fda207bc8e62f37d9ac5e2db0c162f92af70f69d4af335bdd870412c90d))))
(br 173
(pk 7 24 0xe1e0729fd6bf7c8548e01a5afe6b1fbec0ff2bcd3ef43e87d3efb7bbd3784be5b9bdd269f62b29c1e1ef2ace09052c23399b457f588a5f4e87dfd0d7287e4535b082e7da7379f67ce54fb5f7c9efaa9b73134867a3c5bf573691d7f53a7c73ae07a53dcb9a58d8b9d2afc627e79c31e530b755fdb0a3af75aa4480f72ae63df77db753cbdd46d1)
(br 220
(pk 8 28 0x382b15b0a7d734c97e4384a6754c593e9d20d86fb6a508c39cbdb7fcfbaf3ebc8fcd841aad238e1e9f07d32b9bb6ff9084b448d5e987dd04178a1af58dec317bdcc4b6f6f359053a8d5edf65bdd46160cfa4947a95e62783f053993fffe5129b5eb348b9b1e54785e85a3f62ec5f04974e10ee75dfdeb9ff68b9d3ebb5380e2c4ff2a2dacb99af0cfb61fb986fa8e90dce03a0fc85e3f7d1bcd1a74ecc9ee3f7d01d4e22d282aef469214c83a0b85570f5d81eedfd8d4bd3f6c28e859732b8bcb98fe8b4bbddaa03dacca3621c43ff76e68f5ee10cbcda6bb9a9cae0dd2a689f7ae76ba96fd61c1f7ba796fabcedfff17)
(br 202
(pk 9 21 0x3f259f64794d26f277753efdca7a2d662f0d177161be5af5b087e363e82c369722c57aa22b485b37bdc36d86fe72b9d7f36bd6a781c4564f5fc27e5d383b7eb9fbdc0bd54caec368f1d9ad4f86b0e4e897e51fffb7ca743e2be90350c21c0f0cfa62570b45186a7ec304df09e067f369ecb17a5c0f1dab5eb3480ef7632a77a0b47583348da6816970db4be5ee6b53a0e184b6a8fdeb060d56ea43d6961fdffc2bc153c76ffb53b093ad52bf1d55a078ed35a93c85dfe30ce7ecac9f60a2f952eb305cfa07396fe7da5be476379f47e8a6b0d9eba75879f394b9a38bc9634a6a0c8bec2217c691ca2e9a7ba2cfe6925f253e20f17006f5abc11cb047a01e7c96e516a7475a586c49abf9e92d2d53883d22f79b922286b53f40373a6586714add847ac43f9f8f3721fcd49f80cc4969912cf535db6f98917dcd7725333f883fa23de690fd861b01c0e3f93ef7a0da93e77500ceaa78ac2f2ce0b4be436c379c7)
(pk 9 29 0xf5ee3d1be5d5e0f3d378be2f4cebe7257ea932d5f71e8a885acfa0fe918cbd5710e1996bf2595d2fa3f622f940e1be094537a65766b7b973c30dfaad1fb3dd5722b9776c9e1f3ee0b7a4f51461c3f8ae845ffb05c4f70e39ed9f60f4b80e161b22ba72fc27bc822e99d25d7ffa4376c36078340d7368cd1eb16c54a29e47976cde0785ef407539370c6bd139e2c3642767bb440fcd69114fc7425efdb08188ae54ba64f3bb0de5e2f88cc42c6abdcb355acd2ae25b06a781fee21692786bd38630c0e68bf8af47ec05b0e74cae1c5ef5a2caea1b4ba616ea42bd917cea7a3a0390c5f9cf4382f7cb0c7ba5ee4fc595c2a310b3447f17d2e7cf6c7b5a0bfd85e0734be40f6bed5311780e98417cb1da6bfc352f2bf92e794641cd4569f7b7d8700d5f8b9a45dcca37d7ba968bc071195dee85a9d2e9f03715a5c5903ee288efe7fac3ab0bcdeef28be1bc075380b1b5fdf2fb696ba31dd8f17eb445b1771483695613fd0ac4774dbc728186c16e484fb993b5a62e171174a3a8c0fff44616b577f2b8be243d1adc785a5bfa8d3975c166221ec39a97f8e55c478b8be1a3c525c0d16a72b795f68ea2b3fd7f79108f4360d35e9c3c7)))))
(br 152
(br 188
(pk 6 24 0xfa9a1b76b9c168335883456c817160e6059ca6a6e8e45838d2e0bbdc8c8a23eda0ed9122387fa5ee4186ddb21a2c6f5a667701210cc26086e43417f847122c8dcee43860790ed1)
(br 171
(pk 5 14 0x857f06bcd0bea3987ee3591f176c999da47738edf7ca2fae65721c0f)
(br 162
(pk 8 28 0xf23431f88c044b1b2bb7f440d4784b440785fd94f8319c7c463301ff6c333f2807d78ccd439ac516c07f6817079efca3f01e764906f035fbfc16c3239892bfb403c08fd82b6a92547fd877ac671f7c99cf750a3d3e6a8ec580f839a9a501a1fc98ccf2e58fb45f21267356006e55bc1917c1bbfa3555b39519a2246ac438f058b7d3a7c4786338f8b66a7066717a0e8ea971704835ee1868da905d4e233360d3e671657f8e62546a1ccca7976c7c6749b2e0e3568bfcc1d2ad58e5432b88be8bcd68f61b453aaf76b7ddb52c74d11a86b7560c1fff)
(br 204
(pk 5 19 0x4330c3726425725e882da99c66243b958306986d13121efd3403dd45fc7e6162eed)
(br 126
(pk 4 7 0x3541c9b5cae255a901)
(br 178
(pk 9 23 0x16f9ce3aa5768367f91f6c8fe1983838cbedfd1cb1d69338d8352bea0e37994c4ff3f3068a06efbee35c185b4fd569db9fc96d7477fe0ca5c72fd0d9f83669fa3756c7afcc42fe96625ffdd3e226f4d295a74216cbff39640b2fed52c1a5d1d3068bff1bb91f515db2ecd66a23ed98e0c71407e710c6f970ce36f93f0fe3a1f11915f23f69259adcff61e6d59d66d772bb4c1915ce3f474596b83223ff215f98e1a0c7f91669421ff47f5147e49a327fcbf23354ba2dee8ebe4df7f0c3a3a6e35485cd161fe9f51f2885ac05ffd7f86768e5179d06787a3e1a239c561b41daa40b0692d06379ff971ff034ea7ea0adaa53e0bfa0c79ca2e2ea9701cfdeb5ed16c310616122f2d9ff069acc5ba84a7d17c380f868bc077bb0cffc5994d61263832fe20f067b9b96f3109ed86b60d6f8f9167d37619e1e83a3e13da0957c5c2f05956035dbb516f34bbb642cacfa420fea7157a47e435ede69737be497390b18c5869cace5fdca967695a0310e1435ff353952c37fb65996c44885ac0b690ce168a9776c6c2535d099d2646970d9ad8bb9c18721670bc347)
(pk 7 25 0x33b54d797da39a3a8b2289531068b71f01a94d52c1834c5fe9f52a3a90ab416da86d4ed717a3c76c321d58515a9536fc47b5efc36d205d6ac57fcd6a7729ddbaa3841cdcfa857e2d98ab4f2253e9bc7eb992c176aa77290e832ff1731723e8e04fbed)))))))
(br 158
(br 192
(br 178
(pk 8 20 0x2f373d0de7325a9d7e07cfd2d156473357fcd6e75bd7f52e89e668811f92d0f8dcc368f39f5ce37ca35c185e1ba0dda985ff6886ed6c3870f618bd62962b0dce7a8343306ed8afa22a5da83fd8fae286d836326b106ae2db9c1f3d2ff1665e8e90929dce1b85bec6f21ac386f8f039b4748fc8f89ef3e9399e61b873bf56f7b9c030b45601befb9ac9cd5da231c37fdcac1868a563e377d219f2a7d21beb86fce7d932c390c6c1b1a9bb06030b11fcaf3618ded705a34ce1b7a0dee425f4c434d2c30d849ec9c65ecd67c8de4b35e9ef307ff472b437d27c86c076bbe843f751d37019cce50da589cf96fe12d394ed23756bd71e06c37fa7549b95e62493c33486f1ba951cf98e794774b739bfe1a53b4b95862bbbb9dff3fc7)
(br 173
(pk 7 25 0x5edf00edab15db76b5f7ad3ef41cd61c8fa0e8e29c0717bd9f0f638f5066a7069d0d8fc03bea9c07df9ebc300e7e7ba1d61c8fa386cc36c383a530c870e1e1a9f4323e03fd88adaa9cd3e1b7a247d7783cd4cec3d129d1f79)
(pk 9 35 0x1e9b973a547b53fff405e95de0e6790a80e8f53a0cfb5171f81ee530562f8ac33eae77f715a9a50730dfdbc7169512a938c37ad2743f14c15ea917b507ddb34f3a9406f5a7c9f738d9eb8f01fe7e521a3a8576bd1ea9d45cad2d982b1ca5b7b9eb0e9527196f52a2540b539d2d6a1cef56890a5375696f395cf0560daaef2934565b3e5b797f52df148d2548e6a9e4ffcff86e870de4dceb99f88e30e948fa45b1294a066207c4b9d271b549d4ad21daa425edf30e39585f69d30e957f1fa616bb972c1e4dea77be1c7c370d6942cb7b056e77d86eae937d0de3e3f3ba3ceeab0a617fc638dc4ad6b9cb7ab0bfe937d47cb68ac3458796906c33b8953147f063bb4be92c0753b9508f4f2a54fa5a7d972191cc576779791ed6b9a3e7d12152595a1a038fdae42a7729d84b0684b867dd2690b6aed86d4ee5bf1a45cf0c846f4b8be5a1b9172c3ea845de407c3bee3ff1f6660eec57776a3bcdc1f07854f74b01d4ee58e61b4726bbf97fc1aab625445fc5306596590e05ae637ad6a42c86f5bde7a28ba73079a4fcd26b5d8bc2e5872e78624f74b6ae583820d5c6cee124b6b625358cff53ebf8951d90a9dcad7d1)))
(br 196
(br 174
(pk 8 27 0x30dee8f6ba2c675bc5e33b0de40661f7b75273333ec8cc111cb7869f73e19cb8f203ed416e71bcce35619cce545d280e4d9d76ce74e82c5e8f45ef9a5db250de5285833f60d086f30441ef4235cf8364d6aedbecf7ef2340e45cb8e2f69980747483b96f9a9e719ff9d412344ad20d3582ee7934ca7c487fb54a0f8e36a7751aea08e3f79cdc92d8239379ce3603a7dec2b0dbdbe2d35ff21c1cd61d6ad4aac2977ba714753c3ddb7d90cd53e30e733ca7d1843bb9f529fe7c506cd41e83aa1ca1c56d2d3577b4bb44bfba5ae53312fee3634a0dbe83c794aeea0d97806e7121d43435f24362f36836660deabd1b4373e697c92cd67fbdc8f6701bbdaea735be54fbcfd027dd199ce4aa6526251cfcb3ec33f)
(pk 8 30 0x5e91db5f265c57dbb47e8fb9de89d52bdcd756adab0b9e6bc90e4b7751ef0e03847fd968bd457df68fa116d61cfb73bdffe16d58439bb66be9d38aee9f09561d9647de5f22a54b048335f07c3b41a558a6a81dbe2a48635d79c8ae7c8f9fbb63d1ee1a10f47ed60e0e6ff90e2bb44b63ddd41e350ffec0760daf8a920c0f474833eb146b0752bff16977ba01daa357491d8276e5a1b3552d49ebe1cc3b6bf1581ce3e46d285bc18a542b38a0f6abe82df6d21241e3a1ff7a3ed4d22b94b70f968870db09aa07c6a3e61ab0c748d9cf25c0e107ca4b757dd296fe3574eb87e4b50978fa9760dab4aac2d4f96881e5756923e6ae2cd3ea3e26c3852fba9696d62b9f15159c5638c248af5f23a1cc340b1aa39169cc5b6886d7b02e5abf9f668d75c3079f4942a7ec96c7cd1ac2073d5e733))
(pk 9 27 0x7b2d76daa3da57388fa47ad27e52b5a123d3969586796c8111c3980f52d87306f0f1ea10ad9d9b21741ca76194ef5e6d2e71d8de0bef02fec9686c7dbf9e92dc18bf96810df2be441fbbec8d1bdeefbc33dc96f28870c165bfccf746f78076be8ad3e1b61a0ee51213ff57e853995c1612c185b7a5ff1730726d52d7c821f2ff15e911cd31cc1f528946badfc03a58c5d1f951f317169a407fbe733026081e03d15bd6bed283a1c3d8e63dfbd48fa659e1e258bb0c367713e25f37eed837ee3950d87b225471506666ce0c7ef6f6a487ff92d39d868305c3622038f619e7eef9097bddb73989e606018d8dbf944a806753327352894c5d4ae2ce78f0f03c75ad23a242185e84cec38f5e4ed915fdfb7804fdbe7d19b1723b9c5b3cdcef203ff861e32d533413cbeb17475f2f753af6f01c27548775ebbe347aeb7523bd5b4a1287c7)))
(br 162
(br 214
(pk 4 7 0x7ab57f068fc122d9e57f4273bc3d07)
(br 244
(pk 5 11 0x12d6be961a8ff79afc1619981a6a7e09d4a942d)
(br 188
(br 202
(pk 5 15 0xc5da93ddd14980c078685a56835fed519904b66720b6f00fec8407b5)
(br 193
(pk 4 11 0x780c15f6bed51f8be1ef51e0d1d91f6a9f)
(br 220
(pk 8 25 0xbde81ada6b259c56abdbda31582e3d221f6c201b14431f2f6ee12c0eb86f25b47ec2da30ade03e378e1ed52714eed77696c0bfb76d1e1fc07d606f2a0fa91b790518063320b0d1f7b7b5c667f8687303fa918ca37a35c94b61af8fe2e736a52d4fbef29041bcbf0c5a0737d49945c084164d38fdaab57963dd16c39cba0e3d0e449e8351b8a5688318a976a434254b6aad58f5050b2bb1435c119ad5905dcd4bd00da99f44839afb4526bb739eeeb66b7b7a3e83b526a5c50e6068fda2e47c7f22b35bdfb3dcd5e7bd83)
(pk 8 22 0x393391a4ccd1d38a2fc5ad5a7516e5230bdd397066623779785e7e2adc541c2f3bbdd2e9cf671af8c8667bca46b145f0224ccc3fccc078ca73d86d11f8690c1e35ca70d0272e89e75212ebd4e84427799b520e19e9c862f1ab0d82c7a1fdaa4e45490ddac1a0fca666a19e184a8ce5e020b90d0778a34797538b8f5af82bec186c3f1df5f5ab0793feab9217b0d39e03558f746084b1ffcaa7d4b5504ed12c3d517f7145dac1e6701ed46bfbe1a7f330d56f4566b3d1b724330905d0445a93c53fcd642b569d76918a1a5e1f096d5539ad071bf5268b9aaef62e9d4133a0e5e729a2ee0b0fe431bdf6b14ccefe4807833fc9cf68bd1ab7744606c5662fdee5745cf267f6f))))
(pk 7 28 0x53eaeab6a7416f317afe1b60e3eed88b5f7ad7b6fb9c47c0cf93eee8f1d91f6a306edbd823e56f0eec163237afe53f28d5ef79ca1722b3567b9cb4ee7c5ccce500ce782d4e0afbe5afa18661d5a98fe188b09e5838d4e50588bdd4f8ec56cee1b479e586f3739ac7c47d15a61c5d164304867e3e5eb5282e5a5))))
(br 178
(br 188
(br 63
(pk 8 24 0xff20d4eef23c98de0f77934f87f15247c31ba3e4d4fe38f7ec860d9f89abbc30931068466f73bbda2122ff735a9d2d0f9efdb693dc94472738fc130e5c2f7b81cd74b30d760fa735290d1e968fd049f37bdc5e0386d2fca4990c9368b3bb6b8c3f4b17a080e6276cf8f69c62987dd27dce4b5293f047ef70be9c34a549b5c5ed67280f2e1ee767be8bcc7e36d7e9267bbba94e53f3deb0837ee988777a5e1daf5de5a1781ce59f00ff629d8cb8e7b6239e9a939f8e63c560ffde0df68372d370b)
(br 33
(pk 9 25 0x7bff7781f7e1bd8aa71b0c07bbf442c8950d0b0bbf2b0b6985898626f7b4adee5069880f3562dfa2cacef769dd1b92d1f60cce5bc0662cac2e78a58b96256952c5538e2ad803d5dda0d358aeff1fe9216c3adbcd2366a78a397746e8d6580cc562d6824cbd177406f31bcce4b007b3fa93ef0da3e0b32cd598915d2a7f9ffc18f5f5ae77f29a907723dd1659f5acc41e4999cc4270c02f177db5d5264b3178f8fda29ae560df4cbf752d0db0cdc49d616b849b5eea35ff0186b24538dfe46b2425b24a70d656d2cba55aead20e2da9c7ff0c9a564da28e23aefa548e8382e255aa5958074e31641cc2c21a9cf091bb5f1c0fc2f8e0a8de1a46964375521fade098206b5ac504a8f8600ec313a4692386ac54745ea541cd51ccb79dd68b86e6ac3f0791ceb41fe38dda5fe0eed17472281f34d7c7e0d01dca4538aa71a951650769091be0ce5d13a9af80e8b2399c97624925c7d034e5bc1d7d94f166b25cdc7b3567ee7b9bdce3de5c2cfa960ff97ccf71b1c86dff12f974869c186dce4be59f3e82d4e1bcb92f34d2d61a83)
(pk 9 27 0x6b4d528aef4c5c6c8b0b20f3be90df660f4a0d860596123e4ccb32d06bf7d73a5ffe29564a4f4441bfc078c9d10e603d5a753e82d1cd123c7c67568914e0f4b82c8ee74d18e1bdc96121a4d3d25f19619dbca2c23d728836707a3e72c5623b6fc71ebfe3d68ba4c1cc930d1ec56fa7fcb0d8a392399bcf71798e6f0bd1e4dfc51a236d21211a7671cbba1f83e3791d1f3dc6ceee18f793e703726d63586d2e72f323bbc8301cf737819ee61e0c360d1655aff22b25ffe1da0f0ada34a0698e07a3f86039d4d106f292cc34ba9da566ed0bc0e4b68966d660da28f84b2fdcc6407fbb0de8071ffefce4fb9c8b7aee619dcff5c0de890d4a72229f94e1a7b81c026f1adca5e9f03e2a65c37aecf47e0dfb11c6f6a18f6c0703df71f26e9fa1c92fca7739f0ddb01bcceff71209d27f883671c82a2fe511fbbeda5de01f163f039a7ebd1cbdc077ba2296a7d7efa972c89a3f63bba5c342d45c4577662fee3780efa01cef2e0738f9a5fe63e1b2c3a8937)))
(br 192
(br 218
(pk 8 26 0xf93e403b48f7954a3ccdf8ca9d0700f2d72039cc3e6fff4061a29c34fc6bee8d6cc3f57a9454b54868b353bcf9cb2e1ebeffd06d528e63f6ea728b3ba35683981e728892d4a6d17bdd1ece8f805cef7ff7932ba0e3639f95a4d6971c85a9c977cfd3e8d84735171d47ed173bc1d1c1b3dddcf41b47376c54b8752ce66e778037a771baadfff474c7bfa31b91dda1a818a91faf6eda0e0e6ed1ba8afa399d448360db979b2aa0ac1a977b88da4264d4eed4787e1d3159895ae43860d8a70daab66abfffc0f59a361a4c1bf735c36ee239d41a571af7e889f7cebe49e9311795cbfe19ff145f95e29f3457c9ff545176aa9d86ce4fb0c0cd7e2b0e545d76777395c0e06b490cd4ee2f339f80d9ccdc456bf8dd6f01bb41a8f1d449ca93017ffd2362586f46fcfb83)
(pk 9 30 0x9858652b39bbd073deb09185ee8d59ce2c1efb82db0cc2860e6b0e470d6ffa4676190b491eb43a8901f7e6be9ccdc07a4cc9dd46a41e0cbf30deb1269f86777bdd107237eeb325b44d3f54ed72ba5dac47d30ce6d15ec7ec1bdd56123f61c1cc34028b08c1ecec15939837ced2d7d371cbfe88dc86c1f29ee0d3dc6cf42486dd46e51711e88471b3d6b1531cc7a693d0d6a921bb68b31178024717b2fef2a3e69984d601f7396b424a7c729d764338ad524b71923b9c841f5295d070a5fb7f11f9059ee5e22e9e3c071f72f945dfba3cc4756906a7f21239aef9216a94bad3bc4ce6c3187072b90cf58e0b1b29523b0cfa1f092debf86d1f32417c1f685bd1ab4d107bb4ad5fb47757db2d4a76a0c73e920c15f4d6bef5a3ec15bd41d158175fea960ffe239ff0df3b0c8b2a51d3eea808ce86dd4754995c165262f7bb948b8ad1cd7fffa9538ab79f7bd2718399ff9848ac47179eb922e7c0486c30dbffda295239b923e94c2ffd871f897ffe0c6f629cee561962bd1ab1676ffc0f07c26fced4e607cfe2b8d8fcd46ed177))
(br 200
(pk 9 23 0xe53dcfbca1798bfd37a7cfa27bc8b7ca128b9ee3639c6f0cb0f832ec577b9bcbfa0e4d1696ab57e8f91cae369f22f5df24febfc327c9472fd431e2ff9c571bfbd832baa7ddc1067dd51b091791e3ce7c30692def3950894a2e029f823962b1bebc5e433ba2d075581d1524945d1abd9ac12aee710dd88c8d9afe673fba58ffaf6ee23b952c1ffb68f394deebabea2ce44b2d4fb0c16fa378ec848ad45cd5bd92dff91920f3d5f17b771bcc939cb3064b7d4f8df07197ca9f46aaccb307264112fbee25b051f23fca04fa425efb66abb815f6a9bc256ba58d5c3f7357bcfac5cdc0c9920bab4f0f7fd15afdde24369c65f39ff12f739e0be917f277978179858e049780f1b81defe573bfebf9de035d95c252c8ff920c6f968bfc6810387d4fffd0b17391e8e7e4834e6e1d0731039ac4fbd069ae9c57f71890d3e517799ac8e0f97e6b420b12fde2c37e188f8308ff48b0b1b00e45bd372fc03fa7d0d70e839ab1715dc9f42c398d631470977c9843de370db54b9507091ad3986d1d86c5d831adcd873eb94ae422a6091aef35a2c0b24a4cd68b79a398a9c4386ad30c948b573e587aee53e8a73ab952dee1d609f40e218db0cf44e3e9)
(pk 8 24 0x85db06fe8f0f62e47cfcc71e3904c7432176d5eede638b71621e0c340f9095e5c0bf178e91ce29dd76c0fd8a7602f8bc5c442cd28e64b688168e2f1b2c3b17378367e8f82f3ffa02feb0d087f34839fe0733aa2b273e3ed5c76a22dee1b71852ebdbb62f317839d816e70395ce73f152c188f1f24daac3b1c85dc02c72d723b91286e2f9c8bb8cede571796df5afe2e03a0ea54b446412a73c5e15827e9ca262beabd354ac7d518c26a9c5f925aff68915f3e2915ce7a3eb163a5ce36a97ce581abf38bc5c56fabd909fe9347d2dac2c1bd22d5e4b234b4a56a2a4762538a72fd0ecbc073b8ee8e6575395e9dbcd55ea701c93c3529587e94a5f8e30d7ecb83f6a575235fdae5bdc39dcf454b57060f))))
(br 196
(br 226
(pk 7 21 0x61a2a73416b9f626ea4e596f3c7c8ae7d2e116bf1c66a4a97cbdd4647e0e85621a1d5a413da56f88f486dc571d2fe360336a3348734d6f9ab60f7d807a3d493e3afc87361e5d58443fba3d83a94aff44639debec1bf92b6b0e434111c746d9737e7c56fcd2b2b0e52d469f38b5eac221fddd5)
(br 122
(pk 7 21 0x7bb967506430326f6fa2ccf86e71db1f771db3baa30e77171eeee6a729799df7324eab8269c0617e3c9d72bdc0e73916ae6b258f509062bfc80e091d9f11e46bf84887f23d9aa5f7074ce33e188c833fd7199ddc96092f27f116972acc962f6b1b195e194e8301dee9f934197badf768bdde064491827941b033dd234983aeff706d26d617d3fd)
(br 110
(pk 8 27 0x838ad6a9ac4694857074380fc1e2b29609aa5eb1c62ef0caecac2b0abcdef1d25bbda4d533d684b92475183261a3807824ea0e4ea15a5a9f56a1c07254572f3577db41b2b8df5e1d420c3616576ba895214117cc369b9f688a7aaf5d8ea6b09414b95cfb2386d1eff89541c24aefe28b0f68976d47f421d3e8f2ba0fd34e1a2cf55a7e3d25deec2b1ee039ab86f5760d17db447f4d53da6a8857867d1b4b4a5d28f7a2b42c3705617cea3f12ba9)
(br 96
(pk 7 23 0xf752d4f51f219acd3862f6ba8d49751eebe77d53dc3643210309597036f60e41cf46d4568e90c7f8682af4593cd6c0fcbfd39cd4868f9dd3242c15b7c8a83cf80fea40fc7561d5e3d178d90d065a25be86c061d4bd3e42df41317279ddf6457ffdd00b6a0d218fd3f8ba1d191d5a856ed561)
(br 202
(pk 7 25 0xc5d3988c29cf77a09a9ac06d238af74579d0644496833b2ed4e532bf9ce8c230e826b61a346d3e832b5b78ac2078e300c350e0d9f939fc93d39c87698ac93232c318c22fed25e0e5f8a61a39d42f26b38347fa9)
(br 47
(pk 6 20 0x11d4e79eef44f1a89ece0da309140625f0c43fb8e293df64501b5d4c71869a41ae55724c3282139eb72e45fa0d8e5717dfb4fadbcfbaa5ab474c5fb56f0367d062f)
(pk 9 25 0x7295c7a431b41fd20e977baf7bf150425d061b10e27bb7ddfa8d0191da5aea5bc1a8b61ab49325cf46daa0d23b86ad09f164b87324d6f1eb55067d9c64f91db78bd1f0da7415f21d491fc5c9a0fc758b86e3e429971430d9dc541069f91d459791f2a41bd21ffd23e86af1739cc4a23e03d4ea8c34eb7c7fa98b456e8b906fffba1bc96b9bfe933ff39e23beebfe9d4d368fd0539e0fcfe4fff5159093cc15be98c22738b079ee27b877d3bb7d5ad27a41becc3ffc1c8f91f1b25b7c86fb214567fd141cc5bf1c60693d1e2bf94dbf5a5065a475ff12f1c607b7d1591505f73e0d56d3aa0e9a4edcdff4e7b1c68ad61cd59f35c5e5c62e3f419ad8190df6d2d5282c3745dff06b056874610734967ea0b2b56a0cdbc1a8b17b0c8ac71b528fd6102398c29d0737792ff5f7077fceeed1617f1595b8a0d354819b78bd1f6a8715ab3a1b30cfc4f20f1f05cf1c78bc77fe5cc19fa0323a1a0784f0de2ee2b54ab6b9ac4a7b869094e96fa60acdb2d2752daf3cdbf2e3d38adbf52033864bf2cf8e5e76a90c06778233bddf4d603d21bc3f1b8f22b62ed52823f36f06b0568746354a0eb40381b8393d3e0ba2d8682030696f179b7b5358495)))))))
(br 171
(pk 6 18 0x6247c018adeafead7c915b5f1b00b544abb06db761458798fa2dcab3057da573c324c2fda295eb1b47e61ed1d41af741b2d90e3c894d4b8188b2da30b75853e07b75)
(br 188
(pk 8 27 0x87161065264711ee57a9336f05dda834bbdd4f986e54685b620c8be9347de7fe3a87a632438d8d176bee29ee5e61ea47b2d30e5dca9f3956daa68ba7369ad186e2be92cfcf7af19d17fe2640f273c03b45de8375bff30cfde291f6de569ea17ba8d1603234ffc9a2db5b693d1ff281a35691f6de46acf0c47c9115611f5dd25b9d265703ec47ef217d1f8388e7cfa1b3961b3893170e5fa8c877b80a5c1f4d5688ca5dee8b2596d39e57031fb0da558434d221043a8bb194b487fe1fc75a4dee73b86f0cfffba02399752a03fa5069f06c5ecacdbc2d20c1296f4847eed0ff0c1bd25785deea3fff06c87be282312e71fb0dede68bffc6ae61016c29fe55611e62c758ac26a0ee57992f191f85f164cc5585e9c91c5905d30a0f87ff4b80a2d3ef74c30d52ae48eaff)
(br 204
(pk 7 19 0x343a6145ffc8716c04d4e29cfaf9afc56d51ca8b5bc1f6c2f59c57bba91ffaf38b3a47f0d188575b4aed45119d411ffd869f3fcffc5671539ef6f7a3a895338d585308edd7c076186deb3fd39eac2b0e5b6aa0cfb07)
(br 190
(pk 7 23 0x7e8b4b5aaff9c51614c24f986f23dbd9c068ade9abaa51422fb449d46aa34fb7d158398095e7fba8063ffb12de703873b8a8e96cdbcf4347b370db7bd397296f4991c1752a6718398b0a61068ea031aaf47aafe56c27915202c37d8fdeb5874661804fdeb6a8ebbaa3a7fea47abf80c755873506a18033d17c8e0ba9516fb69507)
(br 226
(pk 6 18 0x10c16c1f47ee3f2fe3b68cb6b9a8b8be8ac218fd162f28ba6d15f5874395caf01d35ee8fc5fe75ab0b74a01d2a4d456c6561d18fd860d7cffcaee4b55a4e4b8a028eea475)
(br 122
(pk 7 16 0x187da01fa57019f749f60715cffb18e94ad63b4fe9c570c873fba299c3f8ad328e8bc8d2617eb46d5e2fdce280bed8661f39f3da9cf3ba7f8323f7a0961b49ad4f7f087f42f8945179febfb5d16c3ff9f6643f427fddd06446a28df292d9f)
(br 234
(pk 5 13 0xd2380df2457de83a0c43a2b53a0ed5ed887beffd2bdbc245b)
(br 212
(pk 6 22 0x1b405eb9d2d0ffeb1eb576c7ae2b617fc9cc7e63386b99eb9d0c8f7b8db943d1bd34a8b1a2ef91f203ce697230bb4b63f45088b6984dbc4926ff99c2e2c61438f67cff)
(br 218
(pk 8 31 0xf91a46dda10d5e8e7334aff6ac2588afee901d4aa7455ab17d332d4b90a7c03bb7ec1173beddaa745c3338c450dff8ce8ad4a6d230ae1efb3576bb68a220bffc7a36d853ed7deb01a8b9da7505fe82b2de0d46254ce8aad3ffdbd58539e0dd8734b8a3b40b239cc84f94b72e92940e01eccd7e7c03cb8d41f76d767723b9dbed52e52737aaf6194bdaf5a7d2e3610e95bee70fe9745bec873d4fea9db4e538daaf61bb4e2b4ffd45d062ff4a190da52bbb5a4e7ec2633de9305dee80c4470f7d456f0f3dd4fa2b20d61cf5457cfd07)
(pk 8 30 0x2380ffcdfc076326c23defe06ffd067adfff972835dfd06f585c4b20cd662067fc5a20fecf5987ff9cf009129da62b2b7925fdeb41df672c56fffd0d77f0e2cc22fff5762247be2bbd6ac1ac341d06ad7b4a0e67c86d5a6de629fd2437d835f27d95b7bab0e0ddfcf7438d8617fb5de696a80ee4d519c6d3242b0e22cff5a0adffde88c2b560bf6aeb561fd6359f3fc31a54d2ce2c80d3ee777c561374beee7835ae726b45656f685e940d254515f310b7d467cab432261a577bc3c1db15945cf0f25cc27af5d2bea2deeb553e467e83a1c261775f7dad20e652a1c595617b7b92387be889fe8ac0e4368dc92595ffe7ffe57342b54ad59c5393585da8ad51c3c197d7b7a73cff1fa617ba91ab6457a94f9aabd189)))))))))))))))))
(br 178
(br 161
(br 184
(br 135
(pk 0 0 0x0)
(br 110
(pk 6 16 0xff31fb8abfa1b256659c914e610cdfb4e1d144195646ad1686f2e7693ed5ee23e1bb877318d6c3cb917ff4e6d505bda76a19d8227fa7c363dbd4bb074ac727dc39090c985aa95db4f)
(pk 9 24 0x1372be9a64b0c127b32d26bf461ecefee398f1cbdc7f1daafde6ffd26c9bb15eef49b26c0cb092ec32c512a550aef499873091d1e7a6de2c39583abdc0efa959267dbf2b7dcf45a1de680e72c377b539c3d87549538dde93d70ef0d1ef31610ec257ead46c731deb12fd2ef71e98fe88ba2c7fab9eedbcf7cacf7ad0c65e9c9347639ee6ea7a0cb148c6c8e89e35cac06476b57e1b9c9617bc745925d5d5aef30566e83b54a3cdf73b1de69f7793c068320e1cc418077a034fb2b175217793f5a8fb14a7925debf4e66d8fde642351b4f962a9ea56a953cb8fe019ee4f8dbd13de28763741d8c460de388d8dba854e0c590731ed8a4f8fe60e3cdf278377e280d4f19c615fa83ffc9cdaa974c2c4c19e98c76ffb64f6569628f7b2249f31b0ce71b22bbb38a7318ed958b27fb5c9f01c39e4422929362658c6768b53a9e8c62a79254f5a150b2164b158cecf530807221db6f568d43980616a31c9dcf69d8e23a7cd8e44bf45d958869eed3d0dcdbbcdc7f844d7c30da0c7a2d08f68b223ad084de9e31c2b2c46f35699fbcc71d88b129e2bee1d)))
(br 174
(pk 8 22 0x1d43beb9f8c69d1e671241bbd4af37b8f58b89e2de228ec342847f9ed3e4fcf7f3273a78ab6b8925c07638d2d42bcd4af932914caf6a9fbee4629b4bbdd87ca099a1f90c9e1afb10b55e6a56a214d6b8f6ca7dcb47745a21b103da8b9dd0b4347e8a32b3807211f9864f4dbd295850ceca16defc82141fc81b860301fb44b4b6f91beea0f68d267f96f7c91d15a3a6713e9e1648d0a27e847f91f945c8d18a62124239774bb0dca01c7e1297a787fcd865be4bcdad11c4606494285437cac46173deb4ae1ab20c56fb9ba9523a8cb9e4f1eef883fa2296ceece3d0399bbb7e40aaad368e95c06e5338937cca9a32d3f751b30f)
(br 214
(pk 9 28 0x1f2419158368a57310dcb56f5fb6f38a5b06cf630f58bf275bd27c2e2dffc511cc3d16cab61ecd5836f74bb7cee7646126d8685a707b3f138f7314625539a287ee2a2d0a61ef91ab0d034f5fe36f58af938b960ce832788a2cf50ac312a47310de56187c56035f86d9693ed0765fc735bdf2226b8ef2c47caed1ec8e24237bba8f0fd9067f72ba6cc425f242dfac39956c0c27147b30f11de1e5b5cf60c4546105db23560719d9ff5a1dad520e34188c9e8e61a9322b7a1edfe1b7f150add42ce587bad32b64260e1061c64d8b28cae0d42996241756812b78345942a6fb9888ffc511cc4170718b24631239c868b7891ab774c3d7e317d4dbe4d6c6df878ba9f56f49883f7093548add6856e6854c3c8ebed07d90af2e4b8d987bedf8c41bad53afd1d9c83a2c985f72c23fcd69aec4621732c95164c3c13d1d164261e3f07cdbdbe8e96f16f2cb38cfb261a6efdfec67c9eed6cd772caa1444ff01bf0f065160b8691cce9b01cf9127be565726dee470651d019ee570d76848b75a092be595a462cbeeea22eb52e78788b071d8f62795bda758fdf46cc19bab06fa035bc7b76835efb34f)
(br 234
(pk 9 30 0x1753ebd1f20613736f9b1283e5b2a93bae437cac0ed2a3259cfa95bbd1caee537c7397ee22fbcbf2db10b4039249b0fa6b5d2677a336dca674f9c52b98b0deeee3d7d3e84b911d8d392e7a76f7eea458dc2796cb218cd88e3f09f2ff4ee2388e5e9c1bf79ab26c87954be54b165730f367dc340d0348bef093bf5cc3d7e6705cda6e4dbb492574da73dc1b4a80d7a59035de1b7ba9d2b115a4cdf2b0b43241942cd95deeef1cc656b15f2c719c576afcdc4a2546adba87b622ca308d6e6c5531a774ce4613fe8d495da0c9886f7e7150b831364efaf74d30f0d9dcb9e61e770b45923620d223d77b288daa650dbed3c7ab9e16fddaa4973d4fa34349a55b5e4c7a7afb53ee2827f73d1ef0623a798786e778698780edf7594f29e1a7e6bc58721b07d62b7dadb94dccabf67119bff2ee25c3633bd3d717eebf659e7de233f19ddcf7cac9e0eed76777fb9c8355c6561935b1b17512a389f279dae29dc732e72d871e2915cbb0c1f7ba7163a0e3429aa6fd34c3cce4f99f06cb6283)
(br 54
(pk 6 19 0xd80e42970953c9f63194de6cc3dde8e3d328dd950dfd5ec3f897474fb0677a29d67ac37df91cab906473f70e4bf9b09e361cc1b4644447ee5720d34f5836fb5)
(br 94
(pk 9 31 0x8a6af5b5476e713c453706425da70eeb01a2c7e0f61b975384bb445c85d49c03ad487a3e6c340309420375b0d9d697499c80c8a6735fa2b5c5338ceb4e789edd421462b5377281dde3e93c5d48aad3ba033eb92fd8345b15ec4e7d7a316726c0e22a0e787fc8c198bd064855a7b3eb567332c468a363874b8d8e4fd1676f37de68497623d2eac63068ae765a7daa8b2106e957d4e603338ca569e317879f7bd949b061c9dc3fd1146d7b3ba63dad1722c9f9b26c87b577986c437113f27f941b22ce64dd394ef91db9c6e077706c4667f1187eef86cf90f187618baa4d5abda34926a67799ad907ad1b034dbca031158cb8eb33ea88a22fc93ef92333a1a788a1b568dd7b39ed10c58c5aa8d33a5a8b249195691b0ce4364e3bfebe48875b18dce72c1b11771fe4a3e84a3dae6ead53b940e00746fc9ba9e856588d377d3ad16723f0189c1a85bf2fc4ef322a4c03b901d2a0758c0a86fe1e32d0a2fb4ad478d6fc3276a5cd41c624469a30e42ed2ea03ad4247b6fa7c7396ee41c8a72774f98c278f1079722a49347730e1cf4f97545be8d9e6838f0f9707184a3d8cdd8730f)
(pk 8 25 0x89abbe6ead21139879ee9cd7e232e503a9aab4f8d8fc842d13987b386e1bef98789c6a842d65fd30635729bbb8ca3b9b9ec7df77cf69836253c9a4751445f70b7e87e5d55a8b3b88b8e939d2b130de7ca5730f0d1ab7d5a623f1ec767ba13b8d7cd96f945a7cc3ce58cfa039fbcb89f8a9a257f75dda31ec8d51fcafc4ad5c57655b0dcae15319b6ed2c3f9cb41bb39e7f69511f2fca06c291591e59f64c7df92bb2cc3c27ec891c9b3eeff2c39ddbed9273ed351f98789e7633994f4ee0390f1ef291d39967bf99111424d57ecad34fb2ec4653d76a4c1f6f957c48ed4a6261f16076fd752fd769c86a2ca5e53b937e40713c7acf3fde9b)))))))
(br 158
(pk 9 31 0x5b8d46bee366e73bb8c7ecfe2a8b9ef3992fca60fe4ce476385f6eb321e8fa3cf5868e90df4dce52511f9cc4c34fbebedf3da0739c03a6e8fa15db79bece6a55668f4bb96bfde10776df71d1a6ec1869ca1bcb237171ca5e62229b4f82e6a62ef4e2bbc1b7e768076fe38349c0dfe87636c1cbb180fd92fcc331af69f772bbe90d8ecb3381b398ecc962ed976d38df37219ea7dcae7c527368ba39a2b09cf6dd4847613f69dbf6c1ea9ee63fdb0d7e373511c369e10bb6e22fe3b2e771cff40e6ed7c973551703443cf3e036feb4a508b9dca30e3b1ba3ac63612f4ab2feeea25cdc76e28fb5f4fb9c840707cdf51738bbcb4bda5a01cdde86a363d8ec687b3ba8e80d1a5870398e3a501fc5ffc19db01dafa7dcee1dff4318603d877b9aa50a4e3345c1cc87997ff1087c0d838ecaee510f1e9e1671713cd)
(br 159
(br 116
(pk 8 24 0x5e4f12f9315984ff75b9d6398e62be7307907773549cd5bf8b7d779158315c8baf8fd34213577ebc54bb60e84f349cf7d6a4765a4515dca4e7bf4f0e5ca27465529a3567fbaced89f06713f1ab7c1e2d8f75e1e8acd5c5c61cd4c79cd8327907139d8d48aee6e0b8f96cc856e76ffa22e3bed161bf98ba9f5c9afbcd8365516d41726fb8e5dcfbf38600c9e7f9de1cd61dff1abd913f1d11da8dd9542b0edf18a6a350fc594f3087eee4628ecfa17b559bb6bdf9ebe60d5c3fdf57f839a25aed8fe0758bbcab117094d9b4fb34d53ae0b95c9f11669d663663be532abd9d6f72de69ef169b05cad57798728df4bc7d39774dbc4af2b657fff63)
(pk 9 26 0x5730c1fbbd064fa723215de5b2166c8b77bebfc76f3b396cc0bbfe3b12c6c5d39b10b4630b612b4e3b3f0b51ad557a7353c190dd68ab29f34dc1b9068d309dbc4a9aa78e49ec309bfe714edb180e13ee1edff2bce539a567fa9e038ec6ff653c8a27e0ce54d53d309dbc1ba31da9feeff94fc37984c0c00cdc9eaf1ed16fb798ec264e13c7262e8bc30e5b87f152a0e4e7c61152c719b939fd8ef7ce2e384f7dec88384dc58ceb13d3983e1dc5abcaedf5287635f3b4fabcbdbea54568e60307c1e6be8a35f3b1f8e1e2787f22a732ba39a95be959eeff01d4f63b5457107ee4d1b15d0f00f362bc8fdc87b06f31f95c7603a73720f38d8fa2e24df1dfd9ee13033ece3be1b4d2bb5487e39b81304e0e8f6437231f3afc62b658e4587c45df47337e94468e6171f80e1d9be6f370da93f89ca2e8d08a8da704a93cd578ee6d39936631b72acd3e29c7e9b7e7264a7d6e27314e667351d81dde1da7cff65495ae3248dcd4bc1d98c454786eff903f27bb62b64263e56fa69dbcaea01c3e2a4921bb55789d5c1193c1f09b1c0e00f362f1520f9ab56c8a6eaf31b5f0dfbc41cd09f777))
(br 162
(pk 8 22 0xec4c13aa90b5befbef06936122dff5dee53bfdce54db682d7209ae3031c8bddc27a3986a33e45bdde0d7fd1bb488b7a0e173fe77461c303d3e8c547887e8e7b6213b0ed0d1cd1d62ea516e5e770bc8be4068e6c306a95a94a77728d8c68c21309e4e7e03c1aff87a4e26421da18b7d78fc0d2d9185f7aa1ab233556f1fd3cef31b066a31acc357ea782e21fbbfc46af2bc7bdb27f0c9e436abe88d084f27193da2505eef1a21a782fef230da7)
(br 202
(pk 0 0 0x0)
(br 165
(br 131
(pk 9 30 0x9fe260c7a55a32791bda62fce53b180edbd98734e1aca89fe6f9415f7fa384873c61ca2e46b32adae67a76be5bd95bb09e630685c9bf9095f728b1873071a49659ed397860c9eb79f0c97ec18a9c5da45b61152636be3b6276fe49f0b9af8a8bee1ef72ddeee54d8d91a3935fa72798cf0f769b9be45179af9d9f8b301e77db3b68a2f05d138c8c2c7027db649fe138fcdd1aed6543e3910f4d9d8fd1ccff655ee0e8bda827c5cb70bc9c07edf8a5a156ad9c50b48b830df94b7153ae235751ff3e07fdc43f9c4df29f8ff1ea0dca631b359a0fd3e9b7a2346df83e07b750fd1441f697e46dd41f09b3be47bee09ef4eced97ef5b7d8e12e2f72783e1ff3a5a45373173173b28bb51a8fdee3d83e3b73d68093a81e471a9538ae55fbd68b2782fa74509e2d1c44eb5da458eda98b9c49e8b3503c837c9be0c0e1f89cd53ef71da1)
(pk 9 29 0x5f91c8d3e6ee29b125191b66852bad39066d22f5c2fbb00e47de4b48a690abc450d5b9ca49edb9c469aed6a273124908e0c221f38cfe420babce3352672dd807ef22dda76f15242275797adcd55c2795e6ee2ce5397f1a464f895c6713f5797639a71795d398681b3601c8caead7d5eab249ab108d399ab9114df919c6c01dc96e5b84ee7856cb72b8cedd785e3607d14dc72c1d45c01c5e968355e466e1376f20eaea3066faf803dedeb07d071dabc9ff5f76b9da90836279bee58a24d3645720732edcc5af803a3dfa0e6f88cbe73317b3119a83fde35f03d386f93c77af95d492ed9f87fc0ec79b2173abddb1daf6462a39b9714372106f67f2a70d01bdb3e6382781ffe3777bdc48ab0dd18d8bf58a1b9b7b906f94f83f34b373b06a713012bfcb63bfe1695d41f04f684c0e4b70647d83452c509cf9097f3437af39e7327cb32f1be57a3bd36d46ae55e354d1b1a86d834925a1be507e6e05da8ecff1269efc9a392f0d18be5c3a9d264561a5765f381a1272cfe0c836e41b4977abc6f662324d719fe36b51b6b9cb2aeff763))
(pk 9 28 0x122f13e570d01f964d06aac8ba7926dc273ac6ff60ffa7db84df94e42b1ba13142be58c2a91876b8543746630d4d7c95d4357170aa9c35afa0e9af4ce494f810fa73fc190ab546f6e6f9386be534cfdbb3728c66f89152275999cc7f938825c887f27f9be6eb73fec676e7c347cb893989aae349a7e69bf4f1fe37fb04f4e935fb2d71924d42a0ebecbc671ece53e2fe5fa01877c7f0e03498aeaf583e038b3bda99dcadc1d3bfb6d7c8e66a88d6e674683a6e3ae0eadef559bf36019dee7946d56eb966f94fe55a1406d73398a9e83075efb56daf8a97d8f630e422f96dc67cbfcf92f71676f248c39089d3f83fdef58953c3df6464865bd7183ad7cbd4f9cc6f97acdf2ed98eb30369e1793d19ab3f8d7ec7336d7096be635172cc6f34723d2f717d82be630bddac5cf4d5db376be129ab710f5d4f72fdf71364db96aa9e4ad66674726dbfca168c6df1280c87b5492b376a0cae1aa6566e8331efbb5361272fdf710f18f7da9fe3d72cfe232ee3df4bc350aa3463dff73fc679b1e8b49b4709cba848bc9bbb10f96688ca68cfca171b30f)))))))
(br 97
(pk 9 29 0x7b9070d98793eefa4624a079efc51a4f827a5a86ac6f7694fb0c360320f1cd5842d279c390ba5959e8ad9aa5613cf44ada40c7bc38f646839b8632792b8f93603dd84577df1ee6e1a064ef59a6d4e8c471b11e9217d30fc71f5e9f3ad832cb07d7e9fd3e467cbb80eb730f236cc133b98c6c1b278070689e6bc4f9319fa0cfa31fb86dd62150e42131d596d49d63d9ffb141a61e2787a4f3f4a099060d7160c3f37a783f6206fd1dc4b2b18836e787fa178a94875b82ee1d1b833ea95878b85b1a464317d3090e2c2c5d4a8eafb691285acb72adef93ad763b8d88fdc3f6952acd861b239d6cad73d837d06819ae1bf48e5bcc6131ec5f3b924c596bb468e1d86425bc351a1f30cfcf746853de9e65ab9ee365291d96bb17fe506710d91a9e6cc3f846189d6f31294343732338a59f625723fe4f91cf47dc5db59a9e99ac8164c4d43e6baa958eb0f071d5c960d36bf094f6c5dc4634ad1a52a347b6de3df88322f7ca1536bf479dca2eaca39b069858bb75cac70ecb0fa6cce232d7bf539bf1eacbebbc994711adbc07ca469d9cb8e6335b4ac873521bd2e4bd38a94ae62dd5077b8f62f72595a158e1a0b20dbf3fd959074f1393a7142fd0d8f663e165)
(br 187
(pk 9 22 0xe1189f3c2771fe18ed2e7febc63b17c80c496f7f1879867d37b72dddc34b70698792876ed90987a5cee1f2195e0badc41fe8c76ea78be1a9d62ea53bd6461f130e950747a3eac99ccaf94b8dc9c2a4a7069878bd8d86b14acaa96b60321df2270dd6e677cb284de91e318699df2abea53b80f48c625c4ceb6fe935b5fb88ec4eca23c730cbb31fd38cbf08552c75e70a181276655fa0e466a3710f0d0382543456c074690e6a132a9697a5b9273f99486b8c7f81c7eef366b36ac9144f09b1c9bd231d7b845663f7c9b773e6348f492b28fbb34a6d8693464bb49f2ca5df096eff774656911f0b1c0c23cd978830b9868f5d891b10747d8eca460d034cb6547ccbe11f86cbfbb338bfe8cac77a1f9d69fddbaf19c4aa784d1a2fd6407d7ee7e2b9a0e0d0923771dc5ffd0dc950def095c68348c2f0e836ce46eb6ee8ef3fcbc2e25c35a54f4c84dc277328958baed964946a0c35c24ea31f84f03efcb3d70ec0e8d04c075fcd9f7064be39f70cfba5764327f5f91906bb771dde92f32af2bc1a9dac90701b2b1e5)
(br 196
(br 43
(pk 7 20 0x13630eee10f27c3213adaafa971dab29926f4a3c4dab907d2d4037b8bf9431abb95594cdd95e57a33e6fd4f0d0d40e9457a4df2bb15b5b8bc844fc73b8ee1a57d9afc3fc31d83732acbd039a366c7a03dfbec8654bd63dd6c7beed25ba14b91f777380323a4deadddeb37383220fee39de20feb06bfb0e0ad81cec8fd644dc1c836365)
(pk 9 28 0x1ca3697ff848bdde06ebcaeaaca652e61fc441e903ecac6c5c576b83261e3f5b9f44923f74990f2b8d861f5e650d3ddca5e6ffcbec9d654d4aeb8606c8e123a83406ad3298790f6a5ddd28ee39ca3b897d6b6c32ac8300fdcbb46d2712bfcb17cb1c3a30a28bb27f4636856b8cb79b7a9dded71d55841a5747c255acb119785ce511869c40cacb1ddc6397119a97779cafcac0718e751d38b29de17dd4e2719725c6c4c15b1065d818d91c1a3297b0cc3f1cbb137c8fe9467178f6039144e8e89e8f194358bb0675987807f424127b8db8717a3b5eac8cba4033f25a2632fcbd32cca7db53241a13e932aee069ecb999da44827868d033ceb2a950a992c347a4c8a7713918d84d5e27bebd9b1ca65e2d23f236f8355e8382f4f19d1f9b63296acceebb035ed4f475ce2762e4513ca7b4acc4c13dd4a78909d136eae71d5de72ab9a81a9d1a93238ef8b827f5bf2e01cc8068c7a1a2f19d8d5ef9bf))
(br 186
(pk 5 22 0xfb76368c8f8e63a0d7ea54ff65a74afb358a35c356104f881ab299318bccaf9)
(br 90
(pk 6 26 0xd3ff7160d8b196badd66a790c6a36aca64830a95d7626718e604f8a348ddc0c138f83470f5610632e1b5d9dffec6af)
(pk 9 34 0x1fb5b728350a9983abc8a122f658ce977f85da9475628c68704d645ba3ad3ad3657e2ef97153ce518fd3fcf72bbed062bccb874990d8e2618c8d4ed4ab4248acb83a9e477cbea6c27a4092766c8cc7881a8ffa7dfb275f447966dfba98da5c930fe126cceb56933562ee4a3a078836365ff8ff98cb130f13cdbd4a8eae49067ff172bf09c486acb953a26d24541e398c4c73ac8aa7a64c661fc462ae32c7fc261e1b70e63e2ec33acaf2781b3293035643bb8e63499c22f4db1f8cb9f617b1ce8e1c1ac6452bb52c190e8e6a786e0e18a0fc3a4cc3d1cf493a4ef11331ce226d43d8afc26370e1507d1ccd4a4dc383e066a423188731f2835864f1ddd2239b3889ab2ee29e76d86c1a398dbba07b2818a0def072b88f2c2561d8cc5f1ceb22b851cc2feb3845fc0d3a6a43bdc1aef4c90f5389d867bbbab28c46c601b2b931f1aaecca627118786d3abb7de1036f7355da2a0c3f8e66fb57ec970795a53f8bdc83c314a85539e61ebb4da3cafc21a420c6b41af7e2426777be906ca063d806cb618bc8e3d8eae480d03ff93d590fc362f0349e0cab23dcc8030d2b8bd36f91d5d68f8ad9b49924755fdeed2ac9a588ad9be15db7513a5)))))))))))))
(br 135
(br 133
(pk 9 31 0x2155a15a8a74920f9b41d654ce63739f4545f6bbc61b0c76add1ba1f4f90c93f1845936331cbe238181ee76bbecef63b5c8e3aa4d1d78e17cf89f28a8e8052de347c0693146e36e926c6694900b5826477170a74d62715fa47deaf93181ee77db5cba88e6bad1ac2b16430d9896367cb3afdc84adbaf922339ebf5191f31dd91f3d64c92ed18756acc0f3190afc9646678209c2bea37447c2677d1db195a8e79eb8ddd3209873d5f749ff933e866d222c69317dae85724f3de117c9e53505ea156b9199c9665ddbfebd8fd0acc49aa4b09a3a631db88fdff25616afcce8235972ad1ad7090d7eb5b1d85507cc43a47bda714b92d047e3b46efbc62256dd91e88239bad76fb2cf5c4aa5abf48c25c92b0751af34fe25b51c5aa15057eb4dba3b6b4f91f2a8f62cbb40f112131b4c11cd68dd69238c2d65b5cdaad4ba482b664b9f9f6ed898e20a0cf503d6d268b62be1b17cc6cf)
(br 153
(br 179
(pk 6 24 0xc5af83e0d373fd4e228f84f92476b07f9a5521a152e4b9facc4d0df93ec1bce256f758c90b9d9559dfc4bd122df605e6c3)
(br 160
(pk 8 26 0x1e6458837a9779677f083e155389fbb977d13ed72604db2d7160bfc41f6249cd24d4c6784d19e6cec71eb30c75e3df631b56d7d3a09a1299eaf62a47ff086de3ea71cadeeb599c8ffa3ce3cdb4b23cf5eba188f7ab584dc24b1511bc668a263a4396b23d8a5da69dba4fa9c097e4f9ba8f67bc6d6ce28f25b55dad2a225f09c5b29a1fd1af1a0e6e813d19e8e5314af7afc8e1fd1e063d41c5f129575a33c547aeb8dc8eed8c7070a9e94dc90ae4d768b083428b4990e3d78b1ab4a637769eb5804d6e739219e94d274e7d94ec640a33d406cc59eba5ddabf1faed0a8391a9d8868d770834e59eed6f9b5e60151c3)
(br 166
(br 109
(pk 8 24 0x37d27ea19e44ecf502d7c061523be8dbaa6ad7812fdef4b35ffb096c6459b80cf94ead479fbb53f799e151b7e31644777c6afe36c8ef14bb0324f15f0babbfcc936265f0927f4f1a5896bf8b6516cbd447e471377794d96198f38a9cc60c856682594495db3b7b7db5de36974c65f556c76db4a28f39d71b5963b932efe91e25095aeb563a98d3afb15156548867cf5e485bf93e98cec6be5989ec987c1523ca25d425331be93f7625f09c3c91524efca4c5d97109dd784226d7da97a9a9534dd929413d9f74488a1abc2a707f3742df3d1178739e24392e9f2d885add2a3a714d024efd86e7621535d95f266a764d9715d90b848a2f8dcef12bfb1bdd0d)
(pk 8 25 0x4b145071b99ed111d2d5e1115017a25f79c96c9de830d03e0da73ec05b41567030f862aa747a4d3e0d33c9f4c8162478059ec3392ac7acaa8ac39b53fe67ddd841bd51a93152f19b72ad2bd848dcf58183557d86bb3139df4b883710d0e33c50640d471ed7f36c454e818489d4ac8e96f3095f0acde87bc2f579a984eb3fd4477af337097f5fe3139619109d854b1ca398a0ed204d512cb367bd1300896c5b447a5b38479f117dbb2149af3fafb3c98a3526bb11dfd7))
(pk 8 24 0xaf14cc78933ae1377b58c38d7f5341af32353b5945c4a64ce253e9d4c83e3598733932c47763d2d660e316d6451271fabf8c3a4ccea219f8834e4ff5fc8d66f6f09a4d06017109bf189b6a77912cef4eb591ec427153edfd669a47a2aeb18a63703096241a06b927d14f3b323be4e142f43f1f4549d63014fb5be4ce62c650a79fb0726b8f23fdbd358cf5161ba383ef959b3c29dadf4722afb6bb190acccf70b52d7c89c5be9a37013d68b189f8269d2e9f0163238c7f64d8fbe50c471155a04cf6cf419b4bfa319fde25ef9c404347167cb8cf4ba9c5acb2142a06175231231b3abf4471fb219c5f7ae3712f442c2f47215f33c966451da5))))
(br 117
(pk 9 31 0x1a7326312dd5854353c54a0fb4a5e394c66cb7db85ba2b71cddad81e9309a38dd6359b9353492838b5dd99e6e226770906df179abe7dcd26b0b9a63b5c641b9cfbaf21bab710d7a6eac089da46bad19877b29920b19a78447d74634b99700cfc479a1188e4c4687a7f0a9cb5f6b11854e51c0b9134ccc6b9e9ce83c7d247dba3748c9c56a308f3aedeed55fbe4ce418fc4ed20f928dde1268fc4ed2e136b7d8db2198fcabe602dfb2e576d63fd37da75c4ff5f99e6721e2c8bec73188d1da4ec1f84e2c6b46f96f925e35d9cbdc13229fc6786ee492f1aec7e6da7ced66bf33876550a80e398fe679b69e617089449fabc305e7e9a26b646db56bbcf4c5bd2c7e6cc17125d8c8e1f8a237456692c13821dec9752e56a3eadada46b4cf086e1bf56222719fb89)
(br 109
(br 203
(pk 0 0 0x0)
(br 169
(br 116
(pk 9 23 0x29e5c3b31b88cd2edd1f88fe4f98f015931d4c63371a723b6cbd8fc47e2430cd529ba7a5e17b5c2a7a67a6832a546d69340c7c8ccfca6976a5719a8ec1952b64f4ddca92ed357ae341374856a223b3c47a511c7a4cabe6ebd60cdc4647fc96463cd708cc6eb1d5e6db4ce5f68a534b867ad88c2c61151a2b7da95a6427e5798c478ee2429a2f0ab4d4a7a5511466dd03f478e72a5374ea6ed9fa4588c7f5787b7a3b23bb270d28f4dcd98acaf331c466478613929b665cbd87f6ce991e0af121e036cb743bdba3f60d4a78a7752ee1e25bcb224468f21e33716b9ae245eaf3922f4982f0ba360cdc0623fbee23849dd5fcaa95f1656ac61cc6d704d6bdc06c723c8eadef20c5bdc969a5cc97c8b6679f97f9305cbed4b75f5719c82ee4a9c396e9ab4df55ae4b69db7f114bc0afd233ffbc46c635b4603ff839e2f1fb9dda556c9b7b15f3c557b4f5c6e92916b8fe46dc694aaf364258bff8cdde12b65ba3d2c8934c2a72bf851d4818bdae63f7118db0334cdd19891ba5e71632a9b812e4f13527cecc62f01c1049dd6b6d952a03779c9638f4b)
(br 111
(pk 8 25 0xf767da90aa586a96d3af1da335681abd7f05d1d4784a7c4544affa76abfec55933191f5e62cb21ec1c6be92c8f1156d774c26230b746ea88a8122bd173e9abcca3719e6fa6a2503d8cfa12e5818038d6fba2e2ca7cd51d25d2896b74d3f3a54578ee2ad9bae4a7cd48ab70c225abee3074af255fdf5e8fbc9171aebee591ef5839304aabd742e3114454d3161f33cc0eb4fb28c590f47d5a968f6d731b88a873df571815516e92612e701b5d8f1adf4f9a9d44b075a60b95eb782a5e8f8cde607b1c268c8d65b1dae6e94e37acadee8ff46855f78aa9b9c4f4664b7b5f64fef87f2948312dc3dce116af6f7082bb3040f8dd698dd0b609da2c3745788056aa1df39078404829f6a38b4c66ef01151cf23cd7e7c13c6e30dd05c23369a30938f0f9a9c305da3363a7)
(br 96
(pk 9 25 0x6303e33e2b1d78c7964b23a6a3aadaf1fc7b38899c695e609975f4ebe113e1ff0f16fbb4a63b821af9ff080ac76af7d4677b8517a62e3698fe70c17d7a17de6a530e25b523ef8519a85baf3ff965f8bbeac213529c2f4bad34535f33037af2afa363699891c66f30bef3099eb5f110ac18ac79cb8cc7ea7356f92e1cd05a609bd62e2eea5af94a09f14e7a3a774c55fc271756452e8cc6e7b34b211b8a15bea75d5b7c05da3b799ecba2e89bfe7aa51b8cd09c2e3b24f9458bb89aae3113d4d6bea519b65a64d15bd845c191a7098c546edadf36674e1aad8c927ee36ba8631e25708c3b7c3a27d1adad436495ef2281594e60cdfcc2db67dd03e306d488546b04cc236692b5c154b43c2340574ed5e646dc70ac4b3863df62573e0f8eebc2d5b1b2c8e0c9290f57a88b8c75a70aa3cc64c390ea960e7ae33dd71b61d1510ecbed1ee480fe88e4fc2b193de239111c33f2dd)
(pk 8 32 0x4129f8a398de63b17daeaf46b521b94ea202832628b695ff22f15e3b476a114681839eb8c856b8e9d8896778dcc602d6c54c55ff4725afdebf8be031b62a02af7d170f3b6a55f26f9678779ff179b2dc47e2517e9c44cb626d9952f569e8cd26b8d8ce19ad485bd7c77f147cdc9d5d03bf401b11bbe8ccba2a639d877a653ec9967d9303f2f5e3cd89066499e93238559556a34190db1f72030545a47cc42db8c9842a12ac6ba1ec7cbc3731c185903bdf34cbaf0dfe80ffc5719769df4848a2f01f0b741d9966e16b7447c1bb5ce7d60d7f2fab5c26be8c7ff2366357f3182e066b46ebcd06a54ee9e6064f9798b9c446bf71c14b8f1c23b119b9740ff13763da9fb))))
(pk 9 23 0xf4fd3e0d11f398735054e3b29f6409c1d27eef3177b2134b02bb2c3120ff0c253ad94d738cde30a9ee962a75c3bfa0da879253bbf64e256c8323f96931e8989761c51fa28cd00574e094b451b3358c6d4d5d17b633311456cf40d6d19b7c8fb56cc1dba374e247d4c843425cef76c98ce30726ebe82334bd78afd37ac669763a753e42d7c973bfb62f718e4c6eeb8be46f8c720649b6d2e3772c93678bdf5764718d077ad19efa9275a6d4fd8fc42779fbec476d8bc966fb18c647a735fd73640631c9b7434721663e0c859fa20e4c130798c870c6ca1e618c3ef9084c54b2310fa76998cd551ba53aaa0bed76d31dee4aada41d8433e9d058c762ab4ca66303d04baf758e09b6e1802b6ea88aa6a586dad6e698e714baf048c6ab2e144dfd6f0cf4ffab)))
(br 159
(pk 0 0 0x0)
(br 105
(br 169
(br 116
(pk 8 25 0x48ab8c2635780be4d4afd337532716eeb9b485d92a91d82ab79b7afea54c6e485e491614625154b7df97edb119b7f2129dbb224d70bd1be4dd326cbffbc5f90bae6d99525074aff9738c91299ef8f1dfc4f5f2153e4cc43b277dab3e4c3afc7e77893e5187248ab57c464a3ef2f1c39bbdf2d00c5ea53fdadafe70a0c22b77bcd9b56374c385e8d2d5fbe657c030bd1e382a071aee4afe2c3decaa94a26381dadf38d38ee11ba7a377bdededf369ab4c6ee398ccd451bad3354753230f4a1ba4ad2465546e94508f40e04035edc4af27709fe55217ca64336e93bb2a553fa39d5ad93c5215e8dc6664893fce4a1e5685c2541afe2145824548c9151590b7f0081c13a6096dbf2fcec3753049bac405c4a3a7)
(br 102
(pk 8 23 0x18c8c487f32d6dd5f780cf14130abf4fe09ad23211a253eef254107418a465d5b92bf17a38ce3303d8e4655a254933c3d7fc8a5d1990c02dd6989695fd39fe0cfbc7912356e1c3c80f7f152bab0180461d75cead233d232b8dc3ee17499d76ea0cd70a84a7f019245ebf56a560fde63c22eb80c833382e47708b24651eb9e70955a4fc633335dba35e3c2badafc156d35dfe47c100b9f3)
(pk 9 27 0x1d7e4f9bb1e79e0c44f32ee89a28e68a99b4ef49350e1d16551e344a79a335c47dcbf9afeef3673dda7e57e3d84dd58ccaac741699b61476f92488abc42a3c781dc7a3864eada2a66957c68ead1da2b8dba18d8e8dbfbb4a655117d375e4f346f77a2953cda72be374bae898d04076383246cabdcb7ab4449253151a4087f9b73add3507415126b656b3c7e35d46fe6da7d71a64d7cc7ba8e54f76be98f4ecf733c8a7f0d7d3e61222e7493cc05ce7fb8b68ea0cfef6eb4d781fe146d9db8fd34a39c4d6c5445d1643cda6d9aa7f07d3e215ba8e6b732d31bb5e0ac6839fee3bd13dc25e66db9c47d1823c52494c25d754cafd34da6e99e79a7da2126db8c83193f63c0c4753bbcef29c0e8b3534e9b6431ebf0924488a3692fc9f20329fb94e2a2f097cca76fa3dee8b1992504d5e66d6e9da374480e462f7999d1e12fc8dfd27ae135dba6745119ba4ad1ef324819ab47e9399af9e9eed67dceaf00c54760674c51d257bcd9e00e74dd35fa7b80cddc734b182a28e933d7b319afaa9a9a33eaf3c9b7b46aaf4fef9a2d329b646ff25ba8b215bc832698ab48907f3bfdd1f711da7cd4f2af3381c0b9)))
(pk 9 26 0x98f54e83a947672271e899747f69b746fb778713a85f57e7ad309f08fce1069e5eb199ad9f88eaa0fee44aed3103e2a7a4d63530543d6efae5a10f0a9e2c14dc34a9d4b58e226ee9846f7320944f644d53199f54f2d1ef9c7a0d70bcce4669a43db24247f90a34e6301b1c26626bfc22f3681b1653f9aed3e9ad6f89b45e7206c1c39fa6da71988bbe8f8c6f2bb0f7433ef913c66df7d4d7a78da94fb2dd144daba70c10636ef0d785f320fed909b9ce79adf01d05329d3d31d236906d29abb1981ee7414ca38c753869a9f6c53c8ec8f82bfa231992662d7628fb98e07a9df7ccfa9912697d12a3976c7068ed5e2722be9cb85ba459a80d77b2475b3074c5794f3ef5898a0af8e55fa6826397b75347e1f5cb75b2af41d13444cafed0aa5f76338bca3efd581))
(pk 8 31 0x3870c8a63092999cf5f26798ef75bbf63b31b9ca642b0fef2310f96f1badb297d6276c9757e2f7879612f9fa2a9b90be6332146663130737bfa82037afb41370a08edce47d31e9dae1377ebbd447090b9caacae199e139a63bcc636ea348d629f7f269b9cdd0978c8ccef233474fb3b1b6c7ef1bb86627d19f8723738cdf6caeb98e8e20fd69a8bdf1eb0afd55f3b780e996b66f8fe8d412314d45c224c3741840cf5ead9aec4d795f10667ee670657fe62c924e1d05351e1fc941dfd723bfde2cf59ee0601a15ca2da246bf67be4e101f9d6e82af47bf263fb07bb9cafc80da29ad73145f39e6820c98be49224e7218552b385da7a8b5fb6c67a3fa9f5b47a6b9ba274170b1dce335ec7b23f72099fe612299baa26fcb516238f5bad36d9ee766731a7)))))))
(br 74
(br 166
(br 116
(pk 0 0 0x0)
(br 88
(pk 7 30 0x510c51d83a8d0a81b59b5b5eec6bf54990c67a3451fba49d825db87bb2492a0bcd3a77692386ca64349f9e739bcbbad1359e79f776e176024a29e899ebfb5b872de9ee121b5dea4e347cf347c6b77d6b90ccf225d9f545ead74bcc514853cc5acb955e9933a3deec3)
(br 111
(pk 0 0 0x0)
(br 121
(br 94
(pk 0 0 0x0)
(br 133
(pk 0 0 0x0)
(br 102
(pk 9 26 0xfb8d0ee2db0fcf0b75e5d00cc87fbcf3f5cf059dc9699d2a51bb1747ae321abda918e0e7e55a65043f0285667aceb34e00b6720fe7bc74e82d347b2dae7e3cf3f5dbeeb29936fd07f79efa2b2ba42693b1872288a5490c29f56cff4c45038677474037627ec3b18fadb326f3cd76f3c0c50129d38ba5b77839accc70a369335e771fe384ea28ad9cabf52634f8c6aa639ecafc5c839ba094c4f108dbf69921a7caa5e7bbc4e3b394163d2839cb815532bbbc4efb21bcf211da145db0e551ed309aa8a8eb1c450263410b75ef6ff50f61fe984d67ec6fb22908088b99e3756110ea41fa9e2e27da78b93c3ee1e93b0054fa5f6d31d94d61e94a7825ed1f325b808db9931fa81d77b529985349e7ab28f7796da627a153245af10e12da5d3a959aece51d7798bd798caa8227cbbc82b6821aeba7d42ad5354fc4e1fa3a0495338d30837d5f4fefb8e721fb38e4c73f4ffde13dc5306375292d0416c719da14c92ebd)
(pk 8 25 0x2b216c7410d7a70aeb6f5a76658661aba3c3ffa3bb917c0b1b30fccdf9729c2b7add383bae15015b8beb31ecfe1fa495495486f33961a5cde0ad912bdd8bb61b6caa2156ccf05954d792ea77d1bfcf0b7b3c57b0edf19e44996b6bd924f52c22df3385856f4c47a5d7bc625db9f60b13cf56ff40b6994ff504fc0bf30f4af3f572ab8e18040a0b79b92649657c72dccf19f332e0db47e1a5a6e579eaa9ddea494178c96b379b58a79961a5c6bfa6f1acaafb3d1113c765d31b1c77014adcc92f95bcd869f2be3c5d851afe92e6fbb16ec36931bc66788bb599dc97d11429565be57cfef03a6b1171ac7f77966d))))
(br 148
(br 131
(br 153
(pk 8 25 0x2c4fb194cbd9b88a1cc3fc5d6ac42fb29d4c8ad23f86ff3c63473171bde9a42db195253816229532932baccf2021bde974b7bb6a9cb3b2ad75114e25468afdece28ae8dda3c4f3cfb0dfe7b7c4e7e0b3cf53dec57b31b776e3f44257050ba051777ca6ce57688dd96931b0a74e79ec596f18c5cb922569bbd3a576ba7ebc59bd5b90b3df25ba8a3bbe3779e69c5ce5044ed53183990c51e23cfa73b18c31b121edf299b7cf3cb88adb4c86fb4cf98a7ae67a74457db890d323b1b9a5b46c67317c98ebc62f90d8adb45aed36fdd93aae0597)
(br 161
(br 154
(pk 6 15 0x4c32685acdaf1962a3889c88ebad4aad77b51ab3a7c049af199eef5ec76fa426a3f7a22b5d1adf3d16fecef5d)
(br 159
(pk 7 24 0x11a67c5c4c57b78b28e68ad6ac7b6faf6936588737474af83a6109d1c1bb066d1ec87c5ca6a505b5df65b295a2e7d91d14f3c451d6f23f6b10efbe4366adb7c36676c3f621370dd37171d6d5b3c7bed49d7d96cfb679ab6a60bd48a29a3165b56b8ed5e3afeca6ae0db0768b944ae3763)
(pk 9 29 0x7e6d2348b4cab47d3bed0a22e157795d882ca29d1db0fe7ff3caf07e5a0ea3995dbe2249479f9443551ef03e056bf14113ffb4db71256ae745b9f8e7884f3c9d343f9dca9db6d6b1cf6fae52bbcae2285799b59e08b5c0eb59b492cb2bd6f2615059fb5b2bfd29df4c4f455fa77d79e31c1c477a5bae94e579fc16273f7d99e156bb38e48e3387e46939569ad6529eb5689db57189afd33edc296dfb663ae95f1f5acc39dbe1c8d9d0d76e3cb53d42a111ad795bd81123d39f83a517799efbe319c15f3df65ef4c3872ba94a66d016db106280c562150763c8c9f7ecfc8794e70fe7a6a14c67590f7d80b2b6a2beb96e4fe1bb528eef8d4d7d368aa75cefcaccad55acef15edc2aedef6ad42afe0c8be6af1a89bc72573fd0a8d0b4926d288c38bea514ad655924aa1bb071efb4f9e7ef82d6d4d0dd46dc7995f20ea52a46dd75694aa65bb3ca5670dbfe9c91d3a85226a515ad885f72a5bae9f7c7f205bf3dbe0253319f2f27e5d7d338ce5d5ec459693475e95ccf4afb5b1b)))
(br 129
(pk 8 27 0x1ff1b76a8d195f3de5f65391af2d4e9b5c3b15493e79894d4ad316cdad60651c33f11525c51435c6b57071881012af3cff17475c534aafb016ae76b64342b1cdab15e862d72c3cb2ac6bb468ed2ea53d658d8d64bb3ab8c48718a613ca15a86fe86bb137352ceba6982d3b7c86632eb8a0e051bb875fc5f075eb77808ce571642d73894926fddbc622116b8de3d7f18f79a9473f599d62996ef3e7f6bb2a02abef1a896f0641ef9e222cafe759fb2b19db48e25429de22d7f580fd35277a7f239bb8a3a5bc04193ac7b47c694a1baee58f3cfd6e9f7380b5d76227611d9d1a571b99)
(pk 9 38 0x6b06b0657f249b895a31efaf5a4ca2d662253cbd6a50ff4c9236fe9e8e26e627ad7bdf24b9aab5eb217d314725da37636d0f067f79aa8bea7f7acbfa398db8c42c1fbeb4e5c1647254ef821fbebba20eeb31a141f7cb558e53219a82d546b025d8aa7c8245349cba46cc84e55356724c14edeb835973f2ea17cc63717adf5db3c988fc0a317d7addb6d6a90e1fc863b4129a9497992eb1cf4af2ab55d80a7fec35cbb1ce2c6b378c0afb2b9b4f91db5257b73d6ce2521d3e2282bb010c3915ebccba7dbe46705992bd33f46c0fc8aedf22380c271af5ec8c22fe8e5b3fedd767cb18939506baf18fb307e1dfa22910fc540ecd1a28e632aacce408c6848e87c9c4b7bcaa1bd6c074dc6b3436d50ac991d3509e6914f5aa530aa1e1ff99ab611dce932299e6bc48f2da74937929d7bcd76425999e04492a403953bd1e43fd32d8cec397d3f625dd383bc9cfc85aaa76307ca72e6d6b33b7fcf))))
(br 129
(br 105
(pk 6 20 0x356d45ce10c7cca34aa1ec7cf86ec5eb110771fa6028f63db4d3e30677b1ff5f65bbd6623f11d454f348566d4ddf1740966d670eeebb)
(pk 9 28 0x9dfa055c8e69d5a69b719d5d32e2a22f97f69b58d7968d1cf8c0ea342af5622ddccb8ae97250fd3ecaa88af6eb9e28e99592f9ea516a72ce19e66ccdf368d8ba90addd1bea7392a8ecbace6a49168320ddfc33a8bcce5bea71753bad31da38a21b9734d2e470ab58db8529c1b99358d34bee583c8ede33fa712a6b9da679fdb2a538aa2b2675ccb37249ac839e554b797631e11c15d2a2628578ddc539acee85596620d98accaeef9942c7be9dc06ec1aab205065b6858f1de7e6df323eedeb267d596274d59b5df60208f6db16b602ce6d65bcdafa64ad1a6b0d8948e77221e7e8d455279c6854b78ed2aed894a446be21a89e9af6f07342b1763321f8a7a5325b3e914a2e307264d6fe358c7e89e22f329aed1c15b30f38f694754456cda474d476d607576377136b068ebc8e28e5b6309c8f53b19d6c5dea9935115e421e24f03e3f4c889b5a6694d9c4779cef38e563f53b56b6d215bb14e28d792198bab5c4ecd2da857a05ac5e33cb892445f51abbcb11cc6fa4385a2782bc5660e94d71a354a7978dbe166ec1914dac6e2523c8b2c6fcf))
(br 174
(pk 4 11 0x15cdcee554f91de6bfb7cdafafb97)
(br 127
(pk 8 21 0xe2ce63578963184e0a7e154be9348aef46c8ffb0fcc625ab88b512ddcf309cd63d9e3c72e564371e5d11f9016ec5648b877d89dae0e92cf39762565898d96273f73b5d6e1533887c4634ecbbe435d25541dc44f7cbb6d3259df590a7e32edf63572b249ab26ae2cba733ae81faeb1bb1dd5916d62a3ad6c6a4e15717a318d88e9782353bb4d595db542a4b3d2e88fdb902c3a576431165a0b8abdc39ed642a53bb86fcf)
(br 151
(pk 9 31 0x145c85b9f9157b6a945a752e9a839dcec2db19f614f57901d2e2b310777b18e29d5102b35d95af271728d0098d1c794303e7621c8ec59601c5cd7cb628d294aa6824b48ebb2ab7daa2a476825316c86bdbdac8cf33ab51e2a1dc8a04933cb2c1d46988ed1e496be3716cfceb76d2e714783a8e8b6475e451775db187601278f68e8dda4ebcac36c0d29ea5657659a8b4c0bbdab6492aaf6f402d3696d0c6954c3f82d618cfd16d53cb8acc3f975d861e099da9db1c5aeb29f3246b022d85bd282fa5313cd4d2f267d784e8b7aae36a91d433d4f8fc6bacca391a8adf3ff8aec441380a653e27b7c478c98a2ce7aead856c7fa4b738fafd2dd8c5799fc47ef1be88bcceb21c5b4f94cc62538c989e2c9eba486674c987020ac9c8a27a7de7c47ebb7c86ec602837b1146db587f05e45da3dac71f9af4589e7a43694ce582a228eba6944511f889ebb1ec5b1b90d326731bb8175475dbcccf36d719ef11aa7ec60c518f56d4b071fe9adf13be89e13a194c2d52a34f2b8c4a47a964c2712b4d9da2bb41971b)
(pk 8 24 0x8a3c0ae22c85a475fc9311ba63c57a99b5cb2cefb32fe8e3977f13cc96aeb4b1b584754428dbc7effd0d72e59f102b9c2acf3d51a51147bc1cd3a0571ad23c6255475eb3fc5f46b9c8fbe9d2bafe1d1058a690addea0577b8a58578f778c6e49408845463c79f3258ef7caaf5894df9d6710b1ed31afaee931782a522a3a23bce1fd052d7ac8a4b3590fa8a92193415e9ce3922fa4b1c9174c8faf5ba68e6ff76369ca65a682ee20bd5ca6811eb42df41218eda63f236ed359578c5f2c391a96ed8fc8672bbb747a94ae8f33de359a39c8fcc911c952d2abcdbe3af4a08b633d8d1d529b5ac68b83df10272d2a5475e94a8dcb3d4751193d1))))))
(br 91
(pk 0 0 0x0)
(br 131
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 113
(pk 6 36 0x195aac4ed6d0459957d5693157769a3b36d452be152494cabd31d4bb35a3994c7b2a8ea774bf98a43c8bf4cc56d429e2998a45cff33143a720ca3436d733dc3a24122295b92df262ac8de0b)
(br 102
(pk 6 27 0x6d53cf264a35e61abef3809bdea43722ec2d4f24bc6f57db735b4e628fb77264ad719f46f153eaefbc02f315cb4addeafa1d331416447dcc5829a662b3c05e628b47feb8169625)
(pk 9 35 0x1d2dc83b1a75046dfd2ff2677f3dea77add96d202428562ec185a5a6cb4bb5bd116fa25f1ab447bad8953a5bdd80c992773d9533d5a7721a88fbe63b05d9926517a92651145ab931849b3edc3a3bbbc8b9f4a284933c7e72e5c672921e68e92793699e2c85af528d9849fa22e3ffc66d3ecbe8841c6f1871ec05167796f9ef1accd1553451dbe77a49e7964750babfcfab73b98c5d544ef678a25f215a3b5b76d624aec25fa2c9c83a5db3c8b5c21125a3e7b5638de1b1d94d5abfb854f2eb49c9fe79e16d77ab2e347a8efe996f3bfa5c4f164bb7f85a852eb842dead21bfe92fad9964a69d302c05f3fd696b7de7d6b348a837e98117616493597c01bb12eba35c80609f669f5ea840b7d22351bdc28b3b90c72928d17c8ca5c5c6d7bc0b7e9db54fa36ad3846b0e7e8be226f428c3a2c2d6a0dea9c2160b48ca2daa2f9d9dc06efcf02de7bbd596792e1f9e99e4370f9e425d18f48a3ea8b6551ad71da9f6ff22142d6677699e6044571887b4eedadb5cf2495ba699e8d214bcc5))))))))))))))
(br 176
(br 116
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 121
(br 94
(pk 0 0 0x0)
(br 178
(pk 0 0 0x0)
(br 133
(pk 0 0 0x0)
(br 102
(br 122
(pk 6 22 0x3f16d0e7b7a8de5508716cf761c43898ffea960c8c37e2a9c6657b78dcce303f0e62784c5854a8ea553dc1d82b0f6f4a723e5dc54c8877fd4c5d4ff)
(pk 9 34 0x24e334cc23cc1713ff84d3faf8a20ad4acb8de3a8d590d4e33bcac9cd3abc7e79e985039cc94ec36b01752b30bcd9e0ef5328d53ff6719ffbf3bc4aa952d8d2acfb78de99538fa2e09ae85d2dd871ea5c8735a9cbe28ea787ae8dd4c42d56c03be626b330dbe820b0bbfd779641cff2e99e985338e638d5a31ff0e64394f962784d1d1ec048a530f5ffae90ece393ff7a1be5ccb6718cf4e31ebc3c2611316c6f43a5e95026ba6e21d18e29ea654a82f8edbc53c2897bf2dbc51ff0eb96f32ac1d7e2b5c2a4b47bbd61cf1504a6378e4137faebd47f94de8f5c535b1cba86ac798d587317503985ffe6798367194cd6653bd0ecb36f5fb0565f9b796d61c7a0bfa8f51857cf0167b0ef73adcca67c1fcf3cf0b8a5a46f1d51e4b55f412ea645ef2f0c39ab21bde9e29c5299071f97586537d17c5b60ad1f0af53bc6f4c94f1c975db2d18987ff7c5774d25982e3daec1cc754c2a561417cda33c3eafa711187ff0ff9ef0c04e299dab4e5576cee7ed725c531e2edeb29739dd3247d64de79e852e3d3f47535c1ca73920814b3d52e45258f77e3d38a5f9ecb627d5e6b33df60e33cba08ba975338e3fc17412a8ea4558a8f52a67530fcbaa735916c387e7aee80ba9d05ea65693d9b91dcf))
(br 82
(pk 6 21 0x11f9eabef324a7da5862299176aff40e858b36b1aeecee820b32cb9b4f5853c51d445c7aa7d1efbdfae0b86cff)
(pk 9 31 0x2ec35d65bef37aababccad227a65ce770593297775d9e90a163945bd7bc2a4bc7827ab7ef1a0ec725f0c976b25cd67afd6921e6d3b8551f5923e9d9e2efbc7e35fdbf8a453f7f9e29eb253cc82ec745a3d766d149ad2cbb23d7182e724336d0a9f65516bf79a654fde6f3bc726db592de794d676e2b959a7411f9e31b74e2c94f4b1c02ee6d5d894b341dc57677f3328de4c949ebe7913e8041e815dd384e657f35a5cfa371fafe9f5daffcf47f794c24f78069cde3bfcff31948f6bc3791debb679b4bbf3cef22b730de7c297c4caecca27fa4cab2bba738b556fea77949ac6f0a52c9933e7cef35d78d65f0dea60b5d2bc3d57fe238f27bd2d1d412fe8e89b1c5205860b79e79e779735d4e69c307576d6f34608ceebb9724a3de6cf1aecf36b451ff4994b17c3bb3e145d56eb305888d837a5bfc61e901f992774d3966eefb1de5cacd792ee4b330e5eecaf1f70caf99714fb1caa2fd39dce4a7acef9322669d04e57e7724a3f7ccaaff512d2e5225f6157b0c84a7029f3ba3be78d5df3b9bcf51ddc51f2e46c7538dfe65ed3efb5984de611f3cf30b17cd2cf0dfbe33fd4bda5de7b1d77f46dd792f04af4b1b67))))))
(br 178
(pk 7 30 0x5956d49a3682e1f314cc567a15b9dbe3b7d8098ce541f28bd43ecba5df44cbfb505a89160ddc8992b5cbfefa692ef9f3f314f5e722a742e35bdfcd798a15458ecaad71105925089b16553316082d3a2272cf1fe9097bbcc537882a2eed840b1e790c441615716f84f315ca6998acf12b1328a4965757a9d868f)
(br 148
(br 131
(br 159
(br 122
(pk 7 16 0x5eca6431d8d8a4ef14a68db26d63586d9e146f66733fcca75513545f2478da9df4cfe25ecaaf1afcce930d813cf7178cda1bfb105ad6ef3368dad4f5a1c1725bff249db55130a6b23bdad660bbc6a75fbcc6bbb3781bc3e29ab0a44cd6c158b67daad9ff7f8ba9deee9ff78ab9e9329b1)
(br 218
(pk 8 21 0x6df95bf9eb35d96ec5aeb560dce9e79488ed4bb3787151dad8e33d7e173e48bff2edf2aa7caecdbd7182e53219f2f59482cd2cf351e2b17da313bf63b5b8a4d4da5effe555707ed2b321d769d63ded5e828b76c1b45299a955440e612a47a56ad668b3ed26ae3a98aecd607e0e5fbcf3b1fff3eb299354bfc466f373cf28a4dae47b87678ff914fd5e0f9b570f6b1ae2c292a41b93954d46bf6ae3537f1)
(pk 9 27 0x5b8de53ff138099d7b36b490f390d86ad44c7679ce436c28b22af672faed8dd5cb56d522895b2106284f3a3b0f5914a21f15584de4c5102696d03e6f0f6527fcdb35ac5135b216b5515c76f3f73bb66d56bd6caa3c716dccf7d0b0de1164c56c95ae71b548edacaae1cceb8c17119c7345fec3f013689d3f73fd87e84cf6b60bb1c86691fffc450b145ff2706e15945119ffed2ac23bffed62ad38c5e28d7962dd9d7f3fd585e31bd1cf38529d77f42b6cf12b19e8eda10bfff31b0ce366b460e6b4d67e7f99ebb7d8babc6fa2c9b50a372159b5b10fbcefac90ff9f3c359bdaaed4f95b5c5484bf207d5d55b256fa35a333cf5dab79967ad8a24e4dbf09c3d94d7934fc1be746c517ac6f6ab616ba69b935b46a0f8deb21b8586e6a3f44e309afcce3d955834c25ab7ffd86becf6ab5b44e341c56caeb594d7d80be9141f14a741bb5d534dad633d9c9d1bfc8529a7e7f8d74fe7f1)))
(br 161
(br 129
(pk 8 22 0x1eb6f62b0e438c5e5ae0e60e31646df788eeb3eae8791f875ac79551acf26e0b80e77b3cfbf511899c8758a0b9746e758c439b5e9ccefa8e1b0718ea0c8f3d1dac96a48daaad6c3f1ef56d7e2ae305d0a78aac3073bc5efbd74ce7aae2b9eb51acc518f3d8a9cb7256c64ab9f6bb9c36511e97e1c60b9b63d2da3aac279f3082ae44c36ed40e37927d74150dead9355d9c191cea2ed4753a7921550fde796f5610d944dc471f949f5181d289daaa369b92b3fc7a45c0eb11896cba46d7ff)
(pk 9 31 0x12645a28f4d56452fb237c8137ad9efb1171f8c7bcff08a39b51e43c9215391ffaecb2dd1845e43f1ed3aaf4d0ab7daa4558aff8c69c60242d73ac1c62cb5b41d9ce1ce574bf0993b355c16ccb6e46156b90b5b016557f41fe455ff3c6bf6d74ea08fc177bfa3e6dc6e4517521513e8f2d426497988845447fbd1ea388eaf36a6a2c852d838be5d17518a3a2d710955b0e907f3cf4fbcac05641e68a35e6d0fc2673f25d24d1db8fae4da3aadd3fb2abda09e7c9b16b3e9bf6e1cf7d56bbc5f36a3de32493e3ddf670bf0a82394acfc04aec59532c26fa163d9a32af5a844ce0e9a9e445ca47a293cb2c753917e4c2eefa7f79e7a6a22e828578ce544627282f19e7fd656f65b8322f9cbeab08a45b88b1565e78c6f7074e9d643d1c5733eb85b460fedc839cafc52ebbceb51255b6554c541478b0a748cc445dae9c09b7d041cc92ff9eb5827962bd348ad6cb36a2d1c5924c325d2305d7e1756795d0a674afb5b1b))
(br 153
(pk 8 29 0x18efd3aea8b7c76277a2ac1cf3cb177559518eba7cf2fb0aad55c679323efca75610a4263db7de7a7ffe31cb0decbb0e2a57f499e42e2a81188de6e32caee243d76d736ae8b3f42a4f9ab3c5133d1c2919d5518263620ff48c13d5f90ba27045133f445d6fb5d764349b873248d6e1b7c91ff5e6477d89d3e028ecc81677d2d5fb2d1d76a0e371758dba7c87be5a246678540436d7af)
(pk 9 32 0x1c5af9c730719668d67ebf3786d3e62155de2d8dc7e626fdf1469de646053e29f87f0ac5aa31271ba6918a236bacaa3a6f1451e64cf7c8ca275bbc662d70d82df222ae53a640837aa8095d8ed1232efd8239bdad071f86d8e02761306e081f85b70ed43f83955f64e9cd34e205bea7f3dae5d63d78c75d218a731cbace33b535bcf0ee68ba446215f3fb71ae74f323d9afc3f4e9ca32ecefb711f914e60c2da2226b4d59afede2c6711b58cb34ba0b98ebb79fe69fcaed15f8d83fd0ac41d659955e0ca4dc57ef3c367ef968afe51f188c1fd388afdf2462fae86c5d6b68a6c119c16e0f7add5e1b5fbc87e2ecfd77feed33bcf8390dbe45299d631b0ebf8af7e0e37110727fef5d511d4190cfc5543a8cea33407c583c98c4aaa7471743daba6915584aaff9459479ece3631025d98bcf4631791558e15157bc04028cc4bad66f29))))
(br 151
(br 110
(pk 6 23 0x2568e5d762c8ff67ad6599e11d1f2ee57e853617752ab311abd962fb9c05322ead6d629d667a69dfd46c85221ad34cfbfa3c4567e31a42affb70d373c5f4afc1d6ef5fa42ef38b5)
(br 129
(pk 8 24 0x19fcdeadc5f126fcff1b838c191655abfab08d727ff2994e9852e8e53a7c1fa73ceb44a0f8a55ffc2ab74cbc625e14ce25bb064595fc460e35a33fe0cfea9fff9948edb5d96f5ffe8629f5faecaa5b1dc2eef2deed22ab09d761cf181d3c8a9799dccb61dff2560e63705c4a32dd8d8f51be23b6ed0abf4990ca6154ca7de6a7b319c8ea721ac39aacc4576f50d6fd5aa641d94bf9332bde29acdac35f30abd4369d2289c867acde253b48abe61b42949e6bb1142b494f95770dc67d2a79751)
(pk 9 24 0xd61eace0b3c8dc6f48293d1efae94c8090a0ea27de24926dd9a53489ea9a22b336aec2e5fc05cbe95988a2a427738b588b92cf041d9e33cdd1c6c994ba3adc5fd25bfd7d99eacb390b61cf5295d8bbad22b5889c64c7671b3218f03b9625c95bd467d98e52ece7725e951b0d2ce995dc782de3565f561cfc6bf31aca44518cf696a924523f3b91f7867a3a292de6d80d653a9f65bb63f19f2e012ceb26555e3f476dc520159f7966925659e718f1ec10fc5b9f89e8f3ca8cb96e375654e34123536b24dde44698f23b2a46cb0afd3bc2e3bdad1e72fb761590ffbfcc2aa2b9e5652fa40444d6e158f3acc796ea62f96f4facd959c6bcdacf4e0cef3ac9594bbd45483ad6299141a714cec6b7abf7d89ca73d5fbbf4867cbbc8a2853ed44bdbaecee7a33ab25647e12ab6dc7fb5c1c8d61cac9ad957d695983eaf3ba4cf14053ef34e32ca74ebf1fe8eb0eb3013b9ac8b1)))
(br 126
(pk 6 21 0x4b92bfc3297e638ba47ab59ab1abd59e716de25d314751c875de2c802db2278a5bc171add8daf1819f3391ae5d76434612fce147afce4cbb12e58f3bb075e3064da7fa14e5664b57)
(br 157
(pk 7 19 0x25c54ae2253a89cd644e9f8f2771c0b824bdfa648c8f1b3c87fe0e5d1125d7e41fcd9cd25d9a3179145bea7b38f0c65dc8c494042bc78d91fe318a3379e624bcd7623cd11c2c6dfac7907a72cde4e436824602af5652c2ea8a0e977acdbf90ec8c51379e77602b23cad9e67e22d6d5e821b6b)
(br 91
(pk 9 28 0x27fe89e925c6b38ae98cf98e75ddf41177d4df530fdc4b64621713cd550a990fd4dea09c17b4e9f6bd6497fb25fe4367399d7e42995d90eb0e827a5d1131650ce59b598d3aedf5052d4fafd0a567cc5731738ed7e799732959991388ae74cbc6b723358597dcb3289d7eb322f97db52ccd52c5d411acbe38d5a42bb3995c9b5c0fdd8dbd88cf7f2e56574a746539118c28ab69fa7d8af59f30db289e925ce9ba52edf5db5e7c49cb99d0a22576f9e8d8a6bb3177b290a960fd4db69f11755f4d167e87bf46d7f56b2a2bdb8bed705d662b0fa89c7b6be229f05c9f0da8bcc5f0ff7d9c7995dea675159b2a65ef19eec8ac5353cfadc6ec4b7973d53e8cb33bd5de6bb4b99378973ed5d76467a5d41110a85b1df2f192c8e537a9ac36cf2dca72b976d682359899d76db1af7ccf42be53ed7ac92c36c7af)
(pk 8 30 0x26d669c3d9ef985492e4a4cde39136c28b3cdac5f51415786f970517a02ca83e9d2a9a9bdbe2557a6bedeace79b3d61c4458737a688abde333d18a24b531dce5323641621f496f4053e7277bf93ed595249891a5efdf2cb17ea2fa7210b9d3a0fa08dd5edf8b4ca6bd69c26d8445f26798ae92e5669d5c1075720e497719d1d597d6591b997259d6ed6f8e5eac39741834bbff9bc6494991df4cf6b994c44acb4b95cef4e7ca9c88fa7a46b0e253b84d2c452ed42c3d52dae22533124dad334e28abafd966786df21379))))))
(pk 9 32 0x93f19c9e1d05f65d1d91a6bb62667fd3ad164db76c2e13ce5cd85dc7b9524c5b41d1620faa36df639d60bb532a7d0b2f64f8582d85c746b2e4bb85f5ad44934bf8c24b5b70d72e8c444bfd62e41dda8597f09bd5f66b93d169865c0bf1b7c84a675a095cc4cff7472f37081d9724fc6256b95c44c5e49a249ae5c84cfe70fcf937ab2839887fdd92b2cc92d4bb3d937193fe5b79aff2e20ee711a6b8b5972ed89560da1ab27389f191d855e67937384087bc3be4bc129507d0777b48839ad1df46b02d2e4d2591aef8d2468f5a29aac6216aa1b8d60ee4afed52d2cf19ed2efe78aa97219b4fbea49459f6ddbe4bf8c364bddb5dc5593ba6809e9659dd2ebea8bd4ae4b5d9f5766e1aa892fe66d78cae02375daa86fbe2c8f383b2d6e6d2bbc6df2e864958ed35ac8c47473155e9914a9d868f))))))
(br 164
(br 220
(pk 7 33 0x3d0589ed7e91c4504a6025fd9e23d2b56164cf1390edcee8b08ea3f9ef182ee65dd68bff3cbe33d76bf82d046c77d7cc517f7c909dccc56b33c6f11d2a24b2bb94c51ec37bb2b60da20d)
(br 147
(br 133
(pk 5 12 0xf4092afe556a5ff9c02ff02c1f3b2fe592fed5227bff34a6ad17c7373)
(br 121
(br 154
(pk 7 28 0x47843e1c8722ae495691da2e29dbdff0fe7f82cdb5ec1f6fbb6c190e72454584f0dae7aa2b22b2773a2d39e1315b7a0366975159f9870a110459f7eee619ceb98947ecff3c0daf2652c0d3fefef723)
(br 160
(pk 7 20 0x9f2babd8e775172be5cb6c345625dab15c10d4740f2187f4bc56827590d1d03c3fe563ecdc181b8e60fdc8730e7c0e32353e233defa21097e421a652d938876fb444c4ff492776ba142a1fcd5027df86531093abb9ce7af12a8b30c432742b3c1fd186d534b11fb9873e15d4c8fa2f46bfd78c53577b854b36d4b9dd6e6b9ff5a7d4b79)
(pk 9 26 0xef573d2157fd117b91827ae8b306da38ab8b63b57f79ffad3df44477f30657579c53dfa91c621d8ea575fc8eef5c6affa6570ce32e7d469f78c34b311e9e01dfd0a6ba490e7386a5863aee7075eeaf2bc94a7e556625a981322ae1f8687f2fa635cd773a9fa9ebd27acd294fd6ad7f7787f4f61a5d9e2991d3229fb8ff627a89b2cae6580d7fef15c2d862a0357e72537b9a43ed1f50370c7b5e59b4ab9f65edca787ad16ab7f8a7c7bee7bb691d164ca5fa94f6794fd2712cdb487690158ae7e7fe9e3db119f2ec70f77ebd87159167a534f8f6f5adcfbc59411390692d3e494d33cda1deafa9369e4390da55ec34bbb85ecf6ff9e59e234ec35161da94c596799a33ee60b0a64767fa8a6fbbe33d185467fb9f4de09ec4cf07fc3658b2bd9e5efa43dbb97e3db0ebc7ab3d5ed2c38afcf)))
(br 129
(pk 8 29 0x14a7d13b4ba7d6fe439c81a86f19a5ea3f21b2af1a312dce53256af59b6faa3c86b98be3f329ce3225b10355c8c8aeca90a7d565fedc2324b0d5baa899a522bb618842af1af61bc6d35fc8cf51f28b6186d7b1cd58378ca7e9a7ffe2aa1d950130e952e0aa1aef7cc1ab57f1ed4a25faa644f6598aec8cf3341451646049b8601d312fd47fae868bf0190ffa78a279148c95643a2cb216f4bad186f50d47dfc7d09c05ea0655724ff0d07fbfbd00b930cb38f23288bef5459c9142aec142d97f23c2a1a6d8b7f4f430c37eab4f54c231665a561f406ad65afe7693ea5dbe5379c24aeced18a7a47cfd0fdb62f98b1956d7957ccac56e62bfe4fba544b988e57cf12c06463d954e44e61b121a5ca2656fabd7622054dd7)
(br 113
(pk 9 27 0x35f40f89815ed34d38b1f997ff037dd0421a9fc266a63056ed77baf735c1a3f5facc0fa8f44d0352868fd96a601be8a6aa13430a61ad73de2d0ba4d245aa9ec0dad1a7ee82657f404f14776e7ac39fe3db07f25b988abf27d164ff3eb15de59e2afdc9c422d77b8665a3d0bf4ff2abd6194cca6a2f9e28f61ec34e494c7e6796cf55d217dcef559ee67eb81b34efbb1ec6e89a20d25ab4e335a5f202c3771d6c72180b8b49754a134d971de4d7a86f13bcab86c1ab5765d6992ceff90b0061618f5b313a3d9ed6cff21e33d449213fd1a285767bef1df9ebee8ad88fb3af2bd2c7a81b5d86820b0f9af0bc4d1bb1fbdc5126bdcd34d6f84fe8184b76d7047dd6eb38d26df97ed70366b3c5f35eb40f99e3d974d3bb354d6fa356e78a42b7f97e1ba20a2bf5bdf56e1f52ab426df21ed72cfd52c0d35fddca140d6fabcdb78dee43d159e83e67e18105)
(pk 8 29 0xdf29ea3f43f9c89532b77133ddeaf4b30cfd662fa5c657eb1c969f4bae6d759925c51c679da35967abcf1db2a3f21ce5ae82b9ead5fda7f26246bb0b7514784c06c65a69d3579ee1d7333cc48d95d3ee02beab74b7b83e43b89eaf486691334aab5c4b271f92576c306bcf0b1a69eb365a5d76d161bcf773d42ad75b90e55698ee68490d3e4ee55099456fa48f4b17daef7128f41a43ccaeccf688f955c30530dc32fcd28eef31151449cc3496b81bee5584b3228899eb1e8594554bdb3dc537e912ccee0a5282dfa40a6da08be224739153ebc894caf3d9611f968896cf5da89aeeeb981)))))
(pk 7 31 0x1a4359ec119f4b7f29669cb480a08c3f9e79f733cffb1760edeb52e605a44f7ffcf3cf67fc8d4b8f4cbfd0eff9d21b1657622cabc6b35b85806f92f8b9b58defb7780bcd7605b3d6ebfad10aef720ab5a882a67eb80b47147e9f59e28db94fd731496577298a3deec360da20d)))
(br 178
(br 116
(pk 0 0 0x0)
(br 121
(br 109
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 133
(pk 0 0 0x0)
(br 216
(pk 8 25 0xca3b9d13a9e6269d38ca9253f69ea2a824bfac4bdf1a74ecb5cd2e9a6f29f6e31fb3d32c235cf4cdad841f7dadc8f2e9f4d773e84acaaa19e7fe794e521758a9ef73d1fa5c2cb982df70c2fd9588acf97112754d0abaed61b7cc56ead14b2c592a9eab94f2488b5a68bbfe32964269f78ca0ac5b7a3d69f7304f2cf3f0cc30fccf4e297d9242aa7858cba7f73edf65ca704e5d7f7f067534b37e9e3f4be5605af68f5b816592aa15a6f5569b60310aceead5bebcbab9ea975cd4f61b3f48ce3ba5d9e4b05)
(br 46
(pk 6 21 0x25b4bd038e9fea42226bcf8976638a160adcc8559a7fe8a559f7e63e185fa3d2b2e7ac68061717f33e5cdbf71f5eab8f52e0a3d57f78ef6725a9e59)
(br 186
(pk 6 18 0x3794e7e7fcbddcff512daf07a9bbc23fac290a261b75f16c7028aa62af29b5554c4ee46532299f62846dbfb42bd3b287e8657cd29fcf1bf0cad42fb9a64f6593f7f)
(pk 9 33 0x31659718ae6c51e436f8c6fc95a1841d018675d571a6596519fe7cb92e7b0cecaa632a38caf502adde795f0ac670b5ceb4ad016cf9c652b62e72e4f370623babd7a3ddac74d328ba6dedf63bec2c19371bc05550191c538636f23594c488caef852300f0dced86fb97212390c0af1b9c05b9bcf017b5de7dafbf86257c377bebd52eb984d39e4bbcf3badcc362136391a11570b1bc63de79f7f12ecfb995ba66fa43715e8eb38ecae671a73caa622794cb9988aff4ee6579e6e5fd1cb8a70bee0aff7bde3618899406491ec6f7694c576de4723cb08c6fad9f14fce19ff4ed63ea1da6fea5b18cd0cf637325d94fbbe5505d3c338fb674e90f5cd2d59bcf538c6fcdc57168320310ac52af1e6d97195a5e37ac67a757fd0ae57977d54d24d244f72e82a7ca706e8f3ad5e654ea094caace29573692445f70d0abf97f463d4dd8e467169e3791ee78579bfaae69a0b09b4c52bf8497d11f7c0a9bd3addf61bf6fabfe237d5c52ad3cee298a66ecaef065a78b2777131714653714fe94faf77e397f85348dec77d81f3e054b)))))))
(br 147
(br 131
(pk 8 32 0xa416538a4a75576a4c1f71219954f2e81e9a0244cf3481489955e316da844ce2d9f35ba44e2abbb2c2d888184594bb836385be978c1851e776581ef907d5e029af40b932f6a6ed0162703c7eaf3b80bd479153452034bbe72b0b2671ec0f639e94dae9ac477679a5ce6538a4d05faae2ab2b568151c0f9dc77df5b90f0b6bec640bf58d6f6d521bb5c4623bcbae8ef04d38e6fb2abd5d76faf902d562b938451c23f6359a679b9be43cab49847fb6e02b9b9c1f14abc8aed0a69c0f4d0a814efe795e6d21e975690a4d3efb6ba3d4e22ed63813bd6515ebdaec756aa8f3fe74884d3f5ae22c72bbb589830257829754f2bd19bcfb696a949a3dae7733c9353ae6537f)
(br 151
(pk 8 32 0x8f51f55cf1c88e9289ff5cef192b34a8aed8ca17e51c1f233395fbe42b15654fb625cf24c78e4b26f08496696e5bd3b3cbb173fe4d595fa67498148a97469199e28d3dfc21544c7d4086719c0a5c4f7132a8bc662b9b54919494e295a7b7028dd34bfcbb9d5eb9fb92ea77abb847f936c1f53bdc4a655d81566e2972ac52161bc0b98a3dcd2a20322fabb4b7a7dc48627a156665369a925e347ae626dcd7e537db4d040af75389eec04f5679dc16cc5ad)
(br 111
(pk 9 38 0xa704c234e1f36febbe46748d41e53aacf5d31adcf07d34b72929eb44629975ccfaa7a5c2c0114805a7d69dc53e6bd3d7328a589302ad1efaae66afa0b1b829045bdf216b9cff16d6eed9275fd4762ac9e69a734ef9f2a77d6fd7af68f232698166a7f3560805dcf56a7d6505955e84fe21b7871a9ae7a5c01e857ded3329dc16f1aed73cff11f91fe7721e8f355bb7c2669c65c3becb8dba72acdc53126ef01eb8121ebd9192adbe0122e1d051e194a6db273ba6b482c529ff548f522bd2ebe52f0a315d9c7ebb41d32974d4a6970595453960820a459d028f5b8ed269fc9af9769256e8f1db7fe802ba4ad6e67af63b7d4782dbf0ac6fbe56fe2175da0a271da4c16db00e14cad2551b8ced73acca435db4caa1eca535f65cfa7ad6a992ea544426a749e58a65d65b1c1ab88d6ecb29ff52e857cae77f)
(pk 9 27 0x7d8f0a9183e03314732e9dce1ee38586f05a9d2c3d9f53ca625811323c254b6a1bca472378174f5a7d6787a6f1284cfb4eae1887f72465e397d214e55fef5ec06965c68c4a8aece11f5cd47b1e6f1ca32538b2571323ca4a72bb3c394714bbd96160b26daf6e46ecb1d9b41623fc8e69e252b910077e5f49dfd42887b7b1be3ccff51469c53fae0c4753bbeb53e07c091eda7abe54e4af181d38a031ee5edcf59a0fd444aca82f4c0b221be3b7c4f85d394e1b85f3b873e5a88e521bc0ba7ad1459e18a2cde133505a9d5cd309b9cee8f6df139a810df6fa5352e8623c72511a98e15f942a58fc1f7785b2d3e29313e423e9fd259bf48a36e7a814b88ecf5dfd87d3d3792c42bda7638a2a7ad1aade53858a39609e9df55c7d379199eadf9d2774baa8b9bd4fbf29f7d80cd492caa3c8dae2953dff28a3cde8521b1c43022578cedbd8a53e69899a88e31cb5e14527ab5128ed5e5d35d946f4e96cb29e368a5454e3b3d32dbe94b81e774dbf8d44e0acc5))))
(pk 8 34 0x156a89ed6b75ec4bf4fbe33bc2be5168d65508d7348cbfdbbcfd221749e7aa5d23972fe37e26934fd3b127e79119d0c856d157d513eea90d3a9a25028a285971afcfd2e23b03c6c6aef71218edbe055ba689ceeadbb007e4a3f6715dab5884ba8bebcc8de31131428ef4858fa0dfae903cfa04b727906cd8e5309971aa9dd5a35aeb5c1662cf0d6e5e311d43f58e2cb54a7d0a3b56a682cc69f98a4b1483cfeaec369778ca229697ab5f3cde655795d4ec1a3deec3))))
(br 147
(br 154
(br 173
(pk 9 33 0x3e7aab56edf7113fb4da9f023ef266719d2d7f4e60d753401a5a8807f6473dcc3079448e4b458a3f6e209ec3f75da4cce46ba28964195f8aedf5f91909e28f6e304a469fd34c88964d9a7aae678fda64f0aad81abf784614bf6da5d4457e49de354b2903e1533e4c57721ef7c36d2dbe43df6dc036d19557083daae45f4cf36fb98f860439aae4f5b975dc8b3df50a4ef4e1492d18ee8e1a3d61dfc295c61d326916fab0845660ba14db474cf9cf587269ecdfe2725ae55a6a3a33f4c857a3d935dc27dda89aedf33fd55c57290a70cff5fc8fa23c6cad0e6a7a6d42acd6ead688fc2972b9b9c841f5f91df4cf039ea28b5bb5cf74e917ac032534c5f6dab469e88f6771fbd0775da8e8b92eca4f75a8477cd6cf59d0a6f83a773d7d07c29d870cd135429a2ee7b355c07dfc7a23829634547ec4c12d2acdb53bd5d90488d5845db1a6a1d5dcfa8ddf3d6dc7267873c5d60fa2675715ca58e5d5691bed7f25f5631d2c23a1a6fd2feb47fa1dc57f09ea5239456e75afe9f297d5bef43d4a4f4eb4b5fce5348f161c52fb4fa1d5c6dffb5d99dd59bde78513521e22e152e87f7db5c86f3de3d15d89e473bbd48dbebf9cb1cce4bcc5)
(br 105
(pk 6 24 0x5d0d6fab532292384c99e54d05366bb25756139dd835684d35324393c8a3baa88fef72b91063daf12333afd7f7d8d5333ef7)
(br 188
(pk 7 22 0x394fadf069bbbf2d795e84c76d01944e59abb3505cb8de22cc54f8a5a601fe2225bd4a6e0328a7d16464bb381bee21dd926fa2271b306e881bdaba06a69099d1ef763b4de806d7f29e5ee2a5aae74f9aa685445a65d14fd8d7cf)
(br 155
(pk 7 26 0x9d2ead12afefb1484d8e3b8348cf5f78611e29fecdf5ce253690b7d5e1de18a42eb3d1e256a90b9cda41df137d823861a9a20abbe8371c6186a381a8f943baeda20d578b0f6c75393fbbabc4e8f7d36bd5cbee05fbde3664534d426e1dce3f23aec5216268f55c8ebbc33796609975a27a9aeac870e7c9751)
(pk 9 37 0x87ecdb6bb4d6ef54d339f6ee270365c4bb3dea8f3b24986442a0690d3bdf94f7294980d76ba1df0c2ceee712bed1e6dacc2a38792456d4ed7c548ed6e933501aec16275d7b8a50af5c74583559987da45ff13b1daa42720fb7ca5a661c17d7567b8ba47c16ae71fb1da659efbe89b940b99e4691770ee45cedf1fc586b86ce0a70dee5919f5a148684576f1f53d4e525e3dae39755a6822706b45d5b8bbbdcc322714bb5dd584db6ed3d5aaec16baf74dd5c77550d1619b64227228f3390f738fd5c16f439d0bd48d6ec76fb533afe7398a108ed34ae1a6f1ec037d49ae55de24539f1c3fbcf417d98e553541768f6f3d35dcf47d411beaece19eab7e06cd3b574213d75b7fec67b5efe36bbf280d26f3def860ff0c844ef530c34e5e7b7c92b7475d8f40d550a9ddaef52ebab46729757f68b4cdaf3de3019a89df6f5069b69342aece56f9abee5c8f165995de7bed16bb339bebc06aeb5dd58a53516451f998a26f3df6c75d99c132291df667977ba898626fd0d9f)))))
(br 129
(br 116
(pk 9 24 0x6d8962a2f8275353cd2a56aa494fa703bca699f59b7d34a794c075ff47d3f5703e2578d4ad503c47ec7a5763816972ea8dc2a3b4746d12a6acdff453557a2c2da31aa42afd27daeafcf925bfe6f4f29eaf016332a77fd8b88b7c2ae512a6acd3e37579ec4758b9bb7cd4054a01453131e7d16f4a5570f58ebd9b89c3fa2df64552f1062a7d38db1eebedd16ca87b57933a4fcae38d7f24d2bdfac5d6936abf4c4757933160e6c72eb8b4da4088b16e677c25fb34da55e3d975095efabda3cd66a9fa8a6372b88a3ddebf01a2b23498a5532bb95be9a96ffd3e4f3d534eb23739144f011ece2a28395e5c7dfcb0c4766462ff61a998e8a3fcbe9317e62a6ae7fe2b3e65cc7312ebbc8e8389ee22fac3bd526468aca5a702527c94fe8a696b8c1f1d51d76e971115f172a2df662459d6bcaf313bd2c5b7c929f6b32f94f839a4f71c7ce39cb5e55e1885bed4df53cfaa7e26a47d9a5d87261cd7b1cd34befab8ae21f868f72b2a4b21588ec8668c3374d6385bfb21c477a0f913494aa85fb97496eff36a9c03511489526b34b8068cfb86f1954454d30a6b8873a9fd2281ef5af41fcf)
(br 131
(pk 8 29 0x2c9abefe447c7632714da23eb84e764381f0556e427dd72b8efe4eb9aaaa51af565fb390c8a15d54db53b5255a5a6a456390faf14d5f2e9953c7da39ab5d4aa78b2c776a7c8723243cab22a9d1eeaf497404bb3ab22a7daef3d32d2ce22cb7780d26ed5391ca4f3d8e0321ea5219f2523b47a65a40429ead5ea7d6b9429460caac3d5e3afdeebfe854f86e14dcf4280fac21bd2853ff3abfb5d265b429ad054bd739c88b2d7e0790cf2a57289cf656f9e14f68ec2ea1c5d7afb023b574926af3ce5e36b80b1c5257d2756e5977157935e78ec058e9f11087465227fab3680bcb8804bb277d6b95b327dfb0a66b8d29358e3370443f294b89ccad5012acdafb728eae27b73d745cffb5ea64d2ca9ec57f)
(br 151
(pk 8 22 0x57b4825fa7d7dadd968d59bc75e1295afa970158a50a15626da7532bccf959c4b2298a7f52413fd47b2c5956a5dcab990a2df69a1964bf6bd66ca3536f6a02b4b855da75b554eaa55f8d3396f13c25af599cdd8aa4d18e9a4d94895ecc57d78c9a648d7e95ee6dd1a4ac2ad33e96ea7a4d357a18476ad27600c928ed0a8ff4596f99c521556b6cbb5793cf523f2698ed1e9a15115dabc06674615e6ff37f095ec26745)
(pk 9 29 0x11d26f4fabdf569f249890f233ea1cfa5919f5c79f18f6b451ed3edb8a6629f07c596556e43b2b56afcda474e18f5636d9d7b45be5aeb776a5d5c496a25a152646eaca79ae9646855eccadb24b2acb0a8ca7d155104adb6bb2c96ae978f0ce557571e7572651778a28e7256f3e9ecf553e35960246973d4d7e7ec3962f9214f296523299da63d54da7a486fb778da066993c652929e3df529fc5a67defd79ea65b34d349955eba2146da9fa89c86421b9eef99534652953d5f32bf7f8954f13975ce9a55b2c5f78dde2afafda6efa74b2dd2b29e44b9ee4af696599c3a2bfc7ae236dd833c7d595fae539d99ddef25394edbfa5c6af7153a325ca7a7ab4b21b6fba45272857125d959653d3c5d2c9b5f69a8711a9f1e39d7e856592e4ea6653ab14ae9ea592ddbf5e42cd9929e2cbc66d9e974451e72cb1563ca21d4f7291d6e8f65bab5f8152ff90bef4e980d4f478dc51c703dce996f9aadc52977157a6b28064ce5672309f857f52e29728dc8afb1159c4bb712d1a3c0f53cd575777f))))
(br 159
(br 133
(pk 2 2 0x576af9)
(br 121
(pk 9 38 0x37c6fb385bab57a9ec7394f955eb7d9b5e3239be1d8a65d539b5aab712b8a9e55096bc53992b96f67ea8386ae62ab3a94df1313cafeacd2160575d52a9e6fea9d05cd15dcb5fe829e963ef92b53a2ce2b444a4390c4f53cba55f717ece9aca069f58e036547b8735fdd4f7d91f4c6ab45b090e7acb48d1e22b77d32badfaf643d1eb56d5714eb5f529dbd6d6cda75ae81aa63d9f5546baecd618ee3f27639083b779938ae69961a75075290fd8a645837d6bc2ece93c5523eac532eb5f485d45065eb00ccea63db491dc4bfaf7d9eee39b535959e3929083d68f3c5c50a6a7aa9b9c467aafaa9463b8a4f3d44c37c3156682c14edcbf1fcdcf5ceb8710ff629dcf0ddde6405fd8fdc57e276514ccba601d3f299b55eb562db6113cca42b257a66e1bbbae95a2981fabe9abd6eba4695c4ec75f8ed55966e33f5685778b263abc375d652331f0dc87137f521c55fb6914d75e32ba695f071742c4f69868a589a43bfa2a48721eb333a0e793969a7d864330ca565149dc8c9c4f78dc537cf)
(pk 8 29 0xf83416d2bf5d8dc197cbe99e6d14ae3eabb05bab2ea8a6801f5d12670c8a63d29c53c90b47d4cf310584c8741c4e77d2bb34b518687756451d87f28aed1e0fbfe520128b450c1444f482c067146ebda6534fba24f176fba3a67a869d585b41c4fd7af06fa2625ffaadc168f18e95da69a8f57fe686849d14383fc0687eeac2d85ea8acce5221c1a3714fff866bd7aeab84e0dd45a609cb603a20b09c078629aeaba7d94133e5ee62522bbb8dd3e6d5781ff514f44e3ae46a7aa82933f0fec034a719fd593e976ccea62acca2bb6a99596a69af71650700f12aafe6d059dfcf)))
(br 133
(pk 5 30 0x15daa47152f52649738beb56278f6377db88edff76b7cd4eef553d5a67233125b1ccf39)
(br 119
(br 121
(br 152
(pk 7 17 0x273b9ae7e2faf65d4cb8d7b5463c43f8263939157f4588d7462df6718e58a6715e7d467addee5d258a6cf4a339dc7aae7bc66ead4cb152919efa2267d279aeca3b8968c47c76589e3f0b)
(br 131
(pk 6 20 0xd36e295f8c4470646bb92596df391059d97f4b9e6ed718d78ee83aa809e914f5643215f9c98f5e273b82b78eaa7155bde471ea30f6bfcf5fce1c7b3ac85be7a77228dcaaaf0d)
(pk 9 31 0x173d2d051647993978cda223f148cecabf231eb3265f1569b5ee89e7148741213b71c864cc5ae784b2c94996ca599ed8852fa7deff70ce96b78bacf38aa867fa914aa71830a117791be99e4b3391d7ef74aac713e99d5b2d6e8d5fbdc5276a333e918d78aa67f9e2e8691a673c8ddee230afb9ce72dbd6a8aae291ba26b97c7a759b85b435e689eef83fbdc8e7c62318d7bd28db3d130314afd72735f2a69822a835c71caf279743f19e339f9185b0d6de985ba162522bd9d4a36f4dc462237eed13cf14d35d14b455c696bbd0645f5695b6e3778ce4b7f3d042a2963b886f5ed1eac6b8f59d9e217e92f491d6e250fd7452ca19d9465bf238be8d0689edf6bb9deb6611c6da34ce2b65759bd1b589da5f1edf8c4f45485d1f5412b4a429651190ac436647a1ec6db9a3f4479d07fc71ea335cf5b76891a2f7de319e13bf3d6090ae44f1ebab5d119caffb473fa9388db75fb2a27bc65d33c8c3435f9e645d0ff6f6638b17b99fe788fa62911cd7d3756d2df79ecb0ac1edef59cca9f738dfeb45c51a6d7b9cbc62fafc65695515614af7bf9e0b52b0ab4c6529064550d5bcd115d8be9dd3fc52c18c4dc19cb53)))
(br 113
(pk 9 32 0x7b97e5933e19c51ec13cb2e798ee27b863f3b81d14e598ef7d757aa90c2ca70f46954a47b3d13c8a1596f0a5b646fb852a6d732e4d0aaf3baef44f7339a253a66909c5887116fc6ba2165a3a61fbd08c89ae7b4b0ddadf0f9dd04cf604ed3dd698ba8be26bf1ecee5bc3db2887ff8ca7bbe550bf6a6507ced5d12a64ee4496fa27f104e2c8dc19870b9596ed7413d78d7ebbad1bef50769b88ef166e77a0a151ac73bde94d3fb2af19742cb3807eaed73c22c467bd8dc39e253bf2b126474d5a4beacef0059d7183a3f3dedd0ad3f8a75a0cbd3b989250469d1cb19fe9a24abff53e9eac576e49302605d59b7a27adb9df16293b895f12a89576bf25ab4cea23ab04de3176dca46e1fe590f31f5ce70c132242c17169bd496bb0b0ee05d9c4f13b1caa82cb295dbe9c9455ef5b3)
(br 105
(pk 8 25 0x77b4d6e83bb48cba04a7ae7afe4977813f502d265313b9eb040253ee53efc65fa35eac192eca7ebbe8eaead07bf9958e6d2488b2aef3b9b66253d30a2ffce6ae25303d0cf53d69eaa29ff48523779943feb9eaff35c940f11f5673f142915d8ffbf13cd5c58e250f6b781e77fd2e9a50c8e09d3ccaaf02151afa5dc3e81d311232d5129454f713b8557f05c86df518febadbe80494295597f323de488efe5d2dc6df7afe94533b9566e1a2169e16b3)
(pk 9 35 0x487e1b7dea1eac63434a4195f9cb45f40eb3c79af031f553013ad7bd2bfaed3e4533defe7887938520e859bbcb2bc67f56d0a5bfae46b2a6adf04d8d3cd77abcf77003f5eacb6c3a4ce7a775d90ce4d3e7a98acaa8986130b0990d7a96f291b84cf5a672cb6b62fb5d26cada27abbd9614a330cbe7ab52289e9337f5c8609e8986532d9ebff41fd51a7f99c4e431d8ad8b6728275bfe27a4cb7b2dad9b5745d7a7aaa995955a2ca0103e53a63753fdc1642f56298346ed33d14d57cf38bab79e5567be94f06a89ae0ba348eb9e839757e46cb2e7bdd0efa5f964a2672159e329281355a78d767bbd7ef753f446232a99b90a3e83ebf49908fe554c96f7b91bcf53cab3dca46ea62797434147eb97b83e420996fcac52639e7bd838db32e894a1a53c1b7e7ba32e812e78cff45f1bb2a5cf0b5f9cbdde7b443727229ee1abdb1cf7556be1e9226199ccafcfb3))))
(br 99
(br 121
(pk 9 29 0x1ae4cbc8f21eb391f2a19e793b0f5a2bf21f585698ff056727aef97e5d239545b2de373a90a4aa6a987a85536268a303a69531badd344ab8d321a06e389e3d66499036ddbe2790c4e137ad354cf255b32eeaf3bd673899eb8e463d3b21165be82d15fc879918db933f60b218344f1ff115485665437d47e1b5adfadcf7251e8e9c8ed06fd90d199dbe7a9183588ca8183749ea83a956ed733a7c2669bfa09c664fb9a5dc7344030d318500c625900d9e4b76bc9be0d0ba781d12bbf2fd248fcf1e8d74627967a9a634894fce51ef7f54110fd627b8b1d32b34d53738db5577b2d5c6937264b22abd7dafeca4e81bf61bb168b7c8a6569429090d044f3d79e0eebd1290b8b546df39143fd11efd973e9e256721fdce9cf0df535dcefbf5855fbf6b9e4aed1f5b74d65a98c7abaf108ceca09fd6df6387f7df560781347322b9f98f3e33d338315788aa594d05afe2a8681b4f57bcfc3)
(pk 9 30 0x1bf62514c0d6386d1585058a2ba7ae3ad10dc074f36c7b7ff511dc73ed4cc7e72dd1d41d1c6fbd2ad8ca3acb1ddedeb5514cf20b1311e9907571a14db12a3beab753da6d109afe7e2590a110b6a919e4926dfacf853d62fab1c8e545b8742ad12324eb82653eacc71f61307dd5aab7c0663c13acca8eb2ca6bf4f91529155e5d1fe18b9f86c4215510db9862657f562794c4b9f6a217a957fddbe4b74c2286033132a759535023dc8b3f480245ff6fafdd5bb51fa2f744f1dbd6374c898eadb62510c097fa2afd23c71eaf850bb1302e1dce9957b4a5a3765adfdccb6a23c8626bb57b1ecce7bd851df01529a7ab2afe41b806cf4d7ebd868f9ead95b2dee6506abcf6e2014cb2c7b4fe0611734236cf7a566479a44c1a4a69decf7e214d961f0111728831557c958fd6ed35e00e957f562107c7e299ed7aa86da99a79e0857f25efbea55fbb595974dfeafe7d4e22a8aba55fbe5d01c3570f714ebc2679756c741f510f6534556ae1abd739e48d076390e431f84da282aa7ad3c2740be55f4dae0b7dcd01a3770e02424eaf5ccce43bedbe62eb75123165309e5075ec426780944549d5decc3f6f00e558cb7c2af4e4fb83e55afe2782fcf))
(pk 9 36 0x17fbe724b1eb196a9758eae64fbab445d71accbf4215d73de65341a6bf2e4a4cc48cf9679a4883f1e914f6ae5d35214d022e8088f5625fd8ab3e277dddc010d3e71ca4294cacc2c9934aac13dc265a6ae1daae620614d7dd1efb32be2555bb2cee494fef539908fd7e65c11e85acc4ca62b927714834d4cf4fe856491b91a3d96837f175a433c4dc5669a42048d32af2aa3d0a9fd179e32c4d95ab57f3392c1ac733c9226b3c962538ad1210699d1e2ecf8a6cc9f45699efa4aaaf79fca61856a9f28cf03794ef878e34d6f8e67d29f2a21cb86728293552489e46bfa95f2274caecd55e5109f10118667aed32c757a6b53bb5d077147f560a21a06e19f216bfe384d8329053b74fedf31237149b9d3573599b5e321e02af5fccebbc3f3cf3f44b333d8337d143160f7e9e60cec63f633d5467917ca09dce451392aacccf710d1b7e78d2ead4c091d1f7cbc4044c99493956e228d129c9241a1bb1297e45b79e161be58d29938a02b312a5a31a54744738ecc42adf70e9f69639091794e5a2d37c954f942a880bcf3bbd13a13a15bd3392795be46bf8d56990a68f6a6461ad10dfcf23fe596b301af35f547)))))))
(br 116
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 121
(br 133
(pk 0 0 0x0)
(br 102
(br 66
(pk 8 20 0xa752b0576b76b8aa9f368df1eff81699e9f1c47bd2731f5231e3d86a7838aad3f631e9ddf4aecf25509bcf19eccae1b60919f33cf97176db59396bafc08a716a0b4cd2ceff976aa32b8ab9acd0a8f1b8a8851ed999cb76dd3b5d7e97f52cc02c7997d89d05ea0b6ba3d2ca73c954ca85af2ccb7d279f8ce55e0ea3c2a379e7dcc96d76b23d4e235ac168f78a5dbba3589abde6b9a3)
(pk 9 28 0xbac7c15bd55eed1f89e550994c5d715f6614389bfe27639dd31e7f391878e13d32084c951b6ee61b5afcd30dd74de4cab3ea5529da594bb4b197cf0ddaea6f4f530cf1634e2bbc1dd6d8a5e799e135b9cbea3d4d0e29aabcd7313fbdc709e5598453af4652974717544fb6c254dde78a4ab4e5329d957e4bb311b5847b2a8acf6a981e135fb920e3be29de6b0769fa729aedb60782c5da3f0c1721699dd29905f57b1be9c16771ede79144f1dd46112ed33de8f469328daa09e979e79ed6775ea1c09a1ee61bb293f5e29fae5852b4e26a7194ceea6179e09fa954c15b2bff0a57afd15bbd732a84e5c3f27f3781d78cee3b89955a6d28d112e827073cd9c53ffd39e679e94ad7efb6b8c36d6b06f02fb799ac7ebf464f3c23f56637ab27dbf6bfa8e5338e12a227a8de776d887d3bcc536d00b5a307e69c307c4e99565f574f3b9bd57e05ebc8a6927a5cac8ffa73d25ba5a933c23aff3df48dc735e645796d4a7fcb97c57754c533d9a5320f90c76af2294cba9a554415d7abeb1da93d1314da58e7705a645d4e2bd5f54eca3bd99b86f63a641f5fbd4a6e742b5d6616a9d2e29579ae3c396dabdf63f60da4260b36a157ef1a3dae2935a5dcf))
(br 100
(pk 8 26 0xe7ef15b02553b807deccae3678074d6e4947856f0c6780b877e45add4c05721adeba0bbe9c2ac75f9251fbe3b9321f657763bcb853a5ccb49cadd5a25eb6ca32f98ee523bde766292aafda4fb86970b3ea6504055cfacaed3fb2a727729d76297fccaedb4daa8f3bd98870b816d2aa6f859fb7e1ed3a9906b4fbe602b48bb4385c52accb8f4bf6573265f5570d3acb5476275d4163995c45242bb3b8ae1613cb955ea9f2b2057f3f22da4110107e9cab00f7bd5fadd1e15249673f9bc534b95ebcd26fb4cb8a6c765195e7327d7a4bfac5bcbaeddcf3224b9485467faab24b31c0bccabdeaac97422ee3b94829a6d2fa297a88732973b9bc6c7aa5d4d5eef2aa9fcf)
(br 98
(pk 8 30 0x2b222ddab20a3f6f8540bdfab56ef182c44050c85a8d1b2bdb47705a08332e1dd9fde4b95e974e0100876f527ee333dd750aabe64a7d2c74b24976167d976d99556405faef4be1804a4d34c9bcc35508733cbad15b810d932bb139555e29565a21524b0c36bf6dbe85a975319eaf699055f863b05b1c521b13cbb976f8dee4ef14e5fcf79b2c372dc035aa67741cf4b75d2efbc7a290500898bffac7e7aff8dcbad3c72349e5643797d71ddaf950070cde0b5eaf3c6ba4dba0854cf77e93bc3a7161abdea82f3fe8ab010abcd966d211bd1e46e92b6dc71af7a89e7a29c70b22d77beb44325386fd34b6b)
(pk 9 37 0x1a4042df760b7d4f82296fa854590f7acfb3e0b9f4dd1f4e36ff39908acc5947956d705de339c34b91e374bb4b59866baf12efe566b45757e8986128100ae90a4e61e98042e05ef67745976c3e24fe8f21f53d67cfb4e7aa280afa16089f6ed1f338e4c9dcd72e3586f8f5e07c176893d9e08702268f79bfe7589d8e7a3b2ed071b8b3862d8cfaf7aaa976fafb45a7f36de317452771f8334e4379a5d866f19e0174e182e3b4cb3d0affa100decc3d323f895c028a2bef8f5c9598b5789e55267d4ca7712dea715833bb44173e01114cb867e3d61a983b8986ecaf541306a68b77ab2cf30f7cab2e016884c817a3b3682e2c8dc9913396f925e319e164513d16d319f860a9f2a94c779747996cc651ed9b0cc3ef164fbbe773904dbe02c39700a8d9929974aa653fc2ac3bb089ff997652ad01dfabb37df83d13164b36b3b83a0b817a7266ed5de36882f2c57cb9089e15249eb1d4e9978de63cdb7768d25cde293b91a441700df994a636a5a7d660bb705fdc746fd073d1173854ee6b678afef551bd96a75bf9e18719eee4532abd2e22a98ee4f568ba1622f9e3f4588adc6f1b)))))
(br 148
(br 131
(br 161
(br 170
(pk 8 24 0x13e04bf4dc369fd05be5b9648c4535ac621621d08d6da35a9bc619daeb994da95efe8b295f17d168d5f9d6f91751bdcf0b2e29de182bfa7a51ef4c2d6bf33c75cac6788df2d77f295778dd3a9fc19397d36abc5f768ffcc166d47a75db57a6908576deed90a6ded3e098dc7b73c88f6dc52c467cac721e9fdbb06d63d35964165ad18c57bf18a2674eab2f1bedfe9d2d24956b747b525cf9f0fca534d6ed621bdfac394fde23e7deb3586c2a6d24fd02e18cb6e786ca32be311b5ad19f4cf958c4ea359c86446b58cea75142964ed6ad946fe6f2dc1db96f9b9df7f60d73c396b466705)
(br 180
(pk 9 33 0x7f52a3de6fa7fe2e52fca82b008737fc5b2a942832312f86f657955bbb46b936f994cadc53aca5573c21e4e95f235a4bdbc95f1bd4ef30735b8be62ee8ea822ea62e26df2730f8afa35864933522ac565427959fe6e35c45ad925e78b62f86ccab77b7a1d9c6b04fe485cad6819470dc377db7d0467378c51cb62252fd0ddc51c5cac26037e108fc8fe86d0492516f91ad628a5d1c267da7d10d63796d5416f06134684e7871c7360db78ce53898fa87c5c8e8db9e79e09b1465fa089d3a7b3074158477d1162ca289b837ffa73cd177146decf09dcea54e9569a2b61fdac60ae3999d1a7148e37cac09862268cd773ec51a8defa0dfcfcac626b7da74eac515283da24edc78789e8bd188dc45befa6fe8ea4fa539eb39aec42d8aba9ad37fe46243955ac191aa8722a964c3ee56873178df2bf146b438ccacc42e0cb82b934afb5b07309889899ef93779)
(br 167
(pk 4 8 0x5f9e526bfa7313ab596d1)
(pk 9 26 0x1ffd5b9e3052dd446e02ab806b21f9daf61b6fbde4646b59b48e675397ec573822099c146c2381fb0ed51356bebdb7d6e6b7d99c14826e84ef1ded176a4e0514e82fb56adc3afcaf8b93bebc6ac8d704ce156bb9df642aa7d2dc27937d3139117016bb599de334e9ca76d11d0919bc6b64eb151dff816cbfe98d75a9d3efff0679e8725c6f7fd076d3ed39f2453e4209eddf744379b9eb29a2c188a7c6f3d05b7ceb21c6feb25c8fae3b4502bfd2ddad3ff6cbda12751d22a7d2be466537a14bdb10ad93a091d1b1db32a360a9d5689d048405379b7bbcc58baf62f6554ffd65bf7a2a9bac383ed4a5e698dbb596f4e984e1c14e1d0e758d7262ea571b65c0b6a23af4d67590ecaae6631619f7e360b8d487d48fb2d4b86de669c8fdda0dc849f1bbfed52498e95418a725f85bd0733446bbdc1c83cb89ad697b14d1d48d4cb5e4172712e42155bb4c524e216b02ef677be5441702bc66d53817f643d29da9afa4ab6bda9ca76297351d5a90f51f44595fcf2a521c084f9fd39cf2efb5fb870dab2edbfe7590ef8f1ab909e596df7c8fc8cce6202c853595afe6a43cdab159df2b9fd014a47a8e9729cfa2a035937cf46c727952b5c113))))
(br 153
(pk 9 31 0x2ec4ccf6a054ef3ceb5fdbef30fb42b5705e813fb5edbe6e7793a3ca602a5d18544bf9e2286412aaf6df3d5382cedae013675102df1d89ca4462945854aef3ca6362bbcd6ed741ceb711394caa8f5386c6ff43cfa702c4474b91a28025311464bf7fc9be41514fb8a3c83f732299f8f4cad3b7c57e7148a723b6ca233828991be405678f1bd3107317cf2f9338b7f615deaa8d56332150db5d074c6995d2647233d397ade7915ce9f14896a1de7a7dbe3733b519d454c29b71450853762b8d9d614f16562cafefafb2ed54de7995cef2dce75cf76c843e1b94c536f9e2dcf3f39fb4ab1cb68f1919d52b101a704ca57ecac7a67510a9ff5ecd5e68c7a595fc3623678e2a23b7d908be8d656ef7d2fe20f69b82cda677fc1f3bd4485eb678d5f55c9d6baf629059b66d0d9444573d0edf050a696b55cedf5870b58a146aa57ffb58303cce53888db468f7d6f832079becf73c671b29c5f510e545a7958a27202d48edf6fa37352c87e2f86df65116595948d6fe6f1ab7fe44eba15d88d59ceb41c0a46f933dae456f8b253dfda21baf)
(br 157
(br 126
(pk 6 21 0xae3f132aa5ca64734e6abd1cc923b7db7c7e97e29858ba0e41c4dae57a888acaa502b58af26bf)
(pk 9 36 0xc762cb76a4c31daa1dac8ebf16447c18b71bde68760caeaa3e514fc132a91026d414eb037c6bc07dda9a82d46f41d5eb9bc61b60caa4863b7ad3e6d82ebf02dfcd6d7f3cfad5798ed635aa8b20546026c6e7826475a0cafdc436cac5979e473adf332358bf639f8f334ae27416a568a811b9e2d95d0ef31258bb57e47c5cd3a531c450436e2137c94664089550a0cb2a2d24ab41d6bbcd0ac87b2b439d62fb06e25152a4caf4eaf5304518ada0edf38a854f87f4ae2759bc6b820cb2a31b3b9eb98be270d9aea230f983f957bb56ecac6bef65afd7f16ed63797f0794c5f51045e651b9e9fc2a0547adcd6ef7cb2d5d7435089ca1d6e5d8d87d162741089f89d0fdfc07b126e0c86bf0bfdfb51308c6d375b0de1b993aca729c21cfcde0f5f83e35050366f2bbcc1b05c186f62ba31c6f7ac86d6ceb0d8ada1d83450aae2d786f0fd5ac595b5b5f86cbb724b809d8d6bc3073aed80a2d7eb37987f13dcf415d0871b4653efa9804439c89d555fe7b38e3833bd0e539ade48ed2afca708f6f5abf671afb43f1bd1436cdecad74672c8ed63b580a7505953cee6bfbf91e05e9fc624dad8e5331271ac8e3635afe8df91165))
(br 129
(br 99
(pk 5 22 0x3bd4e9fc92bab7368dbe69ae959180b10a8b21b7d8ecd47ad6555fc0a45)
(br 155
(pk 8 29 0x5d63815cef4bf0a6dbc7a11530b66e7ebb1ea74afbd6ef5fa741d256f1a2d34116de4aca873c4fa61531dae275ba3d36b43cf4e9c922747cfec419522c54cec538fd8af6df02bbc2a6521ebb0279ebbcac7bc4b9edf1ea9b06ad02b1de7a880790dbe75b8b52ad4758e0baed9cb224b5cdaf19e3650177b2d7e2721e639763c5d5131cb2cac6df26b75718ea257319731cd52a37f)
(pk 9 29 0x1ba6a0e4207fef1c6b1ae6a98b2a72bb2c9ace85218ecc702bf13bbc35f0ff06537aa73bc762fcd5289d1d569157f00e397e72d507cab7db56708b5bb4cad5af1bccba7acacb044fd8314c2e2ebd69a390373d950efede36b93a9a53bc67eae1177df91e035a153bdac1173f0a9ae7f622fd9c6535116b658ed1f4c0bba60f6723afe3db06ed3ac6ee2455d8289f6a3102bf1aa98055d4597dbb6b36b8577c04d3f5bb69fc842cfd9253e4378d1e159d5b99c9f1b0dad6d75bb5b0a90d3f346b2e99f5f1a6d49c03ce69a7d1d4eb9d6e6de1b1399d345901639d87e3dc745009a6360a1746efe33dd8078a301f673b5ace2a702aa09c2217dadae9b887ebf4f89d9651117149b2b73bbcaa2f9147734e713b38ca272c8329f855f7a68613afd187b346d7f3afcf)))
(br 160
(pk 7 26 0x22f8b4c8e930235f3c8443a9bfe71c731cd7edda04dc40ab8afae69a19d6375f9c4b6821b82746d75e2138f9e44f235bcf6507260fcf68adc0fed4d6a8507cdabf33bc6437153bb682f43cf7a5363a0a5cdabf7d3cb8b5f3)
(br 117
(pk 8 25 0xd34d09d264fcc888cbf232fd05609f7bf8e1acfc0aedad1e475edff4cab57f7d1767cdb1b915dae2bf46699d9321704f445728b9ca2cabb408899e4eb58e6f6013b4b53f82c33c26066bcf4ceb15cdc3b08ef9ad75c48a0a1ad348699d31afecc7657d1db8a985d23b8ef1e99457eb733cae02670fdbf7f68994eb717daf07ed34717d7f5ecb7932314c8d960223d11657f3ad07af7995e5486e0ff3c22d799deb41359cf35321b94c9cdf4ca35688b830127404eb7fdc514c7e839146e8731c04ec9a026d6f899b0a69d6e25133d32ff91402d60a71f3cadd197)
(pk 9 33 0x5074eacd2d5de99390e758e71d166a94af3cca04038e759a66f2e10e055a4543c7ca4e5de791f2b20e77f9ed17d0b66e07a9cb144c87bd0083e32f9fc43cf27a55391bfe131beb6391a207cf38a439d6c7b0e1ae984dae96aec130b6cdc54fda6d047bdeb5391b1c6f6e1c5a66eef228fd39e96ab4d3d10a66f2e4ed7074f3ca9659d67941c276514dc5af09c2da954c0f099e9ab5d8ff615237ed8d179ecbe634c51539dd528112a13b29a2a6d6cdb2e63d787eed4e84cddf6227bbe14c0abc6efb6984e268459bd58a8390eff8a903c879aa9d7b229d6376f84c5309cbb1e68f5a2c4d835dbed35db216b6af152ed113d0507e22053690f25f5b2102fa2d9d6373557c115aa6a57790ea71feaf373acf2008dd4d4fc5070ade3976f485f60982a688a09d87ebb5d3c618913399e8ba56c225059f6f605db83ae722a74f180a8d82ed99efa040b3b26669956b18f32024e53b53cde32182dae8f53b931ce2d782c81656ad07e05b44526fdb289c35d71cdcdfaf0ad9d8cbff1c44efc329af101533885531ea6c75396c9ad304dbe04d6ffabc140253d19757)))))))
(br 174
(pk 4 7 0xd5fb65353e574a46e7a9f7d)
(br 151
(br 110
(pk 6 21 0x32a954dc453af5995e4e0da8a0e42775ccdc7623cc9c408a7f460c6ea6bf694c2759e72b34a1dde2c9a9557f)
(br 158
(pk 7 22 0x7e53a731014fd38a4cbaf5f95402a635cdb7428d7669d114d7dae5ccf176f60bc642fb1388a23bea5d9e5bb58d6478b1648fad1aeec8f12a5c171af4c5956c68f6e63d56c1c2c8874529b39f4d645963665966938f04fe6effaa75da0e09d4e6865b5cde235b926b4cd64435bdf5348a326367d659642735b8a0e7952bd436bfad32cf6fe6f)
(pk 9 27 0x1e809c433f7814388a7ce3f402e47a767ded311bb4d0476b896f3e771ede9bda275abc6564be892e5573c4d34b8d92eeb3ccb63469c2af3a51a237f4a7cb19e565acdcf30dbfe758ec5b33d9cd1bf1aad6678edf4a7971adae903f568d9a96f2dab089558ab32ad7b095a249bd83223dd8085a932ab5a148a2f7ea1b93bc6fb1dbeab2853567f112becf5bab48efc4723cb33d790976529ad6f5ab9eaf0a8958804d3ac9a7d5c4aaf4a73e9daeccf09e1b59a144e677d72153e929100d8dbecc1d4728b063b529b505e6cf7d569c59c5129f515a52c4296a433208925e37ada4ec95b2afb11ee70ab15ece2bb7d562b541591567d31d4446ea51b04f0ae959af6e76b148d6679718aa86b2dac53ad4a56bd275d973d5b34356b54e855dbd4987b1ff72b0c5ac9406e67d4863b2af137a98d42d7f)))
(br 155
(pk 8 30 0x47414b54d0b7d13cba577a8f75d3eca8a56ef189ca749be8dd3ec47be633ae88f348d4c595fc0fe167c14ee6f0f57426b79593d54e5c47bc928ae53129dcdaf18b39608ab23d4b3b85bebd451532ba5a97820980a8e9dcde05f23d452cad34fb0a3d9b57b029bc162c9a65d663770e3df35fdf2f59dc0754829cb46ed7065da4978cf54d57568948eac8678f4d05098899e825fd2deabd2e771b25feccad171)
(br 161
(br 99
(pk 8 28 0x8aa60a82a36b8c9662e048e497ba636a690b297e675727cf60d93c935f85af533a7c4e9a855334d54f3299564acf181a72dc7b73d88519f6bafe4732adc7b0abecd66d723d2fea7024ac7b5b86c94bf91ea61cd3afe42435edf6f4bf4669bc9a64f4d6a6f18c123ebccf23c1bdcde8bfbd21a4c44a22782989147a4e654c5cbec1b9a2ed3826aaaf329a858b995cdf96414d229f63f6bf26b95c04ca1b5b9ac4f12aff2ed1)
(pk 9 31 0x3cc0d91c0aa78f4f9ddada165da6f1afc1b4d5c60da1a9c852e8e8ea6517408b20d99efe4b91c975753dba7c73e679a2c7b29bd50ad3fa6a7d4e963502a059614ef00a592a884fe9895ce9d7a777d89d340596aa27e3c96f34bb5b7ac2a273b80956f195c0763f4daefb4d5f9ad884b3b4601fde6a6d7c8ee53ae74741da984e0adc6b9a35929ceaa09a69ecee35d13cd38474ed1050ec2a85bf904e75313cb97f968428995c857ea2790aa75aad776c8665cd1ae5c6deaa09a984575f6053e1bac8871448d4c4f0280974e4a43f3c99d0725b7c0a3daf697af1dcba8f572383aa72190924755c6798a89ed557975260ab3d3455bb8cf5110e04dddaa8eae69dc1c28e4ae4a0a670aeef2e2e8af2eaf6233c5da76522c96fb3b889944b9f6a2be5896aa161dc4c658f35f9))
(pk 7 41 0x529578f625dea0566157ac1f76d0a3f6fa6a3de31117c136790d1a09c98bb6b47bb6434def1d8040b0451973d72c1a91ef571a8a316771f90ca413d3d13cd74152ba9be8d622c4230253553cd9c2316c52a75f4efbac872ba7a36278de65))))))
(br 91
(pk 0 0 0x0)
(br 131
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 192
(pk 0 0 0x0)
(br 113
(pk 8 39 0x12e3f4d3b7815e66ad6ca7ced7dda7abafb499a605eaed843c95fa4cf1535db0dbef59b5659da0669bb6ab12ed557e80a8625bbe6289c095a6a2cb71798994caa9712e430ab4f314f5dae74e89d755a8b04ff4960346b2ca65556afdcef1b53315dd769af5820d73147edf21a2cee055d89df66dbd74c8904ec2104fbc452e2adaa751acb3ea9bb449a8a767f01e628fc4e8b1753bab5953925e90fb98ba636b7d133c52c732abd32ac8de0b)
(br 167
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 133
(br 127
(pk 7 31 0x6d16e1d73d0afb2eb94f9a90a89f524ee7ccb8fb7fd71c8751a0378c36f39656080cd53fbc69d53d2e27ab45167f305d507132e9de4cf5550d7ea3a7778d2e8c1b250f7e9ab3c44fac46782bcfd2e2bb)
(br 107
(pk 7 24 0x7d6a62b73ad4ae23b13cee06d7e2f98bbf4cefa55a7b0990e7a251ad75f602273ba5a0c92d59698fdc4a6278be07cd1aa887d3c7da2545e949ab27725dfc86ad7117c0f299544f82d7)
(pk 9 42 0x1355644fe8ab2a455ea80de3724e7bcfa8e5dd3de6827fbd45de9816b2ecbaafdae59c9a57dad8d5dc78c8492cadabf4da779ba2d3a46929f65cf2397701aff48ab055f7a89b4ff65b925dd980d4f4bae6c7fa376b9646b10486cd4f69459196b62ea77d15cd8ed7439a678c1531cef82f501899a926ba774ba9e79d2a2d71a7ea48fba6e2cb4681526caa2d593b9cdd9df7f7f349afd87fe89b52e37469a2075a25cfad6c5d4a7cea7ae3564ee82f569d1639e42b34d24bb444af1a6aedaedc36d05eba276378b981d08ed77b6f94c92250560a5d453acbd29a8d3edd9a3f6bf1b219718f57d725524a0b9de68564feb7028a80cc7773cc95453a9a3b670aa1b69bd13ce721536f95635bf90c6bd29a01771acab2e2a9bc0db5b7f3c413b957cf2acfa8e7134c9486fb2e9cddb1c6f6b9101adde9a5d8ff5ac8783a79e2a7da7805a30486fb3ee9064dabf3cfb72eeb5e6057ea5dc88a4d736b8def1a31c47172856a854863b211bd4fcf62711eb7b6bafc8e0c56f8baa399a8f69d4d218cee48cee1bcbadc45e7e95d851bf9c8117ffb4ff91e679fd424ad71a691b5b11c951ad74b)))
(pk 0 0 0x0)))))))))))))))))))
(br 133
(br 151
(br 164
(br 109
(pk 8 28 0x1191ccb9777b57246a93f42e36af5c4f2ff0972a31f8cfb6e35ad18f5b459dc7f8d4c64605bfa751676738a859fd3b8220b3dce150deaa3476ff30148c5d4177248e8b3ba6a0b5449f477a4e7711d8548a63531d6ef18f880c1716ca6127798c06f23ac1463825f1e9e4c946b891c2546e4973d246591dc9710a9299ff476713c90e3b2fc7c7d59ab2f34ba0a2c36d5ad8bee26d78dc96acbb970d407f52e8566337b546ada25fea497644fae43b9d1ac12cd9e018dfe31e5f2ff2ceb66c2fbe87b63024d80814eed3234877d02c116c3b6a3541d538b1b484a7d0ab2ad53b8132daae70dbbc24dad455637b73)
(br 107
(pk 8 28 0x4777854dd1b5df1f2ffe323355e85f6b6aa4251b3badc1508b7f21cdd3d70fc4e4fc82b8ba3a01d180c15ef00e474c52e1ff6b71c4091d2a48e3d3b3763e1f8eec286da86b7f5fa3f76598be1ddfbbdf2b76de230ed1d7a6eaed4fe88ff125bf78c1d2cc6c5d46b6ed50a8d5549f75b47445169dcbff7a159df1616dba77c68b321e1b4748e23f4ee83a0ba379217db6e33bd7f6309436c7efc8fbc68cee05114dbc9ded6d667cc147d6e79319dfcc727bcee6a037c504a68e5f45a357f5a7d015f6cc39e30e2f889b6455b96e6d59a76b4d536530b)
(br 93
(pk 7 21 0x2e5d59458fcee0581c2a9afb26eec558918ecc633b6b624dcc3bf1996bf7784814be00775a95c5eb9b70e17d7e46a635fb58a9a23a3acd80e052bab5b0780f151f91d72cafd1a912e7a4bb1b)
(br 161
(pk 4 7 0x5f9e461d172e7726c8a161b)
(pk 9 28 0x3e976466f4eb4c44073e97e1de5895eb54fa8cc658c5f08bca5da9f41661c631518df53b343b4d12eb6390936ee65ce2cbb771e6d6081537956d35f9ddb0a2c07ad3565d71afc3f9e5aa731cff668e797e1ce1cecfaf4dd0dbfa3b21ce804e33bfa294cb03fdb33eb96329cd2f04fa61c5d4853fdc571854548edc390dbe9d3742df605a8d1d85d69f58c3b55f0480ce43bd7dbeb3111a92a7e0a5c8645387fb4e612bee52d833a1b78752cd04b1dccfa27f977d0a88f382c76fb31dd86a5fc2a123b3741563b301fd3fd5a22dcc6b04875920ab2416df182452b2cbe7a55dd971912325db4bfbfcdd04d988cc7e31cbc6b99b537ec9b3a2ad35be3b52a98ab01894c672bf8bfa3b316d73c2a23e4996ff369c905fa5985f03b92974fbec8e35c6533d39cd45b3fc8fe876ab11c7aa1da4df9bc724978c6337a3eac80b6ae70eee339474c66e8c380fe96707ce6c1cbc6071daccd6e69f5f83e11de3164061285b994c9f388566da69abf3ac4f65973456f8f63e071dfd1f4f67745f6a9e79c42b8b2ee67901afca623c7c0397518759915ce46446d0e91f23ff6ec8fb18e3c95d9f9b0eb6ef79b2a77023186fad3ba357efab9a75a6828b1b)))))
(br 161
(pk 8 29 0x18b1b5adc6ebf3fc6bf1a14da559088e8e892ff1bb170b1b5e65cf19871731242cf337c3b2a6fcfbc646e42d1c61d8c8dd8ba184f2850ab9c54af6d6d95f302f523b6d7de3b1b6749b1676c6c0b22d30a6852e30e2a50c2b14b8d8c63e1d4a31a4af66777bcc494bfcafc3fb2a12489eb5a74c5cd63615fa0efe89b238ea185ce9d0ff2e3ecdf6ced84bf48d3e852ac8937da551a8d82a3b6ab39e5f6020a4b892d6ee07cb76acf)
(br 165
(pk 5 15 0x20b4c2a9d33c0b590c0244bbf933a5c92b982c6f)
(br 179
(br 159
(pk 8 26 0x3a8f2248db27636adb58e5736245ea908531b915ac75b18dfce7d6d0d5699d69bce68c59b5ad8cacc4f0c2316738ebe5586d0ab8ce2d637b7c1bb5a1598f25b6e81efb10d294ba627914cb53006dd13d7f055f836667d0df9e688ebfb3935f58cb7d0ad19f534245f19b1127ff7d18c3e19d290f311bd66df269b8167c3e7ea1256b30da4c37b1aaeec9a070258c62dd139b6ad42b43092b1286c1d0b0ffe5b1b522d9ce7d27e21bbace24f7d86f3e71530dec5da96f8168ebfa311c6f4a4741ebf06eb6febcca2e6d33a7c160a7fd149f632a537c2cccdf152d5b632abe1bd1cda5755cd6e52b8919ab667f5f734df2ac0f2fe161fdf630f04079b)
(br 160
(pk 9 31 0x627383089292878308768e356cb18d0bb5f7f473a39f5badb362fe6c84072ca2c03f36e45926fec2d2271198297639e4ff5a7d027df306e9dfd0fed57108ebb9b6301d1f1516236e5d874bbca893de4745f157263779c8e3d065e6bb5f8cfe9f536b8c1749a4936420715972fb5b9109336db699bc491ffbf6585f05bc95ffd11db4e7e256608c68cf3361cf3e9646d050debb6541701afeb4ed028b127bde7667d12576b9cd9f7e59c9b34c4771596d536b95b959bb11cf40a79270179b595a37dfe9341d8cce468fbe8d8475573617c073743b277fdf68ef30e78c38fc471b77a2cad6b67803b900e73f232eee4c49839f518ba88f5a8b26cfae6e67c86442e2e72181e330fe8b6adf88c6eaffedbb2a5b9366efd6d18c6e98feb3c5c6e5eb21658de8b46afccb933c80c176548cd98faddf32ec7ffdef354660a1133c4c5027d1b19fa63d197f4e7ad33c66dd7b7b4c4727354855916cf4a62a3630fc6c63796b00e67b3929362ee6cda33559bafb5b866c43f98c360e99daa2533ddef30b0d7f46b7dbb42956dfd1)
(pk 9 30 0xdae6424590a99c8e40630e65a38e536f9477eb45951156885ac9eec931b0fc9e1278e33709f56d1f2398ab4e2c6cf1bf76854747ef9112386cc624216b23c59c44fed87a5b532cde5ba33c631f8157e674f99ff595f306336cb5cd7e1279299b8764f1fab40ff7a2ce48467f998d9582128c45dbcd0ae663f516d50d5dbab416adc15ba52a981dca86c174f858240e14add5da399e5333b4ce7372082db749da647f44276319b5a6904b76eb56c3b3f1ad8d07654c43376d048c4a0568adc56de6e4a56adcd42ae31baa7f53e03a48fbab627298be936555a83b9cc46642038109b8e8ed4af36a8b704cf0daedce532117c168fadc4f139e5be63ed1ce84cf1876aa2d6619beae6360f3e8377798c9447714d7c7f9b9985a79124421566f7633fab991f2c30e21bb249ac9edd0ee688e65cda1576ef05c3b12bf3c919f5898d3488a73e2483c3fed37c6cce039bc4d84fd33eb2107c1b548d7a28e5bdde239d9e90e7945)))
(pk 9 32 0x1ac040945577cff51637bb6d6c5cfba918729b74fa637fc0f5ed4afb2ac929f22ac8aa0a9727d2b0d6aabfa327e341fb5b1729bfe30e152adbe07af6374de0501d3efb231393c3758c2cddeddbb03c6f5f9198fd18c89762a7a53566684fb703e9f1b058c697670aa9a6e9eb8877db4b4a2e02c6b8caea6d0282c13812a996022da94f46646278f607e5d8b9b7bb63be702fd3e98700aac539f01e6c1bd3ec613e3d94dc45f76cc65cbb6d0950b6147dbe5daabec058d3b36248596e764b9f86c0a03ea8239ff1d714e79b595977dab2df0147c847eed92ec42a095ce8d1879b6e92fde223b4d0580e8609b76fd6456ea7a9cf3acda33632bda3edf7d90ab222028e6eb18fc43bb3542c97faa502f993a1b5644f45bcce498ba3edd5289e436a86d1603ab27e01bfa7df6cf0cf0b4d642f305d1a7155315ecc6051f3743f278dca6aca5c31b3f54360b24c10be255698ae6d5d3)))))
(br 126
(br 147
(pk 8 34 0x2e8bb5d575b90c8effaf6df26c4e434686f765d91738cd26187ef5b83a2bae80861dcf4adf5fda8439b9701e0fcd13655924152fe3154ba8fb90061f1aebfe9d13d6ebf91d7b6f90d2ea23578c92bb4d122ea326e9e0ba03fa0afbd68b5ab57152bda9e984ede1fdff218ec8f4c576badc763b69e5d6c2a51dcdaf66a359a97f509d21a0a6dbea204bb6ace176ed267fadd4f4b9aa3e4647777d9aa5d1ab75f99de310f9d8ca95753ae4a3ebfb5c8ef57fcf48dc6158a8e8e55534f5a78ba2a352227b7da6776d)
(br 115
(br 179
(pk 9 27 0x1c99da4eeb8fcd6e0227096f6856434fe6d0db2a4ac934707475358fa42bad36551f3184a4a8d65f239557e02db8d61b3901addba374496e77b581e630123a9525612acb4f2c17d9eb472b72a9374ab7984a3e6dbb8d6b73b9ba75bb1f5a4e2d72eabe1b655aa4ac052bebd8e4956e9fc6342beb68c6863abfc8fadce2bb53cdd69895057f066d72ea53690c06854749afce705094913a9fd9c84050afa1b13fa80abf2399d2c7a3d02f1014f5ba4eaa9247a86564abe308751ea18fe02c7571959632dcdd566ecfabb55231aecda1d0322395942ab30e79beae9eb3e3690e918c632f96f4e80f21138157f26fb2e1752b4bfb31876adcb895b1844e42856338b406394be704b2d3ae216ae35d80dae6c0304a24034b55832f53eb5a7f32bdebd93b7636d98ab4ff262de8b975f83a0dc26536fcbb56de64be757)
(pk 8 32 0x3c685aa477393a4a5547ca6048adf3bc571aaab6fe328495b61d22789302a52294a8e915e84a54b9ca574b7452b39dd85d43c38f4d6c64e814f62d6e1b1e3827e0169ed822a12998dbeed13c7eedb2a046b5d27175c69e31d642529ed60ae92561b42b2e89c3fb9cc7ea0280bd5dc1fc79a1d2676fab27710b4cda7f73925773e3eaec051d1985a26a5256279c90fd5c8e3a83657d2ad34e5b590674f5a799726773eb392497a609478c0a1055bb485a73b39374f4faedbe6369a197645fab900c5d6b1c51d8d718bb7639bf0ea242d1ad36caacd56771bf76ce9d97))
(pk 9 39 0xefc9413315fef23213f1b64e2eaad6b5987fc3838795c96184f1914fe01ca8af1609d64fada351bbb6b8d6bfb5cda8b2ec952c01ab84a2d73b876b806db6484b258d1cedb93074b36b635bb3b7de927785a4f81c28d6022a1741b6a02edab23f78dad26d74d11459d86b02e4861a9e36b43a46b26d5c5f0bbe7ef32cab1ba5d39ef655aafe2edacba062ba1daff42d5d99d596245d95fea6d246b2be01449757db5b108bf5a24e6c856aeb8c4ecab5e2c2e8b4ef6bd256bbdaddf9de4292ad272d6dc956b2d7eff84a77c60dce5aae3199545d55afb45b5da5956b6f1a334d0c372e0fa420e8baab54abf0fab2728b0fed45f6ba4eec2ab142725bb60442866d1ac9f0994eed7e126d230dcb84607c613829f4eda51c0b55c054f23a14761b5f8aed496d74da6bb56fea3d5ad66bf4e8f1b4ab94d719572e9b1170125bb6081f25d16aeb9c61fcdb7db873921b5d26460525bb8d62bb5f30d68e2cbcc585952565d6b8eaa54e41ff369689f963321cc92e9eabb5752ad2f3fa136d7ec98efad2d883998901d6b467df186ceec61f52ed53663bb2aa348c4a4d829dde31dbd42ad2b77788bcc0492824b67)))
(br 101
(br 127
(br 99
(pk 9 28 0x414109b8bec67aa3703c55e3a5a631edeb9c54bd5daed82d63aa98909c3347db10cd7fab2e5fa0b3c9762e3d05a765757699f05ceed9089d83eabf1b98818f44f0481ddb4b99eed7fd8e0a0197607a781323a720a4771deb731d91d429f41c8a97214c649368be428b58e21e76c748751e99b925d24fecfb039ea8d7e217b60a7081608072dc7f971ba3b622135f8206199e90b2ddaaa5d89054f6cc7974af989558c4ba0f09bab7318ecb9b138c2aa029c207bb04d3c84473fc5fc78ab618f05c8bebf0b4ab18725d88ec3b43a46e0eee3715f8cc820a41972a86e7541c3de38e416211706a7c292e4bdcc77a455b5476f32589c0684371d98e0ae1124b91b84aac631dddcf21405d50140ee2971bb8e0159b6764bb1908dd62139bb761d4bfb75733d745c0a07db872dd4b32dc916d546eb869fb0971973057152afd764127319c39683914ba5ce5d3495f6e92e5d8295534ddc726973553758884bae1235cd3f9920cbb697b743b5)
(br 95
(pk 5 12 0xcb7ae22f8ea39248a91876ebec84e13ec0e631ec1d6d1da6bc6bf)
(br 94
(pk 8 32 0x1c5070ab92319afc856e2a5353f814cf7a9058e1fda902854cf7da5ae74f887eac5d3f8a945bb69a4262f46e89914a71d1ef0b5246a540ab8c4c51c6744e055c696fb17d7e188498d8f1d17e084e8dd8c24271374c73f8970a2fe97f8788e9d675b712c976342fb78e12db540a856c61217e1fea3fc6ea098afdce5b51e9c2d51f29afd071ea298a2ddb4d216389e7e1f2e15031beb98546adc75960afa15a9570e6dd520c5becbfa48f673056748ae4850ba460d5662761c80c47ee37ab7e11983e70e3a2d352ee70abecc40e0c7a44f317fca2d565a75ce4524bedc5db72b713f69c4856e8dd72d34f)
(pk 8 27 0x1abc2e24fe7172d558af59704ffe5d139dcc8a624ae3ae45f015873c3df1289e3c7249abdbdf2e68ef693bf64ba13b6ae1ece1f578dae6242573752c04f0afe3505d5639c31d2ba9c2e1d0dae2a5ce6207073c785e3087c371b4bd354a76e5b8a9f74f0dd09b9de36bcbb18358243374f492ed2fdaa7fe91560e4bb11ab4a950283ad7dea279bafb6fe390c3cee4b8d0a56afec73754a9fd1a4509e15f973054b2169e6931e0ae8c76fb85c94dce839d6456b9ba09cfec65cc4f973d2cb7d8bebf4bbb60dc64bcfe5d229a58a9f398d5044b55a118f04e14bb1d3b7341c8a259877d90927c639dc8977235c7857fc63ed18f56cf4064b82baea392790a9e9cfb632dbae1b72ddea77e627))))
(br 147
(pk 8 37 0xda00d1c68616c2f48fd4098af40fd71846d7ab9f5442819f1eab90c7b8c904c3a346d67a7f0099eb34fe436aa958e54ce8178443ed139da846e0261675c4fa0a7906d9d2afaafe8e610b6810fe270da42aae10fe573cfac6d76f82708956f3f97188ef0afc4e1fe14f2570613d73e528dabfce90e9fd8442270170cb46d678828e386e60ae713adcf29f0fe574331d3e92d40960bdf18ed8243b12088f1f13a4dae334f8dddaf19093c6a7676bc69f3d52b5dff2189cc5ea375d274264221aefd8133c807ea052aae321a7d3fbb6c7458ec923313df6277a5d385a8aa844eaaf68dcc4de3b57401596272efde17a2de5593174dc07d74ea459098b614683e024547d3a531391cbe70e5d5711f025731d7bb4d1e54a471dbc6bb1390d34bb4f1d6c797)
(br 115
(br 159
(pk 8 24 0x3eb58e4c62e9f2f2536f8c6b370b7f8aedacbf16f39770ac6eead9160610af7cc7cff639825d98d0cfa45b5992824e1c616bd296b56d662770aacc77d5ce7431dd95263efb1ca6abe279b68e8cdba82199aeccb3fa5658c85b1850ac852762d593390d71dccfa727ad8c63b9e72cee6c57cb3acb630afd5d48e98edcfa474857371840610f81eab3ef3973d1ce2d6035dead94a392ea413fdb6435cc0a03093ec2afcce792709e373fe372d9d6532ea95bee79f066c631bca148e93158cb1d16423ceade96a177ce5f01924dab9acd8afa2d7e062b557)
(br 183
(pk 8 25 0x3742f974a7c4f2157696eaa3745a9e25ab88e862b8e798ff61e84eaa01f52efd4fb613ee3a2c0264a38540c3d13b2d54276e8480a0b18dd335f89ee2356a79755971858e02b4f8942ae7fab8c86f59fc19b759602371ec2a7f9b4aac72b36ead09076ec6a3715de8bbda9f0a8288efd0db6ed5e69f15e7f7ab9f4809818f5a4dd6a151edd814f5c7fa2d1ba6a376f95d5af955e6bf8dd0280aac026bea53d7457d27e1e2ae729fc3a2c7a6a355d4593ab40964feb2c25c3bcd8dac15608d5ba29b1b1caea6b558f7aea250ea2d31de571926ae154f84fce4e95c6e9ff501574fb4fb3)
(pk 9 32 0x10f5f63a9e026ebd4aea67b9db0a7c03385cab2fa7d6a3840af522e9fdc397516357085fc77ab69adf559d7c4b67b618245ab28ab359a2debe176955073ac755cdc46e6b2bab4a63d3848e7ad406bf56967e6799872fd5ccf827ad0c097de1c722d732792be857be41332e65518756810b9b6b2d5a2bd980c11170b5e659c9b9cacef8d67f2180c35b55a9c40bd41afaa3e43831641791a90d1c642cfe128ab9dcb744295dda2a5c5ce67b2b2567f95566f5255fc559aae1474f243412bb501b699d7e962fe3e9338faae6b37da78b32cfeb55ccc79cdc391f16b2455f8e2db4fed87d7abd5cf854f1596bf6df35cfce9f5afdb89ffa95f3eb9bb38486c651f028c3974c6132ecf48a7d250bf5ab31f5ba04fb8e7d052ec3a2b376d6375c20559ae90a433cab230e058259ae6b76afab51cf6df64e0560bee9)))
(br 161
(pk 7 29 0x91bfe1e9336a7d098afb1318c7d571cb8bf97030a682fb13dc33bc3bb4b98adbcf7c2a3b3dfa43073c4bcebfe494155f62b99ab7be7abd2fdab866a57c1acbfd2e9cec615277b6033c8edb09ce8486ed6f876f71c4bae7f49592eab41c2b68a5cc94fbe64925f876fbb42bcb819e9f5b52bec709c63131b917556803043aae5da9ea9ed7c2bf4f23b76bc76e358b)
(br 152
(pk 4 11 0x356e974d6ff94d3984c0f1af844e37)
(br 154
(pk 6 29 0x16ee72ad8edd1bae25753745975aac5338cc5cece08d4a91ec8a3755c55a1806bb1ec664513cab494f81e21f8ccf0e7eaed55daf57fcf47602e1)
(pk 9 35 0x42dd6bcef189e1af88392fbdbca6a55cf5a8ec65bc98930ab2f8d6fec6c5cc4def21d73e9cc4e9d29b54cc6b7e0269f29b19bd74256c4ba8d6fa75c3ae39d8e30ec5c7b6b8e7908de0e5ab1d9ae324addb4b357e707d075656e75a945b13d7363a694ce2976248a07afe03d7337275cfaa32dba13c2430aecb791535c2871aad47b22bb6575429521adbbfebb22b1ee30872d5de37a9c42ed8bfd077142b744f7fdc21319bc60785f4210efa2821e701b74d55ce7f563aea7ccb1990867732bbc6270ce77ecdf70df88ea75db6a5d012d60bb6b8d7f41d8e754fadc847b7a8a973bc68ccb39daed57c84afe738cfc3ee6b72acb72b91f8a6e9cb5414746b499c9677612f1b5ce74d745de32cd5d4e79f6eac716cd6c4be6a9aac578d1966c7175e646b9a5ac56fea3c6152459f7a8fe66711cc1df6d716c8a334ff6c6b3db1fd27455b5cdaf54b1d89c6eaeab295f17556936fc35c124afc86270273575ae4b62f30d7c3e33eacde311dba6763274d69abf26a3a0ead45bcc8ae713826829689d8ec7db0c7e9c2076e3585a034e9f785f6f39f678419dfad712a7c86f3155ac4ef50c60a581)))))))
(br 96
(br 127
(pk 8 39 0xbf56be4ee03358222f537ddd16edb5275904b677c7c7a8a9a428eb1c7b014dca69685582b85ba83a5c05331dd8b2d7eae462ade6761aaae0a47da3779c2586c45abecda477d33afd048c9e02b93e95cc40a253a8ee577088ee48e9e24bbc66cb7391cdab72333be9c8a8f48c4e1d58e278f62f915be7ad55648414ee374ccdbd9602aba68e147f2374ecce62bfbb0b6f35646af37d59dd854133b3d589c255873c6e77823b9d4dd1dd5a663b89dce25235db1e0e23cb87796799eabb1865465515dc1455f9bd55ce497f90d9e69712a0b2c0a42030aa386acba0888d90bc6f3256e4b2c0a8e80db43df9055cfd3cd19e69f392ad8e9)
(br 185
(pk 4 12 0x2b4da5e64ad76379aaad6b33addf66263)
(br 147
(pk 6 22 0xc0c108692d45793125b46f239c31a24e562ba5624a30159c8d15384eff235f504a9d49bd608557b5ba7f78dc988069ee70757697)
(br 102
(pk 4 7 0x39e7f576b80b2c8cf54f)
(br 77
(pk 4 11 0x2ba30104eedac8e6d2480de31bc8677)
(br 115
(br 161
(pk 7 19 0xda35909290de306c87eadca792b5bafdf3e603339dc06487cdce8502bd56e9301bc904f2932178e2c2509b59ea5a05f1bd5c278e5d7b04ad73f8abd500d0d959db79a563d43cd4eeae7c91cab01a3a355749)
(br 176
(pk 6 18 0x3cda8eae7332b997de357925f1c33df1ac9d5905b6a57e13cfd5da2b8d5e426d7ddc3ba4da95d597a21a5c4f04c73749581)
(br 166
(pk 8 27 0x1eab463c125be355f219a603ca90f59ce811ec58f52d9592b4feae0e9c82fb2c0bcc1cd628b6335690eec575dc99049678c0c4eb736bd4e5e4faf32bfc8afdb2ecae016ba7879e176c4e7b6ac824157df008148ed5358ded6c36277abb9e657491773a8b6a90b2a4addb074c921acd04bbf9798778ab05fa2ea5372487bcd5a8b59928fc86ae2baeddccabcadc129e5959dcd6039d1983e4adeae75cc8e32ba584b6ec9479f9271c83fbd7ecfe21896ab23b2c6f491bed636d4028aff24293bb0fb76d5acf1a19dc6abb3cbd48ad6de3f397)
(pk 8 30 0x3c9e65592b19b1c95aa7f13bc6022b9e3017791c13f31ed629b6745b3871d1d0e179578f800c955cd649134fe6d47c5bed1adf9bb4efea1dfb4cc55d6424abcb879e1531ac1352f091c9e248d4ab13d5ceb04570e8c7faf9bb10ce16a83a3e054fb1dc9238089dda33e710efb6fbd6760a94eb16d3ec651f19b52b144f13b9c0501d55651d2294d2e0eaecf5a7a13cca565a5d5f4c2ac0b0438556df3934a5382ae2bc9896e457f91c307d47995f848a1b4f89cd7aaac8aeee2b91c0a7749156433bb4c0526f23c6d35727807ce0e86df0ddbd3edeeb1c578e6a52289e7a2bbb9195fc3f83abb2ba89ca68ea9ef1ab29f6fa5dced337))))
(pk 8 30 0x415715296fd0191b9c6f0d924f96a79458d5b7d16d26720c91de6dd58c390ea63bb6af512b6bf976da619d98c7046bbe031548cab6d6d7ec7fa5db1b5d66d2d35739da4c68d3c83a4acab2369f8c2bfd49970455735cb8deee15f4b2c89a469bf77bcdae7759ab91d5a46797a096096f29ab5a923bbd8e4576c4e4ac1d7a9a9dc6f79811aac6213791a9e027a9a8662e574b2ecbb65bbf4c5b294af5a473bad6d2d2ac8791d6ed736a34454e3392192df34bc277aede8afc93e9c8cc8e03850d693bb0534caef22e6afa4bb569c9772e476976c0a6d35f992e01aefe9ea9e921ac793de153df677a19240adfbb429cb4f8c7904ccd8cf910fa705ba18e0aad6ab36b664bc6477a925c95f9e80b4a0a9e224b67)))))))
(br 147
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 102
(pk 6 25 0x27053e1cf46bb6d359b9c925d8ef6efd69a7f3683abd9188adc4705596b76936b82e2c264a147519ab57e468b7da09e51a4ac1d21cb9f69e5d811bcd615)
(br 161
(pk 9 33 0x12eb76a89479f1be5ac065bae9f2b721bd2ddb4f1e3b846bef5f82c8dae16a75950a22a4936adde304ff38c516a35cd3d65c1563067734d4eafc0a24cbc982a9302afc8d9558ad536f745cab3d5274a9af41535213b3e61423945adb5d7eefd34b926e3104577c5585826c70291b4fcc51e1c4903fa79bc6caa341d6ba1492d54ebb84afa4a35acf57d5c682ef030bf16d76b623a1bcde33ec99db630d6fd441d9abcc06d6d7198feaac2fbb86bf42c6b1286de36ba4df5e76ecf1a86ca2f306e5d9c2e6c732a4a77cb9b7e925db6c3f20556a2ceed778cf18dae3018759346afc6bb73c8d77b70dcd8eef7baa56c2031277c16ffbb46b9f02da89325d50eada63f0e33dc64982ddcb8d0d7e339dcabb70d7db4170fa68502c5ce0bbf9276e7dc3ae79a88ba0e455b9b571fd23a65b5708b64ad4e363a2d71971f246b3aafc06df42cb86382675f8bee12f7eab706cce9f70a15a9ce86f20598ee182f33cbbcd62f8376e41fa77196796a5ffebd54ae762e8b1d57edf9742fca8835bce5da6d75bb6146fc90cf2b8d167733bc61b46e4475b86c868e9e571bc6053591)
(pk 8 32 0x5d873cf39d5ccf30c9770acf28fb546b2c5f2ee5c97319bc6beaac80b9d4baad6635ed8a3a62e8de0b31866fb057d3aed9742d0fe9702de6a2b317d731bd96d7e8bb5125a9ed30740a37bb85c67cb523accee49f313a5997f52d699f65c752e9e609f20b153eeb976710fbec15f0feb32e704ab2ee3edf219ddeaedb5c514b31ae31443a8567c8ab5b3ca340977e30d415c385576c7e2b5b933edb81653c3a8a297ad2eb2cf2d51a8fdd854ab599f3a64bdbbd47feb88fdb1281505e31b2746a1e64df4754bce98c2ae776da69fce28e117f1ae3513cedd1ad61b4f2254fe9351275ade30a86d6e35cba340c0a92dde037131bc7f43502a3855ae2fa4c046f65dd91)))))))))
(br 147
(br 129
(br 151
(br 158
(br 99
(pk 9 27 0x533aead44a944bcf24b49c45c76bd8d44ec54e5f86d78a63706e937c4e6d115fc1f76a97e48431d212e2c3353309cd6ec2f43844e1d0f9a47d340daf01b5e958db8f78c3f88ae2d4762170fa46da18cfec724df43d2be7157df2620d5d9fbd69a42532af849a31556587b5eee87f36f32485d58c49c32589eca20d768496a9bc2714509c67a4c5cf5a43f97f95b85ca72335324dc4a71d34c7db869490ce9d4c54b846953af14c356696e98c3e4a3d0752b4b4dc2649fe2554a9c7bc190dbe22c986532ad5e9a1b7e7229afccc8f7923dd58a65fe1bdcb11cab3fc0f475e33c9cb49ebf8acbf939227691d9e8cdf37f1c271531bbab22f2427a53c8cf2b23c48a93413c7da9379ce7431379cccf5b9f4a948fb8a0e7f81e559b6b37c9e94c3f9bbb43b4511f0d315f6a64acc710d6d8946a0ee903794464666a6d9b526bc7bad4c39a53e19b)
(br 115
(pk 5 16 0xff4efdf63356acdbee1de35bd7bab210685486e769)
(br 164
(pk 6 12 0x5ccf2d33f26cf28425e25ccf27647c879c9ab994cabaf1abd112596acd3ae71da2c1a3db8c7e2b38a2b5fd6e7f8f6a53df9)
(br 110
(pk 5 10 0x26b88ed54d492844e69ed08e98d536e28daf)
(pk 9 30 0xab13afef5a9476c33ab7a47cd5ce7976d4a7a3de1cb7cd0950322934cc7391c9ce77dd79e64c0f8f27b34ad934b3757a91db8a7388c53776a94e7ab11ebce3ff22e32738a6e3260f39fdd269258e315b6ea0795e9aaa7b04eaa6c35e715ee8f6d52b44a95db7309c498fa1c58bd590783f127235e90e6bd58d54d62bc7354a12a6cb641c4fad91fed3ab078aa13b0c1fe2dd5158b61fe4c65536aa370654aed3903de3790b56f6fc87492b424e526a547dc924dcc8389ccc4749d3915aa1f91660ace307539f68c27e03deb7c76c5d30a763e11debbc3fdcc6fce66647cab531e8247f7dab534aa33272dcad9361faf2f0ec26ea63f36a53d19b5486ed229a94d0857a4efc3f8b2aad895e2a541c0f4291434e797173af15b4b46dd3908cf4c6d8e26e499e5e89cdbc5956e19344a147b963d88e65bfd54a7d306e3f739e9e44e559a9b16c86d5249366ae589d0a5fe19248f97d79274aa9cbb5cf538895436dcf2f06a6d962cab50aff157bc53139e8cd095fa64a39285659e4257f88b82ead165df5e49ddb91def22ed3653359ad37db9c25e9ca97ab0aaf54a35e2e70aa6c0f61dcc6aa7976275629b0d167afb426ad3579d5d3ae60d77e9)))))
(br 164
(br 169
(pk 8 25 0x85eb59cd8b0f1f4dbc925f51a35663d71abe76517c8f4943b0d1caabe77ce2aff11e5ff7a0d28b569c3ca6de9bfc43fb54a2e0da53e7494f164b5a871dd4fe697f076d4bc9e81f36d2512afe0c1a6a8a34ca5792df7deb9daa3d83fe0c7ad4e21a9bd7517f7f658bf2f792fe8c06227c86945d622a6d1e3b0ed254ed27cbac451662cb355697c06d5f2883e2f6a5edef93ac49ff82e5fb531a718f9c72c3d890bd1a9871ffb06761478c7d169cf10c56d2626a097a59)
(pk 9 25 0x6fae61efd5cc9e2c9e5ede55473458dfb9bdd45be48e6eb13c7947cf5f23d078f62d5b4a23f57edc1a355eaa9f88ffad6ebfca824fbbe847a8fa2c879c7da56f82e217945a7c5906dfcfa26e3e7cd2a7cecb76d85eaaf6f3ec734589556d4a2e21514a12d49d6f6f7fc76ac2c5c0f4693c2563edd5c4bf21558e70adfab44aef8272c0f95ee221e3effaec9ead4610f4af4fa1fb4d0e47d69561285c065fe0cf59757d4c16dce758ea8ba508ad5e4bff96320f945ba815c4be02a4da3c1a77f4c5db17936c34203ebf8723a7c98684d4869cc87fbeb12936adb99360ff12980f38be45e461b98a6ff38c7cc347de4e1c54a11ca233662f903e4f17b06760be74763ac1e433fc70f29d7807911315a9f83acec0ffa3ca10bfadab49b055cc9be2255580de22a51d38dcd5e533c91e323c8bc85c3c5817efcc921b173b0beeb60c87233545944a625cab8a758321c95a966d955b915168facc3aa323e24a6df3064e896f937c49e1185664f028ec34bb5109e4daddb4a3f23cbe4ff60c873886b2a621246536fe3221ed79e69f4217381ae74296ceb21c8d1dfa4dd69ea9afeb9e9))
(br 161
(pk 9 36 0xa67cb2b45b0d5abd99988be6746bd603587659b86fff0dc76d370ebdbb63faf075fab98bee1c9c533dd8a7911d1873fca9bd3fd3081d7e42aad470c1a2dceb0e6e664dd68ad33f91f3f4c54ee542b2deca8a327a6147fe854c7b0a019ea42ffa99e48cc448ab394dcf62c96cf53e43e6c5659980d8675499e4dc5b758ffe9a94529735439f3de2893676e52de4730fdff5283e5bfea5d4c5f0fd0893de1eb4fe8cc522ffc93c3fffe1896c62dbd36f4a55923a918ebb0e5fb8a5bc7b96a521fab0cc539b7d23ed3750932db3dfbab21c43d68063f9bae58a469ffd563ed1c1f14bab27d48f53e3ed7b521533bdd311d51d471ec7577e16f7ed5ffb4c754680ccead7396c851d19a995fde839e442f98b1e8cc2b86aa47adc751a876336eab99b53ed55fd1d1a8f4750703af66c873c88e8dde8a16f1c9235bfe8f942fd49a39ffa53fc27ad530d)
(br 191
(pk 7 25 0x4da9acc9b6724d19dbf747b1e8efe8b2ad5fc47e6df48f9d88b82e67127fc0a07dd97e25e53eef8a647ccf887a0a27dcd1629a3e3b7d82edf5fc27cd03cff4c2838685325738f6b9ab57f6fa2c6d89510541bfd1dcd88bbb67dbb769456e8568b46fcd79865f7564229)
(br 188
(pk 7 26 0x929896f3ffc5e8ade8a7f7f42dfba3d3da2c1dcdbedcf1f1be662c8672de25eee628bbe9b87d99fd4d47da88fe2e1a1edce7e4fe4d9ff331b9c50abefe9676e3d675d82afb512e7be827ecbd0ac4df3c6a2c1432414660fbdbdbe8b738665b4c2f95ccf2e2358ac7b06a3e0f1365b6f83e8e9d68b03cbe4dd6d780f9714bab21)
(br 159
(pk 5 14 0xe336536ab7ceb391378bece6ed4a2f924854e2d80f45)
(br 167
(br 116
(pk 5 14 0x4df12544ed53ef89aac43fd33fd4cc3984e71254fe43771729fe274df51ff5a838140f)
(br 78
(pk 4 7 0xdf9c56cc916ddafb35)
(br 160
(pk 7 19 0x54bd188bee6bda2c31fa761fe5619efbb464c99ce7a6e6a4f20e605f17a923172f89773099c8bf9fb1357b0783e72678d0dfdbe2df5398edbee7167526a70fec7bda8eb8acd2d8f86e2f15b6567c96596ef313e517628fd7304a7b458556e3de5632e739f0f52ad4749c9cdf6276f8fc7b5ad43396cd4df8ea1fc2deeabd8b7ae7d8a58b959aa3a6af12f666ad53)
(pk 9 22 0x3b4467d8fe8fae1e231388fed769aedcd8d62cfb53ef9afb7cb9beda6df26283e764d9e827ed9cf551313315b1564528ea4331d63adf23fa2d35dee2d53ac65a93704a5e458d09d1581e033fe6c9bed35334b4c672dbe04cddba2c513d2ffdaeda2fe4cb6184a2e4c9b7161c7cc35bb382516c79c029ff451dbd40f336f8ed3322f1288c62cedf926f928d153b456cfc230ea6e36daa5f6e74e7b176ebc9471ec33a32fc3ad9daaed47363a87affdf91b75253543e4dbef9c2ab78c9cac472df963f8a67477686f73ccc33bd656a5573ceb47c7519ccc1e3579c4ec647fc40ed183e4e470f6d84e5b7e70be34bde99a9559ab548d67120cee48abbf7a8d352daf64b5c98eb2c757f8252f1d4187279b6ea0785b7cbfd7b3696ea35a23f7e68b83ebda5ab0e568b64547d61ccdff1ed1d76b5236dca22e8c1b9983c7f53))))
(pk 7 28 0xe77a3d3765ab51d7781e439c545bdd0df885923f864ef452fb4e67147ebdbb48fbb452fb2f475db7ba8b71e1c5cddae2f7e4c3df145d084e1a474cd54e45fbd5698af68e94feacb7680efaf12321c7e9aa6d53aca70945))))))))
(br 131
(br 148
(br 161
(pk 6 21 0x489c13cb2ace56e72eb85453b6c2e36db42574ae539fead77949bafd93a7504d5a7afa6d211ba3d55b490276e4a8add49ea3d9404296ac48e55)
(br 155
(pk 7 25 0x3febf3f4790adcda5deba68dbcab5621ffeed395e973c893408e713bf1b64903c45cbf574531fd689ba95616a82bee537623b1888be8c38a971098091c849c6bddcb9377c317ac25fb34529718be8126f10da5dd846e3f11531b5f5926ff38f49c43caca4e8fad71494d89b790f47b944459095fd752e4ddf2367)
(br 154
(pk 5 22 0x18f3a2ee0cbe7e2c089e936be23dae55edf41f21b9deb0a55c8476374bbedbe453d)
(br 185
(pk 5 14 0xaae27a2794cbda5cb6df1571ce47ea5236a5d31)
(br 188
(pk 5 12 0x714eeb116caf8ec1a5c12ba3163ffc0245f4f5366d)
(br 158
(pk 9 28 0x1bead5fd1e125bdde8acadc73ba46bd21e29eb9b5f48ae237211899621de8dd7e47096d6be2921e65913513a0556156a2ed7c45ae23d5f29be8398953556aff897e0c964bb11df174f21708bbb357b72b7f1c8ecb5fc55df87f06455b6c1baac888fd75019838926d07fa5fa6c9531cb209932de3def352f272dec9a4317756df487064476da4c8b6bc4c70bfd8c404d4f2edb9d962545924aa4ee82ebdb7d4e29ddcb80f3521c1f529b6ad4bffc7a56c6aa88d22bb26aab2b7fc878bbca937782e12bf939de14d5d4d84da0f1ec7562b5f9a559dfaa1fa13d607814b4d45172eb2c88047f14892ad1bb2cf2ee8056d7cbab15138c8c2387ae7a956564ac5b56afe4e60c87138baf55a7d9bb6c5d65bec4ead091b85c377d91c37d4c561b92437795686fde07a3e47ff896addf642ed93b88dd54f58a514123a91c177fc44aa451b83712ba0795a5249138abf1a27248a4053988a6c8ae20c8946ebf975b631a55278e5e02e258efa32ca5837fc1f4597a3e63cd3d26a3d7b04f39b9365c7a55a342a935bacc1f21a5dbe5bcd47b1c9c72bf551545e026a279b57)
(pk 8 34 0x30604534683b8aedb089552a05f2b6b78e29f6a68adb2d0e2baec3e3f459c5dd3ac6a8a7ad8f1f00938d488ae861767e1706a173f4fe7145b6ea8e6d480adde07b16b6b0ebf02e05d0f958d6d58536235139f3bddd01e625fdffb4bf9b6775ba84a30fc6a2488b2ba0257f39115d1928d0ebf17c4e932383e8b7390c65626c74283e255da8fafd88b2df56ffcfb15c0cb94a6cda479b9e935f6c5deebb51f36c5b5ec878a4e41eb065b1495de339bf2f63b7d549b7da6fd)))))))
(br 154
(pk 8 25 0x1d6ab217a17ce93bca01f08aff5ce5d16d37f62a4762791b9cfb9d2740a4c5dfa0f9ea5a4923dd9764e9fe38af7dbd21d8e9d5daa806968fc9590e0cb1c8dcefa01bbdf256395c8785404ee9b4865d4984c06f5955ce8f5d88a7c2f9b722bb5c7ea73391419cfddaf609ef8ae4f00cd15f1c5f16d2639e707df62ea1948e4df0397009562999043f4fbe570ae932034748c26681e371b4082bbafe90d79f535e9b0974888f1d26578ed545fbd474682e70dda5c97290d)
(br 160
(pk 9 34 0x15a468f40cedc3acc9243cda46cd0a88d2e6cbf67aa723adf5c3bfa4d25196f6722b75e22bb7c8664d19fdb5485a8d477eb4f8cedd46e7d7a2f8f5ce387a0676dd86a5e87f45832d54fbe97b57c9977318cfd7d9f71f498b2219b7fddb5cd8eca7ad4f3356939ba8be018beef6afd32a6a5e1394eb5ae7cf1e1089763dbf1b6ab2560cae79795eceb98befa72150185ed77cf9291e94c03435e49599b47b7317fba99a5e6c7bda59939af76ef0988f8e936fa9caf32fd5ecbb22e3ee9f1e3ee9ece9f27da90f149cf38d54f4bbc6b98bebb32cfadbc257d9774f6fa6adde371bf14b5d732f56be4fa6d4788a0e0bb5d4fc73eafd35deb98be75b39f2e49be14385b8963d1a8b117256ca9563b4db866be43ff26cb2763a68cc78fd6b9994ceed9b256df2f31dc8336b2e32eb9c4eb29b1c8717949ae65179cd7ab8aefbd23e5ea3eaf708be0ba3406f1aed6e7d95e159a2d9568f0f4890b94ab49a6a5c9d4e13dd84e2da3ed6de3458ed76c643f957c37e16f2a0566ab8a58ead0d)
(pk 9 29 0x62bf97589d64510e46ba6667bb4690ee609efb8826389ff835d6fab4872782f090657e02ba72ab11b062256a1d1ab321b53bc8e434d064264e3b4ccb98933a7c598f8baa62d91f176e6fb3ba534d7113deb354b5be492a972f380c17a3e26c7c4a9ae647cba8a298a925952e0450fae038e012e62f115d1df7327a5d8ebf29adfe421d757f092f89aca5fd1a1559bc6676391f530656ecacf1dcc8c08b6e74b9c80e4c53113389e098fa4dca32dcd2e450f8a6716ea8507d4aed569c58e278b68747c24a60994c08a63fb13e59463be0981aff321744f4efb01338ccab4eae603229a9cb5f48f9468f8d591ca6a55f9abbdc4f98e6078bf99b0e7cc56473655fc5d1754dfe63c980c8a1a05967f588a531f97b2c035a970edaea5c4c04ff84a9806b45d07827be2eb2a3e2c85c0209355d19d4ddd3d67fd4c3417fac196b694261706a4f1c311301329144f9a4d4b92e045b78c0c352f4bb4b5d8e9af1848d59fe412456038304eb4ff9fe2735d20fece07a686b839738fc9c5830f9a413db8e4bef8176384ea6071f13fc0f165945d4d2f3357))))
(br 121
(br 116
(pk 8 24 0x3d7d55ec5de8f2bfc62a97cca4bafeba312383c5d460b92fa6709949244438f88e474f3852f6609c1957a997427e24381dfb3934f29e8c860747696acf4fe9f69b46acc8795622f1a3c2fb11cdb82e24692ecd937668f129ebc64329826f68389e29f4e4369579380efaa98bf643ce7aabc65859a3fcba5207f530be524959cc95e06422120cbc607b1ece6c55973ea39fe9905014a67a37714db7c2a8fbec229923ada4cb840f63ea9aa061bf11dafe8ff53e94c8b90c5b90f0a8924a66bc290a9f66e6bc64cbea6d98f566857f8baca7d8574cf55f8a4925bcff6391afe05779288c536d63be8dbf64347bc74f0655790b8b87e84feaa6e74568f8ecff63a0eef59a9e05554b)
(br 102
(br 119
(pk 8 26 0xe74db85a6dd4cb7bf2313fbd5f8b245de4cb4c28d573a9c5a5c8d2f0f3eb13ea11b9ef187a370db6fa46de9b57d4e14265097c670b4c9c0ef39f8b79926575a5e34b8bca43f26e9e5f0548b1bfa90c4f4b975c8db1745f5fa15c2ef23f537f9cf54b1640b8bef191954995c227b490cf449ab335e4685e4a9b2583a67725e323bbc25bf1e325851e50e97550ca252e2eb4c52229917454da43d62933aa8504b2a5d4c8d2f27f78c272cb717954cad2d317eaf933de23575cf560485d7e6925330fde32365afccb9b5bfd)
(pk 9 37 0x2fc3a43cede3f47df6e2a7d791a2453ead97ae852b4cc54f8d57d344edf10fa84b5db05caa853f25dfbbd3573096590f78cbcfb3c86282443d2d2b3ef2a234ff1970e12bd47feb016c7f2f19a9e9a29e5595485b4dbd3f91c67a4592517edc69657c7ce1d5b2dceedf8deb1174d2592a188879a7b2d0a131e6594ca41b6a69d4791f7eabe56e584e945b88b22a4b91ab8c6be9a57dcebdbbd968517ebc2be33b7a74d2ab32a96e1caa447aadf5ba6bd415471888bd57c959d810f53236da6bec945e673248eef658be851dfd0947953e3cbf1500d1c6659113fb2fd41d42c69b78b26594852ab095cf012a7ce294b04bebf6646d1ae278a92ac4edb7ad3eed8ec056069688476d78f29e4a430a7ea7aa1970bfd58db4b15a43975d58bf0baab73d5d5a1634d746b2a15bf1b78f4afadf51672c85658ee69ea75773c48afa7a2ddb21a7c4f1d84cf456d0a1b855d7dfa948cf5095eaa4859a5d19add9613e39b2e336b553f8be852ab9de31288f5d6e1521b9))
(br 157
(pk 5 20 0x872f756b9a3e99738fd34e5945f6592b108b5f627bbc8cce03)
(br 154
(pk 6 19 0x16e1984a9fb492c7af3edeaddd5b2ae42a12cdacc21271c97918fcba9af5e14cb9c8697)
(br 175
(pk 5 12 0xf189532f193d98bd5594f5463d45098abc26713cba43)
(br 105
(pk 8 24 0x1e32fc21858d13bec7630e278f6ad5ec0f45b8b1fab55bd09664094cb6a351e64fa8ad1243dc39756e1342b7dbab4f8950a69a74ac1da7c0de313d4eeac8721bef7c6ab7c46ad694947fab852d21d3c5db3094bc70e9f7af18945eb353f4ceac2ee969892a81e13f09a6a721c582788bc215573d7824ccbf63b8beefe1789da68e6b86eab4f09e642769d99a5ce3da652d325c54f0365)
(pk 9 38 0x385158be83e9598bc018bf3a8fbc6a7152d5708ee9e8b5ec4f0f25e3b5cde855aed545fa82ff5fa838bebdb9c2f424d9989e2ae900deb4f0bf967aafcb23d01dfc2c9e8bee1135e53c69127a250b43aa3fa9a5182ee14facf1c29a9e5513da42653ccc760696acd4e7acbd7b4f9387eb7df2b423ea62f19cddfae6ef0aadce5c5beb3638bea7aac2726d950e7ab490f2e6963bd4247646bd8772e279c9398bc3bfa7201a300de93991b2c071aef194f48fe30cefe01890bddbebdbff63d32a9e27854882f0921c8de9c85f4f7db9d2e27b38f46eba4305d09aadf67144f1ed8ca2d4e5bc61d7b1fb9c8607b8b1de87542b2c45f4c9739b6968944e8f85492d25503d7b657791b7debd58ca7d92a9cd750eddbcf51eb87956c64c57c85253adf76d2d59b55c3b2ba699)))))))
(br 116
(br 154
(pk 9 26 0x3d7a94ad3fb1db5d3713bdd11845ded4cc5b52017ad78ab8b5d41d7b1766486af1d80e144395eab1f89c3e698bb3fc9174f507c575281ed3e9390c77c4e3be2ac0275528ec8716c9352aee38f51cfaa53e8976c759395cf4061d5183edf23e0c0fedf5d8eca2228f2b95eabed714591cd754ae491c1e259488e6f51591b88dd7b6f89c871490e3a051473af6ff17a7b1765d341296a690e7a1bf139e2c7a8caf9b3567caf28a6fd9377c44573b0ff4c2ecc948d34373a2d3243c439455c4b29296ece1c70f3b7b7c529ce6adc437ad7403472edc47603fb3eabc52034ca310e7c297daed66079115e5ced88cd812794a05a6123bfa4b6bc06ca8262c25995fdbe495ba3576211fcd04c7824e2019a55a8916ba1571627d323c1317be10eab7aae4584a257601079116ff67c69935b7e88b9d1e8c579b01f5fd4af41cca2e9913a6909745d60c49f67c7bf5e10f51df1af1116daaed21da63f2113b1df69f55)
(br 157
(pk 8 25 0xba22a59dbf2839f243c402c4ff239a71c135a7aa33b406c5c8745a2b47323d485765c193775007b5ea433e6391ce7c4e9af757e43bedc5159a80c1f212788b8e72e63c757e033947add769add7fe473e22bea54a3568d23a4ca523b102e034623c700fd8bbeaa614c0857435dbec5f77aea6a2b7a9453ebf8a7da4542b6383c5311e92b58eef22d290cca2fa0ee27b00b8b1da657328ca8aed8f8c76555)
(br 160
(pk 9 27 0x7aa2b7a1fc5f117de2a1fdbaa34ff17cfa7e7fdc7eebc9b36217ae91d88fc97e8710f116a36cb83ef12153b48fd3627afbf21e3b47888ddd61f4d46bea6df92bbd1e87cf5758ea5b1c5acf8cb1f1eafb4d9191f90f26e3caf2160c3fa2d1e8e9f112bcecd78b4c5bc9cff21da69e2fc23f2bb2b91a84c5e8f97aeb1ecdf8f8f50e973e44e9f9a3af49af08d4f71c351ad79d63f53f8c1c2ff85e80c1cd8bb1cd53c4ff06f7b6a4ff63b4cea3924e5b3efc8237e2add7662c716cff9307fd253c9b2569217e90b4e30b7edea549bad3fd268e2588b7c7a2dfd09fe58e7f8f588af4a97b4271ad37c4771af392ae479d9ab4fa8fb5da39892cbf22e49b482b0466df2bd92cdf621ba10dd5cc92eeb45d4ff05c1849b03f7b3e48e624e648d582e3d853fc27fa23e95be2e3d7d598b726393f4851f1d5f657697b782e43bc52f7ba896579bd7524df44a6fddbec659b3fd8ee138a3e429baf0b7a497571948778a7132cd6eb57c2bfed1e626a9bfa6ea7dbf31932bd0adc6adc2c7714d1eef90a7b4a8daff096b47aaeab53)
(br 169
(br 186
(pk 8 27 0x119a61f1f8db4a2553212048e1538a5716d36d237739a8ecada77083fd8ae201bad4c0110fafe13ecea4cafd34c8ecae8e8f637df265747ff85a9421b55aa734254244b0385075a9ade42a38b781bbdc459708e10128ac5e495c878957f148e034f84a3a3dc5610be77d30a95348e715265d475e28d3f9014ca2ca24747a7d0a8e8f69bbfdf8badf528f60ecf66d52bd6e1c5b4fccdecbf9ffabe0f97fe22723a68dc7b5ed141fd6b170b77bc70bb7fed)
(pk 8 24 0x578154716dc51d324cd29a74cdcad9cf11de286f34054c37ed265fe7740346b0e8ac37bf83b97578fc3f95effbb5d64beab6116c84c674c04ef4b8084b1f48ff5322b78a34d2fdae857a654a8e7fbfeed537114c1e9a16dc4dcf60b66aa6e28e8edda1bcd5fe3e03fc452f1bfb1c8a62d20326cc51e5132413f275a73cff3babf91515a39c4f62efb794a4778a69465691c8dda254bff1229d63dffc46e31f047d5013ad4ea54e79e285b035329d74e31f2fd377f1ed19a797f6a9a9b4abe53dc486fdeb2fc09aa7e2c5fd281e8ad743569674518f9f88ba712abdc47f22daa574d03dc477831b54e2c918ed5ec65c94a4ccd5390974dab75322c57a5ad15d4ff78402259469cff655f26a2f9c332574b94e6d394d372dc45cdb1e4dfac7df))
(pk 8 25 0x1f45353bb6513f00565115312ad5c29b6ebc288af0e2bd9a5c055a4ffebd7f22e913d6df4b01525e9fa8fa9c451842b4fd2b8844b4a29d3ab48c44fd6697abe42cf83de1694583aa788be45f03a8c9f5d3f5fcab4ac570fc5668db0fcd2afbf14fd69a225fd3b1c541546ad2724c3714cfc15f9117018924496c7fd3851f1b97caf4b3d6ae21df4b87f353e7617e4a5303ebde3391389e2f91c3fa3d263b3107f0a64a8fd7b1d4ffad511fb09e52845e87c76f2bb5b3de1bf7d13bb4ff13c8e2a5f6631f4b9de570781512c7c31257d3fe95f28e89eed03e2b2fe4d8e7d57827fd28ba9c45b519f4be09ad1562ba4c8d7f07ae81)))))
(br 161
(br 148
(pk 8 20 0x1b5f6a72a91c3695de956f180bed1e67722705a02d46a5212d3efb0b40596f4ce932392b23d329deae4dafa4636cd592cd4852512aa6369f67935539b12cfb532704c471c89b6c4f1b752290256a3cba6d46954ffcb1a74e2578cda4b1d55a2992a9d47891c80a9c97dec41523a36d5daa250a832bdbd55a3a9548ee496a27a95ca227971f496a68f7dbbc8e7900a29de47cb00bd3fe4e16f3d123d471eddaf74e5f77b11e6c296a9765)
(br 157
(pk 8 23 0x1282c99939eba3d91507528ed6541cada55cf22b9dc93ce38062601dfbbd5c491c2bae6d5f6e721825142aca8d2abd47b42ef3acbf81019ea57510b7b2f8ce7769d6512abc627bd404271601cf97e0944aafe52c3578c4b3878d944ef577a755cd4db35e9dba9553f9248e959185a10f47a9bc614d4ed50748d1e4b32891ec59015f91dbaab4ff2adcf55f4fec4218afe33c891de45eddea9d4fe47339a91b9)
(br 160
(pk 8 21 0x4c84f55ef915fc65efecbf4736a7cd30dcf2473addabdc78ea36e7c33f91ceb8af7e4bfa317ad38e7eaf642a77795c4a133e62debb47541c733e03258cb4f5113e62f9fa0ea3492439f4f5f95715e9c2f81e589262ef4fb2d1aa77c8be32b2df36f5a1e427f61e6754dc23cbede9f7eb29e29b2d3ec43b16de97fda47f511fff45b85da7af5aac332bcab2b89dea5a6ba107fe44b6398fae3d331650735c9d966cc77ab5)
(br 169
(pk 8 26 0x8d1a96e13d6d65596794b8940d263df90b56e4ad3f8e55c7936c06c64ce450b570f07cbff695c9643f42b81a5d965d2325616adcdaf949109e899ae35d5d469c9d6b9ae127975d50acb0329f3f9b66b92509aff4d7257247a2f99d1c70866e11db54afae25659e2919238187ced134b4a7b54769f1bcb80cb6d3cd813574d94c3b9d725ae47259b52f1e2ba3dc2136a31c271ee13d428084b066ba99cadda6af5ec45d4e2369d0f23c4a1f00eb5eb4258329cdb56d7e8f6d29e4d89a393a8f04a4aaf915cd9e291c135ebd8269d2cd52bc847b1ea66b84e9e47b07958f40ed2c28db021b8f532a6c753d1feb1)
(pk 8 25 0x1f42a02b997323a29e2ff40596ca5ceb4c5c3e56b3a3c1509623152c69197304fd4912d4bf51d05dde15e4b61655169f0165ab51a46629587b1e2d0544a7d46063d602974e173a794d2d016509a2cce8f511897c3f4e80a5a9f76df6bd90d3f8c6e3119281f8e8be496c28b6551a28d38c63dc82da14051cc1f03af3f5165bd7ebf8674f1ea365b2ad75384c98928f06463c976de314c854e312553d732568f00fc673ae538071ece23d4fe8e7e47a655ec85e301a889232b6cc55e1fc1fd5b05f7afeeea3d9693a7a539d81513c2c77caf6af2135d9c26faab14a6772ed9561508d0c512ef1fa4c2abf7cbef8d3a0453eb945f4068f01256154b57)))))
(br 101
(br 191
(pk 7 26 0x224daad89595f3c99c4f1ab3fc7b6a4260791c5ffb0feffa7c3ff76ba475c3dc933bd6225de552e4feba684f7a1fd660a01ef5daff89e1fc5f4fb118e2f9d607be53e4513c6d023da3e132989dff1992d5ff6db1763c659d3edaa9ee1)
(br 181
(br 148
(pk 7 26 0x11eca328871bd6b2cba1555734f2672f0bd08be638cb35da5d09f18a655099d67262bb1ba6cb8abce3295402b2fd71567df44e88c5e3c90229ae88ef432f12e8d5c5638aaf8c21317cf207ad599dda556d2371c2fd85950a9d658d5a3e8b3fc046547177b417f1d3fb10bcecd4ce0784d3faa329382f7a3b0644e3f529d64529b1df5aa5d21f52313ce2768105)
(pk 9 29 0x3611ebeb4628dd7675bc6d4a793a5c8a7a8aad44c5553269aa9e5485bf39185555ae1c2f3b3d65c8c262719668ff1c06ed7d4bd76f1a5cf4ca273305eca3346282be9d1d84debaa1d6d574dd46655a5c4e29cd5fc248c871142279da6afa04139b401b69c81e7fa7f128dd4c537bae1e75cbc2f3b0e4c45f6d015b89476064beaf8c52cdd43765376dfaeb9a9f14138cedfc4a7ffce28c217939d66b8ed3997f769d2d877f44330a0e4e60ff39e34b2372b1baf156964b9e29a9e83ae75a8f99659239d6da3accb340ffce6641c17b95cd6ebf78d35f50a4ec1d3f9aecfa903a3b6d916592591a4e0ec3bf2f4e2371785ef51a01a5faaa8660bcddb080cdb4735fd39c62848be4b78df53461da89e354eb72627a4b5daf0332fed11849e851b8079c448713a7d358e1301e36101bb22ebc840f5f97e5eca91f6bd43f889b64b1da6ae8f5551e9705))
(pk 8 30 0x11676ab343b374561fdaa9d76d951f5391a5a0b6727157321da915b3293789eb3b15dafb553a3f8b550dd75a9d6354ff089f554207d2daf5289e63a7c1417f091f216aed8f6c713007aad7b68ca5fc7cb7be9d653339144f5284d5e4ff080c084f2a998d79c79098b2428ac4ee1d1e249925eaab9be445f4e5961246bfa9409f8a733a5e53793d6eb239c2c466d473ae11f96d4769f033ea3f9c2b88de4bc84966d8f2222d01be810c5628b6f9e113a022fe1796d4d008bcda0a35396718ceb91c0fb243f8bc2f1657efa530fe17eb92519f49c1edcb5d4553b2cdaf1a6bb6c96018b442d31466128d9684e53621791cdaa76719607341fdad79c39c2c4048ac187f3ac0f2989dda9a67756375df5)))
(pk 8 35 0xfaca05d3391964c6551715b91f465788f9791c045963996bddb02b1c3fa695e95ae622d755b2ad5392309bc657fc9474d1e4a9703abcbe6bfd4299156e27c6b8a4fab3e4a412aaf23b2d4c47727122f18a51ec45147d34958099d8e1302865af4b7abab0964ac52e2947dc614494caead1fce4780589450c4b036f8eac52fa4ad44b0663a8113dff6f9449d4b291f9da27809b4ce4b09a1be845a57da023aeabb3a7adf1f8280c022f1f89df4ce9af9453ab4f84f330189e5cd717d78f7415f5f2ef714b80d7e3d9151f3d29b1c666514d2cb62defa517c94d8e9a653712c4b0980ca5aa9f76074bb47deac644ab06d52f113527fab3b)))))))
(br 119
(br 121
(br 151
(br 78
(pk 5 21 0x4df57c4489f5e7222492dfe90acf32f4d7b3883d045209f73390e5fcbb0d4d6677)
(br 158
(pk 6 17 0xccce6deb1278467c12ff7ce40f0667e1dfa6d2dc2c2a885552562d99ff4177e4d99e7f9cbd72ee24e0585c4e53ca87f6b67f9b6974f83a8b1984f3625b302c542a93949a427ab)
(pk 9 33 0x9b17b531de77c4537bea8b4bf0bb46e7694ccc9741e7c53550ab7e7faf6168bf53e1fa26f4a19f4339b27824aa331ba5d3e72e73be98f2093b8f91a7f83a8514c7736d6cee8baf2486655f53678cf0fe8aceb45a5d3e29cd8b2559e44fb304f26fd784fa164fbd19f7b768dc8ad54f2338235b9b5982d9cad2cfd41502fea07a3e23bfdc4aa294169abd4cf567a0e1a14c53467a3b33c44c5f7d40f08f9d6f96ca9c5dcaaef3fc4f33a7c13a52e29f7297bf8a3eed954a088f15d5f6591f254cf236b6450ffe99c46537a0a87fd3768dfd496e552e9f1199954ee292f0db1fa3e372abb69f45854923f9c5e9566725a662a5da69433c87e0b1529f45bd74c5ed4c6679e713c524a0f43f97b548773914e21a0b164ab5eccf3892bdf84fa668b339552e4313c142db88c6bd2e550a9569b1499c62678611738cdb87152ca9ea5a3b0d2ca9ec8edf5376dc51f3f0949e07e5d05a67ab38c3621609152bc2e290fd54ee055993836faffd4a29f15ed2edf21a3e279a6f4bde198996ff03d66ef4f9dd07ab)))
(br 116
(br 154
(pk 7 23 0xab3b139b89092390db081f70f04afe2cda059bf138dc670b6cf50936afd05e9ea8d1d1f449debd8e2f75e4313c77da0ec1960c4a74eb1299efa474308bb71afe6404bb9083a5e222523c3429321399eba472e714b8b72f57fab9c16c75509e5d29)
(pk 9 34 0x89e95a6aae858ee8c5d2510b3c0bbf19fce29a58c496d36e3dabe2e8a89d4c591b66d1f5cf1b60a95724eb1c98d723d1683a67824f48992298650a17a485d0b47b074884acd5ac733fbc5f31c44a67f81e9970a0a3e3db48be679242ebf932af0baee2572e74d826dd2e8c39710ffbd6e13c2c74ba15a55e468e4da5c2d064e41d745c8d324cb3c25a4920b8892d5e1542df82adf22b92458dc9cba3f17c37b70ddc229aeb111c7e9fea55f17e7a8e2f57fa95497f169dd78cab21e22991c37f662edb9e34b657e8a7a3579ea82413b61876caafe22fe08dc86c71978b0c834f2d883ea2cbb83fe93bd8eab0a65b76c5490b1ceee776a9e8d47c7ef542854fb5ed237273eb8c1caf258cb7ed255b1d66c31f70dc4db4f9562af978fce2a7e3e5bafc9530e957397ea64d8585e8f85eaa8c30b217a81e45710aa14f5224910a5a5c5e2ec73235df3203cff2392d8e299ecee8222972127a3e04dfb288ccac35529))
(br 158
(pk 9 31 0x4b43f2292d3725feae8ae16df0fe4713b87257a6857ac721f8abe9dbd664b3bbd6e2c7a78db67878db7a64a19cf94fb74d80b8ce13a3cba9e0642a25be7d03fdcf705e5a7c774bd3d7136167a05e3bb4548fcd362c35b9ef967b988918bff4a6433ebcf58613a1c96430fca914c1eb37ac769f4c9dc53e1414b5c63e11f4b1d4f3d93e67b4de9fa3af7476ffa731e96c43ef8b221c5f93bd33bfe2dc7dbabb4533741c16ad3850879820f14d7f5e3dd2209ff109ddc2383d4a9a2d2c353ceeffc5971331a54f2bbeb3e391f179c9b6af53c592b9e5c505a6b303cbf776386554992fdff532482c76334747b3b63e714521097ffd27155338cfa919c8aa517bb53e9925622e25d5ff1c3dbfe331fb1d3e8fa6c67d242851214f4b8a3e99470b7a2bb59263a090e5d07949058eaf0ddf42d396a51cd837681e1bb92b7ae992a54b70fd2fe36bbc871575bf2c53256d2af2e888dc25897f4bb3fab)
(br 165
(br 155
(pk 8 21 0x7a968ada7dff5fb9c373d3db7dc23d461d59e47de482c73b31ca48b6193c678a4ae5d13d6e2631656daaf17f7a1ec4d5f0a639eb45049646a09d8f5114ad9582f7e17cc72f0e8444c3d8d6d0bd7e3b4636a17a2e67275a29736cda0cafc8c475c8595f04f2f13b5cce1347089b48d8eb31693f8db044f6899fdccadc48e7acf0509743cfb48dd04e24f35d96aedf33c82766fd798f1f388bde8d713852df47ab)
(br 152
(pk 7 26 0x6e6272d85ee8b60ca147e3db7ced39ce44f4cd5e10dd548e1fda586431742ced822e8ba1226462d82d70f2ba92d8b228fd861fc8721f13d5041e2ab863e71312bb54f5790645f23a3e5d09c71e49eaf)
(br 190
(pk 5 17 0x5efd79c5f8267b0637059c2f44f09b0c8714b4c6627)
(br 161
(pk 6 18 0x3c63b04fab19e9219ef826aa4efc702f5d6ed6c19af6c1b5213968cc4c455e5bc6ec742a6d7edf3d8672eb7573fc3f5504cbee1)
(br 164
(pk 7 23 0x5e47eb6be8af8bb69f04ef6d70f5dbe24593a7c860b38c1e710cedf14397b3d67c7f4b84f86387f53b00a4e434f826058241553d93e233041e71411db9f547a0edabebc40f6c22db0d2e9f05ae83bf516cba0b3f37c05d54b4865edeb0c5d133d4ec0f1fa7d145705af64f02e835e6b8fd04c357c7)
(br 102
(pk 7 20 0x219ba7dc407d8a710b473027d4591330ca42902c493c13430dcbe0cd93040751a25de46df92c474c2b94a6d0e7a9eaaef44685875ed464684d360946cb368751da0cf9e55fd59d5b3d750a55)
(pk 9 31 0x3333b5d6e9b5f954142797bfeae2fbdd2e3f6a482373dc72599e463383c83de2abfcc725d0c8a85458efab12e9ccaa9b051792dde679193b2ce709e3b34f5d7b7fc4e1714adc92074885205558902f66169fe4b452e75be581e24bbd963babf721fc69e81e5e088bf2b5ecf46e55b3ab92cd711a455cda979b35e7c8b393877a272dce4794b33f38b63f0dc3749d51ce26c74fbb45b03c7f363d6a9dfa85e1dcba6c45e313c0f678260526ccfd74e79dd13cf56716d1ccab14a33d47a897204d96ef7109c7ee32d7a891124ab81745b0d96ab7fc72c32c8756bdfc0f04fea8c8b1bb39163b62d5deb958e60904a4cc17bfc338d5cf738f66c591b4431d905c5ff37149253e6d33b1c2786e77a9e8c9d30ed86e2b78da8d462421c9f7a2c9b6fc5a39bf80bab888a4be1daf68b2190e3f412315b698891ae412927a674faffe31ea25959cdb9a61d97a5859c47a3b5b97a5a2f8ae2d2ad61dae09f72588d97da395ba76cc3b6785f0b4f2cb2595e6c572ad9c0b85e924b17d1aed33cb79b19d6fcaccb45d7f56ba12be747)))))))
(br 102
(br 157
(pk 8 23 0x60de35ab17cb9fff0a99c8c8e46e5bbcc1adc2a761172f3becc45ce473383b3f93f8bfa646a59e342756b3828f9a48c7b71075668b60fd45db9e2436f4fa34a6baf5698cd2ecb429875ab56428fdf85f46bbc0f4fbdc44c357357d4851f2c88b2784f825fa0ea9050827ab2083c2fad11d5a42a625e9175eac7b732b3d43a2122b150a4647abe17dcf9931c662f152e1c4ed37103d1f6aa2c53eac5913d2e431fc468555)
(br 148
(pk 7 23 0x7ff4ec8d73cdaba2dcedde723fe7429da8be1c131270f3a1da0fac3f9ce674300b9facd6e9d76aea14daad7af2a2dd16f5fa84ef8533f6a454bd4ba4ad6e6d2304f2c4624cadec13dfa40991aba1699cf5f41dd2b3390ae1a3e4c9b47f8e5b96fa65c7a9dbeacc0f63a092e6cffa157b62efa467fb1cbaef20bbda55a24ef8f87fbecaebc3d5355)
(br 160
(pk 7 20 0x1c27b6991d4debbc46bcb6ddac71648d3098f4f14c3f9ea5976d8e43909c521904ecabe283983711ecf998bf1383e3ca991b8f0909953c92b33a742b0507768ccbc3f97348ccf40f1f9feef71dd4a7b89b8e3ea8f95d04662c9188fe99ea789c53d23d85af)
(br 93
(pk 6 20 0x4bce2acb3b554d3c76af2ce6c5531a469fef4d21f4b8a7321fef4591ec6f09ce7ae10aef8ad3d954a6e730ecbae72cf85c91a25460dc2f7f9e2c68b23333a5c8efcbf33fdf5)
(pk 9 28 0xf824ceef12d2b11e357fa51606645c9672b339d4d8ee10febc76990bdea0b6fb57b17c597fc335ed4d4a53de46a898cd74ceef5f811333cd3cceef52afc7f07f456f58e19f875fcc9c2e2761ec7aae3faf15039e1d9715c4ba4d2fa5d5fbb64b59b8504f5088d470fe331153d0ac18957088eff07f7a70c11e8b48df49657df966125912de66fd49b27c7b2d26f541342c71eae8cc5494fe77d2ab66e25704533d99264e5dec73d2ef6a5c735e1bbb670bd3ff521c9c578dce7c714de8db3ff84e1c8af86095e591ea644ce1db081ec709b847b7686fab4f29f83f513c878f85325a7e0be134f294f7845429e1d3770ce67aebc15d7d62ae1e2c3f4603a7fa40ecbfaef846974399cd5cfc8db6f733c0ef8dc39561f928e65aed92d7e2711c43e1459c3c10ce279de32b4be3d4bcece7cb5f94f0b6bacb530fc76e7422a174f5eaef3f1c8544a9e11dc978bb57ddb235f92b1b6664b2aebc3fdce5595dc3b6d2d25e900e9c9f91b2db7f74c09fac1d258a96387f4b9cb84edee207854767f9a63babaf5a5c1d0ef85ce7e2e32ba2c87b88bc2f871cfd3497d1f39e9e63cdacd3395)))))
(br 157
(pk 0 0 0x0)
(br 155
(pk 2 1 0x2769)
(br 170
(pk 7 27 0x344cc4e131bf69ebd5f54fb1cff2189e4fe9b2a1ae8b5763a7f4c667e69f0a090734cdcec093f7adc58e7f88adfab0482a5dc9a7c39ebd2016bc6627b2a4370e9f211da5da6753667)
(pk 9 34 0x15e46ca9c3ce4ac962f8dc5797919f55c27d457259ec2657b3c792541cab7bb96abd0b7a999e2f95d366a9fb2d30b9dde8f955bfda4387686e1c054210bc2aa12cb47c5785c324df8de11288814e74b23f547c43bbcdf96abd547a6e437b8a6cf354edc8eb2ab891485be8ff6938299edcb2dcedf4d90ce80ab7c5f5e534b4cf2190eb31284dce38a62f7d65a7557ddaca8bf041197a1596e4ae0f8490e431aea0f85aef6594c7e4ec711aa90a6c2c5501daab96584f09195f366736bdc31ea962f36c7682e1c7e429b9f385ee05971ce4709c4aaf8bd6e7a84a2cadb93d6e7984f5738d58fe95f0ad897ce976381e477d5bbdd2b35cab4b8bc141567a6cccaf2bdee67acdde4717b2a1517cff112bd2ec376938fd05c9084d965347d3e4f1545c616ccbe28f9b92cda4763b844baea9fd0492d112fea95724455a3d62a5e5c68d6fea5bfb9eacfa78138e5365a15c2edabd3fa41de3a0bd444cf178d1f521a08dc7edf2aa3fda9b4f9084ccfd59f4a628dfa53d2a8b64912a355a57a378d3e333f5f8892df4d725827dfa7b1d3fce6bb859e23f77213f0e2be9d3)))))))))
(br 113
(br 126
(br 96
(pk 8 24 0x1c4218bf4d75dce1cb1c69fbe6570453f7d4c847abb9754a5b4b5ce0fa94f4e1d3df1c93c86823b271c9985dd3af0cd56990f49c66caba2578d61dc2150fe223df52ad073ba1ca1e3e6999b89947b768129465e9bd1edda5d113bd944a9df48e445a8046590ed5dc21deaeeba018e866ee8d77ce2a6a538b92ca19994277e098cc85a51d52bd4051f07e2b3896f099eca47a20e52d71cfa82e8dcb7ffab0ef5d329e8f56f10fff587177845bd3bb37cf4025119e9bfef52e97613ebfb4d34909e085ed46a445226c0575c2337a9e89e01df249eb162eb9f4cf5726fa5a27a4d36254f5e4afc456655924bc2f822e84c828713d44511be172f35bb7705)
(br 92
(pk 8 24 0x14d1abdbfe8f84d2edf7ab9da4a411296a1d597a62adafd582d5f992cacba43cab59bd249afe3208f7d5a6df430892d59505cb797e296536c7bd5853865e29e46dc756a2e4333d44c5f2e88956eacd45ebffa2dedf3d78dce5121e6db8dd84732947cf5ea0f05a777fbab5dd2a5d91a45aeaf5b8ed3278abd9abd451b34285d4136dea2fa8aec451a3b356bcd844a5861757eee4ad6288a7f0aba2e3d55b0df5765da1ed72f05)
(pk 9 39 0x257965526daf6f5a7f3fd6643c1d73bd4d5a4595c6e489442bf50fff572a55ad81576278ca5534c9c7f6ea456af0bb404a7c7c271371028ef5e32999a6ef5d096f6991ddde4f34c4f3b03e822577fa979eba42569fd388cdadf95a25774012f64976ab19655fbd58ca13cd87f211fe1f045c94db7a9083f2d2fcec8602996fb52774c973b495617b5291aeee5d391b95488baf6df199ea0e90f3bb5c5216f792b02bab2ac2f392a936c8c92b4594d4f1488b956d7d305c54cb155dcd6ca5ae2c9dd695d9569235c553c455653d45a59e5957c8bb2a12dec92156f852878ba17137eaa232e98d7befc0f13dd595672190ca55a8f8cf53fdbe2794da6bd83222e7741736cab149a97c97f726c52648beed5edbe2ea6af73ba0575646417117065aebbb70a40a45ad4165c396cad2278d72bbf14f0c6dfc924986ba5bc5d21e05fbc93d170bc320ab6c5d5582a257de584cbbb036f257fb4af6ca15165da771617a8ec4afbccb77af6cacdb2ad76496a83aa87f948dc051f1984deadf32da9dcea5d83af569eacf52eda975a49255832c31297cf57095462eeea5cb619ead40b7d7b5774f0bc14883baedde46fd5a0b83ed77b95672d302bab8d)))
(br 131
(br 157
(pk 8 25 0x82536397444ad13c15de078820a265ff122a3ed596971a82773d745db566591abbda3108828f6eac8a97529568fefa1ccb1eb62ba41c72294d5a055f893bdd58f68fb2b02bba60cad2b60849758b5ccc18992078be2729a1c24ab5d6594b5a2eccb7ffe1120b17fcb209a0e3502c5ed70b89c76ba21f1dc4713509e0b8309b7c0f1647b33066ba8aee0590b974667158e12670b7de60c26358b5f49da331daba77189980b7d044ceb22866e2bf112e90e8fa9eea31cfdba90d1cc7b19a3e6ab9e33afdff47dc5a904bba22a554cc1964cb03e83f17fdde8a712b7bd26db295c467959c46682222c9741eca33b2ddad741c0f3aca6c72ac5ef778d26ef05bb9e8755)
(pk 8 35 0x1c9985ec267d591124bda97781ee2a5f58278cb9c77464410bd7c0b0f90c76421109ab5f5b669c71dc9cd7e5c0be4a9e9957b843b924864222bd89cdb0ab92ef0b6502c5a025c994eb33632d7ca60fb542d4ba9e43214cb855fae048bea5248a97109b1d66d55edae4334a11dced4f0a859b622ef4cb855eab34a1e7ad058ee721ca6af7084ccb1f07733d297214121ee29957b851f0a9b627df392cb569be1702690e5dd36d41f213aca697416beaf1ddeefa8f8ab76bee707c773341c9c0f8bfe1690bce5a5a9b6b75999c0f63855db7a83b751990d5e2af97add36ee578cf5c67e7f58ceaf05ef475656e719b53b9d849cdfac27c4f7397d1656e6ae7df5508d122f1dabc0504090befbbaddee6736daf83e43ceb7d37c8b9d7b05))
(br 111
(pk 8 27 0x27f33a3ec71d9e8ccdd2e9b2a945b6170a142d7729b49b6fa8277b53bd8b2c825314c62d416874773da9e1bebfa9ea1f1dcef63c2208907487bc625338280a958e13b82aac837669653923d417d3accb960b99c66a540aaa4432ba7d6f53b807bd4118d5f25b7dea77024114de8ddded2ca53d26e40193709c3a5ea39625dd5f3d69e673b91708207d600facec927211395deba9e376d9eb3949b2d77f402d77de7009b72fa649ab51af1b88beef20b142b2c2741316c2ffb4d8e41f5bd44845cab78da95b57c3153712a91ec7671654ccfe02bac21e21f7704eb42aaf8ec659935cac8203f040954989044c76553296425890f645daef555f2a97391af1b5c083b73b7f1dea795bc837b10eebd204d0ccbe2ee35019729)
(br 161
(br 96
(pk 8 21 0x994416e48c989dc4c1716c775bd8c8c6947739df331dae51d7d16cb7f2472793bf7809bb9dd12aef335d0f5c809082ccea52e9ae27a916f2ac887507bd7412323f24adc265111f53b89df71c62dfe1294f51363adca6df1f80b5329f41f35ca2fa6dbbcfc255ba55f810987e02f507dc87e0cbe924f57e70f04c39eab0ba55bd8e63fec784f5144b69680a0ec7196b4d77912d8ef8f185dae517d33919e7d3196c4ce8d77b92792de28a56d708a66e4b066762e5bcc75341cf2ca0ffb413535d0f77e52459a6c43b65306528eb7dee914a53d02659ec5d317fc9e09d687ea5530ee267514ebccb6a97177d7ab)
(pk 8 32 0xab05bd44fbf4fea79abe83e63b28a7e56191cc6b2a5597fe35b97e5f9b5edbe3b8f61439ebdb9265353c546a58ee55226be98e54f3d72d88a2d713d8e7a33011171132e7f6545f064c92490f2adf5a65921418acb6b9dd5b82cabde0586b899985a9d3283ee4cd90f2e24de8dc5941d4a5d6582eb725888e588bb1bd590a5224e6c77b4d456e9fc7b4bb2a43cd57b248bef5fa22db08cb5c66356e16f89532dfb2a5525f949b65582ed3756774195b9922f8c635df5a033139bbf0126fd57b1484ed713c89ae171a864db3d65cbf2f8531a78d5678fab00e99256eef18fd250a5ea4b67))
(br 101
(pk 8 27 0x138f52f1989eee5fb538595767087c6a65f2588162730e13f38e1f50f624c4cb4a7ab2fab00a8f97810bfe32c52c57701461d6f194f6012fba2e07cefce2a964b36a4b08f8ca4133ba5a27814f585e4e8552b1dc26db51ecce410202b8448ca03161dc3f83abb511b9b66735e702f6527468dd2613b57113d8e8b52848084cfcbb1cea2cb77eac46bbb104d74273d60545acc1f7565d2f76c7b01709d84f01af1caa9146e3345848cbe1ddceb36cc5a91bc2390fa94a63d847ab0bc085f5e5ffd5b8a6967092d02af11511ce5d723d95e04aea2b61fc4a3af84875c120116b3fabd)
(pk 9 23 0xbc53c4c654edeb7d021d9392f4c2772e23e966e4bc76e7f511a4417852cc459508e9b9c3e179c94feee0b9755e65b2b2a178113915f18e3b099ce999c6ee24b7ab9c31439d3330314374ac66f5396bef59bf5e17ae83e11d3088112b9cce27050cc047b59b853f92bbb0387bbdda75c9008289cf4ca05c0a7aa62919598bef1929eb331ce584f21c39e465e36b69957b854f71598cf7cbf69b388a4c0c5f50eee45f5f8260a7ae5bc6226512a56a20f5e3776a43a948beaccb3d8664f07c773b05eee5d658fd1fe173aeca60293b4c77a785a8ae978f633338dc4f756b31134ced7b4eb88ba0a17deb4f00ad2b3d66405af00b534d944642db60db5524902f0a3b91137396f23ee2ca31530f7ea07cba6614f8d6112c92f1b9ca50b88bd4ca4299e388708b52ebd5ce423356107c044e670529))))))
(br 105
(br 161
(pk 9 26 0xe12af89cab21ee5d58e58834924d9480d8511390a77ca228eb8168a09ae8db6bafc269590a8e2ad9c424723eac92a642a98d58ba8b2290648de346b5e6c29426777b2a1fc924a27c7bceaf41cf2478535d56e1c53a6757ee5fbd4677f036dcdf1ef56ee11b5ca21fcbbd59ee3c81fdb0eba2b0cdb6f4d41ffb5d753bfdc2562477ab23b918aefa88e94fab2debf2eb858e9919aacbf217a88f36523cbb834536502099ce39eaca60fe98cb8e9b076e42d6e05bb9be3f8ab75684eada8761994d8eca5212a14928d1494c66469d48d5ac4bf04def086baaf4c4a6a62f2010d1e4ee36b12ecc9a75e215b445c8c7217289c90d075f444724a6723827d597f7f0f205a924636e60ca7d44811c7aeebab1d5fbe227f91cc5ee9b24fa88ebf954fffa016ab71e485624a99211eb7f0d03556356b858f599b4d94ef4f)
(br 116
(pk 8 23 0x2270b4c0ffa03f7c51e705c879b5324cc59a6ff0201451bacd4f1081e7777855955ec6edf11dd9256e7f989794c65384caf45eaf53c5b5294c4ebd83b1f2fd36569ec0e38acee815da2707ca602424570895d47c09e103dda0578a09fa46bfc037f0dc44051f5baffbd0a56a3ebf3bafeed4c8de0932bf8145b47c8a9b738ed4adf53c071c5d1741f0157bfee5debf248efbec75ba304827e915163d8c969957c14084ebdd9825d17994f9adaff71805bea6229c924bb73ce2bf9297f8501f57f7bfc53a57bea2bd4f3e979dd366beaaa0f651097fd768d533ff32b73b93f8e09495fcf5ef264ecca13d15ae9ea8a3555208abdeff29)
(br 111
(pk 8 23 0x14c7c8fbd45b07d3ee75d8ca55eade83294fab2abd13b9cee2ec4c7d6f023a6f1a6d7604aa69bc6bb4dcf88e158ecf527028ea55fd77233a3e6b91a9dcf1eaa732175d5bd14bacd32de9b5fdaaaf32b2beac66050ac11eae14293bcc8ec2527217d4922f8ab9ec499f557b840a7aa491f756ca36dfc49a669cf88bafebdb9c9246466551380a4a958d34f8119b548c8142476272addc11ea8c7fb121c4e55a3f4f264eace5dc66af028a7bbc10494f4c7aebc2b1d8eed7ef1dc9ceb37)
(pk 9 33 0x952f29fea3d9913c84777a8af051f40f0975dd2baf4b48ee1cce553ea01827adb8bbaa02a13854cf593de87febdeb55d595643909c2bb3aa7cd9eb28a7dda70fadec771dd0ea789e44f529bd6d5213b80b04ccaf3388238aeafd6ee25a8ee27abd399d5a8ef9ae55a090a187205eba60771249823565d33fab651a6e102bc6079ddce09f55fc36dcce6d5824deb64299219fe3321e95f6b95676083c4195f8cdda2790e8b718562914765d2185f32df6c2b7698953d2be55995dc2ca788e9f4177551a833820b10f3227a7cce559549baf26e9eee7af7b4c410bc2c44ce3378c0f8c562e5ffa9fed77d4cbbd4f5d20b28948653373d4d77a9555eb7211e858ab6aa7cd99473a64e2e82d3222d33ab4921e250110e85be5329052d342afe7214b4d7f3947e2b0febf199d5a7c763755f78d7eef5fc3f8589c87c12a9fe22fa47bb00b840aa9edaead32709792487bbc4475624ba07b881666e109b4d4f7718fd59dcd4855ee103dce77532df7121e330205bfc724959ae79197382d36ca97487938ef2ebab164172488a651c6ad3fcb17d4118d3fef8af194c115647551edfaafb1))))
(br 101
(br 157
(pk 9 30 0x446a45719e40ad2d0fe9d21e0461952db14c9f820b1f83e30e7f1c8cddbfe00b5f3ce779fad9062c27111fbd62db9c1602b21333fef3e5c00d9adfcff504fe7b9deab7510048deaa6e481434eaddc232ec4daf8ccbb05357381157663f5ba7f152774bb550c82223313bd55423ae1c576a502a60108f9e66ff83484eae2c4e63c7c43050982df26b75fc5f21e044e8ffb9e3d71f95433773b09cee02e38742ab500a7f1990f212a85488776a7651075afa206b9cf5b5d0f110341e06c1756739b60ded27c4588c1916a4fe55b610ec35aaed6b90f4640dd11ae66ead05a2ee4f9abb466ff9dc8d7e250c9338be43bc6bf9d858a906874820d513b4ee82d7689ff0d3527035ff099e7d574528f6ff1fe04ee823383c6a13f9e82878457e628f8a7a935139e785908a6f7821155e211574ee763c6ff3cb2c2592351a894700bbf1506483dfd4a1a4113e3b291a2ad3fbcf3b076ab33f8d7f03b3e56a563c61d650158138ea89e43f099ea77960b46d8698bcf2fced1b6e3472cca8d474b7a150f19443cedeb163cf51023df1dd5ebe9)
(br 161
(pk 8 26 0xd73bbb6ed3ac1f6386aca279e9894d3ec64d73f3bafe661e85d8a2af3b841ec8c2d5fcce2fad589e42e1c2c4c246591d97ab1d59110f1085aab873b0875c51eac1f3135797acfe3a273bb1da93ad2d2315243b9cba27b8433135c6160d1d9e65d6e2e8a2398e989a89815785b0becb62930657f0890f5bb936b5c12af5fbd11fb8666217da9e8c4b2eac8f1a074c65eb5c25e49fc87a885f456bf5fcb7974296fee1a145c96bb612b7228f6c736832f2f413168eaed3b4be394736dee6a8d068104d9fd4531d6f51eceddae4afe23a2b8713c27bb4a6dd411651ce34739e7c1da3cb40b07d56667711ccaed228114f5211cab3b9d66a768e65122b7a03c2528b6452ac1f13c6ef23d54cca278a935af00997ab02dda371ec663f738d7ab07d57cf)
(br 169
(br 151
(pk 8 26 0x114ec0a7dff80b04da6a017a07c5eeb31e11385e66014cc443d051ed2d06a0b52277fc7e252fed0159ce1daa3f0bdd6ff00b7f17cff1ec7e226ae13383c3b7fc0b6a5140f3d13bb72c5ba73e5a0d03d4abb44e678f8763305e7633050923138259cf51c02f747b7bb2cf20fafd047e2776fb781df176daa1fa29c3b507604f2eb1d6f4fbefc227768ce94052bcbc7a6ab5e23f3cbdbd4a6e2ff757130617eb4eb47c27848c46e24e7a739996e6acef75305f3ad57711b89fee48157f28b9e5ce26aed58aa501112899c7a8fab)
(br 116
(pk 9 33 0xba28e3202857c5260f9921697f46e50a5ffe83142755211c0ab8c1d42a8a320df8b1e342f0c91f6d8e48dc21611b558ca7dc3a151b6687916da1741fc4ec7e26f6e5fc238f8a383e0cb1e0828d9d79a82c2ab85a2a26d9b4469c97c62bdbc1929a14ba2efd1ca3abe598b4352ec62a15ede1d7a00a3a34884eb3621282a193255a0b2342892b4c41968adc6e23e3a3e7a5d2b4d44d291a12513fc2d2325421e052a95fc20610a9eb4656e42c64ee4e166ba4e254a62a10fe8f8fc157a129711d4cbf815129ee12e8dc76128109c491bf087df8494abf4ba3e426e8536c5db75687f3860b44a67f8ff22b5ff89a2d4a73dede153ba9e7fabc6e8536cdaa53db1d1f472f800f0dfadcee0e81e0546dfc2446372deda974285befd5a854756e8d0978a2ccdb7f118f9f5b6c72fd54c40c8546e6d1117d1a879fe5924d7ff7)
(br 126
(pk 8 23 0x4dc4857a72eeb76c28610edd6425985ee427857b8be3bb6a354ad4e23bb8c388bd1a0cbdbf877752ae83fa0876269d21e3087aba851ecab629d5ba8cd8c94c2686103dd59546b05718ed4a43f547277233d718476b14a61fcabda7b7cb94a1e1ed46e45bbf1a79c222f8742b7245b228fce2663b47d963d85a41a7bab7721e422a0fe5553c3e1eb841f6a8fc8a5319a3e133517d3aa7b936c87a5c087a0243dda7563547289783ef7726dd782d67)
(pk 9 29 0x6627e3c3cfe70978aa3f82d3b658ef1f5294ca5c7756758c4a2663143ca7a133c10a7bbc121e3b76db0adf9ce176bc9ee1ff54720758ae8ee63ff02caaafe23e1756a51dc130b4f1cbcc14f99c9fc3ad441372e90a7c152e23a370fe9f2288967c5a9c61a794c6285db075aed846ae14e854f267075ae878eeba978b18d78095e23579453f8fe2cbd6e70277eaf7255a37e2384bcec8fe5a4cead747089e5a823f76db0bb8bae18adee67070f7fc6184b38546bdd4a47338ce93af6a3dc5ee1e2ccea509a5a665ba12bdc28560b725d592b2cd0ad487e876154292b47d04756d55e2f4b5cb84a64224510da8eaf9ec9683b57a33197567f83e530ffc4264685e8d0a13c29695e5840fea215468bd96120f84d92167aea43caf288b08899e6485a253fd9612857081eda6bfb9c575c9b6254ce04fa05f2d135ab416a51d22bb45b298dc7b7560cb9095f412de137e8ef0832a29304c1ec71c84d74ead54ce6d97f6bb85dde4cb2a997c4256653198f60223d7a958bd))))
(pk 8 29 0x28958eae2d04868f8a07814fe87458dcba3de70988f057f7096f03d4fd7c1a6bdfb2d45c8952a936c053890c8c1a652ea9ee19f1962f98f56870ba6bd59b81a8fa7d04d62c894c5b713991b162a58af9196b651579a21d04b2996bbd599d26b7618357e5e73a7ccc6b91199a8bcf5952af551eb0209f1cc56d7f3376d6e2f756e13851f2f90c1df3c01050085f1ff3c0519744ba464ab2a9eabcd7ab3879cec02355517c0249f9e3da5ae28b5fc149c1551f7bbafa7c756a1dc5a1482ead944e3d86a443b7a6635208ecbc14464cbc38250784089b7773e2f08cb47bd84e1d6e86970be9e0d4cc2f7255d7ccbe1c17c9fd60b5b44654c51dc5afe1c8eccc86e147dc3b1f5cdbc33d6152aa7d7f3286bcf0b))))
(br 97
(br 161
(pk 8 27 0x3bccbcb7b90e771a6585cf70e8f7a2ed8c219cc2394735c090b26d132cf49419bd532eac87631d18d2a7bfd05b8519a88a6ce189dc4ae8db1c9d4bacf32ccb62556890e0b3bb934f3d4ff9486849c74d785723bfe808699da206892edf823974344ad47eadc73ae19c982cef6735d9e63811882f2cd7f7149ba9759667f56ca06a65ae25659d58ec8eef67996eaceea782fee8c5d294375d2de31727a07d9c8fd5926ca468757e37e096c0efd20858c49d7b3abf3c03c22ee38ff01499ebe869eeaa757ae14a16c4ccead955f9e956ed80af6d72aa1c3)
(br 165
(pk 8 31 0x1160bdaba6a8f83f99b5b53c0433931750a1cf78dc99912bcb2ac5db8c5d06956079551f4382a5d397b1a779745a2568521436fc2e9d9151f5b98bc6555f95613658cc2e06a65944cb1bb176168615c6937aa317c7a05eacead0c2f49b3c1d97aed3e0b218c40bab074aa27f3dae154954d5c25917d262ecc1a175dcbd2ed0ad7b9e469b93ee11d84cf57b2e8cd0ad3123d9905a2e89f535e9e390d04e865203dc2eafcf1a9ee919ebb408480664e2da09999c3ea552a7c1f70e4bc25ae2fbc6a25da9ebf0cc2609459c7a9783a97f45c47ee8d3cf7a9241d330bd74469dd8a58a052e8a8ba1a2ebab5119e512322d83467719da3713c7f1de6acbeaeec3b5522d1f3875d0113c5ba79964667b5dee278480aec0bc265b291f67d1)
(pk 8 25 0x174aa5fdbe1986130413de173e66fc245dcb1981ef51d5aebd43a65a1621748b8ed0c5d028cc2fbf2fe4c862f8259caa42d378d56d730de3463cf13c4bbd73d446acb147cf38f5603f5c3dfaae30749255218ecbf46d32ebc62fa3744c341698b620b199219190bd5d5914aa43995a2d72c9c92e89e5314d958e1d47685990f60a2ea281717bbd1868ba4649165ad91dde930ff621a432899d962fbcf6bdd8ba8299bb76b45e7835eb0278de28cc6bea5db111a04ed6e312511a05020146252a9933bd940ba35c90298adcce2a13c6db5b5d2f88cc5debbcb00bc7c8b84cce117f5756f18ce05990ee7f1263932124f816b6a5608ba1f1751499271eedcf06a9926665da340b958d426332e8bacba2344097532dd45d43baf0c8d38f241abb85194435dd7f7)))
(pk 9 36 0x24cc36588db7f467bdccc22e04532af5611dc8a6029f6abf0cca64725d9e31cb08bbfc97bf18d5f01f3ca798fd11a7a87afe02972e848686224c57ebcdb5fdb463b91afb83a12f3ea29bd52ef7234fe3513074335d1a856d75e7835eeafd0e0f806642a5946ffba19085d2113c6676795fdde47474caf3d7b70e83914ebd21e466bf6189fa460c87b15d4b9aaec867e12bd4c3530c9a554d221ea6554fa5c0bfb8765ebf83249efbd71c2f06e8948a60be07cf2ab1da366238491829a466691dcfef5010d5a4845f7a9487fabe55235fbeb446e7a2294c5b0751a56e90a90e8397ecabb2a91f9e3b7e7b683bc70b1b75e3505670a419bb63db9c8e8fbab3b7a90e18652c5a80e0c8c3f88cfb85e45c61949f832373d33cda7214ef9a7cf7703b9d94b7c1ff70748783b123bb392b32b4e18fc2fd10657e251942cda373d23976aafa72f52333f5c05cd585e39d64577a7cbcce7f93e2633a98091cbfb1d0f0bccc8c85fe79e787c994619aabdc0b49a1843d8e905e55f3f4484a46e0a50f5cf3d7ffa317230cbde78dd7efab30d3eb3cf40af52704ff3c55756671492b19eefa596122f3951))))))
(br 99
(br 121
(br 169
(br 151
(pk 7 18 0xaf9a422733c3ce54cf2ce6ddeabe72afe3c2069fb4cce765ec135ef4674b748d23f99c4d97dc4ecff999c87ed34dd7877663169cb2f68d4c7babf84bc55f9b06b48151d3248d71acedc0e91d16cda2533a733397)
(br 116
(pk 8 26 0xfd765d3e2725f8992df2137234747b014daf45d2f0b463e9451ea7e14135e8f95eaa17e460ef12b8bda532f55e9fe1042b7a69b48c0d5e2501e190beb3e481922e2e91c58562c28af37e2074baff118b42daa8f55e7ff0a99340e8768ffe270ddabc5be7598e8a7dc7c7b04d29a69511aab856f4f2cc5f0654f03dc4ff6380e81afd7f235d2fe3e13aa96ee2854747b03c8e55051c496bc5fb68b46de1393a82d5f937aa9f1d8bc57d2a7bee08135e1d4af474f2cf849f299e91e91b5f64a936e323da6af9ce4acdb99178252fef4b)
(br 102
(pk 8 27 0x99132a63fde5a6d7717a9f4d95421679aef257638beefd2599652e17cf285a78af3f0fc9c77c38bb2fff16dd5bdd412147c1381afc26575991ddeaa53cf69f20cc92f8e4d4f8ec5d0ee6cbbdd4cafd731ec851f1fc01accb2ef330ccbba4355ff3796019fe4df24f23365a99cfbeed32c64d9bd0ae4a5e6e29a6499679372d579e5eea7cbde96a8f657efa9fc26b8958329b926de2f77973cb36a3)
(pk 9 30 0x1f81d9fbd60c1f416f897ce25462fb2cceb31922f0bece8f12ab8675723e54f7b76b8f59e298927a258e7fa3c7afbe29ad336b987faf23cd5d20ea58a62625abf7c9b6495e4a058f336d13b608957b4da78af1d4937e5f89164c92353f2c79234daa8a7abd983f57d30279b2b8eaa64db88965afe2cbdd1ecafa7f08764de99f12cd79a6d4b56e9fc4b321d48c4923caaddf625192f3ee2e84af2ce6b8257a7962f0acad3485a4ae37094194cb063a9922f97f0a57b2be282d242bfb6c43662cb3cd31d8135faee1d045fa495f48cf23699f81d33fecaf199b0b6d2d1295d1e09cacda7c4b33c73a9a3479e4af32059af14f4aba65ef962e894aed107d3ee1c7efb4db544c1d48c6ea6aa4cb2ab8daaabe9f2ab5ecc215a5d7bdc4a47db094c1f71679c39d91f991755cbf8b4336739d4a8ea16b555e1bb3cfcd5c715cf24547e91d76625c10ed5e5759a6505a48ea552ba2cba7ce854a3cd35eb315f55348f2bb171b9d91e4eabb2acb68b06ffae1ed850a7923e24d87d32f79703))))
(br 154
(pk 8 28 0x570ae763a9e50a43a758edf5583a1b6461342b6aa15952562519b9369795e67c32bc960eafd3aed19b1c8486cadae9b7392b550bf4c57b92b8b53412b9fb09eccd35d19d9e990dc37821b93a69dd32496c283276dfd1d1741e2ea309db6f75be3d91ce2d509cec7e61bba1f877847dcc97e4ef4fbc70bf4c4ac1ddfb6d6e850b58e2f4dd782c956854d83ac73b7d8fd5434db1d89516da6f19fe0c909dd7786e27278fd3442dadf03c35f6eac8a55098cd7333b5e5ce10684f70e43a0e079d6426d3fd0a9d116fa09e9c21b340d271341a76ed1b9b61d10aa8cccef720abd6e5e17e9a5fcf)
(br 159
(pk 9 38 0x1ab6cb21e2ff3c0d6d9dd01a159c98ae1e8f0743ff08aa4e37276bda65799937718caaf252b8778c84cd7a784daff85a62f2b84cce76a7b5ccb5f9b83e34c6e27532b9550c0dd51ff37af1e7b3c37a7999f807f9e624270a1c6e53d35def589ccdc49d131e49fc39c2d3df2f63f528dd96384cf1954caa2799c6fe7b7e68cc8c26a7abcaf8604f66bff0abc8d71b5c66a799edc14ebe7596796184d3431afe24db56439dbc3fb7cca27fd83ef752caa90e3732b7c0d27c735c6dab8cf65b54c73ab1233c8344a96a7d741ba69b454b1df601d3cab21c1b369f074620d32b1dc930d1a3a76df709c9c2aa70f9ed30b2fc6e12ef2acf2466243a7de784c4f3ef4cabd597e11c06018777fe786ec66c3fbbccc778759e33f849bb714d37d58162619b388fdc33df3c9ff5714ebc135d09c37498e2799)
(br 164
(pk 9 26 0x694289dc3924ae678fc12696fbdd4c965718d3c0c5fa6f599736698fda5361a2567abf12acd3ed7226d32b209d642af63965ff139c5b79924777a7de5ae72775aa169925591c9f21ceb392ad1f3bafe280f056e4af8a2ff0e2b27fbc3be231cfcbcd7f77a164ea77aff7517e4e3b6fb9ccf598b2f753c8ed3a222b13df992ef1f936ab0d0bc1a2c80c0da7a355092389dcd83feea85324bf252357cd1116da6d20687565b8a3e4f428937b232ad4c3f7a3fd5ecac0f3126bac5b699eb2ad2f232ad21bbe23e459b6c2df3970ec30efd6079eb4d5e254ac06919fbbd7f3253ed342a2b2acf2af2f14fdc24cd26cddcc3f17e7a7612b9ae355f4e655abca7360d821c3f13d1fabc8cecbf00c9ee77ba9b4bbd9fe79960c5fe2cb0c95be4965afe30cfe6a64b32bcc7cf3b38898befcc96b97e8d8e5db7)
(pk 9 32 0xc54f4cab417ad6e9b2a89daa27ad5bec36f1658d3c43c28c72c574f9277ced2b891ec5e53c8a7393b5d3eb70590cf282f5bedcb175d2b8adad5b6170e6d5ec66822f3ac7b2113dce55bd68e82dbe3b9d06fa5debf96f42a7566fb0917f561e4c5aa7f9370a23a49bcb34fd8ba927567b34ab9cacc5ef42a9899e7e69fd96f429d6421b939a76ac8627afc16cb17848f69f3d9a0ddf6b72b95493a4ff117389eb31db7c5e9b21a75346eaab4fc309cfb5d08ab99f3233849548e3d80c4f2cccda609d26180c25be9a5559a984719b2978961a2ad3c5d9908569624e41a8f9b53e9aa78bc0ed344e834f03064f5da43474dbc8717bbd55d5a6518196919acd86475fcd306a6894c9d4034f89225869953de71c29f5682a780d34eac4b4834f4664b03bcf5e3d31cc746e4a145f77aabab09bfb77e3a594f790074f8263918345f3ca157f77a08b573196cc4f119395ebabf4cb2f8bcf)))))
(br 127
(br 95
(pk 0 0 0x0)
(br 154
(pk 5 14 0x6ad5ecd892885a0d2eb7c1d115bacc5e97)
(br 97
(pk 6 18 0xa63d1ca9c9afc51120b3964733afc27e4fd951da4c26425d21ee1c3049b692d71440c150933afc066a0ea3d2cb9b5d89f27adf9541f41d8e5d0dd2e2b7)
(br 131
(pk 0 0 0x0)
(br 194
(pk 6 17 0x34966a72a55b8cdda371977e515bb569e154f66c3a1a818a97394f0d7aca2f93dfb0eb4d3d9b5d14df65d625fbee5ce7f3c5edf)
(br 161
(br 85
(pk 5 13 0x765d368eac77d9bb75658484dda7a663de111e1497039b3ddf62a39d3)
(br 73
(pk 7 17 0xdb7aa16fc2cd314975bdc92fc0acd5530bf4f7b9db6c755ff0f719ab73e51716fd53fee4c2b84975d0a827517530e9e8f57fcb066eacec8ee163b2a851219945d4f29eaa29e393feae14b0270a97096580d4f519b)
(pk 9 28 0x25dea49768350709b1dbe5d0c79cc6ada103bc397f493b2fcbe4b9b29e7edf6a36b126f5b12d2f950aa4c4eda6e4319b074b87b92327a65655bf6286619b2dea4644b11fe4ee8bee54f4b9378c93655e1c53ee78748c53f3398b7da9f3ee7a86afe4dbe41d2ea5fab69ea8c4a5329fed4a5c70d5d8a5286bbd7b3cfe112c4c9bf51084c93ce124ea7ed3654e5b626d9662591272b32b933cf32dfc4db5122e91c344b24b9851e9c9945412e4a6f550ac265565b934f849bf51fe7e9f53d2e4dc282adb70e6228cfe369ea493651314ac5370a5cbac70d09ca7e786676bd650f972e1c5f32924f9cb5ccf5f9ebf80efafab63215719464a794d3ec719efa9aabfa5cd8259dcdb6dbed7170678ba7df655bab351fc2e3330ab84969fc6adcdf0ef74309d836cfed4bae736d8e0d5ec2a5577b2887d49b1da561fdbe731e18e666a5547afdea2afc60d3d6feeac12bfa517e6da6df0cd888d36e426d1897a14fd4caead8e55428554f11b9256df69f2446931d)))
(pk 6 22 0x70ff6f74e9d90ac55dae4a6867051f25f1ced3558a5d13b06273665afd549bd56f98b4c6acdf08e4aae1315bb7e3a7cf9e0eccba596a6b194f8fd6edf36afc66ed2e8bc7b69bd)))))))
(br 151
(pk 8 37 0xe1351abd5c9090ea4d3643a15347aa8d781e14da6dd34ce83a7cd4879cf52a4333e7d5c8a37b39f898c93696fafca4d075ecce0d314eabd954f866e106b5d27aa1712be69f934f5e1f71a7d7ec8630f849e29a4d9428f0bc918e1b75edcecabec43cccec5bb5578553662f7738fd5492bb0879c96f2d83ee70a90b3c35f911dd3362886924f2f75d91b8955365c33210569a089b452de4ac4a678348cf2d49a986f91d4cf391991b2d4cb722f52dfbdc4339abb249eb550a977ee056fa0b4c9cb9ee4870dfafe75915da7aeada7d48734c75073d5cef20fe662780d21c4f219e454a8b865cb33d198291d651e49e6ce1b87b6108b508bb1235d99e3b022f)
(br 113
(br 169
(br 161
(pk 7 18 0xcb47a32667cbc9748fa50dbaf43c958077e0aa582d39251cabd44722aef9443e29cfe018fd4a7af9010a92d08abea29b26e3c2a4ad3f918ad487899be7bf5d44a67add366da3d732ecb9a6bf62579bea5537ba9e970d)
(br 126
(pk 7 20 0x8f6d89a5d32ed53c6edf3dd6f096cc375f8b6df714997caa5fc10dd34f414026aed1ff4f02930bd3bb4a38a894cdb3d232b32ae581817c1844dc897721d487894d41115ff240b5af560a806cd9512af74783a9953dc3a4d057e5e1743f654bcddbe4517c7b2fdc90917f845d031ec7c2daa8e26f2e2ff8916945517a6a9493e2729cf2fcf603530d)
(pk 9 31 0x43ce444922f973035ba3c2ef3cb8db4ba32164c69e01cb0cee7e4119537b80944dbaf709c2623b21130baf7064d057c9ef4aa7a5e6cf14ef32b39428f93533fafbc667f172af4cab6f53c7ade83a930fae79784d399b57a7c3d32df7a22e67110aa3cf145ee489154e4aab9d3a3b5b90faf10f0ad5f160d342f6a714eea3a079340d320bdea6a6d6e274cb894f07c1cc4e07c492c4da7a56175ef112bb31b73264f0e424d192f55442d4717a3a87f17dee99df37175dee1451ec7c968375d7a8517d1f1d914aaa7a5f1c1ec57c41f3241cd628bef74b8b61fd834ca9e7b29e17e9b5406b738ef91fce6fb52de658e0ff4d32b74dbd0ea7b533846497a3e04a7b8a3e72534bfa7a99a8f6e101a53c50d32c6201ef59afd96725569bd09eac0d1a9c25f9533df29fc0d8f017dc36f929a96b7f9c127894c251ebf65bddf2137bbc206b3d2d151c947a89abab7bcd9cfa63850a69cea6c70f662664e855ee2673b926ef81a5e6fb5a7c1)))
(br 161
(pk 7 24 0x18e03313d738efe483e241275d325bbef74c71fe030ae998bc8f27b034df03bf34f2c63aad3c513d41c12219e9fe9bd6558f62609b9caaf93307b73d582677e3f0e098f9e1531e71cd133129755f6e1e54a33df3d25b504dbeaf2eb1d39a647f8614bc27ba609c63d8ab330978c252e3221cb44ee99870254301e9a9e2891130692df19e343d6e6a3f210200efcb8aac79b)
(br 177
(pk 9 28 0x239e5c132fd6d12116ca7df8fc1aaf3c8f7fe07fc2f5ce433ad4f16cf14ab76aa9da3f6fa6c86d4c645b579ea94dc28ba9e796327cf3aa9cea63dbb48a375b8f2d313528fef61785fa2131ed4a27849a204a2a7a6c1f219941a991bc7c6a791ae5c1c7a559a06aecc57b3ca6cca4509a6a0ea51a3a7972e3b43fbffa63aabcca37332eb88ef338cd1eaa134d1ec594b80be54a03090fe2f945c4752e8aa6e0dc70a25eb3528f6997ac439a9cc10030eafc9e70b57392d2d59efb1c433d9a5d345543540bd4125637d305e6ba32ee2ef3ba7f83e3f5b80c55b920785326a2183e7a2c35e21e3fe0b4c5e7534d359257c9935eb7fc1f5ed2696b191eb27895d38412558199383264063a529eb7da6995b9b86f8e2883ad34d97385550a1a05f031206aacd5be69d9bdd6e9739bb2d58021a2519b1c7b22a0a15c2bb0190a1f01c766713712a28f2a9c22607e5c5f359b052bc23ee679744a0dd758e9901090286fee5ebb30cba775835da0cd0881586261bcb8caa27be9845a64ddf5bbb57649a9954bf65195779669b3f4476d79966fab)
(pk 9 26 0x2ee1bd603e062243ce956c72195ef5366da09cbb4e1384e75d0775f10f10f687325269731c70f2175f09826e4b96c29304dd94bce2accc71844d66c923983e08bb8c87a1a5e117208ba1f253908f8cc66ecd7cbd3213ebd2e7af87441fc9d0f9ecd31d669a0942a4d7e1ac652f36a27092cf45ed419cd2190e8272ed099d8eb324f5aa532ed638cd2e82d55b9c83ee7df0ec45d347bab63dbb3ddeb6c2129568628f8c132a4c57f84033d7bb9e74325447f305612aac85466ee08cec4c57c5df7653e40a3dc70983c55aec7bee079888a1cef390eb7c3d55b7d96e484d45c032efdcbe7083a8a1f32535be51725eea95ba839994ba2a54f29914ef4d6f995eeb1c8a43a9784c4c72fa3e11385b60c856fc34226d82ae486b8c29d11738c25edf57a69f83313ac9738a90332ec50730177c7521c4c51e1385dd0c9051fc7ade9780a3f3fc061a65d12e31a3bea23397d30483274dea3e4529b0d96bf71353b57435825feb34f7c394cc15110fbb3d67a4547dda720f94505a6ca015466cf5d7a5fab))))
(br 101
(pk 8 34 0x18b80a3a4ac3fb9c4f155cabdf657ec2ca8e574c7ff94c13c42d47a3e6325571331f86d01a5a7df6f917d26472eb88fc6e8fafe1aa7a6a74fb15e0657fd887fbb853ea2e21e56c03d13b42fe7784f262e8e92dc64f35e02f0e28baebd53df604af1efbdb8ba7dae1ed1ed02a3baa42b867f35447af4271013df9e68f403a7c1085e8f793a472443d1ef90adf9676e68f0d781845b10f139285f421d408f6fec706f4f6a94c8a7a5c3e5aca90b857441a7d2853857a44ad2602b701a947a8eda0132a3a81be7dc4221277687f10817b88668286fa8b77100d5f3a7d812ff6285a72f75c3d1d69f521cf25590e5c0139d2977aabfab0755565515d989a8eccf)
(pk 8 47 0x422e8e56feabf6582abf61a3acbe134ccd95d2971444c0a6934fad78258ab2d45923d409787adf68f99c8ebf8aa5bdc66cb096556eab0477bdb7927f94d8eb9e6f87a73cf58ea7d660972f1afe8fa9e650497fbfd3021a1319954ce4747a59eba2a2393f5bbdc94c3031d812c4bea1a77d7a3991c0d9d0f4377c0d5585acb710999546640122cb6557b0925f563d5e91d332ebab5f986260155adc062ac2b6545197930357ed4931a4952de40ea7dce0b41a5d19a89864a4b0cc1bf63b2dca24ed31c2a23cdba5c766b4a9901186530b4aba4baf50ab1fab1eaf713d8e8e99486b8c7699221c9106bdcf2af55714b9a987d5f245555afe2ff93e519246d2dfab6791e5cf22c43d0206fdcd1c9a2a262e2af30e5dc20308e991a6bd40baebb))))))
(br 94
(br 121
(br 164
(pk 9 32 0x3d40aa35c8487ae506e6f1a692d7f5e852e7955b95eca5cf0c3f5edea2746a13d42cbc3be1c6de7218cbae0a819eb3216f32d11fabccac713cbcaa9ac32642daeee3cf1242a76557aa6499bf2f186f4940646d121910068f495a69055866daf4c80de9dd1ecad127113059c555887e17faacc8df3c95b8713d6e0b2190a65ae6ab0c8a436b84ddc73ce6aa30500bc330d0a64bcf4820ea2b1db1c4e2a556990dce3dd217fa9c44ac14dac74b84b5b4cb9cef5ebf230d0ec6543ea2dacc76a791a2cc425434067a858f63d9f248fe29cb8a7863d771abeb4a3ba180e323e2a5458f6537acd2cd34068e7ce3d037cf7595e0b47c9e2a898114ecbd5e0b6b92eaf8870c260a6589fa41ff1c02a1268bfd5732590ac4f50b692e7864e55f1c5892ca613aa8f658f4249e52a055ab32b8b04caf466cc3167de530f6ee12b125b5ca71819c69fea3baa9c40a99abe71278dbf4c3b13b28f57a03648d303462cfd504ee9a3b0feaff9ecf)
(br 154
(pk 7 21 0x5f8ed3a64925dcf41327474eb6a9098e0d829af55c6850a99cf4bc7f57fcf78dce71b98cf450cc4a5c5f07e1a333d27919e35eccf13ddc689bb9c2a469d3ae644af5c2f4b1dc6f8e79e12bb64b3baddeb1c4f6bb9c1a9717dc9eafb3b89dce7a7ee22d8cd8e4ad6e7fbd6e7154c89e0d216b8bfbe4af95464bd3b8e70d8e27a5ccf67af034e24fb3)
(br 159
(pk 8 29 0x3d433bf46f9e27cd92b7784d8ed7d205875121bdfb1021e761736ee31078da8633f0c9fc6d9b05db8cf8f0c75da7c63105979ea29b3d96c73ac8a27996bc850cba6fcda2f87159f5e32dfc438607accc977adcad55688c9121301d0b14b4d66e24f19e855fc1969a95a2abe2f82d955ba369e6bf8c0c349d4ccaa4dd3d1ef188acb73067b5d951a32bcf64ba2e66ce00e6ccef191acf68a311ac4ee659908d992fdf0bdc82dadd32f198ae31ab3fd0a12722f59a99958e83855f51ff360b21b1d86f3c522791f10d)
(pk 9 34 0x26bdc7cf479244ed3538cce4db6f333496c62cf52fa9ba15669f196bf4697c96671984b0bf5a12271e793979e7e899c6db6ff503b975e3492d2f0c6c50be5b59a959fea58ba92c5cb711fc47b1df53348dd0c3a94b0c12388933d8924dbc53321894c33bcf535996c6dee2c78d00e141785bf3c3fa651d5338c2b2f5216c6f62b0616d9c7ea5782f62dbcce358a9f2180c660f4c24561bd0ccd3374d99e078251594371d65ec90bca6579c58b551d73b7ce28ec93ea7dcfa0e693309e1467e1b06d179eaa695793c8d6924a155e6967bb86de3adbe77e2d3323363b2d3e2f3390d869b3244f131e79794de3465792c3926fb1c754619cb44bea2aa34dac48db732867e79debd86290584c4f2f720cf6531f48ed335a57803e30a2ea2d83a31992cc49feb7113903b8e2f32a984cfa91e67b4c7b3fd335eb35314cbd8664a0e658d2b49e461a2a8df0cc54e40dc95b88a3d662f0bddc9225068964ebd9958be67d4d7059dd9c232fd300d8e556782cc36b57bf539724264361b499e67a51ce58663707358a13725360d15e57b690acf469fe8f807324cf24d4e3fa84f8a9c664b113c52b5acb4f))))
(br 131
(pk 9 30 0x356d9e782c4a6d80adc5f0b7d5a64881282c65f3dabbccf8d4fe05b6992ad78d88864c228c923d644546b1e43dae3dc702c4c2fcb97e1a671e79ce2fb53d0109917ae724513c7e6bf0b1c0193119c32d0bda808be67b9b9c09fa287bec0f5b91970b5e6828d7dac7c2adcc9ce10ffc5b2ccd2e1316dda91167304ca947d3405e116e2a4dd943fd0fe1c46299be48a9f7083a76077edab1c8ba789de785cda65e37730612bf84c5f230291931c24865509b5f1d9dc8d7f0289f9a020b0ecce53728f599b627008efcf306aa5ff1c0b82156a66da0e3313c0b272aa08d5b1dfe4fbcf2f88f8b7f931194fe9a8f436a4bc5cd8ca4de3eea31e6c54724d657789e83c54a335cc5b029d589b56eac73fc5f07caa4903c8d26440bce477369850752bcf4280c0a7726e4c662573b5d112644340223ae05816644c91d252384290293dce553859422ccc0b865cb32a9ab1a287fd8ee97273455a3561d02e5a028a472aa2f8177e624df3c292738817ab6890b51cd3c466c1a3ab6bb2c44a52e99708941af1bbfe4cf23bb)
(br 115
(br 105
(pk 6 17 0x1d4f1b957bfe852ad8e63bb894dbf48d73b9081abc2af4da6770a0fa9ea6d13b90f40f56410b3d4943bf0b1d56325c3a453364fb48bc9b02bdafc2594658f)
(br 101
(pk 9 26 0x1a58e3ab7541c8af582d4a331baedf6210cc2d95095cd9455e269279c31f067a40855778b1544c0d695fc2627acd2ef3c868b111944ae6d15f9482671e19a6398ecbd5872f41a3bf3b1c6e13f9e2dbec1d0534809094d8eeace20682bcf012722cccf3e15a3a8f3cf8fa683b5e26cbd3cbf0ff14c55c8ba88b120641bf81ac933c130bc21365b1c453339c1b5a388280f45f6370340679f0a45f24c9ff802459cae1e12b747a7f058b6274747f33f85e847435c7192983a477850ac3314f176a4337a0d23bc3e786e1f2affd94a97f3df3c1c60d06f15f16384c7c151e9542fe16abab72337383ab984c58e4fb97033854a9adbd6384bab16dc3a57c47d4fcf2104818cc9c179b9b57f632c74e81b66cf04834664a81386894bcabfaae1c840403254958850d2f81b8e8c81ab75fc1975d63c3d034be27e22a9d746bcf9354a54cf1b99f9ece091aacff20344dfa5cf3f2c3ac29e781993a410f17394dc2026486b4b2ccf4f09c3f84e9a0b5bf099c6ef3d8e7a3377f5)
(pk 7 25 0xb174fc99feae100567be5dc0181f579e6de0ea4d6eef17dbecb06fae93450d324417faea85e2f8954f65dd9662519b2c262fb2b8516ed21b8e0663c5ffc890a473a594d1148274eb9a54f4c8484cf9c768b39ea069cfcd78ca0d97)))
(br 95
(pk 6 27 0x4b396384cda492121e7cbd0192e6c4a2711736e3048c770682afe14a7d344e62fd5a0b2b529acc9ba7b5dc2d30a7cf4c8136a058f)
(br 161
(pk 9 38 0x3ae4f5b8deb3d7fd39914a666ead162b6cb42b870190f73928e5889da6f3c7e9318a4866ee7aa4c4d2e79e03756a52ac4e2788a5f9ddf66d49832031f6d44e7732cb94c7e6e5f8760ecbb97fc3a8986f7304d892f07003648771a6e1d4f60e30644826146dfea15330a627920cd941917d308c7757ca0e850ae58656a1da984d62baea157b36469e992f517c264b3142848d50a123f7afc9c8563c773d2c513bf9e786a24cc5b45854c5076ea52298d4bf8c525a941f13cdae6cb371aa48da249b3a9f67e1f6d66d96494529f271a14d1720fff310dd4cfb4dc7bbccc2d94842cd8a54fab0ab4c8f17fd4f9bd9a941ca672cb53c92dd5ff6f91d7a7ad8a8f13ad11e29099899f8c971985f53072ca53335c6f53734efe25c742dc784c4d99af6278bee4bc6234f0dd8e39ea1aa989753f53bcd89ea7b4de30d1375a7561936f5cf1b7e526494698f7f3e7c6ef2b4a44f3d43445968f467a95a64894b95bf2c72b54f47bbd18f9324cd733d69bbd7b650492ca5e33167063cea9c6c4970ecdd944ad2ccdd5b4c3f98fbe19bb92e260efe5eeb8f51dcd8ea4656a6e9e4dc29a7e30694a23152b7a2e853bb1fe40d8fe1)
(pk 9 36 0x734f128bc856eebab9c6b04750a99cf5eae207bd69d42b52a7b54b8a91edceeac53c4ccef9468f62a5ce7a27a7e0855dc7d8cddf1c45bb87f298cc2ae7419a1f676e770e3da34efea7a27869cf628d4667b1d0d4f9258bc25e84c127b17fd4ab13c1fe13850cf521476f5214cd358cb85ab9d8e3d9f0aa5c141dbb81bc27a4e1c3fa84a17844fe7cdbc6d710c7d8e6fc831a4649307f23b138e63ad41a7a8a9c2865304e14e1c76bcd8856583e0c8dc2aee530e812729f6f91af627adc87c3e78943edc336bdb1fd48c662790dbf4f259114c9625bac9b8f9976e29a2a5dbe13338bc1fd2e1a8b638cc6efb53f55a60298e0570a5d962091f55bbc6670198835dc1d24b5c4a9b323547696918b68e90f6fa140f335fc7b75641137a815e78850532dd596337dadd4cb7f19f65e0f855164da1b5ca412e0e66e45f5660c1e0d6a71d489c7b21cdb5c96154b5cea7a0af6071f08a5322569820bb9790e6d0a9759b5c96254c94d4fc779eca1eb369779ed44be10aa9e721784a5c6eb34c90c976ed78f))))))
(br 84
(br 159
(br 121
(pk 8 28 0x35dc2164eb3c95f79428c95bc1915eb57f689ae2557cd731df31d5e0519b4dea5d21edb15e5d3f065a3e32fc62e634df46558ce63ee57a64ae5e78d862f7a91948e6dda29d36848bcf2468d4f89c124f0df0d326dae9f65d19d7bc60cadcd37db0cf57d829868d3e9a3b5b95e677e014baf56791b7cab36adcdf2f0936c16f1bdd147aae9184c62af15cbdf73a219d84f7919e39ae178b2b8d5c25be3d85e4f4308b7874daf1988a56e09e1a7df69aeac167e312e666aa57b44cfe10aebf0b064cf68e97709c42726dcaa6b880cc5c23ad548a1d63f369b90abfd53e1be98ef8e4c915e339fb0bca425b769230d384c56e722f713c817cf)
(pk 8 29 0x1ff7638320789ead3299e0d70bab4d1b9a7d4ee5509144fcc72e9ea1ae1132e95a248f9d5b89dc93d71c4f04f566ae13ab6506e90d2e17212e2057a8583576ee029750e06aa808bae10119e98d769df199dd0cd2f90144b4caabb510351e13340532b857b10f027ffab23d54db2eb4e1805d0e2de184be4197b8fceb6ea3b07c0d36143bdd7406a1be58e8a517a954665234ddd324978c8c9767778c6deb890cc263b7562536c0ff547bfe4d36c34c319ef8124f476bc6790f2e9b7ee757a4aa5db5174a4336517787455c0f60689ddc8a0ae1c4aad65535a69d3ac05d584c1f9c86957d54acb19afd1ed714878789dafa94db6b81eba9a02811dc4dff0177c30f5e49b7fd4273bf5636c4ed40df18d85a94954d3e132e8ab97987f63282fcf))
(br 154
(br 121
(br 131
(pk 7 24 0xfc4b4ed5dce5d33c2f290dc248792b2ac2eae2b925c20ea172a232db5980c97f8dae5f8bedc67679c267dc6096d3616ba304d55dcaf42384fe682f4cbbfd9f65d221107fc3057f47b1c6e7aaf4c9dcdb36bec08af948ae0bcabec2e64a14e1156b665554885b66d2f0bc948fb30bd547fdb846fc8c34b9abfcf)
(pk 9 32 0x37dc24b2ad1e722f9b5ce7095ccaabba2ebf89e95f7a80ad24dae778d6e7beb9e56624a58928c492badd666ba5a5624a0b3bb907171561d1dd5fa23f00ac16f5256bf82e8f6b83a4683ace2bdc605d9817b7112311736b90e6bdc22fb447ef5149e4ba2a4fe377a9c216f19b50a1502e5535e461a244a11385dd9e5cc277debc4f9e1953f5733c7af084aa344f725c2257f045774439573709e2d3c69d4136955358e0b0d0cff195b7701a8557148a95ffb42340c2926d33ddde306b248c57768a8ae6abd4ec577589ed3217a0fd5e1849a3bdf02ef257e92ee0d006f8ce42e550b48afafcce9a27062ab8558355ccf57c54919b50c2f50340d462a428faf3855e33f2a155f9b45480b77491eaee528f4ac8f579280daf01b5e769adf3dd77fb0ee759b61fc6622be46467f5af13fcf0351db7082c93692b156678d52a0ee0a1488459e0c9d1746ee1dde9748dc26d89e1a45bac0d251570c2578a81b6e5f84d0c2250a9d6d129992f))
(br 151
(pk 1 0 0x173)
(br 113
(br 131
(pk 8 25 0x72457721739a8bce117ef8f73d1f8bf7c89eb4d3b04f7711671ee45757b0482625be3d85d35dc13756bf13c7eba0785ece3902e2dd4eb087126716d8eeac22bfeb718200f451a27b1dba87e24c70fc9e1a441dc9ed5dd18e24ee1f18e4514a4abe350e7979eb2a0eacd6ed7390182c1f1299c85b6639a9b83707ddebcaf4d551eb7717a57c6e72bd80c459e0917669cb7c1a678f)
(br 173
(pk 9 28 0x391520b7a3376f1995f721e6bed3215da34bc7afdc88a3ce73ef99e17b58211278b722eb16f9a3d1523f3ad8e3d00cfc61c9e6a21f7cabf341788b7cdbc256f52ab5c916f9bc27ac4f3258e7a7afb5be7b0d038c068adc9bf6b8768ab128ada9c40c67199b5483d89714ede704e3add4df07c110c341f1a938ec0d42bf3b5d627948d4758987b4069af434f2bf2e8e7ab63fa9669a3b02fbe35296b604e4dfe17e9bd6f53ba030a8badf6df760d35710efd5eb1499551212ee68d4176fbb7c62e979c3584eb01b768dbf2206aec4b0ac7f8d7ab853893a22b306ac39abdd2ea1d0ae152bb44904ee1dc492a774ff36dea03352f851bbad0ba444b629e304d264b49e5ef57681e6db5d5a0d01b2411136e179959126a3205dc8f4efae657d64d6a43c7acf66a2c992ad0d0ce147beacf0bbdaf19923d81e8eb8464bd7bbc9d1)
(br 157
(pk 7 23 0x124b43e9921c85ee8e1f45736f909d6854c89a3a079a3d58f6c710ad44b1c3c2f77133c76609030beecdd413439c516c593aee634ee6e41872f6389cadb9aefdc6a09f777c09e2869a17849ec1ef1c345d677397b12d52dd44cee89459479d6d128a6acdea8e6277387b436ff561c978341f044f)
(br 103
(pk 8 23 0x3d55e7304548d1cf12ab5e35f8935f9fe88727e457c23766720aec8c88af83f320c508b8b924cfa9ea64895f9ce5464fb9a2ab2edbe5583f82135d1399c1cf2788af85145df0a952ac2a8d3258e33417212674ce9ccf4c9689cfbab4821d99a82b7ab7c5d2707f0d4d6386e4f9309b7d35eab9bab3393bee2745716ad3d125da6a34249a1a7b0184f510e7b70a2c265d8268efcc87637228cc27ee87e1ce8b172562a90dbdbfe13aa8f771c660c513a897bf74daf7705b1227a73e206b970914af7a15b069611fafc2d9257ee205d92d855abb09e891637715d3dd0dc4d0e76b190c5776be9a2507fdf6a02e1a6a0b325e38f25a993570bdd1ed5e11139db4d163d496b30d3395699156d83baea68bbeba2afd7)
(pk 8 25 0x1764487e8956ee157259536c4e759ae5f39059e44a7a9b69fc757042c771c868db829a2576bd5c5667a995120974ca869b606a56449aeac26d3256e488f8cb98a8160d2324df1889c819e327f0b5d894e55e38782b8d769689ea26f9d8efa6655b60d559e33beb891441adf05df81b6e51324ab5c6b324b4d344a47189d8b8179500c544a7378daeb755f3ad7e961c903ae5b69a7901956b71565f5689111b655a5a3f9fc6ddd9ebaeabebf33e3c5584d9c5bc410b7a9c28ad504d74e19a1bebb4ddc152735d1c6007eb3b5eb7f7)))))
(pk 8 32 0x198a2bb4fc15983a0d5bddc4e05fabecba022ac1a4a048a818c9b738df82a195fcbf72790363d2c4101ace641a8c921a9c978fceb21809183e0e9770c2fd105f8625a8eb97635bbb3fce52602b98cc26155981a5c77621e8d7bb7319fb9768a6a7bf56757a2521f9390b8465434d4056f70b05407d41d17412160d1d8328f4b146fc0bddc2d184cae97a49101a4a8f15672bf15af3ab1104f22a24b7390b5deace654e296cf))))
(br 169
(br 121
(pk 9 27 0x572659ef747b579244799e551edc37eb32ef119b752febc52fb1ee75398fd8adcaf235bb4d1a552499e29723d2a8c6646629cac961b59e6492ce18d4d1c3b3cba648f66d92f757b9e492b723775fc679b4844a6da156ef72357e8ab5a44cb101b44e59646b79f338060195c57633f93fc6806661fae8d7034699cf2b78f75731af1dd2c3683a2ea4b5b6547ed70331462e8ae9213599dc49e11173698b968891c52d5a4af8327262ae254299e33cdad24bbf115f155579ada35b869c27acbad376cc90aa5aaefb12d7d8962ac77a457ad958c4483247d6afe490fd7312b57df09746bc31192f6bc9595feb1545a4509b2b3a33a98a1fd3445d6631f5b559e054f41596afeed848ed733b6cf24d795eaecaf69f7c389692cdb6fdf91cc82b6e4c948924691b323f68ab55c576484af45c27722649247aea124cac2aff7e22becf25a679ca355abf6711519b56eee0a9aaba8557adcd5a542deaed6c957d8ba4a57ce613c13ac2546468955ecf21664190d2f2dc3fcef841a2201b3cce4b749e7cf)
(br 151
(pk 4 10 0x32c5258a445e2524919a9e47677)
(br 113
(br 126
(pk 7 22 0x2fccf6596726226562a5e73cd19f0c2ee6d90abda477f737c19d75b8951e0bc9cba130123eaf8b2f714b4b905b538c1957dfb2c4554179bafdff1ed1f2a9921a47a14c93d2a818130a9920d2fad)
(pk 9 34 0x4693f9eae6a55a6456f80c1eae979e5c95f5a2be74ec730a46c15b8a7dc2975996aa469f826cc195f9964e9d1704e089c8a0ea6bb954cab936c13cfee67acc4a8f3ad5e0cafc2f71295bb505d2f725785e9fcf55edf34c26e4851f1e719371dce8667b31fdd14954eb0647ebf59eeae743c0d9536c2d9d338a526b74788988a96a93a5e714c89c8ad59fc7b174ed2d23609542f759447e67acc195f87c479d9084cd48b73bd578a27e679a6babfe10aadbcaf384fdce770585ed54a253921faacd2fdff3d272ce15ee2fab44a84b1f885e584c90e4dd3445a685213ad7e0bdaa6e4657e75a690b750f961d1406e10de95756e290d01a4c2e3da22ead6297532699a898aff775acca2f4f7123f148a509975eaaf9abdd16f3f1ef8433f86fc190215baf5ec76980a64b7e1059548ca6944725e7bbb98e774c974aace756958323f1adffc88f5b90f059a9be52e4b909a4c44cf3dd04849594416397900e5a39254fe416aeadf22435f9169047e0b6eaa54cf3cafd884e81806019eebadd2cd4c7dcdb0647e4204015d5f86e9))
(pk 7 27 0x9685498ee12e244035b8499204cb035fa6a7f1ba4d6e8562a12ba6759a3d1a39f934d7804bcd2cf00a6476af5fbe4220b4c9a56f3accff7230d214258896d4d26922110d47be52b348bf440b7cb88ec6602169f36e5d144340267d13117b5caa6a4aca402679b6f965acd2625894792b6b9a98b442d019285eb349))))
(pk 9 34 0xece503eee135705777f5a7ca26af93f3ad3a6937dc403c34d6eaae513240fd5c8b5da29f19e114e61bcacb738aecb6216d920c796084d3495994d597e330d97a46ab94b32c67f13253ea3c93f8bf20944fca04cd744e2cf65bb9a8551ed757b5f21af6df165e80cc3cacc322719a3bdd85ec55da467f38ee22a2f91cb3ef94b1dc8fc37ca7c963f0dbf3940b2f4e94a9fb1da2cb5dd68ee622513af62cbdc06434fae3355dbe5960d6946aa1f9a44e09d134c15f8f2a22b86a347949259b427af0fcbcd746738eecc3b13a740f4147c853486aff5b878b0be5a72988be7d766559e27f48587aaff3a615dc46bf29ac716dca6897aa9192c24f25db70456f5c610fe5cc3e0baccbc240f73827dd3ea5596790690d7eb73117e767a796584b7c86e75b98a107e859679393dc3e57caeca20b352974f9e07faec733ba035c6caac56f8f44cdbc8fb2ab5f2cb04d96245fb9267a158544a1a9d4d65bc61321d28a3a4a56548a6baabfdcf779572fda57f03c57f7d735db4697bbdb997fe790b0c7b235b81))))
(br 79
(br 179
(pk 7 30 0x13c4c96ee9f7b78354a8eb542d5e675989b3df52accac345f0b1c8e72e1de6ceb4163abd66bf33a5df2d858cf56386090e4306b0cca372119b19030b1dd5a5f9c43c5f13c8c8dd1f63cd02cfda2718f5ec9a05fb1559e156c36327af0e1622bd826aa70a149a65d58fccaaf3cbeccf5be90177c197a6948d16e71fa3edf32aff84f207b8abd669abb7d814cff3c39052f01)
(br 163
(pk 5 16 0x1a40c551de1016bc0d0192bdf2158bcf32becee79248fd2ebb)
(br 173
(pk 7 31 0x799b6b99e0b91856e0abf9b62f78c05bf04e08bef965a4c9ded16625f0fa8953da54406a5ef9ea137da3e8d7c91a4f1c796f8165d76626579e14486bb4691bc69a9f25bcf21e598906936c7f735f9d7eb74e82a3e996fb4bb87abd25bb5e35bafef951632434eafca662657db7de78a3a7ab11)
(br 154
(pk 9 30 0x4b88baf7390ce426c719bab6a855b5c54bab9b17abdf6bdaebd5ddbe04e0acd1d13c4ad75ba3e641c635ea7127834844a24923f0b59a3abb235f99c5efb22396797f4baebb82c85ce57dcdbe57fb895324cbd0b4f24c9562a4869af5b9d7f490a97fae8f5b8ee44b79b3dfcf30cefc246adeccbf7aacc34f18abbf2499e9b21b9d2c5f429865789583b3257906e7364cbba4df8c442fd6c5f26f5c16ee2a4279eb1dee8f6976fafd35c484b7af0d3555fea1839b774315e0d217dcdf39ea133de13840bc321152af2bdeb170befc99257ce4dd12bd87be61cea480b0d3f26c1af5150cdebe7883c58e5d231c29d777ad7fb9e42f7227941565f1642ba553d4d098249ea54ff6390f05d77126490836cd1e24dde5cf5f7406893d813ee833e01874f54b25d9e3d4bb38efc336396c29abf33b176ba7d16863b8a90aeec159951)
(br 164
(pk 9 28 0x13c06a57bf2cd47dcd7e0e9eadc9a84e4a62fb4be566bb046f79f5edbea67776d76bfadd6617e7b5d8e512584cd21e9e6090a3f53e5397dd2eb3178a7f22f9440b69cb2e3bf1085f04eecf19e799a18a129956bda6bdd962fd79ce51bb00d1a2db94a6795fe1aa97406a88be8f26d3a257e09599aa42a29672a56289eafcaf4b70ed3ce57946dc8acd2a22fb2c13eee1d663f257be11e94756612697ab70b14c24f7a78f3057ecad3a4ad6e2fa489606b5d6e0184bde54afa7f7ad96bf4eb2b2dd447e4ae64515fbddaff228be41abf728b44cf29e5ae16b2d7e7a5e53cf5b5c856fa41a1ef2f10497895161d42a79bf4e9ca7e7245679099b108f60daf1ea4b11cb328ac5f7bb8717be4924766d169d1641a4451d1209e854965d459aaa29aee29e5321bd9ceeed5288bd36d228bcbdc5f7cb3c3c93797ca1216c5e465c9216fa6acc5f531eea68bd277297e447cff5)
(pk 8 34 0x6218995ee16278dd7f76ccc8771152e759866eefb1dd55a27a86bab9b5790ccf4cb7c5e9a13febb2a8d9b13cf2c305afcad71af6aa7c2627b491b2cba337acdafc8713666af35fd449eb6ac67d9b1157cc59ee43f19f8c4db1558ff4ddb9c38cf9d992bd6e5d2f2bdaab76182c2612bf2289e331966e9f21abd75324c9783fafeada5dc10a9a64aa4de9232ffefd44f0d0cf771b6a679f73d4756c41a63c6e957986abbe3535e648940643834bad209c73c99eca7aa666f2aec1dc7be213074eb03674e487474cf528ba13d1199eba4f22799486ead7736df4ca887ba9f2b9cf227994eefb1df0fcf))))))
(br 121
(br 155
(pk 8 28 0x44c37ab763b46350abf88b8ec4571905e53f90d3a2fb5c8513aab8d35d24ee8464bc897e49b3124beb9b4412c3b757770ae43c4889ea220b9798766853ad7f0d02ef57dbd6e75ba341ad7168544a5f9247675a7486429a25049488b9c2af5b5d6e8cb368c784f2bb4426774eb4e908be9af5bd58ed7970931a2fafeb762ed72562573a3713da297f712e06d984d34eb213dbf47b3c2adee797767)
(pk 9 29 0x97ab5c356ae220b9fe1c4f64224eb3d78c585a2851decd6f1a4d9ce432152a8d576b6f19577e235344f21bf39168558915128b3274d03cff1291bd41fa09da5a4373a3c2d6a894ff2fecf89d61a1f81b04ee0fa3ce40f5cdaf8620978e27a7623eae72189fe785713ee5f8bd2c5ffa9560b81e720b6bbdc96137f1e81a4a1d61aaef725a3c57722d81e12f3b5d736784d02f2e27570370d57f56b617bc60b70a6cd8eec284c499e4d4b92bdc1296eac13ae1fb25733fced037d6fe0edca309e61f68b4c32f99c2b924f54acf1b6f324bd730bc2d718be0d26e15c1f19250a9b0755d7f074b60f92b4284d0ad7f9715fd45f3c6b142c57671dd7abc8920bb8c48275cd5b70265a0b2205d2c60c92f18968add7f4bfb9d582e674d834878892deef1b5d73679d5bd51916aea7b9e57f5fbc685258348c926d97ecf4315c431732f3f4d89237eccf03c8f0c05cfde321e675bb892ccf5ef9ddc2211678cf61a34161ad71dfc68f5ccbfdb857111d9e4c95bbc6ee67978572fd115d564b0b44967b35d))
(br 185
(pk 8 32 0x2e9dc066c4994fba741a4249cc8475cc7bd8d5ae42990680df9e8dcaa8268891c3d731ec1d339e9d6bf63955c3b5f36d36825e1b9d69d7691406df1c3b540f01a7745740d97411ecc8d7dd1e9efd486177d4ab349b764cf8c7a7ab92e90e1143459bf04083dddcbc4745ea277fcab2599d05dba64dc3572fc046ba2ead8e7a9d228dcaa83f64dafe3c72ed5edeebb0a4e64c2c914ea64f41a4255416ba30445e932f6db7b97fa66b97c828797bc35725832675fdf68f234db3de780d6891643221326979a9c9dcffef8d11267fab4c345c1f456e7e29cf36f2ab4de82f387bc6ac28acdb2abfe495b9c9ab5f0d5d1ef3d7f23e1)
(br 98
(pk 5 15 0x3cf9b93026a452a9757605fab09e1a4ddb8eeb3b990b5ccf)
(br 113
(br 173
(pk 8 29 0xbb2cc5e2f894065dbc6d34e9e992a24e8bc866db9176250f33c9b2305ae6a9a17fa85fbe4119e098c3c1d33ac5be6807ea5db9f734cf1b7c5d352f824d9b7a8f5c80e4c225fbd2ef4c9e2ac42f75b80caba546a4cbbdf09e5d28979ea113f9a3d4d13dbe429736d0c34eac8a6b9d4a8d58b7ae90fbb0a9e2a15a5d669b12958417bf3900c0322a21105c87944596793403510d25cedf7f51fe23c201bdd269bf19270a5981acfb7088179303ef70a9c8b5e31757a834bc13f4cc93506a3536b70a8a366e48a24a324d372932f34fc60e7a1e3b9661a6a7a339a4ddf26b4fd601bc6d5b2228ace6403f513a203c27a2b73bc61a76f07d32c74bbb4cf3d3b9b68272708bc26eaddad5b639ca089c3)
(br 165
(pk 9 38 0x22e48b7a09984d7ebb12c7599b89c7ee72749e717a169fe059c634ff361417b979466c9d0bda7048316495989e172fcb24ff8c8bf2f2cc89e97b497399e24a1ebb5bbdd1ba27b98f06b435121766c2c13a609517bb91aa09e84c130fc2883d596e66456ab4566e70cfd7dd345cfae0fc6ed5c46beb7385e1f33dab8661a6d66d1387f5347ab9a1128aec12169ad34293417665f09c27a6b54109ef5c90df0d6e5ef540f28a14aabf7adce0f86b7c7b09c45268916c4fd1347548b6a5fc17b82516f49a0bc3e10890437c304c585a16d12a883c2a2110d1ac2b7cff04eba6a2d9578917a6860983e3f498b09e827a209e1816d51af510bc504f66a9520bc8bf144f12c920ef8e19a1a060904a6b55db7da622e76b90ca267acd9c6a6a99a0faed7b6990ca22f033513ba8d3aa5ac31edd5924aa9ba21baf61a68fa99dbf2e20967ea6a51d118e7e436bb8905e89e57513b7c03d55ba5c0bbd7443d82275109e412f6386890242c4f6fb5c43a88be030b56e97131562f41c303ef76799)
(pk 8 26 0x1ac11983ed14cb5c825e32544d1ff904f63d9a03a24133496f736c1332b711498cd2ddf26c2d2140cbb6604c4f632259c1223784b6a54ff38d99ea2b2cd08243e5fbac3f994746e96a4c0f8bd16e7019a33484eb26d980313c2ba850d14535ae435edbebb971ce38f42fd15537f4ced0f44b57ba55344cd8e459ea09d7c23daddea94039a59aa83e078315d585e6e4519b447f8bd6e8568aeb5c3337c9cf6159e4d12ff10359e175be1b26068bd3fb881b366482ce22c5bde8933bdd638cc72baabe758266d3fb456fee4dbdc99bf169c5bf2feac3)))
(br 107
(pk 5 22 0x3ab7733b5c977e4243c5f146ed7324bc6066dd2e991365ff3d1e6abfa3526f7)
(br 131
(pk 8 33 0x117ab5faf6d52187f7fdc45b13c6607a2c1f136ead7e2f03dabb6b6e7048b9cdc5ae85e1d1cbb94a3c27f9e027952ee14cd3ac1f59bc68787f4eaf613f9c95b54920e819b5119b728f06e23365e149f8ee2a3ba18582e88cdb44eb04e0bc687a74f41d1f814b5119b07445dc85fbb8fc5b090b7560783e0b97af6f3d2e05aa90c1107486f1cd9c8bd3af3c4aeac0ebe09a6aff84853213c343b814bbcf2ab9d7b21908cd8ee12e8fc1d06bdedc4d9358e44995d357382deac8a53f601d7)
(pk 8 26 0x9e8506842bb9cbc68f3d4308861417b934378b1963890b41d6a439b104bc542fd525b1d0bcf6ecf71783a8eb55323d94b5c7b891c45ed486e77a895be27828ea589766f3c224b1c6e663f382c960d2103406b7f547cd88797312b7713c729614f38064a4276fa9ebe7cd96fe36b977321d50a1a044d8356f3d7dcab756b733bcf17bc68f1517e0336bdbc68f6b99c5366a20d2ac8a3351219558e3752afe42d54d478bcf701290ddaa75be996bbcf7dcb84d79e05c936c177bfabc626a880d6e07fd41d776fa3dae26fa84c960b2adbed7474884b13321dc9615514c97825a8b7137f38a645ed547576d75bc6f092e0929034bcf57a0eb845f79edf49a6566d749)))))))))))))
(br 131
(br 151
(br 129
(br 176
(pk 8 28 0xbfe7fb8f268d9959bf13898713ff1ff96f232a54ff0bebf791c66c54475bd394e17555ec3cffcfc2532622380bbca4c92c42447e48d5e913ef4ca3974bc8f21714adc4576ad2a9f7c567de6926d54ef24c322f4d88954c5c566f24934b6d62b58bf23aa9d47fc6d189b4998ac390e8d5a1d6d6bbef5f93abf565138c4c526c9c527d89c3a4da564e8d6cfbc4dcd67e241c43e34e17cbbef52aca8dc47c972bc6bf6953bcd6f0d7debf53bfc6b11d19377e7fb496c62462da9c2f2e0db62f3655cef1aec442eace436569b065e4674741c362f166a7e2e49df953fd39e8e98d68f0fa545b1d50add1d64227392ff4bd6396e88e7e696b0650a3d2fd55fe3d9317853e22d9482f7aca3a85e24352116c4e499b8ebc65c472fded2a3d5f9151)
(br 158
(pk 8 28 0xfac49c036c5f4bd76c4783a3e0cbe938f76576b36b6a8aa8f2f0fc1e31699a5a6d917acd3a997aa6359aa3c88113f2f7785c316b4e1fa0fc48f9b0a920f1d0adc6bbc517d48a2eaa3d2a9ec7a0f0bd4cfbd56f90cdd79c71274fe83a3dcebfa9c0f3fe6cc191fbf8731df1f28832d92a964116bfa165aa64bf1adebc9b3a47a8707e477afad2d4b9c7a871ea9b19b1d73bb454b5486ed87f2ad7b4565756fa6485f6bf39d552ef3357ba2db5f529968a22e93d37)
(pk 9 36 0x13c3d3491c69257b599bad4a98bed6f1bcccb4984afeddcaa75d88f2335e9adcbc6e9117fa7e8dd6942ac8277d117a2f05d1f41c6bd553aa811793d58a6d6b6d5236b76f78f7ec23499ae9658fc6b555f84fef17cd05ea65223afc8c6b52a9cb94a374b69a47363748e862f6433cbd68ea3e43b574c529b3217afd4a9a0f08e5b091e1f5a3a99243b52692684f071f79ad0aad4d925e47aa6dd41ca5cb01c6f57e0f11fec27292362219f9d6b87a31418a55bd63067e3b9f78c064aaf1b7dbbcea576dee86e559d795bb48fe1c0f228ab2ed4353f421276e4d7e8b56452fb1aa98c1b749c8c2a1be20fd3442dd7a4cf11269c5e375cf7671291bb2e6917fa576e2377a9a4e065ded6698397f4a5f9d47aa517895112d25bff5da321249920cbece2a141765627afe5982efb7f8f5a668951e32fd31aa6a897f2f89b47964dea4dd06bed38a4fb75b65fc3213d088d25f6554d1efbc35b8bd0791e3565bcff6a4462fc18f4887ff46a97f787fa6150ade2fad595afe7a271ed62cd0ddf93775d9)))
(br 159
(br 158
(pk 7 26 0x25839afe51c273567f88b61c7b798d6c4ce5133cdd54aac3bd6d358a436f8d9079b21da92deff8d26e5b7281ff783af972a2d1d59b0672628d6b0da6da9796c9357b5fb55eb4e9a80a9dbe370df124c366b8b8041e4d3191cc48a376f8c6372d9099d7b729aba643b7503c054c2701a5)
(br 161
(pk 8 24 0x1bab19b24783bdd1e50e6a175ef32e3c5f3156a0e4711fe5ac959b36e318db745f8d7076323fb11cb621d1d1abed34ce439e49eff11bdee1c173af941bdf3d618a290e6a27f786df74a35988c60ee8bb2b2899e2d919b827a691dbb8b96e0d9f9ce4f2288a72f20ff753ca118c6ef96b19e373586c8be6ed8d6d5bea5ff8ff52b525bcc66483999c87231197e6e312da95b231f2b7ffea67781ce0ee562edf5281)
(br 173
(pk 6 14 0x6b1dab24372afc36c646c62ad390bec8b9a23539d89fc4e73f1c51a982e20e59c5d4a23d1)
(br 163
(pk 4 11 0x377443e62f933a157e0b2753beccf)
(br 204
(pk 2 2 0x7ed1d9)
(br 188
(pk 7 24 0x8f0707326e686ca267292de188c3add1d58aac3ff7f876d642375ec0e7f62d94c6b4d3547461d7321e26cea477b8a3a2347634568e6f6f18d8a758525b38df852f27fc8f836a5a2d92762e71a537516df)
(pk 9 30 0x1b8acbcc368c46f323d9f59376c22907f8819725b8a6f65653629254e213a36b0856acdfec599386ceeaec1976cadfb0fd0ce44a67bcd0b074e959b38f2dcd5db07d7b3ad1d79a110df989594da77551c4d949763662548da17274eb3ca0e41cfddb7d3fec4d74e7c86c1733ddb7d8fc856f14e7e6a536abb642d7cc5f21b5ecd6fb13afdfec6359a083ffceb3c948dc68b8f3ff2726cb63fe52ff632691fdb89d8a78bb52a50aaa7e22547e567451d2de60fecff3ad376407bacc7ac3b542d7ac1f3694e7fc4b7b4535bedd06acfd4eb33ac25c5db212defa6d33cd7ca11e4e1249cfc5bd34760c9c90ca54a8cbe535bb69a376236a31cfc8763f6560b28b99df41905d4a945cb6e712305a9de333ae328b82f5a72df837276786b27fb0e779628f093539d9e314611b3edc3ffb7c8a35a587cbac80e9fbed7e67ab33ac6d952f78bf3bf889ccf7fc8c5b0a63cbd9ff8f0308d8acd9a176cd4793b11bbcffc1cdccb2371fb26e6b1a95a945)))))))
(br 119
(pk 8 28 0xf5ca31e5a94bb7289409cb36fa31e48c5e46746358b1e8995ddb99c1746caa952bd954a6ea98dd47d3646bda7d0714ecb4cfc46d788ac532b898c869f4c82ebb03dbefa6716edd31bbd89debb236b6434fa65c40f33b7ce52b0af6cedd98a643895e6f58dd16ed816d8e90755e8d5d9a55e768b18a33f716261d1d6e87f5ed556b529d07dda460c8a51623537ac0831cdd78fddb56894eb4588b4bbcaf7965b50dd7781a534914c6f47137454a74eb9b5ab551c409a9542452467b7b0f4083c11a99fb52bb7781e557af4c47cf47b41c0f3766f66b2006dc035e8be5148a9353c8714a7653a46d32f1ad073d08f12881eca9162ad6dce1f9db7c3f029b598a94ecd)
(br 166
(pk 8 29 0x77eca355a793382d266794414f65de77a1569e9b74a6b876ab4423dbbbcad1872db5f21dca1522a0e6942d14d31747c09defa83b18ef27012990a0ea568d873f09ca61fa11876aaf6155da0ed109ccacaf4921659fa694b2d6ea55ef04fa79413b1c67fc39f4f9ef9d3e44f0247d48ff2dfe46d66d6317351a98c048ee5ca438eaad16d96d6b30d99d6f1de1f95e7b272ec9df7193ff447fec935e8448b3aed9d62db546e0fc9c6ed409c6cbabe831571a95aad1b31a2579f9386cd55bccf1bb906c9e3bd150760c6e473d19e04ec77cd6a8dc2a8f1ae8a109ce4b39689e67be4d5aa3715221e48d7a2ec65bbef28727bd6e6b5e9cd833ac36ad12764afb0e453d3ecd90836c66d6ab46d5b58d5ada64dbe6676ff178d59)
(br 109
(br 179
(pk 8 28 0x1f95a5511bde9fcaa168ea93d933df36e4531318c6b7370ad9b253239546e2abd0972b36dbabcc679d2238cefd965e984f76693bc0ee98a22bfc6db88b91452d25bfc9f2c6057f4cbb1cf0927314632c8cf28b56b8bbc1ce3b7d90e7944c6554d93e54d91fb89ea10a36ebb022ef44f9af6c9f2027e1e58db3a4d957f2ad98fd1194cc68c255a75bbc72f21bf1155ea6c84afe1d95b64d30f8a4290277ce78eb2eaa52703c29d132d9b54b71f8ed1734a509fb2e255655a67a8b01fb)
(pk 9 24 0xfb3445227a988d8d1e459bbbcd7c11d8ecd2d20e75f7916bda960da21d75ea5d6d349c2dd2ad93acf65e66cbe9d8c66bed12779888ecdbdb0dc2703ca01d5135547684f42711f3d175273bc0cd16fdfa268fd84a9a43fd345cbcc45cdd5354b616cddcaca9698da67965b6c29bd3ca3ea520ac472eac5ca5d94591aefd134f29b263296a5afb888a6269cb107d7f89ce54845ca5162de3794e4fd3ec077449f64d1716c8bebfb2cc5de838a4ec77ec8b4e2a26adb523b3d68d691db979af3941e09f66687ba69a046342bb08d45272992d7a9cc7ac6f4c6ad93ec873c533d3cb8a0ea228af6042392daf0ea6c04c380449057d3f93917365de7a29ed9a6037609c0afc5db84fab6bb31299e46e2a6687ba5a29a0790e0740b97e9c40f52808dfe40265be402f3a58c8b72a1653f))
(pk 8 31 0x8d5e4e531afd79e87f149cc798af75903c8a75bd6e1c510bca2527efb08f8cafed8e2b28852da4df21146cb33e9024aa8e6eb2b999cc576697903cb7ef0ec9ea508bd6543b2a9b6cf10ea5651e9891facacfd85b3d7152abfb62ffa0aae24ecfd16a8d52908e9023e6dd96466d47bc6e2b317b9d5efb1fc59a5f668f9ac91e99a447632aadd5a23b248718bcb2c5e9b34a352994d25269c5bbc0f71f334a95c405096e42b347d7b12a7f8881eef7ada29a69fb2fecfd9))))))
(br 153
(br 95
(br 179
(pk 8 25 0x83f64539174cfd370e02bd89d3e43c67cb84136c148e457b4fb7d5a129751176dd1f1758c512e9bcf740a47cbac4a431b15f9e4eb03c4e477122a7d1f013d029f9be3ce9adcc6e20789d26474b80848f2439e91d7e374fe37a8995d508c14fa995a67aa862457e82e8ba7f014b94eb77fd4557c23f602b692fa214aa9be4e10aac78978f3786f9f9b014a2cb6c28f82e5569a7cdaa75ede6efd90ef05226d852e56e77f9afeb999d188ff25bfd)
(pk 9 27 0x27dba231494e82416e90545f66cea4934393e8c51bd88ca41409b3c526ef78234e53620405377e83d050282a7798fd7b0fca5f4168f3b1b9c77dff00bcdf46f5fa0b446e255ec8dde1b33d5463276981aba706faade59e5ff62255c44dfd808a6fca7fa5bc0f08bfe0a02ec59c8f338d8034e149bc6eb742b10e554409909b636c534e3ecdc38c2995f13b132f4ccee2078140583de04cde7e1fde16be96f03c595fdc40a8c053b4890f5bb5c7571729f42cce02a0b69e98b3c0de6e1abff9ba7f86e7509fe8133738bdac4ffd8703a9bb1cad0a18b682f7e46b396f03dc40a1bbdae9ff2aa35ce26d8c17779e43db1232926cc7ec849d1fc136d0dd1462a608ffec6e27631c152815b26e8c6f6d36fcb98e9b8733a4d9612b35bb52ef318debf04ce73ac2a8f1bdae7e1fdb8c47f37f8710b9f4c86ba14444274e043f9f11fd18a389c02e78247c1e3778804dd9727fec33cb8dcc92e552386d73c529b6994444518ff9))
(br 102
(br 166
(pk 6 16 0x1bcf4dc7aa66fb1ae8954f8a90dda91c9fbea7d0bca5c672452be8267f79de54a4de431ae9ea3475cb0f263ef62e5347cbab44dbd47)
(br 184
(pk 8 23 0x197a5ff7a0aa95745d370db5d64926b9e8fe84ab417698e5014107358a16e5acccb3bcff0e8c91236c2e7ae09cb57c6dfe66fa679c02f5ded74b30b0175d09673d621f491c1cc75ad34dca22ef02e2d474e1f96ee7630169a6e7c41632089656a55682c83baa7d7e5214cf3851edfa2b7391887cb18ca54a3ab061d94cdcdf53895d1f6a76de92380ebc6ba434af9081fd4d8ca0ec1849ea743fdf58a8eccbec5d3b23852d74c01299f37f7fd469333dce6779af6a710feb148eda4a61fc4e552470eb7e4e85dbe6ad397)
(pk 8 30 0x32c7e27215cc2d33bf8a1ccf158338a8536a4e341cd175873fc7fcef5d3b685e5a71d50416fb3ff2ed71ff97bf1a8534eee93affb38df7daebb69734bc9a657c051f1d4de349bebb4e77b7cde3aa087f2e0bb0e53c99daff9dd46c6a51feefd48873bf523b5746fff1d44ae566f8bb96243b66ed5ca0b7ac057b60d0713e2e41eb43aa38b7bdb7c267bd836f93bff5d5ba6dce6f21438c63424b5a9a5a2e76f9887e86f045d0b4754a2a44abec4e02477a349bd5f3e46ae9a9b416f6f4737ba3da3eac2ed738b6a53d52a3ce2e471b888ff3ad388f7ed71a4c6f2379714b4e978f0755d5f8ba22ed2395cda3b79e9b9c7fea45d2902ed49b8f1769d2e02792b694de56a3531e48c3dbf4745)))
(br 81
(pk 8 30 0x22885f8deb9d82b720a18a467cfb64143240b748a8f9e6a62702d8c057f8369759eb73fd957982cce29052b89f88c627738a4a2d34effc573f145f4de4704d39f40a2194cd8525d318dea73b1449ba7df19df46f21b95c4529f1391c8c05bf7b0ba0a275ecce472bd781bd459c37db8dc76caa740536c528f0640f2abb63b570a20b3678c88f35ed3e4776f69ae1e8617413b263799555a855fda55e4512bc637a8b4c1746b2ddeeda3d7b1dd38dad347bb6a746fad42347895a55ff53ad328fc846aadf14a266eb64c6373cd6f6554e38cda38a76ad91223829375e838d4dea2d75ec166ffd728a2cf97)
(pk 9 34 0xa5d1167232b926f451bf26c87291b4516711d1166af7b1b67cd15cc5f65a3f4c1a80a57caa079b74e8f5721e0b0aa36a8a2c8487b56be8f1bcf1fda7e6c13ca4d8ea674985aa54ff03d660b9123f5c9bbf937731f6ce8f4697c4d89cb0d66efc1bd4507b72fc9ba7ed02c55aaf60fa35e6432fc519b291ec6e3511428f7282c6b3e2e9d855aef58b76a436bfd8a32e35d3229ba098aef74abc14222957a9c97554eb5dca8d56174eda4214baac4ee75babc7ed2d3144da0bbec6e0579a944ee765af63f5d6bbe7983f99c4ebd8b264b2b578946f569b4015e548252156bbcc8fb0ea548f676c845b55acac126f6b671ed13abd561ab3b5b1f89d5e6379b65da136e53e5afd5c8dbe97ef2dc553457e8f6318de8d609925cda28c2155d48d57ea6479bc2a35056b9bb36d20b4727d1e04e90521a141f769180b36364d9b58333abfe936369af889df6ea23b08a326befb9d2de28dc6368d48e5487939c795eae1b0abd6d71b7cc2a794bf0b69aac2dd56d5de22f31acfb190ab9daef5b95a7ff7d678a68f34d0eeff9))))
(br 157
(br 109
(br 160
(pk 8 24 0x4d1a0c7df5a530da378b06168e265cb2cb1752ad904f49b29729b5bd11d42b66318ebd8bbb4e3b282270bc871da8773de09e93577ab6089d34a6774595791dff41da4c60ce88071d186318fbeb5f2d23be0fa2c5dfe38905a904e32ec68db2759c7dd1a939ade3995a4b64b534457d2e22ef36b98c762720a3a3df336658ba8bf266be24d5ec7ff3fcf7a762e3ff52cb03c7f965ee8c7da6a54f1f6909bc93773c3a8b7e3f2a542607b1dde75b648e2cb472b)
(pk 9 27 0xba6a2790fde9b13a3cc4466a2713d1f9653239fe0c9048e6212a76fbec4eb76938845dbe27b1da80bbaa9d2d2e84859d3ee59b5b41abf1a6c21b0e994763bfdc7e3789c4f1d9a995834991c37765d91bdd66e283b1873071c9ffc813c40a079d61313df62c85d127fc15f2c9f856c08ecac2f732b198e8ad2073edd4ed35db511a2fffee79de46758ec8acb1958c1bc76906d74ff99744078278ec87e4e1f3648d26bb13a0cdcd0decaacdae5f24b5cbadff73947ae78b26eabfb062fdb87e2647f989e0164de635b76b63f31d951f2ed7573d0e2bd798e5d13e2c132e86c4e82c1b657fd216f44d96b6df4157ab58e5d0c85def6c994897f9b2985953bcc4e5bcdf6ad132a09c955b8f16fd20990764d965ef22c0f9147be22780a73d044ae38023f2784f6ac734a2966262eeea09c1114f60a25664b48942cae94ebc48725f2cc92adef6b9fe13dd91f8335fbfa6c442ad3f25fce1daff7abcc9725366bedf12097bcbad7115712e9ffbc260906c517f5d3a924254d7786497579141f6f832129a69f71bd6e1b639932607f458c0a9bcd52607c9ac7cad1f099cf36edbb4973f0decaaf0d8c7e7c5a47f8956b8ea02f9b7414751))
(br 158
(pk 9 37 0xdf06ad29edc94d94fcc8a11763479fe3b2d39b069d6beb34d3cb65a5a2f73bddac5c2a8ad4ad494c0f60c2d6567eba2c8ea8520e2463a0d2d68f189e222b8dfd265bbc81d1aea5e3313bc1ebb6c255cb23f6665a396ed487ef28f915a278f894ae316ac222be22e476703ead06405aa49062954b2b05956bf8553fa3d76217c7ca9cdc3a2dfc521ea55951791e74b72b88eb825055ad103d9659b138a3cd85dff8ba440bec8cf16556e6c6ac2253c73bd5457118221488a6ce0f31c83dec7de9c78dc93f59a736bbe4ae9b111d4f2d94eb5f65b4b45eee479e39393445d37e4d1a904ba53f3c72085b4b5cf1abb45efdb18cd58f1b137bc756fbed1a53658488f84ea37f29593469764a9dd5cf6591f12ad3062de24eea9becbc1214fdf8912fc2f7df7b6ca749aa934535d65b654aed1ab3fc0f02f7e6dbdd6efb2abbd5ca50145174440f456bf621f6bbde3577855661b7394cc6689ffbe9c27f73bc48ab5a45630636cf78494c8a8adc4bcc63c6328bdd34a63a9143f29915379228f10befe8d49e38254a5d29e92fd9622bf944c6c70db92d28e6f)
(br 102
(br 94
(pk 3 3 0x3aa7efd07)
(br 129
(pk 8 30 0x34cc708a3353f7d8258cf22ab70a439beff85dbfaadd4ee98cb6cb9e6ac6358c2632e28872d887a5353f3956fb6393bdb64f11844f270fe398abe7fda168a73f3c8e4eb8300bb19fbfcac20f5d23c6a179703e05f1c087fd5d3a028b76df6176b95609c795bb08481d9f2aff283f63774fe2fba6e9261638c62ea1db0bfe0f15750e714c6f236f927e2572b07b1ab631b64285c7b7bafb35134d2965c60d741e8f9149d175ff3fc73ffba973c7e47b1a32747e4a8c65d775973f8f25cf8d3ba85528eae484ad69a775499fe1185d74c1b751263b1a985def014d60cef27ae7973cba26a576c8a6ac7d8b81ed845d03d4c6377e564791bf)
(pk 8 27 0x3d6d843ba8ce57952f9a6872394ae175ba953f08c4bbadd54a47d68ad3f2eb6c3ff9a734ea6e3b060fe5d4c2347c92f185a0b7954c32b3fcbce86df0e2a79d5f4568b5b847fcc765bef85c921572aedda9d47897285a35664bbd1a4bbca683a09b9e23ad3fc2aa51ca170b51a7faeffc792f1755c63cb3f24d4a8f8ff532bedc8a8b03c4f32c4c8fe3cf97635b22ed5b4bb1cf19f9eba5429188f2fcc63573d6851276a4d351a5f045cf2adb7374e2311b2acb4691a2431c14682ecbef428c6ff1dfee3f792afdb81f4e21fb6b3139c913bc2d9fe130bdf9c9319e4b79713bdd951754c8f9b6b9caff2b)))
(br 110
(pk 5 16 0xd65caa82f7655aa2f4d86cef9a36c37762ed7f47352ab5b0b518e454d5ed6911)
(br 95
(br 111
(pk 8 28 0x1e73e43839a95621e79804de43c2e6b6ce6a0a02e0aee9e77f3cc6f02b02fae02b6d965137e4c029bfbc27b731ddec1912a84505111531d8c7fc15e72e4c9757f2dfbde6ff32a356b64321e599abbeab676f099d6b566363a65ff256359fcba6f4124b5d6e7fc9e682ef6c4f3fd266a0f914a66f17765a64fe39b65570e67410df2e27cac03d761536277b41f42b2b00eb602b222541f656856b6df1d53e1e8c556b2daf8a9062f0e2308c1d32094d549adcd9194b9246333a6d0f10fb736169a7e7f1ee83e63bba95f0fec5ddad6d0ab791a1293248bb3ea67fc8b833fe7767f14e5ccb639d67955378efad09d9a7)
(pk 9 29 0x4e91db222df8e52e0b36edb95de4e8156e49529bc37cc894ef5facdcae1ddb138deffb2d746a28cd890bac70aa34e5db289544ecbb701f7ecbed808a27e0fc4e7c4396c2ee0c9c129ffb3bc6a877fd1afbe28f97e0981ed449efd910e4f366b48fb9e357748a4d00d3a982b6ba6ac618cba25ad91d6e93c718c856acb3adb2c753aa9bc279b1cc106f4753912f0fcbf1069d8da6c71a8286fcb4697e8e672f2fc887f73c675f8fe4163cc8ab9716427ccb70ba633f5294c05a68263b91a8fe5c7547a89551a4da3a4c28cbbc8f29b239165afc0bbe02e174b30521956173780a452e28c79b65517669e68ececa88fff768d8ad3786f7743682ca86a9a252ac0abf4685a5e445910c493fe35985e1d59535b12d9232b36f9bc2e63aa9b282134eb74ba3))
(br 179
(pk 9 29 0x2e8927b25d6390f5b8de29f453e3f1bc5e8fb66ceb44eb0de7ed23b34415be0b06423db08bc8be8f288ce1d3de088e5ccae4c672eb455c2f85315f654a29a7b913fd3eb8e6cd1cb438477f4ba095c46fc26fc637add9d71b45b285065955fcf2cb49e0cad2385167974d888472f3387e456e8c97f716ec736d834178d5cf32b978a2f2464f1bfd71a7d7ef7114985f952dd1867511178def3631fd6469f1147050499c82ae272998f4812f1ab8f376d1944d57985cff1e6bbde05f0667032f221ec91cbc76d1decef02976901e774a223ee6f723c6caf998b8b66357b4d1d8e0e87682c17ba4711236a5a20fabfbc01519702a544153e25112bdb8ae2209f6b52256be2f0151ae33fd3e22e854d9a2a227f711e3c7f91c4668822782e90464d8e464657f56b2da439e63e54190913457f5fbb49367dab3a9fc878af66471d83a5179a3c5f4e6398cefad3c9f6ba2ecd6c9e679bf1f7aa22bf33b7ceea9c1f8f1b7a49717db9968e6f55996673dc0ce89e7deb9b1d1837cbbc9c6e793433e8a3bbda4ae477e1bcf39588fe8ec8531368e8dc4b6cb11ec8d52feda6bdda455d39ded2856cbdcde46b4918becb79ad55)
(pk 8 34 0x1fef4b86db245bd6edbb6873d6e2b4c0f73cf8592297093b54443ab8ba2a6f3b5d69b239be338bd36124705654eb2b764dfd5279da2788b2b04474537e3e3dfdd0887c8ae28f9ef3e0b28a6d7bc73bd549727299aa01ed630ba27af6c1a3e2729955366305b3bfc17945763c2fe21b1a7de313c5f0dae3ed288489cce9b73aea5ce38eca9f817339543b7aa58c37f56a3e2789cabda6d9eea2699fe856395dee129b138ffe606f5ddf18c319bddb9f13cbc458e7684cc7ee933fd36ca91caa274bffc0511e5cec710537d1d051f2a94cbb5e38cbe885df73fde6672a89ca66323e9)))))))
(br 155
(br 158
(pk 8 36 0x8dc72eb5f52bfe8e6e75fdda5360c3622e22d8a9059ea09bb54224e6347360d7e5307ddaf75ced85afabd3e63a3fd8a7a60792f7b268131f943eab4efa557b1d40fa5c731a3a9d69b553e9a47738ae05b453d13cf7d1f0fd7672c14b894afb728bdd26474b5e74e05444ab12ef13bfe714bb1c0f36cc7ae69fade334ef6f30653f9de5715c4fd049f87f1e7d05efc27b7728b782e6d12a1526530db9c2abfa7f5fa3d6ea23bd446e22e55ecda8f5f8feec5d4780b5f7d73b5ce7e50554e44c73736131cdd4c3f12779386e4746ef4756fb5f13ab4a6b0e12c79a6fb1b11e63169cb5ce1b7a8e6f)
(br 110
(pk 3 3 0x8ed32711)
(br 115
(pk 6 20 0x13aed0ad4ead239246e274b90ac1475bb5f8ceae47c992644254fda66f08f7fa4bb6fb4a9c8fda2f)
(br 102
(br 129
(pk 9 39 0x10fed7dc398c61dff5ecfa54b06ed8ed16e705533f82f7693249beb773b5f17c1715097980a9c7a5384a0bcd7ad7486442ecfb6d5a1ab04c8bea307c7d9b7b1b55cfc469fc5d11a7e5173cfc9cab39c2636d4e0e854159a09db973c8ab4fcabf16471d89e3c6d356dba8b68fa9515b520b84cc6ff8bbae238ef68e91c1f3f1d9ca047b5b8e1ab392ff6a40f70e2a41f177942ecff3ab44a91c089faee39ff6311cec3f273940a6a9934279fce58f970271fa194c4f3fcdf079de1705a0e305f06a51b9dfa95d10ac65b5691cef037e1b44cdd1394c04956d8e36ad9563f6bed75edde4b5b629b8707f25c9c06dc6df796fab65bb7413e71ba7510eb81777c7f29f524fa8f47d21da154c6d85c8c2a47656ad7184dbd26ef6588e3f35f9252be0e95c45cf191f5c77f8d0c53a9a3abf6590ef8a2e97c1cfabe3c6a6d7bd9e31121a763c1153427ee514cda8fe1c156bcd0fc9c456da176e71910a8108e5d4790bbd353a8ac867e52e3b74115301ca85f55f32efd4feb0959fa7daa3b075ca6d5f90d3a9a2724b5d1f3f9ae6be901f7d3)
(pk 8 36 0xa72acfa235fe255de4644174988bb2e9d1e493edb9fafcdf829a55e901cf69bea953a820b3fd2da7d69154fe34c85aae1c929fd7e63010ae95ba0a68bf2a15c8ffba4a77b053fdd20f90d762f22bda7f20cd1d9560b57b4ca9082074fb95a7a0f34f1c6d9e91a6a3d8e6480fd844f7d24e01b33e8c9571957fc4eb75753b1d1e46172e3ee92ffbc5f0aa3d8fae11ddf56afd3f925aa427ee1d6ecaa5df6558ddd71787fa64bb4ef62b9381e7de3a3c8fcc372317dff6bb7d162bceaf6e75bb06b347b49f54d1a0b8c69d655f6b711a996f5a4ffff970a853d202825bd996f2e31e0e54b34fed28fe72ce2c2b4e0de5cbacac0f5691a342b7fca1147))
(pk 7 21 0xd8defa6e8dd0abf36a0becb71b55d3a110deae36465d06e7c57277384e37a3bebd0880f249bda6b7f715cbb5d69f6b619f2985404052246ed7d4751f07cab5ec8e83be1bcdf064eb7d5d26ceadc3fa08edeb4595da74eaf077ff9713e6f7d8ec4405defaa7414bb2aed6f9b46e7e76e9)))))
(br 159
(br 158
(pk 9 34 0x6a9bdf65edee67459b5de279a07f5f57f11c79dbe7744abfed49451cdafab5832cb4812ac66e9b5ec86df69b5463379ac4ec72d8c42e71984e3a2317163f290e7107a9cef09d5e6d69af6a6627e3c3d7f8b82ca9f8b45edeb158ba6131b95a44e68a9d8e5b05cea0eac74a863182b63729b86f830b730dfa9503c4b4a77ee4a6c363f6fbb65159a9535a612113d7836757ac87539ab8e8a63837c7fb1d54ec1b444527838bd8ff8b45a4c60ba6812698d7b1bcc5364685b228dfde071a9b59dee5d33d7f63489ddfff19d6f60f521f88a041e21f173fe42fb7fbc9f6ad4ea0e620ba951d40f1ec3f456913afd0583689e6941baba5ab0e6ef946925e6577ba9c8416df5871ac0a086f353ba53641c6c83bfcd44e3790e07b94efd496f1ac636d793ba03e94bdf105f2c1f893061be6bd61be75caa7e21bc2e239a9fc84f1d3883da6a5d9)
(br 179
(br 127
(pk 5 16 0x1cea529e93f297edb2e2a74d0b4720ea9d36dc0a477d7ac8cab)
(br 129
(pk 7 20 0x1db7f4df65723aed6e7ba1e5512796ad7fdb27939d18d3f58e746cacdfdd2345a59cd5dac39b2aa694d3c8e747f584b2c8c4e56dac637e6bed952b7dc95c60e9c89c5b691b89ad726f319efd0aa226c991cdd63bec45f9cab3116de337e9e3c4e2ab1d35cec5d4e62a547521cdd4af591895399b)
(pk 9 32 0x14447064e1c8539afc8db61251733b444772ff8ed82efa091d9a4f1b24f7fd4a73831db7ba9485be0ad5b45bed3a46f9414d659b8ef6e8dcce46df4165a1c43af9b2374d6fa98a68a33d044c79288eb7fedc2647631eb5133df7e318c1bd7ead90e471909f68a35c747c90ae6f1d7915f618a671ae9d955295f3a78c3e7e03fa48ac723b88a3afb7c8cd16fabffe23d342afc5bb598cfc0fea8a6aa2736b1dbd6c7374eb529ebe2515f9b82e4e08bb4adc39d2ab096c2fb63acc8dad0abf7d78da667f98c5d8ea5478f3a40f2972dad36bf05d889d72b30ee89feb73c599eed8fc1b5a2d717348ac72746dd2c7fb15231dcb4bb6fb13c8a0eb56df77da6f181f6f93826d933d366ffc81e452a926a602e3b44e7f778ccebf5105c085916b45b47e254aa4ee92b7788b9b6471abdafbfe371d9f3a416a1e0ba9402a27db3cd9120b74ce769812e5669b51272d58fcd23b32b8d235b4141936128ecbcc6ef393fb649cd937f4ffc5136d684e9aad5bbcc766db319237f90ddb257f1cb0dddeaad602ab4059c22ab40a2d1b98d26f1acc8784a6df6fca7697db1d34c6c55c1a21f31ffccb374d9549ccf430bcdf66dbb)))
(br 109
(br 161
(pk 8 24 0x295ba63cb0f58987458763b561688414f5996ff237bc8e3cb931b75b676f008843bbe5311eb42ea5525325424d8c8e16815b7ff01534f263774579bfc92605091b86d84fadff22887533fcc63479dd447ad1bb30be44a98f2b0a7ff4d3184d18248d1baeb2109b61016da0ec88f5c93294c457936e93a048df2727f8ddb23fd4c4d536cffc538222dab0757d9dbca6f2c60126f399ea520ec653367fe26da192736f4ab647557a613b79185ff13c13a716d0404a677b19b2af261e6dfe4a7ad04f051237427be07413f2958c6d97f8dd4751)
(br 167
(pk 8 23 0x7adbe4fc76bebd9ba75908ddae63008ed04fc9cf3742ebbe07b88dd169eb987ece51c81d92b437c7533d66fa3f913a72dd456d05b2453194daf91677eb5eecc3af7ca6aa0299ea245956d14783ebd94dae3f374c7376be4689e9b6bbe9b6cb5ed1e3f3748d37e5015447f17bc700ef95d966eb11c55dcadf58762e079140ad4b648418a72b3288ddc7b5614c7f9d86e3f9e55abfbd6ef07db263e5ff83f511d9d61478ea4e4fadb23193c5747e386e3f9eb46b1cc6b4a60dd8ffe1a983e598ca6aa3bd8cdd792f65572b7df63538e42d12a94dc5befbf5a327)
(pk 9 30 0x36cfdcead6aad5a3c6d9b86da2530765324ffd6ac260c966e5ae9346138df888dadaaa6995bdd3879d07c7e9ad106f5ca7f6275541f3873f09fd6d85aeede277eccb271dab8579d73bfeda1dd9aac276f1c3d159ca2c1d76ce7f58ecb5647f63955378a656a0e4ea741211fa888e89b9df62789c8a533549171c45dd45309bc8fc4389ea2092ac988741db4c7a539c8efac14a709e0c93dbe0e95c489493fb24d9ed71d828a35a3478cd915f2289b669348b136324d1b9628bbde4ca8da0b7623a994e13c14a7b231c1535a3f468a9d957d1db5ff5a6c72db4d02516faecdaebb49a3344533946931b7bc2c9bd95b6554ad6aa094d4aa762062bbc4ed1237d31387053f9d3bcee89da2a535bcb307b22793623e8a89df8e76ca23b6b9f66dee84d76df05014d34654ed7daabb4d0f8ad1b3f26a28254c2a997adc684c9dd74991b7627bdd228fd181d623f81)))
(pk 9 29 0x6a809b6fa360a6aebf63b971139e4d26eb8b1da23655918140db968bbc0aa7477d01fab93d7c78aa1b37a6ef8a7e634c6fecfa672a8dc4af3237ad6adf655b498f946d1de0795359e00b91546dcef333cc66c26f3e7d6d23f3b0e51b56b187735c909f1d4a050b4ae13d7b65a7ff03e479bdbe43dae0b2ba9c0af5b955e47367288d1faffedb24a4d0a476302eb3468918cdc4edec264762ecac6edfe487e07b177dd704c2da61fcd00c118bec2371198dafff724ff23b7d4cfb2169a089d61d1d29a6adc4f62edd34cb336c1703c6e03ca47a5436a33a8b3639b1cac6c5c0f1b91c05ae135e0900c1c46c69bcb0039b1b757b69ceb7c8a37ef1afdfff4d81e472d8378ec498df69a377995f36277d0b5278e09d9637d25303dff63a6e941b4e4decb59a6b5d76056e1be6c13f316d5e3cb7437ffc37b191eb43189b4c3f9ba05eb4a6df638b6ffa6ab8ef7fc6e5b4169a6adc47ad0fe6989995e2e16e9413df4d80dfb1))))
(br 194
(pk 0 0 0x0)
(br 163
(br 129
(br 158
(pk 9 30 0x15af46eef1135f1ba357561cf278f2df6089fc786eb7862ba1cca52eea47a792df8b82d8913b4bcfdc2d81e453d56e0c1fb4a9c2d47aeb1d4c9bb21b864b9e0bab5b2cb36f16595925660cbfd7f0c45d153f1380beda53fa6b551eb0e5bda9bf15c7ebf36c2d429251e6d12a3567f8540f5fd446239120cb068f94c756cafc1cd96bfc9860c4b19215d47c8a254f2d9ff97ea747157c372acdfb1b2d4794ac8e3238b9fe356a98dbabe21f5b0629def46d93becabec5c4e6b34fc9a931769f1c0b84ff71e095f154ef1a4c8e53f781ed52a812f26a7f7d86bbecb3efbfdd7e4ffca310e9cba4231e0ab965a4b49cc5d4feb1eea762047bbd9324ecc9351e1c3f02ef746e38d5a953cb657e254ff6581e471b32c421d01e364b71cf2077bd66720c935a5daefad1ea991aba2e9b75c47499754493d96b)
(br 179
(pk 8 30 0x3713b145b520e85e47e33bd7e732f2a9073de74e45dc611b78fc5498e7f38d4c5128d85b61d03a36103c458bbe1efce35314056a7c535d4876dcf88e3abe42272e1f3a7e6be279683b2fd518cd09d3aae0a74edb092299caa1370e8fd20b7dc9bbe7ba6957d950747e222a92b65669787ece47ab8467c3f03befe303af7f31e3187769795cefed661f99c25ee4acaea200fb64a645d70f23832ed3391178fe9d26bf13af69d129ebf195daa0e8532f499e54e3dd96f91518a672bcd26aa8ce93511e88ea3a4464ace6cc084ea1274466e5edb5986e440efb80fd505f6cc6cd0448a131a7f91c72f566ef56b2d4a2ea11d92345aee9662f0bdb68f79197de47114d5524c255cd9516b)
(br 161
(pk 8 36 0x1ee1b08db3b972bd1cabb611fc138cdd46282be558952be726d1529693f1ed55ec8a8b4e8db570fc9c6d4ac843bcaa682a1fd3f0e2bfd9340857dd75c39f5a7f2113a487feead74ffb995ab427b74ea3d47627baa81f8091f615ede855eea224e6a754a7f9dd5fdde6d89e2f8323f5ed5ad7478ec846e27249351c9309a954c729abdb74f5e58f596136bb10eaaa2a814ff3d09b5d73c593755a2dfdebf832cb790762574b146d6da36b)
(br 173
(pk 8 21 0x1443a4dabeb10edb17436448e9f63a9c09ece0ad51b5751a28f8c4a36a37288cbcef02e51f737e7fb4aa05ced2f09a7045d1afd6612a746a3802bd9cc29ce7be2a5169d00aa7768a9f729cbfd602a88a27e179d91723902e8d952ad26577b8942fb6854c73b69fd64e672dd1154c3b3dd50fc3a7ae749d0fdecd1e976fd884547fd622e5535d41d1d87f23944a6289f91a5e2aecea40af9141d35d5b081f9a23d97ba02d287f2e7186fb4514d8c5139349a1b77a3093936c774e51b877691528494fd60e95c724c3eb930880b26a209545da47aa6241cf7415beed6aa3ce88a6eb7c1d14669f88e2bd99ba0fb7c777b1b534bc47556b)
(pk 9 24 0x1109b194599daad5b21d7d2d15fec579a1fa324bd1244a94f1ef887354dcdd6f827d61f8ddea69deee94a5f8b5832204bd6df77f8ef602e278e47b683f4acaf3a1ba6a0e5cf131e87f1bb56c85a53f0df7cf58dfb49a8f23c7fb1b47a1203fbcd6f2b1b9fb2abf0fc8c254c12478fff621e37205e74aa41d44d2845b534f5df824dd3f8a6552c64da9690c84d1758752b7588a91e3d67e2d87e6e33bb7a57c4f21b541b9f9d52d625583d0fe76f78f1c67e53212ad7f2345f6826760c83bd7df9f19c1f9eb3f8d4a8568b4fe969b5f6ed4d1b1de6d538be253f655da2f511bec46772852ffdacab069a239fced1bf723c453e0b8be514d0fec186c2a46f75fc07fdec9ae17b68573f1d909aada245325415b1244d7169de22db6c89adaf5992ef0fe4222169241936dada5a1fefa95115f1da31b5da4766516b)))))
(br 109
(br 117
(pk 8 27 0x1ddf31c9a257f2c924cf52a07e048a311b936109a32f304c789a7eca4d7f89a7f264d477fc9b3f806f623e52f69af72717f462313a232c7a257f56898d5b1733cba09a323e911d8ed22eb1dbe8b46269fc799e2ea88d33b7b1872a9f6da6cbfc47ee13d98760faf0091622e9934fe6cd7b1d04af361d2e7fb93114b44a9dd56afe131ba08fdf655b9c6d6d91f7caf8f08ddb94bb3b2499ef3145d748c5d01b305)
(pk 9 36 0x65027a47ed6df61bb28ca5e07aed8e59aecb35d82b5b6902a7008fc4ef353b4b18204f2a059fc8f79888db46bb6a00804fc1f36b56d6ada40b9541c8a6ba2697ba0fb5b7d9aa11ad79eb1a9de55f3546351fd5a24e755e1d118b50423af6cac3995e6edb303ff3eb13beb019cc57fad540e898b38d224e69a700b68bdb449da4dad6d1e35af2f6baa21fe5797a57c9c049fd540f0bc4d660e975b088a9cecb32cc4c15aee4278e36a6db58d2aa0b5b138104e0e4648d2c94d3f9268d1511a6a5541dab3a8253fb00f3872049e095d00b1328dc6ba235a704a4f5d5e68ffc5135bd86d534fe37e4cf5eadbbd4a51055ec938207588930528abd7f13ab4bacb7209298e44f5c63628dba3a45d02b5b1d4c965ab57f078044f32a9daeaf03ca75d20fd98a7f29b55371c1502975de725e4903a4e793925ae5d739b607b5bf30dbfd6d6c03c3f346decb5fdc85fdb794f179cc9aee9a295f270feabef31ce9460d53b55b0fafe2f84e005a8dc88a96ff0e657688af81590b2b416ad82607eb63294d7405356c237fb1af984ddfb95e1bb4c1e5))
(pk 9 33 0x1afdd995da5722d5b1874581e52affacc7155ec6551799eb28e93f8ace73cff4ebf27c62ba6bea55fd9deaebdd6c9154c3d5d6eb1c56b16539e7c5776f14fd61886e9f5de54587f3bfd7069c1d8df174f87f7fcdd29a3c1d2f2095d2b1ba6c27622e72978172f99da4086e6ea3e0c56fb1c06bd34f1b4a8be4fccb00abb7ce48df2af21aec5e0782da83104e982931799e9c1d47a57cab5da7f6d26855f02af7fe9c9ad426ae6d804c3995be2f83a22e22b9f8728aefdc09b1c08ae7e8f728bebb70e1cf4fe623bd71767ff65d9be7e369d59816d1036f7a1424138cd5055c27a2c2437eb4f81579754e8f70ebf231d83a930bd220ca7f36daebf0d84a3f4aac42e915349f907cc2fe50bde97a24d9de6369fc165d7fdda3df4a33d63d025d67916834e094306cec5e1e6257eaed6d5af700b39e68d4e23e322825be0e6984756a48ccf1103f1c2f01e51b6bc1fab9263ff5b57205f67391b7dbc63b28bdc868d1522f5391fe66b760a6542e9c3c1375be36f9ccec70feee9ccf2ec14f1a9d9795ae517c8a7ee1dd7accd5eb42328fcdd1b89e4e32848dd7627ab4750288b4bfeaf76b7c03f2cb5f909a9445ea73147)))
(br 154
(br 109
(pk 8 22 0x1b43bb70de84db799a88bdd14f6fb2370ddbef59cf4e6d114b53addd56fadd7f0999587476dbbee90875d7375025ba4bcfdc42edf686f3f0de7adbfee451d8fdc8da8def22a733dce9d4d72b7c763f215fd5a2fc12dc45eeba19276c7f276e1556924ef423b4d4791d04bb5e089ec9935447e96bfe3b1b86f5e6bf04db569dd1643764efe5d1b1de13ed9a9bf2657b6c444922e968874276f2fe5520c8b27742db8c5c3d26c5d95474190e9ad2971cd41fa088d5b8d6d3953bcd26472bd448493fb279ee936b8dee76a90a5a43ac5228ecdc0e87ea2264d28975174274a7ac5619ada377a1eb7dead93c262dec91cc6f0449f642021688a6a0882b6c8f5bec6f21568fe35e9aeda4509a3)
(pk 8 33 0x37d341f7fc5b4febdb64dd3ad3eb70591875014d08cbd66beebd84a15eafc8e6d8472a090b55a3c7641edb9c9bae657cccaf29ee6d4d1b119f8ce3379952bfd08fdc26bfb9cdb0a8fde30f7b4ce278ffbc6dfd65446fa6d4284b2b4e1136f5cf7f307cdf468fc1f4fdb906f61fb7cd42c82ae7b9bc82768f7239470ef50a455684968eb55a7c362ae699e42d91ffd82205abb932af34677f3bea3dca3789eb71f82a85aefb3712d2ad0a0f99ef58de42e70ab5e68b63f7686d1472ed88edd2136c0b3f7385505aee50da76bc6d2b99e5f8594574391759fde6d02c27dd8c8aff4ff06c5a09a719fca378d51f2b))
(br 129
(pk 9 28 0x3292bff49af593bff95f1d49d356f1854eb9a93f6d08bba9dd2ac7f7b77b13b6ce3de6bbc26ed5b9199daedd50f17b6d472686484922afb5fec78d76c24762272adb62ad5449b6deb4d73808b78fa73efd90f9f0ceab13dce02271d9b6c641f7daf61376be8fc8da91b27f33bd66d21e02f7723ec7bdc7d8f798491bdfeda8d41d15dcb752ea57ccad7128ce92f73b69a2a8f0645f1957f263a91db2ed511b090bfe0fbd61f90b9ef6375433a038fb6958531fae9dbc4ae57dceef3cd8e7c4695f31fd8f5db909394e2a4dbd5b6a8d4b748c4f094e98cea5ecb7ed816249e50259a1b37b4d259d7d117f5a7f5290bdcdd09b5cd484df64621129391adb6c2095d4b49d23914c62dbba1dd5d36d26631170983a056249dd7dfb8ba4734dc0ea6908b4ba84c7ebd995adebf9cab45f7fd6efacb58a22e21e1301120c924db04a3274e445fbc73ae39315735c8d0faadb421d911d34aed9217a4611b9de24752563244aed5d5114ac989c0484eb1d8b657479256eed41cefcb1451d546e97b6d97bf58f2aa46917215cd7b9b2422fa8beb56b)
(br 117
(pk 6 17 0x15e6d7fdb8495e1345117547922e6cc14fe36927173409a36dffe4d4662f3a579b6b45eebd351c49b5cdc958883beed69f)
(br 119
(pk 9 31 0x1cf7bcc18a9fd1e47112159fe4712b5b6bef30958d1fe44f7721cfb71efde8cdf7ad7b6b65482c174fb94183075fe7e3fca94fe8f4db762234fdee22ce42b3d39238a96b69fd446eabd3ec57c1f36bd6bd9ebdf1115b76c5331a56491ff6e7e3fca605890f2de3c8e72d728f8c6232a6118d8a6a15db8bddb8b43f6710afbdcb2af75742278ecf52d6fab41970e4acdb17dca12723f21ef305a7c1d23944445499d6f3bc4477ae94cc6c46b12126d623dea22abc68c3f673967f1afdc728f04128742ff2a3c87b2ad76cb2c8cb791ce4aff44988634f476510e7bcd1ed6e52399cc556211142b877995eaecb4af96ec42462e46b1cf2de7f1af2a9d05b21225108b595c6b116599694f47a16d93f1ad1857f1ade4e95646d7af602e1c841293395bbbc848bcc43bef19359c1732d5d3fee6591a38ef46796c99c054adf5878233fd6a04add966a02caaf68f4d32bf4215bbfc56d9501e5105ff3f8baae116ffb8ce6d96162428b0af65778de6bfa4c2d237d2382dc96e9fd71b44922d62ea6b5f5ec1622e570b5b26a82f70111f9ce473c7fb5c8b6b76873c1f79b94585560d645adf6d0a9f2399c730484ab5113)
(br 109
(pk 9 27 0x1954bdefa937cb523a9a91cbe7bf2d5e5b96f7b210ebee77cd0926fff647def28bdd04e5718375bddb52a43c845f47bec99348873f4ca8d5be589ffdc61d16450657f21e6db2aad5be560ca19ef67bcc224794673c105cce7f7fc99ead6d1bac5e4532a8d598cd91b637bd188d46427a8e1396e3736dec041d6b84aa23b3e97b271da4c5d5b2650dd4cfa0efd88d1ebd1af9af29b7c0e8a96ea20203b6ff6146f661c760fb6cd7138e78ede7deb8083e1cf0aa74a20c23689f54fa36beedc1d24b55ff07c76519fc03ada9fc4e57af238c76513d1ceca941f6a368ddbe18a1b44b7be70c38dc7651738ffd7ded4adf6ad873ddb60f6104f7b5b83153f8edb0a5b950dbff8db3742213bdb4888e1891d7a4cf54bf5b088917174ff5c6933298b64f439ea54fe96b9df461c44bda1827e3e892510eb27efdb1394ad97d974047e6d94508ff392990eb8ba1d544044e16b66f61c910e799e9fc7f0428c9b5c752a81dcb419a294d507bd2b5681d1179b655a826a951124d2c57a8e462f76e1ba1229f6fe22168bab655a471b51a696e18a1253f92feb8dee515ec6ada36bb4c6a52e8c399fae5edc8fcfaf760e327d3b13)
(pk 7 28 0x27c7f8ff22c4621dbafb757fdaf69d4283ada463ccd4989c22cffa11725bc59372a0ffe8584509f609f7c6d49a328ff722549912dffe35bd99cc7dc497beb90534858c9b6722a11039fdabd05ee1adfbee6b7541cba329e36373297e4654d76ec9cab8855636918979405b15f8872d1ebf90f6baf67d9af7eb9f28db1518b381363ee679c91cab36adfcc673d51)))))))))))))
(br 129
(br 155
(br 111
(br 117
(pk 7 21 0x11a7e69d5ca0b8750504a1e6b912ecbef311bd72c95f7aa6b9cdc43c269f0288919465a113d1694a83e14ddb2c2a6542a482b602b78cc68cca22d6d0a8b6d88c491216b56d351632a4f75114b63c9347fd1950bafe223ba560f3974877079eb391f4f94c7a8a89c3acd377886eff1e83fcf)
(br 99
(pk 6 21 0x36c0acc44631e95f6f814628d3e077cc95f22e32891eb388c2a958ef029f374245f7ad1ea24d6acb00546ec1693588be9f09095bb02bd7ae05657c25966ba4d779e6549)
(br 180
(pk 8 22 0x1bb4c7bea1eb6d8b2f5c247be79ebc4128c28aeddf0e233cff5f746226c72ee5c2ea2dc75c4f21e949a7af3d1e9fdba318eabb9f0dc24f4657ea4243d49fe133d7a2ebb35f1c10f73cad945c4caba32d5f0b6bb4f90cc9f745d4ac9b2e6398b74f5ede71bfcaa54d396eca2317b7bd02658dd319ebccce497f8c902254f246125bf494a53a6f3b49ce6eea492769b9e79bbee8ca7ae2794fa4f2b36da8ce626318ffeed80f9f3522fd5be5691f9e31765657349a8621d9612632dfa4f3c9259a1b4a14c5962d29)
(pk 9 31 0x42bb8a51f58713d34c6ed2141f2179cc65114a6f125a77312738fba49f9996dd2ec146ef9e79b2cf6799741e12b0135095b6dbbde33a48ef0ac67d708f8c6ecaf8064d1e4b00a7eec09c3f55bcb06e63498bed76588bba3c3765ddf682c9127fbb37614bb428909cdd2e98d34d4813884c96127985df11c58f1d38bacb49bb41fbb69b49b5e846959242416f462d0fa16e79cb766d05724db42a690ad2da51672810ee896e8f512ed014591c6e48a82445da9de2d52a4984c2ace49d2825aeddab5e9c4eea7f39245d6282e2c2a54c25d52b57c751bb1e649e442adf73f2b0496ecfe3d318903fcf32b27e140f09b19d06b82ebfa361495f0f86feea953cade169c72b04f8c0361cc91ddb9eed9d59b2d1e1ba7f016fbcfbb4b8724478ce86f8efe2a9547b56dff4bc9bccc5945d1c3aef114bfe12ac6a54bb7903c5d9fdea6710c1402ae8fe134bb4ae7bd6eb))))
(br 151
(pk 8 27 0x67388d9882eb34fac3a95e4bebcc9a4d151b0febb353ac6ed7d3e6216cecad6319e953bdfe31255bad338ab5e6ca38b1867631b5db526a8d739a49e8b18cfacda77e06deab4e2dd6aaee9424c5e588f6ab18dd7c50492a6ad2a16f92a5656ad21cc9329ba9a569f4648ab9da4ff6217e2a4ea573b554465cb5d91edd15b4fca12f47a8dbcd76d553a342597c54c32a3b2c0f13dc60e04d694add319d418feb9cf1c6afedd05c1917d26bf2deb303d0acb32bc9c5760c8952ded31359fc625539b492cb7d7784a3)
(br 121
(pk 8 25 0x5b854440af55f9b6d204a9afcf5ea3adba6dae80acd4df8ee92b2a6d8f48b48da8c77375de254e609535fc68ee13ae02d9bd56f118653f85dbb8f1dd9d2c8f1690a25ddfd65813124afc7a3ed33fd3f90a8d1bae799c2544bfe7f9a644c6a677eb9977e319b5eb970949c1fea6855dbb2ecd797771de778ea27596ab489ebf03cc6046d11c62496abe0afbd6773d0136f1c23793beed4ff4d6cda56422f9678aaad99cd4e56d6d2e6da1425defb4e3cc7b758805f4ad324c624158d3edfc538b064bb31df90d2e3163c786d942fd3fb6dbe97307da4ba57eecda8f29c1e53a3cdd098091a98db8ec419f306d123732dd8becb778cb7e0cb4c45d3f895ead2437d49)
(br 161
(pk 8 25 0xa71279ab34eba7992eb4b9ef2cb6ba7f3cd73fa3aafcff6214dfc4bb73c6631a3ff1e2a79bbc052e85129fe47468eabf5b91e179308f296b9a85475256fa96927706e02a71483eab6563a80a3f8774b491df543bb3c991d1547a88fabf14b5c854b176e69362b75fcfaa24acee2547502809f72fb412773d3c6d7626d7aab8569757e266e8163d1d6a926ab248323a9e51a2eab9dc5a0491ec6fa4b625bdff2399d18a277231b)
(pk 9 26 0x311d40b915870a5180a5ceb064b7afcf5f133877292ea58f59471a74f8a57e8e0fd2fe86ebb1b05b4b1ba3a3d9d69371338caae772490c36bff50b65d42b41cf4f29314e9ce492c49776611463b1e48f5c93232afe926ce2ecf44ab93e6bddf1052df368f7c937e95112b91dc576ac91f98c5f57e791ec8dc4245412653133dba5c5db38dc78fa8eef4fb88899d2e10c3f83eee3bbbd74c9128572492f8add1ebb6a3bc1c9d4f8091ccef44bf5084a78eca392ca475dfd124ea25440514ea26a6de055177afe8f8a38797487b5f6b8881551113fbb2ee3492ce2512aa54752e32751a253d053506294c19528ab6711a24195d3fc3ebd3b83ee71f8546dbb47930910644ad5f11f792bbef1b7d52c1b16896f21c917c2a7ebb12bde85468eaad14b5a2fa344535f71cff6277e5851430b2c95b6169bd66d8a31e772ed0ca6d7c4bd4c4daaedd)))))
(br 151
(br 158
(pk 9 25 0x1d9a9e8a78b9e54a838bfa3c7aa265a9e97b8bdff3ee6d76c5ca61bd2ed475768f88e8ff39a5a8b2ffaa8c50c9c5bda4a61717e8f2e60cffdfec81eddae71de2e4322bd6a90bdd38add4874bab7bc531f6d514f4dc2f29d39de49a6dfe356627a35a6d4f2e2a9eafe971ba9c97ad77a385e97dd43197838bfd2258c1dbd0fe951d23955be2973bdd1b2477b78ddcef54c8abb4d83c38bb28394f26471bf11a9b992c5c4a433cbdc3fe702b2da77ad4b54e28a1b85c6aa7ef29e2da4426b17bde5c0ebbfec4e7b8d4bd4ec6124634ef5ee65e90657e3d9b38d289c49a4f58ab54173b7f637ea1f87260f1e6ab33d6ab2ed45ee5df6f89c7190fcf63541de9360bbc8f2c63c8d7ce9b1b3dcc72e8b1eed4bbe7530945e294d916d52e6fa9907110c8f7669c7a0ffbeecbb62632129e2d669b4b94d0e26c771e2a4c439eed939fee5584aa2fa4e7784b2c435320ef74cd)
(br 161
(pk 9 29 0x7dffb3924766ca8ade64bd13dda09e36c631c1cac8f55588ea6c8c58eb46b460da2811b1fb8eca28f5ba6cc44f1bffe5c117ddf41952a3aab4aa5146adf61cd9356d4a948d0f2ff675875bb65f57f288328f31b7402f2651ffc2827bff2c138dbc9b79148b0b1a94b1765da15ffb52468f22df8f1a365b17127b82a3cb17b98dba0ca2d2e31c981d5518c2e8d5bab57e6c8559cf75bbea2cf4ce8c3c8a2ec6e762553d5fbb55a46297db656e0cf98f77a853accec5d4a2c2247ad531afd47bc086dd51bccab0b46d6d957febf064ceb786d3662a515a5b3190e6485bc5dfe05d1a12f756988d590f0a3fcea62f962feb4f58b9ba851611d48f654c231b46c47f561c6e3d6b6318c9e32588c95118fdd60ac671aab520e6758a778d8c37064e54e6d76de326fea349b157a87f6ab4d4deea2c6def1992ad231b2b4bf6351054c6d63198bedd17972d863bf23219144f09984299889e23152de2e04fed2d9d5961db2caa8e6f74a6451b9d65142b520e61fcc6235ee2eb15ba1199d8c870747)
(br 176
(br 194
(pk 9 29 0x6a95622494f99cd4758d5e7acd986edb2562a42ab5a712b121650e59f9a0e0ac7e6c934df7093ee527d79f782b69d543f8ea7eedbec6eb315214cd3d139789e59bebb6ca9aa30ab36bb6b0bc36864d93f3a932388e49cac8fff99c6d7c862e1f370726d354e475dafd3a2946738d93647f394cb576e36f2b15213a1b94acd38d521cd8d9b84f09da83eed86d36239b9dbfb2a85335ea5e1780c94d3f78d6c8eb5c926c322c91e25de9d6b972cc094917bccaeb366bee776e9c23a7f765624b58eff71790cf7295f95d4d69b13dd88f8a7549e5594e1ab2377936d685d521bccc391f248dc529b4addc21fbc86454e89c4f1acb97612f72ed9f9c750d4bc77bb3d2a85566b7479ca4df4972f8ea2225a71afaa881ab9b164ce33f7af8a1b5bbe8bd7795a0e6568729cd6611a89e53e57951aa9c942f395c7e67256adf45e549e62d8679be4a18aadd691d95b6f2cc6bc93bf2b254ef793071f2b4eadd)
(pk 9 33 0x1dcb6278874bc7cd647f54ce4e7ee16d4dbe1b23be63258ffcd557523e61d3e599ff534e81f3f0d8eece6b293dcd5907938c4ba386dee624f976eeb3ef68b88e83afc7f355908f2fdb037771e29d1e8f36fa8c1b127fe511ede85fa9a6d1a14eb76cd177db5087ef0d592bf475875514c7b5fa0e8fa3aa554e34fac53247a53e48a52eb0eff08cb67513f2e2de5511bba7c2ccda0e0bd6f36895a7156c5f44653cb889acaa75bea6cc50749134bcd57f564522c91a7c7b3f0aa362a8f1dcbb4fa48899c1c675ab28f8dd34190a8fdf5bfdfff1d66ade4971de9c4a7bb363564bbfc471511b9c76a617a6efcef6a5391bbca47d473cafc6fd47b99d3e273493ad595f88be99cdb1b8ffbcffcd0a86de562897ef6497e5b4d8f32a8f643bc94dfe032f26ac79f51d44979a389e1cca73594ebb33ae30e635b56f9cfc3bd486dd))
(br 162
(pk 8 24 0x9f0783b8f9ef69fe2db529bb31d8f7e89e8e895a92a81e23bb38a4906af545e25779263c73aab6fb46ef38a8e9540f55f24b5215f0b247897f0b8f47dbd2a8eb32d760fc19ebd5246efe28b9a0b652a226c8d16a5c1a151a39fdde8be1db8db8f72c7b1f1ef7d39ee8abc40f36c8fcb45b58d665d391cd5a8d39ed495be3138a4ab113baa71f16562393428dbf2cffe2e5f83f064782d7fd39ed4a3b9e3df6f2b42e2547aff1e9a9ad6fa3f354c1da3be675a73d15a1516968e3de466b5c6e7114588b83a9a47d384e3b531e4957608dfbc6719a47365da8bd0cb9f9b2c9f83f9dee26b3c9f9df35ee9b09e5b5ab60d7f38c74aade5a94a6dd)
(pk 8 34 0xadaaa990a7ecb4756adede1fcc22a5c38ee68a63f52a872efbc85164979bb455710b676f5ee8f63e7589e45528339fb9de4475d609f1489fba2e426776dc94f9e477c7310ea50a8ea6c5a587b57c4a635f0fd54ef3b0ff06434748b9a759e78bd12de2cb539d6c1a6c753142a3a53a529462ef3bcdd3536f2cb0ea852d91dfedd39d36ed3ad15b56deea3a9f13c763f3d529e754ad70ebda2dff779154a985da27afcff9ba0e6d4a3aaa3a9e49c2d8f2aa1705e492ba9acedc3bdc6bc5cff894f84f9a7abb461c75f9a2d8bfec43a6da94584a5d1d769d68fbdd22b9c5b529191df3ac89b33f3a68a79bd7dde42d648f273bde4e28ad5769aba6fbf50bdde6247fb8cb3caa90ce284ddb5492bf11d18b627769154a7589ebfa3ef329)))))
(br 159
(br 161
(pk 7 18 0x11994139b9b1add6c94c26d73280ab71d4c6a24ac4b64c926acb1b91fb8367647ae736d63dc3b52a993e95ab2bf13329ba3ab111a516b72bcc769d3295daebf5bbfc314d944da058f6701479f71272c769d2377194c596468e1966dcef701339eeee47ab9dbf58c5a9246551a7)
(br 158
(pk 6 18 0x24a66e2dbd66af5fb22a2d3bc4e5ca295c7969cf7d9395e445bf117bcbf0bd36c78f6310db2bf7a8091d4ea551)
(br 173
(pk 7 22 0x8cac9bee4ef4e29c4bee8657027bd8cdf9b0efca0a877789c76e72289ec752af6d95f848148c86729190c525f762acd1db2aa6e0ff66aaec259a9b26cc7666d91bd463576b0f79ac6a27db5)
(pk 9 24 0x6eef6ea1486e4d2b92dd23ac3b2d26673dd5426530dd0c75fba27e26385ccb7b94d26e4cd19599dbab717aed3090e638b94e33f3bd66bd91762fa77799cd6f226a9f8895325308c5e44e2da945921cd88f1bf16be9f79a94f7f745bfb1be2902b69a689c536bea70f8ecaa4294d9f46359ab7a69a2f139dd3ecb4d9d7aa04e6ceeef2369df8ffc7a6ddea718b089a3759afeb45fab9ded61b8775aea90cd6f37a97a4e3d4e3bc19129a1b7729cea3b8ab1e47fdbd5ae73b69c9ae6c4db51ab592449b59dc1923affbdd17e4b978a950c7bc2e49afd5a9b77819256bb23bcc8f0bbbd265ddfc77e504b6a6cbc9b670bf2f149deec6c493685f36d68c29ddd7e6b15b4ee526390953c78ebc49aa73cd7e6749c782e3adda888ceef3359564d6a036d75fcce9317eeffee49ace63cae36f7852559ddeb4e0977b13afdc62672baecef6a6e8c5769b0dfb91e8cef3beec95b2b19e6afc5b79875626ebdcd59764a9aa9ab781bf77708d9d1ef73935988bf89c99dd064bcf32b57f764647b93d7bc55e53746d23f7e21782e493979b94ce6ebfc1a94a7ccfff17989cab23b3b9ba2aa7e6ce7f51899f2ba77963))))
(br 163
(br 161
(pk 9 27 0x12561145e4c0ad62bc6add49cb2c53054ab78dea36cb13eada3c9210568dac17125a8b7a59ba098532d5de63fc29bfd2c8eaa8a64a91924adcb3746e9d42588e4aace1744b28854b79a7caacb377bc6bb118fd83fe4d7ecb6bb14eb5265a3a98b25fb282a96bf8154b1265bdd5c36d4c8c96136a12d56626d27f957f7b954084b7cc2ac4f5ab92dba3295c6c36b56c3a3c81230d924dd01d6d8a8ddb9b2c2557057c6d76bfa015343ab697b3690aeb5886e324ca7da0b8be4ac02c9c74130a09f70db6b491b5efe6ad0e5928e23a59c94744aab54a456523c129693248d4ade7f815deae5509bb42d13d169fbf11c7ad64b798477aca9f14b50db5c6f723b96751394720ed4caa0209c74966e97462e57918b5b670ed1b6c124b4acfc6df0e0feab23ce5c3fd1aa8896e5f71db0c547ab878fd6d6d0a8f2331d5bca9375f1c9475c2ba99e43f5d292feed1ba2ca609ffb175691d7a014765a7)
(br 121
(pk 8 32 0x46cf8ed74ede253758e2776c95b75655aafb0db5cf77727d9d2d6f89e0c8ca92b30ec142a55957cc3cd9574863b17d1af50feed14c3cab7c67ee1c3f8c38baf43bdf177d479acb12343bf367230c62c2a4f27c768f84c847ef3639150af75dc11776ed3877b13b25894634ff41dcef9ff32f1d496124fb6146df1e325a35fc0b97827dc0b9172fe2d374f44b2514c24ab215cbcdbe294746dfba5a3ba58331b4e02f4eca0bf71b38ce652595647f4dd554f329b657f6583231f729cbdf4cab302bc93a0fe44369f1d9e7d47df37b994aa4b0e84b4dd22f475128e1e0c8be0bafe5520e9948d661b3d44955e35f8a810c4dd1510ca43b0acb566fa31d719c6c971e1d85425ae27a3c6e657d6b)
(br 111
(pk 9 28 0x261b90ea63bcfb1db215b18bcff6bd0db4e797992b56128b9c51290a52ba53eb9aa3579fb0f286fb39093d2786adb1354d53778f764e5f55d8c812fa53396590d4e67479b55c6abdef8d7ec0ac758add2fe9a12d4db2f455b2d4e444ce62b0e2b60f8afeb129eb431cfa8548f6d1522723632e1cfbf30569cf3298b1dc8636364a62a4992867d943351dc5a466c94de455fd798d57b7a9b1268d9c6116f7d46620ba2cbe1e0e62a5a935157aa7df318d3b92a85e70e154653893c9d44281e6dfaca2d84d53ef579874728502bea4de7f60f2ee6bde7a67316e8e4673193539dd2b42e4b1172b4b7bbdb21bf1bccfb963d602bd5598891b7d4079b64b12b2c244f799aa69de6d81e72c7f5979555c0879f59ebd43fb553e0c70521d166e8a9b4d5c926ae7942848e589545bd2c0b5cf31b1bc7408e57e34db3741d299264f11b550e8b1ea88a6939a317aafed54b092ab522a0af45c923a9be273b9ba86137237edac17674f283a958cea425fd81e4353a6813bf170df062ea9c92ad47b90094e4c0953ff87a81ef60ca612ad3e9bb12958e79f747da9cfe00f7a6b177fd1cd834744e42f7495f537db53b26562189011b65)
(pk 8 27 0x1aeb31657183a4b14e45ef24fd0280aa7022f86dfdee492d971a01ad1c9159c2fbf85e4a3a8c6148fc71e8151c47aba884753b935c741bf79abc8e404728e83f72f749e852ba892cda2a312b8baab157f5ae1dbba68964457fb0db548cda02bfe83a958e23a99f6f4d509eae5d026a514263b98c991978055722a882f35dde2f6e94c26f55725919b5ac775394495852d48c927a374ec6ec2a197ec73d23bcd941db5029963cfb328ae1faebfe4709b56ea2ea9c56c4f838e6fc57f349924fb7a7d82cfb5f7989e4513a3e377e98b7ca6437fc8e1356afc1f3177a653b15f54ad5123371dce4d66d47ab4c454478e89))))
(br 119
(br 153
(pk 7 22 0x1351ef31db9b76d2774db21e46220baf6f58a5ea4d1cabaff98d56f336c7ee701d5d8f26e91343bf46329622a9377766156d2f51ea2729a5be25666da6ddc575985dbb8f430c71ed2767229812775124e6d4aa2cc455531d4ef4679630881659e339d902409dd37a4129bbfb5)
(pk 9 34 0x1a8d764a63522e354fc782d30e3570f346aeb2ec9e32b643e0bc4b1d26ef5691d3ac63d66857acaabf96f4fe55885c7f723d145d0c976eb2ec8e853ad096638b56a8977174d668e2aa6231469a1f0fca66b6250a4a3b8eed4eb29a186a75b1c494fd479656304239e35b3f7310207f3ef7620fc5804ee2e8c7633aeed0a228118d55b2f508afa95779f0fe2c6330e0be7cc63ce2cbca08619e28b07ca6ed129945b4fea2374eeed32b6107db24efa9751628811479ceb3b4ee1228b9215f5ce7723bdc9255b1097ca676b9c80aef365ba6c842d7b9463c491cdb9dcf84f9db2fd44f79b64da6e9e9eaf23143c62c6f5b5c42ab32bee5732809454c70e773c8ed61d563bab895955b9eeca4dfd26c3e145ea1e7fe3c9f76ceb29bea3dba29b2cdd63349f3193e3b7c79f9569fcb783275b644734654332c3e67012b944a45bcf82544e5f44a8637a65e4853ad290ad9e66824ea3109cb23d18afb212d0f47849199c1d39f719c2d26b1392be549f773d66dae9))
(br 185
(pk 0 0 0x0)
(br 101
(pk 5 11 0x62396a499fed778d56d6651173979b5fe99c1b051d6966ea8649)
(br 121
(pk 0 0 0x0)
(br 115
(pk 8 23 0x94d9bb1799d3aed3ba95bead24bcc0a164a4966af3176528526f53597602772b3be8392c47bcbbc7239de92242a0a57f17c8ed5761b52af321c78cacd60cab2571d57fc5546acac601358b1355c8fbb7a014593bd8d1e6db7ddb23a7c4b7447a29e88a3637319b6d7266e97fb724d0d3ead1951d7e3bb3847bfafcdb42b29a3d2c65f30dc04dd4790ed4937991d7e6b23d94865b1ad5cd70ea6ad49b9184db064925f9dcb677d291c840a274886f71d4f73664cef654291c2475d2bf17b9)
(pk 9 30 0x6bdb0902bbc26672589e36a17dbdd16ddaab036f2aa727784e3cb8c2b71e2a8ba4b229fe75fd8964c516c5ec72ed8da807d676c1f1536ca48f00b6bb6a5456d71e5543672ed1acd58c8b646ed39f58746d2ac9d8f7a189b44b5cab4fe1b397baed370a9350298c4add0fb35c79db6d1db6b3d31156b971b93fc37a41f73fa976550dbd6f53922c0d99a44e8122352f7ac6ed536b5c8f1b008a9a50b7ce4db431ce5db53c9a72b35d5eea2df60529074d262048c6a1f18a118b6853da14bd5cb7e7c4b7bc03268f4f8950ac6d1b3922445c6d4672cb2181c6cef75dbf46b12da985490ce12cb5bc151b31236cbdd769f652720fb9c6b664f86ce5eb1bb54da0242f56f9b62f4324bb8d5db4786cf57ac02fe39d3ed2da9b655292ed18463092d8d51efb02bd639ba093137349aa1b7ce44d05dee948f66ebd42a7237016b9b467d50dbb8d2c7291cf32b0b576052ace5be6d954976623f4a48abf55c2492ca414cfb2ae28b3d89c66bff66d8854b7f9ba5514f1c05aa2237f3))))))))))
(br 127
(br 159
(br 158
(pk 7 22 0x76d2cb22b2b1657f1382ed321d30b1734c1dc437c720b4c4f4a3574ec8d9539a6cb1dc48f4e11f4bb84d93fffd61c76bddf95f4a690e5fde33ba771b8bcda0ca4d66fa63071641772a9d8ec6318aa596a5d29cdf57f79ee2d9ef)
(br 179
(pk 8 30 0x18fcdb3ff3ac8a5fa3b1c273679fc5afa6852634e79fde316cfd26a9edc2acdb656ee42934cda7da6622d9c4ec48f3e6cc42675e2e315ff1c58e8b96ceb239b809e929ecb8bcfdc6dbd69f368a45ee2c70503a516e9af9b3a47ff660c9d632294dede7590efa79c669c5d39e62373772c29f666cdd1398bdcd253579ba273af175f9158e69499bac717828dafac772ef7d8b40dd1bec716e91828c7a59623df9c554d26d9dcdbbddcc5d7effb6482d37b949e783c6ec747f9b914f914b9dc44c291d8bdc414adc734fdd280a388904b74c6cb5c67fa9d5ae41d5fadc777db3c776d1b7e472ce7d92805733610fe33436bba6d3749de7747b484a6fb94afb778145a539b4258e9a65f7b157)
(br 151
(pk 8 24 0x14c6e9073a86dba8c6172ca2f58b6770eefc4546310dc8f357a4369b2d85b232549be49ba967fe26d1ca4e723cc234f9ade7399fc49f38cdd388d7eb333cdaa7e5119885cdd4cf317c89c9229ef188edeef91266dfe711c66d182e7519e77138a5f2491c51e6c37d24d9da9501946a72549b2ea565fe075882f072fdf223e2a77797ec4177be5b185fe97105cd3de3f76d8feda67789d83475f6ff96fd941)
(pk 9 35 0x1ba1319e9ffb679144f1b84fbd267f83aa38391d8d05a69a4918e9c13ce729af3b3214f4ef9075513b072a81e82df299ca5b573758e7993b05a6df3746ef782e07b1e94d2bf6a4dfc5caa079968f366f826c76ec451d902b884c2172491bea9cc5a5f29b12a511cd677caa16d4c4763af1de13228d54163f581ec5d8e476fa958b8949a409514a3c2e9b1bac573b190b1769a684c2741d8e04aebf7924cf7bacd1e2f5b82e1ab2929853269b56b18278b88de599464cb4d353613571eec6aa6963d2b16cb8817fe369a5ba36138dd4256f5ef949a14929b2be3908fcaa4531dbae703f992759fdee75fca24913bcb4e53e0ce5b75694e52288db473603fc5ba476326499c709b06e721ca29f2139050d917342fcddf6ad314d576599ca746f907de32488d7f364dcf95e3ffbd44571b06d0a131458d1f488c05d2eff777))))
(br 119
(br 153
(pk 9 26 0x1bac4523b6959183f122c9b6baee3bd6be99ebf86eaea58948f2318aecd23cc55413b27290e985a599ba632ab65c46367be92de68f725bb9c52e257768c58c4ad93d1bae55a1fd34ffaaa9916479f8ba3badd5abfbe87f2a9fb74cf42bb4ec0513aba265edebb412761fdc38ba528f7791c0f7ba3dc11e99fe7855a5af607a0815b236dba4345add1e67289da5d02b64766eab85163772dfcf1bacfaf188ba4693298942a94ef31e58a7a63b4d7991581e5382174f5ddb0bccbbb77385a3d6209676e8ff0b87e1179b15bc79cbff1dd6ef320827cac7d62b8adbb672ac2d51089bae55b928248de303c8e933382ef5bfeed35499de34982eee8f45b2c2dbf90acf990dded7d232dedf5ecee82e574a53db65eea5a16956451dd08271d0ee0f91899a09174fd8c6ed79951f85d3f57b1531c8260a630a0987fcabde595fe7e9)
(br 157
(pk 8 22 0x11b2c5e49628d15696af0a9055e153c682ba056cddb5c4b28cd85782f3b318976dcbb315510a0c785a5292c7b6cb8b281fffdbeac28adc58db0956169462c12672bbb487954ab0c6af6b36515fdae65d2147892486f1b5c9b855982415b271cb04db936db124ec1d2abb89679cc8a6175987e0c9d6d947db84caf6a8ed9525fac3aebd09a68f4334d8fe318ca6aa69e918cba8b215db4abc4f823394d1f6c832856598dff65e51dd5e6aa51de64a5825becb48c597cf)
(br 93
(pk 5 14 0x1caba4be5af2658caa3bb287ff46eb56c89485351e9b39)
(br 161
(pk 9 31 0x4f8cf1b9627e10bfc63066cef39e1d34574d898ca1d04782e4ce42a2679de72549363542652499e62ca99c8a856591fd3c69b21d70abe99289ff8d363d82df6bf380f7e34fb17d3ecb445cfc54a641d6b994abe53c631b648a5d4b4dd1dbcfe521bd95a83956457389b55a105352626335d1ddeff87a244c6a574b602e27641d55cc911e6d7f2eabd3e6517d446337614471344a8a0afee54c9241d1bb0a1a974768b3684d5c849244db4f829164757a32159eee72f571a75e32b815b29a43c7533c1d29a355a2572b2b5fc23b1cd8f39b559169b04d569abd8148e69cfb2b6f9d8e4c425340b1d06ae62d2d0fd4d353ee1cade7215bc1faf6e5340bae729b6d7af1de634db90297f5599c05476e8c5de6caae14558f609571bb3e5111b18af321db3c1d0244c13d98577294eeaf4d319746beb654b)
(pk 8 35 0x3946f05ae134af8be3d8321fd0747dc4e4b18dacecb31233d4e6258ec6d31bb712ecbca67588e2cd7671040a771a1798bd18d3a53458fe59fac4b1532f28825fdb215ca155da4f2a51397cf9906e87f79e244b631d9445f1b7ae11d349cc90dca43cfc4a3135721de4733cad717a4c8e2529b3ce2398336f378c6707f4109a0ee5313957449eb5f4754a6dab8673ffa8f21)))))
(br 158
(pk 7 34 0x47455876a4843778eb48b984db7bb7e5fe2fa41777a65ee8f03745dfbccb7f69ac7658f7654a5d17b8b9da853c77b9251a937790de7a6b4b2c51bf71293cc55ae14db893fb1398d5c33f998df5363631e5)
(br 154
(br 155
(pk 8 29 0xf51f7704c7297badf4b51627a7dc55e16d1ce2ba17b52edcadd368d424447e9f13cdd4d2e89f4bdc0fc8f78f644172eb889e4687e959958ed5c4e6e09d5d0ce77a1deb882959e89fca25865831249b2bbf87e13a576e77bdd442089b1cba27892589cf55612f96fc222f5bb3c7bb509b1cf526e76d107dc0945e5505deae6dafe5104c299fa4f73758eaf9f1ba7797afc5a0a427bde3289072ad717cbdb3c447e934fdd82f46f2855eed71120ae85a4333da4f53e8c115db74ca85304dd352f0bf060cbd69f691f9450aff0484f8d33d76b7237117a7ca28e691b77)
(pk 9 30 0x1b9b44e1fdf5daff95909c26e579ddbb4846d462f578edf42917ffc376b2e54990f7d3eba3bcdb644f10d5fee7ac9d9681343f74a23f6a8ed5e9b5fa15764b23b53d086b8e6c2a6d3b7941728b5c9b3a8a50a08bd0ec279f28937f5956aacbd115655a27ac54743fb745d5de07f853bced2cb8c926ea4c1d42b2188b6d3a3567b9ced15148475dc841721ddc6135ed3ef5264513cdd1b1b26e87622bd82f05cef9ab6d533d1e6d28a1859558a1fdc38ead70ab95be85424d936dd23778b49b9a6b6b9a4d74f59e7266a890fe291746c4fee3dc6e8eafc8dff7adde456c8a5a975da1b72d781f6b6af1edda516b86c45bd288ea7fab50a6e82ebf7688bca8a5a975077b9dacf726d32a13361688ab84442b576de496ba7c584a228a38f59e04abfb895f8cef0989eed5fe4c577f8afca1d84cd813cdd8d229ebb42616abb5c8e0f90454172159f9504a6db60f624dd6d04a0ae9ca1f9bbdd4b4ff6eaad5fccf76916bc23892edf882da9a9f1b1de152113b94af1dc10d97492242d1124d1d1bbe9))
(pk 9 36 0x4309416f86d2fe158ae66cf799cff07bf329bbcb799de87f18ef8e50aa23942a59365909ff372b991534852d6566d4285b7f098a47ee1da142a6d1c9b891c8cb727ab142af743f9451d5feb3a623fbc8ae49058fe46591b132e15f64fef95484924abca65a15b22c85a6791c252615177e43bfb5f91d3f425ba556d90b53a4942b889e3b1b18dcb76e72b8983ede8d89cba93bb07c1917cfbbfa153a7f977de6d7bb2b3feab7285b327ac43926c7ff3fd9577b8a6ca2554e9ee0bb9664a421f17704a535ef3ce229659ca6c4baf79955a67af73c7e7a95b2119fbfe47375346ea54584d175f84cbf985e90e4117fe612c69a8df336cb2e3a527ca6126eec864ab5964521de91a95b2cab682568e7e3f89bfa9ba911bcccfef18dbe9a4ad3ec5caaa5374634e34db2c26f921db246441ea3a5c3087ac6ee2fe6ca66e936c67d4b3b90ead850a70a5bd8b84d7f093a88a62ef257d1d5a4da36597eef5e11f54267a3b57914ee07363fb1377e53a4579488db974ae1ff479fa7307d3a5ab2ea894bdd8ba9423f748f534d8ec460a2c12eed490d353e2b9b98baa8afa647b6abcdd1ddebee3b5)))))
(br 151
(br 119
(br 121
(br 173
(pk 8 23 0x1b60c8a7bf8a6d6e70ff50479c5c6309f8b83e8556588e4c5890ef7972b77d3f189d47bdda0a2c4a9b5f151a620be58fbc519de564cf1dacd6e0fbef15505233f8b1cb9da3ff510e5dbeadccfc4d48931533dd7613e0ac57d52ae491dac8c4d58ea1fa7516ac838cce3165e4a6f54b82f4a3c91aad3cbbf88c38fd04195fcf547f2c87324c48cc6f4e22b7882ececa5b90ab762226d1ff965bddec5c17064f3bf9959ea963453f5769a28a5693cad2f8ea0f)
(pk 9 35 0x679baedb6532e721d660ba15abee4518717ce4ff4fab2bd8fc8612d91d8f5466dadc7630ebb264a47e65d64ff4d8bccf7daf5288cff62717bb28cb2e6ea988cff712783faf55349a6a6bb21daa9f2189e3b32b2a696b76a6c3fd89fab2f47aee375b29965c115e6e457fd070732347dda5793d3e43b89c5e957bc7d462eab712a5fd9c7259dda6d799acac912b2256efa3f0a4d7762de5fde232d9de1282fa154d9b557dc9115b8641267cac5bc2fbc8f2ce155ba0e172cc46147bddab2ca8323566d39117d69428945b5b8bd36ff13eb35ec3ff3587657de2f0d17ffbdceeeda0bdd7f9c96e8b6b74294c2588ef23e5eacacc2a6b0ebea6c1cd0a3567fadc12ef358f305f537763c85d1d1e41ce73cc4cb962b0a1c5f05d974a9eabd9d6fa534e8fc45d23b4fa651d32a0bd05651e5dab5fcff129d58c41652eeb46e4569abd960cbb62fa344169ccabdc4438fdebea98f49e0bf5fb23197077b3deac9b2ee0f))
(br 109
(br 115
(pk 8 30 0x77565caed1e490757f4d13da201ad4fe97093bcf5ad3b9d615248477756b91cab40a0b19c6bc47d652e9a9b5791c27484f187697aa4d0479f14c2ee49bc90e193ccf2b8c1d4daec2a972545640c89393fcf14dd1ab631bb5e5c64a863474d351ab4121cc957d6b497c4749d2a1e65d9479ca9de713b99e0ca0e15195928e376bd4a9e6ccad2b44a4c0f41329d4ac9e8cf6b6228fb28a44f1bba5ff3fe94f33d5d992a545f529e625276e18cacb5015790f1147d27c4f2aa39598be8215690b48a43a94c9533892e3512d37aaf66ed646e84d78d49e77b28260eb31bb04af77d9)
(br 65
(pk 8 29 0x36ebc46e2d93febfdde66789236fdc8ed52d529e4f4114933f487bee7bb5653b739fa954d265d347c4f34b64ec53469fe227ad26d9551f13e7461d9532b6b61dbcb65360f8cb636cd99ad88bba832494b5958edb28be2d335973d4e76a548658b11d4d2e0f107ed945c1f2dda8c39a6e34d0ab4cfc2d5facbb54a74c59541c61d4a6526aaa3e7913da497d91962d5e5213a8cc57fccd6e5c279f95d5399548e28ee338db8191ab5bbccbcd5678c3b1b4da40f77)
(br 93
(pk 8 27 0x32c24db7b9baf5b9caa40446a3ed9ed9891d98acf6cfebcac9baf5bdc1f2a947d5d4aa1cf4b9e8e3ea759ebdc7e6b7596313c445313c92d95d948972f7b28ac8c5931d650c21fdce490a7cce5ee8b3d374529bad92298c52750fef32ce9c6e8b9ea185efea238c8966bb02d48d6c8a4450c25c68e3cd923778b2ad4b9544f3d0124eec5a4b98bbcf59e0ed8c05dcf359b28753f38f2de6ad3b80e9)
(br 95
(pk 7 21 0x57445e933d20a3a7add091b95a4f229d659cd76d3f8065c525644794ab44f79f7877ce5651c45eec60a78ec8042908816a7f925040f17c8ea6196c636c4d65a65537404922784f820fb9dee29af007dd94f701f05db369247e5665d0f)
(pk 9 28 0x136bd7bac8f210f0abbfdd362faff51d9eed4cf11bcd244f34c09de936cbb4a6cb2358782078cbd6da4d48de68e47a6def2e1172bd2504a42302d247550ff6ad24957bfe46ef0923b13aeab8cf222e8fb5b4ea6dcef31f8ecd32e29bd17854acaa89e698111a5cacf7a736786eb5154089e536cc172104f2dd03d5ef76a8ddd302d9248066b4a7f4bbd5dc47d34eb458ddce1232dee08a44f20b531a0e14a6d969af2e277a0a2d1854aa88c6383db08fd76446d54c2d48bd1e9684997d789c66a0e3878ad9554a79459bad9411cb513e5c6318c4f4e94ca2e7a0f81739a905ba8b2abb4527614d6f31832bf9144f10f2938a2da8a917c2a627f81eef1da6ccf17a3c2da3d7876ed80bbc5bc8eef62e3ab9688f6093a56c73cea089f5e6b7169a30ed9773924ea311d8afe71123b915ff52a3a62f415ef47822a391b1c7c40f3cd788cdd2af91f79fe4bb89dde51e5323be609164be76e0ec62bd1b2cef13b359b3)))))
(br 101
(br 171
(pk 5 11 0x7bd3cbdac81328c3852a78b8ffd914c9e13ebc5557bb85b6323)
(br 204
(pk 5 23 0x2dcaa472ad96b9e8522afe8f832e48be32b97de235662795289e7a0a6dccbb2188177)
(br 158
(pk 5 9 0x1c7d4c6af05ac404d32ebb3f19fee7b895d9)
(pk 9 32 0xac8fc8d3c948199f52962a3fb249ce8ee3faf0a81c65e192d2ff8d17637a9852eaf0f414cbea93517b19928d4653107cb3a8aa475e966c6375dc64a8aec75ad470fcc6f514d1c53f718ddc048a7589ec5db2126eb2c3991f09e758bef27a630f7fece4d3760e7251c63291ea5dea04634a1ab74aaaf3ca0ed9568b20c98d7796ff24c565ba2f13d2e352918e956a95fe8389524d196ece453b9260429a34709d487e6a4d0959bbf38e63e59a19672d12b552149f88f6eb8cf302b2cc3e59944942fa1d1e22944aadf4efd1cb3cfb7622b51fe2fb38d4efee3c8b2eb63196e7af2ad34eb7adc38ad8887f79a75bef71bf6e3f3adeb33daae7394e937ddf7d54c779f067b91f87f954b51ac5c56d3eee4f0fcecfa6a2a4839f83aa53970ef5837b57ea2b641e737b8d529770c652a61533e1493dbe3b9706b59d7daaf589e28a6bba0e37218fc61d3a3b4753e6ebd07e9712f5298a52656b2b76bcccf3d7715aa20afb8732e5c4f4f9dccfb739ce4c98f6aa47cb3e4fd14fdc726b24729b384a59b196627b95cf0918de8e7dc7efa8c08a66f853393fccf6609b7ac96e7ed47a8d3af713d0704bbecf1))))
(br 97
(pk 8 20 0x208770299129a978be3d37409b6630744a676891f8a659e65132ee65b736596653a95928bc8c667a3365962a48e9fdeba48d0a5a8cf0a6753e8532a9b4cdd265eb64d33532b8c58d60bb64f98c177727f690e90406ec773394c1fee3d78ac51d994019379299a7643f4776d955ba75042a2f65bdfe8ef72d2ed8cff46bee18fdca56e374ea2ab4bcd32255dccb120751c728d4607b1)
(pk 9 30 0x3bc0e6524313c015fbab0f5976d8da66e89e773dd023d2b6c46e891d69313cdde20123c294cb36527f6889e773aca7ee1494e943c811e91d8d9e0530ad4dd3d1d9dc6a7fb22998e64c5c625247325b2797149e5863ef2ffee8c82993bc8d048ec68b6cafed132978efac9a81e968f63b659d69f69a6467a960bb68b1f94cca9789ed932f6845ca2caa147ff4019733ddafa473d230c7593f5eddb3b995eef5d23c99ed2636c8491956da7a9a89e971952f34751ffa4534669555986557b9c75d9512beec676e846f752a93693aca40be58d5b18d47e57cca3cec34ccfba7c5e040214a8bb8cecafd11bbd9e23d9ebb35bad23ac95a0791b8aede8b32f2372ccf393d3a2ecb57a0e6d5ec7e4ad959c9fe12ad33e94706ebfe94329bab14cf739ab45d8bbd14e695a0e6b0ed4be99e29254acdd996ee557fcffb1abc6346c6dc5ba3cee632aa95565aa52149ba536231c14991c29a09795ac424c93c8972cad722381ee2493a8c7c90fd6ece7abd2b544628f29abd9e727e8b765d915)))))
(br 179
(pk 0 0 0x0)
(br 117
(br 159
(pk 8 29 0x9cf4610d191fcf3e8cefff4ac8f1be590e790309eb342568e0d5df9b8595bdf60b9dd9e073655b06e3f5c3e3c47f0fce9a4794a61e25648a655b3bea88f2e34711b3d04a2bf12b365bc177d9d08f88120e370173d2ac67d5dbfc67b4daa45d488f170fc1ea52fcf717f1e8e02c623a281ec5c9bc54aca39ccfe2dd357646ad808b22d8a58c1711a19ffd53fd1ea54162ed4b7cd5536c81e4f2fc8db26d23a0e759ba77d11e4ffa98274dff8fceeed88b30a0e16e7c0751e3a030bc9b08fd074fa3aff7db18a663cb528274dffa610b54ad493c53c5c4dff89f647d4fbc98ca267a3d71ab46ea56ee9)
(br 169
(br 109
(pk 7 23 0x39c7ed522d7f16ca0beccf3b8a8b2d7c138079ccf116cf1049652d9a57b2805e847288a99fa233c47d1f3364dd4d2980b548a1d72df3a43ff4995664513d28d2dd24ebcca0799ef22bc4e57a3b554cf447d2f32de8c466788fe4f596157b9dd267963)
(br 99
(pk 8 21 0x5986315679ba536a4d9392dd0dcdd537d98ebc6edcdaf8a8be795ec862c9baed52bec46c604af26e5a639fc43f3119b0a3a6e996ccdb73cd49bad93298de67e7bb61352f33ad048f6657a995e8db3a2b73ece2599b8969bb1b4c8a65376bc95ff37bae71e38e8855f265fb8fd6e0b56e7cfb9e8fd18cf8e9e47ab76eae7321bbc91feb9ec98d96d49eef20ca6adf36e9d529e5b27fdfe9)
(pk 9 29 0x22c7f17b99ec6a568b6467d231ade5ab6eb1734467e969bd7d8a7a91a3c4097e7167032ca461269fbb2c44e3f213ea41ff16ecca08353f2e7064ce45ff97f234cf8f18c544f8ab565b0b663fb0b65f7e33cea0b6c668b915a95abac23ae69923ae612ff174753f809ba3cccf60dce72ad536f90d3619f36d5933f65bb9d8c993f265dd7326ab57342afc5b7db5484a29660447882db06ade23719fdafb0bd147259e7521b488e885ef933da4ee49a6a0adc7533c1fbb667f1676596f3ba0ca5613b91119d32338bd2b32e6daa4cf9b9da463f95319fd1714c09338ba308aad636507ed26ecda648f23b4aafe8d671112d9a5e4508f67cc888adb49b9c744e28dff2197b76b9c56b3a88088ecc979359e229d229dd8dea39c54d3a270a6f5a9e75ab3ac7b5fc868e9a58c6e29547f917a88cac91d54a79659ba5fe34dff732ebcdf6d38ec895fe0dc2f3391445ff6aa3b28bf58a6d0111658bdea6e8bddf2af7d9ff264fb45b3c29f32315629920e6bd9b45b79f39c88b2ce25e57cd9c7551deea60f)))
(pk 9 28 0x11623450a54c08dddb1ba4e2984bba8edea4e4b3c9c8c27632b2b3288b20ea3ddb9684e63062ae35c3d1f45c1c0f0546346048b41d2d6eaf181ed509d4f9c29ab49d5903c539ba21b98ced8f9520111a3b911efaa6061fb269486e535516eb8d1f2d788a2312a2f8b212ad3fdf2511ab63771cedd7af3268a4046eca31a688a3c6eff94c529681e270b49e09ee5bb35bfa0adcc8fdb889ca2cee4d6d14c4eb9f6ce5f189cf4f54498aafe633d094fe12b02226536c2526bfa39e5a2a245b4d5e5332adc445976cc68d658bb76c549c51d12336b979c11c08b6dd164c69a4704b99e94c194169f389e4520b193a7312a184e571a5ad6d6e078a5afa2dab1e3b915075cd6e8f56973477c91f967d47a402120e944ffe949926457934d2807891f99f9a95eda6714991939c7ec7a4f79927046db3c0fd9)))
(br 159
(pk 8 24 0x1194d7f13c247d5facc6e83f78d7c54a8b63aa6c71ef166fccf324fc3efe31075f87f791dbb03a559173bd9ffe2ac2e828ce49dfc408bf21f7b8bfc01ef31cb6352b644ab6ca0123c5c1d94d1bd48a9fd4ad9374eb13c6fa93d4cf043c461d4c0bbceb3744fd12fc5bb1a6deb0db639f22a955bff6f8cf6e8cf3bfb8dd1bbf7527d3771717ec64565b289fffec887d467afd6f194c6045b98d8f6cf36bd26994c03a2d93ba6caa0f)
(pk 8 25 0xfa7a839e6f26316dba9b298afef5c656a4f12bffe5519625eda48b212bf80d7b54c6ef33c532afd009241dd34118dea32dc376bd045d45f76ff3c6af2362297c677017d1398f494a62ff8078dcc3d94ce782e2f321d93becc09d34159b28104ed36bb1557b8b2c931a7ed16c83c3cd968c4e43f4ca8d05ddb4134665ce17eaacc7d413b91e8b3c67a08a937a4461517d1aaf017133fb87efac4657d31a651a6d73abd364de9249e7eeff1a603a2f39536ca31dd7b48099e829b7d34dcd66620abfdac451f9d619f7e62b77a496aa642f2ff88ea49534dabc67fd07962b927138dc3c7e3b3119f61da452711233d325e7fc2ec658b1a1dea516a50fc084e99c5d0462494226789a58de9a7640feff5)))))
(br 153
(br 121
(br 119
(br 102
(pk 8 28 0x7d63376a92ddb6ff7b9ceed347360d1d1ba8aa5768c71f5ed0532228dddaa5f5569e8ff4747b42bff8b88d569fe2be351a17fe2ee584a99de5d47c5d374757691a9ea4cb77975da1fb18135202aa7aa09740ee910e97d54741cd62ae7a0e2eb188b5d126782592094c6071c2e584ac57a1765f05cc622e67a3d74ffa7187fbd31a61254094072db7a5dfc50aac50933d95993de00a6755a46ac16dd98ddead463d6713)
(pk 9 30 0x235043fb4c057fc7e0ff36f5eb7a8baffd785d427a3f0982704b8d066cbbd37712b26506355e57a0b1a3f7c7a265df8a3d04891a31a5a6f4936c912c137715604c6e297117225809ea5a57ae976c65da356f2bca643a951f3dd31ec122c05c52e631301497a5ac377a88a3c5f1eabfd028f9ba0b9c8ddbd8ee2ec1131bad6556c8a44c91f504cd7a64518d040f6c916bcd33f34d050c5dade4305cc68b174485acb42a10ba8082e6ac6f95dad92048ba97761756b0b486357e31048e9264050b2e2bc2b336e2537c2eb5ddc784496df6947adfef787ad2c84990bbd40896a60e90c1f14f4dc52be259dd32ab4585acb76d1e012dcdaa67a8f02b64265512d8cafd25de5b58965d81fa38746b5cba31c9dc2642cabbc6b639020bf7b2a5309910a9ad1ebf8befab34db3c2155918bef742d2ccab678fdf5e31df7c8d9b57add1e5302e22826e90f5fc5d55855e32a918bf769767))
(pk 9 27 0x15ccfaf7dbc60eb9c867d35f69df3a1509b7c7793b3d4cff47d7e5765d79bb64f4260b88956ecefca9de67bb8e4cf6d35426e721659551f139ebd4a633cf50e087ffe99f5ec4bb33cc53ae70150d953bbec26b32a889ecd862a66e8497b6b57905df48a6d33e3487690c4e748c2c645d42670529b648a6ea3e552ec8bd4139f6a59e33f88fc08d63d7bcf54e9ba83bc6cb095db95b9fedf1f99c1ffab13bd78cf42cab181347c965321e8eb54f56369113ba5ddc6af339e7e9a55d1a1bbbb442a68b52dd47cc89d0119edb765d8bb1b7a309ef69acdb678cf1b1ab8f2a68d3bd9e0997fde1c68f1d4638209ef826aa31ab5bac434b1b1233bd76aece01d90d8ff2fc8c6ea522b67fe6787f4e80acc0f7168cd85b18a33c81ea50ff628f533acd28a169bedd6cb8e54df052eccf3c90e9b1d40f416fbed1a09d26253389a58d195edb1548986ed784aef6446bb0219e8dbe8f556b97))
(br 126
(br 109
(pk 9 27 0x2f6390222f19fe23f36ca3413052aa08f5bad3166c63f1d9a9d637325048a0578cff478e31a02636ed780aaf31b66ec8d232aafed997026af064ff47cc7c4be59954874178c5f3ac6e45098b8d1b18c6595fce2af31b74c9cb52bd6c623af016562f8c68ef18dbedc4a861745c442a23cb11a08db1edc72eec634122e23b74236379a3c47926c8b622e2c2b3a504cc6d9458548a22e6ed68055ee2b73191a8d5acb0c515e8d966e80adc8e861745c2a22e7bcaf658095d2e6309a948b47a45731894745f8a3a6ccadd88e5f1adfcc95c63a88fa55ea540aa2029c48b691d97cc9d93ad4a8d352dd38c742c2574b5c9694c2f5046a5b1e8a80ad9af15f1b966cb88146e1b9d807cd044bc1a610165acbb1427415eaab66b6b792dde8fa1ccb716317ff557b48ed1e774b7b651a8ce1cf41305016a5ff7991b654b7624cb2aa5dbed34d07d71bd476828b148be6d47854cb232235678e66ceb78cdd3b6bda40a2d)
(pk 9 32 0x1a4e5e6375edc5ebd63f1da3c52f569a0a6467a6ebc367bc55d99b4c6ad5715796471b4240444d945a154a7af5165954788a8cd8ff9c44ecc766490e37319c914cb028d5697d3214dec4dab42d46f12deef1db3839d9e2f536408c38fd2c723d76544ce996911114a47e83e605aa2f1b9dde8f698890a059e2be6cae476ed431cd4cbd504f625a38b64eb52a166d44ee82eef6a6795deb21ed37acb8636aaa01394ca3d2eb7738fdea823b5798dba37f8a5a43ce46aa20b8f64395443dbf2e2be6db614764ab6e374885456a88d55cce0457bd934aabd8088c68252c72dff325ba63d33cc9a68eec3a919cbb631bd418bc7fe76f4b49b6db551cc67e325547db0af61fd76d7c09c308ea12576a8b67aeca3e5538c295ac6a24598c8b504c11e8bb131ecd76ddead4151147648a632a918126de667936579abda182b58f892d1f5ece3b255416a52029eb651a72f5149ec0b5a9caf6420bbb6bb010c7362cbcdde467244abcb0fc0fe05ea8b513245b6a4e57b416e8859a31ebe2be58a37b04f7cddd23b2cc5251af3ccf6645db5d377))
(br 161
(br 109
(pk 8 30 0xc19e45f21e8d049e4b0a5c122c3b211a5442bef16926cf174f63c136e175c9d4a55b90f17cab79d691e1d896fa3aed4101353b5e8f764148d15eddef2a9debaed017ccc653d525c6306255c9379251ea3a3b5799275adc39ef331856d4c9500a246d93bf96e5798e4cd5824e51a961ea88f74d0484cf7980ad96a3745a5797c51791bb2e3fea2a71cc8d23dba46810b5eb33c73a97fd049a3b5d2aa5cc73a390b4c677f990bfe0122535bab45f7f815b57123fdcae32990f5fccf17c058ea5c2d1d899e615c4c4bc736235c8950b5de134784b12bdda1328954a6634711a8e94c488a0453970b4aa6309bcd19e3cb)
(pk 8 26 0xd433bed4bbd4a118d04829ba4d817388d6b6e4d1dcd66d9c9bfa4d81912ae15cbb342e738dd770280bcd2c4b099522591ec5ce87826d94d9709d229b627e3b80bcc87dfc8d2ad5e9736be83aed92dc81352bfefa052243ce55e97f582496d7cdb21ef373be85a725595ef60f2440ba0b7fccaac48f93239ba8d2308fd0491caa22ce08add729696afe55e98ffa99ba9779bd672cf38704c4b7a35725d3183e05a6bdbfe3cef8d9727ef587f5e45f38255f6e3d6e82479930fcd58c02ba571e76445af7718c637aef47affda099fedf31832857690a254c5586a2663732e5fd5e634751))
(br 166
(pk 8 32 0x3b804c69a22969737ebd16431748404a6974d0ba4add8d58166c9d415707c09516f91fb6289cfd1c9d8ba77d30ecc6cf128addf4dade3c12124a4b256776fb2ddb5ab21d4a93e253096422574b34d91726eec649d84b2e679343b5d8f17414ff07b428f8ec456ac6e556f8fccf4794d2f1a1db90160983d30b39b1fea456deaed91d2cd763ce404b36307b12968231a89265bd9e234853495f11c82aeca2df568b6634729876bb318dbf58ff5e0eca75e8f2e8b5ac377a9ea4d5d12116786e766ff6c5d3f11deaf3456f5a754ae776c67e0c14e45d828f16da6f4572f6ab34ddcf5ade69bf2e257ea5dfd1285a67cc9967abbcf40e6c6ba57bc808c5d766c64893524a9972ead23b1)
(br 171
(pk 8 29 0x7db34699e671746ec429515d87b15c9d6b14899d61aa1f131895b4291a39c58b68ebd40aae9090c8b3b25aec874741ccdc6a029ac5c52997a90d0a8e8f72d1ea382602476304d4b1f2646b0361c6b5e2515a1d5a996fbb6f515b234798daa09f6b9d1d3ad1f1b96f3fc0f4b45b3cabfdd0098c56dee9e55e2d9d72e55052248f6b7ac05ceaf129c98c5b239e4137a0992a35ade7fa98ba22028e8f6291aa3b8b3e8ee2408981e12b963568f7990d1f2ece4f54c726b14bfcb151c02aa0dd76bc2345898f6c602808d6a72e1fe5d475da6d6a8b07358709212180a947b47d5e6347a2b23c556b1489b111cee43474aa65b184fd42e89cd9b)
(br 176
(pk 9 24 0x1f444efbb0755ae72edc91dac541c2a0ea15ce8e0b81767a952ed18ab673ccd6295bb132c43b59e9ec4723530894d6e462367976ae671758ffc5159a3d5a6b9a77799b6e729a3ed57a2e898a41922c6bf5073ddd6e4e9f88baa4ef291754c5bebdeeb51d49b962ecc9ea5d4b7751dc2df7a642a131611d47b01b0e35473bc5b3509cb8398bb5708945962fafe8fcb455888642b865c9b47523b7c5157a64ba3a95c2aad4d15652255da584a4b9652649b2d5622e4b1d44f8aa7184aa31447f0db1feecbb12ade7a9aa382997f36b25c02a3f436d5c55a58891c5f67e22423db5a8a52e41c526d2eeb56ac55a5add54044dd57704fa92e85622cda8be973fdc8f54d29b52a809c99e44122f8fc8e6a629347927e36b176f2471ab5f41c8a2573add4041f6a908946b34676790e49bc9d6afe2a21c9fe9a6b5da57d7f0320e92a1bc9a3c5fe228a133988ff3561af3f9ae89651f56c366ee0f9d6d47edd419fead53aa547ed532d75ebcc43ef88f071dd0cd7cd6f3428e934877990949ea048532e4ce2048755269ec291acd41c8eb5cb9073b99e4717d265d094bb124cce2cafe729735a3139b)
(pk 8 30 0x1167a8edfcef1956cb3cb55da5a00b8cd7707f5342c592d0703ceb768a91bbeacc4b6cdeaa25dbc672d67ab6c7aa89e377e714e3c130fe153372f5f0bad4fc09b112d8b9a4538a39dbc0f73ce80fa695d5ce8acee83ae8a626028e9148e851f93417543ecd3394cf2d50cd53da3ea5044489aae0fa354a2209f53caeda84614f5cb3c73a0f6da3f52b2c868fd519ce2f56b6af643cd9889eb35aabb7d2ac1293176fea26c9ecf537424d1e39bb2763d6dcf511edc84d6e7e2aa090df8ef8a56a351fc632d1aa1a3afa43d1e55b54766bf3)))))))
(br 158
(pk 8 27 0x21d0a7bf99742d7d35c977f7ac5e223a8cf6e649fe6b85d069cadd13d45f7e3d7ea4885256fb24ab52e25e6da0af397e14c2f7b7fa2cf006dee8adc4a7fab45909116bf7fe6fa4b41daa491d4f2256c7a70c81d03ab7be9b78825fea079922573a5f2c33f9c68d1f5065ce7746e221b428486afcd9673b6c783567fbef9a149665a3c44ee8952e7bfc1cd61d8badcced4974171b98c269d7e47cbb1)
(br 165
(br 119
(pk 8 27 0x13e63638ec7bc290b76ed57895f102eae95f03e7f18c0817f311b3c192765c6d2f09f119fdeb3a4662ca80ad5e08e59ee2576da973d32a5e17b3c9ff30db3f98b9dbe575de0e731ba232f7145a3edf01216385abfb2a8d2babccf15fbf5b27f1d992852bbd5e62f064cfb32eccae7f57b389fd5ed6cdb76222de8d852759c12c45e9613cc662e0b9def22609891ec125b0464f3745613568ec5223f5e398fea2eb744b7b82804dd7b0457632103d8e3b13c269f5680fef2ac963cc2accc94bce8324ec1c3752ee202df45ce84dea5bd8b82971bd6593a8c0648d2eb39d33b3de7ae032bb6ba359819f317cae8d57b2b33bbedc1799e77f99de258c63970dcecff33ab4850505c0b9c58cdd0282f54f84f4fbdd1)
(pk 9 26 0x5e8fbc5f02e2436b7082c68ccfee4ea0b11de8d063457f102fe32eb70d98a346df9eb0a2ad053ab34286daecad7faa4b0f77cf1dc9c5c09cbe58c4634ebde5c44f3f50b51a853fd666725eea418f824ce3ab2dba388dc77eaf44bb2cdcc42436e89790e8d47ce4e39baae13faffbc366e98e5c9fd111413d25dd904cf790f5ef25a184ddee83afc7542abcae676ab4467e56796585abb490c43779b5426fd830b437eaba3743d09fc6fcf52fa097ee226c70db662204bb6e8caabdcd9e79892fc2912967ab4505166e84b2a6d92d9c02edacf7abcd19a36e1696e139eb2a3a9d755dbf3ecf4325ffba5f816385779a34a595218dc84767b04fb13ebc855dabde7a21747b271dbdd768dfd442fb6d374bc851b1ba716d04e30bd958a72aaf13cff7aadda214f98264e7a973386fdc14f313d3ab8c459649374256e1b2580baa3cc1596f756eae633119eda7a9f73e9))
(br 102
(pk 9 25 0xf50a2f992d57dacd8e7755e299b9aa5e42e5623b9e8ffaad0263d03f55e9d73b7db42517db7999e274682e1556848f5bd0956fba2c125b6a45e32dfe8212bde63370094c1e0a54ffe77bcf1cfa4ea0f7b525303d1860acdd97df667db7f532a5f89ab573d1a12bb6397fae6ba99ae6bdf94c4f4b67f3be3cfb6e3bd1f98ea5690e2791ef8a5f5b1e08c652effdcb85e0afa5800d9bd077e8dd5ab9e012f7384854527d3ecfdb9f65c968b1a60287428872efdeb573d9631d18912d3a4273fb8496f8ecab4cdc46c63cf9c8f48e70a85b7fe753fead37a65fd27dafa945f07573d3ab3654aa65d4c1300a77d614b19ebbd8c7ea370f40e9009d8f5a77c9d971ce2276297684c054e0d3876076f7174741ccc7ea7dcb8ffd48a63f8ef5cfd7e86e7b8edd)
(pk 9 31 0x171f7810290c7653529df1a02df94be602c74a7df658da2402ce570844c9c82928f08bd64b374c65d4faf65e33d4ef58bc542205fb016dc029f2998c4ef59743e1783e3652a7d1d33a9c4e3bc71de127ddf8bef76599c3757fa8ea35a28f05c6bf79bab73df7c47e66d01970a88b9c2f361bf0bf7b1921ec1b4408ed7f4b1b519f66e9bbb6187276b90aedcb7f333883def3572bcdd4ecfe6fcb85e1fde7ff25c05e622466742bf70d90acdb6b809b7e8fb25f7acd3a46e736c79e66d8e828b72585dc444ae2fbdcf346cb338486ca6634f9486a85f0223425247f9d0a759b675a27bd78a7a64fb742305db3dd5c825e4f88b39ad8a8ddd7096dd415eda6d77a29b46dce72eb1ffe769b966411da5b5b23a85c3ef823f7022fa0b7fe96e032f4f76f5)))))))))))))),
(pk 8 42 0x79abe790121b2aef60d0a42931afd5fed1ed6a34663db1c264902ad87c3c0cf2c0ab6ae130f87b505c48b9bccd8ab4b04b03238daa95f46a3d961f0f78c4accd60eafef31103d954da3822e704f2caaddf45a0978efc127a1f0f65b890d955b92cf1fda946f1f8cb9d420adec12048a8e167f4f285705e333afc864b13c8a2767e282402ad896089c055b9b01f9d02ad825a8deb71f827ec4c6b5a219a85c13c147e2b0ff83aaf743fe0c758e11e0ab4cee1c8779bc6b71be94820f04919b87b072c49fa45b9b5d1ee45759a75954febf5ccd79f8a5e41c2ad81abedcc6bf969b1194b79aac5ccf2e23bcb07c3f848de64b6b42b2cc3e1ecfc51e8ac11f4e54a8e8f6e2ad2343091c6856f325a7f828e1cc18f0f6e67963b8c20242d77da19041ebf6156cbcc2adf3f148ab7f509d55beedb4a7da2bb)⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1.result

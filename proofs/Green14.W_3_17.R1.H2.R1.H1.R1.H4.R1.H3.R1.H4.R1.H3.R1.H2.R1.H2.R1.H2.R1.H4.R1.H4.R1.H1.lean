import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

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

private def cellTable : Nat := 0x4001a6000a67b9ed800311ec7ae00071000eb8000f1e879e001ed000a03caf21e678cf4bc5000783c2f04001ecefbbc7a9dd8002dc003aa0007a769d9800219d875cedbad0005580056c002f0e9ba4751d13aae81dc73e001070007739ae6400342001a4729c98002d1c871ce5b8d000348000e400056001f6709c180003400442001fa6f9bd800859bc6ee0021300103372dc1ba6dcdfb6c701b5386da4000bcd9b64711b18001e40006a001546b9ad35ed61b06ae0016a6a9a980025c002f4d3b4c6a1a538ad21ce68e001470004c800144003a0cfb3d000f58007e19c66e001e6669998001819865cceb2c68195342ca400152000cc64991326c84002ce001886398d80019400254c5b15000df8007a18861e001c061985312c24001b0c1b046318131ec040026200149000238001997c5ee000485e979800359785dcbeaec5f97580030c0035a0007e5c9712e6b81745be001810003a2dab64002c4b5ad5000a78003a96859cb4acc5b9652feb21a258e001770006d2c2b04000360021c5795d8000615c56e0003e569598007c400084abaac5615580080400064a9aa455151800774000b0a7a9c5414d8006ec0036e000310010680086400044a3a8c521458000ec00050a1a8451141292a014a4fca5a7c5313d8003013c4ecafa75000c98006e4000a89ba6d0004e26a9a1384ce000850009d262981324bc9ca5d000b080066400122000624a9292569440024e000dc4992524e9212c48e000bd00099242904002b88fa3d000798002691c46c8ea344891925a8c40032e001c5000c822a8a11644e001db000128007891043c88a1d000e421a8640038485a15000c6212844002e483a0c449058002940034e0019e409012068040014200089000451fa7e0fe3ec7f9f4410f980052c002fe0018a3d8f51ee7a40027a000be3c8f180073c0009c779dd0002b1da764001e8759d5000ce1d274400174739cc3c0e51e6720f838c8b9c4588e180050c002da000ae378dd1be6e40025e001df000251b26c4003946b9ac368d58001dc003ea0001300107800438d033c6899d0010d800430cc32c66995000f9192644000160001f0000718a6240000461984318c118e60400406000262f8bd17e5e4000805d974348b91a65c0d42de001702d8b580038c0026e000922c8b1166580b42bc6d95d00065800338ac2ae001750003e800134003de00204298a5800718a428c53945000e6142500a827e001942789d1524e0aa26c5693500063800234001720019b0002d12a4a09624c4b924260918003ec0036a001e5000ec11a4608e22c47915000be8005908821c4490c240858002cc0015a0005d000378001a8801fc408fc2087d1063e40027e000730010a8007f8781de000361d875800080741ce001bc1c8710f23840011c378dc1e86d0f6360841ac4c8d5000688003f06819e00156198658005a06418e000e9000418003206017c308bd000af0ba2e06216e000a3000d7800004004582b8ad001120aa2a40041600004148510a62840005c2789d0002909a2640020425894160498006ac000d82388c120450b22240012a00183000c3082200420fc2187c1683d80039c0031c1d875000d88006c8380dc1c86d00058800510340cc1a86500108800780300be0001c0b82d8000b02c0ae001d20a8298001102809e0009e098258006102408c188450006f8005b82007e00081000d48007f40002200008068198000501805e00209001138008ac0045009824050118000181003c0a81c0580d03606400344058140700903a044002a40380c078050420203c00c3480438001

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
    ClosedState (140 - 7) 279 (0x40001180000000000000000000000000000000, 0x40141404a000410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0xc0001100000000000000000000000000000000, 0x401414042080410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x40005102000000000000000000000000000000, 0x401494042080410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x10060001102000000000000000000000000000000, 0x401494046080410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x2060001102000000000000000000000000000000, 0x411494046080410000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x2000060001102000000000000000000000000000000, 0x413494046080410000000000000000000000000000) :=
⟨(br 134
(br 178
(br 149
(br 100
(pk 8 25 0x124fc5aeb8ac66888c5bfc8d92b59256f6a5d35989c9244e9aae6238461575890d356530eb210791c06b47a6f9af15c55ad4d48d9764b7d7b35ece8f4ec310f62dec5ee122759753e2e1a4ee49b8b8de85c53eb58a4e75e6c7126b79245d1bece41ec6225a7b5a8f48e435ccc73219e58a99fed7858c8e034d595b64f1fb483f4c5641dd0fa64491b5e4b06ea29590483247aae2d4ce69b9c450e8a926443ab7bf8449df316324ac75e83dcb0b062768b7b82c05863d751f91795ac02648e0f248bbece4b432f734093db1b047ab3da5534d518520f5e85d6e9d6fb5c7fb4da01974b5ad126b314935a856d1a34e6bd31108e3358cc5c2ca477f)
(br 113
(pk 5 20 0xb54d95d0e024b0391dbec67b9e8dcba761eaf4450edb1f81e8c0627cd24d39edb4c7)
(br 94
(pk 8 34 0x6b04c38c7926f604b6ed817a41ebd35c553917a804ebee92766b03072f5091c0787279b4bd7b3f0d14507761a26b549d6638b8dc5a0701926c70db28cd591e8edee5a955541a2349f6c0757b8e89278f4360203227a88f874bb45b2a7cf1048f5550bc505ccc8a3f01ba95e730b00b7cf689bece4af0198eeb86a724f690e6e6fb0dee84450b138b4853e370f12ee3cb51339077016d029661b71cd9a1c134a4760f3dd0837142e37320ab87470c80b1eb50d90ab28b6519889f52271e954571760b28e7ae3143f025a878669f5ec9aa370cecbec05edbde322bdc99fac8413a7e1c058c9fdb15b019ba750900cd93fb4da5aea776e6d7f)
(pk 9 43 0x112af0e322bfbb18c5af2ee136c8e8a8f6301add36458096e788d3e42db45018a2ff57052ff8486b739f55f61b0b779d0ed51cf0747ad2032186d5cf70dc5b5bd80768d6fe62470ce3d33dc13e118a1c9ed25a4725adfa9d88f03bfac68c4f15f09f818ed7f9a00512feeaa704cd514a2ce0c653ed2ac95b59e39e950776d6544f0803b585b683aea198b2380d592b7a63763f07759eca9f44d6a6e770327b0a4f06d468242d5369756d450d8c48ec7a63da4d3c0bd6a30aed501b197547a6d60e9b2507784d66486da618b5c4dc45279d8dd0f7a0aa39b5975ceefc0a282547baa7c5b162d1ecd95b1bb6944d955921a9c7e3fbbb3d55ac74d6e370d9dfe18a36b32acc957a4b4d6ddf127842d16b7f09745f738586cff2392d8c62a354c7be179a5575576a354d260e91cc94f6e027dd6ea99a7b63886c85d5f6d639f0c5258c58e2c02f0b491d155dbe99e9e899a64f23a1b2984dcec3bbd494d1ff9e6b49a692db43c13cf61b61acf6dd6c8e8ac6b1d3009907af499c7e374d9a8b9e1639b7042ed9))))
(br 151
(br 180
(pk 5 16 0x1b6664722c59aa8e6220fa8c3dc5fba9c035ecced5f10fc5511de5b2df6d)
(pk 9 32 0x33c2572a70e2236da028f65791ea7dee430ccdf8c8e438c30eae066bcc2771601879848a362327808770e37e3556b3cc33e43fd83c87ac8943b1ab2d7bdda5941a8b0b0df8e9d63a631bfa2d6f6a37f51faf41b98e9a3121db82dae876fa6c67037aa02b5458aeb10690c17a62a6de79757b8df160f036afacd4dbb0688b33b11e75b11e12d790ba95c4404f2f75d31a1f0af4ec797b91ddb647611f8f5af10fec3b9311e1d4e7f867750def7cf05569b1c33356c72bd83d82ccd0e76b9baac5357a370ce3f9a8deeff05f16c85c330f6169baaeada43518085579b5cae3ccc633cbb498338bacb4ba83c7ad75ac501f17ee05b55a5e603871e729b515a54e9a3d4fab2fb0165139b3be453f36f4c8ada44c2fe21fbff2cd60cdbd3569610aa57ad5f1c611b727bcc0256e761fede471ea5c7518098f5edb1be1dbe637f0155adec6d163b1b8f2de170cec2ae19fb811a339983dbeb53fb5b54d1222019b93cdad7e30d85df18a1bcccbab76b50aae3be20f4718e283c291193cf6db0123aaa7f7d947716bce5c3916777a0cf2cd21c1bdbae59))
(br 186
(pk 0 0 0x0)
(br 159
(br 100
(pk 8 26 0x19e9b5af5c7c3b4055e1df37d6af6b279b1c2907803b53b24ebcb7376d9d30cf9af61c6133f5e099273bceb48f406eada2fa7cc71fb96d33f96e50c9e58c67159653cb4cd33ced1b756f1e51c01b4433576e3cfa3cb7cadf3cf491f716ad6a6f1c181ba8469beb6bc1d85f3933f0c6f6fbaa67923d07662b4444e9c7b7691beb06b5b739c88b5e3d638168f755e8f4936e9f37ed40619c6ac784b76519414ad6775b5e2bf3c95e98ee5ba995688925372ddbd5b197585a0a3bb758d49b0f4c2fed8b)
(pk 9 31 0x78cb59bae2a983dee0501fa794d30b5ec58df8c6fdf1b74dac1c8931eb7f0dd1c63ac82dbef36a8ce1ff541e2f945aedf0cef20ce613f83d7a19cb1371fde45fd50678433d7ab7651bc9b7c61d587020ec0b8f3835647a3ceb67f927beb881daf58e9b49453e365883b0758ab83d163777e6adb9867c4983efa788779b6cf28f378662f4d9466b73fc17dae3d197bab20e4737985e5863335c583b9fecaefd6eaf6a2e276d6c65b61546e19cdf3501cfc6ae11983dd41619c8ec6d78fd71038554993d355ab1cd6c382177c5b20b9fe4bb1da48e257a255311aea9f4983b5cf5646e3d5b83cb7d73e2934fed23bdcbdc67901b0b173cb2ab2377c754d56c8cd1eea3b0b8fce0c673cc76d33e20e370753e795aa3c7aea17320665675867ce19c4c6769db8209cbeab9d25a6333b2ddc18fd26ca0369367ab0c3231d646713867be3d0cc1d6b160276bff2c7ba1cd76fa3dc1a24ff15e7c8b0f2f6a6278a44bbd57935cf373b1be033fd1e760f71dab4f8164a07606c6893c8f763f706d5b8e0f4ff7e1be91e4f5590f2765719cc76d9d))
(br 116
(pk 6 16 0x756e335646ed2036f9a768662721c2d2446633cb69d8df79ca63198557b879b48617d7)
(br 208
(pk 6 18 0xf42c3332b737bfe3b8b6d0ece637ef986442b8f496031fbfedf6d330f9fcc319916ae1215ccd08053a426f23887dc1f7c4fe31a301e1c3b17)
(br 121
(pk 8 26 0x1ccdea36ad551a7b663b9689adda47ea36feb36ffe7fc2ccb2deb4db37aab44d26b8bfe6de5e191ea361d89863cebca0586ede7ff7e69876b72cc8e0344d55a4c96336f36ffc7e092235bd86768383b336b65d71c736fadd465a618c5be6c6b3b619ac8ce869ed9775595b79656de4799bf7d995e119a6dfee59b8e36df66f2040f9d34cfc1215e594ce72c1cc7003ff3b9269a77bf0193ab737b4cb66cb14be70ba924b2bd946e7672f5b527f80c8ec6311f8e73b3cfb86f462b848033b0824b116d6b0716e773a1f)
(pk 9 31 0x1d96e44cdcb72c8ec8f697b36990edfc2cfff590e9eaa9a67bc324be27fb1ab20f1901b0c862cb69fc5c8711ad4fc1da1f5b0c47c382ad1aaa399758f967b30c5d3537bdc120e1cbb8aeaeecaf6ad0e477fc7e4f7b825356b6170387c19072125a1c12f733076ae7ba7eba743f80bdd8d1ef898cf8c38e2caa32eb0c12f7e583adc956f0dfff2c866da7e9a98cdc1d81f5bbf7c5aa2e17d1edaf77b14631637b8252a0d6b65d6fa4cf676db3ba91e5f123ae29f44d36c149a3c9e036a9fc6f874d407c8ecade76331fc1c963f7fd3a172218dffda5ac31b9e53c03ab95e105277c18e29f07404067fadd470e321def8b202a9e58da5ada4e7b4f439d8ddb674dbf8d885c768163b211eb4bd97796095bea83d9499ddfa6a63a4a74df9b79039fc5aceb6fdcd51771c96578c8fcde3fe177923ee2334e88a54b32e95e0325b8e59e7))))))))
(br 100
(br 184
(pk 9 37 0x1979a6390619d46335ccf203c2a56995e05bdc96725a035ccaf3c98e19e9e0f5e91c15e495b02e692f9cc2570d0214b1a2d9c91c96a530bca67806553e89355b8e924dcc2af23b7320cb40f03ccbecaf4d198cf5ec591657220771d4a5120f39651985b8e370193d4a65cbc8ee302c645c2f5e87633c66d715fdd84c77fcaf119d32889fe7bcd58c8619cf241a7533d35ec8e9ed3e7fa9d8daf2cd292d1191d3cfb945f66fa103b65fbb9259168e9d23a66bd31c8ed2b5dbc0b7fd8cdef35ea74c204af3d9e4c451a3af74d72c0b5caf26d04d73243197335e83c1975ee17fd4e2319b5c0a68c90ce53c44cb6520c3391c65f19bdfc6337ed997197f65ad4eb34c316316dcb11657f4eb7ce41e4725ed12c922bb7c5aee17062def2a5034de448b9524f2c9d6388d4c758795772cc7b982e43118cd3a21227e3fe4f9249d6af3d87635b9cb36f32edb16b101188ff4c57c03177f1b1ce3679396506ffe078ce30c55ea73da748ebd0cf4d7bfc426ba657addae6de1707a4bcc0ee52de37acd12f352909893c31ca3f08b5fc4d782e3ac24755c1bdf3e2189d8119734da6585d85fce42bdbcae41a6fb8075fdd)
(br 202
(pk 8 36 0x2f43b659bc4496d35dcf6f8bc86619d46fb5dd6791d45c331c9e31ffe377384766e1c92f489af5a9a256dc72b824e546952d4fbec06476193d2c32f64eb0d97115ce9c58d3c32b65a95395a825816bc934f4faeed5ae28971e48e47933a669ca896adc746e69910ee29ed7a9dc201e04ecd738b3cbcd86fb12ea371d7119e067615dc5b8e9d9b5659a75735c433d6a6241865e68092d6a3b1e91c65cfd94e41e65865e2e742ef89ec32f874c72de13d9633c41ae24f8a15cdee5356e952583c8e458b791974531f70bb9e53a04631405f1d345f861919e9525ed11dffa7a5bdca2028a659d8551f85df192d73c96877ce65c45cb31da62f5cdada67ae26bed51883c32cd776ac4ce63f1c2f951b)
(br 170
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 174
(pk 6 24 0x125ae56de6bd61b5a8d0e795cd1d2d4deffad23a6a555df6e739017b50ce9d2b6954dd45aba55739c8ec3604f7aa9734d6191636d)
(br 163
(pk 5 11 0x6bf9e69fdc83ccb247276f8b4cc6de2ba4abc32eaa92c2f234dfc6ef8b5fdd)
(pk 9 35 0x91f34458c76dad73e3a6336135b2e419a225d1d2e67391e5e5a7b6d324dca1b5a906d3c35bb1e43665c760faa8f88db8ed5b5e8eaaaad86b02ffcd22e3a226f1daddad48372117c5af73ae23b5784a71966d73965d619ccb013db7d46c2aa8cd351df746373916767927bfe9d6adc765392d7c4832fbd22d162f2d6bedbf04ad5bcaf6a433832deb502e846d375e6876bebd698bacad8376575538bdff4dd51a24f2df243fa2c57e9a9c46da93bfede92b4a95b6a3e38cbfb0cb0deb2bc068f7db8ed351833c39f80b3788ad54a878a665aebaaa3ec46ffb686c293ca24ce183385cb15abd9522d24368ee73fe8b8e94e5aff8677222f0e687f6b65916d247199fdce56dc7554af1b6d4d7b116bd43bc9fd3c47a48f3eea548e32d789fce36fb5557a728ea6fc47fe10833d1b9aaa1dabdaf739ae548f3a1925709ca6ea749d870f7ecd3d7cfebd4d5548ecb89d13c66fe8b554cb9ed8461b9c38d13b3965b3436bff2d5b277e37abd999ddd20b9494d7f4cb9a2ee4e0bee7ce5553ada7b7c585ae334d9513b8d98472338ddf10d85d738e86897a74f6f886dc7495275aa2b0b5ae786459fe48157)))))))
(br 94
(br 184
(pk 7 23 0x6d7fc33916f7479c59e63a76e75eec9e192f654aaf759673de82ead8115cfcdba663ae2076cb02c64f739688990a8cb46773eab6be2738d917ffb98e70b7b3541cf74655e3ddb981dfc06c585d971bef743553ced171d193c81212bde6dad773cd072d33ca9c8f02166319c5eeb16a31e7dd6b8f6fe370fc5df1f7)
(br 196
(pk 9 31 0x3dd6f95b167737c516a579e9b6cadd823b3c8d716062e32f654e048a64860cf94d7f17fc9e5e177d544a4d948e4f8afe6a8ed161cd60e45b649e870bad0cbd95191d16d590c67afbd2ee45bdd702dae542f36bfb2e2f6dc2abcf58f1c3cdeb65f145a4e95278343e3ff3843fba6c997fc9ecb7c5b51615669ae49c701c154caddff4dd9a32f9c07870b59743a79cef26fe538f244f8a4a8db5e1807d6f746ef3d263b7383ee3e996e1b7174daa3353916f6154bbc3996370ce0cfb221419ced2a6cfba170eed48bffadf58341566987c721c339edaafeaf1410111cd6516c06d7d5506b8e652f04adc5bb2797c46e4d17451d83ed30d9fc8ef763a39ccb80a1dae471fa9dd42e42f8cd01cec6ef756ad33f95fee065dec2c0bed7ac301e1c8bea6abc9454e73ed1b9aa33843bde6bda4fdd2abbe8a03b9267b6d076083742daeaabdd5e8dc33b7c349b2f1f9b5eff100219f978b3d81df1ffb588b4bb9ae67156432d2b6a516c7a26b2e8ea8dae4743b5f456b076f8fcdbf8a9dd5ff71c846fe789a646df2e7b07716c658677bb36da5a8a16dfd95a9eebfb9)
(pk 7 28 0x3ff1db3b6dae4732ed96ad6771cadb1dce2f0cb2d6ed6ab75dde1ae222f9daf1cd716beaab6c8ed732e076c9d9e41f2ab1d9e5b2e4e5f686599799e758279976cb6a3b357744f9722d8e0f7a15ad6aceeb777305cf72f5ab69ed1fee97159f4cf73e2647d997be99eeebb65beb57fd5e554af34c346cd6b8be2d96bef4aabdd07d676b0dd5e0752e3)))
(br 108
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 70
(pk 1 0 0xaf)
(br 92
(pk 6 26 0xcf279d8391ca3c63f6d3925b0d0e6586cf2b75e9bc3bf744f9dbdd0086a1d864b0cf2b663933b1abd1bc33c04cbb0cdbd9069a19d4aff9ee9bbe2c1)
(br 90
(pk 7 36 0x511b01b22f249f5fba19e7bbee7237ad20d757a4f015ba75ff2f4673a1b17c1d396b888c4a2ca9f1969e2ac275391db5ff632e77a31ffe3a9aeaba02db437626419d6b59f6def74edf136b1ddccba947e7f)
(br 84
(pk 0 0 0x0)
(br 184
(br 88
(pk 8 28 0x136007fe1a57bde4b1af5a60edeea719dff92d2e7fb4a258d36f701b4e3a43198cf653dfa8c62c01b1d3b008245b09f9c0b2241aeeefd36ac8154a7fb2c5b5c6c8f1bb047ad20304d590282cff52b2bab4f7c7b5efba6abffb4bd7f0c46ebd6bb4cfedab41b3f0af13c08c5b5ae19c6278cf7b8633e034d9da3cf66ab2dd57a0e4d0ec1cc749069166ecb82786889d8c43719e9abd32e9531e75f1)
(pk 9 27 0xaf45a4a576f059ee88b5efb197399716c37773541dbe7ba793f2efd4313cad18e95ae9f6a99727bddf3c4f6b192b9aeb3fdd4672791ab772292bcf4fa6c65f7f08e74f7ba794d987595b03baba5516046f19e0d3dd196a91ccb653ca541a8b3dcf6e74faeededf019b7b47b068d9b4fcf70715f3dd19c26211ae74aa946204d519e3ddaaffd417df88f0dbdd1ab2c94e37b6f836b47b9f35867abc5b12833c0dfc36d7a251e9094546e70cf19474c54ede4f1f6860d95d68380eff6bba8376f03a9dce7f0cf2dda3dc1d9702c726365ccb5cff845a65cfea502024d60df3bcbed77657c7af64f756bb0857c2318e8aee70def9840c475bc86d66e6bc631fba8f279fee74741d53b690a2dd4b5beaf3593cf618c59c4dac20e616b6345b2e19e2bcf61faa760dbdd4a21abc9e46bac067ba1b2bf19eecb80867c4df1))
(pk 4 10 0xf3347e1b3ff869d0ce59c2deeaf5f1))))))))))))
(br 147
(br 160
(br 149
(br 110
(br 82
(br 131
(pk 7 22 0x493832feab304bc5916cff4e4369779b6d84eaaacffb4a7d70cd3ec2b08b27f05be97cd6df4d98a6221b59c3514efb862e19c679e905f699a436317889e7eb9fc2ab4f34fa94d9ace323d1c42091cb7ea27)
(br 161
(pk 8 26 0xd1f966b7496b03506c31cc5e93ea3f34cea9dbe4229a94a2d58a52340dea2f0369c081ae447da23b0f0409c09447e7883cf339b51a742b6fce5eed5b54970b3476d6ace6eec6d239c897799443486ce4e9fed7041d7d672b651d65dd847e4fed7f11d3e6866b9a944bb0cae398346cb76b496ac540d3a8bd4e3d2fd176d2d7cc1f70bef7b79a5b8a9677f1067e17d6c9fc66a43fda9d118e6bb93b8dd5ccea34aaf323bdd6706a94af53)
(pk 9 25 0x6f484e11d46b1ab381f345e4700f5274c87f5303ce7540969cfe113f91c5c6befed1b268d4737d88f8d2779cfe60eb96e7111cdd93fcb85f8c32125130597585193b976bd7e69d4659526c62d9131934c95ce4b3654535a13ab2cf834d7460979eac7f068a68a54f0c658cb7c6b9c87670b74fda66945d4ff697217986cb43899630228b5bcd4e473f8a83fca9373a6a556bba8dd9ae048ef30aa7ed359afa4048e63298e60aacc3baf37b80ed8d78a96639a7b05254da952a95c4f6d8cc059494eb813e64d8a807a9108b0ad6b99fdc8121172c66ec23670fcb36b854341cf4767779ea328b048ee933fd2915c5a0412a36df9456623e1bcdee2cc54939b012b34f00bcf5cd7d6e64c28e8b5c0bdd5359cd7d1c3bb86da3704f6e1500a8f53dd670123b5b2cc642ae66e1)))
(br 38
(pk 9 29 0x6bf793c5193852b75a9635ce09be8556c9775524d91d0679dbb2cdac59127862bb5e47396b967f30bd5488304caa612256cf76cb1c34b36b08ebe11e5cecf48d60948d382a8a8c75bf18e04cbc23750cd27ab385937047ee7441e4debc7320ceccc17bc9429a12cd3c6d04eee2a85edbe653ab634d9f9730459152ab0243c097255693a726edba3938967418a6599e6ad8bc34df79a3c7ab7f344dc121aab1e8bd4e2c8b641ce8a293857cf14b82511a6688d3ea81a165250ab26ddc44f44fbbda5dcf4d209413df13bcf4e8dc8656dab6e17854fb354ad93d16b61b7e8be090d96fbed52d59c862dd68b7b21be19b677112cc9a5e8a1a39112cef312e4247178e672d6e680335f48e1b4f2ddeb0b293150bdd9b1c5a371641e15f3f28456734b7db5e64b63a551641b153442cdae4e5a152ab53b7c7a5f8ddadbcf16669b48977c39415b7197f)
(br 58
(br 159
(pk 6 23 0x6b96a6c6e936abab2944964731f7a7c5537e258b6d67fb9973a5169976946524965259d98e23ba9d214face7e13d0b1ddcb9ec987dde60d)
(br 181
(pk 7 17 0x3ee5089b973399e6a996cd2eed7b2bbb17709d6cbb888d9363776ec9f16f9979e69a2c8a639a4ed7866ad375c26e9104dcc6ed856ac96233fb5c5f321ccd5c473471c8667d724b9bee615c49bf56ec6ebbb1ff5864767afd908e18851ce4b9e6fd3935a973fdbb77eca1cc6dad873225a3eef9aeb209da4d39ef2393696bd15)
(pk 9 27 0xdf7d841263bc90248b5b2d4db692544d6ff0dc129bbbb4dd5555589f28eb2d2f16c92efc5e50a7be94dbf845713fcdf9ad46d5ddc152390ace4b6a8dce434ea6bfa5845bfdf6b889c955f79866cbbafdb69d1a75db7826b7d6d9cb69fcdcfa25dde225ed59a59cbbf5608b6231ffea75ab732ee2f538260eef3d131bb04d31e69926fea929322d96ec84d985a6e22bf5ee3fa398696d73bf2c96836420f7ba4a471cd276adb7772ceb9bddb639b56d7a524b25b2227b91cff1ecc7745bb2856dfb3e0b2efaadb3e9e9b764d9ca166743df04774ea909cf154c7fa3b4aef8668bbfd1103e62b2d27f9992d1e26e92cb5b195dc166b26f0cf8f43716c7b3aaac9f2f1fe4f9a53f94fd4a3cc4ec6999de0c93928dc7a57c16f045fbe65d924e1302d8d251f9c8b63d2ced0ddb20958d247e1549b545ed2a2692489cfa7a5df6a3cbbafc13e13483c524daac89b9275eed73cbcb996d26a5a734b6a9d6e9e724a2df6cf782a539b6d23dda9d6aa7c892695ac925935fd304bc5c3651c0484658d866b9daef3cd9d6b4ab)))
(br 100
(br 46
(pk 7 17 0x93367c7dc2fb341f24ab27585a2157b49f0ab4a7982f454a10e6d3ed699ed7cd74ebd99a37726de6d6bd56c9f50a0dc362bcd6ec066ce0c77486689e61aa53fdd54e9d4cfb989b9f3834e97c9b1b)
(pk 9 30 0xa6d3e62354d3aa706bf4429361e1bb1703e68d9ef997a8d9ed4b0d279fcd5b96412976b0c33e4ffd3e868c96ead7a2e29efe7d3951a82963fa851af5066c8e99e6894bb1a1760ae2d7b4fb6e2a278936ec4641a55d5c501e07f9a6e804a68ab8aaa149fe6ce49e4b924c2b7669efcd995c5b65634ab5dc533fb593b1537e5a79edd7c2ee2723fa9dfe9058a68a068fd5d550a4c29e0a5fcd62e0353767f2552ac291dd0b93d5579e1517c652e48653b8d3916c09e7d956e8ee8f4643bbac3f4314cfa17361466c131cf05a9dbe7f9a2279eb058d218fe5b190bed013ed6eecdbcf634ff3442e8f04c6ec2eab64e077249a69c86ff09c9b9f26cb65a79ed12db31e9a6dc5bf9bf9b628b53fd492bba4c5b5ba796eead1ef00dc29d7790c55b29270a74c93cf374549b1a2d9c95b6d5ebd101efe79e900de9c87764e32371c8fd94fe3fdbb26d6a4c6454da8622bfe33ed2846c363539aedfbc9b56cc1570973f83465af92c939dd04d4a07f9af6656cf444fb7759b73))
(br 76
(pk 9 25 0x13cd590c900a79100fd0abbd9baf37b9e68e27eb36c592b29697afe5bb21a9d2a9b361767fb3b2088a4f22bd99fde89ea92852582d457f6180eb35eb93e84d9088aba732faf71fe8e34281ed14b06c44afe642e7b5a788afe470125bebbde62ac73c13b38d4acc5e949173c2a8ee90b5edb2495659c6488d99b1782543077652d6dbe82ecbf1ebab55a75cd7f318336d75a3d150a6bbfcd1fdab1ccd108ace55938660fcbcda49e6d4eb77b2117f24bab1cc2fd3ac5985e7e2284d3e60fe36d16acd7e905faadcae4ce39e09a9cf452c224bbd1156fb265ee24ecaff6724a2ac2bcdc9cfe27c9bce69275c70c09d6ef68f54e7f809293217fb927d78ee9deb71dcc26eb13c0b1dcc2385d844ff7a63d51fd2d674d9e7254e5cd34abe5c9b6ddba66daf94f24ab556426c8b8a65a61eab711ce0c9a55ace1b7b85c04b7cc2f77279ab31b66d428ae92d136a4e5e35746424449cabdb3a94e2e53a19a2e5de60b2d2856d966da2fef08f85cbbbef42add53619da6ca15e8bc5372e23a48bfcc4702db2f4fdb30ab494d9a7096603593d4ead11f82af0c7e59a4db33a8b804bd7bf46bf7c50d)
(pk 9 34 0xf70debb2d26f0c5e1a069fb1b5c4dfd1527dbba6b4b3eec3633245344d3ab99429c8bc866e99e571fec289ed5566d617a238317a67f537ca411702e8f5567fb4956fb4e656bb9d1e0b61556b417834274df82d732d85d2917cb4439b6def2dd53aaac32114cb339634297b8353eec1699e2fba85c7e50ada432dd9938cb4e5a3f5b8bd5b1be2efac2d926c6ccbca792d924fbc7fcd529134317cab1ffd64a6b10fbd842e5ad577ed96885b17c86fad95ba9b556a21061bcdfd2b8fdae392cc535ebec960f2116ed0a7eeead79a1a167d44c2445aad8b42ae7cbc3ff488b6c5e2305a4bef785eca9f1b0d2b45bca50a0b4942ed56dd9f31e8a4a4f911690c12929288ea732d2fa2135e1cf8fde6f72f368bd3ef719219afacb9d2847bc68ec9370b55266c9547e6d92c88d85e4b0e67e6a4897535135b73ddfaf5356e6ad277316fb4bcf737ee7ad93fde4fa4d38a8cb369a692f778cab69e6b85e372abafac15c26fab67666de5c1141c92e6d7a53594c9fc6d932b6d441a4ff7c5))))))
(br 102
(br 116
(br 46
(pk 4 8 0x3463eb94913b320c2891f37bbcf)
(br 202
(pk 7 20 0x16a0d3527347e510d90ebd33dae024d950aa214b5fa26a0dcbb5f11a223f6d21720792c85ae220211030aab518faffd8848fb624c4e39ad5252aa30c91016b9ee9afa02d25121e501eebaf26eb92a954ce24d7664d897370c7668422b707edabe08a5a5626112f183345edb28c896e77)
(pk 9 24 0x8b4c57defb1c83259247f8b6a7a231dc8127fb98a5639ccd0e55f688c72489da4e4b7c334a5797226f456a6fb45eef32ac498a22b9a55353901a4d373b91e4535ee4b73395f6d72e7f6778b238c8a65f18e8f3b36da2ec968982582b720d243a9b2d4bc03d2aa3b547933ba8856d694b6d8e659e681d578eebed713944dafebc9e68ae6d2c34aeb1797322539a64ad5360729735bb3f8976a9344c7748981d6fa3c8bd535a5138b9237fed14864b5aa4cd15cea6954df9e23c6be1316fa9b1dd6361eb7b8ca8b6a96452f89f2a7d93d539a651102d7115fc05c924bc86a252846dc729ea98c1b1babd9eda263fe7732f9e11fb2dce641ad463c518e5fad8cad6424b20c86932265d78c7f3c63c4c13db9afc90be551a99222af359af5f391118e5ef323c5328e48ca8d8fbb765391fbbac74ab5f5a8452c22c4ee5c83c15adcc07bcdafa96bdb6fb4a88908452c2eaf03e748f0318e3f766d231e2ec42934e689ad)))
(br 120
(pk 3 4 0x11d69a4f6d)
(br 111
(pk 9 27 0xea022706c5113906bd6b6b1145fd341391171b5df12fa8974ed3fa9ad54a9e22367769936c70dbbf52ae2d751869296b5d3de7f2883493fb4d9dd1c4da38a6f72be2fa4aa504a2c3602d71954c259111ee22995f4f6ccd38c5926935a92794c29abcd99a6c1ea5bbfa26307aaf52ad62a4d59c15c15edc44f06a67055ad7489aa74a0e7af60974fea98fcee81a429ae4dd02324d4f0a93fac8ad0a3ad7ab3c8ed7a4c595a9338352551a2df4962e2889b5927e9b591316569fe3fc99836a19b4d1cd363d5125e6c13fbdc2a5ba692835735e8b823a526c15ab9732bf9dfc932ccf20c5b4a928b268dc4654920daec6d54fe96b14d2a2d22e5cd14cfb634dbe5a6bf6a34c5dfc8b47736ecf4f8b2472bf59b313fdc28a7cd92edb6475e9a7ee832b21717c36511904b69dfc5ca44f929d5a6944186873f38a3df042a63b9711a0ae180af4fe22320125c25cfe334b1948f82154cf3fc51639fd87a44d7bcd8549b2206decd05d82bf664dc3369cf4cf677097e5c597d1187344f215aeb4158ad66ac4ba679fed7d6a7f2593394b88526c575e60808a3ee57cf7929351d6a328ad6d7969fc7f6730567116b89b9)
(br 91
(pk 5 15 0x9a90cd101b4a7c8e2c8b6b75d533cfe21979fea5)
(br 121
(pk 9 29 0x923edbe09748bdf8e6fa10b4aa72f2dfcf498b60aae29a6de99217c942f3a36d6a2b4417eda67ab67db112c3c93714a9a435b69bf366179d2dd6af666bb99366793506da9316f5e085a56d49857ecd6faa32bc4cf2f751ecd6bceb245ba5b54e516f18e9ab1cee32a2a4d2a590928b95b73aea928a944de0aad59c55136742e152ce5d0bfd4ab5b5f1067d193a4cb3fdb562d92dc8a5d514692d6c74d0a8c7b74cf2b6419825ecef3a31dbcc1da05f1e8b82154fc985e153064d33caf5a358db6d3e9335816945ca4422b72296a7f04d7af539442ab3ba679338c717e4ab10896cb8b55add5f6a7278557defc31d15a6742e5a4b0a8b65173cb81287a5931c9602f3d46d2da93363ee091e588897ce9442e31ecf35ea93cb5254986fd6729bf3e8a2ec2e932d2e8a8553ed062da6e267db28433a0572b6c3c532cffa176aeb27969ad064ec94e5dca4d376a5aa4c5e5d495b8b6cab17f)
(pk 8 24 0x4ecd00929d6d716ee62d91d679fe937228d3586a52ede99833e4dc68e5fc9344fec9f17751bc17a970457f6ad5d4fe6f72b7494d9a4a72ce15d5253b5bd24d33edb11dc2e60b6b96be60abc954549b1769202ea352ecc11b34ebd6754e774fe8d3da69fd9e2b51aa69c868f511a35833a9b2c91e79e8f4917d63a728de17238cc5f194f9fe28d34d1dd634273fc1d06a2d8be0992c9b62cee69c4e74fc2be9436516d4f2d))))))
(br 98
(br 116
(pk 9 24 0xdfbb9debf0ceb2fad6a3dadf06a0f1b027bbea99451d516fcf2ee7d5153c4a5dc835bad12ecf21a3c5bddcbc5ade36d456723fbc5cca0d8bd674d378be3d0754edf2fc2973a3e4e8b923546c778d9aeee722e0a56652e28d9c1b59e540f59c0496b45a5f0bdbed4478a9c7ca9aaaf90c5e0f35f69cef46ee6d6b92c8ef3c1f948b3bb37d531dd8a7254d6977d6fa9d445af6121a3cb41edaa71dd927d75a9c8ebbeb159bdcc8aa5b4e77d147589ce7f33cc2fd7de09e3c2df5e57ae2d7138fc8ef307a3d6adb04fd56851ea0ea556a9b159eac3a5abe782745799af483a8f0935b0d85fb567538fcd58b027acadca026dcaf28a6d1eb50788a13cc648b949a7083ab56aa9c8649b60195f703a758b615aa9c6436655a42e46122320eba92794bdc6fd9cd10a4e75e2ec7)
(br 95
(pk 5 19 0x6f5ab0a0f49b1add28a4b5db6a302ac49ed51fba8b203)
(br 88
(pk 7 18 0x6d6751d2e5aa45c50a72428e9d3147bc5fad0be93daa705ad413824459b8b0a6379575944567a4d55194586cb413ca5535ad29dfb551524b4afa4e17d7ecbd4c29e7a8acc65d27789dd5b56f77c22f)
(pk 9 31 0x15b41d5ab4d4e9f3681a91cf1c6b5d221a998cd2bb97f782724d0755845df7d4d6a03b6e7f974b379908ced5f84a4bf1b4b4bd2a3c7a31d297b8ba8cd29e0f5bc251a2f3cfcd76e86fc6daa20ff5c90188974ad5a63dca2538dde41854e4b36db5fd055dfd4da9f1b34f548fdf0fdaad2df5df5c5bbdd44a75f8be8b59e931936ea61453c49a999e7012476b6cbaf5c5ab2e88dacb319151a79d7153964238574ad34be968c8bfde0ab2b4c59725dcd2a20109176dd976804f785e52b76766aab5b08b2ab2b5297757d02e7253b68ad245d2e4df313cb52c75da8e2591c6c2d1551889926b9d72a628a8da79db622f9c07dc94bde28651613888a88ba9ad11db65a94f78d9ae2faa30b934a3afdb8cfa5a5ddadb7dae6dae95f1a666b431c889d463ba6bea49f94d38945aca1626d64dffa789f75d47ce0b3cbaf6d95f69da8f12ce2967b905514a2b3c9828d64d1bb8b85d24c5aa7ce6dc52689caa41b72df3fcb4b2c6738cc77526c6a986c0c65d6f30aace4b20d6edadbe9f763d9996ee5dd1dd46a57d53455193c365f9a6596317f69fe1))))
(br 82
(br 108
(pk 8 29 0xe76dacea515edb948a7938c5b35cdf9e6ae9f4aabaf731ebcb324e18dd85216abece6b9ba6bd7cd7929aee6253ae5727da75ace2cdaf2d324459b9c269249696767829c36fb1a928a94a128bc095b5ce2352b0daa9f13f356d6186fe98e8cef936f1a4dbc3d611018b2a75ab6e49bca50d0ba2b6781a2ca28bc2ad6df9286fd7b6740af5dc1a99e2d95cf76a6a56c275aa3ca27f82f04086b23bbc11bb2d59e2ac1233d7be9202bc4594fa4a4e82b3eda4cf9ae13f)
(pk 8 41 0x5737639f6a9cb2138256183a8f17c7a439a6cc0659aab05db96e2a0a7342bab51be93ad692b0cccefa13aab478b63d3fc169372e292bd949d9aa6d246500ed0d96ce9f4fc9d0990dde89b97635241604e6a0353e92793b4ab388aeec128bab543668ef7016b6db5e0d489cd435fa8566b565380fbd2a6d810c8084827d64eb44db47451eebac3720b7d56eaddaf873364a29835297288856d5ccdd96453d2e09cf6709ea72cb5c12d505b6809d51c3de6b4ae62158677eacb3353668a0ab91d19d651489bd488d2276db5c775ee02d6c64ff1153a538c13a754e4736633390b3d5130bf261666ab388ac582cab42cbdc2a9226b2586dba4db57a29b568882c06c6ca7e23808fd6639e11ae7412a8c86031cc532cccce8f09d558f525deead2dedf))
(br 90
(br 99
(pk 6 19 0x5de4edfd6928beefc5b0689c0524d67d9921224a95fccf35dca2b151a2fb82953aee8fb2366688966b9aaaf35e90df5ee72830ab04ba9f)
(pk 9 35 0x1ac589a9e745ad0ba2a4a61f382ad45b1ff1e73e930f2bccc3a326919b442db86c7f4b33a514d8630bb2966749bf53e5bcd4a5c060e9456b4a63bb8b5b7bc5a531cc4a71bdc048e16454170318615696bc6e7da6b2e9ccef0d30d3bf4b8b0c594dadc2cd2cd49d4580bedcefb34052f52717bbb7841a94babb8b912e51914c7358bbc072402ed77b9cf12236b9c1d58adce7a5651ea2693111cd2674065b4e6d2f80a2d1907562ceefa3d51a27b51445275cda3fda405f4a3ad3e0ead4169a8b6788ac96514362d8cada3fe6824b2b5638b36ad52582fa8ad76374aab34cd52ecdb3e3d1107674067e08e180d445d7176196ce82cc145058883a02a559ecee3344f6eb2b28e2d60cd0fc72db3bf417b74478bd385a1b31cb2a56be0bb53eddcc145b128867bc8b398be9209ef9de1fa77050c9249b68cc164ee7e2d90dae32155baa7019e2474f0deca0279d16c49b7706ed0656694bcc846dd6ca1b4a834642488fa33535a8a74938e7c922c8fb711f29bca26d2ac63e7711ba4185c329114ab2037ba3ddf772c64d381709431a64e9d2e74eb7b5d9))
(br 101
(pk 6 19 0x733987ce9345e6794f3816b49b267fcd859fa09f2894b1c31e689e6a4dea11e5c2e03c24321459bc5b96674b3)
(pk 9 35 0x4e92daec358f388544d1e51657daab396aa9c2aa29b314c9e9abbdbee5c45d454c3925cd26e1b5e6ce7ea3992937293bf1a74b2df1cbbe9c6ae4b353aaefcb894f3914544d9708b536e5c7ad69abeb4b78e60304b945b6389c83d953766888e713c9a4b90e54569ea1c69c14bb326d765f959098ecde29a9374b51cb396d36c73a8e2a5cd73066c1328b55356fa9d9423f56557678b1d9047316ca5f77463ce8b5774ea589d5aca0e94f59288877d3526ee908b66034945bb73972cf2a929e2aab553adf538b6ca56d3756fc124dba94ef708ad4eb4b5447f3399a2feaa4db3b7d35168192c53b1c09d8e14a758255272f39a5bf01a4a09ace1027f52d9a31c889cb7ef3038b1d4e47cf39dbeecc63ce908bbcd4b169d98e60f2883a9a80c5bd2650957ad4aca0f646cad4e937cf4fb7d0cd202424dd94b7d3a2e6e7b04124379e5fb9d666a888d72cb1896eb869aa2aaa4ff7a26948048966635dd7e26b19662ce745b1c28f26ade753d1abae0622f51162c6436d76d808f48877868b826060be900c3a8f4dd936729aeb12fd1659b65ad96d42ca2d3406233a167eca3e2cff07406b54d53a9f61aabdf3dd291d56eeb3b29f4ea2cdeb5a721c9)))))))
(br 119
(br 102
(br 116
(pk 7 22 0x7d32b1cb515f63a4eb52b49ca4c63978f24407284537138b32eb81d178880ce79b4be3ee5218260351144f3b3c791f8c35e9222038bd6364917add37140307823ac6c123fd1eb5690d80f1ad268b4896a1bc606fd089798ece4bc3)
(br 121
(pk 9 31 0x1f60ad5618043d0f3566e53ec8c99eba174bd6a6c0488b243d2bad35f69b46a4725974e888c54fb0d0121efb63a301d0f4d049080b18be5bad519444b88c88b9ebc3dab4780735ff5a95e4a7182503c8d46c31f6795080373fbd6d51c1a6a3bdd360d35bcb1b824d2b8b20aa4bfeb3de7b0bb01a55735a8bd4a99e4193586a51e92df65a2f967582ad8e44cb8d33294d0a0ee05196dd4b6790a4bfe39e5bad32da96bdf945fd26044b94bdaf20f041291caf4aa261579e2cb57592cfe03cafa276e225153968b29a37748a2657a6e83704d989763a4d377a0c7caf2a35bb59069a5791c231e31d68c7f3ca57f18fff26c99eec5097376b67046db9415898198aa6835b53631d2d8794c189acfaf3f8bd4925e53fbfe0792c56d7e806f9ad705145914d2a42b9a4ed5b0cb9912ceba1656bee152952de79adfca589b9)
(pk 9 27 0x2acff49d38e41a3eed4ed46fd1794e4423034a69e77289f7fe5a0ba46523ba7f6ab5b5b2bda90ab4bbdf189d9483c84136a91106d7860211ff9cbebc887df92c5a224ea1258cee6476a4af1b354be03c375e8a03194fb7909c1ec6c7022ba0d9c47f3317a7438e317409aa87acd7868448f86930660f0d912bdf66b4751eb9f65dfa1111e295d465f2e60d1179855c9f60e8353a024efd1dd2b35319a4cb7ed7cd3482bad268a72c309d30934a409294763358d96f1447151cfdd360c94020d4d503435fb6bcfaaf1747d89f2a39a6e4d39d63a7da7d0d98e8a0dad085c6590345fb52a60d067a7f61b32236091f7f51c472f8f3c1075ca3c65d58a6aa9ed48d544c36972ea94107cc5f3ca351dd4a535f6a996432855e637ac66a56b6a9b0c1a9afb115eb4a9c0c2ed3abb288ee8be436b6a99e5e60908294a2a351191fdc19a9f5e33540644c1a5111a71e718be7d019cf3563caf03d86d77980daf2a2d9fdd)))
(br 98
(br 116
(pk 7 21 0x3a9aa6d018bcfa3167f97349daa3669d74aed0191c058517a9496d7738ebaa77437946dcbf4ca8631c2f1e497525a3fbeee5dcbbc59a2caf3d355ba3d69cefa3d3900f2a88bf2d17d38e5de516bb9d95362f2fd1ea7b5)
(pk 9 34 0x36b5cb3217b85405aa69fd391cbddb3a3cfbce69bfcbb9cf16f74040c2c91c2a8f28bc88b6bc53bf4d35529ae44052c8668b2123cf82cc55ab4c5245a7fecc6a27f9aa03b162c1bd73d1b46c09f7f439ed372357dd8fd669ef7d9e27442086f1954a6ad352a6d268d5ae4dacb29771a45dbbe30bb6797cbc1dc5decfcee1518f3526aef2617cb239d3daa998cd215d7793686d5957c04883d2d7d6ddd2e91d261b0f0bddfce696b79b285fd7b383691dc897cf2376157397ad5e7a9c095674d56117acd3df8caa4af9a2788beca0f0d84a7786e7c31e9da9f79e7fb4c5f5fa3d69774f8bb81a3dae2236d573808f4f2fb241b238b3ca0f3cb9d7ab3a6b4b550c19c59aff40ff74f27d7880c17471b4e60595df90d37a81cc2546ab39e2232723b2bece4660287463ef5a63178131fb90b54364a405fbae63793bfcc028bf7719bece47bb288b24226bbcbfe67787769aac74a3eebbbdb33bd0c27f198c5fbce54ada07ff))
(br 116
(pk 8 33 0x89786c2123b1835865eef73af534358cd6e71dac6bd02d26da736fd59c97776342f928951e5785e09da1b5380bdd8c8e6db706a49b7e917bd2657ddc96b3b1a9b739cb4c5815f6b9d25f175bba3da4af3c48835f5129fe9a8b81bbbabe3688c59fe3d24f4ee77c4af82c6dbb813ac951e6d0336cd40212198d8032f1705e49c874eafbe782ea217a19cbe084bb5c9623db9e22fb2808c7d21b21baa3d686b63912590d3673aab5)
(br 66
(pk 7 26 0x7d10bcc270749ad70209486f7769867225cba4b21a4e39b1b5c446c03ef30d262c2fb5498129a5f967683c73633fcaf8260b0749b3eaacd303498374da2f435aa3dff0be2c12ad3bd35d2d5)
(br 120
(pk 5 15 0x47fed4b9daf4577bbffff154feb52d7b9d158ec6b970aad4365af7463ed)
(br 100
(pk 9 27 0x9230f6b5f4c06934eaf51e36e54efd1e5248511f262ceae514da2ee3e70bbe9db86d164b397501bfebdc6914fba6ad9b58cb6aa06b18a9a692fabb97c35ace757a4b630ccfa6f2299442a8f26706a35c6c9634f0d2531d55c6e75ebe8a651458b9cba8f42eaa7241bffef07e8818da9df4131ea2d7712fff6a5296e37ee89db3cfbad6ea94169f36e1bfe2ea48dae6154518659893ae332ea38d9f64e299afb4db4e4effc17de00cd4fa940ab74505837de927fbdcbe03c5f9a5d2d0d85d162cd70541988e524751a6ea68975def01055a5079e277fd967bbf5e4a7e857949f4ee9e203ce03d062b80baef5251ab5c8efb8ada333c57afbd749d46d34d1dd494fb5ed48dda3dcea77d45aef86f7c617320c20aaa9f05d6c30575df5355953b2aefee97806da9d43)
(pk 9 26 0x17ba80cb5731468d16d7d2d4f95d7a116ab56b5d75d9a62a9384b1b06c2fc75d90c2ad251ef14ac63373b5ebd3f761578a7cd3f5b58e06c580dd577b69278bf740305112b6eba6570147906e749a483415fa52f796b1a4d6d486ff805c6599cb0d26e704fdea3529085980ed52908d835ee6b77fd5aa497802ad2f0be7c7a93aab0685feebaa4c598c04128cd8d49b540297c5ad5eebe83497772f89def45bedaa9f1f74aeffa9a9690d8d866ba5927b3b5a384a9cdeeb1c8e5298c39e8e7886c14666888d267fdb4e47a15111c525469d7bbaee71b75fd6772faa8fb6b86d1e23115aeb09236233fda5260547752182c87bdce4b7fc5d59c96ffbbfe82e80f1f7b9e757a618aa2d5e7d0a9f602b9452d2eaee6388f58ba864ee18ef5bae61a483df4042a1a1dfae053c71912d79c35)))))))
(br 99
(br 125
(br 82
(pk 8 25 0xad1abc9cde75d1c35734d45d7f26afcaf35c8daf1105c3c5d4f53854b3fb967e730dcf3e391e66853b382caf0a8e605d77ec2fe18e4bb3e0aafc79e76bfe8a7229a74446fb1cfb9857e9f07b5ee73ba3e9f7857758b391ccc86f35295c2a01eb0822ba135a78a52b855262ff4d74f533045d14fec42f34d1c4e89661048bdc220588a9e6d9c17b3c86d7b9eee067844f472ff5c52ceb70a8893d4a8a9a90d63f1)
(pk 8 29 0xcb774523a7c1a3ccbbb0fe24f9a1e53c884628c7aa81ad1158455e0ad67c683c8ac896cd7b135c59aed97d5cdac9e2ac56a9a2f0463e1a682baacf4415a6f9e9567749486b772e45d8a59b24b9a88ed2ba1aef20f4522f72384f15cd5eacebf35a28a8054358f84832b9f40d0af5f044f11aea3c9fd617044ba96d7a72fc23b20a8362cd9b3995b2538bace6cebd5e31c2b3947b65674980cbf9a27b5c5372eed9015df37ca6b8b7d0bace118f18ea772e7248de294417ffbe2154b1d67455ba48ad5b08b477ba682c5b49519e496d76b7b2370ccd7151ae13645249b90a8b3f28880d77df35d7eff9ad8ac8aa20ee974bbebd754ccb1647397ba78a98afe8d9a9856d6c44b15d2a7163c158dcbf5890c9b679f7f))
(br 95
(pk 0 0 0x0)
(br 77
(pk 7 23 0xda39c5f4e6b92d36770a8be9f2e94a2eef365fcbf30cfffffa6d225a8a7bd9dbe5a6beff216579a8e68e6c31f66b9cae39b0d7ad63ba5a6629cc7fa2c9a2963210a528d55519a827f8cd3c917bbc9e151145159f103)
(br 115
(pk 6 16 0x5d0b2afb6ace1716c9639ff46beb79a962ffad903dadd9c0246a99aedd7ba328a2b137eb0ffe03)
(br 121
(pk 8 26 0x921f4efd3ec7fed20f59e037bafe25b68cc04060f23ec926267d8f3dd0cd27b314d931c34477f94aef7fd1419ec83d860244babf1df34e45f44c45b51407822be4dfb84730941d696110a8995b60a252be098348e034fa4d8d0797f94172264b6d07ec96c7f9590b80cffa55a6b4d498a8c7137689e0776e5d96918f3e4d931fe8cfa9f8f32afcb56225e185427a7c1d5888a8cb1152ee549ace5a8a8d709b9ce7d77c90185594b235814a9c84e41a351180c19c5daef0a888f3138a69a0f0adea7deea8cb15d60b0c592d2f)
(pk 9 28 0x46ae709fae19cd35d548c82bd6710c871330ad7a8d4ff2f056b14d2266e2705fbbaebffb5254e5393e2a174dd86b774dced6c9fbb89f24e749bfbbcb39367c6d939fff30df4f694527b389fda57dbfa47fd39e212e9de7de6082ba79dc34ff8272f8112763b59e7ffb764d0a9ae8e02a76b6192da5de5582feb66d0aba5697fca7c317c6d9ff30d3dd68b3bb5e508e4b0d28af5acf127e3544a0ab4b6b87a4a3dde7f7fcee8b773fe79ae9f4f05f72e9fdad20ab61cd3fb1c5e1dd6b69f5efba9204dad8ab0139ba62fa707775dde9f4fbb8ac5d1b826d36b73513e6f6227c561a67e9c34ef5794e2e078a88c5e59089b9d964e2158659b99d7a57a2525ddc3c92f69b3798682ac576703f4a3f6415b7d62fe937fc1dda89a3df62dadd164f1528260d4969bbc1569d3974af17d4fe96272e63bbd9694cb24faef5d16473cd9f699a5627f88d382b59fdd24e18db34d12b657a6ab1194906b29ff64d7012ea4878c10aed2eb4d3e6e6b8abf2d))))))
(br 159
(br 74
(pk 8 44 0x34cfe0062704a2fadd551cdb7de052b90aab04c1d5ddee9ffae9f078d68b10a9389779849e242fb2cdae8f28a357c19e2aed531b212e98edb3983c157dd27499c2d2641a7cae2311c345c8b4b16c01ebd28171b366598b65105add1e1041edb7ba2f459113a5983c2081a2cf42fdf06c1b0a8892cd98bebb8260fd7ca2982e7f459fac4ca636be11e8bedf2674daee51075626b3f16d4a9f14c1e2f7bb35013994ca591504a178748e2be7da647916b88d4bae75360d7ba6e22c5c8edb082a56fb48dc7ed74f0176a22c131dbe32a51195e5df5c379d58b0ec97e6b27454dfef6c94577555ee93cfe2b1e6479d1182c1a59aaa333fac4bf77856f76ce27854c297aa01974cb771fe2c59020acd98be70b3f1)
(br 79
(pk 7 23 0x78d3b718fc9e7d83c54ae0d16d4a42dbd7799c4d76cc54c37acdb8c1a3f105be0b8d5778bb0bfc59b68b0adbeb179b679dee52b18e3671e7ac1a04c23f012fcb2459782fd8e46d7178e26b620a2c1ab39b89ed7f1)
(pk 9 34 0x6b13a2d8cbcf116c5f4f83aaa8f5626dc25a5d36a591d3559cff053dac2aade7afc2f9545f82d4a23637ba0377856592efaa557e2d703fc2aab5f5ac4bf2b92c106c2955afb407ad6be236b5294d5158687dd98d4a0eb6d63b5de09b9b5dee35fac09e247073cb3beaa968e69ab66741f771677fb5ab6adcd84dc36bf90632f7636d95c1b7335e11de376f97ceace4715f5cbfd31b40f9d0a7ae6aed9b566c2355669fac6aecf39ad2cc21776ceb64b5e793c9d8b1c408db6bbf9991663d7671ae37de6135cbdf149aab4eb540c880d8ad3e3f83f57581f3a4eef86f166bb0a2d7e4efc44779bf7391c5422d9308b735a5aab4f88bf974d6e4bf5895dee999b21e2d8331bec975552bd4a5fd9e2da659fdc7f45ac4bf4703f2fdfccc4689526b547b5b0219965f11ad6b5b158b3a2c8ce803e2cdf59df8dd3db5ee92c8eb1151ee9b8e61a04fb4d9074598b06bdcbc47277592c5e5a2cebbbc4b18e6aec9b4566cd5423ee8475d35057f12bd84592fcb50cce5be9f556d222b45e6d15b55851efe1ffdd45b54094b70acf5984346fb096b5c0638eb4e81f162c97ef8bbc962a27d88de5)))
(br 164
(br 79
(pk 8 27 0x2b354d315bec0f9a53de9b32eb09b7fe03bb5e4d5aa873bfa6b4ddf5ca352c5e331b5d868b4793e2b555eec6a72ca5982b528ddf13c9f1ca85ee269bbad7948b6aab5e4206bced056ff2697c51a8b0235daf888fd1604ff4901aa641bddeeaaa57a7c869be60ac5dd36569a3cb33ba9f58b9c04bbe62cc5cf38b6a8167e6ffc47c7cd4fb2258aa7da4e7dcdd679974851e7ac5b2149df151b4d6259b675e3cb58a76dbbb65eebcf1b81ba6d54fb19734b54c564693ea51fe2df116c1b5514afed6af0afc249f3d049f4599765aa6dd3539a67986aa62d9fd55a26d62b211f82bf89845dcfd22cfa2bef)
(br 108
(pk 0 0 0x0)
(br 84
(pk 9 30 0xca9d2ead7c584064336402c609b59756b7c46037c5f58dc16ab6a7d249bff16c1abcf124f2619d2191cd98157848b5e2f8cb7c869f04a1ae983d1e1118f94658dcbec8c75a3f13ad9bcd2702a4d853f160d0bf7a6df53a2cff16c9cd99af5fa4639e7fe6e21ddd5586d2cc7e2f8116e311d0dee9a7e788f3f34d395ff3660ce694c3291e68b6d95cf6bcf7ba1e0ddf61a59a6fdb3cba7595be89977a56b2ee85afda2f8d79bff12ea6274ff06e906f8b7f682d1377abb529e2a9b58bf2579ff44b2d1b90dcba74b368802639affed51a4c6edf21bbc837baf3c5f4f8834fb7e741a44ffab64d34f5cb35eb0483259a7acd6d1635bb6c81a6cda4458cf24d4259bde4a2fa74bbffc7bb3ec62fdccdf56c37f3cd3f8ea9aadf07a7648ac5fb4ed45fbbfb12ee32ed63b1aa632ffbcf2d0e7aced6aaa7853e364f2477d6abfec75f822d7e4763ad7db5ef3ca8d366c69f6a8c7ca030f0de3c5ba634f6a7c7e325a05798db7754c6ecbf5264317de7bfe2b7f)
(pk 9 30 0xfabf17c1e47018445661da030595b59e8f5a8b6d302df4fa9dde3ffd2395e9352ac6ee36af5a344586a736e982dfaa4d5744429f4fca756c56ef018690c4915fc47f6a8341d21b7d62a752ec9eeb09e6c3f5a45d27c2b390d14c474cc15f887fe39696fbdd3c8895b01b124da80cfa7e53ec9f55e4fbf9b9249f00768fd3e79fd0f69c3421d57fde679222b554af1b567dddfd135882bf89758e7d5283cfb35ee8bf9f0580db2c321bbc639e5eeb64fe0bd53548801d3da07ea9182b0790a61898fbb416034f889f87e097bac25d4f90c06b12fdabf1d6c037456a5da3f85784bf5aa26031b82d683589c440afb04bcc130f3761a3d558beb104ad2df05a7c378980d770e709f9de9ab4bbed8b1ad35ae5d52809e49a921a6e2d86f62b9aaa03cdc89240dceef6f96bfe0fcdf0f1126bc8690cb5ad7a2b3e97407859d))))
(br 169
(br 89
(br 161
(pk 7 18 0x5cf4ac7fe5bf5542b09fff3f6c95485d7f139b2d71baaa8fa77c45d9d0846e48c21b217f392e82cbf04c1eda1fcec58d6a77f52e9b7c56552aed6a0f05aee2c86d2516165247eb19d53be203e4ec9f139d30d03cd924e0b1586ab22347927fe19a794bad974158bd356df89257e06827da5f2eeda5f8b2139fe3f1baabacda0f4a62c079562f7fc1562c7e422fcecd)
(pk 9 28 0xd22b17bfe6c813a55909d678bd6a2c95f79eb41336d749abf3fe6e921848aea6a4b648c692279ff9cb5f04d4eb3d265fe1164bbb4a488d4eb74f22b2525e0dfffbe420ee9c7640fcbf6a5da6ad412acf216cd575c3335bd92eb4d4a92df5e84e6d2fdb2b51e099b27e5f1b2ffddc0c6cd656a2c8268f0ccbe2c15879db85a904b6d3484062a9d90d0fdb23719b4d5da9d352aacf5a8457e2379e38975251280c3c5f858f3158b25ffc42d45eb1298b371f8be4d035ab4d629a82bc201d5437d96b66d9e4367573d7d29ba03496be638569353acfc22ca2cbf7c47e0cc56c179ef344c160352a4ecad48b2e96d2a95c4b5e8b21f19bdb4aa70186aaa06777da159785e2cce86bedc3a7ce079e4465cf5e45a7488452ce457420901eff856927278b5f5b4c7fc2aec124222662e8682b599e7622ddb1b))
(pk 9 37 0x1b4561642bd6926d0b35e35a8bea5075629a83ce75e784e0f214917f4c89fc6466d793cdcbbbfc0ac4e09b5b1ac5820958d238fdcbacfdba4d75d36c9ad4db4a0e985fe0756fde7a6a375a49cd993d775560eb4b0847af7c690ee96eb092be2f83a513b316c1a92a517ad563b2112d35dfe9c0ad352a9296eb4ebac76ad5a692df52afc4a93766aaa332ddebc1a4259edfb01e2b179af497415afc9aecc9ddf35adfbcf53b66f41915fc47c7ec0c159af35992fc89b21a03899a58e3c9d1b977dbff0937fee6320899bfe0579214aad7da9082aabe29d2b837693a5ed30ccfc7f5fbcd2427e14eeb85eff13db67915f394a6b63275776b7c5dff9ae7ef897e630b0e3b22d0337e3cf3db1b0029badd6229316d361bec9ac5bb5fd241affc59ae034567ef8ad5e7ac415978fe53fc5cbb7c2bd32be920adf1ffa3c9a49529ae2b0d1cdae74d39a8558bb84dcf35df5b30856bf18f551cefe376b6d32f9ff068d94fb22c79d862c3789fd))
(br 98
(pk 7 27 0x1e3761d66bf498e424fbb9e45636a71101a8d357a090a337b516d7ab75dd342a220b01b4bbdb62c8bb11862f9cfaba8f4f9770dbbcb7fe2df646e86056ef31df46db585ff39217d8575c17d160f3ba27ec9f84f1b4d239b3519cbddf62faf4ba0f0ac2a034fbffaa2690c5659)
(br 78
(pk 7 24 0x566c86cddbf7344c1ee71cdae951e4158aeb385626ebbadd132ef8535517be0b9b057ceef0d3eb564982a5aaad4370311f167e7d45ad429564a2e7779757756cd97df897713f650c22b145d38b10dfeb7ddf267535)
(pk 9 29 0x13e53fa0f7c4f88d9471379eaad77554fb390aa2a26de48317761b7d37f365dffe17c6ebbb1cd3f179e36e92c83617f463d390c63eb01a571b0f69e4835ff43649e54a39b593e39adc5f1573674068dad158360ad36e69e7c46bf0a94b57aa34d079babc19dddad1e8982ce5253a0313ffe5a7e1babc7a0349d2a85649a2efd7af3c5373ab2fb394d84eebcdedd55aeeda5b1660ab2431aefa362b4aec802a6716a39b1656e431fb9c06ff86a9d3a7fc230793c06954dd3e1592aad77b5023c2a59b7b97412420f23af4ae5a9d278d7e1cd51b5c33fb03cfd2a4dbfe3f0a9657716eca4d89b24e815d71e70c565cf644f10415fc45a660ac5bbc6c079e42093cad8cdde8b4aac406377722112791df6d99a88981a1b39b0a31f6bdf080c8651538373af886fb2470a41587936e5558d9220cde4638be1bd70d2e7acd98b4ad289e220d358d91d5590e7c792c669ca6fd821bdcc1ea31527e6a13c559052ab1a89a4bfeaac064353a753e0f51af5356bda93fce5dd5)))))))))
(br 178
(br 100
(br 94
(br 121
(pk 8 26 0x31aff3ec961a2a6d34dc8c15f4293cbdce5a6ea4963485714d4dc956e9310bdc07ff0146c9b3d3bdad35856183c06b493cede7fdde0bfd2d0b13e2e5af773bc19ff7f005156e797deb61a8df46f9f0a4fe779ea6a6d26ac827ee8fe65c96021973771e01e98520b9d82fce32eb5356e9b1ba4f4857019b33cb4d266e0f3fcba093fa4a678ed7a894d73a7c179430d278dee88cf2cae77d6fda3f22ba9fedabf)
(br 149
(pk 7 22 0x30c0c63029fdb6020b21b7983a4e45d857393d4632faca9afa89454fe9478fc4eb7048c92c1fbe28f792549d125ad986c09db3c334c93bd0cfa7a691f533f7f50d227da324349e704fd3d4ecef7d216bc36139fc7ac6b18fdbe5a2e6d36fd1fb4c76e45637a6d95a4766e6965f7)
(pk 9 31 0x15e37fc8af74d529a4fb79fe2b3eeabb505be0d5ba5d379b7e204014517add2eed069bccc6febf43b6527c49f10566f9bce7c51c706fa6a909cff6f944f12783dd5eea2f7915ce26816fb285ba92de6475a633189dde9a95b69e9498bcef6f28ed1e82bca89192dd4b3ffceeadf027c6893fcbaf37d17b4dd4b4de0ac37409f62bddd70bfee6d12fbc16e73fd14e5266b9a2333904db62b3ebcba82bdf26a382bcaf3deee189e09b9d8d363b9223a1804dc25e19f10eedf13963ed3f8bdee1396805157e16eb5976b78fb8d0acec3b37c9077aeda7f6361ffc3ff4f7914df3e011afbd3606af2331e905d9dbfe6cda6de8ad73c134f9b8d8025d25b296e697ba39ec696ffe25d6f827f5ae5f8022bd3056b527b51e3d1b9f4ba5bff08e7cdaff219f849ad1b9de0af880e37badf1d93cb375693ddca37a59c8c9ae336f9cbaa248e4f61b4c51f9fdce060bf8c6f564ff197b92c8e0199a8cf29f61b7c6dce4f21b4be8fc2b17)))
(br 110
(br 149
(br 91
(pk 7 24 0x1ae2b5b23aa6e3c486b8faec820abaff388d731eb5e4e353275649fb36bce49d6ba497cd7bd20bb4484e17d65662924dc9d2ddcf9d9126a9a996fadfd27d84c81e31c6aee2235e86b5b44fd0b9c8253e7e431c88ee574b6b23a4e0939ccadc44c9d7c2f863ea2c9218c8fca2fe3907a823361a8dad7134ebe6bf6e171b)
(pk 9 26 0x17c17cf62a6eaa6333fd250fedcc760acf035d30bed1ff246e6b634324f53eb1aa6d595f7b9c90d67b0da74e5d52ca2269ceda358206eee8c79d1f8f536b76b62f80b18f3bf559636b1386c7dea2349b183b84ed6c11e8fd4eaccf89e8618f3ec61bda494db686c8ed6d36be4ba31976bf98602d6121d9373e47259bba0412890d93767b4dc8275ba5b6d5fd6345f5ba99ed498e9ae382602fef529cc793249d82e9d4b1e9ab25b904e93c113ae66c9b4f85d83b42b86da60b17c276b6c16a4a154ff41272930eee6c7a51d249b0d678139b1f94405ae3d1264aff35b54ceda7ce24dc4db36fe0fb37a4d325b34d6b046e9ebe688d9bfb04776f84d247b09c7a9934aee3abb05a6cd78219a7af625af15c34b3cf5adfd0351c3760b634fed5a82962f8c8ff4313f121738317d291909f19f53e36617549b92d31edef))
(pk 9 31 0x34cfe37228deb4fb56bd27f188caa416327925a4c4fe72df0c1bb88046791d4606e9ad86f0c164fd4d8fe9a655213da43779f413be867b494f9e69df05a24d61204867fa7c70614826171bb0c51166e4cd37151867809d2c777ce81b1566130ba36e01a97755c6e28051559190cf0b0ff1bef06dde8954df45f3ce322b4b085c46a32bf3f3a4f7ba43920681b6ed707c86094f8af864ef3b4dac79c6ef7bb347fa3d3eef6f82d851243694963348168a17927dd8c8be8d53eda6b0b8bf8c4ffdf70074b692dde72a33c997e8d91d7a32c9c679244b6bb1ad79c8d924261578d3390e74ec01453f9af5d8cc633da7b5f111bbd46928921a88df1dfd1eb4e9c27813d7613eec0409c6a2ae24df77ca5bbaf75537b81a271d9fe18725de1a38addbdd6b04d82afb5b34cff5))
(br 102
(br 119
(br 158
(pk 5 10 0x72d580dff539972380623e54dd178cf651ea6ae69bac6ebf160dfbab7)
(pk 9 32 0x199ceda60980ccb8ca06efba367ddab2c63d01aa62e971fb4e04956652f9f66b5b3bf0d31fd8baa9b2e2722be9785dd4a74ebc93ab419ef75c845ca03d64546a090f23a253419e938c69ebd5996dd46f72256b54d1ab1ab2eafb3945fa0287725972dc92d794cbd5406f299533cea55f6eb8d2680bacf4fa1b0d157da14fbc6ea0cf031e98d4ef75b8f424a765cccfb0cf29c80cc73a5aaa4d334d8d0cf936e99dc579b31cd107d714dd1dde9256e383ca039324b2a5c5876511eb280c1a8cce7fe2292d8e5d97ebd0cf5188c7afb6d8351758e9c2eea79565ff01eb88a1dbfc67a6aa3448d78c8c8582516ba4c86113376e20275c5031e61b6ba1e33c6f2893ac5d19e17576a352e2e2d745c657c859546891d0bac19fe695573c466d32fd352890cb535f689c68a228df98d7719b6522cc6d36bd534d5d4995ca21e219cf07cb8833e75e649c5ab695d59ae68dcbee8768b1ede8276b0788cb436cb9710cf4732f506cf14581a94d1aa6bec851e8917b6cca8eac85f8ccb997a947e8535aaa651495ccae0351ba8b5974b0afe54ebc99407ff067b51a68909e5e68a091dabb7ba9a938baaf92c06ffb9197a7ef))
(br 120
(pk 4 14 0x2c304dae3b5188d8d4e053fc86517d49)
(br 121
(pk 8 27 0x45c24f8bc45d63b32e9a436eb14985cf2d2d34d8cbb9228bd415188c1f6beae636526e28e40be8a2ec6ad5c14858d010dbe9f51729678496e9deb3ebcfbc5747519ade5ee05e2e1857cb7115e68066e482bb6e2a691ecbab2327d23048078c47c56da2534cb8c8255917d8f1a5bbceb3951b0f46865f6c360370b9f2aa2536b9c508d7d26c533ce53b1975a1db90fb2ac9ef5d1adab8af761937de3bbd00c237795f295dbc5f51ab0cd2f8ccb6e96a9d3e3211a1334d657119e5b84ee53ca03691ce196a5ce9852406ef655b92cbad7d5ff)
(pk 8 37 0x2e3fd37de7268b4c47e9698ef19d6428901ea4f149a241fc60dacf61b6ccc60ebd249474947994e6ce419f735e85583cc20cc3d841fef5e9c84f3eb9fd017920fd62f396565e29f4353f6491d5c662beba4a5d51a5ae2199945e424b65e6ce9a61970de90ba3507ab2d3fa04392285fca8d7eceb4d250da3c0613069e9454486fe909144f3afbb727cf469e1a71cbbd6eb469cbff218c6635240aaaa724806dc8f00bbd2428a09b2ff4fb7a07d2c5d7d4aaaad6daf49ae20ff78cb24679ae6c7d3bc06c714429b34d921cf4b63555345715e9166d2aae2e92dc8275be19d219d9a4e53c34e523a8daec6c30cf54e75def2392de29f89b9f7fd4493494d54e19fd465cff0befbdd))))
(br 174
(pk 5 14 0x9b3cdcdce7d29bbc65e6a8c1fc21bfeb08fcb4e7fe7ff290cc3ae17)
(br 98
(pk 8 45 0x291176a2c8bdf24854632fa2facf3c190c0a148a6896147ab75a5ae79012782d85be3f6d944f7768b8dff637b4b7c7a2f8fc5efb2180b6a54a2b765f5853e3a3ce4613fe72d4060df8dce29852b75f45ccbc58073e8f077c54fc5ebf7465f7d623d218cb9f9842cd3da0bb69bd46e215b2eb5a24a9c95bb2e0b193181a2df629966799a24916b7e76365df6d6ef3c8a7361259df0b2e7dd8fd3e8b0cf47d38f344f7a3cf219ef7396b82c9eda5169615886c7fff36e5069ca553f53fff0d90da6c663ef4509c1ebf07ac2e71372c5999e5ae65c8b6f6f90ddeffad)
(br 82
(br 119
(pk 8 21 0x6d0be3187ad362dee9aef261fb91408079cb723463d1a9a9e595ce0cf5ccb8f5dfa6b9f6ae8572f30c5c06ea0f238088c6782eb7067b46b1aba7622f57f4471d9b7cd1217f2fc4233588d5924a6ec47dfab034f9c18529a814bf5b9e5dfa6826cb24c74e0ccec0665d0cc606c4ed1a7619e892cc7f8169f4995f922e31c93bc678182e9b5b83ea718e481eb9c925e4d7e705c93f7e18633587e4ab888d51b5ee39ca6c9cf2b72f1e4b72f11a0311f0d3fb43ce3439d)
(br 149
(pk 8 24 0x1258d26fc8d248439a4686d7351b1a1e72367869b24cd4d3ab0e788d538096b1adac3d611a92c69344b1a42b3d624361c79b40c7d39f5f92c6b6c12724d452c34a97bb4aaa74db6d15732b6d7c1215756053352a724d39d59359b1dfba4a555193cb66a24769571c128ac334b66c68cdb9d51c723624c8d02496194f37585a29255b7c78461cd13b6e43d1a61f7e73a3b9a4d33ad98e4bc2bf3879359b00b0dcc2fc64952758e63c66394f1cad3f052274164f92493b29731bbd735ba21405ef2735e1b9d267385a5b44964a4d45ab30dd58db573499253b07ce5ced3163f17)
(pk 9 38 0xd8ff8a634aa23c92ae3bd49ad8cff4f95f338a72d6c294af76c82154468fd4e57f528d53e1f99eda4c63d6466319174ed2abcc3e636c48ef74d0ca46cd3973a28be1b1a48d65b10353f07cd9a354f8ffc7f46b7d0edff1595cfaea331a35194d39641799d13b93a198b3c38d17da4f24e91a4e84caefbd6a731a955469bce6999e6317d624727a2ce5711db4bdd68d0fed02ecaa6bd9fad1eb8aa6577b8ecf2b14d1e79e747eb417f6a893a0193b942be5da8aa7020fa8fe24eaa922b2afc0b27caf83e2c07d432c618ccd3e8f7dd65707dce479d6d0eda5cf16792fcb7bc5d6b831a06d709c163b1fa2446ce93e4a4c8b2393d276e9258da47ef8ab23dfb148be724a8b68b81d85c3f9f8a23179253e9b46a1b058bce447f5629aa8cf2c33a77b49df856232fb391d826f31193d46e7031e927e205d3b31e106c95ba938f51ab6e2eba9cf3da185e7176a897e5a61ea33c860af3a797bad6c464f0282c7ee739171e90d7304cb56e77f8536da5153b2be2470d8554dc3)))
(br 119
(pk 8 30 0x22c0b8bfaff4780d9546ac98e69f6d5ee45b2e01cfc95e85d9263a6c3b9f1cf47ab20319e4d04f6893c5c331db9e6b73ff5cc3c10ede675f6724de70c7167901adce582ffa7dae02ed73a6b255a24b0ffe49c5d01433c67255571c19e1f176f71935e2e71e3860cf78315b799d30e9ccacee63a9cb75c0fb2eda51ef3682d3e9265b72f97a2b8238bd6db3c4168932efaff94405ee02dfe7724ef5a72e751893ebc32758e6335a4ac35ecebfeceefa3d49cf132e63969445fc1145ff738ccff012d17c7bae05ed24bc8b8c72587f11146db58d6b9cab2f7657d61a9fdd)
(br 99
(pk 2 1 0x12535)
(br 79
(pk 1 0 0x3f)
(br 105
(pk 4 10 0x6944a2fadd73a525a0327b6e5)
(br 103
(pk 6 22 0x359a904ecbe34fb1abdd6df11a8f4fbcd12b18a6be1b2ceb9cb7f72dde4763f0cf4d49eef)
(pk 9 30 0x1b56e9aa73f1d9142c3cedd53bdd2513f5861b058f44603ca3fe8c66d777833e2c5bb1af594431edf44eb238088dee7219701448cd1aa5d9948c367eb14f9829fc7f49f19e6b35fcb8606cb5320d44c5d735fbc8b32e50bb252c69bffbde326b8b88d213c4120ddab5e332b62eaccafac57c335f3cd5d2719e10b362ba3853e386d8cf8b7d177bdae2cc6c0febc0ff1cae7781ffafaa419efa46933e240fb7dadee32d765ee22ebfa29bf3190a156dc359f8078dc78b6180ab74ff659f6b967ae9be57cca6a636b36f5d86e3bcfbf20c59215f2d182193f48a53e351b5f0dcaa333ebea908d0224cabae7d637788dc829524d541771c519e0072c96bc642977a8d4bbdcefb15e9d8b89cfd5b8d7b4adfe813eed3e32c6ef9a27ca5daf99574b5d727c555c5de3bfbce32e958bcce81fb49a435fa2ad6e8f7c48e29ab29a699f19114ef1915a58e4e7d19e04fb70c722ac42d1bdc0d419ec60f15f5324adaddb5ee2d53e73cbbab711b1a15b0d72b0aa765c767fc5ce86c9e791977c43f57dae44a2f2b19f6693cfaf27c4cbb932aa900e3cb74baf8b5b4d31c9e0d5a8ab4586c5f3b0201f75be13))))))))))))
(br 94
(br 115
(pk 9 28 0xd612901b785f5af5f615a27184605a9799ee9e63f61ed6aa28d9b734da8632ea4b12cd9a54169ad585dd5b6893c486f757a0f01539e41f4f354077c728ef730f9c1ba302cd2d63f637ba72db5669c3b73ffcffb3387617738298c16965e8bda66670295e4707d469f636a8ac171daea5deab588c0a94abb27bdd07b4d623f6d857e60ace78e779ffe6cf36bca37bfe056db5e25878fc6c3b698a0ba89a7289d81446ac8beb1657fe2679bdd26e29ad36ff86d1358c91cf09f0c89986d54b1f84e3b5eabb6b7ba6b028bbe450144eca1dc4cd65e2f9eea17fcf77a89e1602b83282964544c1dc8eca9b1c4f25f815a609cbd6f8634c0f8a4f17d1a9e446a31dd86f4b8f767064b6d8768eea0bd26912e6f99131d83cbaeabd34bf382ec48aa0b5974fc2ddcb4e076fd)
(br 110
(br 149
(pk 8 27 0x1da7d95afdf1953b548e4344a6b192c31dc75c9e27c531c9b5e63757992dadb5ed4e34861b4fa553fed004676f38863b44b9134cd1abd245eb74a47121576890daafd276f3c09e6b693f1223df1ab25c1876d1126dfea60ed2eebcf3ae99fc89aadce689aa2eb74ee23e311c1acd83bb1d80f5288ab28547999cd12df8e2c69b79e1ba1d9d49a76139c1b52699c76addbeaca4b543bf3d8cbe3fce0d127f44de234f51d9aa5f09c2ec6129a404bbfaa7a1da7f28273074adc7a171a77e496fcfc09f4b04066769eaee3b5b532447c6d36da7fa15e7d2632619a96beb23d3b19a768ae5f11d686cd28621919f5fde679b9012a74d89238cd8d367f4b368ed4e08d3baaaae6dd64b3ff1fbc144ece0de79a266753fdf7)
(br 159
(pk 7 22 0x7d17c8faa13f1884ab33ac8169fee9a269c99cb9d9fe4f9ad3c7b35115f1327c9e3d983544dd4a22babd6e1ba15fdd6fb0d946668a4d7e5bbffd066199dabb5b60b6daa7f576098d43307d952c647ba9dcd4ab96834e46445c71f813cd1c0cbfcb31106a3514c12db692d27999acfce48e362df0d82b741e320901e73dd23f7ed)
(br 163
(pk 4 8 0x697fd3ed544fe81f7ba765a43)
(br 169
(pk 7 25 0xf3c7ef32d7504a6994ecff2ccf24fd77d07a355e8888c9a662df86a6a9027fa7e09da37d97fe79921db6b5b44db133cf0b1a42e246a4d7d5ce4334f35eac1222bddbee804eb8ec960bda4f499fd7abbb3ca557ba05999fe4d279e5262357c60aed976dc4e8544deeebba87fe923f2b5d132260bf5ffa73cda96b9c7bd109983541113ebfdaf191f969cb9de247)
(br 177
(pk 1 0 0x1f)
(br 152
(pk 5 15 0x6f89f497fedf3c4ff078e24dea84e5eea23412bfe5fadc1f06e83d3fb4d73bfa4319)
(br 180
(pk 3 3 0xaf87363b)
(pk 9 30 0xf36a4214ab32f1c0d79ebc573f27a263c4891e53dc7307cc9bbdef3c127fc5d5d4ea319e18ae2257a9d412783e33d59fcfa049ded5b9fe3d3bdf748ef939d87150a277f74c1891f8c1d51def89dd0f58d7715a3dd2cd777ac57d54135e8be223f2d21b7fcf0682cfdd17f58fde68d5ab17835a5b45571c7d6abbd135b8fc5f6f96ef696eb2bcfa3317cec1a4352e36c45be2321a24f1d6f75e43b159335e9aa1f631ffd2189df68b8f79c4854644bcffc27a4acc46225a35e30fa8204bc75190c0fbc9a7bc6c6d7fdf5be1ea48d9f7dd44f598ced7a0db8fe79ac5513eeee6cc679a9dee87c665a231de1f1b7ab2cd3b855da46b417db8ed506cd1defa13eb3cbfe1b7bb862e3e67ffbd86232188a82d5eb6127fe931784e6a7dd539acedadaf7ee503e3b4b06df304aefffa25e46612ca15c72102ffcd3b4db0dd025c6bdfa6d5a3f218fffdca493cf6b7dde7faf7a884ff657fd6eb55596d25a82f3c44874e46a04ffe6f93c4754d38db70c69d46add24e851f8f56ecff2e2f3faead311b7c4e0cee26cc71449d0af36b6a8fdbe19d3849de2ac9a7953eaaf40ada7d6cd41085f3354882487eeab85bedc6d31e9fe539d83cd9baa8dbe891999d7))))))))
(br 108
(br 91
(pk 5 20 0x30e2e296986651373ba808ddaeef0191c96793f8ec5f7ba43)
(br 123
(pk 4 6 0x3eb2effb5c9647ad45)
(br 152
(pk 5 15 0x6e787786a0a2809fe2d2a32f74cf6bee21543bd71bcbe43)
(br 121
(pk 9 30 0xaf1e2d1238cb87c2931d55ad47f9971ff86a0888d2e1bb2386a0c9115ff1105a0b0c12baa9c537bafaffc91deff9bb2f30da149e99cef30e288cef05ac80a2900b86b40d8cbedc914c921f7bba64909f8d1533b4c73dafb6c3695693b117e9149679688de238602d20d465eb23723c4876477bb55ab8cbc4c72e63370a5ab564ad98edf7a2d55d7a3761a853e8fb1265db66f0101c531d2a1b7b942af52ab5ed583bfa790101fba938587e8e18dee67f0dff4121aa5d4d1218a1e450219825a95762321017fca69388a17de4f3bc6cb445b695193cb5e65c3bc3dd79970f8525d7f4795c5e3b133c953bfe5a02899ff8c2b2d13c5bcdc32e92ef69b55f49e1e8de065a89c5c64ffba89193338b4bad3020f7dd0286c9ed788968c808586a1bf1bec532d278c9fe0b0efaabc7d6ac527ae29549caf1bfec6fd32d634aae267f88f0f598c06a2b61f354af5bf591dee539eef527815ff0dfd2f40febef359ffab014dca0e1c94059fff4fe2be1b9)
(pk 8 27 0xd1c60e89606a67de0523a356daa60ee36bb2e634f4fa9c5f00697614b0aa71e93ddeea23d7ee9ac96a7c3519e464056994e31d39e48e7242094533b31a5b0cd3ee9a7ae4fb66ebaa028ed3c69d3f31d75476898be0534e37ba4f4d4fe0b8a1ef7fd186c7aa37fbbee1bfdd432e2693b5a1eee317d532183af76f33392db665d46476187bf49e792d691b197023e80b5c8e32767217de4fe44a6b938ccb339212b91cf2c30aaf3ef7b93c87ff)))))
(br 123
(pk 5 22 0x18d1525f69baeb7586f34f82cff47b4c46ca07da911c5b4bdd4635f2fd7babf)
(br 119
(br 105
(pk 7 25 0x7bb3c876b4d11c7d7094ef6b496f46dd70317bdf166bbc42fea82f888766e59a7cfe93ac96431b239c994d1396b0291d2917f541a9aa4051a88c369f6d7fbb2165e3bbfe88b2520bf4860ba73e8bbabce1b8cfdc6b921b6bb28059ffad5c3)
(br 163
(pk 6 19 0xcce764d0f91392cba8cff26f58b0def4d3754705925c30df29a5e49bce2f876ebee90cfe9f)
(br 98
(pk 4 7 0x2fd16930d9a6ddceea8f)
(br 102
(pk 9 29 0xef6aa356d44bc83c66f2d502bec7a89078cc069295e7883eef4da4e2ccbbab4af41205357602d73c4edb6d6a995b5243b8b7ba9a80e93697c13afcdb5900cbfd73283db4d15bb6ccb9243e5e6bf5d7154e111ac4e0349a3da20d4acf781ab4d36db3fd274b1a893bef43b2d49b5689b4a3d157a5d0279e344ed269b8b0d1d60d4f27fea8bd037eec5a9db55eeb1ac14d52645c4cd5797dbc44a768ecbe6b35a496a761f4d809a48c0fd3a4cd7aacb85f6dc3c603eaab5daf2b82ff2fac13e19de1a9828b2f353eee314dd484f2155f6cb341972ea260278dc486d3366d553e33ca2d35868e3c987de54c3ea34b1e582028b2bb91a60517e273c1d39b33540a09453197ef69e93bc350da3c0f6dfa9c666cda455e50154281d397d30cf297e69d5da3fdde5747f51abad2633634902a2cd713779d50a3cd53d449ad9724c0a766abfd12b2c5116a7699222f5f554946ac96b3b6ac3bf429254ed545b6ade557530513d3938cbb47a8b7788c1f3566bcf02987a64dc4ce5d4e8f07d94edcfd)
(pk 7 24 0x6f0c5394e7d121a6a1fd63bbd2139ad7e53d64d7899ae6665c168d5f66bf7ed01fd2d7c69de3353a24464c44eb1b00ffdf78cd1c03bd014b7aec763356526c69d1352691d87da668add973fcfdd91e2c6dd706a45e971dd1e0b3a2f215fbdad1305a3cf29aadf0f18f395ce07c0f8ff3bd6c37391d5325c5)))))
(pk 9 42 0x6b9981195557aa7029feef5883e9a471122c10bae89a3d624f07d4672224b1b15d96e97c16aac5e76512383e05bc45fcdd3ce3d353f813ef1af299aef178a65783e7971c463d0d82ca2d7f98dd1e47077775ab0ed2ce7259e45e45b5dab4f920107605428cf6c29cfbece4925d1d89e16706429fca71dae4f17a7ddfacdb13fbff06c3c860494e3cda4ed69a3b49efff835026aace5f481db72dedd2abf64d954ef7f0cc4e0741fd60b7f55ad5b9372a9de27499128ed169b9e26d7f82bed29824d983d2946a9279198debafcef2344d1e6bd32392f186b33da7fb9e2869d7facad78882c861b6b2cc5e8f3973ea8ef3ef8e27eba268926aa14e4fff4ff1624bfbb4d0a012acef6d4f8bbaa22473fc1e4bd26beb6990c6e8bd5ee9f48b11b6fc360faf4535d028294b3fc1e8aaed8c86f77dc637d506e2fb198cb566d8b3cfd64713c8edf8a376abdd39c30081997))))))
(br 82
(br 149
(br 110
(pk 9 32 0x18eed59875b9a52e939cd176579e89a2227f519c877e322e856fc9515b5905e6d5238086deebdd9de73655b8579cc6cf562f6bff5467d4f0fbafa77179ccd26cdab8ef30f6abe0834fb9ce6b04af3f85571e4821255df56ec6a8c46fe8b5f49d367325234c14947f267fd71d8734579be7125572bcfe939af9660f179ca2edcec377a4d8334b749f6a8506eeb846ed824f1b46faffd779c9ae44af3ff2e27fe94416ca7f04fa417639825f4d93fb534db8c63d390cfb864569ea3067da959ed721b6d4ed3de1c524fbde4f04b0c49aac6a775222cf1b021af172b4aa6894d53b52dbf4790d3e7f6377ad1b6cf24fa977b5f116acae234f807a99d622eaceab713beaea60d359915c6c05ee6af0cb7d6d462bd3ceb84d7dab9a3e87a2ec6ed4e055c36cc478e6088b91d758242ab8ef3d8dee2353444983f75b0b68e202c35cdee3760906b5b6ad3bc9c6414eee5f9fbf)
(br 108
(br 123
(pk 5 12 0x2774e0b0c669f04eb637b82fea7c6ee70a4feb57ba4de784b4d6370a58d4b9ef349ed)
(pk 9 31 0x575d77817aa0ea3f5bbd6e8251bbd2779e8dc579f00829fc5e6ba734ad1af088d1cd267f77ed0e7b6b7bef1877c96d60969e2d7e34730ae99c904984e2b74c747a7c335a148bcfe6f0e7acfda0e9475a248f1405385aa2f538ddaedad5e3c30c3d783be630fea2da1ef7b7cb451fb10a63aec7f9986636048100ab90b0f59dedb2d6f9cbec8516262c2d8ad54f36c6e5a6a41f118cde6399cbec862d864f155cea324a6d6f36df68f378dc5fac92e1bbcdafe4d4fe6fd535d393bbe125fdcbb1ac3ac16932854cf4e8bcdedadf6194bc5fd34b5586d2e6b896f91d67b5c8b9373f5045df24ba021b1ea3c5e5a39e0ea7cf066670581412942b7db5822741223b3cfe0940afb7782d12a72770d2507758eaef8ab98086cd78716a373991167311942852c1519a2c24f29f1fb893f479fac6f6d1cf77813169d5d4994b8b7eef227d47c6720a2bbf4113d289af232bbef3ea3e33992724ae9c96a7c4709aa93ae0791fa912ea5d23810471a4e5d31eb9ca8cc8b593ce2bb492575153e32361471a4fee08d9293a7c5eb56b6630fb9dee72d6293b))
(br 158
(pk 4 8 0xddba889f7058d6e2f30eb49)
(br 113
(pk 8 38 0x1753e5a9363537ee5d2a2f9da350edcbb1a38a352d0fbcc0f233191650778f6cdaad9b7051e24a9a1eaad245f57154c48375d219b568be0d6511b075c8946a434235ff46c0d8520f53b2b058fea386e576da3d9a248f8cc8b517fd0203cefdc03f9749057317fd6088a6dc72bb5aab655380c124319a327cd534cf8c808bdf40f3d499d81e572256c94c79f5fe1117d398d5a01094d6efe26b3c5f025ca1ba9f681ed35581e7f16016b83c87ce1f4ec23248e1e020d5ab10be8533595829b5576229fe8d5324d6cbe1b0121bde6a249d817ce676920b5f4a546fa34df877627fb6aab0ecbc3b9280c86a72d35f9d9582d5a6c13cd4646a9d9bdab71c1256d957bb53b9c85461b4d916ccd6fa8f11c0ef93708760dfeb0aeb565891346e5608fc86e4b3)
(pk 9 38 0x1c7185c9b8cc1aa9b521f5eec9ed77d953e71fe2ce38104aaacb321018a166a47197786fb473079b64a2f9a8a29def84ceed56939927ce376b730cf9ee643955645ea93fd7391a3e9bdaa3c05b45e767383ed49e2a36972794b95e6cdb69571c468248e32d701450bf26ae1b86f49cd8b4d5bedab14491c65aec177ad167bf82d2526034d4735aa7d253f0ed866c4499223468bc6bedcff44f2e224b9f245783db67106a7d8f049167cb4dcd5598db4504a546e4777fb3d5586e22c169f6d6f8a424f556d7179d8c2ff3522c08c8ff59ac032f6082d3ec2b3c2908d8aab2cc7bbfe91f5acdcb307aab0a413b4c2ae9a983ae3f9f8c8d90c9f0fbb0f8dc8e76c1611bf1a179cc7faac39c982f079b81f160e82d3e32aac8dae359ff48bd825121ea8a70f6b68971c734a48eeaadaefbfa6ad89866a077b66e0321a9d356cc3668b1cdaec158a6ab45e379bed0cd83530ba1e37c583a4728be88daed549571fe3)))))
(br 119
(br 108
(pk 9 24 0x1cb91a39b0dad9a49abaa7cf44b7f82376221111aeb2535517241b07d16635d22ca35aa42a323a25ee80a540cbbb3ec954283aa574dcda29033f0c2a8dde6231130cbfab3e8477d920572f33e5cf57053ce44dcb95d2e78035d79efe60b4a553b8ae5d9285f2e9cc07e2e678033d750db6dae9abe20b02a7d3b24d2231224e5d7d0f9e4049297d905ab38311a27dd09ace8e78cf207cf40fad757d3183e6e1783fb527bc6bccf0bbde235271aa663f75f6af182220953f8c16036bdd5532d7dbbde20bf6c7a63ef7da29a24ef87ac44eb225b7e9a9b8eb5ddb5b08dad5d5d85ffad79af5cdadbd1125e8e908bc8d522fa4fbd6a017795d91c94e5c5d924ee95497fa38c334ea970d53a45fe7115f759259f05bab694bbbfdd3e9af5433cf202233fb4855daeb91602e4e3149de19e6d8afc61bb0dd97c1dd7759cb9d46f7939aa6bd352d77e30486d46aec1ef75e60295449cb91473b)
(br 115
(pk 6 25 0x630a45f14c4436d73a06f5a1bcc84e0c6344683f3a42f39a04e48062409c4a518198e9c39fb85fea7b80f397e6b6d17c292fc33dce9ac536fba76c3)
(br 120
(pk 6 20 0x1d9ebde556ac448e0d0cfa7453fcb4dd940f199668921a9fbd559abd416538a4a79aadd3ee7)
(br 99
(pk 5 23 0x3e29683a7fb2eb117ba19e2353a4c040634fdda45d722fdc52f866e3b4f90d35)
(br 92
(pk 7 26 0x9d77f2ed72f908cdafb9c2f814985fda433eb4b9d4633cf2f72bd25530299d8a7f3b3490d86063bc296dd6db393c83afac31b1a8dfa8a2304abb7b83c440436890190d868ec16ab2bdd)
(br 158
(pk 5 14 0x6b6caa701fbaef63c1d59df8bf6e4da3d6e2723a2c5e3bc13dfb5e39bdd2260cd)
(br 152
(pk 4 12 0x17d3fd267f6d3b6553b05aa9243)
(br 163
(pk 5 17 0x11fd2bb0f49d3412b28bcdd3e1b24f8c4e8cf792a944c16432d)
(br 102
(pk 9 25 0x9f1a2a6cca933ff79fd26094b46ee2c44ba053fcec7f5be90cf5c033f9fe791ec7833dac0a7944d6e894ff35e504e8e608ef495db58be5a6cc533fc8eb7acce8f286227ac774e3c87a09c6c767f80c8622714f3a473d36564175917252653eb91d83aa44b46175af4db57ad82fb22fbe683b3feb5654e1ff5b054fa5ae0401d65aa0ea9d533ca8cd3de4706a2c09af663693da2bb9711301bed15169549ed09c9334ed65154a3a551304a2d4fdfdfa4a9a6bd27a344688ec60a36b31623b72f0668954c7f2df2c5b5cf219b555da8c4694a24d48147b18d912862b3a9a7d647f7403b6fb512f3d24663f89d6a512a9478b889d1205074468f6d3c8bcf4a77f92e7e52dd2457db66cebbc9249efd6e0d6bd3713012ceb55e7c985ac9478bcb8f2e572bc67af04a71784e1b078376a60ea9264c678ba4dd796946a8a0f3a277f7336692a6cae4981b2719e5b8aa4939925df9d146a9389eafe8f226f05267ffa2268b9)
(pk 8 33 0x6b0af85f49e7cd76a210134bc4e649eb88e33c9f2f9d019ae44167dda77a1877e44ad129a6caab74901019df9a26b34fd4586db404e7b5c3c955b3274ccefe9c22c8b8fb9eb773ab5494995ed7a7735ea5c22ae9a44fd13bed16f2e494b574e5f1b71036aed3e8d512020cf8b27feb5e6ce74ba7da77429f4ba23576da02431177a3e305aef22e5f1a6b1ad4a8c8f2a4e9f48689458088c73538d5221cee95aa4f198e4bc8d2c691c33d2a93119d21d4c09424ebd77d03e33c0fdb79812732124999f4e2634754cc604c7133a2fc56a9fced1360bdd))))))))))
(br 159
(br 120
(pk 5 17 0xcfd57d654db586d3e3f6322c3c271bbdd3a8ad55bbdf1)
(br 96
(pk 7 25 0xc2f53e8ab238cbbc0414e31d75b9cebf62c8b8900f49aafaeb1edf08ed173a84c5e49cfadcd5f8968dc079f466270b9274953efcfb35478f4165a7fa2513af667d177c4296aa7f59161b72f55e33e9275eb8a9fd471f6498fbdaeda6bed3acd7ee2b13982ec69f01b488c48d209feb596fe49b87b85ce2f399d)
(br 115
(pk 3 3 0x4eb5417c203)
(br 103
(pk 5 13 0x1bf6f855327807682b2f588525653e8f556feea6be34d40617)
(br 110
(pk 6 19 0x19e7f1a46f58f49fc67b3f536b609954bcf1c4e0d13f427179977cc324acb29f83dc20f23bcf6b9e896fbeae2697073a495245c7f278e2474480985c1f536993bfef)
(br 66
(pk 4 8 0x2293ef15cbc3dd51cf1fab251)
(br 26
(pk 7 26 0x61161f783e2ba77eb5ee3806733afbae7927f8144ef78e64f01277eb05aa2fbddd6b75cc7eca6b96a2e19e069a94b974446d26b7516d57d5bbab0deeb99c9d64ae7c20bef9df95f68262f)
(pk 9 30 0x1139d75393f8528f490b37f24ce9ca3c3744c060b0a74829da8932fba6b512cfb9b7e5cf49a6aaac3576bf8091d12c319bbd1e9dc2d6ccce4f59ef74fe32b50a41d05b6cd5267fb04c235e11b73a25866bf74a145f05ae64f24ea91db40cd73e77e37ba4f02b0beb556e925da2feb3dd50a29b9d866b9f49a262c27f093dee917659efed580bb72e37689c5eb6d1fd42ae6c349b54ddbe1b62f587a7fd56f9169283a0fa260b6150a6b706e70a586d77b8cbbd26470144f517274ae93099ac06daca657f3f06e0b55651028fc8eec12b8a6daebac379f1feb2c301a6a8f73b7edc398b192be8f1ccf9fed70ca9fc15bacf2cf14e973e114c1630db8ca4c1e8bda3ff527427ef2777c139fc0c697f3f35a8aabefc6d145fc6bf7587d5126d750324ed8a20375d73ac98a23630e4b3a4eb6b0f79858651c124bbe2e2ef7e4e9f9dfe504ee21fdd4a2b7efd860b2ccb79d01a6ae7b10b78b17da5de33630dce79fec372ec682f5997eb7c9ef75714d40b512f))))))))
(br 158
(pk 4 7 0xfa9ae76b35bcbdd2d19)
(br 194
(pk 6 30 0xd384164f49536ea045e8f7c5ee8df5a4db67f28a3c66091e719ac67ae24f753fc162b4f80d4ee74d4ea8f499fc8e7f9d836c71673afc8b1721a8dded5)
(pk 9 33 0xff05f69c7702e6b7d1221d70ad5d8679f7adf1d530977285dd61e30c9588de2cc2d7effa430ca2b1dfd17759290bffaca16932be7d4f36919c91633c8915e130bfc45fd1730eb812d175160cf69631617023e276dbaa89987bc87ce0b8185f9b7e29f2de2c6e098ff95b62b8076b6d9045f3954c5647a8fd1743e4335fbc8b4701b54f3ee83fb5d37e0d58ae2571ba6c12423999e5057f4e38cf4d4e5b62f1f8ec2bb0db96954ac433c6ed269a8ecba8bda511fc0cd603f8a3c2e3635c660eac477b47e2fa25ad974bf01a2df1c606e2bfa215c76fb6a6a1cc234cced9043b15415e31127632df6d1c43b1b36a48ac5e6b84a6a1db2aeb20eb05633c1ddb856f3328da4c33d682b7203ced85b53501a2d71e70a42f3a00df10ba75b4cadb2cc6db4270593d120915b1a5535f24ff28be2a70185dd75a6cfb35352fc082b0f9af2080385f121b1b553a9ab1a175d30f785feb97537cf823efe8e6d75764f078d795162d5f833d36745b353eed8365f825254e03d732a8b68556313a3fb6c6e14eb257c2ebadeec6855b77ba0444b6814e8eb129fd66bc62b01aebf7e26b173587c8647a4d3fdfab))))))
(br 115
(pk 2 1 0x1f7e81)
(br 90
(pk 7 31 0x3d44c7ad57d92e672bf14a9d18ff8f23f7cfa04fa162e9b88bb1b8520d48f161b3eec66c30cf77cf9177a4fb6e3eb2fb489e0873f586efa70524ee320fb69e2c6d72cc6642df60b5ec377cd73bff3a032893dee9e4b486ea7f)
(br 120
(pk 6 25 0x35cfa3b14b5e8b2dca1d90a19f54aad5af40944ff9b9b63b19e7bfd90c5def5a8055c1ec62213f0bbd558de2a4ac3)
(br 103
(pk 6 26 0x6c8b72424719635b83d9703eba4b24fa99629fe4eab8cbeb9fc139f997fe6519e3fa2f7cb73b371fde48663ef6d)
(br 92
(pk 7 33 0x4ce272b619eb3ce0f2a4d254572e5145dadd3c93e131e8ce130c4df68f182cb83dbe1b193cf787d126f0567a26d5c2b7413079e76925ea7f03772937db5c2ab0dce038668362932c9125c27e0321a9cc27f77a4bff)
(br 102
(pk 9 32 0xc34d81b4d83ecb89bca32fcbb523dfa79019f474867916ad9ffda174afa628c619fa5ae519d910fa97955d91d714d3c83e03028edb433cc772ee4c69e499c447386036d6bb440872b2e619974d5652c5f6d1ec5a25097f4b765c45b58cf3a4b8c4c06e5c33dae1a88f652eaf442ab23d6ba265468cbdecf49e433c470407fdef9d1dfb04d7ab889dfbf866459970dd6891dff06f4a5bdd06c08462ec65ee20cbb968cd355e49fdb3ee0cd896221fca5c62677e9fb70888d3fae8bb7a5a8cf0892f5df67d44cefdc80a4dcb8adb44fe92f504e65cf2027613f94ff1d825af88b2fde3bd97c632e779afea65f49fd3632eef35e976ef0abf46409e1936fe75688ae8ee4722bf577bdd4bb6d8ca4a667685013efceb82155aec6c77183360f88eee4d13facf6d8d395ae19ee5dd4d13f9d6cf2b67bb49464cce3d6cceaa8d3be5219b71dc5c232e0954623079e41ab5d1344a733bfed394ff01baacf013cccba280c1eeaef935651ea2651c867b6f0addb5ff0db5df622f758c079ff2a3c06df7ba515bc53f)
(pk 7 26 0xe708d01f4d8db5db7957afb2be220105f383633dcb83767e1565269f0e3bfffef51c9db6a9d1afd6bc8e9af759ea9af4656e5d11752cdcecbb19a47565e2c365d19635b82cb38a8f03b65dad8c8a6599e4bb85d7bc863c916cbb6d8d15ee87384d749f5fa8fd5))))))))))
(br 100
(br 184
(br 157
(pk 8 28 0x18dae3f2cf8ebbd6a3c9ea321bdd3958945fcd63f234a525c5a1f23ddff47c53a5e2dd7ca72e6cd72417eb406fe9f46a72ca375895df14e94a4b9ee91ba60dc0642729d23bdc96436b96a4b7a0c50409d85b9b53a7e6fb998e09b9617c965144ddae79a5eb8a07e96f723968c8b40b28076bf9bc86b12ba746ed765c23b5ddff5463f0298785fdd0d314b55cfcf7584857fdb4f754429a5a5429b1c177fd62bbebdd8d43fb5d296f44b0e339665c2edadb216bc96648b62258fb25bfe20efe91c67dd5e23a0aca7b87cf2a31e4a50feb9af411cbd7fa496ba557d026dfa291a69fc434c61713a171ab9fde66da88bdb5f5bc9362ff8f7cabf229475cc7842ff89ae9ba1493ba65a037c5773fb691762048b6f9f9c8cf)
(br 151
(pk 7 27 0x933edf151e3b6fb0a9c5c132893d3643d601b71bbab29cbdcc2496f4d4d53642bd22dd1279c8defe3d28b7da4d3b41db6f0db82fcb26e5fa0efc66e9f22ed369c1fd396f65757b93cbc618a033f1a68b84fedb2cdf6d2e5a8d1e43779871afcc610eb392bed2ea4f630bf146fcd0b0415794b2403b7f54622ebbd3e87de6450321fc4f26d45d7)
(br 163
(pk 8 30 0x1164912e749ae57b62c642f307c462be96e58967279cd6da82e5ab8570fa7726cdd5e98f4bc5b28b1c2fe1cc4a89357e752dfb65c3f5e8cc6e89631d9866810667595354651118cf39c1a3752a6a7594057a3f2fc33e9c7f06a6b8ee32b11b83e5fb18678cd3c9d797fc9df890c6a66be29f4a41f19b9cfeff8177fc6782c17ea4673a95259970cd5e51c64d7c5ff118dc2302338922c1b7a436f238b74cb9bbfeb127aeec22f2fc2ea535f7f0cf7c4237a14960f27dbcfee59d0a5fb0ab211ffca228fc457a789e0fe79a010bd5f5dc9ea572dff0b9afbf9980403857a57867b9632e46bba5272e2c022ea70792df17d9f84d2f027c43d3e948b67f615eb5e28e6bc9c92c5f0b9ffe593cc2cb85fd)
(br 170
(pk 5 19 0x3fcc8b693f2fd3bf72944f34f0b82d840ba9adbc4335ae6537a6f39143e4363)
(br 171
(pk 6 10 0x6d8a3ad66b73e34d0890bf8fd31eb8c6de0d171f7349b7379bfe52b6bcd7a1b846be6af41a10bae639244f9ce81)
(br 169
(pk 9 26 0x8dadf41e45e3652fc8ec522dbc65fccd6ffc49940d621974f2749d7c4b4138d1d22e54b347becdb94e5ef8b53a6f89352893bd6476c4c601b7a9484dc638eed97a8a45954cb85c26e5b4bbaa9c7eff90bcc2efb89396348b273f97e6f25fd2dc8baf083fbe27ff4d2cb85c76c636df6de2dd4a5e595cdfcf73033d7af97335cab2e115ff582623517b536a55c594d7d7e3b31b78b55df135ce893dcfe8df4c2dd6c6e7d73aa2c97665cd779ed197425eb1dc9d3b05df16a4768b04d86eed7fd1973736c22e95d9ae7ce3b5c48cfa1e03058d7bccfdf13ebb31b82e3a7d474e41642f8a7995f15383cdeda79ce8417c1ae6db1b90ae2d78cd7a532f4faf319119f8cc52fd7660b01c5046b9da905b688c533cd0abb5d7127937f2ac9c342988dae1a6053b9d6972c06ea27627e25f8939da53ff3f93afbb4db85afa93efd8ffa3b8fdae5fa749e840822303e3a8d494ebbed164fdb59912119d0a0f2274bb5c89235b49ff5c9f4037dea476c826d7fd3a3746a65d8453a09f6e58f5e1fdbc6f4a406954164f6114edce5d594c6cb8cbc488d1468972cc856cd)
(pk 6 20 0x5cc673a0f03c3ed7a294735df8c1a7f65ce5f602c65e74d70392da1bdcc5f218b9738e96e7e29628dd4ebf2c48b3f59886171ff2c1b9979d4263f8817ff75)))))))
(br 196
(br 170
(pk 8 27 0x57d243dbcaa41629c583c17165af8bfe8d4a24d6f17c9a0693918ee86e1a49dd986f5546a5117c06d67645df22ca384d337ed36eee044eed696011fa9dd53e2b0cc1e1f219f70d7111b9c533c5bd7aa347416d6790cfec06ff92c86faef0adb4777191c8aef1db283e7d5183e3b652fd8562f135653049e4490f9e43c1bc525f821e2de0f1cf724b0dd1456470dc53aec619d6d259f866046cef3bfcdce8eaaac304db4da2f011db6d4ede512fc1df792e3f228ad2703c7e9677e34d617dbaeb836d77507966b516da62f0bb1b08fcbf05e2dde0fa7a2ddf25f668d4775f6db119d12d73bdc169ac304c45ceb5c460b4d618265afb60b9c76f88192c498a8e8e90d4effb693c4746724099)
(br 90
(pk 9 27 0x19767717d77288415bfdf70ba49e2e5b580cb5b4b99e2fb3fc16da22eb5289722deb1a420f91c5d2ac33dd9a5a0d16dc96834460f90b6df6b74a525cb1e8cc2ecba3b16319979d07c1a2f8fd1d397b934e51d77a25b6a3199e24188d271fe1b9664da9e6d63474653bf13eb6bc8d6faef738cdf69f05b7997eaff9375c6d0cce9f1c7acc63f8b68d2ab4a25cda32ea2f8278b72cd76f7237b588d2ad707faf962e4eb59af5d35f1091cbfa6ff745a8a2775212e5a4e6f589166e4f3c9afebdd12f6e73868c109c65e46f32ff460fd170ceee7d3f3e29e63d675df1f1dbcb2e6e5a69d865c5cc19d35fd716379afebf748a19e7588be8b2c569971bdbde853a754af38901bdd3ec5b3b8bee388eaa0d923836d6b95f3df196a7516b11b8fffe042275f01b20b1a54b7f77593a7e65c951711a3dd5b811a9641e5809ae73afbdd8ce5f1c2343e2dc532ade5b9fd54450ff5f69b20eb51b1b0d623b4907fe2390d1b)
(br 82
(pk 8 34 0x1903dee83ef89bc833dd3f6b9d14a75f06daff4849e6be0f93c5d866185ccbc9e49b9eceed2b3229eeb78cbe20af6f2c8b45ea19951bccbfdeb0cc5dabc95f73c9cb72023971dab376059b99386f3852255ab72ef7d90b6b5c209e2790788c8bf74230247474d7c60ca77dc3f343972d46ef34435176796327b5f4d58d0012d9bb49aee3b77a949ddf4bf20daf9e4379dee8529272e554b8fb3446f320ddea327a548e30b94a9f7cc83118410123fb80335e473ae01920145fba6be371c368a0f92e26b0d464188c1f77966658cf2788dc9ade44b183fae47457ba1bb7)
(pk 9 29 0x197357f4ffa75f12fd85168973b8e72f48fc938dd123f5dd41c1020125ce772cc80476389068e83c65e421c96dcd7c330d157a3b34c481ff41b791938e25d7a0f47546fb294c94c8d49efac28abd7deb8830db94b0093c2745617f5207e89e6679fb67baa6e4f11ee961e472e2b993df718763f6d633c83c65c413232fae016345fba3de7406c643196b9bdee9b8d4fd19bec9ef74654163939a96301a7c12d75c5a5b6fb2a6e63a5298c560f11a3afa42796bf3cd13afa1b6a52d8c83519bc66b8bdd6bb8eaf6b22c36ca65d4a45b50f238762e598dff41a91748f3dbd142b32fcb1976ba2e18cbf5d6897d94bbdc6a4a60f9a62883891f80f8d997c614cdecb8645f50dfdc65dad87af0cbfbc9c7bb57276b0d8acf730f7fda59ae456bebe38c33bc140ad3e290a2477477a0fe8379465c675219a08364ff31f46c65413b3dd1da335f3bda54e2e11f9ba90a3a79d730fed2c662341f0d072c3eded7b0d4ed259be2423f2fd8759af5c2bf740db288575618e0c56fbd63b29712e8ea4ef7aa8d7fbb1be9447edb7d9a96f2cc321e331bfdd4766912f326ea5f67dfb90b5edb13e2ad442966336baaa046bb0ccf3c9))))
(br 202
(br 157
(pk 7 18 0x3dcd9e1b5e2587bcca9eb13efc52cef6f07c6bd2c0833d66d7d410fee2173bcbd2a791364b04c490c09c12f7199b1d90ca60f994679ee833eebe17bbcf219fae3f01fd5b093d148332e5c467e9b9)
(pk 9 28 0x1cb23a0fd4bf675270828927f1c081564ead534b6dbbcd6f0cb313a3fe76be93a4a3a5affa2dde5e431bb4c167c7b892da5d556090b56c31bb5b19e9d4d8568ebe2ea34f9b69c4121b9db6c093623576d7f0837d5ebcb3097f584cba7c13124189dfa516d32f149def21b91f4ddbc4db0fd6501bfedb47433c029e5fa756e926f20c968ac3d730e8c374715d97ae5f3adcb14b4482c1e5c5665ebb30241a490c33d86f206ecbb96b87c016bdcadc4b9d154ca20f7db5611bcd6e4f12e41a4b0c971d00eb8051dc707e68e702c39509a4dc165dc82fcb30cf88c5ed89901f73ab10615d382f9dca4d192fc3cc325463b38e96ff91cbd03f15a745e2d86ef4d970bb96f8bfee56e921fa25a94b23fd05f94678138c149e75849e7d5134cfc2ecb8678cba5b97fc7639e5add2446a33721805e434c3e0792dabfa19e0937497390dbc0ad2c64f2bd0cf0a6799b8606ec33e4ed7d7172c419fa255369728be28d5ca48dfb619c32f52c8b022323c5f7))
(pk 8 30 0x796b890bcdcbf23a7e6f5bb68cd8c79d7616ac0986130828927b6cf664eed60f0c309a259707f38ccd771eddf6eaff8fc04c6f2f89bc20bfe79611da352883c0a8dab798cc460125dc727906e76361c76689f7a3ca580bf7e3f741454734de42ca230165c648e3307bdd3cbfe4b08d4aa70674d064351864cdff215e84101e7f72743e1554ea25863f7fd3e4185df11d86fe5fbbac9d65dee5e360decbb56170cebf2c1eea41a4cad83ecabd7392d5e58b18ad82a96f6979e6d09d6b41b72df5380c722e0437adff8b4bfe598ccbfda3c72c3de1bd1637946bc0beef4891734f4dc7ce4d1e6f5460f1976f2590d3ea77ffdc1b6bbbfdd7f))))
(br 94
(br 184
(br 115
(pk 8 29 0xa3f66888a68d41f378154603ff8fc01ffe300a79f77c4b9f69a9c42d4936c4e5e6653f1114c1b89a8c1fda3eb793f54da863694ee7e88b558cc61f6d90cf3ee87ef75e643bd1b75b1a4f529b4883e47496a8938048ebc68e92c7df74062992d5eb144c502d4a4f0ed1dacaf07d7a92b14f9ae280c967979a8c86d5ea35813208c75aa4fe72e6ff817fdff810c717fd05a2629af7a9a9f7436259fb190fdc38efb4f2ea175c5f668d5ce441ea74d2cc6d21f757ab1fa92d783e8951a3a437b823eeea8051c9b8cd4abc3f3367)
(br 108
(pk 8 27 0x3fe01889b7c5eb4fb4e3076dfaa65ce4962ba24053f9e758638b698e835ff8b6df0462d970223b583c8546df57807e8ff80c5bab7d3e8d53cd506cf2fa4f69c7ae0dbe97cd50d1af1ea3f7eb32e36d2de9a92c1abd6b83aeab393cf2df4fbe8dfaa6e08ddf3f9bf4a1fc0ffd467fd3c7a9f3f22c8b7fa73bd0c49c8b3540dfd2ac603ac1a7922ecedf3569cb3a18fb63d659a24857a1b27abc01b7a9f5db6036cee417c58ab213927b7dd5aea72bc1afab3f7804ffdd11ff65af74e476d30ec0acebd01acb97b9c8606bc86ffa8fee475670b78cfeef01b7cf20d17c6e436b99)
(br 119
(pk 9 37 0x7583f828a65d6e44ce883cff277d4813c4168a3307d6af45b6773c5b5c18cbd5f5b5ccb82fbc9645bc8be005c1d6069aa0bb3fce5673cfba4d1ae3a0f204dd129a8cdeeb0abb8da8d357a45ceb392d4e0bca23c0d289ac7ad134d52484e4f2d72399747497aa53ae7f422c67a18e52456752af5ce4b32efad20d78297a2e313beb8ccf2236522767358db9df494fba04609b98cb7699bb9cbd4f733186c3e2da6a45633b06da754a3b45c41fadf5aa9a94a2437d753a3a44d9c8489bd25966af0069c4d96ccbbbd97682c360dabcd3aaa506e49663d5fa7ca759dc705a7dce8eaeea53ddda65c96864d459f4cba6a3a5c6ce45ca5de4aafa9bee83e4d4d91a07ef4dc1b06d24533cc7be9eeea82d3e2f3b26ddd4a1a2fdfcd659df45b022ce040cfbae0fa255386ebf259fdce7905a7c86d5ea4d22d5ebd1972f34f517c65e4aee59fdd0d82c86a5739fd3fee3c89a020bf47901d2c64d8b0bcb37d79c748eb18d836866abccb57a2349df6d2db73b8e9ac6b3a8f5c1db48159c5ad38de7a9df6ea01797dd6458ed4692067babddfff)
(pk 8 31 0x38cd7015b40cdbbca70f88d95be448e79e92cf1659806483c2346d7e6345c488b23a61676303b4f3c6da6a323a04644665f18cb94ce7720de9a2b2a8e2c8bef32bfe7a2d80c8b9277c7bf85ad2236b96f673fc0a278d8b77d254abf39519171e7e1b41e057e9abbc96b38cb4cff370fc3672d706fd35bfe35cd7c67916c744647729c7fa371e5457e02c79c83c09c727a10081bcdcf3477bfe65d34c92d8df5a55e32e1688d9c1e4f396980cff16c6e65dce0517a967759f3eda96d82cb17259d8d3544c16a53ca6ad73fb9f6ff9e5ee864d458f36735e9ebd475b5b6d6e711d50097bdd))))
(br 190
(br 98
(pk 8 28 0x2ab0bb7c17ef00e535cd26ed58917ee1ad6e328aa69aa37780c02cb86c5f79ede2dea5eacecbb5b1abb5eb9d7154d35f6db37a9d675a79018564295bf69635cbed3c9ce1e51021b40f3f515927ad5975e9e4dedb51fb85a09f74300718b8cb85ca20353aa7de7b9e4063f64f7d5177da8b288fce42e8f7bb4bbffe59da6ef9f319e5eee383dae8b6982ee47e5fa6b6c4595b7dd)
(br 82
(pk 8 28 0xd80b80d17ac6c84da17c319a9c8b1a61cd7d9f179f6733b91d160fb5b6bd1d0d15db568f3d4216344fc5d51e59e691da717c66932d1b967c6b988cf8d9d1fac666d7969474167bb4e08cdd8e2c9a4b8b39b86967d585bea028bb7836b3e340b9c6b0211b3b544643751e83ee754d46ef65c027bac36507dbc8e1b32fee35deeeb6974483df69a3e3aecef75782e9e7c58cc9ae7e2ce6eca8b556bb93d3573be2937b86d34ca8b4fb571abf)
(br 90
(pk 8 27 0xf743b6f77b5f19e402bb98d6a2f6eb218aff6ca0ab79720d0366e01e38e86b83faf19cd38053c6be3169106b2836e41f0931b2e2d639a2efeeb1b5b8ed7ac5f6a706a6e1873ee82e76a77da6af43937fbb860fd54fba804ecb2e0f8091cf2f77dc5a09756af380fb5833da42895cf9d7a1b1af3b6ba6814741b0d00fa9e4e7f7d94f96993658c17029f2d3f076a747408528f7d93c64f135eabdc8ef3b0fe26b8de420446e96af5aa27f38dc86ef1fb0defff)
(pk 8 27 0xbb5b644bbbdd4660db2e6ce1987ce32ebf11d1b368151bab0fe249df115b02ef1ea8d416adce0dfa144bbedadb784bd7a9df6db51a94a5d62d6d416ad5e01bd00be242897fc66938ab6511947ce3661f0ccc646f26df36ad9cc3226d50075b3bb391dde7c719f1d7ee83c59707f3bdcde8e92d67168165169b20464df262fcdc59fdc05ae01ad9caeb7692c195b8ca9f79b759b3cfcb86e866c9cef7259e5e6b3f2e8d4471e9f18e6c9bea86f1bc0ad56c10b7edf88e3813bda792cde689238ccb5b6ef6bcaed579e724f73967f747587ff19768278e8f8c75afe5c864f51bcc6dd92cfd59723f0c4fd573bbd4459c726365c0ad7fd3ecaf89f8058c00d9cddee796adc72b9cb6dbc7feecd))))
(br 90
(br 169
(pk 9 26 0xbbfba3f14db6231104e1e7d8929fecc8ea7eb35ffcd61bd70edb2cb83453cd15fd1132e8e969b5bc4d707ff369ee8acfc0b170888d373dd8b3e36216cf36b19ed538dc65c5d1d01ec8713ff12557cf5cf70682b8e91ddaf6b90b5ddd9ae7589798a6ff80cb4b336b7f3b917324f13ac6e3f7ba0d7bbb31af8ce28cbc74360d0935bdd118cda911e24c821225d26f76be31f104857b2d62c6aaf42951a9baf3505ce46a6a2c1bc7033f74aac49ee9103c8c05c644eb87605018fc8a2bfb32ee9bd92e69e5558c275815c9f8e0de904c64f05623ae63d67d6b5a85c5bd91b765f4cbd88dc5bed3f3e2067d08d633b8b06676212347e373b31101b1be25a0ad979a459f76b188bcdafeede88f6c844e0c568bacde354bfe17371b3adff1ba29fedf0ddba1fb2e6bea2c42e66745897aabfeb33aa4fc706c9)
(pk 9 34 0x377d9c90856f32182c9eef1fbe2e38df7a63125bc47032b22b00f29a5ced55aee3f05f64463d7c49e7d6a84dbfac36ff5fdd78a045edc51bd290317218dfb443ae37a294c237236cddb394aafdd60de2ed74490d951faddeb3328e0f68acaaf1c6c1dad5975ad35a2d963a3683e2da3a5a43492cdae363353bec9ebd7927d8ffe278dcde745b2b76da2406de55dfba7893dc8167afeeeb6cfd71d8c6f5a71fecd77affe181bbae75de46d7a1a0acbd1123a4b5f656a7f8f4b486199f8253ed7df130e9dff069e4c8ff9949d1d7c447fb341af64ae7c57d8b4d4fa9c2b6bbe2796abffd40dccc1a8b91df47aca37add95b26e361bd765567c6fd5046dcd660def8104b31bd7218fc7d1b6d90d94e0fe201d39b5ae436a8ac6f5a7d892284eb1afafa914e7ed1d1b46de4729e45b5cc835343c03dbdcfb82b1ff9baed5e705622f651476f76be096332bd3c41f17d3e053fcb9af423adafbeaaa2ed2ca7ba18e4fc0322b4c5a3a0f888b60d049b265c717d863b5890d946cf7328af54555cb5b79eeb42d391b44bec129f47486a7754d5eb1a3857786538acc83507c328e9f1c5947efbb597))
(br 82
(pk 8 31 0x6c56f886e29fb6dde6a69c060bb2e8b37abc229f6d278fcdcd7ea5a45020dc746f2d0adf132e3b01d7853f303e24866d1ba9dd42ef2012390d4ed2e4f6abe28908fbafad7c6252affb009f1c6791ba2c0a675bdc4b834fa3dd0dde48a4e8b6971b23b341b473eb5c55bb19046fd21a8c6515ad253dd79599277bbe619d78dfce0b87e3707fdf77219a24cb9aa7d159bdb5d54e37fba897d8d715c57c4a5c455e6b82b65c06ca436aa6a9329745888ddf13ca78347565ca23745becd1cfbe18d6cbbdd6fa7d15aa373546c1b8b06bddf15f8da21f8bcc1b3f219bcff0183a3709c0f8b2fc2910d6916f75aeef1711436af218cd3c1ec5019bc2a97e5aef599af4e6ff522cc8511b65c6f891bdf179d62393ccbfd80665df54efb458e835ee1f)
(br 74
(pk 9 31 0x7f654e5071826df0c8ad94078d864f10491c1e430f83515f71d02e3684d7a3a1590df11bbffe608c7408841aa0bccd787d8dd517e88b2289217dbc88b3cb4bbe2ea02ff8dd8c8a7913461976a8e2ffac5464443411d1472243c1b0f9aa9ec6a71fa3a6a7ebedd75c17066769d93fd3557a3c8f8b4722898b2888e3c0c0f99877f5128b91e531b3dd9f0dfedbe019971b99218867e0b8acd735f1d38cb1e538ac08fa2b5980a155e48b01379e57e2252c066f1901f88f88d88ed704a4f220d56a3ce5692cd4eef7d8fd103ff00f331405f17fcf3d758af5054665d1d1912c6dff63e3916fad4bec229eea42437783ed579b5e69f47c48d52b521046ebdda2bec8ba0abc87ee08a2daf1f46d5e9a65f74b0cc2bfb6d864369319b6f19f75c1bdf2a61b27f798eaa1faa60ebab0a031bbed95f137eb22dabee9ab14d76b77966f778f8626990145e7)
(pk 9 28 0x352082bd00a77ff118241ef702032d03cc81e44f77224d97c30671eb84bd50490c1622f301969f59716ed4fb0dbc6bbcd41fac3f744b016d04c86f307c4465eefc40cb2e2386ff91ce5ee9bea6046052ccbb4a25f5f64f0481ea9b98e8cbb183cf2fa51ef1b2f73928beb2e8ebe3ce0100d764713c86e7f76a86c47e393b8063a454a5efee91d5ebc8bd03ff1e70c158c80b52bddbed1453009d48de1bdd7a72966f8ff85606823723a4e7889dcfa8ee473c5be9661993ffa5c03b619d72e3ee95330f680cf1197211a258c3ca08cb5f9c72f301b0dcec6d507825ae9f8ecd0a0b66c696e3a28cc9bf5aeb8aaa477ba4d0f57b587665c0201c7ad46336ab5c3bda3cea80f59abff3653c3fdbc0633466d17d970ecffebb775c8e6c45ba47fcecb5af1d11764651d348dd1d1dad39139e7ef9ad8d5da8cc7aa724344fc4f88567e331b15310a3f198eb775b25fc59b403afce18dbc090d9402df6bf38decbb56f400a5bcc06fb6b83e3ae703d979a0db546e8b9f27cf3cf2f8a3c84cba8c66323f7fd3e36fbc300cc7148a05e66ae198735466199a2fdd233617))))))
(br 110
(pk 0 0 0x0)
(br 184
(br 151
(br 182
(pk 3 2 0x238daf67)
(br 157
(pk 7 26 0x32809b8dfb4861dea8da7fc645b6424f1bdc8f36f79194888da47adf2bdde43d7d31f9f7088b22948b60f9d1366db238ed4a9a96647bf95e89394fb7b7c19ea91c070e99aeee3f00fc41b1402bf)
(pk 9 40 0x66ffab6702e2c854643078bdde4f2386a90c7617199be377a35078345671abc5f025da9f7dbe22db29c9b47baa6e19e536dcccb67bcc1a0f6970d0ade76ef355ca953e8f31a1996c4795f98edf3683ddedf0680ce42635237999ba8db5f6104174e6511c91cfb806722e05ccd855e6d35eaa88afd72e684dbf1b39acf243d5b629f1b6a382e691a407acdc6dd7d85822e6bfa9996eeae37465d6e898c88351abdc37d9dc9082617b6a38fd125fb7df16dc531a7e9859c888d12acf04c8b94a26f30c5834e476ea652f6de98151e699bc0692cbf12ce2ed70208d7544d168f1982ceceafeef0de0b9462eb068a285b629dbd1c9f6d724f0138a1603cdedc4f6d02610dd1f17d453e13f1f7843bd545a2afcd53aed1cf395ba260b0157ff1115f1da4f058a3abe622cdf282fdfa634f6a25de2da267065990bdcff058fd777988e02598ba6a92a53f9785101a6edecab705fa9272f58e99662beee0b9f86ebf4d8d3c22f05a3d415de6a6af8e0fd)))
(br 82
(br 157
(br 149
(pk 7 20 0x3eb09bd12b108b5f3a113b3eeb83e41bbcaf27a8d142b9279483e4422b315f57885bd120bb5edbfa00b7bf9aa02faa3ac1f814507afc22d67f46a720f6b91cd70d6d5893c1f7790657ad057e29bb08bfd7326be3261b9a6a4f0baee578de77ee43)
(br 111
(pk 5 14 0x3e33daf556e5993e282e59cfbbd1d519e5f41adae6605fc760f9069f7795e19ebf)
(pk 9 36 0x3680df06df4d6dc57c744678bd593f9858d4a2a56d2dc6d735eac1ba4e7f52ea4f114dab1ccccf3d1c57ca21e1f14619fde9d6ad9493ed846d6ae898af4ad771c8e23a5c8b2d23a3594bccef89212cc6308b1a3eb1986e1e92d72cc851204d5f7219cb789d6f0073a4757074136d82c032755f3a20f44c53058be2c4d97e50378b2257d28376f5bed22f7c57e6a238a58bf34d529212cc1a04c6db6d6b8255bb487392099d8ca03ad6845abedefe0073adf1deb3fb6e7c274dcda2fadefaa008cf6f9fe0b4fb4b54d7931a8d7dea2898a32b5ab83edf067f787a866d5151835a4fe8d41cd5c098bd77023b6f90c33ca2d3aed2ef245b101f17944e55907606056d8b8be02f365224c73acadb238ea9079de032f119c9b98c2e8b17ebcb31178d95771d8f2041edb92de6b9f0f4769fd52b2d5d758b4a8dbf1d1b4065b14fc1bcddcb835710595d82b1029060fa6ad75a92aeea54946a516a8529f1d90d6e77c551afc1eb78da7936edc84b35191d637abc7943068bdbe3f58b297ff104759162e9e11c57790136d5e0f6f9b87319e891bcbc0f495131983a8f46abf58a7da47ef8fd)))
(br 163
(pk 9 27 0x679344d65c1a10b1228d3b4bbedc97e44d9c33c4f4ee3c2393f23819e32f347784161752b9d1e2f59c0aced5495771d82e733fc5304d35b633c33471927b197e4e8113d69942c5f89e32726ef3cc34e3b7d95c02733451b91dce8e4767f278781a371726e30dd34bc19376357b2e23e758d3f906d55183e4d323ff391c5f6f164339c9e19ff1033c2faa9d59c8e3fc49458de445b1a9ced24feac876cba95673bf9a45ab2b388c1d2d288ffd4ff6544c65e94dc19ebf3558fe273ace86476f1971973a8737f1d86ecb83baaacb6d3b84d519e34ce813edb74e3958aee894d7a15a93edd0ac29e4169a9ff296f5327ccb8786e025e6975511aa3305e67274a4fb893728808beac88c128efca7d56da741f2bcdd9726cfa6ade1bde61e9b11a51014a5aabb9d56251a527a26cac20bf88923ba94a2c460b035973f9ccaf278760433cf8867b54162fceace2e15965f09ffd)
(br 125
(pk 0 0 0x0)
(br 159
(pk 8 28 0x24e02fb28c5ae257657388514c5c37019d6d0dedcb33928917d594334e9cc88cbeb98d953eb42d65d6de01b3c1bed4e82c1eebf51249b134889060f86fb40148810beb22e24e0d62df7573bbc9d65dae512f3180b2a24a2b137cd4fa6314ccbbbd9512b18b4f348466e32ef614fb5d8c1f19e0ba7cb7da0332e9a9f84593f09bddfaa6b8a25f45afa7e41ac5af5930b2eef1d91d9f7f1ae27578d676dab17514d3e3f6527fc44f32efabf)
(br 181
(pk 6 24 0x3fcd058bf5b84d32a834226e3fcd4b73b1cfd0dc5e3a0bf3ba811795e1cf9708cf05c0c177dda11f8a7c866be3)
(br 170
(pk 5 14 0xf31b811e6df164767546ef3c9f4cc33674d21b5d8c1f)
(br 210
(pk 6 21 0xb387e7c20b52db2b9b9fd1e4ee3d642472b83dce3b6d8b8ccbf2cc9dd721bed1d58a68fdf1)
(br 171
(pk 7 25 0x13b6e6dd74490b7d4af32b2defa6e9a8ecb524d7c74db162cf7f0b756530a2df57e7d8f23d84e5bea54d5d594b42637b19687985aedf75078d7dbd4a333fa256b8be92eac277ce739e7f4db8d136b05b2fc4082f2d6f7c4579d289b69c8e6dfa0f17)
(br 186
(pk 7 26 0x35e1d91eb1978b0786e1d19d8ffa35cebe888163a512df0ba8fadf94c68e9f8de179beb8511cd640a6ed76141e5ab1b3966b78b1fbbf6bb1ae272a531dddbe034d5b476538dfe9851d32e8b44b1d9eea565683dfcc20ff6d2a9aa9c7365c7ffa4a4ed8ccb711f597ea75370794edebf05ecb8fd2901baa1275f5b5670182d97e205cef3)
(br 165
(pk 7 24 0x5f16de1182a948ee1d6510bf6bec7f08ca76cdbe71b6dfae2245b73d7a5c080edbc86fef8a7401236a48eb12ee7d79af12a6e5f91978dd09238c916971cc5e1cd6b5dab308530491db35c3f10b3aae30b52b3c77acafb4083d97197a9894b2e8305e8c173ff7845ba2a71c48b6cdaf7da55615de9491dab65c1ea35c4bf7c47e1f7d)
(pk 9 37 0x7f1b8a6333a31d146bec730288c6fa54edf6d0edbf5baae2041e42720d7b90d21079b8ecbffa2f06bc25765d673e9fae237ed02895678ecfa5e0f75174f9f7e200597d63f0300405d63b6be7f54cdecb83db53e2f7c51cfa14ece3f17b1a0fa2595359d0176bac844bf0b8ec65d6ae20bb78bf0d7d59e038e8b4071e47ce9ac12e3d9c083d3e05e3a0f8ed8d752f009fdf53eca8f1623a0c1fc7ff59052a968ff1d022b92e2cd0a741cfe9b8599cc85034fe468ed2a00f01c75b42e0566efd6e5775217dacfacb3b2a9cdeea371cc66f896bed3e0f4a485b4a61ac4b8e60f01acf1d34fd47bfac42ef8a74ae3b93804d7fd19a55f16134ac566e40db7f198cbedc704bcd97025715c8e3af8a753ea9b5e4294b69120ee632f464310632e47bc170d224e39b2eb317c6e3baf34a759b673f408edd4afe135ce9bc466b032e3678bc8351bbc87ae05fe8178bdb05c76e5621dacf3a7df8a6a422f6bbbd5320d4643e7)))))))))))
(br 102
(pk 8 26 0xb46528fb83e1a4d6509a6f98ccd0aef01ffcf7b3c794d494068aef54e3c0263db836af0cba6bee2735e3377ab67d613f1840913beb230b1f5479ffc4b1b28b1a9c065adf32ed3dcfc84f7d53ec577b9719e01a36e5caf11639d011979f3c95b7fc276ab6ade2c4b1843639eb7511d83a7f8142702b3ccbaa8a3f4fa3dde65dfc79275c991eeb7459f2d778086c3c1e7feda7f8f367450781226db16ef00d28cafc5a6a8b66fbf500502da8acbaf473f4a3327d8993cf2df0579d33de19e7f752f)
(pk 9 32 0x1cff12388c165f8c9d92d6763f7475ae13ce5a70b5c7aef65c1db2e8abb8138efa8af32ce6dfd0282d276319f880675abb465d877c3b430edb53aaf228cf39703002132697b280d1e02797e2d52758649d867d38fc4743b03357a57ace59ae6dffb4a65227d4b07c5febb9c069d21877aa19ec63f1977ffc2488ae6cb9e5a4d0a4fe1456a917973b197b75b582516f80cad937fe2fd6701393f4ff6d77b2f50cf8b114bf693ca4edb77be2a37d4ab5cf3089ca565dbe760688ffc6c0265e6a4ead5b87382caf95cf5288c3f8b46ada458d98718daf36732c90cc6781ffa8d3e7ffdc127c27fcfee6923b4d71dc668940b7dae9f308dfd59e2f1ff7d8beaef4790d14cb9ee8eb5c9e1b31b2e6dfadb0a60ebfe1b058233584c69efa7632e1b1973bdb22db6b77dcca65ffd2a9c08f2cb1e8a45ef1ae65c64ecaa5be9f21817b4ea2956463cd96f154e4ce4de526ee2ef4786d6afc44e11994619e8ea591cf7c6697bd6b9eff5676dd57f09bf8a74229fca3df0a791d457d6f8d9d4c8365fb2eb73b29c67a6a5b))))
(br 149
(pk 8 39 0x2ce024bf77d90fab5c8e320f4d58c136549dab9a0d9c3ee0239cd25af4a5c69ab1cadadc6170a52d5d19966908f567a4c1d5641e43539b2b4666133ee224d0201bd6b91c038db69f7f195b6c68f2b834135a43113f7784fd92d59e4d211154ddf67528347643da04db4d5d39d1556bedb2b6aac714fa3c06b77395f2bbc134e836d40163aee56caebd4d5ee5b0e6ce258cd18e64f5ebec4403b6ef370ea2f8caefcfb2ef23af44d9dc6372f07e379a0f54d464f2b8e6b716d9cd92f7d83eef8e8c205af07c454639b5d712395db64f7bafc397f2aa3983e07d555dd535c41309d3ee395c46398cc641bef85de5f8d89e4d1b991b265de5a5e6dfb3671846f459a4e94a241bae470c8d94abf05335c3)
(pk 9 27 0x8637954a931eb1a0deaa3c060d04c5291d0395eec36359c0b89f702278de53289c0b72654de717d4a13d34b302895eea88144f59dcedb54d3546d77badbe64769ddefe26810280c6647278c86c139359e1bcfe10ecd9029f01a95dea72d23b0dffea22708046deea9c86e777da83cd9dee19e757672f37f288664ba52393cc2365a94bff36a4ce7ebb237023f87867bc37c38b036dac6c76afc43986d46e3b183ebd73bdd86325286f35aedf6d612bd5351b5466ce65c695dde9aad6742201769db2d9cf39ad78e60fbfedb518f264217dc867bbaa8f2393dfd6ac30dbbd7e23a05d58675b3adcb61aa03494ffb38eca2da47278cbbf08fc1901b3ce89a05b6a32bbbd352783e3a276cfce4dc33680daa8f7790c1fd46d6327b9cedaa474d59587f12946f4c753945812f))))))))
(br 160
(br 110
(br 82
(br 161
(br 178
(pk 8 27 0x77d5bec42a7daa63ba8d86376bdd9a7045d127c3d5ee791c234feb31a4bbabb7166a5c5dd469271b24ebddb9142935b61b50bb99e4779b54e547af02088d7bb6bcb36ae6b20eb66b6d7a4ad5caa35b27703aab165f6a744a105a5b6ef2342e336bdab0d0eb33d6e50bb9e6d44d8ddea99ecc177d0bb9ed5aeee4a3c5f666b9bdce677ed677f25a4a8d1cc550c4829de6a4b0dae32c8249064e49c858ee52e06ebc5d3986d536b61579c11b276ac5e07eb1cd1ee70aa6acb2079b)
(br 186
(br 175
(pk 7 19 0x5ba9d3b86d59ec61f5da6d3d36e130d96619380db7d7c3fccf1ba95bed7e493ada2cf0d18172cf0a094536ac7a78317cf69287711ce794c39b4f635dd10ee923a38c5e4185f46ba6a48409d4c3b41cda894b321e5d8253d9d0a65b9)
(br 229
(pk 8 25 0x3988df61a4f6b2388f461cd098e1cd74a7f08f3e02f3da23eb8847364123873d76b0a7b777037bc63b5f5b2ee011ccfcca2bddf096e11b875b03a745e61a71b81bde3bf5cf8ef9f8bb396dd7c27edd2753869d0a39937756f3279cb68fc6dd7d6d8c97a36a4ea853a5fa3caed5b6c6cdb6053e4a754371051a82f8cd2a728f78848c474f6b19652f17d98deecb2ccd7f35d14e9d74449a89bb6b19b4bf67)
(pk 9 26 0x7e0f071ea42db3b3399062f60b0db40794c462f6d939afd39b4973945d9ae949961cc8d6acfb4196610446a3211963f01ccb2102ec460ff735d3c7b11f4f783f949093c1ed5e75d3a9afc20f20ccb8d41b35d47012149a746e60b91e2a3798a6bbb396acadb1c425fb383fd488c2394996c3779b68437a36bc8e23bc4ef8d751a336a40b9c466a5b6d7998e60ff524b9b6ecc92aa44207dbf20c4a752ba61ef79887ec6a816dfd766abcc20b6bfa22360bbc5dd490b5d2719897471466e766976d7b6c8373b6fddef36cc53c95270e6ba2f1e81db62ea4ed5b28f50b04a20f7883b3d2ea6cc1fee5d2cccb8d479996c2ef746ce4bb616f808b2376dad79667bed91dc869854e4247c66b8b378bef5841bcc73fb49c7127a8dee722f2cfb44266ef636b9f0feebaf90b5e728bb52af761540e939d7053a2f6d87)))
(pk 8 21 0x6e321bdccb334c9cc8dc836b10a517b03b9f8875425c85ac1fae6bfb9ef466b4f0ddaeb7870f75d199f81db7e06ebb48a60421bbb5cada6fc1e25e550da46b20dccfed73dd8506068aa2e9bb304c283179ec3fdcf6daf2cc7b42193793864973075a55721063f6d83daa0ef736ba1d4639a557d885c61ef5aef67368e595558bc7a25c1e659b41dbe7b9f869af6e1bd9cb739b197ed73635d744739b9c04d24bace299674ac3)))
(br 131
(pk 8 26 0x1895c835d6d88d5dda552cd2638a4e1aa34707b788fbf349d74711d0a8c715387f47070e2cb4fcd034d11542b8ae84cb6bc2aa6d4659a3d04474f15c3dabb0aa6daa794a7d467f9afad1276bebfa4cb2117b0758217f4d32f5910dbd6fe2a1b379b2088d6bdb6d485c0e2152714daf906935cc455ce635dfcdb9a38fb88f8632c842c7b88ed77f5cc455c62074f88e2a4265e31a77ece23a9d596fa7c160ea6c1dc9b6eda0778a2d97e173084cb45e4d0708ace2ce308f354f4653b084eac8e22f63038dd9351d6e156bc303a21eac6865beb99)
(br 111
(pk 9 27 0x1eea20bea2bdd89c362e82ff505cd6b8b29d6fc916f374b6c2e0721d660459b5d1cdf61b4406a4742f7c124facd705e30889befae17e1c9a8e43acdac92ff2dee6695a1b7f1adcd6d28af6692b5f16cc11772ae493134b827948a8271ce936d9fe0514850e729f4eb68ba16aec6653feb37cfe2e310aa553f0f728eb9686dfc1194eb7c19661ff5ef9ae8eb3a0c5cc85fda4db0490867af9a2235abacce5c470c9a6e391535c8ed6734f348319a3988524b5b14d07ae4da346a9f062a991dcb304cd4f5cc1d5334544d27fb90a6d4a2985cdc7e5191f0ccae4ca4493b38fd1167a61c5d05cfd122310aa72a5024d189956826012698e94e87f3e6b8091c5c57c34513ece35dfa30e09f966ae665027f37df1fa21521cea91f85f984ecd35f3314c079cba49156b2cc0e4e913a969ef4edab7d72380bea7f9681392813da3d5385fdf59c07c6159331bf92609baa4ad6df5b99df5c43b47f1b4d9b99)
(pk 8 19 0x1342a3f1103a74ea2f47b491e9c3f31108c9968669c69354f9443238d83d33756a91d592b9e028f52a75687e322e089fb5cb36191db6ae494785dfc2fb2b4b5e2dcddfcca6f81ddfda3272e78d0cb7d6607a4f826b845097b0c9f539fc547f63b385e7f0b01292dbb05be62438661e57010717fd70533f426b9e9360e15c86dc1ea545de316e1edf152527542098b2c6073260adc710cefb2e19d4cee9dc2c0fb3cdc31b82675314eb6c1e1fdb63d51a637749fe19df1097c47b382c77651438627fe63d9e60483573f3ccdceb673a8587f0e1b9910b6e29e662738a93acadb0f3a8627fae21430ae1221338679a38b71ff993a8e8ac30a82f4a7ed))))
(br 38
(br 58
(pk 8 25 0x79b4cd4df97759f677c9badaf8525126d1f6b65a485ada9f7ca8d2fcbb8b852c6b979bf469df0b84719097e1e5bada0e97e5bf17c64b58d165367a77f1355622644dcc1305be3d2fdb261a79a8986e65a3c7adb27b497e89b59108ddc3717183343c13ad097692c8455b0b2bb9454e3d4783cd66e53e9efc6dfa6583adf04cbf478f57704a3985cb42c0ff3e941f466ae9be446ed8d17d5594423adb2538a4c6ad049797726ef8241d47bcf5383c7a6daac9a166f9b81965524f6b1c66fe9fa95b4363e8ddcfa6e593e84e5d3458d1bebe09cbf283bf9bca596b1bbf5482649ad32d3aab3bf2f15393d90bd45b9e2a5562f49825309f8f46e6c97de797407efa3776c8ba6ed6712ed6e685e447a7a2c2977c25df5f635e79a6ab1be57f)
(br 202
(pk 8 24 0xd95dd670599ba32e9376e190cb6897cb855af8fdb32eace6d9387eb7190f37d6fb334139c9106668552f1b33117772e3126b4b09c888bf83b43117059be65aa9d3486202a372f84427a0f28cfcc264b72f5a05bd809e6f056e6e51b6457cc8e0f611566cc04d707e9195560555dc734b0707616f91c29ed556fb078e6d7a0ccb0b2d70aae42ca4e4a6ac547bb3cd9361b91f4b654a09a75beaa46f8eef7ea32c83a7b6bccb9b26d0b975564ddb9be6426f4967dc2fbde95f64db6b3ba4abbaab2cc1e65b971face1641e4b1bace4ef6ed7d3a3df39a16cbc2e17d3fd1cc50073326e5c861926fcdee15288e3ae236c8ba6219a71376ef6190b1866d675b9edcbfdef)
(pk 9 36 0xaed6d7616ca6ea556ac2ec297edcf77e371e8bd8d556b382d8bd850a58d2fc2ef3e4e3bb1ba4c7a436893d36fe61153ee082b6e137f4712caab21bcf538bd776772bcd2dc2a64ad82bcb815d9310637290c2e68ddd6eb73d363727c9c7361a4d135ba689b2e9f4364f4991c12c2553a54e591501c265bbcee3111f27d91a25e32bf995a3e795bdf1b26096fb3367e8955a58e6e76faeedac322a9a2a71516d770552aadd966fe0f5a66db2e5d773455495cecc830650ee5dcb6c28f4bf1b83adcf5568bb0a52727196eed14d7fd7c49d74689dd6b60a8d977609924e1645655057ec152eed13f333848616b5569b7f60c9d3488b76897807dbaef824181fab6be25c73113105468c9d860a97668d14b05486d2fb1bb2b7d86520add34882a6337415cefb54a0a22a5912d82b3a67ddc156f8bda20b33734bb84c68e771efcf72e56d6e31ef0fa16f28bca2aad8d59dded979f277f0a9b26256de88238c7cc04716b079b4bd1765dece79bbcaeba17ebfbee5cbb94ec1e5d33fe8439aa74e9be59324cff3c6fe08a94ef63d8621cfbb83a8a151a213333b0944c237b42fdf6a82b3a4379f6f25)))
(br 58
(br 159
(pk 7 23 0x8cb988a6e8bfac38eb8fe2b7a14e485f1991dbe64da0e2ffbe7e4f8cec9b75c9dd4aeed95e8e622a53911b54db292ff5b9c530f1ab15354e2299d9897194f0241edbf70fc1e298c995af65ee47658bd6b6442aaac5b528452edb65e92d58e7550ffae6d889cbaec8bc6415371ff98dbd70d)
(br 49
(br 161
(pk 8 25 0x6128a9d82b39c1d291d8ca566717eff7d8641db2c68279334d57347f8ffbb9454e0e8f46679f1baa7b416768dd558a8f149bf94e5104fbcd2d54fa740e174980ea7d916db4d2ffbe0dc5c09ed147491e0ed93f978932c9822da6dc77366daacef8598942ce3144dcfe7e1bb8ee165b36d6ca250db494edf611b90aab29c4e304fcb26cf9e611b074cc39c33f9432e9cc22e0f79e6f859a2efcbf16d5594eff609364c93615137c353542e69c33e34e1ca4f9e83a693f308f3c33eef44a27ddddf98df7653c998694eff048fca59373c7a4fa25c289cec9)
(pk 8 26 0x2f496126d74f51de9e65c5b23d04d3e6cd3ce41e5ec3ace0debdf35db21a44db36511eaee3c1efb5f1469c2e610bb48fc17b6f4d76bc3cdf094c26ec69b72604f54dbf07a6f6493369bb648729776bb5585b3ad55cd1b21661304dd8d6511e4c7bbe16759a545558a80fd9611e9bf4e7d155617920580fbfde04cda0e3d5ba175562d8cb4f0264f84a6e238a8dd984233fe9e49bf8d498cb116b0abdc5b4d83a5a4fc9bccdfda4fd90134e476ff79904e0cebdf349bb11959d90a4166fa8b29780773734e192f3d17656cbbcd9778f074e429289245c7a539791ed2bd53839680e3717ed2fc6dd2590e355a4cc3de07aab77e65997f))
(br 181
(pk 9 23 0xd9aaa4d253764e049c884c873b2fefb25912e6428fb1c4887808ed3f7f528ffac67566107b592cfebbbbd11c7e9bbf425ddc648e25d677785d26d97664dd0ffe6658dee6f76ee92df5de215257405fcc64892f5c43ef973090e21e732f4ba3993dbb49b3813daaad269d3c5ae52c39b76dde0b2fc64b9deb5e5d2d49d252c726404df8735e129e7de2d79bbc128fdff0847f361423cc0999da1f90becf3b3b6dfc73779e9a412eaf37d90b647319f71be7e1cd08e7cc8eef27fec42f111c7ecb2ecc36d33f437495dd8f555a4d3abb975536bb6a6c8747192e696db0f0dd2459396928aee699d77aab49a4e5bf6da6c059734db2383cc3f555baa9ca9b56840bd6c2ca5936d908f7ed66b0f3724ca9c9652abad8892c7236fe4d92d5582d681f7a2a0df65b4cadb85108551c7a4f8f594feaaca25a0b0a4be60e936465b64fdde9ddb2f)
(br 203
(pk 9 23 0x2aa305d487e8a6212f3c4ada1d539a04e6cb4ebde4e9135cb8f7de8939a9b2675dd59238beefdb5a5da5deb747b84c2370b2eaaab05adfd9205aa8ddf0756ed4a56e6835730a444df02f711db47e5b670df479a2737c3f64c2ef1e7b0e7d34e0ddfbe654afb356e8526586f951316d3a01238a6dcfc24d3d1b3be5e167d9074077c9617873d9d7cd9aab09347123d461df699b37cb7bc77add14fa82c5f1e93a6ed736569900bea8cba3d59c96d2efda4d2692c1242a30d036e67d1b0f1dfcd77de8d94d4eb5b0d96ef93a5ebd7793aeaa232ada851fe6d9f079b54285e37342f527f296c9b73dde47739a4b2c28265a9d17b69262e60d54961666c3977a8c2eae78bdce9760fb760bfe96a75b5de938993e6a9bb6968c771726ae98222efb88b66cc14ce4b50bbe18eefa23d23cbd365a4b0b0dc5f7a2a4d27f647ad25f97750a756d2f5566fcd851d25df546e9384592d249d542996472def2eec6e57f)
(pk 9 29 0x14e8fdf04a9351b0a51cf8b65fec8f4b492a77f1fedd631fcfcdf073fcd7369d27c724223be3077dd53e429b118971cf9a53dba2d8f7090e0f6bd50df49b27f8a44e9c5443734b643c5fb42b2074877dae7f92cbfa7325a2fa7c7ac665b6b4f78aaef85ca2d277ad037df16555a252d2be6677baa68f09c5b17990bfbc4ba758ca2e74fb4adda76d098fedac24777ed8423749cd2cfb40d2cb5e19069965de7619dfeb19aee2cb5b9ad59757b33458d2fd13038ddaab6d4dee780d5dc364eeaad2dadb5ed75516ec66681c965d1649bbbaab6d7f13696730b628e97226dfc6459778b693b986e931904e590355d6d345adaa672376070de6d1304c54dcf24bf8a4a72f00ea79a514f82b86d6d2d9144524ce44cdcefcb235786d9690797e4906ace6e463fd5649398b6212fea0dcbc2f09c926ed289aab15275a275bb9fe759f14fdf9640d04e49e954c56dd93a077dd8599bc10b24d8bdb669d4dc4b89aab174b64bfd)))))
(br 214
(br 16
(br 52
(pk 6 22 0xdf3f83a7555612d2ef1e5fa6a9d857504d3e3d0b8dd2637e6d857b34cf45d852b75591e94526099f67d3aa7652c9d47a9359c291bb5854baf44c6c9513)
(br 46
(pk 5 16 0x1b5ad46a73e89784212965b3beefd3a4f877358bb73c930b0bc5513)
(br 34
(pk 8 22 0xb611bbbe9fed83a7455bdca2ea8f3bfca11cf9dfe32f1e0d131724d775a7b369b87a094f63730fe9647d279f83aef4fb190ca29310978525f85c7a377f0b2c67b36fd12fbcfeeac685d1360858e4fec11f8df08ba17a3fbf6f8ba6ede616f08bb8d59c99c2e5fa269339068df5f3e93e091b975df8be6c1dc1e4f5dd9fdac2e898a8112f420f6be8bb2672fd6725b1a5bf0770bc9625c1639834b69344ce46e15d9)
(br 22
(pk 5 21 0x1770eec65106ea67aaa5f85dd5ad342a3707526efd176c68bc297f)
(pk 9 25 0x9bdf691bb5807da371eba97e17179dfe11bb7f0b38d0efcb263bef9fc2e898a8fe436b77ea70b6965fb73c2e3f965afb1a60adf846aaae0b3842c8a97e1749cd308d79b1774b0c8637df20c1e1a37cc9fcae2f59c5a10cbd84f67f75328bb0b97e6ed1312d338dfc1c6f784bca511785526efd176376c6ace9a0bc2a898269e652ca68afad2603bf91778d0bd4436e0cd8dd84ffb9fbe4f8bc32f7f5a4cc8fe323fa8a27de5585e7f1484b6341344c2960a7eefb20b22f155dc930f4b22f59c26744c1de6cdd2a859dcf53ba954854340bb943bb1aefc6ed176a417f0b21532c65d547ab385295513538ddd56fc27cb21a0e974d38d2bbab5b5dcfea71fd6fe6fd134fec209975679b752fc2e3744d262d8bef6601d7dc19b21259f41dcb63c7d0d2d82fdf6d63319560941dc0e7b1e92ccb089dd3692093bfa15af6b6c3504c77c103bd54b7e0dd0a5df85fad67636eed93bc5c17b0d2a89759c2f9ac6a9f064c2d8bbf7e5a06e8685536ca930b9f44bc596cb092f99c6e0b79535dec20e90d4e37614a7c7aefc5edcf756c8dc2e937f99e0b2fa9f653d8dbfac3b4520eb3ef782ac63f3d96a7c7a14c98baff36898ca292f2ef8d2ef7b30b)))))
(br 159
(pk 8 24 0x9f00e5f309fa753e5aae25c5315ce60f304dcdf6b991ff8cf6111bea41d6299ec736309c6e094fe924868a59a444714feb59eee37390a973323dd915c57194eefb5deeaaa678ae2dd96a9ec7aaad26d71bbfa79a5948e4ce99edb59c733925b59e7550b968ab1bb042af44157853e2e82c2ac14f8cbd81c7115cf7bc4a55de6ef12e0eb55b29d37fa9ec92642f25039a3ba8cab84edb07868df3f86f82efd6c65e2b97f7c2a6fc99fe37691eba9ed3ee7651647b657f12e6d83d3c3f598fe2ca8896d3e660b4e135d1a93c1e5dd0a67a6d6749464e4b42bb211164bbbabfb041a608a85ed)
(br 203
(pk 9 28 0x1647f35f609653eb75250fd67a5aa60b91ed087e7b39d900b2c65879367b3230e92eefe515560997e161a5fc6708b86f9bb49fcfd84362e8892c1ed50d8b37707ea412cd5c2c859e8977689ae097bca1ecb27a7d2f06f842e7b9d5d23aaa4251a58ffde68a680834647f9f1e8fba47a224914f0ba9649f753bdffcf34888a9d4263f874c2df1713f84dc9f0e79c19441d09cf6b76483c7e6fbebfddf85f047f27d77df1fcb23f9130454d97b13ff5dfb644e1fba827d9112f8ffad984593f9a201220907b5b2ac37947507c9d53ab2979be173d9274ceb429530582e2324774db23bcf6c9af956ece42a5bbfa377f167bbeb6611ccd238e6d75d0fc6cc2649a3f0dace39b0daa17751ba488b64f4df9d36c6590fd7b24dbec3de1ba74bd3cbbba98427e1bb8b2ef0a6fe0f9b44d558dc5eb42210f53d80974fce555bbd342e752f09ca236cfc8fa4132fc6e32bfe11464a2cc2ec2223704c4286d0e1f978ffd41e9290f34bbd9c68a3a78025e1a1feee1fcdb042c0f342a6b646e3fa59745417fd3fd6e9fc7f7b09cca1e0934a8936d10be4a3477cd28e099564d81a0f4d2ea26aac2a961b3d16e7888bd673d37d84bbf54a4ced)
(br 161
(br 101
(pk 7 20 0x63d726cc2559fdd45f3f4eca4364f619663926c3508422f5d150b25397c9442c30a6ee7dd8260f17eb9661523bbab0451a3f0bbcdb1eb8bd825983dbba7f91dc209562710cf8bb89d8d3f0e01cfe5599)
(br 49
(pk 7 23 0xb260cf8bc3799e7067fe921078ccf8ca7f3c4f65aab16c165f81e7a30dddfc3d3f17c937d36d253e10cfcf24ebe17d54c237635b62fa6da42c8ccfe68ba5983c8446c2d6d346e1b4f9e8bf8fe2c86de3946ce529704c7344d5343bbc1e2f0ab441d35f6332d554d06a9f54ef65692fd8d854e0e0b3be2f9d0fe873441b772126d0e6590964653e5f8f46ed97b)
(pk 9 29 0x1b6b8539a30e954dbe874e8be7e750f0a9beca8e5f82a6e6b6190a9baa61b5df047f6594ebb9794e73de65538baa7d22f29f6493de17b28dcca5918d5947ae777a7efc367bcf984a28996fc0e9f1539f4994f7729d4825dd1e83354c136d9dd97e49dfdecc5d0ae34a7321ba9cbc2f1bdf92a71ea7c1d1f9a5eca2ea02ed345eaad263a83bc9efc5d376d53945dace14855fc7b1642f0769c7761d538254e6c7a26e17dcc9b150b29f4e8bcf65f308df33994591bfa96bdb60f2cdb324fe611b0b32a9bfaf859b9aaa5fa26166ee650710b0f7a74ef7b0b27a0dfa97b44757f178dc7f8bbe91fefa3dcce149bea7139bf1355637e9fbf03ad129cbca73d9217a6d820ea7d4773c2cb7c4daabbba9c1d3da4ce5aa9a3d7f1b9378202fefc92e9eca27fa9f045407651b18536d5df9f177ca0b32455a23f8591513f9e4d49ae63f269642a89b1a9d5eccd14d81daa7b288be1b059df4ea9e7c2fbfc933792b4285edf0b)))
(br 101
(pk 7 30 0xd9fe15ccc847a5fb0b4acf947d159be0c4ba4c3f6bb44aada5ec7fd4c3f0f1efbc59eefb9e499a17a8dcea23d5a2a7074ff45db73ccce93178356e826750744ceb254d2efb60ee5103c275ba8704944845f362103e085e866bc31fcf46fbe1e81d85d4425e643dbf8bce732d9150bc3f4f33383c9bdf3fc2fef750b)
(br 131
(pk 6 16 0x2fa9b2d70a91dfc32f60f5fc133aaee0732fbf0597e0696d135574e15677e0db42bfe9093685a703b482ca25e4d92e5397c65ee9b2f3fd8ca2c25a4f0b6f617cf82ccb69c1)
(br 175
(pk 6 22 0x1eddd25877d559560b3d130c99267c3d3f8a4c3253fe9cd12d305866cd943043277c132d074ff21f5059df613f8397316cda78276fce837777492f2bb7b)
(pk 9 41 0x269b29edb4f28b55ad83aa982d4e1712dfe0f2d4fa3c7a12f66679874a68ffd6a09ae5d690ee025afa4e4cb0797e3d075412d9b3641e366bbd8eec6e5de4c2906f1aaadfc35eef958d55689a4cd11ea753e7b5384b2da1b58dfbf177ca3d4990d3e3abfb443ff5efcbba7c3763743dd7cca9f6850d76cbfddd3a3d1b90d4e7b0753fa648862ad854e93c129c872518649e21a055e17f1e8343fab968269f1eb28ddb9ec1497489cd91535c9ed65e0d14b7f0e30eb38d1088bc6e3651ae88e3f1b90e5592dd49e65d4c0f03d750eb0852d8ee03cb22a3f86c245a5d2790a4e6804341b3532cc12d72eddd5d3e2fb047335f49a66a4d2506b0c6e89857088e00d1a68061dae1660496a9a52db156847a47167ac21bb979d7cf5732c16d2d0e22d61e31ba47a371b920d8258dbf87a1cc771ba4a2c81e45552ef84d63fe125244094b08e181baeae609780fd62bc770a9a6abbfb5c2a494387a2635f0868d6fe5eb3dbb03db22df9fc29f092d5c1adbfea8f0b94499c5b1fe6eee0fc433486ae3f879062b84964476115124ffac9e9b634831b824bfe0f7c498048e51dc5d4b2c6a67aab17ab83c97))))))))
(br 64
(br 159
(pk 7 18 0x1a27e37617625d3764a0c4c7aef40f43b45cf7cb356c4ab73aa97a659667103f974908e63e6636bc21a245e7b2025d6f32ccf6954929ed73236eb823e64bd927fbcd77a5ea78a8c7251185d5514dd45e7b5bb7793c5bb2e5c2c90eb9d9ab9be6d2f4ae327bd7ef2d24c546e3d9882c1e3f0d)
(br 181
(pk 8 25 0x96f9091c37b3937862bb0beb66dc25c4566d65b9f7ddad06658850855f0bb2cec2237a0f0dc94f307f84c36eef3d91ccbb76d92a6425d22625c4c3346e9b1fb20b5b0d673eb2c42a4b5fcb86e5bbb73697bbc84cb61b6442a4bd10a725d1c12d73694cfaf44a7ddd7b90cf65a0f6176334e996642f5eb0eaa4b2aabd7d7aa4799108879d9825fccdbbd32e69e6f626878c764f3ef3a9259b571366cc85949a77e83742013f5e83ccb08eb7b8b66cda86db779787eea196466ddf8773365f48ed72ddf6686cb312c88443cd7d66bbd15)
(br 176
(pk 0 0 0x0)
(br 203
(pk 9 33 0xfa5df2b4b6c453efbd52c3431fe8b2094b89759c42b5ed5966c35542e722552586cd0348863aa9ddf5e9b36e3fc925d4f83bb73d3a473bf2cef8c85d55936dd7a2a197d5718456e609d3fcb873daa37d3f84ff074120f32dad95d6e470de59b0633e1b1917fbc18f7996ca3f0fdd7e8ddec154ef98b4b973089cb7ef365ecdf5730de8ca7569d5953a9b2d2f09fdfd214aaa314d0967e1be12b665b5534df9d0366793fd4da2e0696555fa7b0be69610d32cc33fde1fb0cf6161f8c44197bbc317b689347247643177b095daa9d65619ec6e3f26fd197a27d4d2aaa0db93645b22a52945775e83b85cb48985b679750a6d36534644295c5b2681baeca72db0a8b73784da1e422ce4b9a9d2df082cfc05ece188ef623c6632b72cab2d54e9fe9f36c97e9b42a2c8b8f69d650b27f24696d476d826ac8c83a0b6ca3c2e92df4bb4f90f78fa596594a9239690b842ca485730795bfa3db2cda32447d9bdb30de937255b9b82c98bbc6eda3fdf64bd107e6e0ff64ff17d4a377b4bbfd368ba3ccbe5c1067fb4bcab)
(pk 7 23 0x18884df5dd6f361726ea9e49292ccc4314ddef29d967d4dfbc949b94a544c5b49b2b7d24dc315a495369bb272f553e809ce16148e234999734a76fec94f86ca32decb49b071090a0bc4c9b77ed3643cfae5c120f5b82d3e7e310d0b26f9b9661fc9b2826efdb45dd269630f30deaab26db94fae7b54d7a38590703cc45423beadf6a4bdcff4f8dcdbdf2f)))))
(br 76
(br 202
(pk 8 27 0xfc6e9b5240749c2aacff7447a3db685999cd7223eed2d9aeb7d9529869cb762e23989be86275560f4d5c4559342ccb189375f5293f242e05bef5142ff44c3ad8c3364b5a6b616e6c9a63be26749b39a5ae4451a5bebdca3b39666d420b2854d32c8e7b529692577e5759d9dd1309c162df5d9f330b691cf304da5fe8163661d73ce941b6b9e96fd46c879888eb487cb94e3d4d96bab68bed70781c866d615ecc884b711d757be61542ac8937565e2595c546cd96622bd2e8bcac81238c76c9f0ba4ac25a12e49561a17cd74342f9d9c0b7d75e5c6cc17f389896a27d2dbd16a8535f685d472f18f78b716555ae2d7cb316c0eaec2ea56fabaf594b46432e888e33b4325eb39be623f07c5)
(br 226
(pk 8 22 0x229f4d5bf9edb2d11953c04689936c36fe7b5d79984fed14d90ec89bd97b0cf2ed2436d8fe3f47653c5c66ce619505de5d1cc073f954398e29561cd78cd4e38b6ccb366527fc644c7862dcba1e6251888bdf5fd1779afbd92af99369553c5d7f1d9b1bcf48ecd0d877a228384e14b9726704c2e1ff5538d17b03c2f8d86d296498076d8cdb4b165acdbc249e3499e6899f8464830795d0e226de5cc38c39f6abcd8139795f644f79f7869632f5d4d9062cfd08eb3976b1544f1066404df2377863acc6a76161ba945e67b167eeac876b15dacfdeef31936ba8c76422f6d58b2516e4326f6b7cd1459287efea0a4dde7a367)
(pk 8 30 0x6c892d9278c986c7de4798910c5748310eb366ddbe96e37db3611ce554f35f2a37cc45df83cf3572dcbcb76f724862dd3bb56e7dabd986db730ef90f57366d36a7cdf8439b5f8c65e99e6221d734356db0ccdf9ae62d52219d6fb3770bb928d6b7659bcdad9e6956e2d7a94831ccc5fd126eb5cd7dbd12a9d5354aa749cdd0cf690d7b33464a496f41f671342e7b06a6675568f4d8bc86ea688ddc9415767bd4564135d36df972e21eda53e09a4fa9440e175e90d4e23ed2df97368796efeaf6618ccf92942bd1166f5482a95d7b5535d7a35ebd5546fa546b5e2ef98bad99beb364149ace4f4aafe4b)))
(pk 9 25 0x13e2ac9a9e7b079556589e7e7994d8c4f0b922e82c2ac9fa54a27c943fa98ca7e6c1562a6b9862a452b906c332d5592fa5bb9a475292f7c05c5c6eb01cfba56e328a2dbf8fe9a626511edd69d52528cbef44bd28c23aa7e6876190cd929a2d621c8714f57254dfb5b5ff49626c9ef3d5ab936aa8a0be3105c949284ad79ea96176449ab44d911b2dd9e8990bb6e0b53bf8e88ba3a325ac9b32313fadcab35cfe92fa9e2393cfe5d1b0c53eb422d6b7bd01d3e3150a6b8a2a114f84fba22e08c9d2690b3564b11150771c1f7e7244ad22f839564fc9823af14e73106336b4efca612e6d6e314cf50a1b84fe2229e9059cb1a692d8c9096e199fc21732c0e17e94ff2dcfe7a4def8a9f9ad219367b4f53ba9a4530c2bfc12e914c64a21b7442e658fbb4ff53f8ff4e45df3e996164330d3cea7b09da327bcd29309bdfa58a8d6aa90c549f92db8d33733c5bdcde893621b1b7edc44c4fa18db97a311530a4de97f0be65ec4d9896c18dce942d9bee8adddfb0c2aa549416224d975f416a34988857cd14b7ef0d26785f174fd3f3661b7da2474526c264da4c1f2ed)))))))
(br 98
(br 116
(br 58
(br 194
(pk 8 24 0x24e9503b6fc048a843f36e28dd81c5fae3332c45f39f00d9c9fc631df586649d0b79e7733cf3eec6ecc9b62a4d27b6d1484cb630f13c05469e026593e7eda87e76b63179ac3cf38f0a8049f7354c330ab5b79e6b99354f8a011b137ab1b5df06df6114c366ec9a8f19714c9d4156f07309733217ef0902a9926ea786425412bbd6150c8c5e665c551fd8e7f33cf2a3ce88f347849cb5eaa310fc2535f14ca2a05426e67980ed9143cdb8d4e798741507147d48a6e9b659ae1b12ea0b5b6bc66fb4aa6e81e1b153959ccb439840bce5271)
(br 186
(pk 8 25 0x13c6172439f8cd5332c858c59e5f7527a2c092e4adb8a69b391183ad6db64b83d777da39adae2469afc90d7bea1c62fbb71f46e3af8bce4546d73d4c0e2d0e9cf4e6bf77210aeb9b5245e5fa7c4f39e705116424bb1bccb48e9bac82fb7d11855cebba7c152345518ee93ac79ed756136ce275fa2dd72fc9b8f30aa6ea8b512bc9b6f17e2fef0bda222c2fafb6e4809d7394aa3db7cf2729cc8b5ad9042a9cb3b9948d370bd84931e56c071753aaa61e72dfa94ca6fbe73969950a524dd79a39f6cb0e2058c09d7c17634da541cfbd6657367)
(pk 9 29 0xe74961e76524edfd186cb40e0bc536ccca3230c720941555b7ed12aa9e2c70baf782e0f1d64a13c40ff449fa23c64dfca8a89e4b8429e2917e24bbc0e2b462f0e22907815a35076cdb8728d3ca9919530dfd4701cb7db7394b93ba6fdaf6beb8bed415bb0227a2ae292420d849f43cef7381c4bd1833c2cada5bb6bbeb9de4ff507992aa6d96ca9478c04d7a788c6217f78b75c4f0f193afd493762796aafb388a45ef920a568af236b82423b6c29849461e873c75e5bafae66be1dd57db96e6bc3caf952dda4e45230b8a678b1a3daf824662d9524e77555b38d7d54affb047d56a2352410baaadb77bec2a52e63b8245e846259e1535fb70774d46257d04d7c52e151895f6e0e968c92b270a409b396e47374927f46cecb3a8b39d9b5c84f1578ddaaa2350465b628524f028c435fd7c952eb9a6c5e952dcefac1c708b5c32747a9cb52ecd6faa7c9b0bb0aaad6a09a2d7855737d4228d9c0e991bb9)))
(br 70
(pk 9 26 0x5df4c90d908244bba2612f96649f428a316d6d3e3230b96b24985afbd90c9d8e1cd753029875a391eeb5f58d0e1b49149f809d7d5e650a43c3765c708c8f4d1079c81d365a2a0046f0bec8e3f5dd3ea983c3d5ac632fa579f64f738ae4143e95054adf4d4ae952fca23f1e9a265c2bd98b60eeb167712ee752e2f18d3e5747c939dac14b92b81c9f8f939b790477eb579254b9bc51df171ad14cb17a6b67a4820eec82d6db9eefcfaa42a93ed6d795e0e8ee9ae2c6533ca8d6414aa41d04dca7458c61b514f86f247fa46122da206aa39465c8d28aa2a72be2e0b9967d24663c9b39690f03c158ade079084e1fdbaaa9d117d158d1ec24754c2ab44a42b941d7b9c8fc1dc1e6f8b83929799091d8d1e071e8fd33c1e0ea9cddd5a8b1937a48a42d96f38331b04ebbe14f999cc212add47bec94e30749ff7013a4e49e338b192d30a11d10aa398c53e6705577197bbe88c1ded2c1747a1c7ec65fa6c5b2885fc29209d2a6b65859ef5490e55bb0f54da50e8f4db1a59ede516e785dcb92bdf83b9b92a8a17599f6f767)
(br 102
(pk 0 0 0x0)
(br 164
(pk 8 21 0x3a887a9ca8cbd5e781e2cad9271716c27cab081d1e4f829e68f2fa284823ba5575b18d32adfac5840fa51eefa6d69cf539392b6ecf3023bad6cdf8b2ef2e79864889c994529f5b8b7af91614aa6552b3d3ed7c75df0b9eca38d5ba6c5bb9962e77d852419353c9503ef8d11e6de57b9e55693f14e46b04caa4e8a729b6b65a446f79bd17d107fa404b33909c464279f51c4cb2381d151e92c29b3bb2a693fd1668f2199)
(br 76
(pk 9 21 0x73b58bdeef301358d90827d79532c6b9fdb45d61b35efa82db4d19b5c179c4081ed7f34f9be64df6592a84894135f5fb763d159885ce76662cbd4df5ac257c8ec6b70180f3f219ad6fa238f516dcfae2d4727c0d8c65d7c32a078db6cb3c1ddacecdee5739edd97489f2be541a86dbe5a4761ef1afd629de8a2e0d9f45be0f0b9edd41cf708ddf30181c7e755b1e9635e47fa235a583c2e419f45aa57178fa3afc91353751e23aab9cca6bcccb0cab9340b5db6949081df5b221121a08061b419b6d70e355f735ee7fa053376452417c190fad9080eecc360f504af2d47a54c4da779783c9a0e8f36ad1954d0e9547a246a2a828e20c95f3456d8c83c8b6d8712316a7ebc23fa2570ab9af4acd4aa579af27a8cdb8ad7e70559aa592493beb30cb3faf21b541dd678bc579111797a9beb4df8f13bd04d7caaa64d96622298c99737457d7d727)
(pk 8 22 0x189df85a0fdb6d153eee6f3cb735e2a96c2a5050f6967a22a9cb8a4149ec7a2211d68fc273b32b2fdda3d9423df8536e17c0b843cc52964215113d8aa2f95308a41f2a5a329f3442a7a213b1a3d178887a20b37271ed1e9f53c9052b712455a4ecdae5712e41cd9a2f3c5efa2df750b5a5e72a753d0b655085f3f16d76789d48974e53abda49cfaeef2ddaa051c5f5dfa49ce124e6423f98b4fdde2f1b32c6ac917efa79b69212db755689b62a4392c8844c8db224b0a4e44633731264e1498c5))))))
(br 111
(br 76
(br 123
(pk 8 20 0x9e25eb86d1fa4848f170cd67e99b7ee12f5c37ce3ff19e6458b5ec38cde6e5d468fd27986c356b5e93ce75e9a2c6d3db1a7cecf39e4c34f3b290d658c5d0d56786fcf2f6d408345ec5d16caf725adce27985d3fc8436440a1c8b16d611bd32da9882e438aced92f5d1fa58cd31290e36699336c86d7e8f3cbacba4625bf5a39c09e24799855bfc8fd6fa47fb8ff57d67b99c9eb734e98f67fa6a920a6bdbab516b9c2c7bda27)
(pk 9 27 0x539aa49ac8b613af75dce6dc5ac4b51e7b031e8e944ab3dad999cd7d524c2c5f39cd5d77f89ba7592250724c371edf11f269362691945b551e18929d773b4bbea64dfa4723e2f501c68ead289ef7456b86f29aeb74b649c4bd7505be0747999c16bd59ed70a6a8a7d731b72255ba4c9359c66da9ca61c1997dc845f2579c369347ed8e28b012ebbdcdbe73159c7be9c64176ca1b6149e8942e931c417de0c7dc8516cb4e2f7bd8c93f3a3c87e9ad35667b885a4b332fb8be1a9d0ab72d45c032b21a8b2173dd9eeaf811af6e9bb1135afce8a0b77f51ec8966a77809b3d2032be935aac5aa8b13a891401e526f3adf5ccee6546653af3adc8edb0933be3159d757cacad2b20e49bcf4cd20701bccb4b259ec73cdc19ae6bbdbfc1696416f64251195398e31615d597bc7bb11a412f6cab11bda4a97a049c5e6312227f38774ff7b95957bcd6ed7ad6cb76cace334d4c311ed6a3805ce73ed9a51c2bb42e986edc115735f5c51b79fe9a49e428ac71673812df4979bea2c4fe759f347baed7a2bd04e7b70dacc927b31cab9c6516ce0057afb264a75c8e953e8927677b18b1838df422b60969028ac65bed91d2462fa07b187))
(br 100
(br 109
(pk 8 20 0x269ae9b5d1375cc9de3619331074135e155395e4415bd0bb3436418ffe8af95268fc5b490b9caddb0a1b2ead55c32715bf9a4743cd85bbd24d04dbb762324ff4d25a19934195c336a68a56e22b8f4669a21559e922b96c360b19210fd376eb18b10eefdb0575d4e6dc7a2cd73214d3542690b0fcefd70934d256a9aa9c1609615b4af41252090aca96a2bfcf14cb5a6ff11748250e42320b6bade6f59265d0f47bd16b514c63365726c29b4c99f453569736dcad422627f906b441e989ab56a8ae7699b4c95c067feb9172be63e8d80a6ab2a734e5cf511f762f9a234de8cdf8547214a78baf32269e8d5a85f95109a7f42a3606fbd1e57f48ba211b6dc505f6d14a9cff59eb52dfadda350e3269152acb15abcf21048bf1645a1c1fbf)
(pk 9 28 0x167e97984e4973bbcef630aa68fc63bbf227dd89e5316c5779f3a974ae8f7c643d65dee674783549a48e2332384e5f062f3db13c62c6b5929331d4ab18a79a52153ecd452114d4ee49b77a3da51526b13914cc70b14a7d69d300abe5f0abef49ed15ed735fea8d0eb1212c76854620b238d8ef29990c745637b9a3455ad6a7fe958a9dbe0b8b2d062b409406b2a0b2af35cdf436ac95cb9cdf38b55f49d22d13845de96bf531895f28504a4ac5ac2dcce688698b9ad62a6da88627a1fed077e5fd2ba697dd9e6c70be367389c84149e82cd6b4674cd307fa69bd2062d14575261b0abcd0f1e699a79daf7b80c669c144bdf3c1205b1de6d7ea6d6921bd20d4d3fa05ed19ef13b8c43633058c8e2031f91dd1716dc5131c6397759fe3d348594f26df01b6a2ca54cf1b11726d743b6c363d59e7f8fdb45250a2e07))
(br 58
(br 176
(pk 7 17 0x1af2d19a4e9a6988a10df6c238df4712d4c82ee41763691c629d51609318abea4b68ff7dd3a5c5169f79b6d30b88a28b7bc711939d70086d8ce8b528a72d7210b97efa7e35db7afa2cb4a9dc48bd4dbfa298c85fe9ef008cc2ed4be9f83687198091c5dfa8aefc663c32e4028b0da1c648eb8865c8a3148b8c17db34fbce329)
(pk 9 23 0x17d4aa2b98ba2e9a82b678dc5d0a24794ee78da614cdc139136f5f189af9bf0dc56dcd51693f5cd7fa8b4d5de93f50fba6e7514502acf0a2538f355179452b47bf23ca245ea6e77f6e616d6c469f379a7849e25ea16bbdca736156bebbb4dfb5cf393cda2310b8fa367a54fc478aa148b526b76318d287f6a59fa6a726c37469b775efe678b3d59ea0b278ab285342a6a9b02a3c8f3f5a87f16a76318fbdf57a15396a9632679e2eb54d5445a932cfdf99e4785cdee249c926c57da7261777975be3753acf6534fa8b77512e2c66b3f9c8bcad353bbf48518bb129d620e28a9cd35be904a49cd81297e3c26edd27a40ecbdf9d4eaf3d2074d8ab011fadd0c69d95356d5a2bcd2b45b16fad304f4e79989a60ebf02958c9b7d3605478f412b18dc55add4597e11fab6ad5399f3655c5af216323aaad6d6edf46602388cac4931969b28a6234622213d38be5105a2e4887ead72e91ca20228ed88fa5f48b1179968c4a55d727510d89e0c6ec55acf45af4afa6f0a35bd3922e80544b72962112f83eacd))
(br 84
(pk 8 21 0x15678bf0baecdee221504f3748d98d9acef3ce6b6e3cae2bafc1b973c579678a5062dacd626beac9b95317749d126c3945df86f574cead554d591564cfdb0da9da48bb1fa0d16b772469f9b59dfa0d7a7f988d8f4ff35c0d94f6e7779454e689e880ab516324cfea2ff9e478711f76b4e88bfa45f254fca5ce8ac55c3aa7cc02a2691b7d2b2517b6d2826419ac9b9b7aba679dbb298f466d4a93)
(br 88
(pk 8 23 0x79edbd4be371e8bfd2ca17ea2370aa29aa7fcd8da9cf6296952a9c0edf2be2f8f51765bf37c36ea378b1e28859ae42157d931f7614754ff7797c36238382d4f533bf0a413d2926eb147389e548b63740e7fc58445d45cd8d3d5a99f46c16a734e3cb392059a4f745eab682d449af6a982b240e5fe8d174f6499e0d3651efd5317d24143f174554ada873bf1494b5322e4d7a0b294bf67866fa396baba548ba3118f70e09fcd4ab3966bd0525f54ed47bc3974ca7e8f2b906daa9a9dd569343df2e2a9db26b56b96a2c7d151badd54db58523fa80b16a57f8f47b1bd380e43bda9413ed1e90e6e49d396615d5917be6bea51b4d4bf0599)
(br 86
(pk 5 18 0x1b9add9ed243d40e32036d2f83741dc96176cfdf368d8a3e7a9d165a05367e5)
(br 79
(pk 6 17 0x1df53016549cd77edb4abcc50a0df7ef45e7b46b7c1bb50c64c925ae90b95969573bfc28fea606fbf2ac50a6fa62d927368b)
(pk 9 29 0xfcd732c59fefa8f039e6fb717b6b625c926fbcb35e9255cefd7e174d4c282c6e8f0b8a6598f56e990b38484e77bfd24532cc62f6071ea3cbe167bfda5ec0e0af78be5f8dd1ec6055fe647a4a92c9ed7091ff3514f59ae3f61527be4d9065e92cfc64aeb4dfa98383dad5ea1480d590030efa159a4f05b6bdb6c721523906361ecce31ecfea60706a1484e7f8b63292033a85b68ab5ab6c2f935f48f1eb54999dd066770b01b6bd83bfd2e84737bb1c9bbd8b6a9d643993b5e598fc3fd6043bb49852b5ef2e639d6072cd33caf6d491bb3c5d3da4be0c4b86375be579a145b0de9133c17405a56743d9ef7ae3ccee0a6ad4c93d45b44a59e50a14add20d9ded40efae1ad7bbb3ded6b590d75abdccf376df0e8a1c1602036d9b262e0588e956d8880bccaef6b4193fdec697b3702c52a99356bbc366bb51755c931b977a8b7e7804dbd52d0dbe91fa58c5300cfd5924858160ebf17e1514dee3f08525f515eec29c81da5d4165f8b6ef3546ecf5d3cf57ca4cf08b5c95bab990f2e7926d4aeda2d85335d335bbdce0a93444b32b8e885574f79367759f4dec15ca5a50ada8ba7))))))))
(br 117
(br 109
(pk 8 19 0x724b3fb3ccc0a7ff649c521c588cf12393496ebae2ef17ac331c5af15f17de15c4b9b61486b18b239e2d76b6a5c335a4db5992528b14db6fa02473c46cef59855a2cfaf70dedaf5146d964db1b0e3164deb604995ef795e6d936ba060a6c4b8b59122df4b56222d126a58a8af2c526c6b5ef08b9b2ce142e0babba994fc157f8e896c15d30b269add4d8abbf1f91cb417af99c0a927097dc58caee68ace8a57bab4d1e0387)
(pk 9 36 0xacae8bf5db6d46adda2a1cbbd18e7bbacc77643b1c7dddfeb5e930a8bbeb8272fa2bedcce894d22a8f6bccb12d27f73e95c14166bd28c7952c8033fa984bea2adf6d25dd750e63874da360deb6691f84a17cc94be78228f7d058b6eb95f6034517966259969aa6b75ad86f7c4d8f406094158f1782cff32cb37b83abad6d53498caefde2539427554b32fc4d3f36ae9641ef3c1d190daa6530dfda5f32c12bdc06d36f03ad7a716792c6ed453ed7dc6369b64f1b7c5c06e5232f786c2554dee873ed963f2cba953b7462863e8f79b3f6d2bc4bbb80abb82cff59ce45b6b0ee1b75ca05b6b4815537ddba0b297149b16cff32fbf1775ac9c36fb115eb58150cacd56c29b57e87498c85d8e2c2fe6c150ba7efb14d12fd0d9a7682bde572cbaaa6324a6ee1674cda1554ddfc563b10ebbe3f21ad437adee5f8a6b16bb1852db45ad))
(br 120
(pk 7 32 0x4763b19a66b1d41192e8c7c7162bc6c2fca9064dab90c950518f624aebdb962238f74c9c3fb56995334de7a562ca435af7863d3b41e436f1bad32c068f0692fad63ae2ca474d4864195d62d76deaa57d77e9251)
(br 119
(pk 9 26 0x1f67c24b1d4a4ee2f169504f6e036fa9c667da7797f5b3b974533918eb43d24c2b8fbceff3c832b8b50c43a381ab0b8eee23d1f4c95a518e926979ffa23cb47b34869b7898c51e3ef2f9be0618eb48f142f89fc7dfb5dfe911669e93eddcafb7e691eb492d124cbe7dd545018777b5dfbcfea1b00eacf2ecd0e7583dd54651df4785dfbfa1381493a7491ce936db90f4c01e99447758c531562fdab5b1befba63626cafdac5884d58a02c67891d4e8f4d569b80665a549f2d8b6d17dbea72c8cce4d4a2d24adbb5b2d17c64d39324d1ebd06a8a3377557de778b93e34c99690d6f7734bfccceaade7c5819e142e3287164f1c6aed2ed1e0eeccb5b0314c8f6a23b59c84114cff4a8088cf1438546c3bd1f0a8728a9d5901450ff13c5b586d088f9334f4b6bdc37f4f3659b5168f377b)
(br 86
(pk 2 2 0x1bf16d3)
(br 91
(pk 5 24 0x39fa8dd8ab279c9fbbc83ceed70195d276b1bad5a657d5d9e2471651e43)
(br 109
(br 93
(pk 0 0 0x0)
(br 121
(pk 8 24 0xb7eb117d956a0ee18cdabb27c09cfdd484b6c446956d996926ec6738dccb26e2855412854cf49db86e159a328dcffb579e9b074165177b690d6eea5b27c5c27cfc846265ddd6215f7713977ea630b6ca7e873904bbc83950a9415b9b7779b26cddf443f588d9f65a856288d67114fd3cdbf739e1c3373a2ab87eaf9eecb34b3a6b2c1fdabbf1b8543faed35c9ee614249aa2153ff187e1fcdadc6e15589fec6b4235ef78ef95eba427fbdf6af277194bb21adcfb659cb29092a170d9fba9679beb4d94f5a6a4c330227849b37b9f9e62a0ff6ee269317d3cc1293654a88df404ff1b73388ae75be987193bcd22a04c390c531fe33bf426b1fb2c3f25becc2ab1727d824649e423aa5feed8577a7c163dd90cb603545b7da0a49357c8bde2e59)
(pk 8 30 0xbb9442aea9b0d3fbae0eef4e6a6fcf44d3bb854d7222df5ca6592882c2c95dac16fa22dff55d177d7cee7d689a413d56b42c8bbf4be0a80b3bb0aeb7516d779f00b5cacdbb18bbe92c8b6432a34fd5dcbbd56e3b959d7da5d2a78baa7ec431eba1c0a3d99f76014d59f6af4fae493cd856b20d4f13297cb75b0fa268b4f6c2afb8f108e7e9afce953ec39069b10ad453c4123643b5dced4bec93acd8d46eb6ffcf0b62f95f453716886ee6174ae27d14ac5368a2d57c9a0a7d41bcf931a70e5d5882462b392cd30d526894af866158a6cc2c81009b93e85f53cfc4b59dac0a42156b69f238dce5a76a32ef)))
(pk 6 19 0x1774b2bc63dddc7769727b6d6a2d95dc50dc58dc75d51be9859721273e7e6174c3637179cabb6db191c59da8f3aad7bc0643)))))))))
(br 102
(br 161
(br 180
(pk 8 28 0x1673dd1a87b0967024719085232e835af0aac33d8fdb203ee105ae61a388c5dfb1a3af81e6588e2d7ad634feccd39f47a6ea5256c7f6712e23b6de70e2e98261f36b92ed58a666689fd7883320d3fdf6c301eafbec2a93c9ba63f61af5b3ee2ea6eaf508044186b644ba7f2dcc234b01a60cd6cfbb20af761544ba8242235eb0c53036ced6470bfec364b035416190eb999292b6d32123b6c360d694dd79e5d346a6fc5d0d72e4dd30348d26d7b648d1505e8f6ad17df883a563533d6a63b9749586176b5e9679b1069625ecb5f79f13)
(pk 8 27 0xd11ca6c107cd27906d623ac5b4667b6f8a69f7be9799ee2e2e816b6d6f9be8fa68702f3ab76f9ec536aa4e84068b8780d177ba1cfcf74e95f44c7a7b49636aa5db7c847e5f32f6c238b84ed20f6ba746c9d21a98c802736b8b32afcde26b4c96fb6b042e886955317b0c5320c55b18cb6e98c6d68b92da2ab7917e62493e55e96d7b174f6cb369ecfcd545a79537b9ed7e69cbf60cb9a0242c632a537a82d7885fbb38b79a78975bed7359f8852fc7b37a26c1212ffec689bcbef42e6759b84836bedb4eebc1ed70a8c3efa4d3465fa581ed20790a68e6db36fcda4cb08434a61dd473c49b4645815bbd79a46dae2f14bb775a471196180aa9b275f193454a69c82c74958265b3fd91644fecf143b5d530d8cebd9))
(br 121
(br 119
(pk 8 26 0x355b3147466aa68983d4e5d320d4a8be2359d46cb3ed5f0d80a1dee28d35aa9ba45088a4d7b698f28a26a7c606cc7efbbf09c888db47a2f6384659635cb85f92b3c8f23fcd17ec68557d4fd42f10cd21a4d367de36979eb4093ef6486955e88d465b6a1e9962cbdc112f6bcd6595bb7b8e7148ad6cef7a95366d5e792514455e5a95e9b898445d8a5a110f0d59c750d4b418274dfa8cb7e55251ae8cc46028759c9bcba545bfb507a8bee2ddf11a3c050e5168983ac0f23df62332a319a1dee77f1338914be5aa6a9dbed2ea54d8b2d7913f72261a124dea17a125bcf0ab9)
(br 175
(pk 8 22 0x4c8f4f9691e4bce97e26e0adc131a324fb89a3c8bdf8b7b2275b2dbf04acb07b1a5b4660abc45f725d5be5ae775886c5904a5f94a9d176349d5a52cda0c2da523e753e6cd271e8838af7c672ef604ab7124c709697089e2f4f97e9d20cf6b16353769b22db716d3edf494305f1e5e889064f3dad44d3e6cc53a84d2422107858f7db67bf045a293e78d99a2cdb9dfc949bb5356231593)
(br 182
(pk 7 18 0x8f5bbabbf278d5b72d9d7d8a5d58a5ba950617c4c2a20f69866c57c2d95f7b4544de7a756e037049e89a2adf974a85c2a92c991e8618e3df09680bee6dad3a4d422705537ab6ca50f1797f95ad820260cd0b90606b62b385459c2c68145e876d21ef982b3addadaf95e63a269d0b93cb72fb5)
(pk 9 31 0x10f37a906750d80935e780a1d0be0db9e2bfec47a53241b177c2e1192e30f998e9602872d45ea06a2e4aeb069065d0a911a5e7847ec68a5593e611b2ac9152b0df7d5b7be9d3df7e31c6389f177d714d6338839cd2988afb017b8b6c6c7069752a57d961866ef543ace150aa2596a6855ee4185559d0e8be62ac8a2ed118e49d92260483438c7d54a968b6da17cee196c70d9114a86d5e4b014393c03858fbe57c155a492da264189c22d90ac952602a28e4abc86176374efa558c84cb14cb44bb0ed4da9d5a85cbc2f2ce4d8779e0d22954832e92d6a157249110aa2a7cf668a67a4ab5e5c75170bccb3ddb8e790c12a4d6a57cb26b1ac86d52a25cb76415173588c85478c9f8759c5a854665a39ec8bc1a95df2dd746bc53528f5d5f65b952cd54f8c7ca9d221f85deeeafb32c46592d4f7c116cba93165c93b34cabf0f02bdf9060505f730aa1d71529ccebed34b4bf6d3da4ec421011fe504a2cad5b4869314ccb179ec4bd99b))))
(br 116
(pk 9 27 0xcb3e2596a939422afa683b6e92a26652dd24552a492f112be9aa251b09067dd8f63cb71b08b297c1fc9f3cfb18f15adbcc84ca8753b5911e6c7398cc8bae49d1c222f95088d861b1d6ab3a38685f06810353eb5453546d2ca304aa638bec1e9a138469adb53b1cf42a78a9b1f59a24595447c30b8bcd6c89ac4bc1635145eb7304464ab62bbe518dfa3358a92c12c6422998ee672a9c156486b742afd8442b345e4fdbc78159f8a4f0673fb43c69c3ab50158f9f9d326f99603213cc44532584e3d1cf2137e695f6307fd88f1436de14a89a6b1c9f0fc12582a47b1d6a4b49d15acc90647cd866ce59c34a21926e6b78bdc9be26ac75ab293385c9311eacee4df3c9a973e6f27d36db1106aa91d9ab60796fe65f8cd274a9c889352cddd56c339dd374de214721a31b1dd5269a80da47bdbcf97eac90ea091c5330c35d405a719ab266a612c4567326ff3c9bbe5288d1eab2cee93b7de7889ccb75a9fa262730496b504bc16bfcbab2df31e7cc156de7a4e222a0c879bda5591cd1341ad)
(pk 9 29 0x16791458c53f277bf5b8eea6783aa704c8e298be332f7552e98e425ccbd8d717ec3d2123b5edb5e9a67f4634e74a29358ade27b5365be9654796ad5aa0a9d6696eea09c8f34ad638b292cd13c8544c4f8a6b30fab5eda9a8b2936b8ade90679b5dee0d23885b89a6d408dc66854bad68aa36da273627c9167ea0247d30154f13a671ad68d75a38a6ad39a9209c661213d69091dd0e4b015e9b36bd1a9c4f1c42a699489fe61b13ee287008e3462133224d04995ffb66b8b77ae51c41af38bbe6a8c7b736c44ba06f9cd3bf89b5849eb967c362de1cf3d310a3f44c2a9b21f5ad025a456427ab6d3cb72d69da86a34e8c25c5a445b8ccea920ddff9b6da7349b256ad6530df8725204df479a23a7bdca34b5a99454d46eb726a9ab822da8db6b5345a920d15a634efeba4d245c2233068541504a39476badc4d89cf60a23f7edf9a51c4cea73ac0266c3a260d51810e4084e3334e7d6fb44ead054a5dc9262eda934e0ab7e299c2631af02596442283199bf142e84ac3528bf49be225a33238a6c3119092da5c8546bcf1471cd86b9888c88c016a5536ddf091e8a615210823345fbd60cb993635bc8ad699edb51b1abf))))
(br 82
(br 120
(pk 8 30 0xfa6b9dd7df500927ee90b33ed6ce7599969ca9c5d9a5f574fa0bef0bb25b100a1d6aab0b2d160cd0aefb352a806c483b9859abc531c52932cc22996759d477b6daf659bf52a14d28d7d76a2c4069202470a6f614e121456332cc83252e0cd6b3976880d6a5a954d429070c83302cd016db5e01e6fb885665bb4a3885c2b54a869364da563b38ca590594d5735ec4d7324d74b9941ca559e1222d433bd2a598f555baacec15ba48e786da4132bcb5bc65c2620f)
(br 100
(br 131
(pk 8 29 0x7763a384adbd8c8f42326138b9d69c03efcd76a5dca6638be0445dd11b00cde75a75ab6d4a5394c87cce539bd145f21b1b6df6a629df7084e0d42c018a785b73e0b90a3da88063dda04ff58d1546094f88b69aa4d7f7d22f6532cea032ebdcd7abb5637eb6b8df852bc14d394494916d82da594db35f086caf479e232c7f41537e9718df6a57bac575960e631bded6984cb4d6b934522f75b7)
(br 119
(pk 5 12 0x2eeda03fdbdc87ecd2bc7b79825d5a279911ee4adcb48603)
(br 77
(pk 7 17 0x26d1ec6dbfa51e1bcf9d0e43b9e6a9c09c08296228cd3979a57dc922a3115d5e4180905d652a49ec390d0143a5ded81398f375f0dfd3dd0e69a9e30dd93ed1044bfd47b53dba0311765f5193c20f)
(pk 9 29 0x94add85029151caf06a9a9fe15cffefd46d64f02dbc2ca2ac30813fd23132c2e3469348489908ae8653c338d2a151fea502f9b58c487724769138bcd72380a290854c29e11d6a747b99d8d09c129849fce47710662326585ce409d2b2ce82e099bb295a214aa677661d1a0777b6e8cf93aa9e334b2c373db62e33843bb56c1b2e8bfa3648c2e8b46d39ce5129887dbbb8e553da344f43bb39ea15b0ae130a14f7d8c3c2c632c537f906d61b135c22a4e9fe9b57aa619ed588c7b4f5d4fc3fcdda94d175274524eb2c3a2519a5317648d273ab0a5255cdb49d661391524e4191daccb2bd3df61fb69ef7e1a76d8ce884e4f635b675777dba8a76e36d1ec6cea6a5e1b6ba299faee65b0a0986c5e8953e4752bae5fa02afa5b84cfc6675f6f74d5267fa9d4a3d01a484e9b5dd95d43cefcc2511aeba5f4bb26ddd0e1b3df0c645da992efecda334bb3f0bf8c9bf2eabcc2bb974bbba2d7996f647b085467afd3a9107358d7a7ea949e72610d17a54636a0ae0b84531f8bc12ab29a90cff499c81dd5942e56c1ea55aad))))
(br 161
(pk 9 23 0xf625d8215ea52e94eb7cea7e357bebb97414d9e6fe93da941ca703978c29fbcf68d3f61e357f625c5d35f0a6e865f3cf93af065384ac16acd1f6ba7e84fb0cd38bdac2a4e838ff18af1098fee6aa767304dac611a0fab35fb3d671cf5e5dc136b817a54eb53a9d53509d51f54d5659ab8c6f3d6b0d8fd3b249312735ac2a5da70758d4a2f29c2da407dfef37c7b90a3f43959dab5c2d62f035098455c85eb3d8586515296fc47838bb3a56c3f4392eb519ab3be2b8a5aa60b1cf93e3fd27b49db358af36dde6be955a37085559e579ab3334b54feb1bfee484efac520a4aed7864db9935428accddcf59e8744d3a7303af76c606e1a6fdace5735ad2863575ace6bdd8556f95ec37eec6d9e2c3d60d4d72a966b5395cdad95c1b8223a971ae72f37577a3c138396660b0e9320fb9821a8fc1490b18bbe694caa0d9a4b8b735)
(pk 9 31 0x1a7090e7e2304a2de173a2647e34b7e78359ebb8b7f262bf68b6399864a2b2af09825528045bacd2360d84a9293d678dde18366d3046cfcb4132e9e7a41a6ae945b23ab8c72dfaee0b53826da5a070773c1825b749ad65e738155bfc152cf8a3934d278b69ab5d8d04adbd77c4732d1466f76bb0f78513bd3e5ac3863fdf0a6d4870380825c637c6af7d67c13c4ff72ec6888abd603b6ccf37e945b2385200d1c66d7ef36a79b6dd02eee928131fedf9d53a6ada5a859b4122204678402727867fadd1c5b48fd4c867aa04606a71bb4fb9ca56b0d8584416e75796b15b784d5d23d1fc92ee9ab5b6b1a2d80bc2a7c7a9a88f0ed639eda64b3856d5a49aed9b4fc9baa9d7b1d768df738268f9a0940378b570c533db1a4866976398f5f63114dd546f759d8c85a4cb17449932ea94c309b1cd0e6aebbb5814c3024e3be04d26463d8da39866ad5b6b635ce2bdede01b5c4eefb5c7e33ac0bc6d5490f))))
(br 109
(pk 0 0 0x0)
(br 90
(br 116
(br 44
(pk 8 26 0xe732a1c07a91238adeb0e6de5b8a46badc87a992ef241047a9bc65716d8b6a5c52ff40d1ccb310a0373bb323dbebbb6a285dccd13554532976bea44030ea6db6f7938679dcea658f72238c824830588f6e9568d61ab8fa2e5c8e0eb1a2e37da9a4def17545b7696d9b77ceb67b1a6c0ad1a3d088745580bea6fc78f64e751488fdf7fbb2bed2fa322ad6e9e8a7c7ac6148b906599b66a570192e01d8edf02a6d8d9406b5513a8cadd0cdf6d23c8b3bb280c64873a49d36c63bb2670db6d1e52e156fa4a4fcec9)
(pk 9 27 0x23df59463f381c075168acb6e9292a394327588653c4745396774941aca52eae27a8cae0af79af342fff44319764ff39cf989e1883d0807cc8b871f7e664b7193d116d621d2216f592f8b6efc1e24f7e110d4ae4730f20a945bbb81916327a4f94abbe5738be4db116c0e720dfa1100c0b580f250528e156345b0c723bdd27ccd0b1e7216ec4b747beac66fcfa732745d7fa80358b2947aaddbe869b6d8b7238c10999131d13064af6e0e8b62f8272109f396e293f1bbe6fa2de283ad2033903b788a06471eb9c29d7cd66419aecc04f77b723a7c8bf6152dccc0f8c22344640c537d3b36dc9c11c693d381d7d538fc06571e8be93b3be5da26a4c9c0994403ef806de344350a4fb2132695130bb68fbb8a335226da972ee53c5d8539dcdf6151e920b2d8de8efa2e29f5f35beddea0b2b4681d8d618a94ee52a68b6c869bb5088dbcfd41bf50e8b01238fedd2ecd73d22fbda40eca31e74df3ad8c9cda1d13e85443f6bcd85f31f6c61488b96f350664cea47b768d075b5a47a070bd386f81229f23a9c8745b71920c63fd1f69e74aedb4d63c4fed459aefa8b04bde9d15df8cb7194f81862860baded497))
(br 99
(pk 2 1 0x18d0307)
(br 95
(pk 5 9 0x237462bd2e80c1c2d5dc3631ef6f35a7a488fdf3f)
(br 88
(pk 6 17 0x22c2edb81d3e8bdb250a409ad51f6e96fb675be42b501d6ff48b8f01b46f7e5108c91ea6cb5de0b)
(br 108
(pk 8 23 0x13a338df6a36d8c2eb192382d4fbed2511b5863f0a4c70d8f4b417b651070b273ed01f0a8980fbea77998d77422a37ed3ff469da03fd3fdeede1255e82d6bac457728e197473064ae225a9aeb5df5d8d4a098183f5a8c9687ff4ab4fb3bb468f07131f8b60d2dc35dd27be1f91630a56e93ad29aa880592a6a8a5a0306e889e0e963cd2c3058cbeb18165900c92b1a7f8f4c6ba9ae0ad4c76798e6b9e035a619641c71ed03b2ec031b6f30e9c87bc2efde8ac6a54eb7c91bfb47efa9e3fc2af69695d4e59e24e3f7c16149bd776da7f0cc68f3f304deb3d8c9f6d2d7983d14cb6f8f47e77b7c7f6782cb23c1b5482832d0b90383c438c552c7dff46b8f164460553e90b6a253c98b)
(pk 8 27 0x565a377c36fb27694a53d0ab03113eb4db9e89f67c036f84e1b6b4f9cbede643b4c18a02beb5982e55947bfc26dbbcdef3ab4166352a5dbcdeed26d0745275686d3e1300def7707bee6904c46fb3af37d96eb4ff8b0cbdf6d01ad4be7385f8b7d1e8fb8b1ee342f987f5b5ee0e7d230562b79f4d31e8b07b580f2ecf06b7452d21ca18f8c0db7819bfa4bb837f72a9c07658b3fc6083b0f690adc274ff787a32f2b583ccbf4b494beb7bcc856e2dd6ed298afa2b2be90bdd3c8b4501953c320d4a7fbcdeec6917293c8baf2409edc5b608262bc90dbcc9e4791f3bf49d51210840f1e1394524356306c0cff5ba3189d147b34d8cd95bfb4b59a8dacbf4f42efd6d2f9ce8b9f369f4cbcb772d3f))))))
(br 120
(pk 9 36 0xe5e6889f559cad95c5372fce8b0a4052523ac7080c220def556599968f7d84a69c061552a95ef75195c83d735c8b5b642903a160e03974832b966d6b3852d912f97bbb0062cf592068d99184da0708eeedb6fb6cb5eb3b1e6b2fd02df53e0372e513c525dfb2878074bfb49a2ca6d3e0ee180b624fc901cf4fbb227916655b36728d7d90f2481945a24d004675c130d036dd9955b0b216db26fea6a03307a8977753a4b7a9506cf5c9e0b6b4dbd116c98e0d49310a99afb5552bdb3478be215aa8b43e139e9cc26257d131ce095b2056aa27851618d3a3cd1226c9e8d1032eeb37da28c1c395355566583cc2cafa61ed04ad25d4969729d96dd17cbb9e892e92ca2fa9b4d37a2f8b26583d441db71b27dd82cfa134abbda586a701f531bb5bcca37a2d2abd58814ba0e864d8c5ded963b5)
(br 116
(br 66
(pk 7 26 0x4d6101567cd8ce0ccce0719018892c1d01b5a1c86d36e310f6d53e0b32e117f040f146961a41b4852d639a1ca991570f58d3e0344fbc33e78f7072d7492de786dbc478f00666c56826fa9251)
(br 70
(pk 1 0 0x61)
(br 113
(pk 6 18 0xdf18bdc63dba7c7a2720de7a7d620f634503ab23d5a2db39bf1e6f9a22e60a580ca79243)
(br 103
(pk 8 24 0x658ee5cb7ec6076d85c7a033287a3cf34784eb13088995bb01f518ead81e650771922c15bb2b7e780b32291848e0e89db6c6b39730303e540edbb0b934f5a234401228f6d9661a955bb23ddc226f83c2e8f63946d76b0788f52cc32b3869bff66fab639abcd2559e626e9157a971ae27570ca5967e172e0e999d140fd2c72cd7744a23c7b192a04b9eb2971e6058781785158e599ae49c3e0b181fac4e2790966d6bb836ce31cc8d141862b7e432595edc114dd63bbc64b33959d7705bcdd63d4c735dc6325c1c310f0c48cd1a36ec479f27c5b8892e62139c86926ae41842c76b60f9e4b6f)
(pk 9 29 0x24e6a7c84ae4b58bcf2cd2a72bbace0f6cf2780d554d56e2cfacddd1eb179e045cf01933943add27e0b1d2a8f63bec0eca23f2e7214be83cb7e5161b3adc95499453e4ce7dd8f4510a7cf0529fc11452bcb984262724a58bbf2e0604ec76aeb9cb96eb1c63efb44fae5d2b6334d75bc5ea15dce8ab3cb36b1ea6be9267c0f770a5165179e25dbe9a8b62e7560c948f5394e47a4d86ce92754b6dcd3adba4aad896a5cac82fd4c1a32a72de2c0d6f12693be5669d2513f53a8b94e06755886c5f89475456383b1e0b9348b851e39864349671dec407d67caec14b542f84c2f118e0e7796cdf8f17cea5bdcf28c2eb240eee04959a70ba1c1e3d0766a7527b5b6d370bb09fd472841f2a196b25a0c888e0a45bbe67dda2edc4aabc4463f996f773ce4a119f15f166b8a033045791688f5277c57a548ed6035cd2560f9e1127a554b89f63d41e7bed16bb18f4880c5c7da2f5493901b1b6d62221e623446bdb8ab3143)))))
(br 100
(br 95
(pk 5 16 0x2d37cd7941bbeb742928867bdb66cdfbd070272465a7ba9b45c9b6f)
(br 162
(pk 6 21 0x22edee663a6e8a67e8b5e52e72d6936510eb98c876acfbd06ad5244f08cddf27628d74d26efe14507b2f992647e36f)
(br 119
(pk 5 18 0x2686ed6fb1d269288c3da726da256dac1d24933a03ad16dbba81763e348bf345)
(br 103
(pk 6 20 0x34163d59e0561a255be0a1cc1c61483d3eac93fa51e2cf565a44e69f3c9bbe34b689de78389a0eb7695d34cf8275bce8d7c1750f6380f6aca17)
(br 117
(pk 8 22 0x14131573413619be0a9bb536cc2a9f6aa0f63844f133004dee08ab07b1d974b0bb187941369615ba43b4c79f4bf7326c32fafb6bb9bbf6177678c768d14d5b16ed719a41b6d552bb5b0df433a8d6176b3f5ca3950f062b2d996eccadd0e8a582b1d2a25912a6cb2b7355eb506d45149a689867bed826e70da591ce4ba7bd89f76786488f7626ba20f0943272cb1678aac3ae3e8ccd7db5c666dca22214050f3bc42b6bedb6a32a92981e5784936f4c360ca42088df4f151996d5983ef34df226dca30fbcab10a7b87b6626b676eb1c8b1af37294e996d79deece28684d2eb1c16a7288f5a5f056a65e32cf47f5)
(pk 8 28 0xc6459a6a6299539294bbdc0442b1cd2a2950bf0e19b8f385328b442213bee3268b83b32bd2c44db43cd18e296ff3ad648fac70692c9b1ee45d5e94e42dba99a27d5e8686c6cccb7f5c422f8297f9a3b433491cfd2e9e69f059093ce66a54b55bab8364463d398692b5479fe0b0d991f7492a47196e4293238c85c1382ca6c35ba68944afb7bf09d55f2dc63d3ce0f6bb5b69c91c26b8209485be39f3409e1a4e1368b94675f6778329b5b91c66583c6192aeea2993dbf149a939404efad3de4d68d4aa6c4b73ce13cc9fe194b4a5b6df14d2605e911ba8758dd47b1911b7beaa77a7d1e099fe6085944170813cd3ef7b6c8ec6d58b68f5551609ecf4a8a4af8d79d8aca658ff0fb1))))))
(pk 7 30 0x4d58e0b6180cc6bbc92b83c9f3275f3c220e9d379f58dde074eb6b4435fa9bc8e0303ddd3526ad9b51a4f3fc85cce936d4fa3fe9966d9d0d763fdf33e8583de795cde31519a125c3eb160266fbb8746f695a4d46f03788ef936a18ef9aa494743145355195c57fd6fb0c865b))))))))))
(br 178
(br 100
(br 110
(br 131
(pk 8 23 0x15d8e4c6edac8e51e34361bea7d4c9b0c49e9c8dee1b324915d27a4daa242c23d7bb1b4f5c35e971caf8de672388ca249e4701c6c84b89fed6dbf5ba139b43ce5df91c9f146141c5cc2a898cf4072242d852d2246c716d1939c259f4efe3f98c8ef46fc91d13041dbee5b46929ea19a3a2e9279142c8f0dc5d3e3d6bcd10c90f56ba6dafb4dab15ee21a11f49088e0d8af6693f8256fa520b3fd3e1707b0a37538f4c1c2bba11dec69d60d2b83b085c3b9b7e7de9c6139fed73754eddd1e91ae90df079213f9e0ee038a57377e6b25b1d3e4dd7c070a496d3679ac2f829b309ec7a9548e9f38e1849c8d9f1eb7d4e5d01f96ea572aa76e4d5894e3d6a70695d67defd)
(br 111
(br 161
(pk 8 24 0x174d4a253bb059ae0e37f5382c603ed80e6608db7af5f18eee3a5adca30aa6225e8d35e9e5ba8522493f1daedb61eb64a53694c95ba753e07555c79a068597747f8138e5d3b27b5b01f6d7326d370c313fe703465ace3c4a31199736bd7513ab09bb05d987128cc1da67fa7c8492336a5af1700fc721ea4744b182eda7eb75727d1e8926ef94466eaa71b9fe2e9db4c7e7f726985f4ddb98e552ddd1a677724d4c49e6626d9567b8d81c60eb88c6692a37b9f8629e50a26eb292a247b7e9cdf05adc5fea0dfde7cf34763d238fab39738f3389ab9299cdad3ae6bdc57ac135cc46dfc4ae8b733ac949d8e5a4dc5dc62ea4b58e29d5b9fc5)
(pk 8 28 0x125366982592bbf25336436e89450da1d8c8e68ab9a62e0726dc81676b896ec6e739c69d56e17395c4e2638baa33115c9d19aaad6e68f4af1c4d1750156547ae2695f0c464942c11d807366c6c481de7c76279689dd4710b936e61cc33324d1d4e5d30c13c90cc5fe7634575d539698e04f313be7ce6224ab91c6237be22efa69084e8702f185c9b7118eb39ca7d739dfe3d28e7cc60abae46491161b57266bc526d86609bfa9114573c939e68e7929a073b5730cc39ae56e64d73077dce6bdb9fe2eccf26c8c5d3b6bbd0b757524f30bd243a28c625857fbb24beecb3f3b98e494ce69933484a69059c8c4711b1902d69a4f449d3be2593c93ee316ba725cf7f85f5bed7f))
(br 161
(br 101
(pk 7 17 0x7f8ff3d07fc53951a6e92f8ba72f04c1313f065cbb7df3ccbaae0fcf4e2634fe6089d2660989d124f7c8a160e17d1d1748f54e4f1c5be17d44c17facf4bb26f8e59e623774f5be3f6ae4ee26fcf9a6511718e6b9b3b)
(br 181
(pk 6 19 0xd27e456bdb3571bb56699bd4d312a744d639fc7ee46271c6f71027189f90cd9714f86d13ac9d3672ec1da69cb4fa97549fb58781ed34e555ace4ccc2a2d649a4b47)
(pk 9 27 0x25239e4bb894592c68cd7a69d71aec2b4a8e697c71c257d98662b49548c70c3b4d23dc1987eed7caac915124d448383dae05a10b98677ec12144c92242d8e1db7cc5a37a8e8a25565ee0b47bfb4c6997edc37c25695641cf4ff0c19326f3c2e7ddb0c9307126e8ab2ca72a368d60aa68e3d69d389b0d98e13c9df0753909d45dee2f937ae92bbf26d44eaff1e9274d6f678dfa7499ca6c7653b49ca4f04dc77e2104bbef71d84ed33fc17d5373e3ee3deeaced9a44dadeb273ccf5e8ecd595f58ae9673142f959d71d8391e6e3fcf4d2af867dc09c7065f1eec12c54bbefc9a845be9eaf61fefb6ba24ba02f4edf8c90bda9f18d3e67f83dcce099c19440ed70664a2b5d3eb70792ed1c2e18a1df065ff8cdf6b944ff631badc62425f24e9bde747f01dc18be0f61431930c4ae0f46a72b7e6cceafb43908c48f1383b83caf946685d9b490d8a17960f23e28beb3c2ad44517f2be1a80e2e373284cd6eb27fadc7a44a3fa89835968d1adc90d492666b6af9c9122f86d26e592f8e1887724db9ce49c168d72c559fe497f6985705cf6b76e277e3af574a14799367f2357aa35d1891283a0bb750c674c17f9549dde9633f)))
(pk 8 27 0x3fdccab3c16315bb2881cae32ef88c1923456307b5c1ccb3f36ea194fb29d4fdb657079be328a2307639200c94381e9d311fb1dbeb15dc8afce3df982283e6cafbeebadee872591d8c290e799404628725ef82d2a91d67c92498f5cd24f3927cc6ef4936b79300e313f21a24847a9a49eaa0232575385dfda6038c5a63119b0429566dca27f9c85c0e638be35c5df39c2c27b3c33cb0cc98c73b0675cdf4f5702c9373b6c9ec700f37be3165b89a5712dcf526635719258af8da9c04d7cb4506e9a205b4cd149839b6a2177f062875bcd2687caa049fe8e2dcc49b4b01c7f3f87190da2f9ed1b66c6218a28fd0e32c67fd695431e7bd))))
(br 102
(pk 9 29 0x1efb8dee7234e747ade435187a17d143df74781f6b5a637a9d51536e5c93adc5bca79d29c7a7626e2a4e7c8f26cf50c0fcb164d8e7eb5b6c6b8a2ed73fc45eda6b1a122f524b6ef65c51c0f0324c128a2f969745e0f1e9eea2031e8c9088da78d1e4d4977e2e1b450f4bdd42fc3229a35ee1b8b61b96f12ca20504a3c074e22a2d4e3b736a7d00f1807158d00dfe7b289686dafac31d82c696ba945bcf67f80c3b0fb5ef4267b8cd4339f65ef1ed71393ab5c3d352191d6e034f10fac1243f9ae2720f22fb9f669151c7bfb31eb8374607bcd35ae9e3df7a9c7a0375d27d24c509c8e6b614a22ad4e23030106d5f1d9170e5ad74fb4915fe9ab2ef97317b5b5c398b69fd7522c5c9bf0ba75ac458daf7105d69f87ffd3bc5cef929df734e8856bcd3db452485d7ffd68d1eb054fac56e6a7dbd0f7f5ad59698095f4993ca2bd26b8268a7c1345a9d3a2734d69711ffaed4fa9d499ae9349236e26afa57c135abbf288f6e293459b20bb3b00974c51def89dfa7d9be826099b28ba8474dbe5d3fdce1)
(br 98
(br 111
(br 108
(pk 7 20 0x125a4d60bef3bf48160ea323c893e4ae6e74ce0cd9e68e99a6a143bb2859a6b490300602894d0a49e8f53c924e9efc6bb525b6b1a68add0a58e699e88a79ef68f695381e493da6aca2ed733447b33dbe349fe4f01c93e887132514aa3193)
(br 109
(pk 9 26 0x11c856cd1f537e8b1889d6a87011756b5f49db699f7122fbf3bf58b628fa38dc7253e7deb73eed162bb8ee75ad649c25124f238d6da5c8eb7dbfa6dbc4366b867ced647449e2090d813ccc415c52b61c0a574506e324365c79c8e873cdac9e0943c9d6e31053f62e909aeffdc9e02d491dc850fe6e3a29a51dad2a829b3d7326bbf4aacf2390ae62bc553b660a4ba8718f38ce98d2ba953c5128a091742aae29504c9c5d23282664a93f9c5a1f72395057ad6515bb4c06d115cd9aa68726f5d2a490fa2dce3882b849774a2caf95ee72d1c76c094f1766a5804e9f323b9cdb0db9d416b96a5926d395357714cf26cc4b8a4fac09b3c383d257d6244b1cf78b17e4857d349267689a56e9a140a8a5bae0c2e737a4ae1b4502f78bec6967eb053a6ba3df4b5d38e0c5f03073bf26ca20349a4aa6a744a2db64f73dc56e4b02628ae8723a48093dadce4bd235a6c8f8ce5b663094a9a22ba5a2de60204c3b9c1c6babb58d91)
(br 180
(pk 4 12 0x44f9a55abd6c474912961b34416daa7)
(br 103
(pk 4 9 0x366622963536db34d14aacf34eb)
(br 84
(pk 7 18 0xd7e2c076e692df4e705ae9a75b39c6c94e315d5f19448889b14dcc9b3de69c1b5e3f23b189c77fa42728517d678146436b9b8f1e0313ddf991f48fc8eeac8f51eda0b0183bb1acf8a116deb)
(pk 9 31 0xd6d5914997392d67b5eaed2754d467f9091c9edb26fbcc722dbea734fd3fc8406139be066934bed30cc522fbf921b12cd2ef3bc524f210180b4cd3efd6324365c6e71204eefe4b44d20710fa6249ea31360ed21b1969ebae64463866648515f516038d89f13ac29febddae03bedc4368a03d89f7725124d8d7f4b5b6ba23d3fd73127481dad8f4ff01b88a4779ae2c95186da6449b45a8de79a24758b7d4e0304ef77392d4e6880d44b7fdfae8275c4c64a5a4fbb798ff538a4ef13ae93d0e43c5ac45f0e0c1c168b89926bac46c6486dd0fa93ce43912e2877d8ba4061b27b1b69f803c390ef72ee921ce243991360e4251fa4db9f5b2790efbb617d6e96eeb9fe0413d88064f3f0d971c626cd9adabb193d53450d8fc6952f711564933f4c738a4276d2d5f45f31c364f45d323a54d14dfb46f7e037a40e4b0493e4b4c885d8aa74db9b6679a28550580d4e1b1b736d23f63212889f1406a734a2fbf26bfe4829d73c8e23e9926d46b83a3c7e9aa344af5a64fd69531))))))
(br 181
(pk 6 25 0x44e9d3494980bcd0e3895f34e7cd3f4a25a7e2ba6db934c5ec17420f178f54e436fbbc8e03)
(br 117
(br 176
(pk 8 18 0x32b482cde5a7d26c5f2c0ee448b9381dde7ae8cb178d4d45e49c87be37e3f96fa0f0290f1605a9f18c8bf716998da628b8ef9cb45b2a676b8baf0643e945954891b92693edaff546329534ef9f409b63649e1cc2c52db3c02c60187113dfa5940cc28777de8f5a9a5f198c2486a3010c867158cfbb564f6432beb8fb130e5a6304ff5ae78240444b5157a57d2079756a051e852e5b56223736496905bee6d5317a3f7c9bb5699262c36697b0285245ba25a624d199bcb895f295f06e8154e6880b67ed)
(br 101
(pk 5 18 0x9b7d4582d6e82e6dbe2f029e0c626f6347aa734668de1ba4db10536787f264dd3)
(br 109
(pk 8 19 0x11eae50be60b07763176cf5cd142babac5f605d83ba4e95ea6d14334d448143644b6e1d17cc649bfa438b0af140cfce68caf5ae2bc5f74a9151c4bb992ec8ed7395cdf689465141dfe824b9bdc4e22105aedb7d5e8be8959e925d5cf4e3ef12c0ffd2cf4ae301388faba6265588893715264302d6e8be5a57d6265050250cb17834ac59369cf399e9a8ef3ecd9e717cb59e08936ae0faebe89e0ce5e14ef3ee3199b71e2938efb093977a4529759e952d7f45af9e0d5e3e898e9b889bc65721a3d4ecae703)
(br 16
(pk 6 13 0x67168a45cd0fe25ae43690be3f47cd6f917362731bce435a9a4106ef2c2bf2fdd8d2b357a72fa41110868b36f74d72f9d3512c149bd58498c86de31)
(br 195
(pk 7 21 0xe77b92da5366ce56abd07caee39c1b4d2a5181ca5cc3b88785450dbbc8bae53e30ae55a2924170e321f810db19248b714def24c980bf74386caed7a30f63c9ba6450317f96636f)
(pk 9 22 0xca65927ddaa64bb329764bbfadb07cd25d8d91ccb1512031100724271eb4b978cca97de7d1c6e649df58ce5cd54d12658a63226b8d92d6fca7125a158c7a720f84e630dbef2c64451497dfe788a644a5128a13aa61b11df5e4add23f281aa3c6a999e330b83bb0a3d26cbfcb1cb9b3ffa43df01f06bf5c73428148e1b1eec2ec280c23fe8ff7c16a702809680c86711255ff73ee943a54468c05327538f5aff39c989cb136c6a3694ceb3cb3e679370a4b79c92d218f4924dcd72cb54e342a185d8d6fc4dc95525045e3bb6b62219ad44a8d492861b0104f0e655521ee33f01dcf42735b3f6369099ee25c65d92d8cd3ae78a46366dba72da24dd9e5a8bf9e4bb24a28fd63ce0eebd6befb4ab560fb198c584de5e39620a66e6b5caf3bdf78e337983ed79488605448791c44231648c41fe50f471fa5bb6491b3bc05ae328f2e23ece3e694ff619ebaf4921f19156b7492dff77c0151797e92c16ef0d90c658db98960622e926a8b07fbd62025abdc6d326d1e1565a436317dee77b83d24de349ae982afeef8af1407cb5d))))))
(pk 8 30 0x10c17c44c51ab4dd7fafb7ba1c2bf9beb93f3ef19f6f062bcafde11439cb57a4af40533dadaedafb71d208bb8de846bd57bcd4e4b3664572458d8ae05ae87d269da12458d3235ee91fab3169f6df841c61b7387f8778a69ed5390ca20b171ef8cc4d215d357ba4d6feb468fba46278a7c36698ad98892ca27e7baddc634c5e14d3ace5df360276521ca62c056eb6fd35392d4aa6d08d1bb71ef60bd7df7975ad98e02f68a8fc6b7392d4d8bef304f3ea721a55bc6f1f8787e5e0b9fea74dadd1c6f1f9e8397de948b9cb9c36aca9d462f438c405bc0c6fdf))))
(br 94
(br 181
(pk 5 13 0x2dd13fa412173f04fde1fdba4edc852aef04dae0beadf179243c8e03)
(br 117
(br 131
(pk 8 23 0x92ae32bd07b4d2747be0c2abed46aec710c81eae78bed4716b89864b1907b5fdc8a32bd3303c366fdb0af151c19d707eb224030f1903e9ab5b0dbc27198877a19eb9b62f180fe315fdc66d607d2cc34739c0c6f7441e2324e9650cefb5e682726dae291e16ac9a7b62ac0b320820f23bed262f0db5c6433c774bbe3866d49e91e3dc6493db788e8ac36da5d9429f78d6a6f877329c4cb297b9447b3522fafd)
(pk 9 30 0x26a6cca5dba9b4fcf17db5c8f0f9e6d775e72b86d8dee71049a1499f148f3d1f70c7e43515a83cf9bc309d358ddf37d6927c126cf58f5b4c4d859bda6639311ae392c3bbda513b05709c3d26d34cca165f756fa3dc71d529a8fc867b695d064b7fbeb89758dd4f66d4982c4e4da3c1ed7631e9bcdf0b4aad5d4f7ac1ba6198e93d2fa26d498f47bd211c0b8bf526273482690dd359d95e0979de92ec128ac644156d3be09b0c552de25d956166cc660fdf7b937ae3f28b4fd08bbe9bf43f94abb7c183c8ed20919830e3dd4463ffa0f6b8248fbf2ed5c02d2909c7e896919fd0def8333663b6b8cef91c36f757578664c335306eab21dbdb4cea93c287d1f956552090791f7c66d21b1eedee0dd69b0b461b7e092ad471e93238cda6acb0bb6228ab04e77f4f3db0aba3078f7671d8e68569e50ef190e48d392017266ef86ccb14b46569f754db6b749346928df93140bd66bfbc3269e82761f50ae7af7dd5d9a7f5ad121b1f4e292d6d36893663b1e8881f0932788130e5efda2babd9be656b7f50ebd6b3f02f697b8cc326c2c1f2ea4dbe56da69a04c3b5b1baa1c586191a2b185a4cdeca6fc903))
(pk 9 32 0x3abbd140aff2d1685b5d821958c05123f8b5e95bb8b6c133c52d7198ebd06ac28fe2c5c8b4da4e90662fa86313c5cd3495c1bac302a6c8ef6e319fe4b398b07722d0adc77ad5adce723d8b1726fe6d356db040b57fdc7076dd473c274dadc96e39b30aad6c294d3969e905fd16f14d3b60919630590ed7b15bdf0f4bc8e0316eb1c5837def34391df484aa4065783bbd83b8b30bad0e1b61859a7ee510058a9b1e1383b8524701b067c3da39df24a2b56b05bccd6068b7f8c73d1717c0356cef9b0ec8a4706a3464d821d81a6af6514f9682e92c70a536723d9e863e36da4d348efa633d119388b929b0a4a2474d5271227e49452725248f4bf713198cb45c84a2a3238be0b01b66b731b0dce2ac8b5a0245fad73d6a2fa6d6e516147a0b1d97827778bc07b4921e1411cf8b1701f536a1986fa3d45496ddf6f)))
(br 90
(br 117
(pk 8 28 0x1f77dae33c33c188dd53757a0fb2eacdfb3c5f369f97bc725de095c99e02c27b5ee6f5d3591756b558848ba766dc612a82d74135abecdc71dfd6f827491e0b2218d9b2b6a75ba3317f7c1626c66748f0b1db5d59614d52fb7bb291f4e383b747bb58ba8bff42e05e3920b9afee476b1161994e0f0a090f718c8fa63bad58570724e38d8a363de438c5147ebd589de9afbc363565356d24f39375c0bd2cab503249c73f3c19276da46534f712ee3c12e0c2c098b813b163027852d758b)
(pk 9 29 0x1fe699f80c636d0177e4a73bfc7ade2fac5a445cfc931eb944db6eea4f538064f9beda9f57048b3f5f593f8e28bdd6fa7ea33ecd15d8dad8656c237e8c80cff539bf4c6b8ab5ee2be22b52d6fa481f6fc57d8b0c644b78a6f8b34b7fe91734d7f9cc6ad31ca916dd0191e3cfae73eeb190446cd5d564d77a93946c6de37c93130a5122e3cdf0337b92523f5eb185239636dbdfe8e68c8e030abd731ad31cd278c2fd4d2a91c53e139c825bfb5cf7109315cf12237b84ed71af24441e9f2d5a825ee7bb7e324e93b9d0da27019bd6b3b350df242c23c1ac5824fc848b45893fc8fb75ae693b239f70a03ca6a55da69f5548708d5d3ffbce6f7ba3d248a64df2326d643fcaa32d1123da47efa49df1bd775858b0bdd5912bb158f1a79b4b937d1c1b030df1567a6b1b4d95aec2b6873d5f59148fc69a773a2f93b35058f66cd4a2c36f71ebaa6afaa705a4b9c1f4facf6517d62d2d7ef))
(br 161
(br 158
(pk 7 21 0x5788c853e13852d7baa824cf3168d05a68b7eae2ea9eafb6d0580b5e3344aa9b18f515d105b683b8393fa47477745bb798a75b02cc75635714af4d51bec9ed6db6d7dcc477366db654eb69bcda63dfb9c5eed37e0bd5bfa29d2970bb8ee404eaec29f79eacd66b377fd123cd9bbf05a748eeda9f39e382af39be6c9d451891df66f34f5b7)
(br 62
(pk 8 22 0x4dd6d1e5175653782d2ab5e00a6e91fadfa15af1fa5575b75a967f7e5babc57494270593b6ea335fb530abc99fde3f760b3b0af84f7df8bb2a94152f241dd066c9b351bb2520fa257d9cbfa2d7a293c36a9b5b5eed37ab14ba4a9556785c574ee3fda34688580f2a91dd6e0f1f8633a07717a093c0f3562eea572553f01d7eb126678af9b067b51eea927f8a52577e3d0bae2ca0b59d81e3f632381e7492de379bb4aa03dac9c03e32dcfc2e7b0151a6a72b52bac4d71273c94d59bb067bf9382f2adcc77eb7c2ca3d754e8ae2b9d8b863627399417d4081dc3c14a48083857cdfd18c262e48d)
(pk 8 23 0x1ad3a68a4c7a7e8f35838bbde4e9d80f165be101db5efab25547b7937e57b8e0f57356e423597a8f68f75619ae8d01c03c59082fab28266b45b6d6315ae7782d354fe31de07a08c41f73925175a92e7eb135d767e111d4e214d4dfd595b6af9840e7e3ddb82723b1a7d4eb55b82c0e99fa44d56e08dc3efa4dea71fe2e34c941d94178b27ce80b076d83d8c2f6e839e1605aeb14980e6ed3b88beac6a761d64a54eff08e2e8a079d5b814a4f6e8e792bcd3a077da2ee795ed7989ae8a8bb05da8a098d193a63e93b27447a7754fb282cc2f6ef79ec699e0a74acf34da9d5bc1e0aefaa64b6fdfc9)))
(br 119
(pk 8 25 0x458b1990c0eeb243e424721d12cd0d809a9f722c1f9392450bb0fc5e30c4173a1535d48e1f2b6ae780fa262a1c8a45ee0283f27a988b0fc90443eb4d23f1916ff03feeb9a6e551b43ef7a30b71ee38b43919d4e41e430181c8e3103f0e15e2f1c983b03ed14a8086de7168aa9a1c064768d1364f51103ba24d05e2f391499f1e0b31c5add538c6f62706a8d354f917680ab5364ffba545f218f4a098e05798f486952a726f7538382fce57636ebde0b81d6e9ad580e47efc3)
(pk 9 31 0x348078b12b6ed607022241d178c8eae6d8723b83f751e80c36c6477b03b662770103a4ed5cdf7576d71fa67889feda9344912d2d773a7cead9c391c36495be322ee6ad6b5c201fdd8d46aca6a75ef0290dceca47438528b0db5c7eda9d3887a62726340a52e936ac445c9b2a92421c5b59ae0bc618cd0727bbf24b4ce9176e5b9f96fce1f9a36691a18b5ed16f8c8879ce01c270b3fdee9ad73ae410a47e9d5a8dda48b7f16ae476b23bbbc2e939c8c70c49417285142e342c07c2f59d524524a68c2beadc8e0ed492cd417499d4cfc205a7486a31eb5ad414b59b318780fcd24eb39093ad89c7ad6932d5718eef0b2d68c6ec99e3b7b84c1985f51df3505ae9ad35de5d9b070d5b5f0a4e19d61c8661032e81436f7356335bab3d3aacc5634d8f5afbf15344889dfe1c998e61bfc1303e4bb13b9c120f2b73495a3268240b580f0e03b0daf9741e3608c5c7b07c62541dad6e9fe420f754396b9c36863cc5dace5473b166ac440fb47b4eb1b5d36056d4d369ddb99))))))))
(br 94
(br 116
(br 195
(br 159
(pk 8 21 0x458899078331275c28e7130eae45e91b8e2aea98bc1eaec6ed7c645e531ba2f70af4b4f15e1f17d82b775213a2d77b0795c7b7f6dd66b21019fda5e645f79c70f86c4113dded6d51c4b507018bc65be1048beae0c6b43c5b7de212c65f6e76543c49d15764f6b1c45603eae37438679db31bc8b366caf6d63d21cdc7bf734ca403378f46ee7d7c225ef4bddde57835738f42c37df212e2df159af9c76c38871002ef487e1c8438fbb9c97b60f391fd3c1b12ce6c68761ab8fb0f835479095f588b139080c1ef139cafd45cdf73bddd42aa24f15883ce47f4f2b805deb33)
(br 165
(pk 7 25 0x274f9a4db178f6aa4c5e39e3744c76431cc3d0277be381c78a3a6f48f512a540e5bb933f93e3344a6675652689b0ceec8997b54a2061b9fa40c128bca2428b1b813bc2ed1539c7f76f23c6d838bf8ed7c7e077bed43febed0867131d0e7b046dfde3d991fb6858b8ab8ac2f19b702e06fb0f)
(br 176
(pk 6 25 0x2bc5df6373d83a9f1db6818e22b882198991e0a112f876b7059fc0e559d62cd7bae19f67a3321d08fc03ef0ad941e4f)
(br 189
(pk 4 6 0x63f5cc3d2373d1fb95dd4f1)
(br 167
(pk 8 21 0xdaa30215607690e6ae8e2b88211e8f8e013f02e8e573cf10ea2c3b0e34651c59e2039f9d122c3ad4a52fb110fb5c52f125193b8142e8901f39a4aee7118e239476a46efb0ac235ec6f399afc4d7605c0dbeea075be890724f16e3a26e70e62b7d88d4c6f9cc961041f449e607c0d1207d2f5f0e32735f0500dcb8e37e3caf5bbd0a6e1cd1e33f645841e71c83e7e42d722d12432b346f1b82e4903df2186e764222471b7971163437449a2db5bdecdf17217de35c77bb5d622fa6c86727b7f00c6ef33f15f1302aab84cfbfe62b05c8602bd908fed4383d23fb718d6a98e2e934dad56e0b6147e0b9db68ab219ed130ad1671db)
(pk 8 25 0xda6d92ce68e01e719118cc47a30be85ae366f025ea0ae3c4f3d1fcfd5da68e76cdbeb764f1901d5c4f7215db3aec32862b9fde71daf7d93c46336bae2d6dafcd2d45f0c031bfe6361cd464259bbc27478f55dab8fc6e18fbf862fca71c51bf8e654dbdd41c0a4f258de8ee171b9a55ddb8ae84aec84c994de4232462b8e67e33f73520385cdeb769db1b91e5f39d08069e27f51b3ca08edff4403b7673c58ae7e1cd1dc7194d4ee2b82b4aa2c6ee399789b60efa9e60777b53a8c9bd5270736c6c6d8dabfbbbcd28e055b816ca0665373bc896fb5f66bfae1f2f7611c3ef31988d271f816736bae69aa34b15d081f47727babec9ddad966e3ae2af))))))
(br 217
(br 159
(pk 9 28 0x1711d1278ab8de5c5ff18afc72b3ae6bf51ae7371c0eb9889050b9e4774b35f598475e1cfec5712d5e9e3ef1e18c2ed92f9c8b0f31999adb925201b96b8ccaf32253856bc9a3c5e44cf82d5d93df69a91cacbdf501283da916e76b82ca247ef81dd45c4dff98965995e0983a521dc7b0358f4a4ebbe2f3f91dd13209aef6e75be18e852bd71498bc3c5b33991f4b912b73cd13b7e948ac7b17c16577d5c9d53e722f609b82b01fa9f9c74a47a3327a7d17abf47d1d6d5fcd6ea3feabb029e257bec9e03ba14159f8f72a86ead80efe39ef15b5980daa5a476d83c5f940f6d81c0f8b198cfb8326f84823d0945ac5ad09c8b8f1685812cf87b33f019aa0a37a520f17c064fb88b32b998b5be9f0184e2f1fb04b30cd1e03b8bc4e381c0a3f2cdb6159ed1e2f80c1e335670a555aa33478df291607bc59464737d9540307969456e8f2cd2a8bc6e635af171af0f17dc72ccf1192205deb)
(br 165
(pk 7 21 0x15cfef6dfb4bb6c51a19aecdb1e3c71107befd80ffdabc7782cbb05f5b3eea67d3986751a0d4ae3f83d7115df5294bba70b80ef6178181f7d0f414c83d6974a4f6a9f1cffabae7d80d6e6f7d1dc38d56dae3ae398cb5ed98e3fd8cbbe3c4bbdb6aabb08e9c65f6d7618e6104046607c0ad55754c2bf735b028209919a695cf1439b347)
(br 189
(pk 6 26 0x6bcdeef0f90c5e1b33d4f8bb540ef503e4b77aba261e8adf632956e3a2c66ea0eaec4f9a27a0a1b33d4d92cb1e395dc9947e685333b0a138cb8ed7756a8cc3573fba54af2773c406476b)
(br 123
(pk 7 17 0x4381d1584e6cd940e332dd8135cfb03f98e5b45783d192aa5da79af2935e250570ff4daeb6e28c1c866853c4040a4f01bed95b4b5fc72071b0df8e0d505463990db7710381f571fcae2b24cbc5a2e0bcf81fea47d7675b7f7)
(pk 9 30 0x2a62aceb2edc73ec254d5429be559e3f47bdb36ca46f6850290e9e2bb6dfc7aa6daae39ac9d68cfa0d54ccce158153edfd53684e136971edd6248f43055c7a8da5cf127d388fd554dd5b5622f44d6e0636fd5c13b7ac4fe02bdb6ad35bca35f1151b9c300c7bfaea13b2f7808c3c7f9bab6ab232a76571c1a051c01e701f6b88c022e3361427539272babf81f6ff700ef9b6d76d4584eeadf3664eef8301a2466a3573c46b87c0465126b999cbed4651bc40bef9765796651bbd1c33ac322884fe60f7282fa9703f821dca257a59c7ef24f5179b605729331e3ccd523dd85c5eeb13f616fd1e64a2572bdb6ef36f5daafb03ba3c15eaae2f837517a2693897eec04af332fb6d6da384719a25298f25ba20ab4bd2e258976e3bd8566b9e9cb9d95b179afd5b7cdf066aed87ba5ca20975cf0ab2278edb09da5f0a19b2b6ca27dd399652aefdc05c9478f1db23b566fe838454651f1db6f71eb5d6e1c70715445af73a2d942383d193dadde0afdcf77203edadc6e17976871b)))))
(br 96
(br 50
(br 161
(pk 8 23 0x935785a158dd0bf291084d4e51493aabb4f07b85b50ae50a0e9493ca21dd36b7691b816e3ed9d40777ebbece5af51999c37f76df875d51bf1c37f30383f5d8787a32558f3431e1defb7b1381d6ea52892265bb0a2747b6fd12d3d43d37065aa5ae7bda37a2db4f60eefbff762dfd88d521392c5c427b0774d92c93d56975aa5db5f38e2b0ba3c5f778dc258a228f5afbedecfb375b80fae1747bc4b8b8e94a85da5503fde71e3c3dd56935c353bf51a09db3c66346e1a64c4e095ec2e75898f76ef04c0eb1490aba70262fed47)
(pk 8 26 0xa5d6f2689b68cccf7fbb5896a0ef3daf35c8c8e07b18cfec9ab5ef11cbe3f76ef0b11dae363923f981ed7d7c0b7793d46426cc1e07f5c8f399c8665f4b12f9c8f190271dac1eaecd9bcc46fb77a8cf34f03a9c8e9bd405a3d5de67883e698a2ad8c0b070b6d5b51c1947139d62c32f32fc381e8a07d76d517a3c22c3edb0fc606c3dae9a8b5762e5768ee126d43ef3ce5351e399b85607fa98d493315d08a0ff44ae64325f01c0fb8f647191d758f70e3da396a6629b7e66196b3bb0cd19f73447c60bd1c46a32145befbc6161f9cef0c998d9141ea37571d34848ad1038cfdc8f789a54457a723dd42ffb9c79a3753945b406d61b02b1816f))
(br 34
(pk 8 25 0xd798ee65539cc162b259bce41f73a6fc63db889bcf1e83b82d37b9ecee44b7b508d882b5716f3615bd11ce0f5395f20ca96b2a98df722657add93fe7b3b999d8d07709c063d652b8de1ba8cd8045e0ab13681c5eb144ad54abab7c2c63db98db5aa80e5763174d8256e7a26e671567a098be138bc1e8584e2b028fa8a42f717cf544497542717f5027576a8bc1f94324b1cdd73b9346b0ee2b655a8bdb7be031de7b5707c06f77ea95ac989335ed5b5110f3758c9)
(br 189
(pk 7 19 0x37a4c9a1923d2273eb122dab28199ec9779b8a3b4db6ff4d6926449d6440d52ec8eb52f0193e038ad6b362dd017be82fb3c406e3b5553c635f554b0dc0fc97395c5e17498560b195bfb8d6c77595)
(br 84
(pk 4 8 0x11e2f933e4da58caeb50acb3)
(pk 9 33 0x6f23d13b5c69ddad5ee42c67a25bf1338bbaa69fbb3ab2e771bd8ee2adad80c21258be37696ab182501b5b07744aead20a267b245ac9269ee4c1c6d80d34e6d633b9cc1d31ddcff7f549d6dd9d5af538ac92d6159c81d8571c06fd52d6c96e743a68f77c6390b1baa6812d4bc450ddbd80c2f24df0245c2925aef7a728520bb0badd3d11d52df0294280bb2db506e8f6016f6f8df07159680dd71a4b570bc53c790826f77504a8b03add05e7761b6d909df6ade71c3a239b8beb751e4b636aa6744c1d6b657750ac5e09455a251bb6773d0187769a37df01d8c0c918f3e2380d46df6771782b6ee78c64b570bd240911ec0e036d0747b36039f508080d1493be0dd4951304edf158149326499b1bf68c74917faa888734bafd24c1c04c6b5da94f8dee95638dfc687cb503f8d018c70571ca23d6b5bb6e7b796a15f39be45faa45aafe782717d885e49f735f1e2f90808f795134fac5e7a4c079b018074e09d69a769277c4592c6bcf5ecfa8582192fb44917c72487ce42b8a01b8e0e0d9f78e0ea9d5e494dab914b322b92207787133fb82fe38455cef0fbdc2b7d80e3267886481c063703e22976a9e315c5631dca6d1c9b2674b3aca99)))))
(br 239
(br 169
(pk 5 15 0x1fab91c2e6f7d196a42b691591ccce0b6b9bc65a944c2e036392e739)
(br 63
(pk 8 27 0xd9f1cc7f6598b61d296f8be61bee3c3ef1c2b1cfed1c4d63cb5afd4fbfba6b26cdafaeeda8d2ccde5a3988d2ad2e7895d1c66e4fb8b18fedd466321e7d88ee5ac738987e363c48ec317c1f6b4f0bc732b94416df691e93cde8b1efcdae0f0d8beebde6b83c1a9e2aca7ddedf4780c1794ca0d4f1e703d27041d22f91ce5e66cc96e76195339917f67d99b5c0fca6bc390e9e07df623ab83dcefe8a6fce45e6dc63a28d78e5b8f5d46664c36b8b88e32337db4b9b995b5a4fc6f35faa2c669669746a9ff6281e3f7385639a1c46d70df2846f6633303f4e2bf99c7ea1997cea9e73fdf7)
(br 85
(pk 8 23 0x472357455d8e783e6673cdd63fecd9b4b93ceb13f44704de20311e1c47a9c968e8701bcf3660995dac7ad7990f7bc7dc7bbf188e3600e1cfc7886d0fceca16e0feb411985f6cc7e6df87704d943744c7fb17238fd62d3503b8251fb7c2b3cfea37d23cc07a4e52ed665897873d1e8b67744cfeca2f07826df39fbc7f6a4483544a05565131782647769734412ba93c6edf6b09383e7819f78c8f3f178a22f553be9f6efc63f65f7)
(br 180
(pk 0 0 0x0)
(br 74
(pk 8 25 0x31fde91e93d2905a260f11ff60647d3a8c03d7318ac5f0df7d0e53f39410adbe3989e1e6850183fd4d394476b8d9bf4812eab5c75fbe6c69b07744c559acf41622de66cf48be7deaf67532750f11f35654a56a7eec120bfdda260f22c3bef9aa8f07ad5941ddfc70679bdb540c373f8f5360eedf3dad595a21b978167b238cb28ab6f8ac89333a5d93c65f66a94d40a0948b779e9f6473f83c6436d52781b5c2ba5f5173ad8c501fd40fe3f703a38317e544ac60322f558ad4fe173f)
(pk 8 32 0x3486a7ab43b81de3cd3cb90cb7e66704d850c6e8dc5a5b550eaedeee747826fb1fbb5a06ac6c7219afc1615132bc5cd51587bf2f8c866ea718e450f7be518d6b7de694b2826f11ec169328b2b7daa4fa4b71dbe5f0e645d672f0eb306e0d9e7f43e07ad03bab98ce649b3391f0fa51c1705cf5a26b23b552ec8f4b191eac4a23f8793cf6a70ca1c2c0ff730bce6bc3ea3048e320f630db5c476973a9fbf976188e7f1569304f1adf077655881857b5018f51e377d7dbab0d94736b2181a8acfc55496c2e9738dc651e37bbc17d6e7656bf8616da879a414eb625982c4707bdd8c367386d6ade4581a85c2d5924d6adf145a7e3a8bf26640bb1e5c376c73fab61b8d6b5eec6ef739128fe1ab0daa035651e6f8ba42b9b))))))
(br 85
(br 261
(pk 9 29 0x23b8e6962149b26dfcd9a9c16ae438d8cc8721727888f87199936fdc470f90fac75f73c79cebde10b441f2bc9dc067891dac6e1e0ac1e3d82b7df51b86c1584defc703e2e0ddf7d48e9e07f387b75424f23d1c350a8d3aa7a1c287bb6757bb1209c8856db661e9dee7ea09d882358a6dac3f48db8f77957f417778578c4bca1fc48bd8cb31bfef6dde54fe0dee32e771ce449c3e6cc36599ca173deefb4ddc4c6f743bec41619f7acc68ee63421ff6cc66fedc5a26bb22dbef378916db448c917eef30f0f6678b550b9ec48275d6f77db9ccc570dfa5edf06dadf09c128c83d1c17cb7eaae033c56a3209bbec4f743bbd3cf37db6fcf34b630f74b95dc4a5d82709b6c3d2384138fd4f765041e9763d69704db6df0aedc15cd80ff5ef05cb7ea5e24fab6d356b39370ddd5aa47b3efaed3bf496e098bd1635f6fd6c7e88e098bf2c5)
(pk 9 23 0xf7d2f6da320992e2b6fe25aa97615f14b1e3a67075354607fbf51edce0ebdc0fe383e17f68770b7e2b3f16fdbe32c3518186b8ab144da8dd7c06db8cc66be3b6b28fe6c09dc3ee38774d93c7ba4b7e32cae7b51857ba3d3713631bb1f9781e23dbf176caf3ccfd8c47c5738af5043c7e4b7bb1fd8b89315ee0eec6db77bcd1e07a581eb3249f9d4bd36cab8ab879fd8a4bb874486c96c6277630192c9e35b0fc54d4aa27ed4689b0d951ce3b6c6da853fb3ba5da1c3246eac1d6cdb3f4d9cb91ec773febc173d819952dc847e9c60f45611894cf1ec627fbc53acbb651f80c24fef50aedd4e752f18def1e9a3f0adf60ad5e4f2cdd49206898b96e03e713cae22ef0adf45f73b2a58c615bde2a2d62b744c863f65739b309e6cdb630bcfb6e9b634d628c9454e4b6512f9f68096281f8911a5519633cfe392a9e2c6aeda5df6446be2b9a114f0563622c937d5c275ba5a2653e1b2a38fa8f9769a22577786c039b25dfb90fb6439f92dccdd11c69df5ab0dc735e1e4d89c662b9700715464b7ba6e83e53b1fbc93944445e5c45c9d515de72c33442fb9e2f23edc733721))
(br 180
(pk 6 18 0x1fd11106b9c36237d539927b0a1bfd9de579b0dd0fee457bf1c8f1b9f8c38d5ee89ebe30fe95d2cfb33)
(br 84
(pk 5 11 0x4515ab968883e8f3eebe89852ff5a4458dafa385eb338fce4b)
(br 250
(br 74
(pk 9 30 0x2baa6976dbf470751601cd44c47ef7d935afc76d8de01aba6d340fa4b13d65349905af9d52d12b5edbf059b7faa9b8acbf4ea7e451b34e30f477becd52fba5bcb37509cd158b5cd394364d4c91eef750b0de13982b33661b56d94fae395caa4d10d83c9bd8579344d8515649b7aaa1b1bb05b4b2b1978877d71c9eaa8f5a45e0e8fc36c6d7195744c564502b8bf464363de33780cad8bd13d63ed95aef6df27b180e6cdafb7e2a26ef2cc9aeb1f8bed40188fd55c2afe8cc9e3f6b3c5ae1b655a8dc08588ab1ba4de7fd110af8e6cc06052798f58082e9c32abaaa0f81fdbf5a8387e6e6dfc532b5f259f43fae4503e335f6bc6e52f5dfb9aa47a9c2b0722e91d63dbe8e5981dd63f23cf415b28f5b659b1a9c2723b4b5e14d36a75037f23c0325b0aae5780a69e6ef4d179446ff4ef694d3bfea2cf1146a1cafc647eb539e68bf612d5fa8fc87478f44b32b758515f1a6a77d380806363f7b83807130af4e3768992c562e7d00d1e92b4a29c77b00c5c1ce3cd88baf194be7)
(pk 8 21 0x35caf904a5c63320eb87f1a95586372ccfe8a5935319bcb4d988df6f725e1f1d1311c47b1cfb56c7b8c96d72df81f3738f2aabbef1f714b3e722b68678d11a379b318ae63e3b685e296bae598bf58d7572cdf6476b17b8e2b77996bb2a9c1ad2949bc93c331c3a2c2b6658e5998f598c2d13226b34e318e6f8e4d7e9170ada1596663451705c0c03ea4d91eb1697c6ca1586d1dfc8d4966cd4ee72bbdc66f34f359f64ffa5aa3c56e4c445fc705f49266647acc334b3f11f8d366bf7b8eea154e3e18fdf4effb0df28ae2b1afdfadce319272ed5b7f4499cc72bdadc72df8565066c1cb161a5cd))
(br 71
(pk 5 13 0x3d9ea1d8dbe6f9cf2898c0cf7a76505da5fc373f67701)
(br 88
(pk 6 23 0x749f1fea2c36f72117c7b8a013e3f5d524c3c8f51199cbc1d1fb6d8d363d650f6d41603)
(br 241
(pk 8 31 0x254a42715d1ce0cd0a3315cc9b7f15ac161eef9da5b6870727809dbe286cfa4795693a2839b3279f67af60e91e0601eb85183c781211788eef22b6cf4360e93c05ae22eb1e8c82caf031702bfa231e86d0ed6b507d1280cfc15b543c87518cc8ffa8b190740339fccded7027d239093c7e0f4526a965112da2ae7d47abc4245aceb08b8ad4ca50ed2a327b5d352ec1d1f83c3fd4ef23fedaaa36dfb4b83a434e3547e2ffa0f1c7d22f07b562b5b1c1c3914c809b95305c2707a6ad3f63239a9cae3f01366d7c60bfb607cfa977953607f54668a0e3732858ae7e2ba115f19aa1e4599f7)
(pk 9 27 0x4cf4168f8a0e8f68f07278fc0432064723c9e6cd128cc7f948b0f07a2faa4500dee4cca5744cbc7f04f949e17078f6aed51584a63c8e57178ac1e030da2ef96a13856025df54c1c5e57e391202fadf078fc328e0ea2c896a93c7ab7629aa6e45347bfa807fa78a3c6e4f38e8e19c66ccca4763420301a74bb63bad57145d94b93d276b607c3b83d133aacc4cfc777a6c3271d358dec2dff3f523b5e0c93ba67278cc968bb0183b87cd791a0f1780627b9e6bc5fbe6a7288ac777a148b6abbb5eec2a92d4129737147137792dee0ee7b3ccfb1e423f1e881a6cef371bfa89e03bfe781dda4db25dfd172580d362f6ff38b5fb94e66b9f407dcf22e97b1f91fd45e73879e7e53cf376904336d91d946e89b18f607044b146730710aea03f1cebdea0b055e7d348f51e69ca929c7ea0323f182e5e43b5e6c1c9e71c8f7501bddaef67b9e873c6cfb940fa7c519043bba80b5f17945e7a6cf1e73049fbeae44de7808846dadadd85cdcff7505822789bf43633278856b956e39f42c4ee7eae11a1e09f18e3b7c3b85c5eea0fe736cb35c541238c81df8e6fc7b192cd54263bb0628aca3278070fb19978ed2e7f73c406034ea8d))))))))))))
(br 117
(br 131
(br 110
(pk 7 21 0x3b2bc54b5c5366856bdf6a30488e091383ce4c32ac6bbefee328c1fee54ef42bfd05b5e4ce474947106cedee33539e29b3226b5252ff412c611a935725f1c2b98cee48bda66325e088ffb348b3660fb9278e89ae9157adb193a22306a0efea3d87c73eb5f1a8f5847d22bc553bcf2854da8dee72519ca6db4e25d7f)
(pk 9 29 0xbda062bc551ac534c9d826d2db2d5254b1e9258f6522fdc7b36ad492c9e324aff2242551b0c57e7119a7dc7ade31a0fb7817ee37bfce5f68d2af86493fd1ec304cc8f595ae99c0302f68cc76e3a3db6cad70256fd63de4a39b0d95c731d13319db5de84b69b8e3b5889714cbdca23d65696b8d98c3c7be091ed355b5825699251ed2fb13b8e79d8994559e27647bdc12b8ed30595498dce337bb6cee4c8f7ffd31b0c5f2f2ab1565561bdad7654324f7cb51fff4ba69f707d382ada63c3ff4da82c3d956d38b025b99e6d3710f71ea152735e28326f15f4ccf036f86f032f15d0c8f00f0dae43d611c868f7dd38c3e81aea5be4944c6f704a2bfd4ed647efa264302578887ae61f3893a6d1928b742c7a510745e0304c36a76fb4d35ae899fe762e1271f247104a28ae936df977180d35218968f69a240693ae247e9458bb7c9bb5fc1feba7d928940bacb1af6499768a3d1f6b28f0d89c3212095625aa28882c8ed64b61a4824130d83f2b7cca862f1b72eb8679c45b167779e9abf89692c4c7b3b9b0640c4347a5bef5))
(br 121
(pk 8 34 0x24fdd12a1d15f6096dad4b7e430ce14ff4cebd2a9692e8099fac768f6430d40d5b486fe267a711ef6fa87012e813bdf1fa81ac94da397494cf261dc0b69589fe92fa05da9d869e371d5c499ded92ec05c79c42083c7602879a18d5ce2d2fe4dde723d75693747b3b0490cb40b3fd8b548163f8b4ed33cff53a8c8ef6a5575921a4a965560d5b4873615d3718b61df4877fb7c6f81e717a9de21a6fe8b85633ec7b8e6a9d616f3a4c46fab5898fe4b0773e8fc05ce99e552df44ca306b861b695ec798525a24a15867f855ebb51fe29853b634945c8f5ead4af46a38b0c36fadf4483c7bfb6b3c4938a3b51a26a717e5)
(br 74
(pk 8 28 0xf6ca016188c1e87636915b4da96fdaea723bec7e934d5e79fec13f7623c789a3d259561df1dad8e63dcedae8f1f9fe0cf489c3b09cff3831eef855eb34a2e0ab8e0c7b1314b9269ddadaab60945a55916fdecd34ec2c945604e778cd20ac2753b7ceea615e55b5b6d4e92b18afc70ed1e0d5597b0ab2f44d748aa71f8bc7a7f8b82acecb34d53a4c5ed6b891db6aca3c2af7cdfd5bbbfa0ab47a26707be517bab20b1e9eef60f8fc3dabd469a3307eb3ed3b6cfb8c8625b58b9ecc07714569347fdea154b6f7dc76155921b283e0f696353ba9ec7bb568530454c5cd35596fd13345d551a56d8905ac767dc7a623e6e8e2092e85dd5fc06b1)
(pk 9 32 0x3b7fe336eb9fcd76aef9bed2db2bcde0f1b225aff68f7502b2eaf41e388cd177dc7633f21daeb5650d9fda54e862827f8fdbfb41a2323becf151babccde1707d26ac90db7e6cdce6f194bb6bb1ed3a23d9809e25a218826d3b588862e6fa3c3bcf3592d4647799fd74fb0f1ae3bc66f2590c7eca78a3df64779a8dd42e719a6b9ce13b5e646f9c57a23653545693b8e89bef58711b0c8b97ba419df08314934735f1e1936f6f737d26267159f60947a2df8cbcc5cf10bfae0adfc2f93a2b8e1fa4c51aaf680bc2a2630a7fb48e8feaa73883742adc7d269c602db5aec6c306e9549fe2b691cdc7288f4fe566ab44e6c9b057a5b62f478e617f19a2510104a3d36de62ebd32827dad5564ab5382efe056f70be954cfe7fa9d2dd412f04562be2af58cfdc735e26ba1fd33d88c2e0a6d5928aab633493ba6ab15561fc9ed5764d45c2fbc45d6d7f827a7928388ff04d131d133f8d315a264b453f8bb49a4f447e0e534fab8eb16353f9e2699ab23769a9f78c8a47a39aa512789d1608560b329f8be47fbaea4dec15b2bec2f9efdcde3dc9a26a70bfb49bb74d74dfe30bfbe17cbc15bfc7bd337f54637fa262e3df5589dfd))))
(br 119
(br 109
(br 131
(pk 8 24 0x1f45d1c09c0692a6fec8ef1668b8e89348221765bf34dbb21849a63da62f473c2512a0b52fafb218b8127f85cae3896b6a3c8647747141058b9917f188fe67d2eb6df6434f8523b4a41f6b71de2e73e88dc84763d269d607c8f0e38d558e780da95723da20b1771cd7d2d352d49347e92242db4ec691380d1f3e45be8ee6c034d84e8ee1d85d26c1373dc6e4b0483e7f7314330ccc841576f761a2446fa366195ce536d62be3048ecfa467f5ab6a6aa721a7dee9549a10876da900c20a52955eb6fccbcdf67888c8f23e911e6825ceb3)
(pk 8 35 0x15305f1a4ec31e867ec961b018f7d5ba6cda62cd52720271bc43ee2bec5d763ea107bb05aa62e789b331dc4e5a5261b0143c59aa48f0eed9143d24cec86c716d26a931bc54286b4980c7be90e2d6eb19148a098b01027183a6a9db99e3ecec12b4bb1b6ce54e6aa1473eecaa466715b2107416bd5b91f26438b31bc4095702547077f5a5cce3713c94059d90dc7699b360a6ab79b31be8f4c6095f4360316d2e47ed83a0a3481247333b4c79b3c604b0cf54ee7399a115bb83115cedb8ff36d01515ce72477d2f805d37ea549687fb118f738dccce976323d04b5bcc85a65aff3ea29a27eec165a13aa6c10e785c75ed7c057b167614885691786dbf73886bb22b95727d8e68bfee03))
(pk 9 25 0x6945e95ba34c5dc5b6aca5d82c65b50e789fe3bf481b5719a63c5f6b751cf863678d087601749cc12b5b0e298deee731f79fd350db55741efe7e343e9430fa76c14d74b4ceb132e207cbc273951a6a3bda09dd43bd34e6d431ae79dc99b41efd6d09d3676c39a5a69210f75c7934b5264ee4d8f3dceceba44436c3024fbf62144443d78c3d69354ece5b76c13a4c0fe939758a22c4e6c2dc6f18b1aa079d88c1f6dd606696f9690b4c5a1e7fa6dd4acd394e5e0d8181ba8b0f9a50c3bda7bbcf53bebab064c0f69179c91cd4e1a9dee427dea4b9a697d9af79b8062f3a98c3e11f1818ab15c3a78908ace332630b2f586fbd669232d7dcc31bef112330111eb6192f7c0fbdc474631e97f3df9c0e81d8a89157f40ee4d44c0a3b0257fbabdd1247c934a89a3f4073e6324b4fd238dcb7540b0d3c343240a0ee4b212d6f884250d5133f91dc49890f98725249d873d73c0d5bf49e28aee29aa6e22161cd113f43c8a07df4f4b5253710bc444c44769551e745274a6e2427428e79f7f44677bf9f6129e234c15681f7f87ad27feae38b358ab4317))
(br 177
(pk 8 35 0x6a9ed353fd94051e4315f6b19fd62a73bf0c1e6fb1a1c46c35b995a82b2dd82427d915711df98253c52ec3bb43aa0e86cdfe277b1782727826d317f78498adfe0ae68ca7c29395a9566a955689a6fc5eb73339db4b83a0947fb555585c963242f6ea21138264fa7186d13ff6853ed1583ba9bedded30ba6a42b77b3678c7f8eec46ae99b060c7bde90e5ed361b4bb4fbfc7bb178269482843d446320eb6dde8ab53833fd356ddf2aaa7cbf44f695a1d85d351144d861b01633c57a420f34c55190d94b4126e03)
(br 110
(br 131
(pk 6 17 0x5eda1574ec6fe5a0b51bdd4ebd09de7a461a104f502f8cc9a53e437d1e97ceafbbe217886c06ba5f45f0ecd3d5ec8f4d979bed213cf8fba53edf392ac9b7f0b91ef11ec5)
(pk 9 27 0x89ea3f4d1c41e3d21344867bd61c190e9e5d3f6b18dd7141fb45c40d64f6e3538d2c60fd6451bd504bda1fe96aaba9cdb8c08707be79bdbc48b943f01a30050a283f9cca1aeafdfd64b49aab0b8f58ce70c7b75f728cd3aa237390d86df1f8c74d813571de8930b5b9ae277388cd73e63a73c4238f1ea8cca4d6e6d421f8778719218251992d360f2e92ae335b44f16515d2ac5368da9de7bdd251e3d0bbf8f6366ae92b8e949443dc5576ca94b5c559d9a669852eb2bf8ba7b17d26d34fa3c13178f6dcb88e0d5f6c6cce0e6c47c59766bb545585d09244b35d0ea9775ac1dc04e4b76ae903d1652db65df04bdf215b999fab288b25ed347b9b3a85fcf1c70cc115e650bee0d75266592e3a2523f7748a921a87350ba4578b916ab349e9a7a9bea260f9e609c4d13f1a56f14f689aab0ff57ea92a68f6d27621023ef04fc42db70612cfceb6e713ed33d7a753b2dfa4ad74f8787670609b0555a522f691b33f01a9fcd0789c2f17427d394c36951da2dc5fd23b04e5e1d8585cd31e06baa6d9f288f55de315d8e6c34d9b3194bb2144c51d8f42e098bc9a1e949a71bc4d21578da6ea7f05b6d3fd))
(br 67
(pk 6 21 0x1b84e8a894292d6b4d9c7439e7c4c53c58d3ff47a451393d3405ee03754a413a465de3b)
(br 109
(br 93
(pk 0 0 0x0)
(br 121
(pk 9 27 0x3a9fc3d5aaf1177a3ce4721f4481ae94a455ad5b63f8f5f634c9abd7a9b127273b0a5559a74c0d6dcdb1d88aa6d98ae6cd3be373864ea1ae18af1b108123cc6b75eefb933f8141d1eb69fee739fa4785644e7f0d5b4867f87bad083b9f4dd7a9b2b20ea3d294d814ffb7156b52df4b6ebb3a8edaa43fdf5a719cbec050e4f73bbde23c42c39e696a9d76bbf5bdc4f4df96bbd559cc98663c973ee23ec99fd6a050ba671f7a853625bc946e3d0e44efa0eac4fb3e4fadcccf6a3d3b0fed15eb55f512d23be25b6b749d0e72fad61f34a3bb0c2c5c55e58bfcd8171e824cb6da5f6c6b727af5f50e697f78c512c393bfa4f4d34876fa7326f0d274df73fadd013ff293e71fdcba8f32912388cd6975244404ca46d30777a622899f5721f596f8cd4e19717536673f4d635d56934fadcfeae5ad89acfa0f9e213b1abb6d75282fe5d6b1fe7d5d33c502e4a0586f36d6ea93bd3f)
(pk 7 30 0xd6c327cd715cd9b6da67e9f75fa1ffdb0a37d2af8bf69f73b2b6b5c273a148eefb37c1baa5d9b327dc41ffd9a79bc48a7a1aa64975f6966bba9d81a9e2043ff70ed1e56d242eacad555994f43bd6789fc2742016dca47f5ebabdd14247d135fb3c512a9bdc120bd3aa7f2d6d5567d6cf188b95aada733632ef)))
(pk 7 22 0x23d1444e4045e6f81277d4fb4e92a5d93fb6370ef194e0a5a69437787647b5c50d9270c2dee7f9ab5d92719e807f18357393d594ffd248595b9a31c93bb22ef8ff09447b55342d8c1eb4fb250b7ba1c43f41dd8544a1392caf4cf5569292a7d8c0bb53f10f503e1dde37b8fdbe72355be727a03b61b26725ad4c7de07f3bf8de2c490b03))))))))
(br 82
(br 96
(br 194
(pk 8 24 0x11d5339be0d2abec6e090e6f63dea8de1c7a234983eefce77f23f9873dbf1fd0c071c4e48e59bee247baec0721c5c66e72cc5fae024ae0787d60391d5da241264438390abb23b9dbc6b44c38d719a275f39570e55cc889328e6b4f1bc535b4f786ed70f0240f835ef01e2e2fdb025e2779ff533575c38a380bb1dd5f088ee5f08eede2bbf84e5adb694aa746f1e07f7e6baa60b6cc0fb77de3)
(br 184
(br 125
(pk 8 29 0x998dbc6673bf31e3c7af63deb8f63158b5f091692a74dea4736c0839b0d04209cadda551c41f6bdf60971cc76bfb831c2d643a3008f643efce45633706e8437f723a28243c0ab0a7098efe6f073183e7418bdc6f8409eb3791c6c1b4d462fb5383cde094b486d63769df3ddce92a246e6bbd966d2a99bdf60f6f86c848edb18f9b9d66d7038bc429c87a0e82d3e618fdb11f248d6df8527f2499a9c157845c33f701c253dc3d53692c51c6be14ec530a2ca79dc628335a58f5e03fd98dbc727be9372c4fedf30eb8254d4166f6b5ba7da7a8eb1ed23d1fd4455b99c8f6f79e3cfc6ce8c76670d9e73e4e874fb053acd428b6c29394d629b344b0ebe03a1a9475cea048f0b30fbbdfd)
(br 75
(pk 9 28 0x477b7517fe81605c2c62efd124709dbf844592b790cfb3524a06d2050fa2e13b48c4129ce7648c28901b4a740b27583df5019bdaf0b95e3d921f1e643f535738bc1609017ba7516f74482f4b7c7ab7464ff179ca6a19178a69d6031bfa83bb7b4ee111c47c2031e9cba9bc5e5fc683de1c691485d62c86b402a38a0bd9f4e6a34d9d4d48606a7a23d380c03e722d6bae8d15c035390cb5f68e50bb54e741dc617c68d6f9bc0648bc17f428b7f790cdcf0de8ef36bc7aefe498a6a495a3759f40b92e122f9c032480d8e75e793a8b397b04c7bc257f1a0e8f69a9bfa8deb47b614d4b446d7c7a72e648637eb074c3d40ee3b7234d6248bb5f1958912b317892f2e9ae41bd3f4124305c1a82c5f6119c630a1a32a69d636945f72d9549f11dec2377082cb41d7f27524ff21b18356137)
(pk 7 25 0x4e98cde86f71bc0aea37ce93a5f3d8dc6f0b589448645df7e1567bc24eb090c527d7daddb7e5c7b18c91af8c0821b791af72b84e0b49070afcf88fe7b9deed6f6ef1eb7cff51b5ba9983a3df1ce925783274250be2c042f8258942fb4413caa4f85f9d3d82de7e907778c5d62d73183a4e344301bcdce8afa471e6f6de176d44a02c2377f)))
(br 214
(br 54
(pk 7 22 0x71dced5d6da34c717c46a7c5fb9e50ab13f45fdecdfb63de36d4e85d845e308cc3f2624dfd8ee71ec46abff7e71cd7f5da859eb7ce6e79e76ad544a93926b3c198eef37b855048088d79e853b89dd6af37bae6bbb51ac535c731df5e617203e9ad6e77f4eca924d6fe61e758842ebd3a6207daddfbcf44b8d)
(pk 9 33 0x6a955a3c8dfb84715886c649ad18dc1e3db79f4fb6b3a1cfbc2e3113b1ec3acd6864f924e97a7f73ce38e60f8cc6e5a93f3cc26e7b0c783c5f44a934fad5ae4318f62314af38b547b083c2ec62f8ddee7ba410c207478ab9268d23a1b545fb9e49f7087253c927e891a9f2d45924ea94ee63ba542fd8caa1cdaad6dee1b07c624f21b5abc4ee13b6aa36a86f73e4b44309ecd4ce90c3bbefc3bbd5920bf2585dfb8ee9079cc2d53793e9e4a313d131dcfeecd14a96fcaf99e2c4b1c21f379fa252e9542aa82234d208ddb4b42e0ee31345ade791e346c7a2dae44eabd81f931d63c63851285fb5348207ec4c3ce9f6d39c5c0ead1a5abb9eb55568b77e37d6d3b9ae55fc070c4b38f2790daa7bb9d629d3783c6c0383ed51ec6430f81de693b1617f59ac5d12a4f208c70de9dcb7cf50a0ddb5a77c689a8e62f8cdce3da1935d544a93478dcc792e9051668831f9f5b310ba67b1a50a956b79f17618b909ed622410aa9abbb6351693926e7abd3e5a03a2cb524994fa2d7765ac6ac5ecfd118d50ad6b56f03fe786ec1f171275f482fe11fad5e4681f2a10a623e8da5524b79a22349dc62954f969cc7f73af))
(br 84
(pk 9 24 0x1f6f30c4319d3d13cbe1e8c67c04bdb7869c693e756802cdfc55380c8ec2c62fb5b2796eb9e35f543c3dbec7858024f59cd4093587becde642bbd8f7f516326fea30941d7d544a9f37b18c49fe707bf87d59b19b37bc94fb99c5f6bbbf35f9cb3398529549e478c649539af735c3c0fc617c12873f70179db39d22e9c495995f0a62f54c728a9c06f76317d3f8413e2b0b187b3998cead27cfad6f6a707bdcb40fc73508b7bd5ea438638c068a612cce62d6901bdd8f5e04bd41e166a85f598d9c58c5ce4d9f3eb783dff209ee3122c629aa2479811562bc4e94ea8b75cebee09ed40623ce7d3916032f9b73e41760beaeb39dc26f35e39be8c809bdf68e751351e74b517a41efd75448c43f5f3aed3583c31c63dfb917af9fdb48bea863f9cbb7bdc868f6137)
(br 102
(pk 4 7 0xd247c717a5bc43ef278737b61)
(br 244
(pk 8 21 0x7337b1bcd0e6a9bdbeea2158837af81d5dbd8739d1176bded2897ea4c6d83d8fc3f5a4deeb9dc0c5d50efb519cd12a55505a7e83f5e7d2cdaf7785c666432d735cd1b0e43995eec8f12d78d3f5ae33c66be63939bf046c49ccebaa355ec646c1cd129ddcbb4846f1d460bf78be72e367a7de7570c4d57da5db5c1e5771fea7844c7accb53131e944a0e99041cfbd7583ba2edd562aac6ed5da516fb73807abfd739ae87076a353b96ad547bae7739f5b6bc9ae30f6a089dc5fe89df5ed6c4efb61b51f793cc20e9bd5da257482aac1ed21b4aaebacd662fe35bd9120e316943)
(pk 8 21 0x1ae6776fc4a741b7b23889337b86a30eb3222fd3d8eb13acfe45d206ded1e3c22ed46ecfdd9e0d85fadfd793ad7c98893db4473c0cfad6d70e75319a4e8cd76bfbcc20b37b4a740e0f019b9efe4ef7f342bc1fcef128f68f1901b118465be7f3780e3f9c931de060eea44c585245cd1be2df5eed31e0d41d06c1dae9a8f48b04a1dee2fc9a69f51c8beaf66162503259c7c511b5e070748f3a6b9a222d99c33a348b7464c1604eb60b8270bcd8f0661df48a8f12478d89d175381daf73f482637587b0bc782c0673c07589e6b36bc4a03b7c164745eb855c3d9ccd733bfd1b07b4a69f49adf16729c257b4b6cb19d07c58290f761b0f77f459ce9470ac624c681ea81615da231588391f3a4743)))))))
(br 110
(br 131
(pk 8 25 0x2cf7ff75d1258d5cc8175dfa955af0aad58efcc913ef1c8af45464d8bb3491ae8417993c8edf38ff5e796a8d2ab5e8a154d1920892d56174cf176cfe5c0b19457dc1304446c0cf56dead270aa920b9735782172856bd75488a691df0c2b82ebab3c5f0aab98bc6ec36ada7e82527116339807c107cd9731cc39fd310ae7805dbda260f04c2f2dd688b8d13aa1a75d2baab1f40f290d9ed3e05e917c34fe375d1efd559d443d2facce4f926127f1ad1768c37f73e4bcf1898eecee57297c3087e8641c5f610da8db60936e3514b4df6d21b083c65d5468926fbf3d9f749691a8d9255c47ae7dc7825398dfc8eb)
(br 111
(pk 9 28 0xebf57450582a14a7002ed7667adfe95387e7619c8bab739873d592753fd5d54cb5f06389c925fcfbaf983ab2df0c13be1c5be1631aeb8e7a2336ac627dc11b8fb1762e0bcee3f983bea26d6ad264a0bdbb175245d6be094fb57a586315b8f7bf9a17485ee7dc117d5323a2449f9ce473870374685d3aa568a142c89c377e77e6335a5fcc5d77e4202237d2853ac94e4fa3337450db19cfaec33261b442d609a2314979e411ba9ce4a5d250ba4e9e2dc66af650120b2bfa7c5a565fede67a256ec5a0bcea253e64922fe770ce266b8b4c96f8d636d6a8c70431191c5121694eb92ee1c9e6fa1451cd3edb6300ed61b8e2e9bb4adda27e85adb6785daa05d8b5fa247ab2b75874e6a8128a33d4ffab1f50fbeda2851b21d6a256ece79f4cafea71b8e78fefbd4eada7e8db8c4eba4190da242411cc2e5cf115f7aadceba7bfd6046eaecd2bc7a68b8e5bd04f76bd1e9339862f3e7176eecb71548fd632079b3cc9332172237cd7e6badb805d89cf4402ef9767779e36dbb485db746a89279e2104661559048e09196bda99ab3397222cd87ab03a9ce57b3089253fc949b3b8b8e66c9a01ea72bd9a9fbf25cf691f96b68bb3622b7c157)
(br 101
(pk 9 33 0x7d72eca8ac6e760dba4c9fd5944aa41237dafe71cd77e81c8ea9b1873090e7e660d18b4ccb7322be1899f3e5b559cf0e35e03bceaf6ecee3728ebe9335df687192897526a090f827df7fab0ae7e0b56c61564f3499e4cfdf170121bb76342cefe9ce70bebac127f56a0b449a4defc1dd5582462a317c164f11a514aa37652e935385c6e93b56fe1f720968c85d5d9dc4f85e6ebcd5a97348d9f718095483f71db63363038e7ec92c569faa082415d183346edaf310e79bf486371cdc72babb190da1d8652f46618e69e3e9cb9ca2e3a9cd161f7f27b9982e718335131e9448ea70ba8239ae81d8c368a310aa7d68cb9e0ba9dd27fac6955aec327ce67d2374c1a32dd6fcaa4122b8aa1718b9750a3ac9582312cf3aa276eaad276ad42ec44fab4a85d82c5796dbe085d04db874c37d573301d2b82edcfd1556517f1f4b3dfd255d170f413693f83b4facd2371eaab1bb239f594d67aaac8fdf855855eac8ed62e98862aaffdd8cbac6c9ab6dc4704cc817cbcfc7a5115c26954e48fbe37cae5171d74120e6b18a7807c1079cb8e3981facfd16b6470ab279b1255719a9c1e0771a8d869f0cf291)
(pk 8 26 0x1adc9d3a0b44d122fb28c4a5c2ec67f0db6c5ed7dab608dcd6930cbd75a49249bd64da4865a7f99ed7c53bbf92c29083e4e4cfd7cb759cb9d73b3cd249838b6291c7a09ed803ad414535e193b8556b6e3b5f373bf1ce5cf24c94d692d5c4cc10d147ccf69289ff58b81e929126934b32482af0494b9fc1e332b98eed7f58c5428695bbd5967cb3dd569f4c91cd3aaac91674876fbe6088ed269e3b0487ab19be6e1bc9cfe6ec1881e315a8f71ce4ae376e723efcd98904074cf00ef850176af4947332dbef90fd04823dd390c066af1cd354e896dbe87e1ed3af7c05d90bccc4d28e22eb9902ea775048c90ef811f4c4821ea72382485b6d3be6e1ffb9a5147a32471180a6b9dee7b9b0920f9a8f7daee5d37c7635d))))
(br 108
(br 98
(pk 9 30 0x1679163f376c6d2dcf2beb1169361506d58c8b615d3fbb6412393522e7922ebd130a2fa990669a221d67a28f01bae135b5bc6fb0520a6b155463da7a4c5de7359bb309123fbcae61d7085b526e950a2896ba77c333863cd22cfd8daeea3d50a6241922beb69f695d30daa4dbff4357e8f7592a904a0e8a56adf4fa2da499e6eee6c680ac2ea514df9fbb11a4f1123a4821549dcd137b5b370aac2d4e384dcf8b697d27999ecf9249029c2090414a1048c83ecf283de07e902966bbac285a0e411a4923e90ad209c257ecf3f76aac9fac0a688eabbde1f16fd904552cf45f39af227230b5ad5aa1dd5c11579326eb627728e776fcb9e458c3678895ed2f3acb5b739bce48e932bed29703ba7dd4ada554d31c24f55ebcd68b92dadf4d50bb5ddb098f33c2911766887caea146eb99c8148c4b7ed744a031901632bcf161344adadd8a26ac78770deb3ad8d2bb20ae9373b807793eaa680bb0539dd5903bc96368252e28507daf4df88543bed73011888a2a776b7ab)
(br 77
(pk 6 17 0x3a924ea2f49fa8b49c6ec0a7dd5373f1a2df911cf02e16aa2c7e1b178dda6ada09ab8f16f1755edf1ab89be8dd93be1eb)
(br 210
(pk 8 29 0xd1d59f574eac106f5c736a44294b98e0e0fb5e696101ed806deea638b7dc901f0c5d5a61ed1a5777c9e3bd6ac6b7d83ad241505b4938493688e7ab0d3f51724552cf3453ada3f07b045d3215432f479724986ddd1c4ca7cba6f989bdab270d10ce0b52313533badee156e6e799e6a8d78dfb9aee3586f3cad8bade61b9706b5e92236b83e47c1438934161a1c1239a48268a4e9dc19a083fad92715667addcd1b86fe5c8d)
(br 176
(pk 7 22 0xdf61ce8662da45ace8796b3e7b5bb27517241d0c86d46c36adf6226446ac80bfda4710740cdf61bebbd8cf6c2e5d255cfa7fbbe9c8b5a614ff5309ec44b45db3ca77d9f74a7c125a0f11019cf3081cc9de030ebacd44f9562f6fba9d48ed26a75c2976097d88a2f545a9b8378b69ea9a81f036f8f1c36d6f)
(br 70
(pk 6 22 0x73c3f4f12383cde3f504ff0c83325a08e60661e0b49867cef3d1f7087c0fa79de5e5a1bb8b1bd83be60a851875629)
(pk 9 38 0xe645827a083e45e99215586df19053b9fa3ab22f9711664892ed17461a387b4d5a794e018039ac7b5d26a7ef61a7c29756ac9a91e9f3d829aca9c1311a68a4de7fd22f501e11355d2f06fc6aeb5da4d15a11aefda7da33eb1878bbbe00b19943a8db471079137d3e4a1bc37646b5dbe6893c7e5d53872524b776d7a8504d4ab6abcffac392ea667279c801edc95381a2ab52d593dd45e5a72ae8b6fb68de49379be4bbe4a2ecaa879a9b9fd5f6505c8afab1e8afbe19e7179693cdf8b3c58668b68dde348b0f81567eedcce13c9345d52ed8fe80c5e02ed26155faa4641e0fb7db6dd8ae6b6a09ee42d777bedce667178fc7aebf57439fd0b255bb390780cd17d89c5732da1541f61f2ed78f3e4b1dc357ec9499bdd406b3cb45edadf56c5d0bb41490773c1f2795b6196b680bb1bb148ba355741a68a82b99cd2417385507daf7a24922d735724d0493ce1552a83edf6195bc823e88e8412a35d1755b2d45bdc1ab08eabafb2d32720fb9c9ac3b7d864686faee3704d26e60852d783ee5c11b35028ddbebaa14c8224bce236493db51650a1541f93cd))))))
(br 102
(pk 8 30 0x36c16ebbdfeb663bb04af29749052a28c18ee0bcbfd115d2a97509e8215423abb99d536c117b97ef1fd3c56e5538faf08e8d24ce60f872edff5d4ff2191a3f6f8dbcbe308df5b54eef8b277296eb45b8574fbaf6b8cde850aa870de36dbfd778ccadc9536936f9cc07beedb524ee1f2df5637f041f6143a82e3c9c5bf3087c0f91aff3475ef92693e87915defa07fd9fe033eef81204d7b061cfa8ad51748f5117d5fc05565133fed6f1f9b68a8984e3888a7d826d32b54da9f0915f5b4661b6317d9e564eafec11b68baf9fecbaab511193786def58df37910cefdfb0a6f052ad5cd5a82362d6da5fdc8c243d604f7e3466cd5ce9b585c963de4d8b1c9149c3)
(br 176
(pk 8 21 0xa71894ff56a328a47f512a9b735d56b863df6031fbaa5447480a12bd88fb76f3af783c5d0726866a7c20777ad22d25348bea95aac373c6ff3daa954f96fe679bb49344932e7974a7c23d8a64e1bd864e9bbe539bc690542ed1270bcf6770790d6bdf89238a54461b06ed412698f10d380f8c8f45eb8462094b41abaa2d2ac666330daea923ce385f06fb93aab30aab75da1ddf7e7def04e5ba5555917a809980ddefbb3bc6e79771af3df55e52fa42dfe14a82555b1991162c25538b506e3f09855f2bca5c7b310c37de3469d2a698b22c25077b1687d9e30f50741eef57)
(pk 9 33 0x26a11677693d1a03448fd3b81dab2df835f8b57218c48e42d747a276c0fb6c45eddbb5b21d58af93bec6cc8f072bf1c07e2c0fedbbe49c88f4fbafd3c4641242472cc6272a723c1243deba133f4c5f380cb74a96e63c7e9188ab6147a0345ed9a247d883dc7814ba3d45ed8a45bb6ef70280c168b5115c1202876cc7bea47f2e8940a63c1d95e78a0ab8621f0f575354a810546eccf1ea4fcedf6771903d640ee7bef391d63d95591cebab3778e5c5268a483a548fe39cd9e0a4623f17d4e07e48f6a7e72cce4af278445e90774780d55b9d26df340627eb3cde070ddaecd2cf9f24ee733c377276356214ed31a1d350aeceee2d6fc896ed54aa7d6a93acf4d2390917d51e031a4ccea7565ae2917d24572b34107c2749c879baa5baac915ae116292cb851693a9d6a43053aef8b122c068bd54eace102b7c6ed3ef3e4cac96f8527b44ffb8eb87ef7962d501b6b29feaca4cc4f73fc85de0347b783c113faafbf0f66adb8d569b753acf5888d79e0a64f84e4c3ce9f309594588df70791d8d74c2e7df1efbc6adb81dbe69847a070da28c7688ad))))))
(br 92
(pk 8 27 0x9c099836a6956cc15e92c44729e690473be60975689d14722a8dfc163e1078acfd11db53e6503ad53e7e32f6a322ed36d5d9354f63d0dc900ebd7bc68f0aac2754cccfb29359fd47ad26d3f0d97537be750fded1eb42292f11ba486a47e50ff57c4ec63fe247b320532dba2eb1c5f11d973bb1a2ef2e32c78f45f02c4a0da3d448fea133c784e0517cc7635a41176cf03f6a31d369223f282ca2956b8be295aaa65a23991cdbada4dbd96b6785f47f54b23e9c0389ceb1e5996ae49bd2e5dcfb22eed266d71192f59dce5744ce5d0f8be26751133f500f27662ef082671766fe9091caf8cb6a9f0824458c9a9b7b1b98d6987653fdefe9d)
(br 102
(pk 9 21 0xe413fd5ec5b6cc73517645e91751d82031a62c32fac16defc72ba92996688ce83fa5a3ddef6398f6babd0796a133b09ef6bd07b05deb48a696aa2c5f3b6be3d22d681f689fdb51f6e47beb4ae2ef239ffd47f12feb6a75141e8bb24f04b56e077a9fb7c9f6d04f95347250a8f3368d44cf16b9d62acfcadbf4f34da68ecd10493388ce827275cea916dc5d27d6eb5dd5de13b4693797e88936ddb7490be8ed715e9ff956a898f4a23cf2cd86d0e32b3f7c77e45de9ad4b5e09d69de7138f147b8cdc66c655d0aa2ea59af38adc60e59bf5b55b0231f956794464223b6340a4f7b17d7a25daa2ed6e8b6d538aaade3cff06a4b115aa6fbf16a6c9b8bb3bc88122a83ef3f4bf81f71c7330d36d2c12f5dfdc48c9e101172136b9fe4f04b696f82b77bf4d2d2f)
(br 103
(pk 8 30 0xd20fa595c5f4bb51b8fd4760b43b54aae3c36316305f75d526f4b5edcb7435aecaf4d247b4a9edd264cef3d67a6d6b8418a6d261b4553b29feb5c24363392671fa7c76291a5970ae93ecbb4ebde07c4387e69c833720fa7917ce278ec88c7592791cf302ca25e9d922ce5ce6422ba22a6ea7c889e6cebc39e269ca1933089e0c3e3fd1c47dbf30aea68aac50aa42d7c612e1fddc71a3ceae02f4b69fe3f4db2b5dab6e3df0b1f79b6d5adc6245f7ba9a37af6fe5a84d829d)
(br 116
(br 64
(pk 0 0 0x0)
(br 98
(pk 9 25 0x39d8f6ed7c96023f32ca81f310390e571938ee4fb54d5efca30163f1e4b1a6daada407eaa4ce9618fc78bb34b95f5f189afc78964f2383c9ba35c718ca84fe721f8e71c3c8e6387e870f85fd703e622bc514bfd368d19f336fd4ac893aa4978317959aac641d690cb591dbbc0e0eb451778522ec6383592320ec791e63d487be5bb8ce7650748e2f9cb18eca25ba7f481f6c214b71ceae3c5249781f3d69355a41202f70738fde27c54a8cdf663a523271078082485de445643e438d189f443d707da358db71476caccdb1eacb70380fae3f1b5a81f2d4eb532f8459287076d53add3969756318946248a442be6be5d51b1241c05ad8a3c712f4a9c161888e502c791ee39665717edc25d4f9c5aef99c23087dae2bd548f22c1f6c876be312d3c8b18e51164f0fc5309ae0e471b24f78b8e330b1fb93c84b335fa81b0fc53aa3808aa495bb086cf74b753186f5c0fa7fd0ae1f4a86cc847f592310d9a28ad29f2180f6a0da5f384f4b12feb6d84fa64c723b9007a95d1e21fcd8e1c46c3b32fb77917b)
(pk 8 21 0x249241dce0afa36dcbe13b5c8bbe53990167715b0792738cb5f17c2f81fef2e1f478e5bd6525c315c336ebbd155907911cf271a4391e04f3312b386ef77e9f0300df4fb1ef71891e272b207c2c9f514664698a1918f3809f6676e3443e44dc868abaaa029bab31d39be0e93ed2ded43c1a3c8bea2fb9cf71b926144e0d82a6d8db4ecfa755bc58fda40d41cea1e47701b6d8cf1512dc76a718a18443fb70b)))
(br 93
(pk 0 0 0x0)
(br 90
(pk 6 25 0x3ded6495ca5c8b8f03c25cee5c0ee672d75f9d5e84e7f3b7501c8b496ea9d1e8704da4fa2c2baefbbdab28b056e3f)
(br 111
(br 96
(pk 6 21 0x72c771f0b120554cba4775c4b35ba6caf84e0b23cfab34d84e724f166360d839fe04b145d0dfb9af7baa2f9a3534c8968b229cef8f6163d2cd7b6a0a4c4316ae3)
(br 70
(pk 5 11 0x9b2580e1f4949cd1053dfadd778148c2bdcdd546499dc96631)
(br 60
(pk 6 18 0x11fb60d42909d2a327fb198e23d75be0d58c2dae1b17c71e2de79ca9c3726692ecd89699c8fbd3bfb7)
(br 182
(pk 5 10 0x8f31cf45748f2f914c87f1649be8c718faa363574164f8918fde449ad81632e91)
(br 56
(pk 6 16 0x56c367b31dbe5bf53ae2923d17c8b02a3c8bc2827da3d53b488e37262dfc4a26fb9161c36c645fa68ea8d2e7192e8be138a5951f36636b91fafdb927494531)
(br 84
(pk 2 1 0x1ee9b)
(pk 9 23 0x9c77c9b49c9766dd5944da2954933c7a49664db922e1456fa99dd3df44cce29e3c7b2884a09c575165552231ed518a9edd229923fa8a25f3ab3384cf6ec9331baca8f0b26d3c658f3d916dd26858bed5133a6c16a247a6e49dd8a49207690523c2b85c98c40e2f9aaff5391ecee0ada6a9e899faadf8f68917ccce3dd83e677ea4db926f49663123d36a717daa71c1da41f05a546203e0ee76bb2a6d1692959a2934746809d264d339753597cf099c890dc7abb545f1ccd9abe78f48bd42be5499372585344291eba83829311e781f548f49b5edd144beda0b26e8c7a44a6dab8526c64364f027153f339ab7522ee6d6e8c44d189cf3657e4d6e8a41b92a726f298c624991a320fc48b7ed7dae92055d16ec78cbea4c366675bb142859ce9e22928afbb17e251248a8ee4569399497484272cf5464c2a4c5f690a4e7d779fd4756381c45142779fae78143464d1e50a4d8a4c7279cfad87e9a7b1eed962c63e62bca899c07656a924bf360f92619abf16689364f029a22fa54294df3c9b4563926aa4d98dc48f17dce0a5372631492e9246e250d4d1a8b8d00f3693117558df5b416a27830bfd4d10280ec76349bf3c9b4d79f6e8ba3be4ce22724cd514eee8c797)))))))
(pk 8 29 0x39f8fd5a436ef634d814b1c18c781cf15d23aa7a41ffaaacefea68a4bbf1c4456e39d8fb42a8fa0eae3b0ecd31ee395c84b34d9cea8e53cea7d8b3e77991c9aaa24542312ee9ce0472ccedb59e9b5560b65029feb7401e71cc38c49efa8ab3cfc3fb532bbf3fd2a9aea3b06a9f6a8c748578b8cc6d2ebde075dee7432bb34f7b9c047e0b2befb262ba25de5ae34d3cd7a31448cca4d2fa202bfc9bb3c05f44b63a4c574dea0f1608fde4dc9c960e892790b547edaefc8b56512addf51e77a3acf4fb693daba46ded46df)))))))))))
(br 100
(br 157
(br 196
(br 98
(pk 9 26 0x15e423974a468fd1d5b20a2ec68d04d725cceed30f9ac522f738a56bd2d0625b909e960214db3576d301b9c5ed5909cca8bad7c897337472f5f27a55374050ed6a8d357550d136f2c8b167e25a395519a7c1241bd9adaf3ba2585b8b430a7e611d70dbcba526777e9a8bcaf8126bf2ed42f4191dc9ae01eb08a59072a19a25aeaf2822eedaf5f36625c52794cf3894dd2d115555d87c23ce6ace5abd74374214a4eea8c6951eba39ec68c4a6a513cff335b96df22459abc2df022252c4bd735a0da62f15f374894301f7c57d76c8203eac7ef345b8e215cf6a6b80f1355922dda5b1a2340ed34385d2607e05ae4f28b6c0787519177ddc8312c3e5dfeb9d551780ec26dc3a285c327745ed71ed29470a6861ec5d09f49713ac4b3da25ae8717b091df4e5eb9b7662ab874a2db49dd6aa34dd565552790d3eca0f03bbc5209cd245de99c7a6be4bb712d7efa03a2d55a5047097e3d5556eb45e9bb1)
(br 82
(pk 7 19 0x14d1606fd03e45228f4745fad731af1512f30691c127da9b68440bd8bf1c81e7175cee3a94832bc9e0f9c8affa7e6b95219cb053a53e9d0baebaf34afb8479c1f00910a5740fafc5b00e4168d0348d08db8d5ae90a2f63472925f88a0d2ab5b116e02d614a4873c97e38afdb20c428bd2ab9864898ee73860f75d8675d1dd62f5cd12b779b9d623b39587)
(pk 9 30 0x39786026f1db09740722d8b083991faee72cf4060b5b8353ee9078e48f04c73f0a2833624307aee0e5b2fc076f309ae89b1012970cdeb8ddd916f61a08c5bcf766635e8a4a03eb016af90c040b51653d8ecd33745c5d9a7c04848ff473ac92db96e2935878164977ef667db760ab0d3b34527947962b00f07a5397d5c4bf3da4aa0b9c5bb514a15435c7579adef5501a42f7c214d0c76577160687c0feb059bc9baf63db5c7b6f05f2ce5adc2e2886a8dce87016b22b7c487e8907c6404a0b9c1fd7fa08e04883ce5eb0891a3f195ae57c8a59ac3e06bbdc779a8dee8700dc48503f9c0db1c2ec0accdbb0ca42c2df45bcd2c340d0271df44b4f0129b5e180e77b7d448e6f8fd3a1a3b1de0e867a22941fcf025218149e423fe580cbf3ea75bca361b971672c0ef62e835ac440d4b4d5a41fc2af1af141315f8562432fc9d6f05f6c7eef018c3e5b7c863f4e9260661b97c73cf41ac41c57b5b0cbf01bbc7ef6e7b50d7d5e0f77ebaac94a81fa528bd715ceaa9cac4035a3d2387a0e0d2c4c81a07c322fdc1758f782c211703c8f429f1da4ceadcb13d23fd00d1261eb6f2f)))
(br 184
(pk 8 27 0xd66b7d7f3df5d44fa852510b5c355d98eb8873f4893dfea59f43cefda6b9d9e75dae22107eb144af611dae2f372d25f3c42dfa5c529fd2e2c7f2104836e62c4352a5e17990c91109416bd745576db19825ee728b313e8c68c6dbf888cd77714d7b6573cf17c1abb0fd08255e0b35c487e4b845bc1a6bdc56225ae26cdaf8bd1d4a908350645f99adde640f721ffd38ed7471a81afa8e0b99f837ce2d8512b88a68e8868ca3389bc06326deb23810622bf49065bae8e89751863ee09212e6d641a6e96a58fa96e431472c434e71145b7df5ee4247f330994f)
(pk 8 28 0xe29205500f1e6d7311a25d4126d73e73b339daf27e94d2ccbdda5cde766aec3273f4f67d376be7392e17eb8968ed6d410ad06d314be6d7abb2234feb96221f0e7e989f5ced3390c70a79ee4f6be25dcb7393b856190293710a5b111a59a94ee57b6b7c1e1cfbc6a0f80e5e6f113c51d45049f4c405440e513a5d1a88b7d2dae0e6be103c0cc712d5f1cc55891a9911296e5bddb676615998969e0f9aed2e5e4769f788ed5d189e35c8ff4849ef71275db4168b11475b6094b2bcdfc701cc867af9ee5e1718e180f6fa25af1a9aebb3791c949bc0bcc8bb118e3fe13d8e2f33780c848f535c4d746418b12bd2d3c0f0d3cc1e5e4592d87dd860260d259ecc7204c8e4c27207d73195)))
(br 163
(br 202
(br 162
(pk 4 10 0x17c5d2a4856f361b5c9ea995ea3)
(br 131
(pk 8 29 0x2894fae322b8d74b5111bbf0779b4b8dd5519b96511c433af537da556a09ede520b62e6be903ba2448535bebbef6c09c1cf415f4db90a619766f0c79b7a10cba3ce4cd498e20e3369b5c33ce9507d7ab7588dcb43c9f29cf53c6b8b87a96843207378f5956a11b5d2d7b1465075e9bcbc42514531c428c82df65a0f2195c63d394e2eca58975c749c960b218c9bd120e614a2f614427072d4f8dc84ae7be5b901c8617690ad953ecb)
(br 121
(pk 9 28 0x2580e34683a5bbf3d934fa25bdf2cab12ecf0cafca54d172130a7adc17374e94b164a549a7b6bd6a370f865c816619c82d532948510ce43c1c846e4f2fc02fb84c34de700ce93b6e0382d3a666c8a1992e739dcb783f5d295cad48315ccae8b6a37d4aa52efb652127b6c7e2342aa4d3b25550ae5dd060e6f3da741aa59353adb455ab4b9ec7f530fb41a5936e5266e95134c87d5b1692a4ed8ae8ddab05e4908afc52df5e277a5039c853d2e1bbb57d88572c4f2110a04357f48311ae4fb6e7e71cae2985da51577641aa62bb9e6e1e985d71d3bf562d2094f84e7f9f415b68a5a39ea34cdd6a576f01c2c41a681dd51e33213fc1657449bb2c40e64aaf2c99f2489214e3e186edf6dc9d4f2f1af92dcbcc467441e39fb12e3ba5a35e96ba6be1f024832eccf0098e57d468ae9e39e7176a625b5f14a50bdc99bd)
(br 111
(pk 8 19 0x34def5e738339e3c4a79c08b61f8485c9aa24b5a9f497b657c0f4af37a42eea753ee9920b34839f293f733bcc94a8ba82c09af4e29f9cc8ac5c55c92662f1db69546a41a3a2b3f5c7d711aa64d0fa2824614a3f4128aa989ba50b07d5cfb46296a6640994526d41c2b2a20ac4f36efd4e7b494fa7e0f82dd5c9cec3129db51b66e3ba3503f5140e6ba68a7e62e87caf4a9853214e679d3adba98af6a39d1afd07d3a8a075abaa544216a21595d3f1bb73a60834b348e7cd9a78e6bf98960e17106e41f575c46e99e63a5485)
(pk 9 41 0x3d985651ef4c1c9e69879cb0565539669065701d2d6a9332f2c1f5e8ba9e69b95c4fc4dbd9454b8ac9fc95625649b079a82ba987ee8897850350f24b0aca8feba401d30ad6e16698b9a42b2d9fe0ac974e9f2b219a241cf61fdddcce8f4fa9cbbf5614f40f1fade7415a6b2c9282df5079f9969f4234c1cc95372dbc35e6f1d1e3f09d869f2254799de74cb0baf4ff09d3ea7d242b72f1d54e1e6e4e897a475d703c27751b9cf73392473963cea2e733f2c9d44aa2616dd5dcfc64160a6cb9f109967fadda71cb7872f29f8ba1e8f19059bcf41375cfd7452ee5ab609af241f067ae2ad838629f5228f9a591fb7e016cc4ba9af475a9992757a3d7441e0e17d36f3156927fa9c9e423715497674274f9bc72649db72fa50d9bd8bc6e94996173fc16329f53aee396f05)))))
(br 184
(br 162
(pk 6 19 0x40571bd4d7f699ae7113d5e5187c9503aa60f8fd169489c93af4714d0b178b7d7453b217d916938e2029b8c3891a53b78f37f72390f)
(br 186
(pk 8 28 0xf847753077234b3fa2a3748eed7b52c62bb2d4e6485f6720200b6d1d19539ce1d702b2bbf84fa70bed8c05f0638ba996a765218dd3ae597e075101c7fc22ac837c19f9aedb6a416a77d92c9eaf08dbc00bec8e2cbc0391879535b8db72a995e3f991bb96b779c5a9403f7462fcde4595c53538e7b6d2a0eb708d4784c3712b9e614f3cf9c7fd7211444bfb2bb9d622f215c5138c4a51e07d1d3991c81d97de65db8fd4b9fd0a41bec1dcbf5b95e374f8d3e856584e3d3a140385c73cd129f4b28db3009182facb53ae49ccb324f05c2b32d082f4221e3a7c7afb5c5a4716bc9ef335ecb6dba201652b9b32144927d49b7c7083652bd651290ae215a8f5c6cdd79c6cd4657726a7ec398953cfc4ecf87fd)
(pk 9 33 0x1b7de6da77fb3fa2bc3e52e3fa78ff6e456d8fe6de138e49f6feabd5d2515e51e5883b892730ab90a5c42169dcec739693cd9d4856ee59d9de071ff09de07a71da74173cc72a753095dfc9e9519f994763ae0f37a2ca8d1fcae6145d38ef57857578afef8b72ea63be9e5515cafa32521bd382e79aee0c24abd5d4b92b62733b0a9e928ef0ef4d62b893e4ea515e9dc3c615092765fd32328af4a446950ba8d4e29838f7e37f01e952a93c769dd71f99609216d9a9fa546a2c1fa5c6141df7ec35fedcb4aeda82e7722b9a6a25c4855b97e25d4a047f34a2dde21457158269d1b8ecf464ea501c45bf814e42eae5a158f7774aa02289d82637e587641a6b362bc8356c49cf63f4ce3462e6fc1ca0dfd6ee395b52a83852524e7f11ac735f9525537e4192e4f4b00dd31df7afdddbe92c83458a32a8c80ac48b518241e5b2a28a7de94a5738ea577b0ac4ef9b4aa5112e214db14bde1b3e3fd4e941073094c577665a7dfb1babc379b38f2ae98faaf4e9f6824f12f273e95c9fe638eff2a56486c6fb7bae0b0af840883505ca4a7d2fd84b57a7677b7802419cb6dfca5d531b90a4a3b27a554dc58834b9ba1f81cd7cab72f)))
(br 190
(pk 9 28 0xaaaf42aedcb7a77504ca50b2a6652aa7f094bb960f3960e03b7955449bc0e63c9d3ac31d8cb3493cd39d18f4e69ef44b6c050e73a3bae23fbcdc8a23fb0d5cad98e139bb0c83e117fcb0cbb702ce5de64ec072fc3cdf340b052b7296f7098877ebe95c485d41e658fd3acadb43becde72cec629381d5e0f6feb753e1449716396f3a320f3ccaf34bd5797e03b7aeee38ae3387ab294a995cc2b4de9f27f2bf955723fa7a74769661699b80ec6c2b4a3c129f752118adc6e3f4e978396e6aab74dd2d20c1ee77f118cc872c5681c0f2bb0b93ccb7570eef1aa34b28e9c72048668e5bc4b5780709e6e1823573da5bcd375fd0e76695555612120c652554cde3b1993dce1f16fa6c316c973a71c73a66e1939079fcbc2c58533decde6bf2aa7dfd3a3712abff2c9e57de81e015bdea1d27318b)
(br 210
(pk 8 25 0x4d669961815a46bcd556dc5bc8271d853b4a10483519cb52e5bda984eca5c607c3893cf1672f04d23f210b825145b6338ed7885a549d17ab2b6d7cbbb02b4d4e891a9bac821054145028ec8b68b0b524193bad46cc10483118aac822369423d7c94b01575daffa490b195550e6583dab49d3c45c905b4d52d15aed6d37e33072102a742e69a28b785de4f2d0f8bbb35e8292234834b43a4d375c769a4e4f7f26b71)
(br 234
(pk 8 29 0x25a67003f9a673f444ba5937e25ddf6ab88cdfdf6b7127b558adc7e513bdd649ed7e495aa4a9dc226d465715bbf96a8c46856332964b84e5a4e4289dcc3274187e9204db610bb483c42bedc96faeea949bdcb7d83df5ada240e32c68b32c12239a0223442907a62eef312ebbb4b52ae2e72d8929bf9a5e10671d58d73ef3bede62f32c4b72520b088522e2934eecd5daa4ccb62fe76692de8c2db727660f8ddaddce1541fe69c8e7826766558151609e582df3c9cb764d542fd6ed76569014990e6a94c324a54b0ad1442906bd3b)
(br 90
(pk 6 17 0xaa577116aa668aa7bd625a37bf8ef53e18b67f929f01ced6e4f3481ae33e9fa481d16770d163f6377908c8256e9f09c0a7f93dafcb01c7ebd048ed245cc61f)
(br 74
(pk 7 29 0x1cb1561bf97a486c6870480a9c64ab0704cd0ad1a05279e62ec211a01d2cdfcb5546694077aa42992d416115a4c0f6b8fc3f7f32d8dad8cc4bdbf2105664338404fb2347f6f2eec5c93949d50f55939a67408f96516ba25ad9ea94f8cfebbc1242c632c386496dcd705629c9ccb0b81d0e0f01d30088d6bc2abbde6a992c64666593d7107a1d273faabab9a52eb5)
(pk 9 26 0x1fdd8074bb1a385dfe62dc9d7ab75041f2dc72fe26ff0c5be1e10788d438086f5b82d774ef16726366a6b866e4641e65a1c9e28f798d9ba9fd59957e0a4f3e77fd30f3d3e73fa2ecc2658260f05d54d1378e62c2eea5f955d5a832724b820aef47f614b13fab35de8a837126cfe09838f5ae4b93cbf69755ecca410b93609a7c73cb5d7097bde15a678293a993cdae4389dc813e90428e19a9e7f619ef3e919ab234bf07f4cc20984e0b4df96856074dd2fd37ce4ddb9b69f2fd3a929ea907b4ba85c46bec2b77a5d287336ea32d3b933b492cbf3b2ee3b3932c52cd8ac865a2ffbc2e3db78ded73fa941e2ac65de156ef3b35e82404769bbbb7504d53070e5ec077f1dae2ea39e09813d3296a6698badcdf1693e5cd0b74d74cb5774cf6342b49526bd03e6c04e46bbfb4dd5555beae68274952d8252e2d8fa07a59de12e0ed6cecf5d26179bcb20d5b0c251f3db5c47f774a6bf79bcf3bd5041fb5))))))))
(br 175
(br 184
(br 161
(pk 9 25 0x1bc2b376b86e9ddf6210da9b5c0e9a81ad781b532a7f60b4d74ce69c372a7271e97ec2076bcaa71c7de171a2b0c6a616e601ffb4ebccdd820b219298f68cb3be9cbcb8a52420b32c0e3d616fba9cbccd7095b41aae491a2d7fb619b18e9cdec29f45b6b7dfc492babcbe53865d3e985669f2d734d9b5fd351960e4c6e9cbd86e297ea5f82dbe074e917657a6a69835f60adec766e3debcc2e303d4ceaef6f9def72501dfcc7b49480f175c3ff197abe6d2775c0edf3906bcdd4cb70646a93b7d7a577d81c8a73ae4b3f80f8c765fd88097747cd4e29c56e7949d0b251d179ac4744dd3a2fe14f37d9b9f7db406baca75c1b85cada110ab82f21a794a3563ef19617ac7cc1c2bf9e2fe59d54ee4da4721d78e8b5642729a9bd8c209cba085fac836bfd94afb6d779bc0ebf9a0823a2dbfc2fb03b5e2152e6b9781)
(pk 9 28 0xe8a52fb6f80c96176bc85d45e118931623ef04d2a9d35f531deae9d0faf4c715c8f1ef0f780dfc0954df746610703eef082950f28dde03012b81d4e5e5388a356a41f0eeab9af022feb35bbc9d0febe347454cff16d784bb9c0ed583e0f06a3b467215b2c9e2782f529fec62c612123ab19d939b86f938ab1781c5345f7827bdac64e8e6145e330a7407b1d71ed3adf1ba9587ccc29e642949c8bc1a52d89aded416d6f9fe2e35359ed963d91cc741116f68ece9fce0c9e5be12c51d17caf23b5b084c66df2775d5ca9837a54183dce034d4feda1588dae458a666b123fdc5c6a996a6aa30695cf108272d48b7ec09da0487add93c3ff1eb779f68314dae4e8081202ff4784100eb11a41bbdbe722981c1f29750bd1cd6078e8da53f397e8b1bb4ee31bb1a956f8a6ea84a34b79cd))
(br 196
(br 98
(pk 8 27 0x1a2d75b90d16d5a257325334a5c2038a7266b09019adae1e6ba5315be6ba4c2e4d892c43e1c7428bc2e09366844583a2b2c93f998cdfd6448e4385317eb32e54898e9ad8c6a7588caae2477990ac40984e59342c84d785643272da093c44db735288e8b4a48512f3012980f94daf2a4ac746f397277cef0f4b2e214e68bdc9b5d12d78c9635efb2195025bbfa2f0b8f62fa3f9645b2c7fa1821cae3ef127cb8a72c8b434ce396077c54c5e290149b7c2e65a1dcf6b7a039bc873eed7b10644e5ef9ad0c430f17b9)
(br 90
(pk 7 24 0x7779de09756a5f629996b792cd20f0c9ae46fb980ff461fd2d139b4dffb3e32d3c4e8288e2cbd3b2751e036773fc274f9d20db91e162de756bab46bbec40388b7c777a65a3a729d0145beebe619cff53b2422d731c95ea552961eb047596a8c767f5de14a49fe138ed62b5215b93d3e5f)
(br 82
(pk 8 25 0x3eccfa4d70c3a554fce09f56d7d413ecd2acb0974222339a1cfd67d6b891ceb843f4cb4e85c0e22470f84628e5ce376b75052a0971ce8a48a6faa5c4ea52b187448a66ae68561e4d04a52a0b8e29b5f798e59623213b33a292e702044ef58462c0e2fb6be9f75c8efbc608e311906420f924f62fa831457ebe4dfd499f75d62f3a986b8bc66cd621048ea749bef79622320c1f496ba263a613ebcdf66e5b774cb014f90d35ca3aef3eed54c34283bba4ab9c24ecd359ad580e42fbf654e490672e4e4d2214f5a2934449a23530481d9672c456efa174952e6d722339da90dc3)
(pk 9 32 0x611397e5f0d219bc2972c4308a5f738250a4b109b9643e67566951e0ed621a6b2cd78e8e5a7d1e6f9a03ad26aa7856e0301d96305157a0e8f394f90b09be2daf0cc28ebecbf1db5987eba210c1337a7c765fb5abb2905af4a2fadc5b01c39cb04cb5849bae2de310d356d7b0be60e14f88908f48e8eadc23140212985d11cc389b275ccaf51bee32dd0cdaf604bacd6762b077348304835ae8a929ae2b0f39641985722d80d7b3219ed27496d50e0f53019ec53396132a7410afa9e770780f8c29282689da752c29eb1414b159adea91842bb776e35c2b57eac14f0d4b9ac96833e815dd53ac1e9320d4107c5b0a64e0960fe1453c6f30380c1faf9adf6cb30c1f30f972522ccb4e93d86c29320c89de231d38e937d5a8109dc9f860549b5c12298f6fd15eec8311a2203c741103bef0df44682415f7d2ae2e391c066583e0f0d30c1ad7494c32207e335f8e898a30c9ad1e59275794b8cbd7ca561e1519066186a280ad45be79295))))
(br 190
(pk 8 23 0x93b5f5c4b59e20244f1e6c38bd5320dde2991d2920d4112e9a2343a8d63af1cb9bce224bd85e7a6a8c448eb1ef00eb95301bd1cfdea34dfbc6117355320df6bd14f9fccc6849d518ec841e37178893a1d81d6cb18e1f561defe4ee25d3a0491c6ea47616ad6242e731a58343e612383dab2189758906ef068883f1d14bb6a2d7a2379b963cdf6124707c9acb87008390e7b353b564241bbc1a224b721ca3a780e2f05f4e4dea09e72fcdeb501fec25decd59bb3bf5dc5f273ecdcb1b73ef5823f673cb2681c3)
(pk 8 29 0x390e8aa7c7d490b4dad88d01ce7686ff619ebccbfa4f04a8c46b887a13eb80906a35b9fefb72f6a7d251e03f5019960a6d7dcb9a42d6dd135ea609e70e5fde7218dd53a0888a5b1698973a26388d6b6e58560f341ed7244a9c95c5411c91a8df8ed3b538e15a776bc72d70adb7ee29f48d6696bcb27a2bec9a12426d0d4facb0a6442ed36b786779f5afb4bf19aa6a34911897d5841fd7380a8c46b969225d6e33107c73070c03b944bed535191119782f1edc92dabfa23049ad9cb5c6ed7d0622a3278e66971a9de8830f00f71e2a0d714d72dab5ba48976baa654d352d46233a31d1aff3845b8ed7df5060f2161449ee2883154714d7d9b96a7727d65a4843ced7dd1518838eaa61f))))
(br 184
(br 161
(pk 7 18 0x69c7a4ed73a14e5e60b225b72971dc79ed989b7a9199b34d15b6c2909cfeda367270adb662e4b22536db33139dd11270d35e6ea431742851ad7e3ba1084fcbcf338e660a376d12d73f07031422f45edf9bd4eda38ddd4a256b0fc1d7a33fb)
(pk 9 28 0xcb449d16569090145ad7a25ff6baa3a1fe4ac47e9d22748cc4bef8ae9bae0ba10bf65a7828dbe957f6414aaa0cd7d9b4b996714490b8ee33310cb223f9fa3be61abd625dae6ce8ef41a27844573f2791d3a03505a9f31bb7c23afe6323577c181d2a3feb890692a9e77144b6d776b98ece8a698baaf44f12ed65708e3a0d4dd70ae69ebbfca43fabb7db69a4f438407f6ed7f30184b4a968853a2767a4a3d2efe06b3aa76dc27b30829abbfb698456e5a132d29295cb2d0bba856df0b1464b3f35fb6e599694de929c62f44becdfce5045041329224b4a973bd3ec3423aecbdd2e1125daf38ee733013b60b37969ed271ec6f220d5c4bf03b2d7a3303708466eaedb7ccdb6352414aa25c6623059ce3317d2afe532f4e3af4ae8947ba92cb4bf610cedcfd3a0fef7182cdf04bcf69d5bc6e5e9bc1af323c1594be8c22c609d651bcd3cc6d4825c884813af51b2b5cd046aef7377e09b7751e173fd3bb6c28fe5fe632c2c174f22668f30747835353ad4b0ade8c95332de8204bcf7cca6e19e337dbc7fd71d1d68d347e73fd988de65a18b))
(br 196
(br 98
(pk 8 24 0x18df642bd5c4d98140643e98bdadb2889614d3db51ad36b70e21cff68141c872f83f8714c66fb5a4488eb85b34d38446d77212758fce70c74873d8b5cf987e4b35c75af46238247e42d74f07b116be766d7bcc0e5fc2928930ade70fd96479be7667b0297e3d839f955da03d297bad8d27ed3c21dd1392584865249c7125a6e909d9a4f9fd1a42ec665909bc0a7ff2c5e148beb153b08e47212fb03b1bdadcdf1dd9221c9a12d7d290763474852c2f4de5097e79c8bc8e89d8c8568276139e78b)
(br 90
(pk 7 18 0x94815a9dfdaf332c46c60e16efceadc76097dade12e1a4f1f63f9a11eb5b847b637e34384b84e87bd25db90de46764d092550c58b78bca4e871cce4b52d32a9799b3074a4272123faadfe8849ea3e7)
(br 82
(pk 8 24 0x3303b5d3adb6d32cb702b3a3aefbfad7a3ada099a7d3bf076bd128e824524d7d6f0dd90b8621c25ae89739964221446b92ddf44b8ff0d6fcb1bb11ac24dd5a678564d3894ba4ee391d7399623485af737309bf64172ce391bf70c8e4f37a829394ba1c4297f24d7b9f5f6b08e85e179bed0ee723985c87143ed35eb913e91dc23ed16899a096bc3378b6e7f3c9ae74bb5dc8e09496baddac774f549af199673a6bec4b5f6b6760ddb5693c7b5)
(pk 9 34 0xfb1faf489d629b8e9519838248e42ea033963249d97e2948ed01dcb2fce476d6b42e497b01b3a7bb713b363b3da781a8963158052f434660e4f5bba8ed254a8078b23996232147baadc7652b69fa55264fe580ebf22c5c7444b8ccf10595b216375474462b9a016dc8512a0a4e61ef85b86b6a9d2752e1a1ce517264da4ec3345178d24a0d56d2b847211bd1cbbd491dbaa3a175c4ada1d27399a9524faf5cb70599597af87b8b24f6b785eeda52fb35a3b560d1191049082b72082f351f1c1cb3f4766e2d0e72512df6b08dbcbd4987ae93cd4ad5410a61f2c131672d75eda94a25d8562af0ce4cb0d26f3b9bf772ef6e6f295255b37de8897255a9263be5a54b637ce57a6323367a25e9ca964a3b37d279635f0d12c6a32b6bdaa926d4ded7d2bce36ff0cc3928d49ea3259c9a9f3199e6df396db66789b7af36e1ca0ca453e104f4a841545ce391e3346b34d9a52435525229855799369621726bb661756cc36ba823b51b9d0fd5afb5fd))))
(pk 8 30 0xa5fa4f71c7f12fe92ef8e7663719a4efb32c5e2152a1a896be8d5d87753db48ed7f36b60de2c619392c47f4fee472d4111a034a4448e6581bb6d789773710c5ae3888825e61179a7aee7db73b34951eac2f3b05f163b6d1881c06474931f3b78cb7d12cdefe2243348b27b5e12ed76dbed1d049ae4229a77eb7c8e78bed5db6ce3bc78d9c6a8e8248ee65869d5bd4a34c34df164f15537e23c739e4e4a98e18b5be874e9963721ccbe5b0f589e4233636b8dbffb61754bb3c4763314d9759ac5a4f7f4590985e6d71ba758ea0b5746154d1868c72a46a9fad94639552fb27fd17144b208b6d7c7672d6db7cebbb5cd6aa0b562f313ecdbd))))))
(br 184
(br 94
(br 157
(pk 8 26 0xfed75b91d1484733eb4835ae422e5f81a7e3dc34846577615ec0da300d3c72d506c587f8af75a9b0b78b79e3b34775bf9fdda4a39dcd5c761fa2c7beb9ae8e03dacf7fa892ada90569e050181fde967b8fc85126f0791d4aef06a6b140b3b26a8eb4dee9b1d91d46ef06ad570afe799579acdc6b9fed12456429f3f90c7bfd219f8edaa5f886de0bc59c8dd44068c966ae0323a5531d8d15c87b5715191eb75a3b1bd89ac9eef6b917624465158cb8eef21a2c2701b696adcde3b08a4ea20b9b866352f22d463dfd1901c64248ea39f5081)
(br 163
(pk 9 24 0x15e4f9a4562f3d806a5b7a3c2bdb71d5e32bd17815730bdcabbec0d1f810081af7710e2e3bed362f9ecec43626a9bfd35d2a88c1ee735d09cab8cbec3f32a1026d82b6cd7132f8e285b135d3c516f1ec1465159ee9fe81d97d6ec115d28d5fa6e26e808dc7eb1028beca5ffd68a3b34652fcfc96420f614d15dca23dcd96f4e052ee99d62fe0387a167f6a9d67d6e698dc05bc865fb28505f55eae25bfadc6ed33e9fc09caf460cd2fd7ab73066c1f0d197b05df64f0df4ce5ceea5faf40ea5653fd398c171bfed4f24128fd6e05653faf4bf21b447b951a67a17d3bab54bf655b84cb73fbe91dd131d9fea5058fe9394d107d1d17d8c5813fcf7f0bf7fb117f6ea701c094a1a172b2162f3cf754746e436f3ec4b5729ccaf55e0ce99fc3f16b41eb784b0f37e932c57691717e1d2b21653c7b2a7c6f7b23d4e496bb4c64fea779e2e3b5ea6cbf178380e3b2fcaf0bc531937ebd174517d949e7f39511c18a20efa7da702fcf01c86d110da67cb4077b1aef63d219fcb4be2bef)
(br 169
(pk 8 31 0xac0e7b2d0adbe76938a35d45f4aa92fb2dcdda42d692ba52de6a97829d1051adefb28e6919a9323f23bae11ca6fdeb6eb798bd15a780919474855926b4efa8dbd7a070ac4b8fd952405f3b382b637539019be0e21576516c9bf8f47447018b82f4a37b2daafe637daf5e6b14906f8ea8de6b1634a57afb65918b41c8ed291eff23cfc846f32f540b96fa8b5fcc7b4d536bf88c5b5f8cb16cd5927faf4460b3fbd97a7bcb1613db6a32d0df161aa95362f22565fc0642ca0717dae15f382bbd8dd3567576db6d2d038fc3f8e81794862ce715b5c34742a3df06ea519cb6c0e7e37378fef63661aaec159d5ec76df458dc376f538b6ca84759a7448eed78b659b5cc83f1b836e63f8341d7a34fa9d0ad4b4cd02fdfd)
(pk 8 21 0x3681e6ff6b1528ece3bbda54af1ecde02eb3fa2e9cef58a3551969ec2657a82374a9af9a2b9c1a9d2adea33eddeff1611fbc2f0f9c49a2b11c413cf539e2104060f91613ac9a7b03b5e3753917aca70b0e81fd7c64588727df0761f11a588bb16b17c337b6f9a95888cdc2b0a69e77a3c50ec5eece4848ba93c5e105e6d68e83edf04e2d96318e0e83240715b8eedf49d53253ae54cd725dec579a26e10fded2820babce493868cb9a479b9661bca41323fbc699b97777bdf5279d75e9c6b83d8fd))))
(br 88
(br 90
(pk 7 30 0x45be90c1bc7636d82ca2c101bdc8b7239a2453333add4180cff6db5c8ec6029557a5a511a76f354e07c8983b406db8d866e24d13ee6dad7d361b3b31bbe6f98ce8b702077bb4aee310190dd4b4fc0bef)
(br 98
(br 111
(pk 9 25 0x5f650c49ea2188584bcaa01b39083e4189f7a17c17f44f4b0251c8bc653990081e493679cab5634c979a41a4acfc73dd4a5bf4d829f5a6da8b20c0e3649c93e52770581d85698f54e4ae59aa2a15a6c60fedd2d2be917caf8624294785039a6ff539a6165ba0a31c0b3604fa1dd571b26a38e89931a6a3af7a9c7946d720c39474e2e395d16db2108dee4692a8300e31ea8873ee36a99ee4b4aa4e25c850c77302fb7a0facfaa0cc9c9dd2aa355ea25a5c9e8b6fb6cb31891c2bea8ca551198e4f1b8a6335cd56168d1642744428f369c755c8f3118f3457c663bd025e7ce4d3279ed020293da5c65ab670cc522185f7d54d9ef34cb1e01e730a4f6b92c8f6e8298e9ab1429e32ce6afbbd91e7e4ded2e6376bb68fd8fe935df8beda8b31d36bbc9cd72392c6ecf)
(pk 8 24 0x1dc586d3e552a756499c0fca3f4da3cfa54d69c99258c4338c0442944a9fd8b2b9efb645d700996c6c722c6c7bfd392d450db18dd2a0f9a55da68949e789f89a7eb9c791dec2d1bbe9a27f8be048bea4727a2916361fd18f4a3b54a1ef1a3a924f0d99647757d28a3fbdbe7bb4b7ccb11475147b1b23fbd670cfd2f4c5350f664e66973020dace8ad7778cafc1b689f51f241e3da6d68dafa659e28eaa6bf77b1bdd1f46d507))
(br 74
(pk 7 22 0xb76faf66d701bbc9e1484e0b02c317d02476bb7d3b85d459b9c364f4577eb3807cf54029d53c4a5b8c5d47bfa217dc7b433b4d4110b11e03c265594f90ccb188139a9858ea76fd299dd4a430d09ad5d32672ee92c36316f90cecf6aca9c1cd50f0ae765b)
(br 117
(pk 6 19 0xb5296711bf7198e17a60586867bc8e4b2186d7e112d804c41e2fef53a033fa31df4c91d7ed3a53e96d9dc1aa2556769aa7befc1cfe88b18b65a510d91c960f5eb6cd451df)
(pk 9 35 0x16d53b4e8f6b3bcc058d6909c8f0b7d44d16dc321eca0352bbc43ea5b8bf458596f36215132b60f4eaf5681efa6221ef8438b2fdaa362de2cfc3de9ed0cb4525c58f4064cebb98e9b16f55eb68684f1881ea32b97e09a1b2944edd5b47e0d2d8b66a4745739dae0532db2789eb33969d323e28db36defaa048311196bfd779f44b5afadd1d11a22634356d906bf0ca39efce0ed8e967db3827721de3008a40bd21d8cb28529ba1ba52cd9aab7efe69340b04d8f3e3ccf36bafc7ee704bdc440988761deb96e65ee4b1b3970444f4a1a188275f83466f49b15c62bd31d3a9b01ba9459433b53e765efb807e94a1a5b0042d94968afb3502f7f0872c3eeead71064db94d5d573326391e334a7bea89defedcfa2b6644baa6b39ef1d3930a898719f7691e7f345ce6cacb55b5a36682777ec60351b4b6db49eac996fb2d1fd2813ed1412a34e867bdb665de9348f6113d3694ff519b71987bd352681276b265aeca191b2f4fc9baa449b26990f3543dfac6a28cef8bd0ced1386ccb696da8c1e68bbda6bf37)))))
(br 157
(pk 9 27 0x36c52fda4dc778fc57f43276030c8b9be62ca0b017378ad751bddb57332ddc2b32fd1dbf82b43359cb78fe1fddfa5c85147110c78a621a321a5758538e8244b995f7dcc2da8a8b26b4ae4da613dae6ff6e21475127b9c8bcbfd706a0c031ef08bcbf0b127d61e51b7bcd440fd5e5fa6a1862eb83dfdb7581e76aec46092534618c48dcde03cc7e914668315e1a6b897427d72f302fde15be0d5d8be706c2fa66350fc3dacca3af9ae2fcfca20f215782444df948f7e60d35b5fe9733988624d22be2a24de076be398fc5e5ab9a520907b6d17ee03a18331ffb9e209214a54623576891ccf7d711727d3ebc4651d048a68921a3ab84573576f8303c496a74f6da32231cc51a12e23ae949ae1aaed79868c32a38b1b51d3f4d82d947637518cf9857d65e0179384bf572cdb48e955736d8ddf062f01bcd09adbc621fd09ae8b2fcde3b2bb6635287081dac67e81)
(br 163
(br 131
(pk 7 20 0x1f4fe336da3c868ac69f056f62f32c1e0b458fe0e6f29cfe8997e038acb46e0be303c41178cc7b8a21fa644f799bcc4572181c57158dc1a104cb17bea2c422eb9b6c1e6fd2e3f834bffb)
(br 121
(pk 8 22 0x7d37d5fd8df274d85e9bb99f6173dab625de63dabbcf18669d9e78592731720852688537188df2ac265a772575ddfc0f579f6dd8c79cd196864254cdce7c68982fa917913070bdc83357d8caf8a1b8e50dce1e6422abe20d5e2bb0bfa4a5aa7322f1cc7ec61bfd22838851dd6dbed3b8f64f1b95d7e0aff7e9237e0873a5372945c439b79bcf18aee1892afef33fd24ec7f5759caf2fd6fa5d6ed24eb7cd1b8df2a814d5a53e91aca1bd65132e6428468ed264e071ed254e6f650b06f857f23c5e9d753f0fe0e7b2d06afc5fbe8bfcc2f5b96ececbf1f81e54399881)
(pk 9 30 0xae3213dd4ca8d8da5de6db01c24ea88c4430095979bd83895c0a293f54511edfe3359e2fa3cab1e804b69c2d4d6a664c2853b74d4a2bbe51aeae158cd8c2e8f3fc2fe798ec9edbd735c56658f5947eb3d1e7067981754f968058c6ebf03bf90c51a50a257aee4320cb5294532dfd2544c0f6753e9042aba6a938c40e3f289ec7aa55394e2edb009b868025726a7e3b53a2639e106b9178fe0e604f39a3128f18069c134a8feaf20c84f3068c51359e38b914f533a26708e4fc862f0b2743df66f30b5cfe766b732cd3b636684c2659b97e019aa55278c88446fb6d8ca7c0daec3765b8e5f81586a6a7e89a50fc83151a6e011fa794193815f7f82b759c93c497e9a8021a5fab8cdcc0adc99736035ae84a8d71daf9afb69a97f770853b35cae18efaee737aeed416bc0fd5354e8ecdb370aed5eb8b9754e9723b80baf9ce4772baea96befb37c1b5e7b69a7109934b2df6af2bb6a8e6892bc3c14625c28f309b3352fb73b5faa841cf0d6494d9cd76aa2546a77d8ddc8d9b2d3e2132cc8e892542bf30856d29e26a57d20b03959c23d81733a3c7bdbf4e94a6efb3f06ee43e69a53a696ba6c2e2b1d97fd)))
(br 169
(br 161
(pk 8 23 0x35e17f36521468682e7ed5b8e2b252aeb3a826aeda1224d49b394885d7c71d0c788462d7f9946db4d5c744f39291fa248516312ce23695c873ae2829bf2ba1739c83a6f71fa8ddb4662f3b1c71468da2b47a74be7572e742db0fe1751a118ba8ccfee60567e0d799b6aef836971db5eb9e91f6652e0dd779a3c1c21e71c42088c0e4771120a245e95473189b63993b93d1238a35082234a669e7737c1ace2343bd2eb31b741d60a3668878ef832ccc842bf6aa9c66d6173785607fb)
(br 121
(pk 8 25 0x7b23719bdb567bfaee95536a50ae77df8fff0644858cb1bef941b70df7f235666bb386ec66473196c61b9f6f6ea37e3d50776fe7b6d1b8288ebaf9caa2f3cdbe59ba824a36fd498dd1077b6b99191d326d82759acbfca37d9c8837229e0dd3a599fe5b1d06a0b15f7cf6da6307751f8eb5dace104533fc7e84b77462d5f8c846c6d6ea3751acf859668577f4d6d3db5e633b529462f6f190530994936ceea114279a792e35534ff059d114c0efb539ed965f8fcaec232d4897651b66e1be18e868de173d8577f519f8ae641a4fe7196424796e331)
(pk 8 32 0x519c2da72d25757604ed8617fd7d47e0e23f7fd731e970277c32b33697834695749577528ec73dbee3ae623599348d4aab3a820b11c2d2ec6398de3a0856b9d9b0a7455d9108cd1cc5e948451cf6474fc4681dd5f0628d7db6866d63984c48599c53c1049bfd7becc4d78fdb62f36617e3a30d7576bf0a8df63289e70fedf6319d6d23f1b97e15b9d95960b7c6455c7351bedd5b6df4a966b3a5532c5e3135c7efb6bdb6caa359d6f3509ce3702b8e8aebbbf93c73348bba88e762f8469b99508d509313d8475f09ce64b9d9c57da2f32fcc7837da746694bab688c0bcd18b54244b9acc9ad5c5323d5db8e29bec622dd19ec667c65f98daa659fe05daafe122b979d16344b93a466d3205fad1dc5b2fe8dd4b9989d80685cef36f)))
(br 159
(pk 8 22 0x1f44aa7616c591393ff9e4ee147f158f3c57be6bf793ae0d3531c4cfb0f08ed26ab3cbcfa5f0fef3ceaaf8b3fc146fdad04c17da6d2f3831d93ebf0187672f6ef4e9b82bcdfcf6be11bd16299ecae1a0b4dce6356b80c5f05b68bd354e835253c39e32c178b6f05a75de6e948a6bba6d1d3fdadbf1a8feae06bb49e4fa75be7384179a8be3feb81cbf22d847f3b24abb8bb5c17aca6a72daf60b88674bd5f)
(pk 9 26 0x15d93c2ef33fb5f4a4bf2381a9bef014a74fa503f2a9d982477a0d1a8cd3a7f298833b08f5dabca520e8c7f15ed7ebb028875e1193a8f58eade6d070ad3a8677a4f73106938efa745dba0ee615a72f310fd8242be521fe528546e91aadd6077b0ff1701c4451fd9e3af212536710918cce2336bfc262c4a5afa9953a08e3acfb6d6b17add0f9f6e0c5f007e791a8ac8b5f8130f11fec5fb8322c1fbc5713a1063cff039298d48e3fab8bf536d07c2ac0fdf87187fa751a352b3853653c59173e3b2191724fb0f01966334e81f7cfb0dc1afb3c5e600dea6f4ec22b4e8372b625e68b81ab32766ae88a7ea173bdbd46d6d5a74768d6a67db93abef68a5cbe274b3921597eae4e82b1db2cef45f56d196174d4bf3c4b379a75af9a727f1e9b70bd8bf05625e9db5ae2618ef60e29db456f32cd1a85ccb5dc168b4e95d35038ecbc176d44c271960e231d8844edbaaf17c2909d1a89719735a9887bcfb0387cef4d4bc0aea68b2fc5f37b6ca4fb32e6e32742b61756f9e7b5c1fd13a2829dc8302e7838bcc32705f1b59ee5209111e8a610e9c3e037dbccafae15e726f1d)))))))
(br 94
(br 190
(br 157
(pk 8 26 0x11eb5289ec1c58ad4a25a020e4209a3c64d6c78b34cf67645a78fe7a19370081dbc03c3d187a2183f788b7b6d27f380e110386033168919b6de78393cde375b9098e3d1dbdfb88b7798eb56a514954ab1017b9bc735c57773b0cf6371dafc7201a50d0552068f072f2d43eaef307bbc129f51b9f48cbdc02e4a2b13bcb6dc077575dcb607a17f04c761c812f03af72dfb975ccaf12ccb0ab701b5484455921a7c123b289e812076d93ce48ed65a3257e185e1a3937d9)
(br 163
(pk 8 24 0x269bc3b3f838f4cb1cb1ac5ce631eb29ce3d632bbfb7b38330d5f362c7b458e0d8f250b55cfc30ce734f74e076df166e1edffa86f5a092bd18af2ce2bd76722fa3a07e59aef4f22c59dfc76f604ace6f071ccbf61ddc8b0d1ec3df3acefe372bc648b05d380334fe72c60779ede46a1a6b8041ce4123f5be19c19474c1fc1f495de431627588becaa327d29865e59d8dbc650ed7011bc64ab05adc3212ca73349a0a19298643437bded9c74f0df3508fc5762789d68cd95b6753b16c121e6bc73372ee5523b0783e1bb92f2bb2bb2bb4a5af9bd2707f382dc7ea576e707169fa8c6182e30f47f951d0ecb604efe966bdbba1f57d91ec2f1fd5d3e0916cf7164f5295e0dbd)
(br 169
(pk 9 26 0x11268feb1fb44b0c84f601dfd26dfb4ff6b8bf6b32c126b0732638e8da7f076aef9fcdf35ae5751a1daa8f6930d690996e75762df501c01ad7503b8ee5711b4b9c45bd6ab112f55075db35bcdc7fbd798227f5fa79b534bd3d88c9aaa8f3f39d7a1a3f97e0e5ffec444b9f67eca8ebcdd47b4d4771cf389c197b2cf8c2432b8b5b1c03d19cb5a6ad56edbbab7e4d6944d625bb1d8d3fc5b475956a76077df15c2bb1bda6bfb7c775530c9a6434ca6e34996d6f687289fd13733a8cd37f96b7c378eb685beade15de3751b8afc7138ec1a4f6ddec58c32a9da65a3c27076b71ac46ecae7279791e07003553b5465dd63ceca3b1ce3bdf45c7a3ac65e7559d6fc2bb7bd847875a5193dace4ecc5eb766b6767b5dd8e75eb16384ba695c97e78d276b3bcd13113593d8ec373836dd6a59c094f5c5b65701e690fac09724716ea80f6a1c41269eae78f3abcf513edaf8c8f5a9f9afc75fc11b3b5ad4933b396537d9)
(pk 9 27 0xd94598c9eb739ce3f9cdb11b962e75f98d3b95e45eb699bc72c6e38bc0659ac420bcd292122c8b7bbdfb10f362409c12f34a51f163880a8ee3b9c76383ef31a52e79a4279c493d2c3bc6f8d1d7ad33973f9e3315c0654e68bd7a42d3449fed64a5f7af4e0d1ec852744835462f94f8cd6bf27b1a364ecd127253a7916308f59620ec71b7ed37e876145f2787b628f54cde58bd81fbeff670e4e7b15ec58345ea352b7c9e6f65823becc3c7435a6ab3e99c1839bd3e37739cae24f6bed95880e03a9ecb0a00f9f693d12d603c58ae84cb14c6e01f6b905fb23767fb0ae0c8edf0aa58e9c6e8f6f22c208e26a97f44d6af474cb23fd8de4983b5add3e37d39a01f9c1242b8868e7a994ba263737f9e053c7f6ea04d39091ce407213dd89b29e37226c89dc0f357f8645b640643bdb9cb9b95e9968e93cd9b3b7d4a9f618347637b5))))
(br 157
(br 103
(pk 8 26 0xd91083e2dae33799ccf95a66904fac3ea335c8b3f79a783f5523f89d12f3ddd2dcfe8e6b9912f0c3cf4bfb4c766f5ba8cd9f71beb23f21c382629b651e21398f51466a33587de625fbc58fe0f32e734f0fcf097b28b14c640aa3799b28e1103211db9d86046f80c1605ae8a320f7b83e1a6903a6a7b1faab5b90e4b5f83e9321937867fa28ef680e159bdee435b93c765e4d8649e1c6dc5f9ea5966aaa3c06e387fd9da190d1d8bd46c3b104e0f03e2c8bd20ce2cfc720e8e30ee71ccf37374f3c96b7e8f17b0c17e19cb975191c1f0d1fc6cb99b117cce45bcf3c4643c842e7b1f9e81a1e9cbf85d3c733ec8fc841a9ba1f51917ce19c301aa91dda8f34bef)
(br 109
(pk 8 26 0x1a39537d2a76afe03ba2894a47f871fe949d1320ba11ff36b98ff778c9a2458603813e8567fac1ad98aca9497e473fadc2b4db0a45b66b985af78b81805c51cd6fb2b9b58ff94bf13e2d1e158f749b2d6323d0cc5b4a1ca991f5dc75cc1c22073f0320ef39242b9b8e0577fd22909166c710380faed7c12b724990d0fdf408af6505856f3c847a0ee235733b4b0d587451d8be01d777b0f593c1fa1f5b8304bdc641ba611e1f23b5d2da5363b27b8efa59aaaefb17386bfbbf92c65252971cc7afa3f1a61242ca4b618e638bbe2c760d23b9349267e5fa7dcec3218ced)
(br 188
(pk 6 23 0x11d77879ff4a5a1c66324f36628ec44843b1eabb02a8c9e092177eba7da61e9f912049fb653fbe3bdb29f217f430960e8745da7d478f48ecaef195ba2978b7d9455fac41ae7)
(br 119
(pk 6 24 0x17493fc7fdf3b30709c1ef30282c853e031fce213a25e795ef311499441a920e9f02b0c876516641e7359d86f92f645ce41a57b4e2a6cdfe38a25f)
(pk 9 30 0x22cfc09197badc7e42c3d94d90dc72d4037beb959894b44a2202fe29b6b4cd71e0d2d4e60497cb5199f924bc2fe3ac4d632db863eeb8bdbe519b4986b8b9562f61bdc651e332856545b4d36e3a1838034fb6eca2d266bb54782e5e23f59f9b2af58835c78a22c0e220501195cc5daecab76f8beb149b8e6d2f3b2abce05be90dbe7d211925967aeef45886d93bc03550691c25f4b7e139080e9621223b618b9bf3e04a2c85b5c7258ffb2f3cd99f019fb91f41c87aa1175a1c84fc017f35d148d4cefc7dfd6a337f0d4a6b43a2bdc9737407a5dccdf37f8e1a2275912b26449da1515fe0907093bfacec8711c2416799935d1be8ec85153fb4df7d35da5b45eb77060b4ff786cd2dadb53c069f81e51071e9b3e780fde03a3987ee6b2f4307ed744b0c648416b73cfd56d4feb1fee62f1fd0c1ba603f384bd977812aade7bbd548eec22b7e79fa644bf4b982cec07049911c343f9f722b1fc93941d1935ccbe68a59aaaa3da4347b4cf3fbc1ab135a4a3da67e8b1dad5cebf)))))
(br 163
(br 182
(pk 7 26 0x35ef33182825d5c75df974d93d731f8857d9c84f7bca8a1ee2dfcde1703e6335f9ce66996e67d9bd239c3f4a31cd35c1c2eb993d14cbef0bc349aa5158b46585e2d0ed75b9357e15ba8fc638b8a45d198c249a094f25dfd16bbdc97345435d8178b77a4c765b)
(br 99
(pk 7 17 0x1f68ac343abd9047b72b7057a62f17e766f2bb5a258b8e526aef64e7d7ca344a3c7122c90f87f12f5c66422f0fb0c2b1a7aef3c82439f43e342a5b5cc80f5785db273e4104a7897f6021e7af9b25feb94143ce035d8e76b97df68be39f5ccd)
(br 90
(pk 5 17 0x1761a2b6c7ee390ca707056165a05d54076ce55a80ede01c62d83eb7)
(br 158
(pk 7 24 0x7609b2aec4b073db492c4bddd158147bd96aa2c07a74ffd01fbc178e9b27b0ba2f19e6df3452ec6646517c2b9a47c758e6e83883b91b66412f8171d49cd22d6983945b355b9bd27d316c02ca7fa0efb02f28fc5327885363f15a5814ef8a45ad0482b5b8cc871ae25be987e428a5ac7c712ccabc1907e8ae696bbc12fb27a4e8a42726babd6e52f55)
(br 218
(pk 6 22 0x71db04fb243aea9a24128732c7e8b279af77642330109f0e6bb1fd87e7104c38addb2bb232bb65a0cd3285f9bc721c843e2796c8b8e8a5c34af)
(pk 9 29 0x6c91aef210e797e7f14a3dbfa67070a49239a25b67669bbde5075c3dc90fb545f51a522983c1dbba9f21fa7221133bfe501c861327894a8da5aaa52856ba828a4f5babc5607f6417b98504e3ae557164f5a13e2c0e0f2d0577304d375b33696d37382b226a60ace645e3653ccc847f625c382e778ac86b7692d6a8175c630bac56b552595f40e258ad3e8716b42879ae6663d326c0fdb7203be810bf390707b9d26124f0e62d4ad24f77b2c1594a9684929f2191ed216a512c56b73ee9ae27e1416bd2c4b877d8be73c2b6505da53e515b8f42bf30df1d93b20abb3f82ac3c53195b9ce15ade5db18147fae3301210fd3c094f8fdf66379cf35c4ee413c9eccd1338d725a1c1c7a3f32e691d3dc59374c4295e2df1c4580e7b0ae49968a2db2824b5b2937d8cc84e6056715c5e69396825b29ba3321a0812644b80b8e2355d84b9b720be994a1f0d05ff2edb32d975f0ac157f4bf0adde4f074e5d8d6ec1753d28a3e69393c86685aa9e493c0aaf4fb447bca07dea94dd4d94ab4a0dcd2c9bc822ff4c5ff1c6da1ca3cbb901f01f5485ce9f0ad95a6b732d367228e412be6ad66fc0ee5b3b))))))
(br 175
(br 186
(pk 8 29 0x6301c46f718560bbfb4f5f03f248ffb19876fba7369f77a040fab9e2bf527796609bcd1e8b9e45ef93c29f1bfc976f6f324efac5f7f405f1dea136bbd26064384687c8453d924b8efaa700d3b9240909f6f4039317b4c9fd4098ef0adc72179a5897f517416f8a6932cc3b82703a3dd41edf17e0714c1ea7798cdbeb41263048a6948ccf1d90bcf1159d50f39f486504567b589e807fa59eb8a0be97cde598f42eb725be0de798c5f579b5aa46d8d43501e524bb17ef8d901cbb258f7a9419f14cd929ebb6b849a6277f35e8cc442f8ad09aef1c330a73a6fe1c99c049ec31785c1e365ce8b9fbecb196877783e9f3a14e893c1e478e878bea248747014747a0f6be5db9)
(pk 9 36 0x18d2d338521597e5ab7a0b680c5f096870952969dda6e8f6b30aa766438ef0af5f03e32cc847b7662990f1225ec9687f44c3ef84bdfda6b4f578460ad272796b6ae20f1dc3a9c533d8fb3ba0909122c25d05fc84b5b49e8663283ac4b63233604ec4c83c72837a038247471bcc67ae03a6c34b757a5a5e111f6449b57d4d2519866fb0f3cf5cc7b423126de381ee0c0fde97b627d5e868be28ecc445f2610d045e09448e89ed414947bfa9b6f88ef433117d14c12c689d922f99153b97a29a4d0ea312eb32bc4ee965e86dcc2a7b257b18a6bdd66b7d4527b645cd60f9d835269b658d90ae1cb5ae89588354f1d0f7adae49f65369279fd1121048347f4b2388f1d02458bddec606fde7249afde8eb6b7cefbd1e9dfce5aa308814de2bc5e2cfb73498129e2a7afac6ba5ece18da38324d3fd1ee2cda707143dca40ea3019096bbdc77f3ccb4748b0277c48bd251aea3c6893d83c848b7c2f6f99686369668bb049966f6155ea0e1eb49b9c1ba621dce077df64124e3a6c84c53b98f7afa6c7f4335eb8fe96c330ac36d0ec0a6c1e876b92c8b9))
(br 186
(pk 7 20 0x45bfa2c463a5a5991d4f2eecfc4bea23ed21fe8665a4681deaa6d79e098911d2eef4fa034222e1d1d7d8fdbebbb1784e077bd6590e7dec82496fa78b2834e211d2c0d6bb058be788471dc636feb1eb82b05faec6d301a3a0b32c4e09d0b6cde05ec8ded94742405c75b52cd372fe780e7b92b735c479fadda2c43d720b54dea76d6c8e265071097c9678fdc3)
(br 176
(pk 8 28 0x1a64e159124b3910afe1cf6c577274756e7e298254abd21e263f64468772e554bc09eaaf4553162ea717c331cecad1fc4e36c428fdbefe5f8ce4b287fd91faab2fd6e29a941215457af887d965239f4473dec01ebe93b4f1897b493a1f5cdf3675f01c7efe09753d9b21c64ed4a257352c3b6acc2324fb2cada5bf0772fc06b73db1b5d7a4b3b027637f4a47e9263b8a609528ec6f2f5e9973637eaa7db2db595ae7b6311af5afc82239af1d6a546744967888f8daf23b297511d1dfb22459776346ed55ef93c0a5ada155a909d957ab75cf0cfb2276c49dfcd72f6a34fc5325fd)
(pk 8 24 0x10b1b7cc6ded7752cc8e21e3a4e092bbfa1bc8b923da6094749dc8ec8203171f7691d1d79e096330f8e2b491093cfe37cda1c8efa9610e0a8f63474127da5b4dfd24660d0ce8c761104b197871d72380f5f097136098772ddd1fc129606c745988a6c1a4b19a3a26d2fa416b8ece211a312fe8df7ff3d8c576716327909b4ec1a7664eef3f9c8936fc88fdc727be90c9d916673de88f3f870197a84766cb22cec71d68b78c38868fe9603b7d122f8e87f4762c245e389662325ad5f47e7f0bc25cba4127719846c7541518358cecde7ec98cb3750bb64128ee1dcc5e8ad166f32c1a225ee31d9be8b8b12fd90bc241c6ee9dcd98e91c22939ae5e8b3dac4060d32c8e45c74df3782de6b504812710ee3a0dd9729355)))))))
(br 157
(pk 7 28 0x83d754d16789660f3678e712103e1c5e2d39bdc20c3c46d717b4c7f4f5c47f877243811ae622781d7703f168f016bb9d5d906ef7ff30092cc81f23bdd0e33462ff0c323d896513f23b4c851ee5aef779e323373395f1e89676d520dce479149adf0a8ddee393c47f1c874faa85349d7efe2da745ec357)
(br 163
(br 109
(pk 8 30 0x4b34683ef3d7c6642bb9ae623918b1cd7c963332b3832420fbf92c7e574f17359cb3eadfd2a968b4cbbd35d361864aee70730ae5aecac66d82709b7f24104e25e552a646614cc8b154cef6721196a241bf8967e73b653e3b2159fbcd925a7e6a39967370ce19b23b1ea7473319a1d9cb18dd531890b5c6656c1f1fc874fab95b19aeea9ebe638ae9e39ef1cc4fb3b0d6f6a0387316ae4b07d87550dd861a13daa54c9f162bc39171761dcaa3f13cc5fc25c8643de01dfdabb507f17674953506de9a6bf2ce5b)
(pk 9 27 0x426e73991f97e9acd01e2c044296a1dcce3d0282da594a2a76a9c8e4c7080e1e3f7f399c6237294fe370f19b503cb61cf849e2d5f91dc847e9f07dfc0f9d16eaa12c838b72ecaef01f65d7d735dc73739e6331fb5cc6afd55058e7349b35498976a41a7ca9a88262d433ea3b7f05826b707d554d53e5f8a70a745b61ab9165703b970cb12d705814624f14d8c8fe671f9af5deddfccbde355fd446abbdfd8e478c5de5fa7c7371f56133bfbbf45db9731d4ad1aaa97e9f538ed8d263db504f0a6a2da76f434ccb0ca5f3371892c4b90c169aaf40e1a3bf9d1b97864b7694781cb993d6e2dc3e68092d47d44bd7ce73107c0707b9c0ae3aa641b6ddfe607a8b185fa8ace094af82cf3075b8c54f8487052328be75b85f614b5dd3e21df7356375e7b8e4b5a71d0613dcd543f61050143eaefe190d35cd5b90ecc83e53989788457c2c63d61b97218cadd06da8b69dd9))
(br 175
(pk 8 28 0xc223db2d3872b6b397eb7eac6135e39675f90c5fcf8136e4233ea6ce33669c9a072d024dc280ec71e14faa2d340967895dc8bb749609c15532382d4e2ff1e130f7bf9b25f96cb386ad4365ca257a8b87632f32cc31d15c6bc94abecf559d3539c313ea70683e4b22ecedf5ae15c4763d4758c1e0332c5e616d778ed1d32d8dfcdc6580dbe5726f3b0b66743713cc6ec9793b86ef752d23f085ead985374c499ba95b36704e613b074d461b380b1b5ed92b996c35f9842346961310c63e70c2b994f1ba844b9f33b9d8e1c23c3e15a625cd5703eeacb35e59a242ab641fb8ace214f7f2fc6e59c9afe833194e0739bdef2e24f2d8b39b86967c37b)
(pk 9 29 0x1a6313b6d4d1aa6676b91d3cd3b604a1c8e59a3a725eed8e4e2d74792ce71bb5c9638d18bda3890776a62399a18dc709343dddece479169947ce3712eb89c9f8c3675eafdfc8b2d81397744926318b6a96bf8ff711fd1d0480d8d4e38da834319a9ae1a50c4cb7ab51177bb6389b668ff3504ca217fb44e2d8341c6d9b97128dff54ca9e3f2ab6a79868b57f3112ecf22e4c7f9aadd35596ddf178441d91374d9d1d4bcb420a6ada7b25b976bc5ae5730aaaa889c56e05355a4769e8e92d16c645a3f9cda5e1c4f3e7a313b966bf142c4bf87df9eda3ac352aced735e8c1ac62cdaf9b6ec7f0e2f76ab885eb76fb18580c6143ace476317babfa6ae242c306f1cdf2d862db39ec82d729a10f85693c437a395116afccb10e37392e4996b2ed35fcee6143b5d34be0eded86aa5e88bc2e75b5dc3b2d0485525dbbf8b6739798484d9a4e03279ca3a2db4cbd659879c872135f192c5e45deb6928ff4a8ead4e913971d52c44b317b5b7f1adae6232d7f10bccf63fad5bb23b5f0e3fc74962db5723982bbe7f371dae474d11b7d4ae6aa1d96d8c2d4bb75df642fc357))))))))))),
(br 135
(pk 0 0 0x0)
(br 147
(br 121
(br 160
(br 129
(pk 8 26 0xd90f165b6ef7dabb4547a4d6a94a3521d26b54e1654a29f654a5bd4ff4924d040c77965851b1f16ca9527584c8f0b05ff5de9ab5307965a843305b657e1f6d7cd6f210bc35b65a0bdbee6392206f58a9b20bf719054b41f0e6b8a6cafcdc0df962ceb750b15dd11e3cbf64645abf0aed3e25fa1d4a5b367c67c370c97b6b5622872ea9c592d83632eb3759c455bb48b5330756aacff47a4dd5a4d6462d877ba7d83)
(br 159
(br 164
(pk 7 28 0xaa87242d5616cebd412cf04475ad526b72bcfed9028c7895626cbe3531feddb965cfec57ea98519c798767c3c7d91d5859eb938ffee198e2b9869e642332cd746accd84af576c2908146c99e0990cc5e4eea995e60c46351830cf2c4b6c0bae694aaa33173d7e08e2a5306e5eb1944977186632bf)
(pk 9 33 0x8e84ea653728cde9f7c584662d7045d772fc0cdbf05b4c76a585f160c37dabfebccbcb0c19b4df5ee5c946f4f9d161494feda1619b28a81b72f04fe5fa7fbcc130b04b32bb565d4fb73cbbb6afb7c577495b54ae5ea8671de5542a678cb33e32954c209736f72cc6711906e89add83b44cf6a2ee345b8ce712dd7e0ce55a95cb0b6083b45df10f03c6f370bbe2c23995c7f2da97546d419bc15d5396fe5fb0fd9a90b8710569288f584172d867aac297eef191b0e8a393b4b97e5783c6f377c4b43341908f8ebd4b9271cf6867b7ea57db96576c8675b9751cc11bcb7cb57c670bbe2ead4b28f42cfcd08df2aa9433d21e21a303c19d0cf97332a1030b7f30a98ea087becb32eb5617f2d4a42833a8e48c697525ab0f16dcb4ce1bf05a4bf49758f01499c29496ac3338cf8d47825e67101edef8b0ba885496a6520dccc388ceae067b9f78f3c6abc79a820917fa947ebdab4a5cb0125e685505243ba33b562aa98ca8cd7de694a82e5ab9969419c13df8c1bc26d37324e99cea66a08ddab72d2492af0678f4dd104da5a6bcba74487285f82419f1c297eef611b093af7f470dc173786d8cbd29495295ed265ef1bdfc7a028ce637ab0659d6f7))
(br 119
(br 176
(br 100
(pk 7 26 0x1746a76828be41ad41d3fcbd4a1b448cdd46eb4c16beb72bc068f1bb566d9b941579635ebd61978a8b55b3ee486659a25f44617752bdcb0aa7d268dd0acad4133d9a5dad05b0a7c06375b9aa4afa3dab0bc55cb3ee4872cbd6e155a2903c8d52e4952d5417b06e5babe98e9fef1af5bb96fb490b87bf8feb9b9)
(pk 9 26 0x30ddaf29cc6b5cb26ed7d916a9afb50de970584338446ee5f505ac1b96b98b54a59ed11b55132e7b3821e9f32805d7b2a25132cd272b82cff55657a485f77c172d4a1b170452552ad4dcc7348cde67fb06e585d132bdde2095577bf99454ba198466d0f14567af26b93ef964484a1ff6a395c6bfaf4954a92b572c410d8d78da1c8845f6478f0e3de5d01e23bed755ba4a152f31c6081729bb6459d8efe5ab90bfbc07b1cc1a1c8dcc3a25dea42f328b4be4e0b1ba94d9b744c9f60f2d25da3cde58e5abb83dcb1785508f5f8c79aab4b9d4545dd7f1b3a32e6d4683cc1885091838d4a7952e4bb5183c73893661c886e635b6a1c4af85da5de60904704fe8ee9aea8751b551233156aaa3c410bc45468911a6bcc04ad2cc46e590aba399d1c554bdcb4fe3ef2688b96e460e331ebd869495ea9a8cca46598b59dd3e660940911b52338935faa19cd31907de03d6c39c82379fbb3ca836171130e84a796b58f295fdd8c7db826e07abb929af5a2d07b0ae5d2544a19cff756d4f9a1445597c5dfaab60dde0675b9c6efab))
(pk 8 21 0x1ecd862e60cfefa2c85586f882bee1642fab183c33e105a918e7c8986b4362682097a7d4ae582abb0ced90a88c2372a3199fd554731a7c8fde792a626fd8b272394752fd32bf983056aa952d16799b96890abc9f1220c1a688e187aaad5bdcfea311974410e58887e192ae4ba8d555bd779949ae5e7aeed90b8f2fe7c583306f412bbecfd4336bc9f152b8e60946abd7ba54230f798e48a248d41eb42081ef2d563020ad4787))
(br 194
(pk 7 20 0xf39d7cfeca075680a1e59b4b88cc71260c6e36ec9834491e6ed577e0eb1981beced306894ff289fdde19d09b4e5f642d552a24fe59e66c19f254c1e106607bcec8b63572caf17c3360c33892496e0be23e2b45f8777b0a53d4d64a9b977512a4a9584ef3d1b9afece1b)
(pk 9 36 0x165f6f8a528d51ebd3e8b8595a167bdb5a5c19e5433778414bb06b73d296acb372eea790b9e53060949ebde7ad4ef056acb31c4f20d89534ba19ed8a30e3213f12be2da373e5853693af7200faad3183d133065a17fdc2893ea8f636d81512a26ef0cc674fbe36e631e434afe58ca05e259fd7bbd34337788fab6cb5f6d54217b6983183372bd62a5086f5aad1ab3df131dcd1755562e0349d693b967c834af49bbf5aa956237ca5dcf89098ee796ac060b753e728354ab52bc6eb12abcb5a6dcd5b9afd94d80dd7983c3823fbbd7e32bf8e434aa9181b3ed58c996f47fefd8492af35ad0de6c2bf590f6a3293b6c1a6bef60cba0cf34ea118795e5d3c83433d94d7c5b63cf18ce3071c79f633ef396aca8febf0c1b2a9587586749b56b10681fd42d2f330be6a6c7f17be46560cff3e65b70c77f5fdcc3a1fdcb6584b439b119c4639fb397aab71cc38ff9497fef67)))))
(br 100
(br 184
(br 161
(pk 9 24 0x13e75213fd256142dd0536da2f3f9e7919dfaf83388d8315f7a8eb9b5607b2908fe7e7be7c0f9a75031bf1b687a1716d6ea572c07a5cea9bf3b2cc16449fe7f32fe4aebd2ccc185c297c47657cbc60ca923f4dafb991cd7b06ef00e49667c6682c7a3f3fcfe5f867216139e0cefc966c21300c418b67f57c5e7a217c95f63a8ce92ae61717bedf9e59850bbecc1b0babf3a64911f2413417db0eac47abe2bf2412c2d33724a1ddb9dec5d62ccfe4771c12d5983211b3ddc8d49f2122323b8cde6b98ee934d79d8789de3dab3cd0b8e6bc262359ad795c8466f3726a5c7598cbf9610cefe5cef4bd1a9bd8933bacda62cf59a9948b3f328284af1472360433bbeef7657d6450b35afccee5702a30fe2bc9d7ccc04cce6c6b1b9d9d478a53ae287646490cebf0670bbf89f37fb2349f396135eeff2359ba11fe15276fb2fc6cfb3f29bfcee75d5ae2019b2b9850b1dde8841602d4b5eceed65f985fc2e3f8d924058d5e86c8bf9e58379ba14af55cea7f82cee824511e99ff21b91e063b3835dc1d2673fc57c5df9ea4f9cf0db0a425ff78379bf3e2c299c051b0184687b915)
(pk 9 32 0x45c62d6f35e3f81e3f83d691c77442816f199067888d8423fcbbcbf16d46579087f5a60df1182b419e7c890bc54ff94bf16d4bf93bc5e7f1ba94473401f7a3cae0f98392297296e98e5ed0280a7f037c5854e028ce7935eda0f95e60c5a2ad3ca0bcf8b6df8c1b779930a6153ec6b978c378d8cd95e5de37612fc339d8a9750ce175d525aa0873fe21dd214469b7ea3d4946161b2b837ca5a2d19c160f95ede17bcca37f698339b833ba260c36e3745a3f8bdd5beb21e379f1d49fc6a43c672b9d48d0200f9d1ba51bc40928d28c3386d08096f0cf1e2a464da6dd485524d2e3fca078ce418c9e38cc685042faf8cefe370355781fa40672cf419fa81fd3067750ff1ad7283393f1e745e64fa970182c0fed152d2f5b704ca52ed03cf47758cfe19d8305cb5f91b31a7fc23f2c2a57f5f9980f3c57a28d334bb54c851c17bafe51e17a3d2907719da60bc677f06760c333ba4f9524705967867da015063669afc0a9d105e35a5c7751e949e636336d06f045fbe2827e5257f5f331dd0b6578d81484573c3c20b5232c27fa6a25de23fbd672f7))
(br 178
(br 159
(pk 9 33 0x3c9bf238cb5f49df901a270cd23f0dc3a33b0cfbeda66f4aa4f89cf3cc6e93f05da8c337f2be1ba12d03ee0c6f2a4330b3a2d49d4b7753338ce77b7b482c7e19ba9e96997e2d485cd527443c329bf5033f21704aee2a47a3b5ba83b4361bc3c09ed013c40f798ce324209282ae379aa485f609371c76fca3f842ec2cd52bd0a4f151ba9490867757db68fede37811731e90e8878362f460a19b69cb3c4653efb51ad52901052d36fe4bd5dd6a9496becfe09a7df91d8cdbc9feaf8b0a6700cfcbf30f2151b4cda19dd5a75206dbdfd85df85d6518cdc81f0cebf3a813efc76bb95f3fa4d365702bcc7e423d12919a16be6a94176d2e0cf561d03db371dc7e339f9d49acfe064f8587afced05319da93e5d4d9a3dc19d4de57c370f6d3e47ebb95d263b1ea673ecc069335e973f9ab720f8cc166856d1727c6b73f29c20ce47cfe140beb5e9ac6e6f1e85cd4ab87b0a477da246ae7d856bd12fb35e87c3da9a6f19128dfa5d124707d46c2ebf136867615ffd)
(br 129
(pk 6 27 0x2f656f04cff7e4feeffcb4966bd6bcd3adf6476d83dd52a4237fbb5632025faee3b4d95e7ce5ed61437815a2d1b)
(br 169
(pk 8 28 0x57d4b56745af1b826b4375a5a6b74aa46175247449e2091bb8eefb387067726346cd7248706c2ede0361497f0164c6f9f1af3987632a95e918171b2d7d9b9637691d867ca6b393307646d37c4236f4496f50af5dfb9af3905daf4d3fb68673e6aa39f321f8e43e14ca161dfc40b43829f1d335f7a7c5410b86cea6ed5b967f71f587787e89f2d757dd67ca6d0e9226fc8d73f90b77fd6a72ba3dab3ee9afc19c239fdb)
(pk 9 31 0x9f7d27f2ba9f2472d394db6c470790ee5f615dde3749df9fa491be98f10ff52dd15e1ddeda0b7983e70609976556f765546efb2d6dbcda60feac234f90a1dbec66372bde9de87c28ef0f6156e75cad351ba236d0df565078e0b479deb30496eb09be9f27f2bb1a92d3499aa4aa595b6330cde2d5bf2fb03fbc6f8c231feb4aa535f6019adde72b88e28eff46b6bf1954bec3e28d11dea60184add3eba27d9485a38ebf33593fdef12f774675476d82c14d5cdb79f4d5b962d7982aa68f7d966a319b78d82dc85c6d788da375a24aec6b6c660fb5272fb518dc8eea63bd6ae549f4239003ea728f4d8721f3ea3fa1d10ffb1cb4d77635c700ced94e38282db6bb4a43707f79f6051b3bd1dbcb5b642934ae185a9afeeabf1bcea0b61b77476572cc53213a228d4488d94f143eb790ccc93e6ad2a69a1ccc461ccf8af87a52d4bf3f5bc84bf63f7))))
(br 104
(pk 0 0 0x0)
(br 158
(pk 7 34 0xc10f5762da528d5b68949c20815ab0ce199418afb4aa946e4198dd5b4d1eda1b57bcc60cff2cdb529aa9268cb45e890b3456f6adc72d6152e34d83793a3ac0f9a4d25c6fbd3ec3ab92bee07a397e230072508f74d571dd43a3531d362beacf13cb5f2386c8446b9b92499)
(br 210
(pk 7 31 0x3e87b4c8323b5f4780b538a2cca93e236299d114a1a9fb69837db4842e10b833992d576303fcc1856f9219cca19db628dec19d1572496c19ccaf75e24b7b4d8d02c380fc6fe07cdd6114bf631e88db4b5deae1bc6ed5f4c8bf62be089385da5a92111abfaf1bdffac33322bc3bfa2896b69b3f8974d6ac3ef7)
(br 159
(pk 6 19 0xc82bd2cc5486f588d71cbd7285f610464370f4a51a8a971c36ea8951a0c03f29b8388df58cedb71c366677e9dc1bea493fd0225d4a7db1)
(br 131
(pk 6 22 0x21f2814aafd51bae388d1e7882db4b3012d7cbda6d582c5f598dfcc6879a6331eb439fd369b7a0b96d3ede5f908c867)
(br 188
(pk 6 16 0x37eb43bdc46427912ed78a9048cb1eb6a4845725d8303c6f2a44643cb15f4cfedb2aae5ab3ecd)
(pk 9 35 0x2d23a351bdad730ced4833bf8fed4ad0f872f76df61b37772908cc6411ba62aa19d95f65a370588df4758156e183f45b77e14eb6d3c1a544733d354ac690625cfb7a2f8a96f2f32ab69b35e89799e205fea3c2956433a53adb6106495d92afa1e0508294fb97e7d42657d9c8d90ef379195706bc57aaeb0f12e7f1ff8e474797b4d35b6fb16f18bd6f35f0edac2b196819d5c366b174d35ad2571878afee5e82b6c64858335f06f2bad56293608a9491bd561c6fa5650db95baa0982c196e183166ae1ec1873c8c1b538cb70931b1260927307af16db867448ed3f945ad7c781fe1eaac9f5ff4939f6ab24d7de82e1b2ab0e2a57ae45bad397f02bf99792759a2477416a55afa1e72a0f52aa689aaae6e52797ac60ad1acfa339acc18ba956e25cbcd4ca803d77a60e8d24f0e7cab82f24bf613f998f896abed811b208ce2b8776f4978715deeb7083276319a3d9585af491fc6df78e7d2d152199836f2fd85415bcd8b9ca8cd0e3b25466d27fa7d83183e3a4b6c4be98dbf01ee55c20c390e464afba354a58c11abedb8e433408185cfd1cfb8c88cbf213cb197ab4c1cd2aafbac5a361ccd8f21dafb98c190a3eb7b1fd9365473b6afab)))))))))
(br 178
(br 82
(br 158
(pk 7 20 0x7e70b284da90580c09ed23969de4df8bfef5027cb8a9117e2c2c73960a6b17109e7b3beb1db972d2b88b085daa473727f6c37eb1b0e5c5fac98db9f196b1bac4713e42ebbb97614ae797bb0919aa7995)
(br 161
(pk 9 29 0x7d945e516140a0f1e80d6e04e293ec7008b9cb3f91e2e02de397fced0cd0831ab1fc8094da35cb17b521ded099af8b80cd9f5006051305a6ddebdd9083db4154aee5b5fab9339663a2fc4fcae66f72c71078d8effa9b87677813eae38ff73635b4c6e5fc9cb8b9de73c37388fe39ff6328790966331d8e25f8d91ec73f38437ebdab0b96604379dbf3f11fdcb39731c63c9172fdf93f27e7cc29bc4849ddcb37aee5995cbf156131e3c730bab6be2fb52e63388fe4ab1ec252e57378baccad58fc1eea37058f406dad4b0a6ccbf7c4a90370f3954ddf9aee211fd98dca5cc6ce59db4ba6ff2f891e47f57db280dcb2e62edab73ab6b1c36933a91c1e6ede0bbf1d6e5e14ea6fc23ecff0f05a7d6eb172cae598f5f15f9c7126fe61f7722cf5be2e5876f130e14bf026b4febd6eac9fddfa6ceb7372ceb940fb7fe47e07f4b80c7a6b170f15d39e93be2210bb1c03843b15dcb72fadf915caf84cfca97495df9ae48289d7cf89c4c3853f2c2bf3085e4e28033700fa86c84af9fe7501ea57759e04e3d852fdf12a48d)
(br 191
(pk 6 18 0x13ff92a406e595c468cc6e22d50b9b9bfe4661e9cf3fc4409fc49ffb3e285856971bc6d2a2344eb0fffcafc33f719)
(br 125
(pk 6 26 0x1af99be315a5c45a97daf760958528908dcaf9946cbf6111eb3fc6f794ab6d121bc2e3b2fda75b290ff1074063d449fec233c6f7)
(br 120
(pk 5 14 0x18515f105a5205538dcba5a79079de871ebe28b8c3693)
(br 188
(pk 7 22 0x1150e43f7bf2ea0a870d80ade77cf81f5dbed46e9258d3f88a4c36662ed4c1767df17d8cb0baeb2b9f246dbd78ef0db7a4cd599b6d532bbec6512b13891c3f9198e576d8e25ad58dca91df8c54ca8b4ba1b0782df64719611fe2bae141450ff9753e4afaf067158fbd8562388a923a57971b50e7f635f6e5cf1657e75bc84647f7)
(pk 9 26 0xd7b41b91fe4b40b09e4116bfc8ffb5846e5a012273e1cdafe5c9f098dc8733490423b6fbc66bd5b78e591ae84f91fe49ff89447a5a548234f83230e38ba23e3851b0f1870761db7a3ca295d7be2e5b698d686c0b56fbc69cbb6c522e5035b7cf91c3bec0632a765452386d2a5a17ef3f278822b9e37d991a68f4fcbf8cbec2201f8b19685e1c2374405c1295f5a3cde9fc6db3c5f632a715247ef050e67f1ab23fcfb9de33421bd85c736fc5ae1ce8969cb56fb21193c9f90bbe25a37025d450283cf8e547f506df8ab30e1cf20a3cf102758a6f1b90e37c519238290f261cde38a557c6ea5d82504a3dd4f1617db6d124719199136bf8e5b08e7f2048e1707974deca8f2323c6f0159e7f9ff68de2e78a1c656f71d8d193c629b4cd8718c61b1cdf678b6c8e0a234a8df85ef01aed43bcbdf520fe06de9f6d36a8b96c60593)))))))
(br 94
(br 163
(pk 6 22 0x1f7f457331e83e7f4d04a8d7ae3cf9742a4336571caff4578a10be60ce65f88107d7a1e452bca5a912ee7f6c6f953ebec1f231c7db3a80a548e7f3c4711e85dcc397e5ead63)
(br 73
(pk 7 33 0x1863bc67750f71da8d1db527f44bed95f66a9c50280c725d17229b9d76fd0cc3e22389f92a4033c51c78ea97b8c17175f92dde2618dc1f6a4a5db5255d131c4899f905cef14fc817bd7703cc86f6d8a1701a24465d7df53f2ea764fb1913bd14a9d64522fd396da25f67830491cfadf8503c666f5a452e69dd946cf237a7e1c5abf186ef6f95)
(pk 9 30 0x7c433ba85dab397d90ac5c70bd629323f7a688c2ffc8a96d91e7cff7db49de6f03067ea9524e1c6f7e4eceabb914338ed3e953ef7eb438b89fef47b5416227d05498a9a70efe272f10939714efad26956d889cbc50ea76d2d01ef16f2828e3c6e7860467652eb9a4c167fb5546ea479f1772d42fe79bc7aeaf151209df4e21759142f867e4670376f45d644e43bff222931bb781433c398d17e3128c9e411b78d807c8eb519669adb71dab3923b0df65715207bc9ff0a0352221d5c44bacff153e95319138e42b560d788ae8e3c5c8e76c87635a7dca5d0224e0d5d41ede37a2578b28957d6f7d828fadf86078d8d78c661b61ad08babc912b1ae9dff91917508928bbf247751ebe3148dd1acdc95ea75473ac9b6df6ca7f35b52fb77ed0673331ad0b8034ab7b1eac64f21b0170c4ae30f212bb04bcc44fe37778ccaed2ca0372e723d7c62912bbd0ff9388ef1dba9fe3d4abc5b46e5abf)))
(pk 8 27 0x17df7778153ec36b6505244b142f7be524f522b445cca8a9f02b6fe27c40cfae28c9e58deeef5eb0d0e9b0a43a0bed0bbad68f149c207436c687012103bf1220339db79240d4eea0bed2d71e4a17a287633bedb807467439fcd7813b0296b09d429177c8deca56f561dbe952174dcc739498bdafa4b6cf7479258a3a8bd743a49409d7293efff90c910dcec8a02fcb55258511c2179f9ea933f88b2b55857c9f93dc67870ddee757f2a4b4fc83a032d616adb5942febf14f83aa75aaaad5a2fe4ff05a4d1e423b5641232ca7d43bfb6b186d865bdf6221c8a1d6dbed556aca223622a51347be2ef2d7e5ad86bf1fcc2d549a7e1cf97d83e1b3901d496eef707dd5682f6ff89a97d87b298fbc238649ed4bf1fca90bb563795)))
(br 184
(br 82
(br 161
(pk 8 24 0x15e23ef451fff27e55e3b11e4e09d7cb9f50eddf349bab355088ff620daf016af1affb9a52e510abe47c502e247652fac75d6fe6e2383a8f3a2ac9feb3bcc847e13b5416bf1086e6f076af174d18d9a5e366b3d6c297fa5c1727d1dd51ab5409aff08768bf1013b99375ee4ef211d51c84dc1f2cc72d4e977c494e179b56b98680507da5c5b46bf9366a99d67c0f896ac1eed17212be65f8b063f237234a4bf6a81342f8acfee1661705df90f07de7ac12e39cb42d597e0d15272366970278416036513426fe04f5f3e5cb3785b59c4bb59fd1e9f23fa994bcdcc2564de29f91b8d809cd60c7f599357e06837af171cfc4086af5e2381e2eaf1bd8323de20bbbf1a52e0b906a5307733f3125f98dc20bfc75e3)
(br 164
(pk 8 24 0x11fccd1241997183e116d8ec8ca228f984121518c82fde5f82faa51b91522552a1fa96f3a2196b2311082a70cf792a8307c22dbc66d7f1695272edb152caea726663fc9ae8cbf02f2a5fea9aab7634b5d52595f9c2776650187fc2046f6d051e807d4059b03d09b67cb53fba815681a2e37b2b6abc056537f797e6e2fc598ceb03fccc7126a8a35e4950f8277f35183e1e0a3593e6651a0f7783e32f306bedc7d78f31a80fca4ee9a3b2fc1f23051a33d695789ded5db7b866f7723f3aa4aed426d119526d169a9c6f8b69cb81a7cca7fc2de7f97e04e78939981e641f1188a351bcd785cb6d07cf9c661950be69667e4055fb1ad22f9b6ca9b97c46ae311c49d4de60eabcde5ee369695e1e60d0884a91831b8cca9e10213)
(pk 9 28 0x2de5672b54f13545279a11e8764617999f97f2fd4657bbc28cd56d2391d79067f088db0b6fcb4a3744dc14fa3f5fde35fb48c7f6a9994611dac1fe404f3f1e52eca03076a5cdc1eda790bc5c0507d127f9e3a96111c662acd4f78256b79f1306478b86ea5c095a7c7291f125fb0dcc7915faf397de47c497e37e11bd6cae31fdf9053ca254a7f1dab21716cf172ca2a34f80c7a51fc5734ae32fcff6131eae3427fbc0546c38c6664d5fb7515ec615ef8d1b56daf330641ebc0f992b8c18e6ea3257dbf2a61214f4b9b47f172d0f3558b9e611ba970dd08ca37b9825a5daaf372dcb9782eb994485deb33bda91ba39ded51bbc4a314c06ea636f0bfe2425996bcc89f92526e04ea35e831cccc6e3d01866b4b9d1ba7f0de4e325fb54d4fc484333f3de8e7e5def12cc33c26a913081098da3ffc9447aca031bcdc60c5cb9ad355fdab1730bed307cb982018b983f9ef3bde2579ab8531b84d55f8dc5)))
(br 94
(pk 8 33 0x7d81e5981efb37cd3f86778a4e7790bf4b5b6229508e3cd53b6acaea09d17d49caf2dd67f6972ce1d1bfbc42b6df78c7895efcd180ceaf79bc494c9d1ab18f122a36adb6898a4aa2be83d670f8167ae2bc5276d83e951133320859a82370828911eb167f5e20fa54892d0771b577a23cd9d43437b685f9433836ceea59c3ef23c477515e6db07a351183e5adaa3423f2db0483d348c78a151a2b564772631985dd57afc9e5145b4da491c84c80bc46deef51b681d7f220f32ad2cc788b8b3215857c43c91798c9672badab212fc7f57a6c1a3608a4a11c7acf906a947672472cf3409e611a662391953210b88525c9a73670351dd460bbfa54037a4d789f7541f3cde4b3ca4af63f7)
(pk 8 22 0xfac60ce3ee139ca8bee1984c0ced2fd40679798a9450eb5403ab3dc076cf7422bed03bde34b87419eb671f314ebee11fdd08453b8675623d1cb67b9e38cf2652f7e81fc8bd3066eac8f5b5aa28b697a4a9c375724d2887bc5b39726a39e405eeca2d95d4a93d47e58347bddf6c6b57ce086c0ce45b57769bfeac6a35aa6bcd3ed5028dd4ac10cf9701d9e540172ca59cec548f3d43651b5714f9f88c20403ee0f867d5ab450dad06751815151ed57d2d06b5ef88ddde78854a38b6bf)))
(br 104
(pk 0 0 0x0)
(br 111
(pk 5 13 0xca615fe9f018b6234f998357c406b77a8fe8e5bae4eb8617f6719c36d5)
(br 190
(br 122
(pk 6 27 0xb3e5075f17bb4c1352d9c169f16ced1e01892cfb6d58dc33de328ce9a2ac5b438278c19c3e61e0bec8e5715d686ca2398a9)
(br 82
(pk 8 28 0x76171bf1914d198dec6ea42e0dc8b5233d57d9ff590e679635b7f1c17d5994042aae2d2e891bde24a43cb306a68976ac66f2167cbea63a3216bce59521ff59e23d6bc846420b560d1987cd5f72fc831cc579f272fac6fa54cf68d112105c5e2328b6ad5d72a6906565fc209ada9118153f0e609febf0ce8daa3688c38a936dbd945b34e56a3b215198c17aa5ffc422b1376bece0af171c7d49cfc45b5908da9d637aba4cdbaa0b96f96182de0d112d11a4f963b376bf0ca503fad948e8d53e231bf6b5672d086c549067fef)
(br 94
(br 98
(pk 5 13 0xd95a2d19d8c06da9f6a97e172cf94362ab57d778949fef)
(br 90
(pk 9 27 0x369e631eb3b0289b6c335ad56532e0becd46a52475c4a5c4bb5b199144e3392cdf64bbc3319ecc879ae3b78f23b2d0e804d511bec3c5a54fb9622be098257874f9b8222a61c7b31e82c84208cb1ae5c66bd21f643e078c66ee5da96ca26c68f476a70cfad34209e2fb19a7c3dea423219c3ef1830eef65618f4657763172550f6651a5de308277bc4b36dbec8e11813beeede2a465c72130dc8d8ef06a370ceee6883ec6d505eca3d8544d3e9a1d80a3c9dc1a83e9f35b58b1f79df7719c4ee2e44d269f1eba9ff820676ca3b84171cd988c120f03dc9669aaaa263b0776804db8c1ec6a26db0ba68339d83ff10146b35382de028ce1ab1a7f8f90f973177b83ab4175ddf12774d216b69f1692ed944af71b8671d8b5f396ce59c6cb95dc3511b044ba7c769a7900888cde261e516d7171cd90fa8daa42471521b0d)
(pk 8 24 0x1c91e579779363041fb6f4f8dfaa564b3ad632cfb5aad590fc4c33647fbc5b67c87633d9c3cc9dc6767554f90ce1aad17b67ca2d91c3648d9dc8730efb650dbdca9065d6ce21594f90dbedee47152af109c87c03c72ce63c6796aaa6a31ef9ba89de25132fc6f59dd63c11e0ca4636f1b221bd3b95d94a95ddb0c577279fdeb6380201638c7336ad9d46bd07ce4848e1b0d359c8320fd9c3524446b76d5aa7d136f0cface4d92a45bc7639ac6c721bde17)))
(pk 7 33 0x73dfaee0d41f28d9c54a4cf7050678f7d80c36c6a7058b380f9d91d0e03d906bd4720a6886d8f68ffa52d6a81dedebf1367294adb3e53eac03826d5fadcad9b25cc5ad9b38a94d72ea31103be60f8e6760a68d61d4a1b79b921d4595aa9f7f0663a990f5ea35d921d1c460b65017183a9f0da69b233b6f79836a033b0cbfa96c0119cdcf9))))
(pk 9 32 0x1550e3e60f8718219eaa179734a5f45c2feaa51d70489556ab641352a82b33e3b4b433c5fad33fd95f66ca13646d733a275a76a8ccf8ed0ce172d11578848c22aac38fadf121e25e9488c45c721e254103ac34c3378bef5fd3676fcfbc72254245222312e8943a3843a356b5982daa37075e22201422344de8025e8a64fa1a1c459bce1e68fa079103cfbfa299665f88de3ac8a3637e98ca6c1a9a1f173014488cb9ea8cc33baaf759097e0d792aa14d5e9f6dbec01e710dda712a33c5bf59b67c6f19c8efb19199107428c8af55523a95f12bc0b81be3296d2d0ce0fd60232898a455fa6e30338332f0f0b81aded51e9e2e535f6576b41f2fcaf4a58d1447ee4d3ef589f9ae4af3ece2399b3a910dee3fdd308a1166579f74ce4a8d35cdd15fc716dcd26a0a6d1aa257adb118a6d23069a6640f79c3))))))))
(br 115
(br 129
(br 161
(br 99
(pk 7 25 0x14100a1e4b96b2bdcb8bf96d78be5d5dd6200f15f2d8e2a07c4cf7504ec4a42f4c2bfefc77056c128dca3509e7cbbb4c3a6a416460ad3c158bda65742033963baaec1f58bf22c8eca57e574d9d79548776e8773ebbef8f7d5b58be230bc2b429f58859df01e5)
(br 93
(pk 5 14 0x6cb053e9b35e15c16186fc5916c56d5a7c6c39f4106f7c2f5d06e6a3b)
(pk 9 29 0x63863ea4ec06c55860f93c8eae3c45927aeea517b5e3b13caaf5e37ac737e5a62db4bace2b185e5816597bace9ad79cf1ee2b4100805ab5041257a941f1b43bdd1ab54acbddb2a546ad53d21ef56723ed89e1582b3d2b868aac54763d15c2defb6fcae21547740fe9a8289b8e5d34d255560aab9db0dac6abc62f2c0154612966f76b61dab80a68e62b4f17694f70e85faf2f77773576b3e7e4fca6752d887a9f2bc9ef736d1c1dd0259f7baaa4f5ea83cb18fa90f75e6f1516cbab3ac5b25f8df89a3bfc8438b2bb8083cae78bdd7bb6c36b5045477a54a1bf16d559a8dcf6a4541a2176783165772ba822d8451d8a84ea5fcf2c8b7a0562abb72d3c8b867e45fad670dfef87b8acf9369bcb054ae17cd2cb5e0a8df9e7551532cd291d67173164550b649f4d3b05f1dcfa6a1c1f59c8ed78b24ffe4561cb2f0b0d83a094d7cf9a6f0672ef4e5d56d9054593b3dc9e9f9a041d9551b075675dda697b7d417e758aec2b5e9086fe7c8e1ae42b8db7caf85902b4ce5dcbf585e8e9ad33069555b7d08373507427f2fdc0af9605d6c38308e2eb7bb56d35d29434c10940550f2da47615a94150af583443af397eff93f25b1ee5f3eb3e5)))
(br 89
(pk 6 17 0x6fc7bf2f0c1bf1b3df5f2f0b82ead79aa638df9ef3489225dd03c348e2b16e99ef626f87c15bdece057586fda6ba08c4237141d3979a69bc7748e5a891d8de1e59)
(br 167
(br 160
(pk 7 20 0x1fb858acc6cd54a225a2d0ac145b2a636dd08afc5bb66f0150c230584c0b759f056238934c955aaedaf04c062d8bc5900c56b753ce595e324f15ec723826db60ac487b2055ca69a95a12873d7731c7a4cedb6145bd5)
(pk 9 30 0x2b34ab982827cb90c7755da52b4de0b179d63c9491f2d1316ca32945a89b1f9611b445b0741321aee2f01a6a76b50e416d2c72c8b459168b26f6ac86e395e8995025b11cc1f59f4c2d353352918f86744afe597e2c97a1f0b25b0b37246b508ddc2367d6c5f83ed73630c1f6d93d7bcb35ea406d2e2b35f3971cb3505b6b558b4d34320ac392353ac22471cd6a2d8ee5422428eeb1a9adb0b4251dd4d8269f019bc59490adcacf2724b4f5efc8b13f28e21965b61f13c06f12b273ab1dd02c2c93cf136df9054d4158590f96195dd27e260e81cee6474eec1392b82c132cc061bb2ca6cac814862bd334c59b53a8bec4ea7515ddc8c75230b21581a7c2c9d8e4264fa526984ff202a78108c7e67f4dd47127f5ef708c3a1dd882bbb81d2c807520374434f338bd6e1f01ad4de02bb8eead1533b93e89926ab08ff2895efcb79ebba942248c5567c126cd49fb534d0cefec4d61e1cf036bc5b4aea9d4232a72cecbbaf704c1d60ad5b6d790d13d9))
(pk 8 35 0x37e305cb20caf4911d607a1a4ba8416ac5b116a4c13257eb519198e2178834aaa385bf715a3c0a80f0dbd6a75d30c946df2adb11dac45684f88c8ed4a4f2f59060b5a8c83adf69bdcc2ec8b6d7835c72fd358a3cfddac4639fe492f76fa54c753a697ed5b382a048a453b00b5e78854364ffcbdce5eaae9ee378dfa6c643c46fdee2b2e96ace037a72c36d6c2b2bb5e0d5e87cb3887a61b72d1437e8f798096bdec4376430ac8a765a59))))
(br 125
(br 119
(pk 8 30 0xae4a9787689018873bfadb04cd639e2eedfe436d585f4305d1203110aca812bf34ecba64f8ced909abba2ede986cd3fa9289536435a846aef706a2d98e9501b2a9c7e45769f2a55e8679a9b5ad5907594ae951aeee067cad4862da9d6ea56ce0b6a95ad8d396174cd7152473d132be8f05871030d91437679e2dcac7d34d3795e92b6706f0ab5caac9a7f407fea267cca9f615b50c02925da79950d9a29f6536fd3b25594360a8b82ee0d133534ff244a1d8df5e2119a72a5706a154d0566ac2ab2aafb92a147a655c72ebec7d12894061b3c5ef4e7d02ab26a7dc168f45118ce0bf4c9ab4a1d677d1714b2a764bb573574e4a8cfb7cb01a23cb7d6bd24d714f9538671bf)
(br 159
(pk 9 33 0x304bd1532e982774af2bff55da8f5a820d6da3515623cb58826921cf5b819c9ff412a3156d2d784e431f80d7736cc77e453506dc544f7251c904c7b39f0fa176de58bcf91558cd4a31b118fad7e9b6fdacdb3075e3914ce2a31534d08b7d3114d486a5492d9b651b6c54e39180d3c0f7d2ae3e0482aed7a39b8edbd2ed483e920b2188825466dd7c551a975416bcd30d5886c46c209e14d63c4697aede7a7a82388251f71d46db26b7a2dbf2d7ac7ee323e7e66a236b0ebdc06eda8269eb3911b387c856c6d9ad5f94d5b6b388c5b528afe982322698c75d0d827ad55504b98ed8e4e2ebc47b3057b60bd9c1f306f4150323fee1da25214d856c29e23895c346a3759ac551fc3e5e52aa05abd7a0d1107c7a430ce6b94aa6f730c8c411c994ca6d15e588cd3579a46c136ceb1bf)
(br 196
(pk 0 0 0x0)
(br 160
(pk 5 10 0x21c2284564304df5345621fb121557122aa85cafe5ac43993b25e95e9ac2e3)
(br 208
(pk 6 21 0x69a6b58674916c3689610b8791b3184dbff94dd6b10ce6b1702ad67934e3eb3fe5096f2a69c931d7a4ceba159a7774db64f9)
(br 94
(pk 8 28 0x6d675e937dda4fcd39f9a99e2c6df6a575551163016ceba9295f156c321a1df48f9c41bdf3f34e175a61bfcb7cec9fac3b34cafaea7d1aa1c366b4fda3eaeaced48681e50fe48f8db057ac64f3c5776c4fd9d0ec36d5541a2da6f5b2ced486d5561bdd0f27036df635d7b82af123b9345511f5d636d43bdc8549da91116f5611c285e2358fab28761412bd3c81074a350f4f81e8406dfda0b3c447f0512ad5ef94d38937e69a7b72a057f22f9e23c91b0c1f5e9345f2a0e21f0ed6e40b71f4f9081f86fb4eac93dbe07fb8ce1cfd24af45f16d4a4f08239e1b06c8c7d0f353594ba82d6dee722b)
(pk 9 30 0x13505e11882bd0abea9cd3db36f7c78b90bd093edf5e8bcf2c74adbd3216f855f54e171a7f695ee7835e9c82879d6698288c42ecf06bdca225b7a6fb35fc9f21ae7cfca149b3854559f2a5634d436bd653b5d1a6db213c88b187bc7df567cd46d827a68447b6a71db7cf127855ab7d9f0473b96d74559a6fa5f0d9f5121b61b52221a9bfc8c7a74a9dc4fbdf4e4a159a6d6c69f6fa8d533c43bfa56d6710bb3c1b565783499d4abdfc9a725ee7caea9701497a269bfc8b7ad81b1f7ba95bebd6334c558678a1cdbb3a481a15723186d5312edb588357a92ba4459f6e4e15fe56e4ce929f29b6c85f042ce5887e983a7893d2706c34238dee39fabdfc8673e45bf3c6b0362a0f95ed6e3e8727f0d7a69d2aaa0d34cb669d9c8fa14dfe433b642f6a0abdad99531c9377)))))))
(br 157
(br 158
(pk 6 23 0x44bccc1eb179832fda53e031bf68de57f985622721e6a78e090e5c74ab7888ec2ba308c7c1bf0d119093cfa7235ea40f8903c6fd2aa332bc91f224aa397ede7d230ac5447b119)
(br 161
(pk 8 30 0x8f98304b6c840d725fe9aee651723eb3019a6af1ac1ede595d1c5beaa84d797f96bcfce98ba7311aaa80d7700be9ebc3cd7b8e5922567ac39be4a7159cb08dd30adab426937bcc84169f5541e92bf150bba9554832cdaf06983353a625d1e9f49d730820f8e28d5b6a305756ae52d88573961abaa08e6e39c856389b4b224eae1832cbf2e5d27539f9720bf2d76e636aed88976095721aaacc066cdab6b69388507835be576bdb6729f0b82f843f3a90aad6d820d6ac51a731fa735d4c698b97e6f32fe4e67c9290852e646adcfd154cd981566db6dfb5b068e6e5d131c5af7e42cb91596efcbcf69f958a2560addb45972d0994f3e5b58e7553ecdf944aa71dd0454096e9b304a4e0f4aa2c8553c366ba03069a9d68e0a82a60c3cba471bf)
(br 97
(pk 7 21 0xf91009ff2c09bd774aa04de3549cf2ad63e69abd74d65936bf21591e8c06c7cf90ad0617ec889fe459923cab946652ea6ad5889d1282591b3d63d2fc2c9743e15c7c1763e0a645422d78bcfce98b2432bec437d188eb718f2471bf0dfcb01f6f052fc0fa1a4adc83257642e63fc8567443c44e3eda9edf)
(br 176
(pk 9 30 0x72d141f110b20fb78564579811a461323ff930652e0a7a5af614d99e52771c4105bb7306a50adcb71c20f98b347ce5e6e89cb2cd5cfcd540a8c0fa380fb52a51055314de6a30ab4ba3e34291b7ed08c36ff693c3e9547430af231bf23e72c02476ad764d2118b83ea3610ad8d07c4895da4751806de41cf82a018bdb22debc2f7209444b75bcb306a516d5d88d38dd1ecce41f00abed05d0c2b004e4b29a888565adbfeec0f889697554b0b4b9d100f5d44d271db782cebf1b4bccaf07dc71040f1744147210707e604847ab5448d48e7e642895dfc973a36f93c6c8d48af2e8c3891b0bf2da5a60c7b33651d3e5d1d10314c604ca0c4a04033d990c51a3cd7600b7b1889183e44a393c60c041f6c8826be8c7ac32a00f2c2b79b8e796c9c83e42a369716673125dd1d8231e9e42e71bad78ab6b563b2c93c7b33a222e9388596f0bd061661369950977829a8bc082bc73927908191c0bf056ec23b4d4735d4fb062eabe3e0b85785e2e60c20d1820ed8a455a555c80f17d5820f98c1c4860f528aba10ed5b80cbad9449105444c184121aaa5a9f15b08dfe5)
(pk 8 26 0xdfab14bb6fccb2a04ca1f519594f1512e41995a40ab911a4204b1d950577277279062787c89ab57983182acbf2f3f293ba3519366a98b6d272c731972eb71cfe54af334c8d12ed930604221a4aa127dcc038d72e923b239b3954d4eac5b212fdf91f211a596ac8c4bb642c87d4a41834db4f2bf8e0a82a596c90625dab0ad4bad81502d589720caf283c71107c8e422d8565f983d78411151c4637c49081cff2f3cc7609cb01dbad6e6d79b4b260d24de04dad79560f3f9d29edb1f29516e2d7cacf037377e41aee01dbf218853d1e0e6a50177e767a68f183b1fc8d3956ac86d7b781ad302a5406252253b1a61a2e0b8f5855e396d5dcdaf34df2a083e471d8a88b730a9cb17810544b83e41b68f760991c86de1bd8395054ecaf2ce55d)))))
(br 161
(br 97
(pk 9 25 0x5899c47d338bb693f960596c596b61a941515adca5295ee16b154d6ec65e72ce5a3e99ece0a8ba72dbd67610afdc57a56bc19edd86d6894bbac10749fcb842d7672fc6fca505d92153c48e43ee894712bf2fab4c52f1df062ad1e05682082595291fa71f5893c0b5b9daf4549b4a092b22b056aeb1019e691bb6166aa165c95db64340ce898ec468a975b42cd29b6ae44eb61729c7a08b9ae9a62aaab591f9a6d856f123ebf35ed23e7127f2c0b0cd302a1e4497964932704a69cf8d5a263edbcb08ff5e586995a689c66bd5c5d72f6dbca09bc6fc5e8dfb4d349b1f0149ce586fc345d0af18e3baed8d9d8e72c420ed13215d2f699d79672f687755479771db64bfb39ac56c70846fc59db3bb0d3164339db67585c159aaaa267721594bb65f9672fd351c49fcb2950ac41ba5c4df73c4a9e993c422784a7669f9e4db10482497d177e267da72f4a1d96d6a6996403f96d31515fe452e492cb4d6a297a516d356ee3aaa8f156166c4af80db38df8175dc5bea062e82b02db0ce5eda58a6a476b2fc6bd392bcf60ad5676d528b3f9df)
(br 201
(pk 0 0 0x0)
(br 101
(br 160
(pk 4 10 0xe58bf5e60c1a9aa0d9c2f964d7ef94aba4f)
(br 164
(pk 5 9 0x72f961ae89dbf3a60bfcb1db918e1d5e8c1b5e3b3f3a6e5dcb71dec541)
(br 99
(pk 6 31 0x2dd71dd85751ab054642fb35568982f4dab6caf4c5cf3961a82b9b1d62a50ac10796454f1c409e2ef99dd3ff9439942a35b0e9b04d69eb1638ba20a8201c39081)
(pk 9 24 0x72f5f11a69795ebb834df1658dcb8ec20aee87bd3961f34fcc57e19afb06ae6b6976184314d7a5c1a0fb5623e585fea5557d991c1aa371c460f878c1d6c3d7c186af179676119670e017218315a90fca39f31505e6b43b0bcc08ec55b25f97760c5bd782a4771dcd30bcb234c5e9f1cc1f1c74b8aeb0e7b5f0e09e3517f1300e941675a1dc776ca7c3a0d306de01fcb0e7965fef8aaa62fa94dff906af56fcb4878aa7c57ea6f3d2e0781eaff6687048411370e0796e5d1a852e2a1a0eb5e0160c5ba09354f97eaaaddc771dc736bc208ec5b52b4c73cc72b80d880218372dbc85e71fd32677e5413489adea36371dab00b6fc531f2be4200a76de3ba0b2ddfc878de63e9935599f94d405e60907c84b3ca590b2378590a95f2f6176378de5fc77d65de260b79909a6825f941fcac75e6974f00ef8ae578c1b760cb72d8030ab4cb2d2de9f72e30676183c1a50c1cac1d891e6f899ad27e58165830f5f9af8585e9aadc76d22db5f6981bbcbfc9a42b4105ec185e60c3076ec72cb9706a261645499c165befa7cbf589bff95075f140bf1a9ab07967e5bc59bcc4688554c86945b34c348b62653985941b95d))))
(pk 8 30 0x1cb1c1d762d86add69a953eac8f77c9fe381a1f2e6aae975dce5abc8baf618e66ab9be1142f7f045f6970ce166ee3e7970562e3e67c93351511524b2de6fd880aeb5285bdf358ceb18a9a96ea5c2f35d397673593e1c796e46fc248be24561750e2f61515ac2c924facf2d627a244f653ebbf51598a52efa686fc1bc7702cef9b22ea524f5e59cb6f4d5af3e68272c39e2b16da6b3ad562c22c801139f21739eb390c94d4ec5bae854d30b25ea56f0ceb172c234f59e3e698562cadd9a7856b6451d86fe6ab10f1890ce3b6cbfdd8b60be59ace5abc2a9e0d09deee3b698b6aa835b2a50cec204009675a25610ce5dd0745b4d4f9a0e5))))
(br 158
(pk 0 0 0x0)
(br 177
(pk 7 26 0xa985e3e0820e247969f01b6d1ab792ec8c5d09195185dd6238a6cc3b520927a35083b5c708ef0e4f46b7ad935918d7eb11a532aca5d6d8bb151242040937a352788d95b2744bae48fda8950093d2aead353b99c55be012ced4bb15c4107c8aba92436551d88ba37e793f2f106857e597594e88342a1ef7)
(br 181
(pk 7 24 0x17bad9747776811cb875708d9759c8471534852473020fbf2d33c8c1c7eeec2294909777c1365460f5f0e2369a9f6a8c1f6fa297596c4c10d0aac38e645bd21c88e5bf30e775d5a67441aa307d4e0fda2a2ee977ba25b61bf)
(br 100
(pk 8 29 0x2bc0cf4fac2b45618febda6b6f0289711f53a976e555408b9c7c411660ae30946a118fcc508204c97323e2af278935db35e6bcdeba091dd6d9e3348f9060fb56db1ae3eba0eb488e54953782b4e1838f88c20a554e8d4f102aa95e0fa6b6ef4846502a9b5b07d1af988a0ce2b1dd2bd24878d5c4d8fd182ae45a0e8df8389157a9adf02458f90ed5183e9243030e3b92e15fcd2907606bd150563e178cfcb097d79cb2d929a57e45066b8ee2d9660f1592a12fcb37a942b7e74cd6c1810df83f0e47e2405f775)
(br 196
(pk 7 32 0x43836e36fa6d94bae39ca2966075a49e257a8c1a429bcb34872e688dd4b5e230e3997fb4c6859f21710e4603634566d74584338149219b729b33c4ba8aa3151a6325d6bce8a5759e21f254e5c3ba8ee975be8d484f111de9e637e6be25eedb)
(br 202
(pk 6 20 0x4a955e98e25a6fb39629b94cbc760dab329ccb1bb9dfb91757e59ff2a08562ee23615e6aa8ee5537cb2103a58d9ef45dd074670a92bbed9)
(br 165
(pk 9 34 0x35a9c0f32b4d4e8d76b6d6abb9a8d116dcbb333aa6f36ca7da58d46b1f11f2d472a4d894901f16c5b948fafdb22347f2d3e47ce5acfb5e6938711520c0fafc462d9fd327dd1176352e6d9891dd34d3412aaa7d276c8576c538110fd38414d367588e553fcb46ab592b78a7495d60b64da2baf0bd7741046f34d6b5fb5b637e89415f73c4892bce5c7c5c1da3cbf104b4f144b6524869f368df85c3a16e77b5b2172ff094e2b34c378d65f9c4163e1043e418afa5733b28e8877953e5d51841eb5569f1cf5042bd7ed1a7aece2ebc4f7bdfc8461cbf36f54d1a9e232716bc7b33a2c20b4490db2174f8560623ea36cc298a97e3d9b641f04aa68d46628d9da25d974d7dd122e7aeed5dbcc3b2d957e76a8260d355508cde60d355544a1052ad9ca78a275ad423b13692edb021f205bb383e44037a6ac0de6c6f2da41d2566a6c2fb52c75f253971292af1496523eba0746fcc18565dd457e5ee33807e3f673caf433844541d6bc2b4f8cb65f987)
(pk 9 33 0xd488eb2cce47334cd6d61e79210a884c91167342371255a08faa7564de3a941511e34b8b9554d4856f444c85e63b6caabb9ebd6ac44975ddf2e54bba69ebc29c53e5a95291cc2aaaca9775af1a64d3b14e552921eb621669dcd48ad8bcd529f8723e464217c97085082b3a7d7721ea79908bc2a9b6e94ca9cb0ee918976ac5f9a9b36211cd9a2efd84e596cc6d2842a5e5afdafc10a72df2c84b34a5af6e7969cb1577eaaa68ce0661d825f96ca87447b9fc9ad9732f5dda6adde511fd38a01ac3a53cb6c90a953595f95eacfbe0487e46f313bf2d5d8738f90f7a69caa6a5c9d1538250ce420f65158a555484b6cef30a76e79918671cd8303ce5b288f841d34776bcca468de3b0e92a4767228760eee588d718fa52d78d3d491af3d7c219b4102486eec1831cc46a3bb975dd92abbb5c5af657e451af371c73c6c7dc772ce60c7747301a52f3116991d883bba6f26bc4647eeeef4bdd591f72c5423be074675d))))))))))))
(br 125
(pk 0 0 0x0)
(br 100
(br 129
(br 119
(pk 9 25 0xbfd7754f84a45568ee86fc2083c47722540df92576eb8b57e078bf9abfc3bec0f01eb437eda3303c668960f5d240f01bf82f58e3b94b2a10a1e3bab5295dc15d78b74c160472d6d782db48c154790d296b83e0b1197fb600cff7e56e0995fd716afc16a74fa4c46a307c6cefdd57ae5b5c133bc0c3915daa5fa03c9f3ba5cc5f28fd986cadb9625c9baa97b5607f569e52f41f0097eebae033b3ecb63e9f9d60fdeaee3b68d528b5fc5a8349cb30df8b4e4461bfd71fd5e2d9b74d242d23b4cff655d6da2546bd1182c863b5bb8efac19aeaf1419de6c5fd794367fabea54991c465dd17c360ae5219454fdedb06d36b45a151182c3604bf1dfd74c5a0346a7f90cfa062994bf49bab832296c04d6be91a8745f289de122bfd4034300c8c167d1b0562936066a2fcecdc0f95c2a3ba948ddf54eca0bf7)
(pk 9 31 0x1b40fc39fc837b80893cf82b21f87d59f90b290e20c6fcd7fe9953ec1a240df99837f0eef5a0aa78c19b8672493f5d62d4705fdad3021ffb8b62b06fc2645e388a024f336a574366b0b1ff7c0d5a4ad9a73e93193f8185fa2ad5ea18d7c7fade6d6dcb3ffea6a8c1f391fe2ad32d193ab4b95e02156d926237275bd504930fc39d4b7dc93b68586ccadb14faca9335ab6d3190dfaf40c862d8acbaae1831bf359834f8561c864f12ed307e541c5cb0553437eea419746e4560d3d1e1e89fd5157a2b06ff4c60d1d1aad1291bf5eb6d12952cd0eacba95f3223086152be23565beb7526427fb2a4adc7a37e598d8b61834d11c3b6da605f4e407aea70262ee921011e91c653e14b4daea55ba0b43887153668645da26f6bbe4e0a87a9c87f7348ac5b057aaf4e7f22f))
(br 131
(pk 9 41 0xdcdf3ba4c5b6981837038f9b304e1d0a5bc5327f481e7a6bca3797cc75dc6b3709f96599f3f416df21a54c19685f7e57a516946a57d1f4983bb45765726b1bf3f25b0e72f0c647e40e28b4bf47279ac1f765169abe02e3239ae1d1dd819fe63a25218b62f82dbcb54e2eca9f2422e304c75ddb63d119f2d2c347c650e2a0b4f8b6d7adc37e47306432d3c4560fcba2a2d9e25995e2f2ba5437e7c8dcb5ae7e583396180cc3169cb05c7304bc5ac121adc7bb2882f682fb79b31c78fc76144bcc6feb7031743a01fd05ce79605806f3ca6e2250f7d91c1057447d703565fa79c78280517c5d25288c1abe0b1fbc758d5806c149cae583bad5db0c65d7fe9fe6a0a8fffbf900a2b81e2a726efc80f5b0aa9c50bbad15f96d9ad1c9acaa4c6efad715482c7cfa6b6511aeb0cfcead15b678cf857fda73f25b30aa75fb7915cb2196a3e6cd5554dad9cb0d6ed786fc563605e0725262db9649171dda35383698061d1198e15a7c9ed20ac6fc1660cbfea2fd95d5f93e467)
(br 119
(br 157
(br 101
(pk 8 29 0xb4bd6e0a5fc5bab4abac4b8aeaf1cc7c022b85c5c5ed2e0f4bb79b5d148659fa7ad2559b560824533579948fd9e8330acb8cc663105e41e7597a3d8df68a57dab04c7e032bd3e5f9cd64008f3ad15695e5760d1d7432ad029b31c75a8d8c8e3062fd7adce4d76bdfc6fd4e27e3e722f23fd254ae4a97d541fd6e06555191c8611a66fa99eaab0454d69abe80c768f8b6a571ce4d6ae1517adf0c11ccca2fb7d3c855adfc7fb74fb0c17578a75b8a9e4045bd5b1b0555c24aac30821781238b6a505192acfd69f396ad06a7557f23581199ac410df91f4aa302ab45fae577d6181bf2f0a80b2a945b7daa807f6609d5fcb)
(br 104
(pk 5 13 0x39b9e35cb015fcf94d4540cc7550a586c2a5306d3)
(br 97
(pk 7 24 0x12429e983eba0b19a7d26788fed70244fd632b9ae37e11a92e415c31a6ba0b4949a7cae1bf7d6192e0ae09ae39f8360a7c99dc720cb35cc162da94f9d5e1133828e5f4295cc720a76aa80b94052f)
(pk 9 33 0x125770282726a0709a158cd35a2d0d45d0abe4d745012f11759acbd5ce5d647f029685f354fb18df9354f8151fc31fcb63fa945cd14a5cf06d359e59e0820a8ac6ba9f71f5854d4b1a14999caed7448be72c1025e6155f1073617a970c05032bc0317c132bf5500be40325c2ea9c30dd28a4cd5257b8e4ce8a5d07d1f011982d775284ed34d90cfe2ff2c02dbeacc28058c492f69ebc057f015cacf7deb6d98cc2913afa9074668e5543e0a808416db5b07df6d788cbb148f1776257915c470519e194a860088f1567eb6369cf8054a3c80b6c6dcacf91d745d1049572011480baec30afd3d593ef359ed7450a5838f98630a56f5bcf31c374ba552d782c864961b0617dcf045c7c81506e83e9b3959e5ebad589772c299ae535bec3f816adc83e358cfece45473ae079d8b35551ce59ac0e3e2d89fd323e171c0247dbfa35d64564895adcb07df58d0d4baa6250e88d1f0500a5fdf863912874374575252e335ea22f8d65a0aaf82f058f0bccf291f019d8c19a9c39b1acbcb4c195f494d8ec2ca552082363cb353e8e4d53ad2bae780031296be86ee5417672e58ec46906d73f587dcba946a6ccb420b6d35c30500d5f5ba335282dfe394d50cc3d316d84bf37))))
(br 161
(pk 9 31 0x69a3e63bf28f0b82ea5087d303634f95eaae13f2290829b8909f7c81a4d240aa54db098e42ec036bb6d4a72498bb0de893b9efca4c570815366e7d295e2d885daf49a8a51e17554c1eacd3448bce54e61db31e4e61457f80693028eed24ecc157c6778f31c1517d6c7f7e5774da4e3f4de58af85e762d8ce4798719255f505594db6c1331c3385f3ea51f983571abfb4d4bf11b4bb960f1eec72af933a820998e148671bf12796cee9ad33f88c0a9f4d983528f963e51f98f97c0a628b61071f5188c8a1d2f46a59872ff25ed7499454ad6d5a9dc85e0604f4d94766ac29c21775e39e63a4d1ffb013d322f2d5c5d4fb962d9fd26638e78ed94ae2705476af9ad3e515ea281406c68ed266ac52c113eb3c5fbd69978d79796c5c150ced7aee5731cfec26e79cb19e295f3063b65938fbd3179835bb969ab29cb19c6ff68020aca1bf6304c0bf968fb5e6382a2453609ceb18ebf03c07d5351372add8ee9832670ce7fb4c76ea651db4c5b5bb2671dd17c954cc1e598e9a97f9dc5f37)
(pk 9 33 0x6b0296e33c7c86c17e4297daaa936ae9cb4d5cf88c2f4a855551b9fe1b31fe9d747130a2a55293da53a3833f2deefb119980499eb8a1699b9610471ac8f96b8902a1d079f916645b77f1665a9ae3b08ce0a833e978f88e5991eb033ad952a9538dd26db7b810271daebcc714a95f3fdcb1dd00f8afe99e3b493064511a28d23b4cae788c773e9a37554e5ca9b4ee8144bee4e1060f88d24d4b06b763ba47c6897dab82b2338beba334785f1aa4fa25e4fdbeb72dab52a4c135a511ac415babea7c617809830aab8b7ec19b0b8cec47f1a3805f6aa7690c166b377bbae5369f9d6b51a95ee36356e82df9119fe5e7f16dd5129f491f3846e0647c5ebd724ab59c8e48c2f3b6bc2b8160c8e579ac47340ce566dc08bdf91cc9ce59d8ffa6474bb150095c4620819ca8135c7d82fb36ad26793577a5ea3e5f98e4b84123bf21e0fc384fb0ab76addbcce375cb6971ecc8a8e104710ce1c77512fb1bf3c4599c8e534472baec3)))
(pk 9 32 0x8f08fed84efb278b619fe9f695ee2f8cb057a72c7f9498dc5e57c1a6fcf2d1f049fc55c7025d634ab52d78f4c185ac6fe4febf1799b1b49fe57dab6095d4e1b6a45b52be82a07b19feb99a2d7cb31fefee5eb0822b056c183e06702a55d69db82a7f177eb1e17d819c54b4652ec130d9fd460fa3ebd6b4ab5e5d1e8bd4ec2e7696f240cf1f513f22ddb405fca4b4c856ea7c5456a71781857c5f4480d8c0a7c6e015a957be53c45bbf5bebd2d4f8668f8974988daf8b672fac60cfaf2b841179cbca5786da6c1da1986c16eb59e2a2787c5772d6cfb2716dbfb4d611abe315a94da0311a6a2f3fb5e6dc3f9396c22db8e418352b84e57bf2bf0b3dad29ab0714368adc7396bcc70bc6746a3769a498369618b866d0b4bfdad2df1b9834961331bf13e7d1081677daa310a4980c7cda2081ba92db49d14af5707f2a5433f703c6fcf128b0d0e2d86dcb17))))
(br 107
(pk 7 30 0x3b1bc8b6d341dc6578732a5d02a2b0d1c8643cb69654f9f21b5bf5f2da4f91da6ad945c6fc95e0d658f80997ebcbba9b1775fc9ad881db538ed5b67dc6f1bf16315f97bb0de6870dfad4f94f31afc6e15983397dedf)
(br 129
(br 120
(pk 8 24 0x57155a83e329edb44841799bdaf0113cc1db366115991c53012b9e69f1daf34dfdad3c774561c27ebbcd743f95d8d1dd5aa4c4b80c3cf8ba1a01f735878fe6d4f9361c9b252bb099ae1a69996fd886406e24dc10f7f24fa1cdc3bb524a834da4e15b5d9c60c4aebaeb8e6f068e60fbdc83028cb5ebb95dcb2791e350de0232471507cc1b4cb36907a546c2cfae4349852b74d53e1b2791c65af116b95055a9e58e66a45641e18d68e4d58301e0b0e227790ec163562c18cc2ab54f00ba947a7ce8906336d53b48f41d37855ad6ebba6a44b8ac0820a8919888574cb5df358c9a4128550eda9a565a74d3cd66e43aee9a6da27cd214484c52e5769a247b1a886199b699bc6c876d3aeb46a1b2973fc56755568fae02a7fdc330df5db49fd7671bf)
(pk 9 41 0x1740f8ac0d26e1b3ff0445555dd85ca3760958dd60d3ae8ade47d6934790ddebbace0ada77cf908c84ba79d4304bd7379e63a7c2b529ae443c7ad5899daf6a1999049af8a5dc453f58ef0bdaf04eb7da6a2a95d704ba1593d1cc142306541d454f908cb6ecec18307862b4a967d70a82b47d31d409d6db04d3ec18fc31dd75e936baa6db19ea61c11f06541bb988d31d1217ddc1bc3eacb3554456e150a66a37e2eed62afe10e1f61a2e99d85df58dfbed05d9d163595b689556c2874e553198d31bf07e0b569ab780d8245306966a9b56ea891119a6c6fdbce88a9cce4b913268d57a3583dbd1ab57b5b9e929fc1f00c47da252dadfac3fd6c69b7935dad4c9d533f88eea2a05872557ac36d815951abec36d30a834bb7321359904c9fcb6f86f1bc141f0f0aaee894a48e60de63f81f879f32a127977dcd31aed343b78a95cba636e669c9894ebbcc0eeb018269f1bee6b5238290faf00563466de6a457969352a6a3769835af396bb82bd456f93caefdcd715c4bf2ca5cff5cdaf5e93ce8b52dfda3c1d9c077b3b06041535c0bdd0e8d466dac300e982643cf85643ebc641ab3983756f93d9487f2b1))
(br 99
(pk 0 0 0x0)
(br 88
(pk 6 23 0x77805832b67618ffaebf47f2c1bb54fb0a94b3aee8075e539bb7deed33bdf22f36a89b2066560df9)
(br 177
(pk 8 26 0x36bf20ba57889777c81a60db68d409c9a6feef7d9ac171badcfec1e673e47a20637e359b344d665dca9acd61bf23c5e6a4091a0dd3554ae0334df238ebc4ac7d86aee7c1c4357e1147cbf151b54d7a0ac3bddbc1b47f35f4fadbd9574ffd32baf40f825f65f9de2a0fca63e897bb4bbeda93a2156f4d575179672df24ad54d62e37b06d9228df8bf8754c09f5e38abb2bb640e33f22b2161)
(br 157
(br 111
(pk 2 1 0x220c5)
(br 89
(pk 8 35 0x26a166054e2f2dbf71cbbba944ebb99c8639336bc37e8ac601a5437fa96df8ccf06fd52b762ba55f4404d34344cbcaf5282f1bf5545d3510ed567955d784a978f663d12bfaf1bf5aa95ab1c5836c9777f1776dcc14aa2644e2466151c4acf2c05029a9b83338cd59c10aa246fcfe0350fe585f352dcf762ee66ac90c0c17d30eeb3185c0ae3b56a7455b9d1016d9f33e1cbd4e0b4c36ff6c13d39f27ecf1f2e59fd6e376b6b3e6a72e4ce5a1c7dbc9edf217e42b)
(pk 9 29 0x23e6d02b8fbcf5b521058d6a720d1b4545ce5ab8bbde7ed9364bf956a4be22976fb14cf2098fe8f9591fc0a3c675db6483d66bc1086baaf34d5dafce585f15d59b4830d10f6c1e44871bbb63e1f03e930d4118fa3d1aa24d6663c87a6c2c5ddcbd714d4a2ab91abecd6d93344a6a060062a0974c208dd4ad91b7e1f364cc5f29de7966c812d4d3acbfe31352bb02d71f7229c5d0fb6c0526d597fa60d415733ede00b0ade8a7960cfb0afda1ef301bbce8b484eeaecc1aaad580d82de4369779993dbe37e02a1e37e6ae3e60dded237e352633864a966d96145e03185d629eb20fa3e38a3c662a0d4e58183cd71402e4890828d5ab698cc5f1bf6f0b36183f2a6d792bc65155c020f005bc0df95395e2e01f95599c825f9453c81a2e778aae8bf1582a1bf0183d3c028f9e515f93fc37e15be4451bf27b063971fd2df21d7)))
(br 181
(pk 5 19 0x30e97da436f8dd2a03d68fa1db20d1b3b55cf2b57b86fd86d7)
(br 163
(pk 5 16 0xbf6f1520caf17a557a4abf8fe209cb7c86f942e15b655361)
(pk 9 26 0x35e50e22269c6e08f2cd35931d1e43154d74ce269daeb36fcaef59757e1bd5407f5c3b783a5383b675e83f6572d5544eb1bf35c50de23ede1f2bc1ab295c37fa6aaaa60e85c12a8e7a3f4c37e5feb6f55553da7e4567c967d934e2ebc59c6f0fab31f08eb0be94d6ff17e8602e523ef901e2b6a59d063e483bb841a4dbc6fcd3097307291fd2939adb32ce25fcd0e351a1f4d5532e99f2c1d0df80a5fa951eac83a7e41ed34ca7052fc37e7f80b94d7e61786e90c16bd43a6a7cbbdfc651bf60c59e0579a1d775a9f2ef63ec8d36f34c554a37a3d4a513f1bad4f96cb962f2a01f697995933d346a19ba269aee8bbb7a3060a99a256e7ce0b794ea269c554c3f15873ff237a3efc8c975de8a37306bf4383b3e1062569c14c1cab5528dd0e896f4d42b015f29f075f9456c81915f9c23fb522fb045db3a4df92bb642e1583ac249b285c5e0d529fc11ac7737e53ed59e4b3acfae10ba96b2cf7a5ec9935c8b3ddc8b658cd2fe3fafe54b38f32f0bd66ddd95ca2cce55f967e4ffaf23f15bcd62b0bed3d48ee8a353e3fb535dbf2c6eb5e8c908cc1d0ba28df1f2fc337449bae2a24f4f08e672e646b79e4ae7fbf209b56d76360f69a637f2d86d4090e5745df)))))))))))))
(br 160
(pk 0 0 0x0)
(br 134
(br 100
(br 129
(br 104
(pk 5 11 0x16e2b6a728b6345b0ff31fbd641b5b6bdf42b)
(br 184
(pk 7 19 0x2f488c95edb392bbcdbed74d0cfdcc2a54d2cc835e8ddf1fa5a4d15fb83d73495771d90c66aec061b4aa234831bb1c74fabb8866ffb0aaf51d63309116c36698ad94b5fc3f2d6da942b623a669eb8557ad65b84d3ea22cb5ec0c8b6996c9e6bf88d7f1ca49456621963b777d1535a02fbac6e7f16ef8b695b4663b2f)
(pk 9 26 0xb76ff1f4ac7448ec46a4ae59aed7f3ba545eb5698a5639110ef6cb5720cc213f09f12f1dad4f8c91b926f6ae15951ad34abee31d6ec6897951a9542d9120c777a6be936d57495cb528474cb4de4df891dd78dc5e8b723b5dca8d4aa6424d8eae0adfc4632fcc8f228b3790c83651ddccaf0d85a6385bceeae223b6d3044456439be244f56d94925ad59ca4e6383d9447cc92cb24c5847e2425cc4476025e9553758c4d7177d30196eb47f95f617c5ec27e1139cb730ea335c3cb73b036ff53ba876239f30bf8b75c69ddc0cbba383dbc615dc764657dafa545dfe2364721078589ed7ef8b524a1672d74f986aa0387169f816d732059db7c5bad460f023dbe24ff71bcd495f554070ee599832ea57e1df69f2783d4e0351b596b5c86df0d9ed353716b6dcb6b6e3b5e57391bbcc44163b018b309fdbe8b2b66ac7ee5a2c162202f8ebbd3e394d7b4545c61cb88c37722a38f6520d4a37b4cecb898a3afa15e3)))
(br 123
(br 104
(pk 6 29 0x267ad454af6bed5a9db4f27662144bb5b0f956cff71554d34a80d4ecadf51856d6dab1991505ee5c75e0ab90564e41a946f8acd11fd6325e08eb659af2bc450e7f3da6dea3a317d)
(br 178
(pk 8 38 0x26047f812d34cccbadaf60dd2a94d4275ac78be92e5814a23d751ad8ce1cffd230c7de4bd0eadc19d6e938a3e7e2450f36d1f4907add167c3e4081a242f4cd62d3750184ed6db144512232a95a9fef8c5b7c015b4276bc091fd2f6fb5a83a8936998f5354583cd2028907954a2dfe6db76fa2a48d90e028a9e43b0a2e198412beb76b47ce41e8a3151a496f12bd6f0331b7b06dbe9c5baf95a9fc2e7b37e523e87f7)
(br 184
(pk 8 29 0x578638acd37f8a6051910a2b1b4df8bcb5164219ccb1a5665a0f213fc7cfb9aa30bd3408ff0ac070eb11fd6f2d7837b61888fed3fccb610ad9433a8c9fac8a3a726d458138f9fee595f51814cb0d8bcda2e8e9e46f7dca0d91a53698e023d857f465cd6d994cdf10ce5a8e9c9e48e9106dbe0dc7be8098a5419c8f1745b8e11f897aa922caff728201faa510ad4a524f0d90679353accaaf309981b314748807dc023d85665ad5f516a51b0ced5b083c226a7cc338bf6c66368d856c14596fd2ae395b5a9f5bd4ac2170cebd578063a92794d7bc7cfae6dd)
(pk 9 42 0x7f16ee68904a1c2b3cbed5ce5c76ac7fd3dbf494c3a7c42bed2aaec28b0b9bc33a9cfbca217b519f5cb65899eb757b337a8d8567e9a2c2ec1b98feb5e68fabf58f37135a675a9f29298e117855f4a25c17a24f2695a233fd3e19c66ca8b5771cf6546b5f4956aa34751f4185f2a9b4e41e9501b6d84b32171d464f47d1d22d7849bdbe2159bd3e5a7ca2c452aaea5aa8ffad87b725ad6db5f49dc45af0935779b2a3aa34fa2c45ada95416b72b72171d8e391192856b9a3f34438cb21fe9ca9db4cefadfcb9a352f00ae63d18afb301f98fb659dd1fc8c61d65a9e5ba8756cd78f735ea92699632a9999410c779b8e33e5999c5f58addaee8936d6c388d2b5536de42f8b574aa3d912bd1fbd05194cb339079ed846689d61cb72f610446a3178cd130e32d9dd5e0074ee68b39e39090f1764f07f03166f6c243ac42fb57906e38971ee82db071d6235050ee3999c7aaa2efeae295571ff5e27da6ca2f53a2d46afee36d5cfb1eda1590968b5b6fe88551dd0adaf0822351814d5775bcd08c764e31))))
(br 110
(pk 0 0 0x0)
(br 121
(br 104
(pk 6 30 0xb7b72bf4ccb5c44292b270c988add9e368a48af6668b1aea0372cd2470183c66c65fad413920ceb4a358aae631bd15b4ce7bcd0575b0575e0ab1af94745b7d)
(br 178
(pk 9 27 0xcda4ff1b8d319f9aa67fcdfbe2691b8cf8c330f08200dbd698c198ce38807f6ea23ac93893fcf25adb23aab2908614ebb73da9d94ff019f293635b6476f1ed6f6ae58f5a46c690525b6e4533588ce68b09ec270191c36931dad5a60422b46b780d8d71d2699e38b5e471eb1e9ed0d394e35e8865b8ce9a574982c77a4d6048ce42dfe3ac065ba7cde33a4cff4488db64719a32eee5b4d6e3b5afb81bd6219d815956e0f51b6be27dde866093c512d6d7751c50552f50dadedb5e9a19cc4d6199be2a7dc74491cd6367f833e57c48b4619fd84a55e7e8b5b6ad6ecf1697c1ac406438af70f187591b6daf070633bccf21dd0db7a262b6c03848d0ec372a9c8e6ab2463f30191c16234fa9c8a45375dc8e22b122dc5731ea68c7058cc441baf97519c5bb46f0c77c8ce72976a996e134bd819eddfb252b75aa3c469cb5b2d79252aa41988f5e11ead2a5df703397af91b8edef14275ab4c067b54d954e28d6d118105b1406ded2371f)
(pk 9 31 0x29df1574f8f5a4ff221b8cee5eb7bb1ad5af1998ef40b45195a6543b395a347c056f8ac6609683e3eda3bb994e99e7f8ec092a1bd1ac68b3ee61637daeb00ebd1d1f24522e4bb88998eb2b4a19fb91d015ecd2f0bdafe90c7c66c93e234467578f77d1dae68a56caf01ad55d1f5ee1359f5cbd8b722abcda5786ecb19b1a24c71f7d2cdbc8d64823f13dc9c3bc6ad7581b45392169239accd24b36352aae8f846e6930b3e87b14ff2d0aaa32a3571239f2c7c735d2885f689218cce7098e551a48b1836b51f634665e02f73ce3ad7e992bad8c4c64dd52aa65795c6ecb3635bd6a6ba0a5511d7923b8cbc3324370f16be469e144906429543bdcf652bee59fe3d2cc8edaf89cfd2e65a4719bccf37a0bf190bccae0f5e95e7c968ce027d3ca3ea52d6b61119a011109c061b5aadd392bc29528f5d48657da6fafb65934fb27dc6f08eb5e96b94b510eb5a7c18c9e63afb1bd1d1b36fc054694b686fe98933cd66b31352a0fd067b7f1f7518ccde74c0ee6ed247c62b479f70120ca0de817cb394d7b5d)))
(br 178
(pk 7 25 0x8721ccc12da76f890df6bd79a1c94974cc7fbee6a47ed53e6d8cca78fbe2f611f0adaf36dae6d6cff8fc62b2f6f201a3c3a3e444b8c0c5f44add4e371de527dc8bd47d1d697b1546d706e5af8add05c53cb8e9f193e203da7b44b5edb27c6e65db3dc7c228e3ceb9f1a71175b8e22f8e3159c657cb36f8ce1c19e36bd546cc219e3f775)
(pk 9 35 0xf6457906e1db7e4412d7c468061b2148a1e3ca0cbd332e6b3539734a4cbfa955715c57b9dc41b83c6695573597eac196ae450efb199f6f5d5848ea7322d23c7c2ccb55c237a87e39739548723d54b9b5f38f15956aa319a552d939f50e9f2d3fb29ed1fd7a3af722419db7e45b6fb47466aa9aeddb8e9a897505abc67dc93e99693a7d4e7b7d96b6d55799e71f2b611c6f744b5eaf063c3abcd1fc5eda034fb4c659129e3a79452d47dc8d5c3a2eb6310ca3e09651788b58a61b0c43c0f948d3310c5fea55a98e18978f6fe8947433b8e374708a253dbca8c11ca3d91fec128e9e5ac3394f1f141bd1071f28d1d01916b17bb6a541049133697dbf1ed851e955a5d2462039a844796b3b6bd4632db2e71f7c5f47f41ca718628f3d91d8fad027a88e8ffb9c83b6ad120f65fad68fbcc1643114abacd34c6519cbc8ea9bcc198bc33a948bc98d1f7f6fb5ca73ffd7511c0c379201ed2f52a938b82f34e5eecb5d))))))
(br 94
(br 121
(br 161
(pk 6 27 0x3cc671f347b578e278941b987e058c8fd6756d2e9da9473951301aba42aaa4d639445ea747c7b377c524f8c559df9)
(br 178
(pk 8 39 0x19ccafc8556154e92d20305cdf8fedd082d32388df71e0d1b9290f499fed531a1bab6b64c60fb5b2b657dc75eb4edc0fd19e6ae47cc833b5758d4deb8e576b026a43d9fb68de3e367bbf27e5f219d96e7a25013fd6e575eb3ba26a71dda9a4f647cc8263d0183aacba908a92383c128901652b9feda3cea8f233af568ae7c8555541f7e5adb903a5e8fce0c1ec28c9ee1f03a39e7a3b1dd81d47b0a6e3543a9f5cc2633a4c0ea186e3b651383233ad3dc7ad6e8c5563d2d7d86d94ada480c86d23b1b87758b719c134496f50dc373d89433a67e433ed10ed62834f68daf7583e07858f5954eea19cf14491c4672c7f1)
(pk 8 30 0xd343452262d0fe3e25ce46e7b8ce03e5d142c2e6338ec672a0e9e2d360a67ba9697a943977b190ce73675886c4b8e672e022f7558b2be24352a82ba8ac64dd6c1f6be0d7c84d3319cf639d35702f5aea19c1bf107c463763238edf63347d35ef6e05b04e6aa0ce9310a72c17c41aaec0db9d9d132dec5d4647307c6ed35c4af2ad6a563934ba05c7e6c34d74717559fe20ceb732c6fb47c02477d8cc36c68fbe45d578de3a5b9261ac683ba26f3d772cd55495827b2bf64d91b91d5d632bc57d6d6cf78fb05a6f8acf24d69a0d6b657fe4d60f8cd1f392bdf949b50bcd9956347cba32d6719df90343a929ecaf4dbd)))
(br 125
(br 164
(pk 5 20 0x6a68fd414990d1ecafb2bedf690ff68ec6e391e74d8ded1f5a9345c66bd)
(br 98
(pk 7 19 0x1db9b5c7a9ba57aaa9a4cecee8e83e5d3931d5c56004551f8f174672183cd37907cab9efadb1e8fe33eca92eed3219e43382d6ac663eb35ad0d9f25de1d354f9e594fc33b190db537850557a57d2158d6e1df5be8fb5a6d352eb91f50eaefb4db7c33b4df96347d352daab7b)
(pk 9 29 0x174d1b80b0413478ed256fa6d46d7474e5a6159a61a2bbe51f5a82e155d0f91c82d9466cb71e69f5747a94909cbeb3e8d8d33efdeb10aca5a94b6cad9f2bd17596af2687cd78cf2018fad48f84f47cfd1db7923e0486d6cac63337ca91e45c3ff193dc71bb48a906b7c049ba7f7a37fed62fcb8e154b5a6721b05995f2573d210ec161e2a0cd94547cad1db5b1f3271a61f7c2b7d10a0eecd07d85db51ad6dc836aaf60ad82175a9783e5af1b7d9dd1315319e555bef4c339c9960d6b9363a2f9510f7ad30aa56dc1ff8c541a2efd0ace57a19d3406d717a3ab7a749439c85db5c72d079e446a820f9669521aba2835136549c578eb4c365dc23669aef921af5740c77b74d44ee6cee5e052cc2aa1c4295b5ab7d774aa725dd66f84557028854a5770bbf289bcf5fd5785f8c19e48db7e61c025beb854c3a69cad0b80c7a4206d5e2b2b1915b67cb7c4672021e13caedace31512bf23d7988d2a6dc39edbf7a2bf1)))
(br 165
(pk 2 2 0x11d3ba15)
(br 101
(pk 6 23 0x5d7238f9a8d6e80a9d412a907cf2aec1b3f8bd559ca6eb228aa3dedf45b5b83cf272bd456b62f6be9b1f057647d5733174057771d629355679658b4cb9552917f27e17d9c9f59c67)
(pk 9 38 0x438a91b6f71522a0956ea4efb3fc469a0ab923e43ad504090e47dfdbe153f91e9fea0854858e6690d87df639bd074863c0b5d03f285d7b858a901333dc560d00d7260856ca9ac7df62cccc9ebd06c0aebf28726b4e4d55fa174566a5688729f71291efa878fa7cfb9a7d8aa69aab71c853c9ceb0cdee05957b3f0a9a3126058fee3a4fea54647f1b5e91cfbadf98f47b2b0a42034cf39152fb06a894aebd196b3f012be2a697f8f9ea3b02ab2f6922f0ae9dae8e8dc8610dd4553ebd0ad46aaa55aeca8e9e51f7d068bd4ef7d9450f63dde9755c35e08ac033d908ca6add0117add62ae06d7524d735412a5af854de85dc77e54ff4c1aa815ae8bb352442b8e0f869ad0c0115c745040fb821aea2735b2eaca155f95dd1c870dad01533447f49e4717a8d75556b90dd49b89aab6c96b5bf2e42baaa031cd1327a8d94a97e41f214491caf3e56ed75e886b41e02c9edf3d9520f211e91c6c2ea7150a9953ca2fc47bb936e3efc83ed62bc6dd48fca91c5d020cd74e5a5befcaf41a577d9f3c8e5ac2eb15a95f0e3b3e8ac86d96580ac7ccb4f9ca541aca0f1f2bb9c85856797b19c79bd8cc2e89a95b367)))))
(br 178
(br 76
(br 121
(pk 7 26 0xc99b286700decdb4350bbc6793ecd5d78671ccff50bb311ec09e9eb3ec551e27b3fd33a4ce5dae5419430678dbc6c6e79f293c645ad8661b37ab9a74eea2ab6f2b95cf2eadda93e7dcf7a3073c670e785a7ca28f1a5da78deede7bc98f78a04b5953dd74b5a7750dc7cd2e7b06c4fb4ea0ded4aec9d7e226c8ba622d2931b354c4b5b15195b31dee7cad)
(br 165
(pk 8 32 0x37a1a7d2609b482ca2c2a9beccf209df2324dde908f7619dcb9d87bb47d855384e9ab4955af47e891cbb1f2be6a96f0171f79308f98f510cdad08a734c7df64251d54f82c8633bf9535bb7dbccf2976bd027d7b7b5b870cfdcbd26c677db1a9a95f23f4c1aa4c0c876ab5b0aa0b1d1d6f77f87fb4dfca904e7af88dfb208b7eac3786f8f1bf082c048e976a9813852b6fed5a9c2932a192ede405f71ebe2f69223991ef1ad90ce8a2eb71fcf9450aa8f8675b80d25abb1)
(br 163
(pk 5 14 0x1fc7c2a4cdab2b83be94dac51e428eb76f83f7b020aaf96ca8c86d7)
(br 115
(pk 5 19 0x87010795cbad78cb58d6cbb2d78d8c42e0bc93296daba913a73d9aba647152b1)
(pk 9 34 0x4d46204d594d416df755bbfa3cb7b3c00bf93e1cfc6489017935f1f15bb526b130718744c291ebedb7ed5a3f261dcf9fe03692b20d9520e8cbab490e8e796f608f32a19cd517588af87f72fab1e9f5eaab3cbab563d4d40a97ffb33cb56aac1ed23d751a7aa86621b01816338f33bd0f77a909c1d2be6673c9ad362ac86331b691e9ad08661e1ce6baa13d5c660f9301ba9d8548290e79752119078f4069aaf5fe1d808ce7d9e63e611980c20a6a5d4bb5641ede21c66bd6a75e39bec7f794d4ba8e24d0ede5d6b30859447a19c54a6a7fbae341dc3a3f6221cfd1379083c7d18f8ccdb222780d5c2aadd8feef4c87c822cfecfb398bdd79883619815d21de5fc293f0791b223cbeccff049cdaf348aa57d841e424380c04ed7a3ca3ba90dab7cbd86b19bfa4d8d4969a6a03588c13169ac5351d8cf53aa2a48e8f9f2a3115bba86700dbf283498bd80f547a328f8670c4a923baa4b5d84df4e23e792b824849e0f013fc0e9bef555518c21dd72181dca3f8ce3d1fea80d82b56fa25a48eb10bc51ad2edf66510491dfc3f226291c66debd0cec224c04f6fe62378b8ffbec69a92a7682d4da48db78a9d9)))))
(br 108
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 92
(pk 7 35 0x11e7f1fd14b44533ba80d55af669291f3768d63416b569d88550f6d59b494c584de03f6a793fc4546dad76a9da6795b0c2ba76b10d9fef8bd80dafa699edf1f9ca296fc99c7aea8f5b83baab44d8d4d1b95bdcf1bdb9e928edd5f9637bbe407833b54fb790c7cfc52689e9a6b5b5ed39a7822d19d243f767f608a9394cf1ebaa4c642aad5ecdec2a77c47b9ac7)
(br 115
(pk 5 11 0xb5699bebdb8933b1aca11d76ab982da63215436d6df8a6bcd39)
(br 91
(pk 7 30 0x614986e251ec15abf213adc063f358121078f7541d21b48663c9d98497637f905bcf2be19a79662bc9962c7394f9fc3a9cd5ca43bfcc286c121d853e6e0db78621ef6a3356f424f0bf257c2760add1e03210786c1dd5d71ced1eca90a9f71be2867)
(br 179
(pk 5 15 0x13da4061b871aadf1563a6a71fd8534c487026afe52af760867)
(br 64
(pk 4 11 0x11f7bb2a7c7a87152f64ceb74944fbd)
(br 88
(pk 8 28 0x17337b70a473c869a3396f957b3344437c9716380d4ed300992d1f236eada199895e2d0e7f1360f33c609a4c0a5131da5d46e798b0ce8f96b6808f2367f438bd43692f4880da18cced8cafb4bf237871fc673ed09161e631ec7c3fe37c91f94093cad21c08feffd511e7cc590c12a9c669a573fdd4fe87325551e025f236335390a6b1af70ce0b07b29f90d9660f19808c9fe575e88804db7c837a49e4799866ab34fb9c79f873dfabfb69ee87793f2f5735c4dafe62f647cf73b39733499feda436501852075aa63a4cae3d1bcd936643fb526cc51293da61b3fc549)
(br 121
(pk 8 33 0x79ea9acc6f22f8522b3f07eee5d8d3d9867d1eaadbc0a6b326a8a9538c91d685b94651e47d8c84122f8a945693b1b1f994f4493b49819fe1af1aab6f7c195b3fc3b790ed5c1d80db6476f8aa71bd68e5dacdeddc74331a7daab7452d0186c0a3f3fcae436b71c3c6bcdc474647cf73bea00cec6f5aeff683bd6458f8114bc7d2415eed4ed7cfd1b991fd5b6cf13daeed2a939e41a222363391cc1f6bd37e155ee059e6d76e2f9fe02ea7902fdd276771fe1e0d391ccecd77103fdffe4bbb35886d6acaa78ddfa8cb51f63524162f82526197922ab8ae6ff73b1777f90f1af49029ed7144c7aca936b8f95d6e2a83b8f81b50de36c6c68f61e0cfe4c2de66d798e621f678ca25aeaf6027945519fef9)
(pk 8 33 0x30770e7d99b498d7433638f9ff8d532bab23cc3824ff6918bdcb5adfc1a63bda2a25951338e54b78f47bea1fddf952d68fa4f08fe04318a9616f873e5b46f0f877df83c7bd6a36544c6e33019f1bc067c8030e8f9f20f0d88743616a4d2de0f46d683cd79895f0691f3e2e8e6d68f817b1bca5e24ec6f898be457fea847d75f2efdee3d75b3c1deabcf4a8dd8dee3d7551a4a9b6d1986ff20ef181526aac7ada317e5d40412909fe154ba0f0d91cf9252b546796b4547cc8d521c8e8adeaed79aff2f73c1db9acf92b836332776bd945480bf227d5e1c7fd692a6de79f9317b3f18cec063f3f2dcf77efe226de7fa3c6404ddd46fc22a4aeb7a7)))))))))))
(br 115
(pk 7 33 0x227553fd3ec4c237bb08caa43504473cbdd8cf73639803fa6aefa9cd557190123b1eb3e456017cf2faa2a7e93daf218e65a315c4f247110d1afe9f2470a446ea5af719d758e9aea4a3e4ae8e8a971ce433b5f55462c71cda8df3e4dfc13da4e477b8cb5e2a41a21abe9a29cad43ebba2cde8759d7a9ab76c85df9)
(br 108
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 70
(pk 8 38 0x10cde0379c5927e82ddfa254d5bf841e2f3e4ec15231d37f309fae80d3791ccb0da6cecaf7d3e45e8a728749adc7eae41acebd5dcc6bcfd0d2bd7bb4aa928e65779b58f40b8b6ac3bb986e7fd3b2a4f7721dde51bb0770ec63625a4181b7a7c8618f7dabc831ec7d741bcd5c2af017b9e454a2cf91eaf41a41aef7ec155618ddcff31cb1015041ddf4627e931b60d21333fd558b60315225dab4aa39b8e72d6d823d2d1f8555cc8347d7abbcd50ef619d7df9)
(br 129
(pk 7 37 0x57c2a31cc1f5cd7109c36a72b64344caf631788e4567ac74cc37731cfed74d5bed55d34cc47e15a6acebd076c20579b5404835cc36f707c016a74deed59fe56d7120d736331c441f2385aeaab5dd269a90d7ab38727ec202475ebfa6984c582198e6431115bdbf2876b)
(br 104
(pk 1 0 0x11)
(br 109
(br 167
(pk 0 0 0x0)
(br 164
(pk 4 7 0x3b32df5557720d7a3f)
(pk 9 33 0x1ab15e0fc57f58d2df93395c64292b605cd8b6638628fb19120cf921af584de06223f776fd3221e5b7a67e02f70ffe8354ee9bfe888e7e6d60f6305bac7c860fecf79d32677bdcc8f9be62f37b87c790474d84c4ccb9de86991bb806deefd3ebd0a4e42b5cde897a22ae418c79b26fd632a91f278a66e7e3188ff6f2a91587f52db211f2c6643e46e3e507a9f4deffe5cf44783d1a1886ef6610abbbec46f7659eaf95b1b95d62036469f759f682a721e9906571b933dcc3ff75ea6d5efe951d4fc338b6c26f5ec9475d33e7cf08c588b025f7574c9e724732c337939754e3e458a4d1b6ec5b0b75f5af527a23d2be5adf4f997a73637add8677d9962323b7eee1e74e4a598f32a0a6de43505f77317337c7da5f6643045a74de412df7d1b7b9a6041e71edf7db5fd9b5e220f97703f73de457d77430cdfdd847db9fd308a6e844dfb433b1a2da4f2535dbb3eee615988ff7a7634f54de69cf90c831bcd42b2fa6edf6a86fad33c6247b69f8d515ab91763a66b7f906117c90d774d57b8232dee6f307ebd0abddae6b890d414aa5a39aee11cde32298093cd379330c7552a818999e51699f252bcf921d05733b0dd5b0dd8e3c8ac330cdf2bb9f9063c915e868c74dcd5d)))
(pk 9 45 0xdc3ccf31d0186c1bd62f21358ac7d8187862ca7a69b0a546eaf5dd55b8c91d34e515ee8759d7a19c2267bbcb970d7da24f2f719a6d1f691f4342c86c61495b15f94c64709943b8f42bc44641f6b68d46a6583b8151e2d9b98dfe1d9cf0df7e6a8136f3102cdf3e0f70877ae7996060c2c4c840a5768dac8f53e8f32c064337a73dc0bfa0eddc0d3ca3e1e72e034d97837b4c3d567ac74d75674d5e92a1d858c4670433c94efa05813fd8dad2a9ad5eb9bec447943c230d3c7cefc6e898c40a7f8af43a506f8c12e3add0791ccb6944e7c5e3ce511fc2fb078be8f031e9773c827d567ac74d75674d5eb689c474de1b0c83cc57535670cebd5a0af0c83c8e09196f2fa577bb7806167b86ae81ae74c7ab3af7040b63ade2c3541ade15b7c8311a8c860faf466ea65b1be8675d7c802b7f014a83aa51b51b2a9d355dd84d30ad41495820ea5406331d06a2d6babdccb5d397d19a1d35675e8673f)))))))))))
(pk 0 0 0x0))))),
(br 157
(br 178
(br 123
(pk 8 26 0x397b60b3232e0b5a14826510f31f3d0191fff8f922e724d1f073fff611f7b01112580e4d6207053ff5911f7b9b1edfe7fe49ff433680e29a672cf209dbf1369cbffdb8b78a2ba2dace91f15be599701acf396a70193bda9f6ff23f776ac9e6864db5ad5f64f32e03231e5166fcb7192c8cbd885969b0d1f34fbdc42c95b5a93ccc2b7affe193ca5571cd2731188b0dacff7c9151f5cd55b5cefe44337c865783df63d048cf2d595391f0719b5be2aacff11a4a75ffd9)
(br 116
(pk 6 21 0x1590af19f7078e315e40eb5c70165c3232e07f704becaf0945313e9c4333086b3ac65cf2f7cb118f31f4e9feff9bdf1)
(pk 9 33 0xd347caea37fc62318f4ddf6ff89313f977fd1a9fe7643656d0ddbd131ff696af974dd88c4a3279c4b89be3e1ddbacf0eff20dcec3d6bc8ae57b8e052890d25af1c4624b3fd4ea37fea6632a4ff9a6de3df2c66fc990481c2b80f87ad7e546efc9e0b3f23b791e509be32548866e21dbb2e1db7929231be3e32f4fee0382baddaf5a76ca0928bf2388de8f1483dbe07ca5cce9a498e190ceb2ba3eb7e58f365cf3a43747d6a5ae59e93c3734cec0eb749c1ad595e5749aee3df70dff319fc82ec40714defb344d36232151bcaeec37e4cb824d513aab198767a0f2398ea7697b9ef6293631901bfe077c842795c5c7738892cb311aa64f0165d86472d74bbf189a71a0b2bd1f16be4c7354dc66c6039d16fff35bdca904909a628cc2d799d16eaec77016f2f745234f74eef93a8a6f3b06fc57e56f4663b1ae58cc9602cb88b0d1f3fd736991f6fd78de4637990aeff88b591c12fcb69bd6a75940a43078cc06f63fef6c6ab20511b2b68cd46437b9bcf4d35bb7cad8548cdbeb747fb8158d4945bb96af92c87d9896bcc04ae4b082398883ef72a46bd551f2d55ac5dfa6cd5c30380dff6d3e53bf1)))
(br 66
(pk 6 29 0xf28e9971993da5772d23fdc6f8f88ff7077d23cfd6794b6a6d2f01493698ae9ee8eb68fc5ee5d89067c8773af8b65f9555864b)
(br 116
(pk 2 1 0x11fc3)
(br 100
(pk 9 37 0x4b7d3782465ee79451dae2a0b5604eb1dbf590db51d11e97ff3cf7b12e9d627a25397897f1220916b1506e38cdf4042674b0d555eeae71d668f8cb9f13f6f7d8a60f51a82421fa2c732c2ec766a8d3ecae1047179a3514f5f23e4296792e334745720cf3ab10fc49e31ec5716bc124432f5e3359865f2a91c57aa9ff555af6d824768f811413b0d15c5725c124ee8fb5aeef89d9a82962bb57ef2a1e49eb9aba6ebcf5aa4ad7cf92cc1a41b5fad83b326269f383fd6e77b86654cb8df1f4ebfec64b578641be824f1f9fef8b8e9665d33cfb575dc34cb0490b56a32cdacf8e512c087d86ebd7b352b582547afb19f1791bfdd14d73a6bd34aa3117aaad6d1f922d2dd1bc5e167fbe8df24df11ff8de92b5a58e80bff9a74d1fe71e8f26f432e7ac663cb2e47d730bd692c662bf39f8cb8a9212d51aee3d0490c443ff8b1abc8e81654a94cb8cd1ff73e8bc47680d6f69bdd961132e74198e885296f69011f9ff4f3cbddb5f46665d3a620696bce3111a2bb78622301b2a74660562419e7917b5d)
(pk 8 34 0x10c2f05906b4ad9ff2bff5aae657909ec7bf7496d5dc626fc301bab2e7791e63eb519b7b96a739665a3fdca54f0100feacfd3188776211d0d18bbf93ff0856834dec6472788c7932faab8886663747df4837b1bde6096fb05cbda1ff0d18ae6031d7bb054ae5979a66f197b9977caea74d358fe43765b480caf3fdb58df5865994badd95f17a554e65c074d6ad7c7b313564e63a481d3affbf3ac475746be5b0c1241aaa5e179116abce587cb719e74918fc415eb74c6e3b4932f142b68605011993cf28fa2523f976d05b1a61befc5274cfaa5a75a91fff1ffa5899ac867f83e5e4a9ee4c7cd5606fe79647edc57d888a7b497e758cc1f04b5faf91f63aaae711189f8df434b)))))
(br 194
(pk 0 0 0x0)
(br 169
(br 100
(br 155
(pk 8 27 0x25457c308fe19fedf19ffcfb2349c32bafaf88bb4734118f1579baf8b52c1df98cf294dd142d57497d49527798dd6a1d833de65792bb841d8cfd326a5228d17c8e8a372d1dd6509b6ec9a78c8bcd39f0ce8d44619e49406764f922499139258eb516c6e155737c472037c4ae19e3717f4c5e5dc14d378ae2028078526db7c66b28e628e38cf5a16012e446f30b1951a5466f924c339f1ca493b1988c9a96f32ef2a283874d1433f0cd330cd7d968dc5ecacb8692a2d435cb96bbb0aab9a3e93966a0b4c2f52cd26725ae3f9)
(pk 9 34 0x327632d4bcc85c765d735542a5542ae38a6fca74cdac0dc35e95b1991f98145361a4e25d2aaafbbe8191565f4d7a9d52f39871f0cf8419d7ad6c37e7ec4d6b0ce15c233c5e210f2380c5cd1f2f6195b35cd5543233c32e4f3e73c188d9627c33e102bed3aff8bc85beda0f2380c8fbedce236d3c190b2e8d947f8e5f65dc2bd6b4a9ecc27dbfecb8ce6b6a74fb422117f2a3e321ff47cb3618ffb2eb6a749b95cf733e8e5ed956ed7d4ad633a63e5f5849632bdfc8ba33c338fcbfecb8670bdf6db3da8e3e9d0cf69bdc2e9caf4379d965191ff773bfea70ce2983d7a322a7e3e975ee7e7da55056e03653ed0b528f8edb632624973873bfdad6a7ca95f537082a76fcb2e1fe2d8ddb5f96b1db2fa60ec46a34e9e257deeffb2d6e377d2f197fb6518bc8338bd19c3433e2851f3977c34cf3fc5594799d554767ca95ac7ff0e69eff661bfe5e3ced197316148e19e8a19d68bad63349650a99769a28ce33ddcff1))
(br 116
(pk 5 16 0x165feeafbf356e3f635e87ff4bd8a32e4865cfc540db523bf1e5bfe19e31)
(br 161
(pk 6 21 0x2a4ef0b55135cd94f265db40323ffebba4aba26aad6e8f9f8df96b11ee6c7f9b4a919e4daa8bc8efc4db14f918a75f9)
(br 94
(pk 8 32 0x7647c47cfe54f20bb98650b0cbd367228cbd26aac1279e2072dd97659ec57176dcba7e724711834cb9867bffaf43f5715de24f0c9f3f917acbef80c84f2cb19b2cd30cba8fadcf9651f2cbfb83e5ed97d30a903a3e2314cf2b723b5af41e322a21d509a150b191f9d9b2ee39595d390ceb30cbdb51f5b9f20f0dffebd0ceb4150f22ab5ff17597ce05fc4f37e415da5bc7cbdd63e237d5d7db7e0abf27ca95ce0aed3f3e627c7df77355582926b2f7b8c9277c663f03c5085e40ed347dee78d9c268cdf2336747d6ec7326ab87cd9cae33846c973973d79366c15c351f19cddd282666ae85b352baf8208e62319a289751d545712619d4bff1ff5af8867198a911ab8afc751cd0beceb5c30f92ff30ae1693d3067371cfe63a0cbdc6719b542a8a65c2f8ee3)
(pk 8 39 0x2f469ad5711b48dced7a072f6d42c0ba74eb686e51a0d71c8454c2621f662357538a34428a642a0b5b49daf4636efb3cc6e9d28c51e6cbe312e0f17a763380f4a8dc672a4046aea303f3b5b2ea76d06a6ace19e31630ce65ff0f330b551eac868cccbb0d67d33b16d2abfe19dafa68975ba4d558e8d313e460d65c622d0f5e8aa68ff2a5ff4745bfc83b8af91ef628affa3ac717b63f1197474fc197fd7403d8bfeb55dda93e63a7898eaaa28fd963cf0e0837b1a50760bdf4d96b4d8cc75dcb7f7656d32e7ca2560a756af8bf23f452f)))))
(br 159
(pk 8 37 0x38aee165a42d49d84147da5d546b72b22b871331cf6ac208151f0ece7858c84be0f97715cb20f81487ce03ff921c28ae7a28d0cc1f146adfcc1e2d4e33a3f2ea5ac67118d89a60f3cf083e6e1cc66f3e58a33b7e41e0e565263d5dc590483fec0dfcc1e420ff2f64a32c4594f8f4ae7118659c28f8ec1f4ebe43307cc8ab2e2f061df7e4c2f907a75b22a2f1934f9c854114d9710aa9906e461a8c1053c097ca5204eda241e11b6e0a9f266419645b1e81df10d98aad15ec594731883e0aa72c35bae3cb178dc76470d0ce6f35633d67)
(br 129
(br 116
(pk 6 22 0xcf59475137981413c7d4e0f5b9ecff65058721536cc99b181546b73ee3e338e4fcc3f8f2d82b392c6219eb5)
(br 100
(pk 8 23 0xb02c330f3db1f99348d5c51f2bc0b1771dabe6605f38e56a105a67b5196f2c8feb605bfc9e2a19978666213c342a88512e234f144b6d4633db66665a258c5354df68e93ce51f51be8666295d58733499e824dfc8647e7cc54e476cb9120f30fd6a49e7b29d976ad8caf47d0602da374d46ca19989f12f54cd3234cba824f3e2832b605cd5d1a7856a5ab118a4bf34a69a678552a42a095e0f51955330ab0aa59a6ba4f055ec3b0661633a7d2727b527b9a37ad0672f07329504830bf8865e69f6afa557)
(pk 9 35 0xac9e99556b730fe2fb6347cc747cb691338279544da358d0a44cf363bbb123f296fd48fa777e059ef7cf891ef8ddd5b188678b633865f15a72fe9a6b777e894a9a6ff7dc2b3c69a2633847e8e815254ef8cf82b6662a9265d1f752d44a4193d46fa19e7c1add46fafbc2f3370f6d3e5c99be63c34a00f3b0b6577e8f19d46b3becb4478fb4dd53e65d8d6e3127867be978152f76667060f505e6ea8fa9d2aa51b8b6765a937c45ede0570ad89139b23ee272df556c633f2c155569b278b6f615ec7bf499136f617d52aeec70ae6e9a5ab3d1e7fbe2bbadd4e6f49188bc0f822d0cf178ded36307add4e4f1f814ff152dd7b18be36a064cbae239b4b9f7be37610cef8cd963df8df9b190f91f19e77e662a0d178388671951b2ba8a9da940a60670b071558a7c5fcb5382bf63b52a82315b83433e6906fbf9)))
(br 149
(br 100
(pk 8 29 0x3e63cff2d4eb6da58e5792d94165aa18263b528b60f2d5af9249b718e798aa9f7c3f6f978e56aa558a3eb71cd54478aa6ab7f91f99acb24e323e5a7a068549d7947cb58c7a138c9f20b5d0ec7c8aebba3e3e4563cf06a3ead2098851e0579a3ecafa7a3c8770f90d0a9fb1a3a3dad078bd6ea5d3294dc9a793cdbee54a738a4f91b8ed8d49cb40ddabaeee70d79a9476c6b5f5bb0dafd31cec7952683ba8c84775af2d56c3e434836198f6ac61cc94b2563e3cc279c47f85efa9d850e79187664bbd9e051e7340aaec46a8d86235c5b6b50d9205ad0f26443499a64abbf299eb5d302e3e146b7755dbcd1f4a8256eaaa8c0a7f88df930f1ab8975f2493715c22783cf6a520d354131)
(br 162
(pk 6 29 0xfd78e60f8e6a35ba094a41d539fefc826b763691e8735a23579dba9e534c74e9f9b1156ca3e0d12e2f)
(br 104
(pk 7 28 0x34cf4287ec2ea07fd82d6e4334822a871f3c9bb9aeec3b078e6fb6d8fde6463aabd3b8d78e78396b4dbe3cf8f7904da51f1cc231af38cd9c9361e8947ce972e65c68e6d33f798b4cae2213b4ff2c8f7c8e783a7fb97aac1309de692acf2d5aae24b4fbab0bbf5b8dc343f5bae2efc8f7cb1bcd3e37397ead20db11515e532c4bd417d)
(pk 9 34 0x570b69b1a612acc3cbb19081646ca08f4dec0befc11c9f5079a6f91534cb5d487ec027236f8a8ae231468855048453278583ccbd39534ec5b2764db4edc5b4e0059dd89d1334709c18bbe1a7075629f79e3f07bec5648c25a1ccc246ae61b76526f7c57a71ef9cf830f0efec337c8fc54ffb516c5b4a0939d9ec464ce09cda9dd456aa56cc76092726be47d838c9c9e485ce2ad915e2c5683996c2f98f6f326df2b1aa80e6ced87be842331c41dc9e2373cd07d3e8e975b69b3b301d5e4995e7e2e25783f349e57c856ad4236d8b5e4120f6fb51a079c45bb22aae5adb89e434e0ae349e5856c75791f98e4f39029d596ca09c3286fa7c83b491eea57beb640a4f19654221479ebda3a478c91e0e47fd8f3e60f5bcb16d394f6e72ce6545b25b0a4868d306ae86419c2760f03c9264165797796367ab1cdfb88a987e92c5db1373ab7c1543212d6554e0514df4f931c1b3a226e536efc1f2eb1b2a3ed32d3e416b75ab05772f))))
(pk 9 32 0x798e6739b9350c57518ce1bcd83e3786719e7d11d39f433ed40fa5043035c8cf2cb56418e6b9b0419f356ea572e9b31d1307caf73ce833977ec57c1ec69f0ec675b8e60fb4df6372f0de544fb39ce4df31647efad3751b95e57d6a2f53a9447cb3967d7b5aa9d4a0e2e9a6b54119adc19c673332a7118bc7e579968927b0c2d6e5b81fa8cbdf0cd9c4f8ff2c572c4cd28578d0bb6b56e922f4486792c463347ccb47f98ae6ec62be13196b79840eb17c7e9674bb39211193da60ceb3fc58657a3e9b6337867b0be40eae57a9c3f32b76fa4d1e0944a7c46fa3347c966590a48679f0784de31179cbc78236f092d128fbe8772ec5321239e27c9feb7378bdf11f996c76a278172457f0984ec9b1e09735f61a46392f096ae6e17ad06785bc19e12bae2a37d04d12b15dc8e231cfc74c23add199bc35125a7223e993d749a199f310853dd4afa3c7e7c50c67866f369b48c5863e0678cecb17719663a190ddc867118cb9f6347c1f5baceb53d82c1fb208f99951f6e5f2b50aaefc763895ed35cc96b77d0cf5c47307e3a0f4d8c7f215))))))),
(br 94
(br 100
(br 117
(pk 7 19 0x5f8468f956d7de0231bf8f4434998e55a6933927b421bfb8363594fc3f43968cfd87e49c1e5a873663f2ac5fd2fb89a2196cfdf287df21b1aff826ac83a3fcda94166f9197e8f19c281fefa4d12ca5a3d30ba4f69b7f8a05b69789bbe43150fcadf5)
(br 105
(pk 9 44 0x23e7e1b2e854e0c65ee227cbbc1ba5be9056b34da9f61386f1a695dd5645a3f44ab7546959581f770ed60be784c1d5dce5fcc74a77ed349a4fce7863bcf3f2ee8374663c5a870b0548c8fc28467a058f4b48fc9a970c30b33e4d4bbe029267ff4609fab60ef9ac687e44158e1ffd0866858858c544d6b52b685fbcc8461e4a02979f4930aadc5e9f438f7185f2b3bd5e4b0798c5e4b2b6020f54d369a874ade653393f96b786fc316e926c547adf4a95be7014d69f854965d7d1988add47c46725dd697f4aaeed6ac83ac1478b5ded2b752ad6c1439961656cbf1ff0a4d9cf0579c6f3d7b1343f615a64c938fb5b1cf9295bdce7b17f50442a162f3724da5ad3e27d2873fabdd0e09c130db0a0dc78bc1e2b816b108262f69236fa8cea6584e0f17990e7bd8de1baf76346e870527dd4f64f43a56267372975b939e3e013f3cf7f13e4f39e552929debbaf706a56de792655a6cf6373f8fda45e7bb05c9)
(pk 9 34 0xe70319fdb83bab26bb505afdfc5fe08de6e15395ac287fd41fad6b56c0b9205c94c7261fe55dc5b4fa94f93bc3d3f750b6843f928f24c56300bab78d2fd49f866f92b0b37044fc0f35809fa2a688aee0b04e49a21eb4bf9e785221c6b48f4d12b67c8ae50178d52827c13fd772e9a2b45c7f0de4d0c4d7f0aa0d1161954ab2ca39ebb83a56c7a8f03c2c6e4dc6afc5f8a41fb1af61c664b01aa9c855680bbe2324e154a7c8b69f9b0b8828046d6e8cbdc46c622a0bfa4cb76f478e7a54ad87fe310c7b4a7c6649157e379a5ff0a49029b87f8a1624dbd2a615fd9604ebf23e29c8f91543bbd0c2da3e3f733add6510d7e7a3f8fe7e154ab5ad3e89ee7452be9f6992956b5e9fe7cf57b1fc457f63535defae7652d0a9363c867f9bc73decc7da23c7a8a138288dde14aee3767fa486ec6db45779ae5687011147ccab4643db50f5bc3d0b4940b3ff7cc692bc1920f5bf0a2e0374f4165b1bd15967c1e969b9ff2a0c737055b852bb9fec6f56d2f)))
(br 89
(br 117
(pk 4 11 0x36956f7538f5a914c2dbfa29ec8615)
(br 90
(pk 6 18 0x6cace2d95d2b389293734b8aa7d3484ffd68f98d4d0202ad3588bed35466b152d47c840718b90c4cf6a44e54f96d)
(br 101
(pk 5 14 0x2102b7d460992b3663cdcfe51538d947d7aaae6c55a2966bf3fd12bbc3fafd685b93)
(br 103
(pk 7 28 0x1826ee82755b4852766a086dfc7f0b45112a93de3e504fe275a8ba570d23f129361d36654429457edf0574d9b7ba4ef4167fb7dde956b17e42bd98e1508668bf13b642a02ccf2bc0f2227c56fa55136b499b95918359638b844a9)
(pk 9 28 0x11e1c512908fe56bb9f2514d0aa3e1383a7a024782c39ff47ce31f3b67dd81a221547da49e139ebdc9046eb1ca33e47a3e2a413691107855aaac83a236b51a2556c1ce2873c2e9583a098553e02017d9a14d15aaee0ad2139f802fdb484e7e4b04c36d69583d46ad944462a77c4dfb5f89f07f832b171edb36a87e044f23108f602c4f5b577d6ab14997e6e1b31f25345059fb99d6ea250a88e6d2a6089b371e8549e5123ebf499f82b6a8941451e056388c84549125ef98231cfd147b552574a156851f2569e2977062fe8daa153749a7c37511180acce0150ef82a1749bcd3e349bc6ab155628a2046f9b9ca6a241a51630aaaa23692fd1f018f0fca2ae44c0b12c92d654f7b2279245ca30134b0119b1af4e4c7428f9f57e21d9499b20f268b805c9b80ad9154a9fa2515cbd178bee3e49f3edb6d2e22f67e068545bf728a55be63bfc422fc2c9b3f3e50c3f11f82f716c8f7b52aef2405df5e82ead9446960eb52c4a23c7a2e151085ec805176ccdf4ac362a48d361fdaa4d2a9f2fc87de1b325088c04a24afbd2a5fd383f174aca2d555609b48f52ab177955da90cbf7f)))))
(br 78
(br 102
(pk 7 25 0xdad56d5650ee5cbf694f814a247a7d37e7adc7a44df256d2ead54f94649bfb41ac67dc3abd1fdf1fa1da53e68945b47a99ec372e9b5ab5f077724957c8f87489fba57649b6bfa24f547a9c7a954df97e7be715f2643)
(br 120
(pk 5 14 0x27c7c577be9eda512a565ec94a2f73fc7aa749)
(br 58
(pk 7 22 0xe7f56b47c16f3cdf17d9289b526515564b6152b04b3e6dc66ce90148f930392d1f635e9fb54d27ab70e24485857bb20b0f640747ed2bec63d06eaf59dd82aacbc9596fc051eaca3e57c1d7bbe85d2515724b12bdf20bd39fe9b)
(pk 9 33 0x7788b54360ea7cff3f82d6ed2c296e2a61ca23d035a5252b6c605bd9fdaac2a7d6a87173addc398f3e481454a4c1e02f706b54160eed3b2c2add775a85c0eec2ade1f7cead9433ab7d1eb1637c96abb8096a9202d7c444b8f5a97b1cf44c223f81930559eecaa60e9ae79beffd43e64d77950f69351bbd132bc450a3ea98690cfc64442949473cba57c277572f1e8f80ab24f7bb052687556c28162acf992b1693fc38e321a54bc0b11312d3c71438256e4439ee47e510f5fc1d15b8f0e7e144ce1644c17917d5556e92dabd4ffbfb20bbbf485eff22cf8388f57a5e3fda9255e1cf0badde7f522eaa7cd9c33ff581317bcfb11be46ee3f835f235e73f18933fc9e7fea3f630247cacac45d56c9fc46ef9b047e283a7fe158c23263d07a6dfc655328a8df4463ff7a3c398680917a87e8a5e0e750dd3873cfe17cfb7c8f0726cc1d98a515648fa192b1799087b2c632875ba5692b04f7ac958ffa9d79c7b4df7ed))))
(br 45
(br 221
(br 120
(pk 7 27 0x256b7075684edab75771cfb1692df65ff2e86dad1f0fd3cf7fb13f9cd4caa4a6c87577055644f7b83a226c9fa183fd3de8f07f0e0f02b041a21585219e8e20f765ff6d37256ef9f3ec7a0e7fe9477ffe49b48f4326eddff7d7b)
(br 117
(pk 3 3 0x2a54a5a8f)
(br 169
(pk 7 19 0x1a17fe85ff7ba56a344cfc136d87ecb0df18b6c54a1bec85cc69592b73a5499c5e667ffa3fa46f3de143785fed1f3e23d3e0eedbf2ea3eff96b79fc9eb13ecfc6f7b04f6895eca6cfe32dbc5bffdf)
(pk 9 33 0xfe84656ebdc5304a3d8515e2996f6638bc9339a24d277fff0c0569959ff8989bff4544e4912e358934ae4b693e58d4dac5258545632be8f555131ff7f9f3f127ff635883f42f64fa3e48f66ffa3dd2b428fadd2bed385554c74ce1fa7c5c953fa496d28f6b70758d62d217d506f9fff81536924dfa7feaae710ea85f044217115f2f63fd88f72402c79ff2e1857b4483754aff98e8fbbd3e25d8d08fd620bbf96b49e87eff91e5aff8bda4549f7de3f63054f88beeff8bf0a86015fc7b6f1bdde7fcf653439befec282451a849faa9ff958ffcfb47f2d0fcdf4acb4667922e9f13f687b2a0bfba1156168a7b436ef1edb985431bc3ddf7380ab56ea6ddef62dd3b21b2b4cb5e8893656fb3d934fd62ff828934acd4bec44bc2ac2a7daa65cd3947d088fa7c7a1542c737d633660a4db2b547e482ab653ff4dc0262e0527a551322db83a871f95bd92283b246ffb12bfbfa6a47f1f365b5d137f487d9a0a228731cd9a4a7c55b49d104a3f634d26cdbe0e8253fb24f5b9b86e860aa17d50fdb5fcd23d051a85f5a5da50eb75bc7ef67da3fff0df2b1f90cd0a938ab7fdaa8a3d257b2638bc51a2a56eb))))
(br 210
(br 120
(pk 7 27 0x873f4f25bec8586320da1d0d6955ca9371f2bea507eb76b551404eb53da49bddd2be2a4d31f0752a9f455bec9371e479c40e3ff50b6566cf57d8f40b3f1feab367cf154eaa943fff91e8a4b1ebece207638b40f9a8f03fb9b21c6681d2a570d02c1ee08167e4fd97db54d9957bb5ad4dc60a6a3e4bd93fbec55bdc86379245491fbd94ad903fd)
(br 183
(pk 9 26 0x6a7bd143d21bd857e8e1c22c4a82157df561cac95bab787f7bda371b2feb49fff89e2b92c1e65a268f8a7b2ff9bdb6a52d1bc9924094fe09adc2e89f55abfe5bb7e2d25c3dc544cde95a3f54bba4a7c5affee2ba9493b20b37b68dc559ffe8cb6c85daf3efab6cb4ad8885bb2ffa4e7b6d99657cddac55cd0fe958a65d2be8984151a7c5b676355734aec2a4e6bc54f91572a13c7672b8a57c534d26ad4a81b1f1ebecdf2d373a8a7de1bffceff7630dfe7a26aad270c5592b7c9d5850b9684172e957b9fb1c3713fecd9d4b4536df8970da7d855abdbf9ade18f763dabe2d3fec97a6e259cf069ff6cbec1244eb1e04d856d6c87ada3f2bec2974ef22870dbd8f631ba217973bdb31f1f7d4de3d0697751e3dfbc511fbe1b5563d279d7bcfeff90c8aff9f2c28ddb2170d8fcfe8723d5f7b927fca2556efb71f83ccb1bb666c4d8557749b6f7fe260a4ad24b5b60d5abdd77099c5dcb94295f4aaeea512e5a7a0b9d19a31c3fd7be0c0557457b8ab27b6cb332c99e4c04e4d1eb54aab677fd02f44820eebba948eec30796ad77c9a86438fdec372293d8e7b557b493ff0f72754ffa6a2b6d2b12ed57c9aa9a47ec934fdf4f99bc1)
(pk 9 27 0x13412fb4bef614afa3c3f048a82ade13d1296fb0aaeed7a9bf5c629664515295c381c9581df24557256d2c1ef3e514f674648f93f288f7be072d07eb55b529cb9f2b7436d37c4ad3f648f1544a072d1fb69ec86b7ea47b6513451fba90df76fc3df2e939f7de070714ae3c553667ccd3bc93152b1bfece8a3e3f058dc86db3e0affc2dd92ddedde3f630772b3852de7c2e6f8387765abb8ab0dbaa1bf823276d5dd9d98e6745f60793d46fbd4b0cd93f0e3b7e0bc94d3e9563665653cdc8afe4fda89fff3e58e2583d358d14ecc5afe65eaeb0b6ee07452bfbb7af5aaa08156fe5cb7d6571e90c167ca94ea07add91ef69f7b631b7c7cd4d563a3ff1a6568921b1b647debc5beed76e3760eefe0d23e0b224d3dfbdf6ffcf9467c95c9edf6da563f7fc470a6bddefbc112bd943bdc1a7dcd3f95f126d54f0aad354ab3e58e21cadf51560f2a9b)))
(br 186
(pk 8 23 0x11a8aa56948a72a4b378ab32d8c665d111912bf6c63d12e334490db67b1b2ffc39bd8c3728995a37cfa1169bcbbb6656113292b7727066894ad2d2af33e8a91532c5e4ae319ef168334fffa3507b19b3f4faaf9d67c4b8f1c4fc388714f196cc3c64cbefcd29216183ac643ed2e98522331830e7e6083b670fd2c959c43f370cc790ef6bf06cccbe88d3b3554b31cdb6154a97443adfb051dd49d120aa71d6015bc5edf1f8de95ad490fdfc25ffe2ddb015b304bffd3df40855825f60e7d8638ffb1eb5a246632ea094381decfe47db93dff4adb6f9)
(pk 9 31 0x214514c128f6daab1eb492c5b2b0b8af8163399cfc1925cdc0e6f7fc014ad3e4927540abb84f37627e157772efb259ec43de3d9c4c19556c4b2cd3e8fa6fd717c1b192b43ed9bc64540aa9eef1cd8c96bbb37d545bad10c522eda94ba5dd4b2afb077378cae227aab2b4f88fecafc8a5a2992b3b314c123359bed1f2ebfe7b378cf395f03847bc8a3295a2537eef4b7f3bc643443d5567196303be4738f52c2ee87a8e2c66cc1e2a5d52a1ce77c81cbffa16a7bbcdb8f8c81c220495389f25e6f9141795996dad5449105d1e896db69c4d9928feb70e8b53c3ffb1661c5f6463e3f8bfbc17371fdec17b760253df6398df276d2567ed5439ec096aa8211fb4a51ab6c735bb6319c5aa81c9588a7c7147c0e2fff8d929a24eccbac694a4e433da82c33217b6bfe073d96a4bbcab10a56b77c86f871fbbc548dc5a847ffb1fe567d96ea8a871dd8ee2b3b2ad92c6efb2245d53d81dff49d6ed6a7ce08fb15194381feeb))))
(br 210
(br 34
(br 120
(pk 6 17 0x1de4d44a7efeb5774d9dfff2a74a2dda2d6cc38a9ffe487f5b2b2563cd9370e796ad54a5d5e9fc494f8941b14870701c07ef07a1cafa296eb7dc4dfba4ad5f51e3f7b)
(pk 9 24 0x51357765854b7d6f635c533befa576429f78cb599aafe3f8927f13c9926158f6db0a9b5bffc034451f42bbb2e26257643c23e2a1cb31fa123f587b3f8f927de09a261bffd37b45ba4dcb9a99a25d4ad63f913cfd931d130de6c4eb47b24a68554944a3ddcd9f69bff47db5130524d2aee1feb429524cdeb8a6dac776c73fe5a63ea9ff528f486ff5586b8af68fa556e457f72ef91f2df1afede6db3fcf8b8860e10d14fe8713e3efa1c56e6cfbded4a89857e9456c4e09d64548ff8543ef83a510ff167d1f226866f9bd2b333be8a9932276e1e8ad9264dcb89ce5d0ccce7f5bf7ec873110aa2a49b925f22273e77c93f8b873d856a83df5ee3d3be568735415fbf689a3e4944e94f9ff8d715dec3089b3ad7b2b13e3e47e546cc4e1cffa5924a9039ebba9e776f72be498f30bb4d95a6fdb96e79f24dc9af91b2ffc3977473d853e47a7ec73647e21a4e283f51de938a889e6de479247a89996430f7656fdf3e3653f587a7b7f1b29fa93ffb6499b95f156153ff9fd71289ff89f795322599133ec47fede6582a6e0f053e4f707112a3fb87187ff1bfd7bc6eaad8cd9824b36d9fc1e7ccacf31ba4a1cf97b93cfe071723))
(br 120
(pk 6 21 0x5a8f8ca1d3ed51f9fe437fcd90c83bdefeda2d57d1e3a91dcb7662865341c77a3f6485ff5ea3ec32b6435dd6b2a4d0d2693effee457d4adeeff9b9d4eb8324237d757b)
(br 197
(pk 7 26 0x25213cf7d5089e5488425a429fb9ffdb3bd969b3fefeb39de647b57cd0a56d46c8293ad52b1560553f790c4ba6cfedb3eb79962122b38cec83cf91b2ead53fe561107512ace32ffb4b79b6f67fd3cad80afe9f7b8b9d41cea0787)
(pk 9 29 0x5213f4f8dc7a65bcdbe324547fdc372186f14cb2782b1fd9397249edbfb2fa4943355f225dbc7db6495c9693553cf43f7b0fe3e56dbe2e6f90d16a623e6c82a7cdcf944a4fa7002ecebe5d68f91f27e8a09ed1bcd9352d927aaad2e398f484cb694feb4912e449f8f9b314ff498de3f366dc4bbe95c1bb4114232a77ba56d50de84432b4fbdcdcf3fb34f9638fa6f362d3548ffc2bef6fe0b8f6ac90d4e09a55ff4982adcffe92263f8bcd3ee7db4055a49a4a7da5ff39e36748a22e3d3fc177f1cf09db58e7fe6fbcc10710c6f1bd6aa613bbda92bb590c2fcba4e7f1ee28de377795da949b1c05fa3fc947cfb2d4f24f682a4fb4b7d1e3f4aa2577eb3d83a658232b4f779ec2a42895411cc125751a3c95d8dd6fc94a83d2c0aebb71de9ff44b0d054960f6b3bd0a3cde879a3592e68548ae19fc43bb35a255bcf315279ec0b1fd9085edf213fe968f6ef7f0978f2670a895f7eb113e5abff3fe7c90f262a4ad83f5))))
(pk 9 38 0x7e3d8bc8acce027f4ad4affac4d93f1be15de09ccb04ef6a9aee95518e265c78524f73add37ff6352ac5b244d1e5e73bf8894fdb71f039ec727ff528e2b16c86fbc3f44e1cdf8a3da2a56daf90f684ff9f8bc1aaa9fd0c9539228fdef598d7fdde1d09eb74ad8c1d73ffcfe4358b5a1db2463d8fd627a1ee4d6ac6a3ef3cda7e2f6b1e92a86874ac9edf31d36b126ac79cdc148f014ffedc99d4a9b17b0c058d62370563c077fede0987f14ffcac6f2a495eb3975bec828f5686e5becac54a923d55632096aaaa433fa3c15451e87b2af61966e4609fb9b2e5c6e92279e9ec5c0f7fff6b747c1d43a4a7fe255ba0947809f232636f07b2b2b257eed627c516e8b8ff64d93710e8a176385f25367f37bdd2bdf3976d4310bea6daa4acd6c9b36b249e834ff817386fff91892850dee7c2f070fcf75afab57fd2a36585b7556ffad40efe5b83ac74783f5aaac867a1ffff3e0688d8d7d4393735ece71145a513c7ed99208ec8cb926ebf))))))
(br 122
(br 100
(br 119
(pk 9 32 0x7fc21ff896efd25ea874e8ab1880935cc96d36ad008ca1dde5e8fa569fef4482405fb518cc851efa41a8d3e33ffe0b5652e47ed6a5ce39ccce8260ba595f189ff02029fe6da54785d3a935a27ffe1e73c38b3e7e3e1f7cfffa7c647c5f7c8b77c428fb9c2fcf8c51257c46ea7a19036650b183d7aead7aa6d4bdcafa3e49e54bbf392b73ce98c092b6379e4b47c169d73ad16efe182e1ea0e288a9d26d28260ea4c2774abe0d36942731c1e0e8254b43f57fcdf0b0106515360a428f94b469d10a7587015a8d4906098297934255a04b4e479d65442a1cf41edabaa6d279c42e76f8f44283c54bfe65b1a1c9bee461cabe0e8bd8dff0be747a03f4dcb8841a6c97fe8710ec6f7ff90e852567cf93e12210b6d318ae85ee8747cf4429acb23cffba3f49f7f0e63d8c05f237457b)
(br 131
(pk 8 23 0x92a5872a99592feb351f0a78c7a0297c745effeca8a890cd898d6805ea7b19e676912ca79268a4a56cc793ea727f529968a3d3ad9eca8f832ff7b26978bb8c95e9171ec02dea68cc7120c54a3f8cc10b04b52a36fa567f659518664f6c60e39092ffccb6ccb4ac54f988554c5f08d5ed8db68ff9a165491f684537ba241265a8c54a7ac4eba42145e44af6a9824cb1978d62d2df733b2828429eacf9f304f60773ed)
(pk 9 28 0xf179fc836a466722dea39e313db0a57ccb048a9588e5b649d2c1c7324ffcf8315b1f0f679e138ff7b07bece444627fffad47d24eaaf824549bed20f0e10f82fb114249cc5ab2585e05b718428bc0e3992aa625ca9d63e7d918f58e3ceaa9b9d0e3d589d7562321c1ccb6315202643775ca1916c380908877d3e43bfcfa961747d95b6b569639d085bf6229a4b68dfea7caee31493d8bb6c7b44b7e74b169297aa756b1c5004bcc65a2e4f47a8c0f51925ea7fd6a55a916c49ff4273b0f5e962151b68bcfe237380955011772b1085d442e0d2a9636d6811686e92b8c424617cd2be2d139d68cdc1fed24bffdf446d48253e927fcb79d8d130e14da50e0b49db45ebb9fd8d9628766d2929f4783c719a8965505e6c62ba5824ba12ed79ca7d1e0936643a6a1bd295716d85c5e8f2ee345dfa231c92f9c0f63418967292a4ed7a4ac4850f14aaa6fc365706a55ab2ea4d7ac103d2d8e8e742a7d66974664f14c296d0105e837fd6a8d7ab741275924e90692e4c149fb153078bfec9e93b9d679ab725d1711e6eb18a353838c549927c5adac31790b1ffd627b2b)))
(br 88
(br 97
(pk 7 25 0x1be8f9d1e8bd2462422acf905ad53e334a4cb14cc1c62a4273f9be2a5d4e7c110c7caf969820e492ea5453738c41249de9348c9b679bba968f8c2a97a32d6cfee23c4e7c81da4627fa99ee4b6acba3d16c1359d24711888b4addc604d1e7bf3b2846623a168d850afcf533dfa88b4cf8624f39e116bfddefb6d)
(br 111
(pk 9 24 0x1447d280bce41a3e4ff7e43c3b484974af8e6568f7c8f949dcfea0b18f06d49f2b60b479f2b5630494729952bd1a73a1cab0ea9e96bb89734368759d36b56db1a3e09b3c14f05eeb3b0d127b8391ee7e824e6b5629f39260e89256451f13dc8f9d7f529056ac649dcf324786416b59429fd08f73d090e195a0947b283736f736ea973d272671c56375a349e7defce4f71975dcf1561089e54ca736ad224c51cb82ceeefd1327fdd6a2966ad2904f7732b269f53dafae28f9cb18f4c71edcf20bb54d1f3e4ac05ea3d5ba51479924f4b468ab2374ea728f985324dcf927a40b09d33913efda34559089ff495daaee90e9adb08c252ad242caf66e4e828f3b4bcadef3e4260991522ac95dba8f88f7c8e4cb99c07fa57c449e95f55a802c7b6d1f2169373fcf97b928d7bbfead20b63189f23e45b1ba1dee29d585ea928e784e9b5a8b7260b1b9fe5ae50e67ea3749048ab4532b74ff6eeaaa128f97b96a13ad9c33950b6f6fa752788df45b1bb6c12b3cac27c988d6773a49fe373dc381292ddd2e8dda34558118ef8ea7b68b7cfa211c2a4eceee5cc2a5bdc13a895f2eaceca317f)
(pk 8 28 0x240e77e7b21109883e2812f06219b2b2548bc0747fbc5a4383a2e308451ef7b438bc549912c8cc1182b41ed44d90bdb68c8b60932c934b630216a11ab8ae7eafa2337117ab565147cff59ed22ad6a0b1e8b4c446a99f24245db518f6aecafa19ef17c7a560f56873653dcdd1e94f9ace8faf57152a1d46399d98c6a17c841efa5b2c561886694ab7a914ab229f292ca7f8b637db04cdfd21791eddd3cf9daf2272739ea6609756a2587d45d2adb636e2616d2cd0e2ad8b4ab494dcea755db75a4ac96ed1d56bb312cd4f58a1bb9c2489a2c9015172cac20caf27658bdf70dfbfc621c6cc469499642df6193ca27b43b954fab1b6fd0aeb6d674eaef9f)))
(br 108
(br 102
(pk 7 27 0x1094ab4f651096c7df29773ca56889ef747f0a4c5c79d6edf699e49ad32611cc1d15585d8d5b1ee644de8a4e2f67720d6a30d2a9d82139ec2db077c5e61b592844962dacf4eb973fb3b8bd26f3d83149a929159cba155af011183de7a4ad4c9d7ecafb9d15a4d38d1f3925a679fca3a56f113929fd1524e489acfa587)
(br 58
(pk 6 20 0x27d28e41af95a825441d539e7ef96ad4277fcb3cf805bc62758f89ba44fe57870a71e13e5659e2a1fec8f92fbf494f8c6d2dc77324e634b5e96b7c627ff7)
(pk 9 34 0x182d58c17f8f5f489065744a39e13b0c7ab53d153c9877ab8464a7a3266ec0a0b656d2d87592c9b468374b46ec1dd13556da292d79724f1a4946fe9012d8918909e897899d25dcf24e615746247a5ace2250a15513099e4ed7c464f3b8965d55617abb44499ec52c2df44da341ad26f0f727c6aab43cd30ce62d64ad2cada134c4bc3a9d30d396a5b24ded55e3014291125b1a0b753fd948757f3c279130442b4f64afa9375e2963513556112d8e672f3ecf1834eea539a70a6bac9457dec92cb9e8acb2472fe025a72f4f401c69a5e7b919fc7f2d8ffa137ef8df0e21494444fb9a24feb772b11ea759e965d59c346f37d832b538f51eefd26f969ff0893ae906aaacf618347308ef6d4959be619ea106addad4fe2f688e72111826c6ac95f6f05b0a26d2e5d266fbf9ef4e3de59f0d1c247fbcc43df0d39ed0e7bb0a137c937c62c716ee6d8e51709a2c68528f8bbd555915779239b397739bfe5de6b1b6985fc4d7f06a4a2b69cb79d729d586b3d25673fcacbd6539577c96a2d7bb6e3a5)))
(br 102
(br 46
(pk 7 18 0x52e102b7f04229785fd4afa95cf8263b78dff4958e70b1a6fb3ca55398202a5455ebab7b5f49de7bdcd2967326366298cf3e0a3e2f211520f32d6eba93df6733e010a551959bf9de780b1e0f2132ce58531dbe2fff9bee77b)
(br 40
(pk 7 19 0x26b9c0f41ad4c38ccb7a3066c834ebaad1e6f74df90e0c7cbd870f673b79458704fe75df08c3c53043ba0d2e79458d49b2942a67a2ed369b131cc08f7f8293ca9c80f9a965ad9e08e0b1c2abcf)
(br 34
(pk 7 26 0x12a0f26732ca8d49d86b39f54834c775e85adfa532c7cdf3207a7ba8650665912b631de492dd5ff49cf69b1994b851e6f61f3bdc75e7926595b294bc4cefdd92bcb3704feb52cf7220c552d667982759f3f8bc8fdf278acf5010cb2c274cf31d1e8fb5f59cba4b59e73cfdf8297ff829f59e60e522e5cfe154e7cf)
(br 28
(pk 8 25 0x6f8c744d154edf3fe11ff41a945e1076ab392ca33afb47cf45af3cd985134ecd3dd155f30bd8444b9544ccb25889c9ec5f59e63f7e92a9b6945a4f7a59d39d1f029b1f72b34afb79134531fa89b2cfa5279782e81438cd1f192f5ba0b5383df6f71e9cffc5282a6ce47ae5d3aeab3f9cffb1c967f5a0095e39a6c9663f3996c295f20cfe8a9d4cf3977ee5c3b94a0eb0a92bbb2bec698ee5cfeb3c834ea7dd7cf)
(br 80
(pk 7 28 0x754d5bf5ecc448379e32e5cada6d7326bd15a198f3d895a5c27d85ade469d3e4fa579cc394db0ca0e3e77f1443caa973bf92f713cc2fb908ca2bbf4b1879d2a42025af3c96ca8b27187bfb5c1)
(br 206
(pk 7 20 0x5ead6752ac26f6f89d5d494fc7dd44402e0bea557a1bdf8efc3752cfb694fbaa2b29fd2e7968bde89d6cf3bf6facf4925ab62b34a6f4559e4b3d132c5defc3b93aa413926e6a6796afb6f8adf54a9df8bd4a52edf4db5f59fee9f1826f5d59e22d7b4945be9f27cace42da5983ff50a01bd53a64cb7b93cf4515a5949d8f9c92fcf)
(pk 9 27 0x27f3ca95f616559ebd4792c5a65af7ba7c4536927d81eea4f3995b7d944f9339a6b382520e1113056f21dcfe6634bc731f4a1937beb7d670cc783ba75ff1544f22737cf0ebcf358d4ab29354298337e2f4cf16cfe73270fac773d2f7e4dbd896fadb7fdab696fbbf395edddad4c65649d5ee0bee1d1e8f8e793addbecb58dab322752bc17a24ac66cf24ef6113988f7da1c5f469293b7bdc49f9da97da27348fae8d7e0bdcf6956dbe8681d6fa54fe5ae4ca8980a9d4d9e8b4b1adb6527b1a1f07cf3291337cacc19d59e925b6b710c7035473a7f378be956b145280a74f4626db47d8ca41074f6f743be83ba69ff21dee32fae75e9f458d28835af72eb3d3f3400cab1d35f45b18f8d0176fb2becaf706e9f469463c78463e6552c52f6d70452efa56c669052afa877b83a7b2904f441dd36678f4454ba9ce9f178357a6139dbe2631dec78071a73c7f05679fcfbfbdf93635b5db54cf52acf1cd34fe63f9e7373)))))))
(pk 9 31 0x1a7ec958832f8eed2a0ad46b1a155277d49f7a1c13c6698f9dfbe51390973bdf6017451eb3a3e732a0e85fdf054c3bece883c665d2f4128ccbb8d1f391931a55bef31cc09e0ffe390c71ea568d334131520f20d0e327367a2b299462188157af60280a7fdbc6657cf96154cffc60f174c4a28fa2b29cbbd87fc3a560932c1e8a0eb7c5effb2bbf4ddc63c23134bda4c29258f5e7d9e30af634bdb2dde7dfd7779c38cbedeea777b7d94bb84cbba13452b0c6cf32c1e4ac8514fef32f30be47f3d3be7d1f1201ea4a85ef7ffc2a92ea76775ddaf95f004646695b6fd269bbff2153ba8a5272788982b9479831f255359dda95dececb861ff971a2c26247f040a6a7bc873247e2b0dd41c1ee64050f33caa4627250a8fa283d4ac27c68f28bad280955f3b883df5a3893c0ee145a739d0aeb5deea4f6f96782809e375c2ca2d074fb1c12b216be0a5d68d0aa93e37d6ad46c682d26c327f793b1f2be8a8f3959f25087c243e774faa6c6b3c1e3d17bfa2693068e6c349582a54eba98eef2d83e97e565a39a25a911f418976a48fd9e876f39779fcbc2fd2b290e0e7b4516cc7da7d9df93da34e7bc050e68d27ddc6f8f95f47b2a2c9)))))
(br 126
(br 90
(pk 5 25 0x146766ac854fe5944a437b859c6976b3a9dff4388dcbb0a51190745754acde9d)
(br 108
(pk 9 31 0x37c9e3f9947c418688d2123e4289724e6db7dfcf46ce06ccf01aba7a2ad8afaad1336e3c02ae49f5a4cd6591cd251b61aceed1ad6599e8a26c3495c91f148b9abf975e849c95eddc59634931e63870b20485b6635ce7e53ce82cbfe56fcd1779a49dfc596b16cafaa8499ac777a5059453947d9dc89e75cc59caf9ba2cb0b5debf90e0b3eee487fb212bc4f17740e51fc5969d67de339dadbc49e7025ca957a422cb7cccd2295ec24593af45b6515e9abd16cfd5c8f90f342900dcce614f25c9a2fe8b5f12e39a3ebd0d63986d434bead0e42db8f86ae3fec834956a329fc9dd48ade2307b6c57c3924af43ac433421fb025aa1d4a4b8df42db30525775a8b384aff7268688bad6a7329f187e2c9bcfe8ab552aeeba2ede98863ad4639675631e7dac39b4b1989fcbabd15)
(br 113
(pk 0 0 0x0)
(br 100
(br 105
(pk 6 16 0x623d8f62a3ec8cc47e257ee6927bea58f37c1c47989bd3edf1cf6963098630e054fb1a6883abb82dac64df1f1bb3fc7a09bf829fb81c9ed20f438fc318ff5)
(br 101
(pk 6 15 0x16e5b87e6314866d7a950d5ba18838265bc3c518aa6d663a1d4edf04c54310ab0ac6728705d194734643d0a5ad8d342a7f6f3fd2b)
(pk 9 26 0x114d2af90e17e295f3788c36fe3f85885fe18f534685b54d6ef76b4fa6c7f57abed7c04b5974053f7f0595e4afba7e3e25506d6298298710646908fe8fde92b4604ea44662614218a41446fa7fa4d876aea18d2e10f43f8a70a6d4a0baa80a8fa2b527b85a9704a5063855b29514af3605564620982d53d268a95460e8163fdf1ebf8f78cc1a726c2d988540ad68a2fac50c6098f519071144572bd0ae12e83c858ceba91f988ea7b4398b7c7e298c839cf22914728ffbb0407090bab1aa537a56326b52aaac33d95d2af74ac7fa902c234314d8205190712e937d8f0f7a357a2db56aa8c4834a89b324626dcfd1833643752b6b714e9458b4cda3ea37554d86958fc0869843f83b5215f72bd8de6095190d3eea03c7b1a3d8823fb78ca56b7219a07f1f08cc40c50dac1d7441c7fd1a1523c173c7ac1190f4fb3b76f757b34a7a5620c7450b5c5fb24caf3ab044d51a6fdc1dac897bc39ee638431427bbfc7fabe12f1407c660b0b58c4fcc2025ec56b3fd8d3efeb70977518c7c3957e5675fb23edec713ff618809f60760828f52a92a836a47bc3219368df40545c660eb3f15b7f87fbeea95e5)))
(pk 9 31 0x1a79d62aa814d039feffe10a849f0a4ddd67a8c6de1ff988c3775641414a4d39fffb6b29d08f73e27807ed44d2a70aa8df6233fd3e0fffeb3df6626142e4bb80990740cbcfb1056b384b73f30abe0f052e5f642d54f80e14a4b49c8a6a0827ffea4fb0bed73344d54261ea61694f8b7263d8383ad7147a074f7b427c389f157aa330a653642fb58b59cb54c326156d4cfdf10f7a324f0a82baf4fa3e659d4e721dc8cc724f450afb92b8c318f8f44ce11edf453e0ed8814bad8ffcead62da7caf9f867be861f9775aa430747aea07ca18d36350afd67e0eeed50a8520172d65de2cac49e12b28964944a74928e324f7d94cbaa6f81c0ac6d7141d1970a4dd5ad675b93cfc09853ff4fb1c029d66a24f6156f909778a436b18e12dfec7467c135563d1cf3e7f8550e99ed6317521ff8a27bb6d396f)))))
(br 98
(br 58
(br 163
(pk 9 25 0x31924b115ee0f08defb19b6ffebd3130b1f0f629ffb75946fd972e688294b59c926e18ad1884c5b3756e8e2db04a48ff00e1e71bf3b8b5f766cc56f914f46f8f88ca52498f79243a0b2c2de376cac654a56caeeaad67ace2f109b96aaac6e50523ee715eb5732bbcd1594efd9b729d6efb3c1a1db63d1a1496b76f15f9dd6785c63654e405ab2bd5da24af85e3e1ef3a2a56df1b9b394ff9f1362101b71bb49d6e852b5df89ab4132aa51916eca7d9dc33de1694d2c6e6cc92563e8abf2c50e722f0aaf41381614313f59d958db20e1096790dba56b451d9eaf92c2fd6bfe7e0ac9364af1427ad8f9b25a6e33bb1a1a8b9c97734ad47c6f84d91f83843b2958f55583c6e9f0be52ddab2d4519490fd2ce57a070b93b854af6115e153752e2de292cff02acf04d595dd262f22a3ebf2cf071bbfe3db1268dd966ca4ac56e4b0570a4cbf03bffdff5)
(br 100
(pk 8 26 0x1a5692d7f345e6582484e457cc9ce0a173098b7c316f47c6b17ffe4dd2da8ff782fad798248fe13ff2b1907fe10cb834ad68df1f2be93f3dde77b0c90bf1a0ad38b7680ae71705fdf85c6779dede13b4a24136facf6d2bf3eca2d696577b7d851698c5d2310ab0a42728a6584e7f85f92027e7ffd2a612d47d15dfdb8b799e65814ff7fc62b8eb6343d973db45edf3be7cd3772ee922e63729f804cc70b7dde026055bb36bf49b12c44382b2bed267e63ef0fe288c64bf07)
(br 91
(pk 7 22 0x2c533dac6ed12a94d9bbbbf6d2292b0fcbd536452f16a4b09885e75374d92cfc05b555605fc2b64c372972cf87e4fd2b9d26c2311bb5564fe95a8bc5c17613675984dde14d65a17f549a6db56293de612570a23013c183bb6d367062ad6eb4b64622f6507)
(br 73
(pk 7 23 0x2b969d61ce4173d0263e2d4f6d9961e96c5632fe4a69c8c5b6d22f96bcd2a89249e9bc125132c0906bd4c7b517bc6f1b8de3d39fff7e75073bc5f0bede194ff39ce2e2d57d8cffa947a75173af386f3eaf16b916c50886fad158de6bf365ffefe560bdb3de758a514fe5)
(br 55
(pk 8 25 0x75049fe72da8a59e7fad3e0355acee72515aec8c6ad17cff538529f9a2896cda945b773bc155a891161579153e507ac980d452a72bc5c8719632eeaf2ef46aed8536311180a254a6beae8faf79c3f070f4ea2e9f03e51d462b524a2930f45c5a8b845b770380eefca7787a2f3fa5c0d45f0fd7e0777b2b08c46faadd7716eca9c689aa4fc714f9b3b42fc7cef357fe9f0d4a27fdbcd92bb5a293bdad3b9de124d3bf665647f0896a744f7e1b30f46ef4de72ab3bf93cee2d764a2e4870716a7f2ca80a5d4fc0ee1bd904c1e315a556a21f8b91586482e2bffeaec5f53b686ed6a4c361fa5af7bcd917aab4da9f3b92a5fb0824652567110bcd2d4b526aedb54e4acbe4ae10df380aea9f77e54f)
(pk 8 23 0xd92bb3f5a7fe49245cef722d364fcbe5b59eab7764cb144155d91f92da3d0351753a7c521fe105f18c3b0aee92733439d9321f9681238ec8bf2b16ea26cba8fd6aab5dc2a2f17fdeaedb47a9f0522e6cc95ec517eea6e17f7e6c8253be7c0a85cf6415ddb55dad54e6cad77e04c7c499b84cbe705d24b5c29b1456e773080a6cafd69c8e21f83a3e36612fb013273641587a9cf6a6cbaf79596158814b7e529e927b46eb577d9e2d354d38b45bd5268f8ab32db47a739b8256a73e16f0c58729b25a0cd68cafc7e197d63eceeef49add17b545ab15b9d61c12b496ebbc2a78318adcfceae45fe12abcee02c2997ff06613a739ddf249597e6e73da9d54e2e0ff085f2a78b3fbc292dc29ffd3c7a174ac0a37659f5dd))))))
(br 100
(br 120
(pk 7 21 0x527f2a4b257bd6257c5894d2ab4efd482c28b4c49b938b6e249d2a1e14cb5856209b44574ab58b6a75892ddfa96d43bb268892f9e496ed2a721a24b5629b14e3e28cfd623209b2cb7618a47c163d17cb5362dacfda1fadd1aa293c96dab3d1f1e7db96b679ffac09e3409d89277d10d82f28b15a4307)
(br 57
(pk 8 28 0x7bf73f0a95e9f3dcc49a124b4485c9f30e98f90ef757cf73204b78bc1e37b2c3fd5f426949fb13fff27e4c173f16da4f78cc639924f17cac18b59bded7752add4ac1d058bc136d2bf149a3f6d7da3effb4b19e8776311f8b649bda18ff1ed1708c41e2f348b8ca566f1b0141618ffd4e32d0c131ea576e0164a7d6ea9c120b6d1e8fce5122d85b7b450eeedc7bd23d8d9259643ef6f854e1c2a8f88b58c9a17081433de8a4aa2aeedf21912813f34bbc27457bdba2f07)
(br 71
(pk 9 34 0xa6b882539588bd8d3cf09aee0a64e5d16c863d53a7c5ccff9c23249f8a213df798d35bc4d93a1c8c1e91dbb027ac22363d874298e729ffcb5713952a4eb121add8b63cfb7c292099b5bcff878bcc2099eb445a6217c1b17d67aee57c1d3fdec5eb754a93344c2de0b1eda9b728132855a83abb83767888f696a517171499fb28384d0768ef8443d82622b1058be7caf0baef7159ec2231b6638c726345d089b6139039e0c46095a4f6435c452b132dadcc2f18db8f6b74d37b1826936ad8d9bf24c861d3feb88bc0ed106d8d714ac927e9a4909adc1d6feb152dc87ffb7cbada6583d94edd84627e0f0a6fba983f47edd2c7b054bede2dcbeb19585f05fef2d52aeeb5ff86dbe57d626882cbc61e77796eb42fd287bb5dd2c6560f1790f48260ab5ae17785f6f3d1df6796fc5e616f5a9b452b104e2ec378a4ef9b4e348267e0e632ee0e09e595)
(pk 8 34 0x1bcaf9681304a7efb16fb6957b6d1783c5dd6ffc870a7ee3f07b6ad5ff7dacf30a79ef9cc3be1702d0e5a8a0e0947def847b9b25bcdf642326b8a3fc0f533458d1d52b728d0fbe0e8f6166fffbb007f77b4353b683c5e4cf038b8293d1eece795bbc6887bbc32407a52d8ffbdadc3bffe5f1ff8745b74fc7989c1ede69b3c2f8fe567ff684aeb3f4d96c6f492f3feff3fe16342d395f0fc5c8a7a0fffeb13fc26436fcf81e9f98c1d36621b7795595e5))))
(br 70
(br 109
(pk 9 26 0x30a614afe14a85df67451f1980b9f48a672698a0eb781c3601deef377a262a7f7c37c501634a945966103b19930a2d89bec2848b94ff00ed5a55ee12c1dab1bb1952ebb90a4cb64f354ac4cb4fa198569e6c28a33ed3ff3ed14d6dee7119b7ee6df99de64967ba79b6d684328a49d07082f7a2163fa2a0beb42e0aa2a55671c48a62924f2117de657cb51fc22dffb9d3e048c525559bf14b49effac53e8637df67feb7396a7c2effbeb7c38aa81259747742a21659f4dfb5cf2c485a24dd9d2a8855e16d272a038b803271bb2e86ee6d776b8bcf5542e65b39859506ea55b990e4295b3c8fa289666c64aebeef4aa12ece9ebd2f573278139c9e2a014a976e20103b9feddcca9577ec28327c049501c0edaab3565b2ee849f38bef2e0e266bd313f255a585439944ed66585ca26f37)
(pk 9 25 0x14ec90d683fd287ffa241779e1d1dda4c77abe251098fbc4f9581dddfd04ffc9926860ec90f4b6491457e171f9b889765de0756c52be2cf1495f2904491b8946e934a968b65ddc21b2c2a242956b4fe77249bac4865bbe03cdc2ac146f8487ee148be7f8b3150b6f3cc42717568d2bf6179e2f9fe9b30a1c4a2d0f70c50d9445103ce5a45f3f6377c5a0df655577f2b451bb0a562310e91acfaab17bbf288b84ef7f8f4c3ac04894b61eec9ff9f1cd39121d13fff27a252fc62d48c9ff19ef1eed4e8a2df380eabe6edf03a16cbfc215634ff778bd12e50d213ec87bad7ee5cd3558bfca7fac5ee2fe6d26bb808295dce562ba2f6fad098bf589775bec2825f60e85c7eef7fc55add72ed963219b3ac0996c0a0e14a0e829482d65ddff805a30155f3703a5335c49ff894ff23f84d714ffb09882ec2ef18ef86217e251783a89354ad174d2b429358ba252ef840ec518f2e18b64b50c73a4d1f4544fb83a432bedf9f6f))
(br 76
(br 178
(pk 8 27 0x3fe13c0eed0bde3ddadca2172be7f9b6cf9f36c505f7cff97cdb9434cff7bd90d84df072d1bd24ca53ad03add0bb684cc36249436c92ab3dec5bf9f2eb1a1350a2b6dae6ebdc3f458f912e307a4e179ec247b9f225c69ff65aace75d3fe96257245ceec2f0e8b5ac5e3ddbbbc96959afe9b3464ac8c6c5a1783ef8281e9203ffc86955b9356985df30b848a677d6a3505714dd5d18def6f7a626c92e8d5e7fac41742cafb2b6aac5f5646bd9949ee0e2f05fc2ffc4b4335bd893be8e924e3dc1d2cdf348714737ec0e2f5a2d7d21e6a8c4bd249b742f847dad10e5d505bf8725ad73b2bbcca462583caa2be73add79e8a7776e39f0bfe8d5b5de8a1795f5)
(br 190
(pk 9 28 0x9e7b3fc862257b183c66bd47c9a97ce16f1f5e92f9da34559449e1ba3074a343ef9d5083fff87ef6c2d27f8834983d8d077a887eac3be3d98ad1693cbd9b9e1db6130fdbe9f2193c244273ffd74df755b806b6e4359e2f3bb10f572eaaad075260a7ceaa968fc5b18e110733c7b658afb095616e109fb817d689cc71f32d8413abe49bfdbe6ee997ee6f9c4f75d0488ffda0c7ff9e7c5badbc610f768968d349fcef70be02b4841e21e3e93a8c6225a7974b77590abc0f2bc97b4c82a08890b592c835739cb5ff6117812d92190b6f56f7d1169b24312cbeefdb527d48fe1058c5854fb468b62acdd8054f9c182c867e2f04dd4dbb39473815e8c6f3f559dee3feb4fce7c62787813a78883c85415e8ddc39b2ffed30b658557cc6eb6a80a6f2f3acf8b66dcb2b10d3e51a4cb7aa563ded32c11d6c61ddb4562d237cf826938534b16b4bd91febffef368fcb16fb0a0a6da3eeb0e2f03d0c59e1f0985c617e507)
(br 214
(pk 9 19 0x1def659c23269e5724e687746cdb4ac2fef6aae3acd60e39d3c2644a95e51ec9e870bc1c080e4f0272b3d90b592bca6b35dc465d7bd7743158ba8bc8630b598a42efcee02c2d1a436aef896c27fb7daa437796c3dc38383fdf10e821b3de552082df82b46bd1179cfbe5d25a6c62b4d6ff8b6758a7784d36c6054f8eb85930e8199f96c1e25f50282637625d9c57e7008ccd1edb73e39c057594b5be4be672ce4f930c978c47a2b395f4f908b70fee282bab3b0a38b587b27eb2ec511dc1cc28758caf9ac43df4996fd55ef30ac2436a9afbc8af64af281d8c04b99bef6b4420f6b633633dca4892dee217bef27b08361c758a7140f0e9ab2783d8517cc17b39ad963099838f6af87f8c1fe59a6adf660f2bc669bee11038c810c94133636b59c41915a2a9d594ea020bd1a573e43e30bf5586cb56279f2616c1c6fd656384ea9f37b09452617077ff93eea87ced1)
(pk 9 23 0x1d4b6695c5b269182a9968f8cb9a8926acc7ba08af923dc6bacb3db96750720967bd2dd1b4cb9a93507aa3ebd16c079c9a28e6f39068faf517dcd59ac5507fab9a419abb3b09af193f6e87119f409166e9ab6b4dd570b77b551be15bd5f3cd16dad74d1a051ee05b7e4debce259b3d6197ee130ba5b9ba16c3baf8c2dbb681c7e02ffc2e0bc9927d41d35d29749f27f2b089fcaecdaa2f2bbef2965521833cf349b0e17838f6c6addf087640e5ac2ff967aee9962ac0ab114d8c265b8a2218a2e6cf3a3e654301568bc9fff9ce4392cbe79e145b6343f5d47d6fd43f658861fffdb3de9e6344b6afa8cee2f3e650ee750517adc154879b4a59e5d2d9cf7bee7b85b7b6cbbc03ab7ceca07b3add6d4f94e2ec68b64d2f2b8293e04d6ebcf3df6c15d6dc7bd61ede78260a075d02675050e889415ac6c9afa23da4c22364335ea9b57562388bc0dd0e9af73cac84c5df724db5b9ef7651783a176367cc290edc50880ab43bbca1b1fdd96c835ebbc461feb0fcb426e71ce2f21b6c985db2b777f506d55299dec2ff829edf387e36ba9ef46e631))))
(br 116
(pk 8 22 0x12b099d77c845fc3b971883f0982d36d2314f94728b45fad47c0902d1ac6a7bbc55885d5f66277cf814c6ef80fcb97e549b52084fead52196b0ae5c43df85fdb0897a2571634d8a8cabf02889cb0a929b72eefc2a361be5f19c82ff968295105add37b4ca09b7ca232da870e8eb2ac683f2195995a7909ced2055dd7797d241d0be1310d255f039b5e7e5453fe360be290db6516977b577cd256426052890c620f17e70736e5c656a3b995d5be3103bd8ac80eb75dd5fb0ad517b974f81b5ddda4f91ba4ae50139593a296fee7b136f6861ec93fe1d10f7ebb)
(pk 9 25 0x21c1fa82661e75ba4232fb0da566e7c53fc6e57dde21faad30ffcc25fa880e1d0177c77ffc36e5c0594bf3084f5f9454829fdb27e4c6e188622a9f7b0be10d3f0b2831f75ae5db4f7370c6285f9f029b6314fbd95d80b849f7b11c98437b73bbcbf23e418bd68c773c4f1b7a26121815deca93070261d0f60a2fdf9b18d47739c5f015cca3269b15b57c149bb3db9ed5c20a70229c2ffc8f989b7de75da1dde50670a6c29048256728392a1d067dd8d95de0eb5429ffc2677ba95da4decafb2cf96ec62951b1eccefd47aff83a6e0c2dcd37ff02b2f395f2177cac6e7e11081c6ef6aab280e1d6d86ca4118c501c07054933b8dda37090c63bfdf9261ff13b7ebb21adca20b7b1e9b6cadf1ea3b877fa555835db05345d4ea0e655732ad3e893eea0520d952b1e96a6944dd4a278dd7e7fc3d95c0e57dafb99069a02a6fdd254e3d059454b264dafc93be31c21880a946e5cf))))))
(br 102
(br 58
(br 186
(pk 9 24 0xa4e256027e8561c477a32f85c64aecf5c87eaf37982d90c8754e378f7dd62759f0bebf1566885f47ffcb737c385f7258a267e17d3fec1705fee84558f4160b85f13589f827b7ca37994de22c14fd28de165f8df3a87249fb6cb2754ad95f56ede2a41ef330626b3fdb4a54cb257ee7ba791e9649d95ee0495cfb6c171996f94fc8fff9ab0e17dff0111a1dcef97a2295a1c65ff328582505c662ec72139a410b828470c73cb95f344cb33cde58ea9b6393227cad0f4a6e791ef71957c91e71f6f8417c54c39b2654eca898b28f636ac95a7cf8313e112b8652658731ceac66c6155e84e33ee28b09e9d4fca5b112c6416516f21c685c2176332c1d2df94a27694f90e7e439e81d60b7b287e6f519d2563f4966c92364ccac5919ace0b4d92da57fce04e3384041219da549c9e0941328cac9d5eeaa6c767131798d46b94876517012d2a6c5e0fdf0894ba93aeab9dbc196f1642ce35ce548139cb58a905ff821138082b9c2c89afc9521378fc65eed7d27634a5c15becad)
(br 194
(br 181
(pk 7 20 0x3572e107b529d24f2b8a518f4fce495a144eb10810e2cb3291916ce44db239c38cad995f996e8b1f25677f133205656db0486595f9af40ace1d657856e962ca74548ebb29b8a7565f39dfa74962c996b16947c16a75f973ff9ac1fa151d763982e7a8f9965fb0fec30ae22749d13375b63f6b078a94ead)
(pk 9 26 0x11b1ace3d958862a3e0ba58cb84dfd9289b367588f536b732c593f2fc5c65639a50aa516cce92b23d08b3ff3654ab4326cc8f254e21c48656392a414df3f25568e6890fc38cac85122a7287132ca64e6f929579683a93acfb24aaf5167c3f8f91abbf921959cd9a7dab27dbf141d7fc59351a466cc3db8efcbc16511ebfe13a7d67adda42f17751f967c48e6bd164efe4889cac8c23938a89f95a4aa9983d465efa9c849fc25babac53ffc5e8fa3b95ea76579ec20940b1e6ccf996c4d960ad23f14577afe2e78c72befc5b362572ba900aa9b99c12a25274df92e65095bbec7e59153196049594b4b85424b42e5f951bce0596cc7d1314686c9765154429588f33274388628e64d8650e8925e7dffdf37dc5cf5b8556a64914d4e0bfe1b7daf5271675917548f2bbd923e32af198d9d7949525d0e19c244daffe6cc618725ea8d7151f194dbfe9d2bf3e0d973d48cdf6ffa6cb21cc3f39ff4ad7e71a3))
(br 216
(pk 7 25 0x49ccad9d6f729727a4e75d57d9237b56eac31cd2744f1a2a25d8249ece6bfce77ec343a8dced69388d29764112eb3b94956206d296ae69b2cf7a950e46687db2796737de97bf4bdd7c730ab65ad272f)
(pk 9 32 0x6f8af6f99442f5b71175f57ec9afbf61ac46f7d2c88c922af56653d0bac5c5424baebe2ad164112e454a4734f8cc518afa16288d1265898b7adeec8225dce5b270150a7155e52facd13ea92d61b9c4ba784246cdf846c838253d9d4a08915d6077ec158f8ca94c1a3306ce5f81bf675c573ef9a919051eaf59ca5d4149f65aae7a9889ebfa507dc04456bf5b5693b9de854f35e6414f54df546e70aa52ed7c53546c9b762977d9ba08f82eb5ba24e883c9e450aa174dd2852b79533d8d7a157764ddd53ffb625df5ce5aaf4b2c5d442846b0e82d6c7359ed7846ec85d1349ee635e3446d785549d632a35faef411b6cd58476eca688dfcb997659dc2aa4f2a8afa15b9b0cbc13e48a9834ad6bd25b0b5ee412fe856a88c0ae70aad935f2354a720aead2725ace2db0c941530eae6c1a37764ba565297e872b3d28c855a35f5134a8aad92f6dd2504ba56c8ca27737d5ba556768dc136f970bd820affdd47e0ab7b972cfb3df9b68afa89a82d7c2b24a35e8e6d7c2b37e0ac9c199239a56ad53518e6b75cc8d0d))))
(br 100
(br 210
(pk 7 18 0x5d25b565f8891f12c5fcdd488cba2325f4b98bf328f8462ab7529753bce210aa74d9a2a94bf1156c495c45536a547c47282a97e21d7f356e17754eadd597546fb635f4cb5ead51f118b66592154f10cdefae76547d25735aaf66796ed35062d5a5bea56344603e57948303fec92d11d66b95)
(br 90
(pk 7 26 0x458f0afce93d17ab1a1c138279dfab547d4ed29f37c5cd6b577e954fba9e80a7e60a941656d6e2fad5eeefdd72935bc3538363451f82613ac5a57b35ab46b2a3cca5592b56c6fd9ec10940e8b8f56816d4a4a3efa4183ac2cd92a9822d43b3a23dbedc169a4abf7773c689d7d1102af5a56bac0d7bf6f9dfa9d736f1bc2cb3cf535362a12ba506ee095b5affc1eb7baa1dff23)
(pk 9 29 0x5b88f11a6a4e9f499cbea6c5493f3c90d3362a25d1f5e9cb5a829639229c9df82a3f2537e2993f564fb7dce3d26c9ac45b4d88c4bae6bdb8906a54cf020d7499dabefc5da54d046eadcc95e88f915ce17d4ac1e02b7cd868b139ef4535462a2144d927e7a29380a7c0a5f9ec7b8a41843243533d4ab982d7a9b1eb7f282775ae29b11aad8a8bf054cf5a7512e6d4a99e0d9285a4b883127722ea0d7a4b9b518b44b83e68681cfb121cd93d5b634499b949be76bc135ca865b3c16a5379977c869302b1f2fc149e52854cb8ab7923cfa5d1a955cd7a11ee525b6e8a56b11f8cb8aa51eb0a870a87b8f9f28c2b1f0797ecb3612eeb8d04bcd5057a1743b5a55d56f33c72421520d33d682a41926e3ced108654c870b5a4a6b153ac3becebb9e64a9ffd7a5e97cefedc49cd95f4eb58f56e7e24e10aadd4e0af50c91b5ab60fd362b948a61e71fb2ba85f7c0aa1c87023f9b5a497fd6e0f43a9df695799afa8550a609527538580bbe7448f231537db57dfb9c66c6d69b4181a7ade47996fb439733f0b83c57dcb2868dcd6b5baade691)))
(br 89
(br 40
(pk 7 24 0x2775896834d57a3e72022f7b9b22b2495b7c892bbd25733cdf28ab62d89bf5ec42259fa3e39b56025d3944c5b5e8545edf9b26ec43588a6c9d7316d8d2b782950aaf7a9822f0aad5685c2269b5015cc9b9a95306742ab10bbaa67e10553a2daf4e4d10548a685dd7cf)
(pk 9 28 0x11752d5cd1f30449e4835b5343c1d3f6303fdc02c91568f2d69383151184409ee5e950fedf65620a20ea95cea7114d333add0f3d452d2eeb488c362fa3dd6748a42298f5ec2e4f90a547e8a170d80adf088a9d4b012d248973a036a5f8af172688a782e8f2ee097753ec69a2af4ea24d7ad512712b6d7cb52a7d9112917b997fac2f24ecccf0b56a025fec8bd3f36b12d5d45e2a5a8c1921ad6219aea954f96ac42bbe13e52f82d512fdc2aacad5bf36390ad1ba99e92012ac2e4dea5ace8b5922374bba23aceb2b86561ee4fc223368aea954e87b4206918092b95efcb55895e7b41815b5d64d9f937346097884f73617a0c23ac7b9a39f71cf3b44b799e2d1eda2435f85ef4025ccbcc1959afc21fd8839fb83df62f0bdf67e9d0d136560d588af6358837ec2e9d6101d4984546158bec2a2f0bcad3aa23de74464b2fc73f602c74635a572454bedb2b10aa7c0a17df0fcc107eca7cb1c24eafc3f7b4d364e44e1742492bcadb7d849315ea0ce6d8df6511e8fcf64d5f8b6174e80f3fd))
(br 64
(br 90
(pk 8 24 0x11314ad6b66a94b9e357b367720cbe49b5485f8f954d8b64e3837bce94a2fa9047060ea764a2f75da8423789541a4d27f7b9a1df69b17c15ffefc211c5ee896da8e563f43ad495e357aaf89e02895dacea6d27732d3d18a3fe9dd6a2676f4d96bdfa29dfc94af84a4e89d8f26d1ed0a59eaf93b15dfc993c43ff3fe14ab5ef734eeefc23148bbba06aaf91e17c9ba232b72e8f1fbdd0e93ad2bf5d914df7fcd4b95a57fecd6bdb5051bddfe776893aeaf72260eb7a6b1a464f945be37ad5aa262317089bedbee63f494fa943edbd2b47a0d4ac34776413442e576affd10647b7a68dfbe1c629c9f77a12f2b0833d31dd2ed344ea0d2ad4a6b972bb956ce7de19080367bdf70452b4d1eb56ea4ef3adf228bbfe0242648f3dd37dfa8c8c00ea4a38faf5bcbe4e80fd0d)
(br 74
(pk 8 26 0x5bb41b56937d11b0db2d7da895a3df66a77c876a237dd69b4d579a20fc5fec90cde5d61769b69619ab547c5defc5b01e715b27e4ee419abe1ccacdfce324ad7ea9865858a3da0cdf949dfeb53a2644579ced139e69352c05b642ea659cbcda40513ce215864b68d6da6c46a828fbd0a345068a3947d151fb2a71576ee6e9353a02d68f97f4a6a44ee192e9cb4b0855c4ca9f5efdaf6fa0d364adf6a37b91914e754726cd53fa421cfd6d813e9093ba562f76e407ddaf2bc934b9a1e8cbdf754d1097c9dcaf0fe3e116fd90d)
(pk 9 26 0x226bd344f64f11e06c4c0446a7e4caefedc94a23c4e5528d4f64f1527295935a2d49dcc736206db8e48b3b8e447f9914f93c1fc79ca566f30a8984e7b0bb04bb9b760a610946f3dcab3b8bea59285b84eb49711aceeb3871222d68ec8b71a23f1a1c85ee6cc9e4658802e5ab63446b208e55f67725a7e4d6ea5fa6dfa4a0e9269d51082cee5ebaa8c65af3d17dad1f9863c3289ec8650c4b0b12b0ff0a884161996f747b3bcf87ef63cd42a4ade17b4b2b5ff38fe4d7ae5d6eb3ba3e0d0b7feefc229e65812be20e2ad5aa499eb7c930b009c2047e2f8f5144665bdb64de4310eb5df88c619bced91e90cdf4a2e71e2d0977292a3eb51396acb2e7140d0f4239e957e2147dce5eb2c8349c457112c448d5f3623edc4453c7c4f5824c8b909df70b64a2b74dfda2f70f381e867d11578874a1cfcee5b)))
(pk 9 29 0x2587fb20a9bdab11835a46627c4c4ecac9e330e97e3570cf91f4f9f99de4cafc936489c9b730d6e02a4e4af40d418b6867b93a7bc4d1f922d9270d3896b7928156c8b641a1ab63db64de459327b3bcd8d99d17d9044ba4eb39757ad5a6d712fc830116cadf38d5f50c3d41f7342b544cbab724c9315112783d2b5651326db944b8f50545497ceb179718487975c4051f450b13f6986948316c3d8c93dced54ad134fe13484db4a336753979d0e8f6bf27cbfffd8821139ee7be5c1e93ad4bf4e9353a2ab720ec49dcaf075ac9b9dd6845df9bc86d60e792a8cd1177e2fad59dd7a0f3bfd9378b657b5f2e99f2a1175b2ce41a4eec22bc4e0d5a56e89c9615abb535c952a49e723c0a945b11186c5ff9b3656e22a55a6b174d75df27457db2b3885b30111da93ca292b58d9589bcf4860eb5b69b33e518a6cca83ff72be4ee9f28a3c6405430fd3dac6f8a035b50ec7cd60838ade0a459f6d85dffdf0b3c4c1515b54a932df640592ceee5c8b3e02172bff6083052112e151e9c180ace0db55a4ecd25644b9a2f52f)))))
(br 109
(pk 0 0 0x0)
(br 90
(br 103
(pk 7 23 0x7f809729b4fd8f2a24daaa54aa9cac3f4260bc180971b1e2e6900b8d2cb7dbcc6f2e20caa64d55a9c3ff1a4c1c43b1a0971ceba86a5368f556a769051386493eb1106a0c732ee6eca5898aa5fe02e572e12e44c9c9ea36ac45b73a055652ca742ca0e3e28c98a9c300e95828c444ff655b8250ff4193ffe5f2198db1)
(br 116
(br 113
(pk 5 18 0x1cfeb262adc1db15293ba3ed2c61cf757bc790ca29f23e734e04ed5b6538b895d3e5)
(br 70
(pk 7 21 0x1672a7dcaefb194f826c69b5880b6fde1976f1303ffc07230a95b82e7d90c7c650e0a57d36f703a29ff95a3c4afffaebb0142e07020a40e13a18fb2117359fbd3dee0f0176c2fa2511826f74fb9289dfbe49efc898103ffc057ba1a2e145b65)
(br 58
(pk 9 30 0x6b4ee2f82645f6728f9dff795f1be9d6206a1d24c5f4d2b8093b8281a8a90740a9e11765f2250e835192313114e20d452277614dd8729597dbe47e95a21702fa789de4a497bf15fc6f53bf053ac4a311f83a6f511f51dc1c1bbdf0385f5644eefd8d7d2d86f68d76288588f5bc4af311ba3f05945145fca6516f4828fa9189a3e13826516356777b4996938b6ac95f05b29be7edb02817158d373e0b6752fef8eea1c530ba9c452fb7add98d5c6f9144c0e7a257d8d2baec6f9f9bd1f2be713a8a44adbc3a6fdb85715d3c7147c0e57d8c8adfbf0a9212b95f6da564adc8df0e59d8d49e681e542eecaf2ed1d50e433414acf2a328fb6d411cd6e8aef3ab785f5b92795573a989d457dc0b17c73ca2328751a5d95989abb108be0a1e0fbd67efc516f853b69b038efc1718eb1fb71ca1cea66561bfbc1d1943beca28feb1bc87311f810146f899e0cc3efca33fff)
(pk 9 28 0x5f5bf504da41617df41353cf8ca4a2d81ca257cffadc67bc778b639fd5b40e43df4785f24f516d252895f47cacb3a1d8d1f10b96d9064adb6a6d3145b96e0f4774f3ac53110fff6f82c1efaa99d6565111b68c8747bbbcc746862ef4fd7637d2a45671eb69be1d24b1e30a8b27dcea863d18bb3adb8783ea2fd394f5d82c1447c2a4f1e8442904caf81d14df8f4771bb295592be5b00a5fb7227129be930ef50d585555a4629f3ac78ebdf4a938dd81a8a45b5392b2f92b3f4396eaf94e0e167bf153b93e68d760b25495a7e503a861ae3c6644336718b18092b4f0785df4098585b0e8af0ea747c0eb198c05b3b7e3c6edbc8fa2abe3bfaec5f4d83547b46b208229e2916e261f8389e0eacf94c2a568a0bb7da24f2b2ba3e94855469a27a5795a438868c55dc92ce8a8fa82431ccae153ac9c14db8b6316dfb8ef2f85f18e1422e0dac05b38d1ea054be89159d552bf7e3bc145552a05c948ace3d2eea7a491fd7c319392a9a93f702e250be1d1495d9dff7cf87e19ef6fbdd34627beda561a98c1fff77))))
(br 95
(pk 0 0 0x0)
(br 108
(pk 9 32 0x28c7a4f197ec1e4f01438df1f6d8decb7fcca0e0b692c999c631ec7990fbb5f62ac7a92b5698f333e142cfb8a3c63200d70a6fc363ffa1109f982d10398c3a16748268f10e53076b9718ffe63de59e164270f6d4fda465ee925b275b447ed5a83a0b1cd26d2df14a2027ad3a8a231893c04650eb3c4f3e95cecc9a4b9fe9323c24b3f7a7dae79f88d854228e907a85bf7c434e04e8f0a83a73f6a1d26894ff59cfdde8931bbe39825073f041b863fdbe461670a4ee90bb3b6a35bfffe32bfddec6bfebb88a4e484ee54981bbeb57fce7b448aca933e165850223f7cc13f2e852c6565958dda6358e4fda8154a92bb96c657f93d142a22bbb0aef4993bbec330a0aad82c24e2382873f6153eb3c736311b4ad43f657b8e6896945639d30ffe925ad29e9866bef22cebdc1288a4dff44da5bc9d7b93c048436dfa737c7ac6be88cff4fa9c4fcaa32b)
(pk 8 32 0x1ee3f58b480b5b520ab3c2a93db62a4131f7d6f8c8538f7504a37c9119095f3fc16958958320a723d47d0adcfbac460b02b34163d19b497d623f1a347adea31983ad29fc61821d050aa8c8524de2a5fe1912eb16153ffe10828fd1eb3d12b1ead48b647d86b3c2a43b7bc7d8f4d8ab47c625a8782f28de58a4ab2756188dbe73cff95b46addb665b4b1806a73d0b1adc271c4fc1b8f8fb395997b457e9e74eab75aa7da4ff10cac5f05b7c07ff9be1c274ae0a2256c9d4184e9f753f5b87e15c6a6d7732c640acae2495e145f778f4c74a0b256de3532b37a48bebbbbc654a0b4fb2ba8f4cbd629c5)))))
(br 120
(pk 9 34 0x1d8f348f9202d8adddf8be1930d1f630664ae67924dc29268ffe493d25626511358f9f68c4d36e7fef7bd944924a1def770dac4a3ff6559e8631e246585973a1face886ef8a7fd636a27b0517971ce64120b17c31e68356a515e8be0e3acd3a83fb873c5fc63d0c8b2865ea1c0e6247d0a29272e110d3e2faab6db482c1307be8a9495b83a513fc4f47c046413438590d3df09fe51ff807c36a07e501cc7da2e8d80ec7166c870388df6094eeaa9063347c6259b592cae0f068ca292a1118f6ed12b63121ffe0d22973871925a6b973041ce3bfd2b60d0d55fd4ea2ffb9ff9283a9b0c6bb2ef9421f783d25288152a8aca31b1146745b05ad76477e9d490affb2cf1525d95ef536577014e8b292ad57bce133fa995ef7963362d9370847683deadb965604d8408e18092c0e0917daf44b69967fb4f380feeff90becfff780765ad8e77c7d942c80b582d84c4c36a1ba7)
(br 116
(br 78
(pk 5 18 0x31d62510689779e56d8e4b2df05269f44a311263d3e0203c3adc9fbbef8afeefbd4869b)
(br 210
(pk 8 22 0xb81cde3d17c62a71958ee703bec4fef08c503d0e6f79e926222eb37a3de7bccb3cac4ab1d09e71f5dcbe0d0c79267a90c0fb95ea458dad8e0ee3d08c92182315dec6753257dce6f3fe860edb92b616ced11670d4b0ef43ca8d1b99734d738c4352555f304351e070c7c15bebc63f9e17e2553f5077972cf6a45228773efbea3eb704c962fa7c7ab553834e79ad243076747831cbe09ea28bed231e56ca07088ba3c4aa147c6487194fea4aa59260eb4a3ca24b9d12edd84f63ab6109d4bf0e8f08c577b1827324b20d1fb712a968face1ab55a4d1111a7c1d9b)
(br 113
(pk 6 21 0x65d72412871cf2e4f73a3e8a31195648f0d7a83a9f69288626900d42ecde7f5112590649a1ca24b652789c95c7cd32c55a16f2e8fb7d9514f56a43)
(pk 9 31 0xdbbc9a3eca057d5b9bcebaa099d63ce7c6b0ac716839953467bcbb9e96eb3c90eaf3d8d6382cea896dcef3d37a77492251747a880a1d01abbd1f1947a776367c3b35a8f8e23d7381db60e927dffe499289f779593dffeeab4b36549396b329151959094786a1703538a298847f56383dee8ac12dfb6c548c41dc18ee795b1a2778f359c8c953d495bfeb43518ec2a2ec06a441b672b9482b7659e4a2e18834f41ead11f8543a27d41a328a65dbef82e96099ffe658ab5eccdf82e5d0c27a4f5478ab28a28c5ded24305d880158e68826c1df4a80996b1ffe2a48b4adc2cfffef2dd6a562a51ecae5de7b49941e69ff3d0f52cbbb7d0c6395b218b52b25d140a4b72ed3620c7be4d760e6562a58c96ef9a4904a3ec62a48944863d18a7e9c4ad19a2f3cd67125906f739c44e4866ac594b156c51a1dcf2b4f38ee4f8a04cc46f348accafacd3c18629b1e4b5a4d087209bd15ad0fd41a9f572564b0b26a4dac849609fd0392bef3973d2566f075137338ab495942705add26ee2564f0c7dc7a4fc9226e4b3c56149387eabb81c97be432f962653450e9a65ac4136903e0a4b0a2d311185f0ea7e6c9b00ad277b5))))
(br 70
(pk 7 25 0x2c7d950e8aef7fd1373966b39620bc480b1966d6fe88af5d21224bb14d65d6f77897310267d6efd130776518c95bacf2d57ae69b3958a557a25d6763821586fa042e01c29c83d948373a5a299674b2b72ccba4ea18c4737a9559c345a734fb97)
(br 117
(pk 7 24 0x18e0889bf703828f1523d319885344a685518add097d984144398a1b29469b21b56329a2a7bca38a43eb329ad65a8932c050e3321feac6e83ddfbfef72b650a68517cba432262f52cb97)
(br 103
(pk 8 24 0x185d46268b0ceab10a6685ce4b12a442b283c4aee6d7a4c673ac487eb341290e54885635966e8cb8e3e6ac44aa6246f306c66d8e4e937ff0badc7a57b44c622bd614d2579cd4c3a2b2988fff537b2888df1f10a41e1829e09ccfd42e7258879d5ccfa4c32a6084a41b281f3a07ab601311ff9bff761a1eed2c8b79d4313a2c4cf518e1edb35ad1f20d94ba174521dbb0d2de68b1f97)
(br 111
(pk 8 23 0x4d9656e8c5ee18926c7016485c167fbdd2b1488daafaff9ee01b24b22386434a96262164647a2faeeb1497182995e598745288e7ceaa8d22fac5ab6395b4a8592ac86ffa4a6cbd311cca3340b335c974c34b59dac04847344ef9cec6894d926adca557355414c6c891f18e654b8e4850c8472508210592c6df448be432b6936f13e09d4e6cf7311be1b02b59118aa714b23994461b1c7a316145f5890eef1e4924b1e266fe5)
(pk 9 36 0xe71cc9422794d6ea55a454f7ffc9552ea30d24fc9efffb0ea6b3c133feada241e59439dfdf8593d18adc5b28859ca53ce8be2781a167fe7fe69ee1377e2a51eb73bf7c0ba788cac4cf8324ffc38ef47fff49429342ed0a4aecf0af06addcad26df7bc4936546fcd44acf77988be194d739cf2b05c8a4a8f9ceca8fb0f4944739dea05fbd0e2fed00d6562dc909c167f83ac7cb8bbebc1d2740260bff49152b72beda47d1e2e4971a87c60d733a2526596f8c77d36695826ea3d44e089a5972632f973398593efa808599d1c826a70586ddef307471d4b5e3d6f91f7d7ba2546336a58d54c1e57c1ab3de6fb63b6b54ade18c78981de5da5bc219aca864906b5ae6aa945b4276f8c6599d2df4862862fc53a9de332413696d92d2b0695f65478add9ec6d1a277aef9be5b3ac5063be0a757f9dfb4876201d499f02f780b1e6583da47a319b)))))))))))))),
(br 100
(br 158
(br 120
(pk 5 20 0x1e2c20f1e90dab51a3aef192104a79505736518a54352b7d)
(br 178
(pk 8 26 0x12b0c5acda9d2ffb305ee6bb8ecae21a76480ef9015264c57ca4ac8c2f0465f3affa3e43499e5de7c81c7a3b01f2c4b3a310138f46fb4a88ce3cdd6bc47a565e4f4a95ed7eb2eea15730de5e0bb50155c7677c94ce277dc7995a4f492b4eb08081d1f118c477530d597a575ebe02884c912579c9610f5b487ec2d26595ce845ce233cca9ab71c09b8ccfa4b394d89b9213937656847147c079601047533917c9edb2254384237f8f5e6fb311f320a213f0fd0c1db7867090d26b12783dbf3ad20cf395e3f6903a4c46e39c93c3b43cb2e6d6951da3e79fb3523fffe5e3eeb11bf2297e3a4c320a956ac3b7c92e567e4af3e52ad5989c71419d724e9b80af911bccd4c7c0ee7f710cdfdf85)
(br 162
(pk 2 2 0xa72195)
(br 176
(pk 7 27 0x72c718f51a56427897b0462e7a59ec6acbd8e12d5ed98969ec2eca8d5ccd2e390b6d3a728e8853c80e9a54f9570d4bef2cf910a9520d73574ee0fd2b6f90c65ff613e53a72ae790123003c957b568eae6a33c9ca55b4833e55d33f5e01fe89f5254b85ff9397afa55)
(pk 9 35 0x15330a3f779bd2b7db04c1bcc0a33183f76d54c1aae578431c81cf292ad61378dc063aca332bd2c1d15746a2982ad4de6d38e9e2a31995eda2f320f1a60511474deaec271e8c9e113f019d092174b3e5b62f57394770a2992c1e2f10aa9bccde0d3b32bc1be6cc2c75725c0dfb15cf2c29dc2bb78100b8e57cfc93ab652295473553cd830455e8c4b2bdc7f715ccc0898304ab520d2d5e828460f1a1e884e65609bfe4f1c9901611c9f81ddff41e45e83657bb1afa1960caf06aa602aefbd6c390fc429e24473f64e8c9834f518cc4b0f54c3f2f2a6aafd23b944b2189667bdc757042869831fbbd1d3e5ad8bda7ee02461e53a419d9a82ef3c5466f7bb5b2bb4c34a57237307ce08cbdaf80a6f1bcbc1eff8ddbcca7930be351bfed94c3af1c488855efc8f2c1879306dcf58bf2d7d2ab7754b8e21051a95fab1c983f73fec3ce0ececdaf4748b5f306d5b48dc463f6d841198106b8f2a1e6852a955ab016b6579ff4f51bbd3bc73c91ab9306cb1f)))))
(br 123
(br 178
(pk 8 21 0xf96de9a755d7136e541f54c962a4449e27ad16b488eb778120e27a74e51e93259752b3e5e66b2bce50e85f7146b7f7fe3e7d11e73e0cfff99b34797445531fd0811fdf4f9152622d5edf935e99ae4b965553cd77135b1721dbe04c3f42beb0713c1f3111709524390ffc68d03ce5b9b92b9dc2871453baaa9691dd5327a2f1c96215d35f78461e11cadf409278e2e4d61f0ffd62f00c7dc477d57dc428a6203812079c4d879cff67655)
(br 184
(pk 9 24 0x8d485148657d2b6f95cfb00fff8fc94a92b7ff59f235a5715e60907a3ba65aa7852be416c4d323eaff70960ae415f4c1edbf0fbfe9546a733daae6f203e779c42959f256cf2b8b7c66d6216fbed3a92b89e46695cd8112c831107dce3d3c49eef23fddac8c217d8e74c340479e727bbc0e5fb5fd173420f1e9fe8d5ff798251d4a834ef791993d6a3e405ffc7c5ab519a3a9547c250f7e88c04bc47e3535bc91a9e5093c1142ae3ee3e6cddf5d817423bad7cd767c51ad4aaf279c92f5616eb1e70bfe9b3b35f8425fc6a0f4ace412224f95452afec4fb23109cf87e8ae797db0a557c1ad446334adf40803a4537788dc70490da67fb09c844063e36c0caa4f218e8f22336c838e9d998537c14895e6db9e549e8a013475896e721570b408b7edff2bafc25caf8fdcc8fb4ddfa6d7719a54833e44643eefe0383fa4c6ba6b9be9f6d1d67d910e3ee334aa233e813931)
(br 162
(pk 4 10 0x7b31988c21790f9ff39d2efb0154df4af6b)
(br 174
(pk 8 23 0x37c1a246480b2b4ab71255d360fae63d71de7c99cb95b1ae720c07b5296aafa9540dd3ef595f22eb2111bb3079c8861bad7cfb09017fe04b5f02ae3b36be0212ef322435563a01b3c07abe2d10aeedcb0571d5c03e62a5679e7f97dc6a79914af3bb244ce053db6fd557e56e927669b20c2385dd8962588393cf3032a83de9218385d841323eafb9caf456f908f4bb96cb5376a612d5fbf8530af7d8280b090a4e480447ce7392e5ddd9b6fd2a93afa2377909e49de703cda827f4461a521219cb155df95d7768a9392e75051f721a4da49ec2e5783ed69d37)
(pk 8 21 0x15dae67b310c6a7b83e8f94de7b4b867f68a210e3b60f39d5c531fc3e9d872bbfa36e5457aec09ff2bbf77da752b0107beebe3c8450c94193cae92ae27c98e8a874eb0466fa8fa49cbaed73d78a59583ca5dbeaec7b308df24e91e87e95d1a8f1022b99b9c8e88df4075f2bb221ece3e1a3e43e5e4fb8f83eaf8f92f21c3c94ef80bfe95857eac2bd5ffa21443f3c5b0e0742e1f3e83faf94b81f3b372eaa69ca85ef234d5f221786e8d30390ed7e157cf6f3c5480ff4fb3c908af91153cb497f38e23492a917bcf7d02afac7f8083effb7c03e0f2187950047f25e563ee5714adeed2e8a6b03ec4468323fde3ff3aa611fd27caa9b)))))
(br 207
(br 184
(pk 8 23 0x1bda52b3fe3af3049e7deda10a3a3760325065d110a574ae758d2fd95e46d6979d0cafe28a5d327583f70c1b160c99eda5b56def1e2d790a4167fb6b4962d2d672230195a9d771eb280bde37c745b2f25606a185cc181de6ffb4b967797c901aeff72fc3ca50780a9cf2b749611e85ac198696c49ebb81eae07a1b96b9a82d6965cdacff4ac84c19ae545e8f9e40445ff475b42e6f617f0e3c90f6b47d5e3ef5809e4c420c664a2137bcdab4a97ef24f6b1e408f262578de745832b9fc05ef7b)
(pk 9 32 0x12b196bcae92fa8f908ff0549faff053797b961a11b733fa822297911bc86aa4af488ea564a3d2d92af61923024861c37d64ad293597810e886a189721deed2eca2312e4f457d20d6eda41a94b055cc28f4ae74571d10dd7b92bc2bc3d4c08adda97653d52236b504feaab208974eb901192ba2e6e64eed6c1f1f94ad15c9bd6ed597b5ea995cafe389592f396ebddf443870f39c3c983a59283d140fcac9d6f1e4ece3dcc7abb9737b005c81fc79b297967deb125374558a56aa95ed29b3fc7a5b08fb172d2b8bb57015828aa992b845b4dbdc12930e6105af6af0efb6b3c9bd147a95bf806914da49bf791efcbfe71cddf67249745cb306ef10a77b781d95ae3a07a3a3b1e8122bc761c5b358254904e957bab9694b828a0e3703e7401e4a54364a8696185fd5c8a21c3eb35d298ed6c5b620d495ce9b1bafc1a28405ec130781d14d3434e97effed10cf6953f8cd1485a4f92bca30f11016b31))
(pk 9 33 0xb9e5747a175e50c0fe7b6a1da55554c420b89b872df9e3a211e14fe215a652a3749e745947a82ecb7cf1f20a2f80affd661704c19e7c5db6abb5643bdcd6df2a23cb660cf9694ad8b9c0362b78de0aa9a3e95311f642ae2745f5c73e5b6d610ab4d3a99b7b594c20a3c988bba412610736e1c09531a75e149e8f92db412d5a57bc3d188dbf35988c83446954992df51ffb23e320d11f98575a8362be88cf1192d9830e21fbb796e127b83b48e743498c297dfdff6925477668b58fef97fc41b1ad2228f9e828af838432ff8c4deca4f697dbcedd30b05a4123d6d43bfc0ba13067f5ba3d039a4d38a28dd6c202fb9f7b568fa7c9fe4f79bec15822d92ab56e983259fdff43d88ff1f31e3fc2088d0edbc2044a96fbc090c85486a291d60c49c75f7ff10d55f4fa040d47656e473ac614b2eb5a3ef749699edde8ba4ffc5d9ff870143d4ad15bed631ffe8ea9d8d6f2beef23e4b29798535e98bd1d43808b8c32b5304e2f088bd242fb8b1a0a5c4ec86d2ef3bf28a9bd76610380d7b5550d4a7f18afc8e89221c55c6bb6d322fa56cab73062f0cb0a56b4623597488beaab2b4bcdce4b39c34c1bc96eff30bf5bf3a0f))))
(br 178
(br 94
(pk 9 29 0x24c7e3c8fcde1a81acac16a728824ff3646e9bf3ef5407da28f436978ad29585c0eff92b1bda3f404217db461c7b1b8e643619aa40e31ba54e3fac6f951aa5fef33f764507caf0ba55ff3ee561a8240e6f63d3fc868fb9d0eb1690393db29dd15e4fc9f7ff619f29580909fffab511b65267ef7c2b2812c5d5e7371c5e1cd665de553918ee55541727f90fee5787321da27fb667b919e644ffb548972b2cebb1cbcc1cff74ac9dd5db2e3e190ef70b83ea64acae57d190e3f7c84ada244c9e65715e57943dabc422a55c7b4790945f6dadfdb519fe091e857ffd0c3ccfc1f54c87ff049c4f70f12deede7fcc8dfde44cdc0f1ea267f06a427b2dd903ff90fdeef93bf28df2b953fe2be561cd767e2a49dd97e9f64addff5942f3e4ff141b9f23d93b65ec2bd08dd86737fda44593a191457cbb3f9feffa56b4a9c7c5707e1c8f215ba95b6446ff955872bb0df4fc3447ed2e1041f2e83f0efd93d46d5333add8a7f92951d4c711f3a46f2a42a7fe1fbee3e95b0c95fdaef589586a06a237d3f15f6495e95192b6f049fe6bca1fe18105)
(br 82
(br 113
(pk 8 24 0x1146e0fa356905c3c62a70103d6a3eca236aeb58a6c4a5a52b5b83dcb9bd18377985ce6f2739f99bfa0c51e6f6907a9c5e3f47ff21711c3356ae2d4dfbee5cff28b495ec28fa9df223c7a2353b6a114be179925e4aeff279eff17c47a2a1615a06a6e090a39bf7bbf386f32e80b59e5152a09959861e0495d2b0787c11ef9e41e4ae4e91edcbb68bcff6a83dced2951b96b0ec46fc573bea1cd21f03ef211958f26e7e463841f6e766faa6c245872cd8694a3ed23249c3c6f3722eb179cec33783ef23f43)
(br 71
(pk 7 19 0x93b1a7b5ba54e5fcf1bc786ad5170fcbcaf61653f2860b9e7d76cac2aac7efe21ca91f9dc37a7d635b5ed6c9572f3fce189393a485d4e07618f51ed517ddc3f2df5d95dfd0385d8594124307de60ba4abce605cfc0ed2a761b2b0adc5e02957c86e21988bca5cbaaad6ee73e5a34466c6ac73690745d2645226890d6e0fdfd1ee5c736ac932814aab8c307a13e43f57b1)
(pk 9 26 0x1e8de3dabb027f889d96efe9554e3fcbc3106a95444ff621ccdcbbc99f9430c5af540d58d2d6d2bd26d539218df0cb70e677ce379ecc264b4792fb565d43825e6da2f3e83b49f2959fd5c3f1fcaecff0f7e0f87e6f8fcf2f61f97cc21302c651f799f2db17dc76ad638661fc8f232a371ea6767f9e0c128be87146bcdbede577b47bd2369fcaca3b753914d99f202873c8f2db71f0c79d20f3095f2b1aaf65f6d3f2c3f40fef1b5ec3e1fcaf5bd64ff7e52b7d05e3c7ac27facc21f9276d431cd86fbad367cac41c6afe45f49ac41f2f03985dec0e7f8a9578467e0f1bf52fc9f9faa73dcdb2310cfe722fa550be8737910cff082fe1ed0ff87bf184eec45e085ee2fb79d8a90385c9ed210dbdfcf917ac4c6e182e579f84654e8c12711bfbc1fa1fb5d88ade093fadc5493cf2d5bbf6b1f8bc1efab10f988d5791f87ed7f4d65e0fa6c50a2ed2f32bc1e6f8565)))
(pk 9 26 0x11f73ffc3fdf05e130a56e9fe9b4af6b2a9dde0bc1405be17259e5dede1fad02a4bc84af2d25ec9758d5aa6c293664f2e3feca0fd9b71fd85d200fb2b4f7ffa1807056bc26c87e0e91f955b2957bbf85bada214adc42733116e7e077c9ac02d62e3762a585362d493125e182fbbd2b2bdb5970cb584c2e93f9d87e43056904d76c2a6c21b464c7f9eec6ec6f82c934ec88628e79afbc29478aef596989ef947ba555a8f49615bf6e3d6d1cd8637ddfad3693011cc1d478f4b5b486cac33b7b025159df2e27f3a3d21b68be3103a4cfc91a554ebb818ed8bb21fffc9502ef15b6a92505498c5ff5dd6e575a438090e6f813f21d3cc2f2caef4ad142bbdb67dc02a2aba560f118cd46a9be9f94f3cbdc1532afcabeca8495874623d9dbf8643df2cd936a28fce9fdbeff8fb3af60fdec08440507a77bf95274fe7638e1ab0db9b8728f71dee3203be1481dff1373a3119867dc39f7054abfe7f49a9f08ffe1bfcba1ccbc1cbfd54fc052202ab8f463a5676f9b1)))
(br 184
(br 82
(br 123
(pk 8 28 0x4ac8fd9e412f8312e38bcdce237d4a8cce711b7df58408e5cac837e5c9ac3c230bf96f903d0de7ac420c8c7c79b52fc156da8d7580fe6fae7198aed61f184091899eb52aac57e475ae5479107f5c8713e48ed897ed6031f0f7591e6f6df1ba95ac08e29511a3a9581c8bf83db0fd1cc4bdcd622b99b9c1f47c0fca88fdc7935aba567c83d2a8e6f837983e2f11beb6a3eb14f3e8f27bf7ee466224ef9abb6acfa0433db279255cacc75debb845f23c8063f96611ba565abf1f2031f738048c34a53e57357623111c4665dd7e9b4780885a9fa2ffbcd69e4dfb97b8a931028bfad4dafcae927c9fedf6d2be3fbd81d3a47c318f6d8b887e915f4dc3743144f9b522a7b9deeaf)
(br 109
(pk 8 31 0x1ae2fd86bc293e2915ca3eef2fc720e31745f412790ece29aaf2d5a4eb12fc1f11bbd5cb104bece8810615e50bb349ddeafb5db112b9669536677a78411c44fd488cc13347cff7d03b09e7597ef715ec41247dc842097d656979024288a056f1930619b17981da4a615fadce4522d53fcdff3048fed579835cfab10e74e47a3ce134bc7c795f9ac1c79951e4c44677fd1e479d6041b8ee3c626ccfed571dde938f5bd446cc3ceb7c1b6fcb347d08f3a5c23f6097bad46122097c9f6832dd831bf5695118aebf778f262778e8b7fd359839396ec23cb7dbdf409de2dfb616f95c12faaf398847ac280ed)
(br 200
(pk 8 28 0xb8dc5ea76d6ac8656fca755da8c0e0050cac713dd5d84b3112571d11b9008f5bcc37705eb321378e294eb7797e1ea94dc3437921ba6d264a379781c7797e6ff90bb96009bbedcb0bb5693be35e6f6e20c3cc18bf570bc44ec5773f2ebb929d603ced776b30882eaedf07a285a1a3b35eb9fe4b332b06176b329195841ebc296b5dc470e9790e78f6f152170103b0852acaee5f98358c7c1dd8b5b6be43cb5cf08cf5b4aec0b9c2e4f3e57772c35276adac0e5997eeffa3bd4ef2dab3d24549085c467c8be0272c22970bf3f51d37988bf22b0eb18b695df44f457ba15780d79394530fbaeedb2fc793b397079778f9796ee4e20c47ac316b8f1e6c40d4f36ab842ae8e8e23149d1f7d91168dc62af43)
(pk 9 32 0x1e8a98fa288d460f914892bde394f22f99eed99ee1ab59ac5c6133f4d6af3cf48b454819c5418ed37e0bd3683496e7ee950829bf6bc763372e73728d17091d39071f60f8a8ea4b081f59661711e6e445188cb368d430dc892e0df5e95dc388ffeeae7c8fed66b377d0bb09f2daaf9398308caf5ccc4c26b9591d3b02790428332da8a17e796d5dcaee7321a229d0ecbf7795c57354ec83c2458f8c1f98522883b693ab72f10652c7fe6c4b1b3cda4aff25f81cbe6d5780fcb159fca2b0446e7116d2d4eb78f311b12b8edcb0395fa42e18efee8aa327b682413f9b491d7b978665647d2bd634b83e12bcbecd6045ac24319a3e02d6223dca01f6f09584ecd6ac8f4bfd535b8e8f475b642c2097bbeca5db48f8babcd6463c946079cdcf91a4ec37fca3a2d9fe72f8512b5567a48bf579f943306225652b152c22fa3e1ddaa256aaeeb3d14f9496f1445c0ef77f0761f17af76d2a095e3311889b7585c04549881f0df59832bd2a72ddd359888c85e61e53))))
(br 94
(br 202
(pk 8 25 0x4b8f97e21bcbbd14defcb69253df4e6170e68f9775fbebd8732f12d1faec7ba3aa33f2bf051ede4425fea91dcae7299a92fc4bb2b9ee607c7b475e5142e44fc8bf7b0b96cf711dffa5a5622467db88731bdec0977089ce545fa48bd135c4668e9f4088ca53c4f295723c88c8805ff8e31f3f0010545227e49557e8e93d1403134df90ac51af2e92ca0fcd9b8214592b76d6f2beca0752a562f3e8977fcaf6a47a7893d151f3c81cfc03a52af9)
(pk 9 28 0x3b3e4aefa938c9ec964b7b47d132be5153b2bf27f9e52b474b5091f21191bf9416fcc53bfea3a697907cdb959f95a9bad5d62d1b8111b6876d10966eaed5b529f46eff8bcd74af73947db4b52afc9e404fc52ffcad942a679a22d8dd2572e5ad7c5b775bb6bf2234aa1857ffcf6236d2d7e4e4f20336b1037d7149dc0fb66d51e4d66442f971e3c2bf5829fe2db1691bffe16bcf98f66bffe045482479379940cac3dc5219bfbc378a6f31d35e4623c5c04f67e0ddbe548e83e0e0bc04140e8afb51a54f2d6cb1f227fc4d96217ff3f07b7d4e7ff0ad50fd774316b7b68867995cf945d2ca78a6c041d6f83db4f60e039bcf907a48a67b6d2102c155e01c0bff9fb7daa130fcfc83a9de7b6b54b63d01f3f15e3a7fd5e7febb2eec3c3fc2a67a28e677b6f16cf96ab6bbcafdb9cce2beef453f177f10c2db7589fa6c3fa53fe7fc1e48dcf6bf))
(br 122
(pk 8 25 0x8f7c834eccfe93b48a911a545b01373e48f8fb28e63e6288c1cde4c420e3fe92d770e74a5730afe47c0e123c6e0d41ed27b28b2a3e8b3a4aa3e7fe5c47fe6563f32b474bcdf0ce127a3e027f3b37f68728e933fb9e52b72e57016e20dcc9c944f6df9d26d4a96198f92a0476315a00a3e1cfdf08738e986292c76da0e23cc7bc3996a551f7d11ae22d8c4045b3a15e74739593b4a5b9d80495fe5f359)
(pk 9 29 0x2f16b488308c3e025e095ced505b29beffb4a5784c2ffda9f412b540a0b6556c9d952775f1d9b9f2c681cc293c9218da32ffb1a6e9d7b25652ad6113cf147cb40f39529cc5312e766f24f190cc7d859b09749e554268dd52554eeb889625b9232940f4b294c95b3d8291f2593df7563c847848a3f7fcbc1f2792c458fa50163e079212e398fc081f95779e851f8e62344bc7460a0e27f9014d78c9e5f4e4ffc97a15de4f113d82f22f74549b8a26d57395c37972d5b5ff16c9eb72b9ccec3257e1d88ebfe25affdcf147cf21f8145d7c2ffdc1c797661fdbb01f7c93a786e1d23bf9009e485ec8e808048944057b47c0eafd148a79f717e1e424f299ff1e5edf207495f72cc8ebc91f224777c9e14d0a5549cf68a237d9bafe309f97ca3a5a43255fc7f7b1f88bcabb3f3271ee7317ae28e8fcf6223311beb91e49ebf31))))
(br 94
(br 152
(pk 5 10 0x1ebfe02d3490b644548ae230692d1f6f00bc896bf45)
(br 196
(br 158
(pk 8 29 0xafd49ed4e2983daf15205d5e7eff81c028be56db57583f69abcf62a486ffa9c8c43361ff4b038a6cad54dabcb3518ce3ada956c8af5a72790102e5e65da5a25de79ec54d54721ccad088f42d37b1da9dde436c968f72a0735526436fc7435f1d078fe496ffc43b457cde04176a68c2d9523529e71220bbfe236c9e52a5ab9994bfdcff9deafe38052b474b313de4715183c6606a8e8965b7d3cb044b02db5ccafa116fb9ff2a45ed30d)
(br 176
(pk 8 29 0xb73f6983740ed293afc0ef593650927aaa6e87e7903945be0e92dd9aeeaadfc7336488ec225480f1e778932b0eed3a3a7fd91fddfbe8f3fc7e56569594754e7fbbcf16f9fd14b43e109fe98b8b5152bd53652408ecb54ff2d17420f8ec3bc2b4c42733669d55b040ee38a95ba54bc1693ca20eaeeca2db7f6555bf8eda68fda2bc22b5b45ede1fd6b7d2ada2f038a9598699fb6a94ff47b7d1d6cbbcf2b54e2d223d2df83f7f6507494311e0f8f5aa21a983ad2e14d0c51b14214785b39b790d2a59916aacad2ef21e9fed5a4c14a4e89fe7f02f79ccec283b688a861cbf1a415690e0433075b444ff3f7b0ff1d07f5a96073c404fc5a7323baa474c88df47cbc8f6de958bc77ff)
(pk 9 29 0xdb0b3236e64740527195761a06e088c4202577ee5a21e67a567c8b802f7aac16c90e7115206e50e2f21c48eaa1ef55199666cd9405fc94d88c88d10ac13cbeb9752aeec46d7c7325c93897298878e85b4747ec1791c5de95a28a9190a646444924e762a51aa17ba8d0ed78feb311bc443d55f60977a56f75dd8271c4875a3b6cb05afc9d94878e844c81346012304497d33cca871108de3f07a1cafb64ca7305278f7de070e7e606c571e49410205cc53fc8a86de399c9c6ebc8f69e0f654adde698e91e532576223c5d267e0e7ffa7046c741c012ad1a94bec91d00cd90b641e0e93d69155f3fe5491d3d9c9c488354f65b234e42abcd4171e4809a24f3d525a1ce6fe4e36562017b2193c7123b445438d0e21dffdb49f2a3c9c7075563d1524eeaec029fffc99cdecaa98b6176d3bc8c4a9fbd8474fda907c2845e6042232842dc57f07b93a3afe639dff4449dc7f00ad1110f6a3a070bd76144f4af8ff2a028d51d7666c8fe0e576f66bf1a0d529364690db40ddff8afa772bcfee69600b2a38ae6e39e5aa6bfe60e87f1d5a1fffc12924f7d118ed374733d9f61abf)))
(pk 9 28 0xa0a563f02ae2c16bc7bff3e48b68b66f652fcaafe4071787c860648b9d971d8d5dc376c889b04dc04761ce3e4af49ff0703e0f4acfdb25e2583f5ea5d62b602f607cafb8eef6516cbf12e1cadd928dff3c8384f4b43888c808b6bbc9cb1fc87ef92eef63cc6602a33c897aa88dccecc73411f94316cff6fb4b29b20ea71ebbc38c7c2ade405bb8891d1fa3fff010ff6805ec3f7c8b47ade3652cf32bd6fe1b87b7f178b52b6fd65135d397e17fe47fe3b1a6bc3e3d88a9cb4d79b89731a7346a05012ff5fd303d99103f1f1192dca9c0486589bb644bb8e7663993baee1a2ee1a0e362dcf013b35ddaf24aad915055536f8e32b64460eedb792fd2b1523b47c67585fef863f90e4acb5aa3b35f8a27bffbfb046e31d5581d46c114cf9235d335f27222d2fed4647b59a9c3387acd771049091fe3bdc1aaf)))
(br 162
(pk 6 17 0x23b4a7cb0c7ce17914c121f87f0fbfbf27ca77791e635619c45287df9f70e66661a3514dc8fed9a73664e1ffdbbc393f287ee2773f0f0fef23fb763c81)
(pk 9 31 0x7f570b4ec55bfacf6d6f81438bda4a95ebeffaa69d0f8f203f85ff733aa639a775fa57e43b9ba4996c39eac49dffbf0e69e1da3c9d366610577ec1b55ff218050129bf8fe7e4aecf03d39bca79ab3fbd9135695bfe3b47446b516c11398fcae78cbdd1fc25bcaa9397f771ec7fcf3afad0163a02eac1ea98ca564fd923e3cb1c3409dce2fe63abb7fc3ef3aa88e88c553b3e388e8d1a37d83d2b7793c64833566ac131d194ad941fee43a13e5fc763dc14a332ef4ac832b90e0feac76c18f955496d31d96c1fe152b5629a562d83cf9259ec76322924e60e74570fc130e8d4535c48377a5244fc9f2d9c1088643e1a617e53a198e9f2c10ca0c0f9c429bd84b9f85bfb08322aef21912edbf4aa1542706966aaa4e3f0261d2b0228cf66027e4c9f21c5838fb91832bbcdf6437b8b65a3fe99f2a99063321d3c14d1a741a0a496e3824537fdb2b7327987d8222efe703f38444cb056eda47a4372837fd7771cc15777847646898371d8e3072b2fc0457d3a76010be3a432d1e7bcad8a3cbb775ee5f8a472d58416c8ecf177a56e38e89154db60f7993b93cbf46a331ccaeaa9c4306e48ea97f2d916cbf0ec895223a64736d9e42912e39231fc3)))))),
(br 100
(br 184
(br 123
(pk 9 25 0x54d5fec8473d7a156973e462c6f7056146628d6f8298fef9ca02ffc29f38dc8fce8d2e275f80a2e7e45ee5b6c6e9d213e51f7c185e8dd699cf8536fc27fba3020a13664a7fff43fe8f25caeca0a7923bf067446628d017ec05fa7df3fd98fe0bf3b29ede0cf76fbeda6ddd69702e79cec62989cd3097d475e62272332339d1d09c2f913cfec4a12ed6bd04cfc84bdf051ff69cf8202e939fa8057fcafb01451a467fdb447cb699c702be41cff76df9ce658c77fe0c057518a25f66157c1b96d3608bda5c133cbefe9be2f3e525a6237c1bef6e8d12838a9a117a249e21105ee956d9e0d8c276be234757ad2e336b0acacdb475e66b79cac84447fc64ad8217dff050b979ff2994a05071c19fd83ce69ed39d8fecca2f312566eb47928dfca5f7490a824858ce75ea532b2791f8e94a792d3739c234ff95b19e74c95eb256f74cf4969b5cd252f74d39216db1873e3adf34e564756ab9a68fbe473de88cc43fdc9e7ee1)
(br 119
(pk 8 26 0x13bf43b9a421387784f26cfe941fc9d7ee4b6d1f256d6798e9f4976d3a9d50b0a562e1d9af6a649fffe449104735964756af49a7bfd11a8dbe7d9c788ee1db36ffe321cfd9484d1044ba75842aa36ffd1dbcd1f114253bc8f8323659b84b8cb26ffcd9bcc42934cb44ed8ccf2d71d3f96b694ca084622a39a620edf6c122b5635776df3bf60d364df2c5b1e64a7cae7fb6834627f5df9c12e0a2f8e795f16d85368241e7257a68f3fef71469fdb52be59ee82ee749bc27bcfa3a6d61758e7e5b52329d47b0918469cd6a316ea40a10bce478f253da6a74bc4a6b08918a98d739857f88c2aad8d4ad614753ea733c63c1846316317f0846273084a3c5308c5c70b8fedb47f6598f58f3e7793eccfe15189e58d423cfd7b)
(pk 9 30 0x1e6a314a05e9e19295f9ce7094fea3657924b5da3e146a11e40e2a35bcea7271e669e615fa26bce14c2aec5f1188514fa85066bcf339cfbefb449874c1f0a8d53fa299e64bad429cd9356b1bfe2db7cb8be9b9f97c936fa02e13a34a75ca699e453634a8f3d54bce0de954b80aa30570ac642faa53e44b8b5b68fcd7d946536fa55fc7f0ade98d276a5d5ce89068afa65892e494a642374aadf214c102843f4f95e8f9ffc9429e32b80fcce54f0ac1fb827fbde83bf71e79da672094d7c1b538485f4fa89048a889898c072b9f25a7dff85bff053ff8d7a7ff7691b8539d1185c64bc23658325779d4d466cd3a52e60ca9ea4c212ea0cf52f08c480aa52ba2453659e4ff0b129879a9cd6fb5a570bf9ff3fa8c8535e8fbcd1232fb10ab45715d6996d6c2e30df2c7412e4979d1d1994ce7c23e5fdac69793a5446bd73b5c49864812897bcd26e145070bf461e73c8249bee2a32c9dacd4c777c7dd046e1744a10dd34c8fe25d345715048c8ecfb0a60b9451a6d9185ba911b5e1533614c3cf8e5619bec32d4b9df6172fcf60b189fd5da4eb412df31a14d03941fa8fbcccb44ed)))
(br 196
(br 123
(br 152
(pk 6 22 0x27dfcaac95dd6a9b519e4d32ab256f8513bd297e07754e8a5d122a3fad198c2e44b868bdaa834b63763b31562dabb6dfa2466938153e95391d9d1873b70e449382036952a15c3)
(br 111
(pk 6 25 0x2fdd9add6adf3fc1a7ca3c5b0ab07cf1d192958e48cfed2333ca5221766852b9e0d110a8beb5256edf3fd1e9589d3e091ff19eed69382bafb1a560d31cd35a4c774c7cb4f0c29fd)
(br 161
(pk 6 12 0x978746bd3cb4ce4877fc7229b0c1e680ea3aa8541704bfe1cf7287427fcfb38f3ba014270789402c7824d7e59d)
(pk 9 26 0x4bfe7b19f1c2925b5f114753e7fb1adc9fd301c537d9e51e2751e2caea12bcc1c77478b932cac4907110561c7745e7fffab296c69f4ad1e29aa6a31cb7f28344495e9b774ffbdbdc148c7f085d93effbcdbe096be7faa68f4ad952906ab9ef705db01ca301d2c2e95a82db4982adcff69ba80b9413e330ded5919fd8ca0e65ed329ca121c531790e0e79395a155d2d7c4466f61e20b94134f853177501445977d8cc76e733a1124150e6151d635b82642fe7fa7c789ffa6cb2612d0ed24d8204b1d5bb6b4cd323a0ec682ad0bda72b01ce5c701e3afb1ee7c732b6ee8a34f23363237442301e8cbd37fff0e52ad6d4ac84e7934d317ab74b6a945b3fd253e237f049ed7e395b92b7b9e48d462fce97a79e9b2f5fdd9ac4bdb9995482110d71cd126ca8c1f3c1cca07db0364e72f0d6a79e5b17a871983b2be4f75e81429a589e4b870a6f29592a4b055ddda308b0c961a03a8d2b3c93c2e4d917c89c2f93a4a41d54b6cbc9767f72653d85d857fd0f3e4d2690b8ee53a5fa8d62959d9e98e5552777d9a2442b29e5416be2993c85346679d18342497))))
(br 119
(pk 8 26 0x274a9b6d128f616a442b58556a7c8b67f1797ce888ca0a25c92dad5502becc5b14f0929475f66799d0ee1cfe3fa25226587633c64ddb224c7b7cb926be221125d27259cb96a526b2d0e0536fc64ff479e279fa7fff84bffaa6745127f6fb4cfff56bfb3fed4ed05ed35b814aa4d3ea2997de7ad1344d237ec902a82d67ffed7a392202e3015e0d2a0bcc19de3402ffd3a1280ab45afe1ba63e71277993ba7a912ed7b08850ab8eda478283bd4ed9a9c602e3c17fb22274bdb569a96589d79307cf86637398314c76b716da62f4f3c3c2b5b2dcce23d96fb7dda6309076e70a9ca4f983bc36319b59fe9d7d2dd33fbc9ff4fc38d7a6720b6d61a1dff34d2676f90edce7f884850a8a6871feff843e70be96b9d717d8f9ff9ca6cc19cf7b)
(br 111
(pk 8 28 0x8901ca6fe4f4aa7c76d33c4129ba08444a697361cdbf726ebea0936aa08def4a1a296c4b610cd111fcffcd194f8ee1d2a7d0d5a8765b11de8bd877c8445bbfa4c494ab10d1ff4c9395283272140b61e9412331dd9a2292d48bf7f08a8e3a3b2f6d52769d4c05325ff598d0977c8ec6ec5b495a8a0916ac5329749c428461ab9ad45b4ab5e98134f8a6aa8b652829f336fb86045e70f9c39874fba8ec122d813a607068cc5b5311b5221c5306b911e72f51e64e77921c129675d602defa67fad4d324d32db9cd307c326fd7b0f68f1db1cb5ceb569e31fce472c695e991abfe329f11a560987046e9c4879924419d31d93fabc335e724edb8d5cd4483fd0470f9c094b15)
(br 147
(pk 7 22 0xb15ac6c2a3dac5ed3635949d15183924eef823879a2e9ad7d4111a8f5545b635cb49656b1f22baf2250ec2baffa69ac51ed4a9dcb752c508c876b466d658c749b95c8b7698fecfa21d8df717a4cc1a7db66b59afc7ff2a63a9dc3b5855f67fda9390ab5ad6145b3e49f2f0b7b425f1b297c60f9cbf)
(pk 9 28 0x9530e69917cfed2b76551b6dace4121cf871177ee72cffb0632e9412052486392efb32b62dd8839c7d3876b1cb10fbe170c071a68e839cbe8378e3ddba3c65d19e52921e670e694f90a78660c877b1724878360c1cbca343f3b2f512c5f213ebdad536b705e3c07d20b3fb6e24498711b9d46c32dc2464f22f153fe4d92bf1f5ce22726973efb2873e3d7a32e9c94c7432e1cc88ca31979eadb9d6d1f45dff474eba4eacb3ddec15e717c89a33c421eb86753d8cbcb6db5fec65e8b13ff361c5e26c38a8ecdfc767c5cf5d522701c1c844e1719b96d317adc938f6a42bbba3b35ec4b59530a8a62f698170c7fcff0fa42f564fe3301e1d549d453321d9de8841652ca03f390ee40978776643b604bd4c1dadf6744fe89439cb2c74e713b8627276c5ff22edec0ef3ce77f0abc88e8cd87176ca2f6d1973e30549ac372d6a68b4e4d6282ed8c5dd8372d3380fce9b178f3b4165f9dad)))))
(br 178
(pk 9 27 0x59b558749ae20d3c4b4aee547f938b4fc43bfbe495119e3416511ac3fd36e3e613c446f3330250895a7fec487aa535af3c48d6d85295259f3a3447df244aa8c5f4f123e7e9e11bc912649389f7a1844b7b82a4fb69a54dbdfdd4aaa78dcf37c1a251a93c8e1c72847ce313c93ed913e0d7af31bd189e95e5007a33f05a9c7bbe709bc870c7c9419a64744ff3c51279fba8cf73c6522aae5084276a9b7b7747f3e67c07ca7e5ff1dcafe843f56edf63755e8ca567d2f11cef1cd7b527c8dda4f6ffb7cfe439903935c7ea7dbd2a687224381cfc9a9511049c181dd5e4790c83e1809871fc7c61ea53ab47f47c1211bcd1895bebc5a9752f68f2eb184a37d5bbf847e0dd4096da52724b5ba572402dc7469a35e25abd3f1d9bc7211b89bfff1fb296f3a36ee7a4b5124afa9b8de3cc8bab8e95449cb9f872d5ebd82311198c64e0951af53c77fee375cf0ceac34acc8b49ea3068dcf11d967b4e823179e7)
(br 202
(pk 9 30 0x12c9d4f3f3c4847cef9965193c6643ee5a95ae2308cd7765330b4bc4d28554dfd026e644d76b89e25a65a3a8f88b918349e823e76cfa46650a6e429fbb5ea0a564b5b90a3e5b344942f2137bf494ddc8855f54cf6c3fa8e88db5ff32cfb7c885799e444b546db47dbc613ca2535ff720747d86da959697e3351aa622659913d46d5a6847965447dbbadaf831469e334215082ad191d224749ecb10ef9262999825e6b99eff4652b5c4973fe4acfb43374745e2b9ae27dc2072d47c3f573c643f7911bcccb6dde821333eba28f8495f03b29f232ffaaa658f3e61044442813b4b447a9060ca6e5bca4abb49db6f771cde3969223af6b6a09bcc1e1a5412d3294f6e5b936d73890097362db11aeebd9584b26c2a88cf161f9b05ad9cbdd2ad3a534e567e18ef6113fb8f38426f57678a6b288db68f8896b91bfdcf29531)
(pk 9 34 0xfe9a7b1d9e26bfdc42b4ba52896beaa91246fb21c47f8efed7de85ae582c190e444750e7e60ce37495cd6df8dd12126d94c0ec7f5576cc188ba92ed7a25361c536519a104d2fb925c7b60df68f750aa4daa8cc44536f1c935b6e5a4e12ec1951a74425e3571dd2b7d9b7551149b4ba261c5319fa14230cd0e8d78e4f4adaf4b1bd2b7d90d0425cf664237903fbd04a25af25c537dba81dc77504f29ad3269965a8c7f35e43a56dbf1dea669d5d1111e4c865ec9bb4d319658df7a085d992300e52ffcf6c2f4288da6298cc96fe8f21d69f8f9cbac7f2681066d284bcac2a8e5837db6fd2714d12766091925741634fb048a6970e474cc8f9128233a93ca8f560fe1c7b6f47b29a95a398f8954975ea17d84bebc60fdc229ebb807db0be3d125a76660c7b3b1bd5495dccf2a0a8fcc1fef75a5623197d84644766b116f35a5bcc5a3f9a6d92e744d7849b2660cdbd590e30972d2126b79d1519e5af8a6fb6a573651179af70cb7504667225b6c126f47dfcdb60c29a78c8670cd7cc1fb98cc18c8cdcb2d09e560fc974af4f9c7bb5e87bd31)))))
(br 94
(br 178
(pk 9 30 0xd9872d588cbdd4137cf94aa32f347ea546db42555a67e397d506561fbfeb12d5d0ff58d773c6bd08f0cc6958fc88feffb52948c90fd63e0bbfeea3de56eadf518cb7875aed7a9f3fa1366477369bc244d09d6cae1c0979bdd8f542d23bad4de0987068cec9a70cff858dac3069694682de4e3838872d03944ba72c6fe7e1d61dc739420d5ebdc7e8f824f29e1a9aedb40a512cc20c3a567fcfc66890fe5207195182cf3f4351bc27bc86f2b6410d546f703f398c6fd492b2344845c8b64cfc9f90ed2d48e782c1abddecf7636a51f1dffdaa0fd69bf646c9f9cc1cfdd7a84a72111e19e439ebed48c8bcb33b4d4488528a9d8c8f92720d3fd3e8f8250e3f9f8238d3e9764627dbcd4cd539d11f9fe566a4e51f588b4e63ffcf2e0de57f497695a1cb36fa7d5da25c76df3876db1f8241de21ac142ec622e7449715195885c1a542339e4989443a96d5193f4ed905c2cf6073ce5)
(br 190
(br 98
(pk 8 25 0x16ede9614273b349db247424f275659b29b2b365482752d57cff26b65e26ca3ebba47e245b30bf916e36522516fb9fe0e23ba74cd9df36b4bfe072d2bb1a684cb5bf5b8877da53e096d8cb6f3830383bc390fcce637882c5aff16bcb2bd8139ff93076301ed463075a49abe47edc5bbee3e8e8b6576303d5636838496ab9fe457d63ee3ebf16ae8bbb9457d8d28815967c7b4fe99a72b17eb5d93f)
(br 90
(pk 8 23 0x256f77e51e0516ea9aa449f55bc382cff0dc232323fce33968b1a1b86a59c9df522cef1e670de2447c170c6a41748bbd9c7331abc9846376a923c6e5d631e3ff049ca7f55bc7fe69a7256b2b9f8b55f1475d95f3c58da4789fa57b2379e52b7513ede379d877268fffc2dc66e7fc7ec7ac49ad57097a33ecaed23f6db1aee8fec82cff26a8cc92b57e3a11bfe0b3ec1a9f9d2dadeeab74adf27e43b9596c1f6f94acfeaa5d47c4586c68ed1296945a6a75dc1657ca37e3c7e47ad6507)
(br 78
(pk 6 23 0x18631825b64279da233fc7e1fe9b6dd5ed0e4b3947d62d90544d9479279feead96fa8ce50f261ed961673d38d337498ffda3f4fcac93071a67ebf22f708c75f9)
(br 89
(pk 5 13 0x30c8b9d8d7a95bdc0e5f82303abb64763751cd5a8c6f6f9475f9)
(br 82
(pk 7 23 0x31c991eb3b1c7b7cd5c161bc43749f544aaca7dbda4df3f3fdb47c8c8af0ef714d6ed5564353558cb53e7c95e3a4d6371caed6233fc1ada9f634c7a6562bb557e69a5065b47e7326d223070dd8c1295f386a596793fe697e07097c6bcc7ff9)
(pk 9 23 0x757fd0e658971d58c149e1cffe4392e3dfb98d0ef924aa227ec86a12e12f5d9f87c9f8ab2331bad382cff035035ffcac3f070b4876fb390fac7e3e41c64ae3987e6fc316eabc4b70b799e563229b641227bcb0a029d18f1b82aabe658b43b8774669c663fc887ff88cfcff9a5bdf27f87e327c83c7428cfc8ead6d6a5d7fe745aad91e7582ab73cdcf12e0a08f73f8e57c23690464e676bf59cbe7701705bc11fdcac959ff05722852ab73938077d4815b6fb3944c53ffb653c0ee8771c0a7247e92fd5db64daaf8e6566f04115f875a379904e64b7b08d41c671ccc12ae21636f1f81cbf30dfbb73a3ef14ac1273b91cc392c9bf3951bfa2d78eece32f58f23ca8c29fdf99c81d0e2ddf318498db27b3f15d3f2b6b0d479b0ebbea2bb58af5d9ca564770493bc9c3f12cf29586a9e2ce84f205392bb3f0fc1c07e712daae75a95b5489608d2cafab8cd270175ace324f3947c131d22029556f194ad263c5edf2c7))))))
(br 196
(br 155
(pk 8 18 0xd671ced820721d3c7e66977c874f24ea9d4141612e6b7a56c627b06c40701e4cfffe4ad5f3fd95a64b930bf19a574d7556abfe0d31fb9a93a2d6c60e7d8658326d5c330f7c95e53fe7e0ab4b4d9cec92ed2b5e374f2d622d34f5a1c789568b77d249bae53e49f4c126daeb2bf91281595415a8c846562f3fc95859a463d2b78de233c5a6156761125cacdb4f04c0f24ea37a598d6ea9940efe6561ef9be9a657f2dd917)
(br 199
(pk 7 25 0x39b97fccbbd1774fd0ed32fda93fcd5180b7b43abe119fe491f623dec8bc3faa8bfca1feb7d630f37917996de4feca5d8269365118f7bec7867d23ffec72b319cf38e69c634d96c1c6cd86ddd3fa8cf3599ee858cbd79038ffac5fe987fd7bec42b52212227b52879a27015c851bd39e71871ee73faddadc755261b4daf9cb5aaa877b8bdbe7f9dad)
(pk 9 28 0x1f5a9015bdb632099a89199744289bafc67cbcd5571c42090d27a5671e1c6fd936fcbc877f2aa43bf88eb11edecb36d2be73fed916284ec9ad957da63aa1696bedf7f1ef2bdb0686453e7113ae189a852b699ec1a22e78f11e5ffba4b6fcfec2b6718c28ef7d960bb7d2614cd3874fbd8ae7a8ffe4396a8f64fc9232cffc795f7b6d0e5860d5eaaad67cb8eef6a33ef69f87eb487e716d887ee7d91a70f2b07762f8cc62d72db23eaa3b0c60ab4f6939f2179a39d31cf382e5faefb884727e4dff88b9ccb4f68d765b8c2c79a632df647b1e144644e8504986653672fa118721dfdec87ea1962e5e02a8b788f44a791188a1deca239ea33f0fd3c0b47b7c8fea61e98ecc65fee630bd3ebd2e9ffd6564ae9c3fe9826df0584e3993538e78bc9e5fac4d93b4aca3b408de9a7b6333971d550cefbd97b864f28a8d0e5ff381dd3633636a4bf5aa3c1a32a3072d8ac88c2fe67171fe8c136aa4d128e7a9d6a1f87f2b5fb0c5f9cca37c9ee162567fbe0e60a09c131da9cfe87e80a3fad5110beed169be7fb22d2ff9cc62f28beb0f525183e5)))
(pk 9 27 0xb39bedade2140e29a2495c95887be74f2ce64b175fa24b79ccfa7e10b78fd252bc672e4f497fd1f1dac40e3f634bc6f3fb2c5a79bdcf75a2149ea7def9f7a5bc9e5fac44239ef62337cfb7b3f11e9a7e0dfc83f0d45e4f118df85ff8de63fcb6bfe8f49a73febb30a27c1ade89a57b63e77d621ef4dbf7723c265f8f7f919695858e781b4e3eb7ed12bd33718df5eda7361bf9c93aa3765fac49ec676190162edf6f2f0468c1cb67e65625de639dcc762216fb8b80272b6adcd4e8d56d9c29a782c39fb4b99b92b0d05c47be2d9a4ac12b7d1ab68249ea347ea4f34269f38d79ffd1774ff60d891f243f1182d35bef614d462f7c9f96d178a60f941d8fefb95ad52a7d94ff75178b77db7e5194c6e28ff22e1cf924ad446f96ebcc86d827f931ea4645e9f959530b5bb6fdd524958bb7d4665a3ef71be989b2b6a53ca36f934c8385b2b059964b5b834f2d481dbeff94625daa73349dac43f4f0ed2b370dccf98ffcd1b7345f8c12659efd5a5c177f3c9a5ff39e69df0a6fb71d1f6349bf71dad51ef32d10a95aa64dff92cf3793719695eb137dff25dd828980a6adcc257e4d34a1adf1d))))
(br 178
(br 82
(br 104
(pk 8 34 0xc27939975dfabb49d4e28d54d0e4dffba27eac4f7379e7a91244fdb99d42437d261ca8f847b67d43dbb30838f3c773e0f19d568149a99a7310adb4aa4d6b6155af233fbbf958d2372ccd57b03885119fcec7d3b237cc9a871c9ccb51f1ff5eb5633f16672076577e256769bf541e390e424d1cfd5bba08258d2b79eac3b277a413e0cc42363c754a82920b566ac737dc686fc6b54156b3643985c9f5bd1f2d4ad8cc9c77563039e5731901cc70c327f14b8cb7dbc959bf5e11bc8656ed4e2f5d6a93b944aceefd0ed0fd51f23cf20e7d3c974410258cfd461fe1eb)
(br 108
(pk 8 28 0x84570d462327f6b0488b6d864af48b7181cff3c95d889f85768941d7b90dd8dbc0b1fe56b3c8413539440a071fdad862f3f0ec0ab43bfad57883470a5ad6321f91d769588b5e7b5d2563b0532ef9c5a2b611abcad464adf24ade4a20b03e51bef67f188bbcb986440a9d04d94f35a61c9433d4225d3f177193eb3dd525958e72bb977f753a993df54b4131da753f0e72ec32bbe9fc0b4e3cbddce87d235b1ae9bf505b49fc0a3f6ac7f228f3c817868f9c8c90facbac63125db0d123f21fa2bcac933ddfc1c57dd6747f49a740aeb4e3d8eda587ce4d05cf93e0705e521cde4e1)
(br 102
(pk 7 19 0x1aa235d255d1a235d95bcc65f489b971c4423ce52e2ec9c93393a916db19e45dd25afe739df9fd87972b3f47bf2faadf6d1e5870ab51fe4c2364e6fcf9d9eefa792d6f8fde695b1b2824efdff564e9e535a648652b2571edaca056153edf0efe90fd47fac179e53b37e7b391cd417a1446bea48237ee66ed366cfa1d91c3)
(pk 9 27 0x1e7976db8e59a0bb7d9b7c6f5a958f7b54e1efac39fe34e308cc5627b518cb0d0e1e71b4ad05f9584c379ed8609d679c6ffa438c84e6f11825293dc5f2bea1eef2313e53632c7a97386a43eace8ea858f0a3d8882632c36dab20b3fc7fe39f30a0e3d9d4f6291e4896b621f7ecd775414c39632b1ec296f2c4f6895ab445d6ae30898d5e4cb10598dc622e73ddb90e2351a3f375f1efcdc75765d198e5f5e8fbe9cfb9ee879bf1ec88fb37be726bd113ba1e4e49cc9272b1e31231b41197b8f24693b8e9b86479ed87ac4ae4d8d6b37e3126ae0e7b846074388435fa632708f3eafa7cb58ecc2ea4b7789e416326f3dd1f449276fb5f0ee82d5c39ee462ebc8b33e5ab49cba79db0eed4acbe88cfcdbd784891095c6412babd910cb0ac38cea7919556b11da252715c8add8dad68c7869c7bda24fdc66225d3e422a0abb5b183935ad269f4924f0a3f59edab5959267bd0444d38cba7c87facb79f1f3f4d34eb51ef69d41c14875ddb4f6073e4c43dbec39255d6ada6f518c9e52b44f3bf94e95aab59eda79058be074fe5))))
(br 88
(pk 9 25 0x359d2d16a5632c37fc46bd7dfc96fe4646622d595d254e429f7fdf5e218bec7a3e0b16bfcea0e7dda3f00d61c7e7903f54a96fab2bb9d1153a6c68ed193c764eb2601fe8e3fd2efb8ccf2199f987958ca3e7bbede8e4fa769e5e8e7eeac7de3bc4e397624d911af654fa3f1990e84e3de824fa64f2f6448fc897adb311e70e6f9ec960b53b6be9f61eee091e41cebb249cc984ec878930cac9f6ccd80ab493a7f38f6db2bbf34fb51a0388fdd94e3a11990e437a36e6ca90f460241cc88984120721def9caed3cf2ae017280af16a464a23835b8dfc34b93f908fd95f6e6a3193dc7ea9a1ee24ad46ffaa661e7116a4a24232ba53a56f2398989a0ab4ca9590b1adcd335ceefc96dbddd1efe71f21dff4adf92f1fc720bbe6a5ce47a7f08ca3e3f2d3f2730fd449986745e8f08ff32b3bfb747ce732617f26bd848d15ba752771d0eb89744adca593e87d23de15be766e189c995fc39838bc7ff72f57464fccacc244231f21dee34c3bdb1a3c0e0b3c594ecfc8e786f9)
(pk 9 28 0xbd2b30e4e17fbb7c5f3b0ed75ab1fff744b188b4bbf3c5be70639e9f2bf25b40a3f05e2e9b6d8f3fc8f8fdf4ae4f6fec8f795e5739ee3697bab5e953f633c97476a73d9fe320e498be05655a4b08b9d2b2d7bdb83f9abd49df53e312dcba077b95c9386bce25a4e44d29a78c7cf32ba8c243fefd2edce2ddb54e1df43f236f974621ffb889fea7aec2f6253c5b6fa7c91de1c7b7834bb891ee7f94a24d948b3752e8c5f44508124df718bc8797bab996f4f9c62d323cfde5639c967e5d63344f213945a9211939d2bea6163e2e11df1a25b9eeada5dd6f90ef69f04a485c5a09d947dbc615ff118f727ea7f82637e3059120e79176567b81a8ae85b70e9f3fc42de7d95b18c44678cd25794edfc2cf6b1d9779749d8dbefe1de147bfa1496a7fc9397d516fcb8ed8dbe7cb0a7f8be3fda8e7853f662d73cac2f8c4f90b82925a473cafb567f8e614c9a262560b94870770e2324eb2ecd59ed2228f8b51f5ea26ca95fb9ee62e71cd87d51e75348edec0989191cf029459473478384f7f6fb4adcdee7618ee9c8fcfe1)))
(br 184
(br 88
(br 147
(pk 9 26 0x7efe37753c95c730552d5afd6a9668454422534916cf916b4f18f77f2f0886b68a264c1814d4927f72949ed5f9a494ba5d713f8cc657a1a9e673d1497fc6fb679799447ebd198cd9c9b8cf9fc865f7475fffc835677db52571d97e4616a7b05ee0de73dc7a2d6daf10a9506b28b4e7a95dd71279ab335e94465ce23112b9f23bdf3298d36cab8ad11a9c76922b9937df206fe42988d1334db4d11b2d9ccabf06eeaa77d9827dc2096a35798c88a10a6231d9d005fb069832be06e52e7e639e0e7b99d2fc9a76857ae7fa3ddfc9b02dfd3c51d7a749f372964a73e084f9ac6e77ba852f6d5af89b370d26cab0dcb66bf2450a4af51b9e6ea9e27ad3f8ab60c6536dfc33c60d0cc8c9ef731aaef3d254dafdf4c18ddcfa67b96b524df38b6b7465292cd25a6657f75050b5a6ea148857d39b9a4a269a9ffc93efcbe4c6b29fdefbe608a57f7d6bca25a9b77fa60d3902b7c5b4f8ddce7cbf367e1)
(br 123
(pk 8 21 0xfb11b2af4fb0f9fb5e8281cd5cd8cd1d10a1a4acd3ed9ed1a6bfcf297ab4f35a9f67591cf14681c532dd3fca7c02bec465a073e5a37f25e7d390384ebd2d19a3a23c09dad294ba79799cc2fbff995a6bf32912d55c420df4d774ace14cb3e2f32afcfb314df6576bebd188bcbf2f85f3eca64429ed0141c4f21ff83bb1b97c1379851b1d2ef2a23742fef9ec0eb5fc7bffc377b16da669e14e8f2620de7)
(pk 9 28 0xed3222f4d2cc1aca2798af56702dec7d99ec769243a63157693ebc79c144fd6dbfe570c5fdc7226f4574f39db6598895c657a4f44edf913e617e4462c1278ff7aca1dc4d1f0c4e679ea862841a054d298ae46068c53ae77c829dabcc9e9a3b11bab06698c5679832b9eb758d119fe7f799f9119fcf76a896aef9f663f94c6352e6f9cc6e0557669cd71ce850a7e693ebd128faa62327d1e13185330de888ccb34a45a424ee28d19698a78c1af25eeabcdce6588e543134f1fd9f95e887fe9d0bc6e7f81abf81360d947ffc9820e2bb733bf8af35255dd7eb45723085abd49bf905034df5716deb9c6effc78298290be47b397fd7ae71e6740ff45ccc190ac2a26b3b5e6d919c80d39f98fb30d1cfe8c2b061fec6febf071fcc4077c80711a6c1a60e8c9e9f6a9e7290e7f4b5573e6f47fdfe3e189f25adf7d59ed306b55ff3f81f9f0fb8fb31953bdf08c6a8aa6929841cf33995332c1297f204cbcc2c18fcdbce94c32f3df1e7849a0e3ffe4246ffe4149a32fb2bad01bd5961455d35be14c25f62332e242314df6d7e33fe658c9e4534eb19ff0ffb69d193660d3caced58e609f3c26f1d)))
(br 123
(pk 8 23 0x722108d09fb04c73d3bf4467d071464784533e851a536d4a4f74239d79b441798cc29fdaee1795946c3ce7988ee1377d9ce53519b6ee1bbdba81c88a7594aa954144ae71159ebb8b9d677c29bdba9f7b4b9b0a68ba8c4afbf7385c627bb503bf94a9f3dba967bf987eafc23ac6fc7a255ba545f614e87c1bfe17d27a3c1ad69b2b30984267b4ea55aca6b5751cf038bdf23cd1e33958e6a0bedbba794d6b6f9082f8d46298f3ce3103ad11ddb504775be65b68bc5050b7745ff4faf62d0732ce8bfea61e71cf57)
(br 147
(pk 9 25 0xec7f613b9afb5f85f5102877be0951e322fd6925bc1aa724cf809b7ca9ce8350a425e7c8ea4f50bf1f37f2b5399cde5e611726b7d4e298e64f7b96beae60d17a76cf0a651db6977f1cf09c0a2fce69f1fdf9ea8f0bf14427840a39ebe225fc39eb51ede2fd6e0d306ca89ba8151e9f1ce545a052f1fe9c7e45f891cc537badd3062da7cec658e8b889c29a5bbe4d1363a6f12e30673d491ef7233dca6227b82cee90bcb768b43073a9553969fdbc0a32c2dbce3cc0d5848845e6b206b29752359a4dfab53ce7cbf196bc9a8429be0fdc3c887ea3a731177e93868e884712157ef670ff37e2e24b6711bdc9e9b7d0b979676bd1252facdc939ce23db052f85291cca6e38a352a9a617904917d8b99fc6e8f6589d49a9322b853790bf5232b388d6ad1aaa611b342ed2e4a9cd686f9dda3cfe422233cbe0d737d824d6763fbe5c738f3423db4d8857e75e1788c2e7f7e4f211cd19fbe3)
(br 119
(pk 9 26 0x275ec6e317d135e446d2e93c749d92e3829ace8ebc8c7bf47cdb3fa688d1df72b27b0288dee9f7d60c317d4d14d083bfa53fbd761b39ad2228fb6cd33e753b4a4ea5305944ff2d6d73a74f65f0d98a68546e887ecf6236da3b1273839f8df7694eed9c888c919e485d49575299d6cf528143bb5abfbe9369c52c79297b91be9ef4e6e1e5094546d2ef37386f1d08fdf544ffbb55cefa5f08daaa73e5677d4d18a52a32189c235a6cf27b06a68154a6e564f6e676354a766dadff289405e1754df1186fcf1e7f91e23ea3db55ce6af528a6cff2f837232f35416e71ab8eba919fe2e3fa9c5f1794c47f3ed0a632179d65817918a65afbdb0ecb4126590d05af9f62e4fbf8db39f6716bec89b6f832171dd6712e6e3ece7be4189cc5371dd4159c4654a09987767dad616d479f257a308c51a29a3d1d9d1833ecfecc8ffd6697d91da76d0c63d84da5ef21dbeccb6971917cc1a24b55d9fdee938f2ae1b9191f46188ded4a395e729c8f5a7b3fcc25afe65eae3)
(pk 9 32 0x1fd6708e36f9291b8edbef29f512093d4645cf11a9d5da579c6bde71a3e3ca171f0885053795987673ab9cc5e0cbc86879371e41fe8bf2b80e12d6226be8d8cfe4f7c19f5af5764ee4259834cb6d1f1468a6239a538679c1a39ee38bedf690388df226993ffd83a3affa09bec0edb14c7fc6b7603acc7be3b8bdf0694b498a24cb0240908c345761bf70b523ca2546b52a2f01d293cb061b807fb84e51f7d969fd539a6972ddb15c7306b0594f25fbf2eaf834ea262f03873b71fe546e5305335334fbf67fea17dfeb3935f678493a24414aa118802ede11cf478f67fdf1fe9d254e81c6925cec5ef928d9653846a3571cf7e45e374ae3f703b2cc2ca606efea996787cd46ebeccf228d08d393efb3656fbf2928bc12acf538dedc8f934dccbec0bf9b6d9614daa65b6e74f36f97c5f8cad52af30701be6b47f2dc71d)))))
(br 147
(pk 8 35 0x46366e393d6790944b53ec706b281463e14989e14dd4a27659a247ec63969288cc9659b57349af29359e052becadf7f168ec4e614fda8e713ab673995ea6966b74559e2c33a4ee776082c6eca42513a86ae5cbaa6cf6ee80b5713814f2da5a11997084eeccfe2d35334f28993c4fbd6dbecb339935ab0639f0926a2fb3fdbea755659ad4294795c307856a8f693b3f84845bbafb6bdc753b6db4ae3b1cf38e5ced2fb1d9b93cc36a8f1cf4c2d7f0ec6e9f04b058d9d09cbc720549825716d93deea72f79d8214b6a6be47f18e43bf8fea2df16c9a5eda7659e4c0a0d0ec243bb5d90e3cd0aa299a2767daa96097bab1fe7c6379221b848b6b8b5e3995c9ebf)
(br 123
(pk 8 22 0x399e11777fef77f06937e6e47c0ebde70ddff47837f26103a58b67fce62f39e4a02486ce27988b604bcec97b712f78e21ffe790de7c62e4bd2e622fcaf5471f048e747c0e5afe2d8bfcc2f0d10efed9b6fcb2b9dbba9f6be0d189f746791cdf230b9753da75822f494b46efcadf4cc2052077f6c8dd556bc8fb92586e7311ffc537d8e72cd05bf5be358518c4e0ed921c2555812e5fda625cd478b65eafcd92f57)
(br 111
(pk 8 22 0x1ba3aa336e3e4f258cc877229b1f98c767a336d8ef4bdb8bf97a64c628b0afef21cf0c370d318f63b226958fcdaf14ca3e771cb98ccbf4f226dc7337770f4c0ec8cb48497069d9b2a3eea0771c1247d2da629cd0c79b7a97af9e6e4bf19a8c2a8ecc8aaa79474e3876e66bf8f76a3dbdd829f47467197a730479f4c14e1ab822cad502b1d26fc96c479fde4ffc3b9d6edbeea938145b04b4cc43f92663c3b93b32bb7758c1a3173a3d6a9f1cdf25e95c4fabeee853725ea7812331f05589c9eb47fdb39c658d46a71cd8767812f212e4d1f651ce68c1934fa6be47f3c8256e329ae76f9b9a5940ebd2ccf96da6acf59cf2eccbd3c9896a5ab9fc8a1489e528bbf2f53ced83)
(pk 9 32 0x30c6e7fd467f4773b5188df62bb2dc7773ffdbe47ef61cc3d36516c2fce89d5760c5ec3fe429dbb3fe2ba121e8d85478febf02997f28ff988652279ceae127fd34c89eb74792e3a43a8d34dfa86e7ffa9fc39fe5f6bd1897eda7b7902ba104c3a8c629a8f3ca3bd4cb7c8129ddb63060c0a4b9bf1d2cd1369058b6b8c380bf96559eb5479f9a3227b4f112d44f25fb1b6c1c03aced2ea37b8ff4a22420ed2ed1f5c40a32893b3366d7c72124b89734733ffcf0e08e3af21796fa8c58f643060e2bb1909e56eff89d257e51e5f813d29b8eccbc37d314bff1d9abcd28cf7c7863fec929e739075e673fffea32be3fe90894c5f83c3b19f6f28f2cef7a508ce90f6a23fa9785ffb96723a631a773271c2f7f7d96f8e3a14f9cc6c19d8e534874bb3c1a3f6d2971df6474caf5cf1f0e6ca7f397398ad))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.result

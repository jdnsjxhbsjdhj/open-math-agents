import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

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

private def cellTable : Nat := 0x10005d80011400090ffbfd000e58007f1fc7ecfebf4801f98005b1f87de000a5000b23eafa1f67ce0018b000718005f9f07bcf8bdd000b080005400448f5bd50001f3d2f44003ecf3bcd000333caf24000a60004e789e13c6f040036e000e8779dd3beee400300edbb47b1d93daec1f275e001b5000f880002400430e9ba50010a3a2e81d473e001dc739cd800751cc72ceab95000ba392e44002a200099000cc38ae21c670ce3b850009f800341c06fe000ef000b737ade1be6ece0b74759b98006f4003a2001386d9b536eda4000ca001db00031362d81b26bcd9b5d0006635ad64001be0008d000ce352d41aa69cd5b4d000cd800161a468e000fa689a180044c00170cfb3c6819d8005ec00326001c10000d8008999865e001fe659958000b99464e001ce649918007499063cccb1c6698d336c619c62cd2b15000478003218861e000a10003e30ac218660e00143000d38004c1805fcc0afc6097d80051c0017cbdaf5000e180016c003ce000405d9752eeba1785ce0008b000dc2e2b81725be0013a5b96d2f2b617c5acc4ad46e16980054c002f0b3acd0006d8006096458cb2ac5000b580021c003ca000250001b8008840002cadab5000062b2ac400418abaac571552baaa40003a00033000fd2a2a815253ca9a9c5794d2bea616052e00141000b9292a414a51cb0a8d0004a80067c00340a1a8451141800624002ec9fa7c5013d800394003b09da75000d22729c40016c9ba6d000f4800249344ce001a24c9318004c9304bc9aa5c4f12d28a9640014e001444a92980032c001d893a4c4a125800224000ae000290000080004c000220000e4791d8008a91c46c8fa34481198008191845c90a2d000108008b11444e000224491122a8812243e001f50001a21a8610e42c91a15000ca212844001ce001704190520e8212440e00163000be20280400102000ae3f8fd800380fc3ec7f9f5000b38002b4001847b9ec3e0f51f27a1023cc959e45a0f180042c00388779dd000551da7640025e00191000c71d2740ea39c759cd0004d80012c003d8719c50001c1c27040026c6f9bd000398001c0dc36c6e9b4390d9800538d835c729ad0009a800528d434e0007b0002a8001a8d033c6899d0005419a660d232e000fd0007c80077c004206398d0011480086c000046198500111182604004245f97d0010517a5e0c42ee001082e8b918a5c4003645b96c320b51925a40029a000d62c8b1166580ca2bc6a95d000af800524001e4559550004e152540ac29e001a90003614a5240022a000510002f142500a227e001cc2789d1464e40012e000b2268991364c0a625e001970006e12a4a4001d60018c248911264840035e000902388d800134003f045915000371124440013c4390c230858003dc000d200043000f7102404003d43f8fd000f00fa3e0821ee001d7000870f23c40008e0020500005800858741ce0020e1c8718000ac0004c378dc1c06d80001c00008358d5000f90d23406c19c3a8cc1d8650ee3207a18c418c42106111e3009617c568bd0006280061c001442d8b4170598001dc003902b8ad0003a0aa2a4002b4298a5000630a22805813e0005d0003009a2640037425895000d88001e04811c2488d000588005a04410c22885000c280041c001e2000310000c80078c000741d8740f03907a1c40037c1b86c0f83507e1a0400cc208641383180033c0035a000840b82d05e164001820015c0a8298004f4001041384d0003f80080400058118450010e8000782007e002020781d8000f01c06c10835000e3800824002180b82c060150320a02404c128240a011056084002aa000b40380d80034c001ea001aa02809016044001780380c0300501e0203000c2e8043c001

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
    ClosedState (140 - 10) 279 (0x40010300000000000000000000000000000000, 0x20000000000000000000000000000000000000) ∧
    ClosedState (140 - 10) 279 (0x40002300000000000000000000000000000000, 0x20010000000000000000000000000000000000) ∧
    ClosedState (140 - 10) 279 (0xc0000300000000000000000000000000000000, 0x20012000000000000000000000000000000000) ∧
    ClosedState (140 - 10) 279 (0x440004300000000000000000000000000000000, 0xa0012000000000000000000000000000000000) ∧
    ClosedState (140 - 10) 279 (0x200440000300000000000000000000000000000000, 0xa0016000000000000000000000000000000000) :=
⟨(br 180
(br 162
(br 137
(pk 7 22 0x10fc969087bc5d56666eb38df96f52ff8e5992382dbd5bb5c1a852183721618aa5322db69be50697a7e1d35b0882614f8e86cc75e97738f3e2320dcd0ec19c564856dbcc96862f946bd096626aaa6dc4b3217c34c566d7c26c1)
(br 167
(br 151
(pk 9 25 0xea953caaf1e99747886e28cb7ff59bb7eb397f25ce1924b9d5f5de6872bb96a5dae39e0c24d76d993addad716b14b6e339d1fe420aa4d74b635adc7fc4563fe2d41ef85766e2433337ea5e729b674c387fe473cbb6dc7d471bb86dba5df9c33b3b7dd337d67a6abe8f377346715a98de922f9aebb3a5fbac42be2b58d63a5dc7ddb0f5c674f7e7c2b751996eee842f79cd15529275afa16c5aeeeb3aeecafb7dce19e68e7339d5cab49dca6359bf5eb149b71c5b3f11826bf06198ce8416999d5cf260e73387bace3bf7e3c0bc675e9749866851ecd6b8a2b8c73c9c3d0ba9324dbf92a9be72bebcaedc43242a64f7a69bf5f84ad94cfb3d249fa728bc2b67c0bddc699aa157a643f390f342a90e486b0ab6367e2853839e8cd2d3f4fa03598ef4f5c46b58b469be1215ff59a3d26e219b55256ed7124b4e7df346612d38c19aa1a6df42490df923)
(br 131
(pk 4 10 0xc35e56a62cfa16d99675b41a3d5f71)
(br 170
(pk 6 14 0x117728ad3d4ba4c3d1f7627dc91ac8cc71d32ea61bc6c9374bed3e2f8d666e30d7be3cbe88f6c977dd34b5)
(br 153
(pk 7 20 0x126d749aff94fa834290bc9271a49b9615cf926b52cd26ad998bbd1a8e0df5b49a348eff98b790d42926665af53abec9706bb8cebe05577b1428cce5927861ebaa2d4be1b6f9d263af0e7b3429d2eb23451f5772b6df7d18fc9cb765d9278ed73ab543ef535dbef286dcb10cd76b559cfa5349dcae9a4ab6b79e8773477bd8a6e83679cb0bc3fd6eb32139dd310ddd065a0d23)
(pk 9 31 0xfab33bb8acef39ae2fbc961ccc3d5b9e636dd15e375b23d650ae98e747a4c6ba5ddc2d0cbb9991e335b86c8f938be3bc5de7c6488510e6d3195f8bdc557de6db19dce57de6f26badddc738d868e2c2a1a2c169263e1a4cdb857155ecd72c565babe28c34d70e7c83c56db96c772cfe67a39c652d80c3bcb868ceeb68c5af2b7a916e56c59eb8feab8a367c843cb64bf5548d2849ee599dcb4e7355e62b4cfd248cf15a342926ce0d792123039c3617ad25e485d517729d5e6dda3199d526d65be68e3e466217945c62e50d66e09498137ccf44635d6741ad69ea4d1e3ba4918ce5bf5b377f95e23198ce8f49bc834b4aa3b8dfe5b71f614a343166e73badc345f2ed27887e9b933ed2746b963c85037356a2d429c9cddb37c2a9d3f61b434995e7859a2e9317c97775bb6faa35c71c9742bb019f5ff3ad9c8ef335c1dfa9d38e4bc309ab7799ae3ba1a49f7946723a5b2d5765a3bd7b7e9a9f)))))
(br 173
(br 153
(pk 6 23 0x1eba6e145356e4cbbdb6072d442cb7366f92e2bce5aa9abdcfd314a6a116b46f23311f510fad78d1f52f86c860acb819cb3d)
(pk 9 31 0x2be5290b3651abf1e39cb5cd8690b826bb6c9b069bcd701b6d82e29ea164c7928bc40675da352b75829357ccc2a87724853d60a15a34b6f2464babe33a9389ce438f716337975aa73419f1068665a8525dcf4d3ac5a4b60977ac4eba945f6da87018cda312c674d772b64dbb8ee66dd548e721eb1dde41b0a19d345f0cdbc93b7d48f08722c4b1a63c8e93548fcccfd2d4a683fccc1a0f87bd4a50ff58bca3c6e2f9d466a966a4aec4dd0a141bca832c7aed2b3c91c8beb49ce0d355665ab7436f2834b6d19779ca555db347e9e9187674fd8921a9321db16a10e962375146ee2d7884391e1831f2b39d775a0ed296c33a939d0add06a829e552199cfcaa6b6c77a7a67394e5975c50687a72f9ceedf6096a2a50ae7498ede72d484662af53f4529ddc5e7588822d2d64a4d76376d83c22e5d1b0363bb154a0dc5e685ae5bdcb1d1cde7abc33177c788fd4850a73875f573b6ebe19e8cea434a0d10b248d3d24dd99a19e7bfec15d91c850adb3183dd76236dc5c2d79d50b4d2d6db6e8ece94f88abb2d55f3ac293677ac4062335d3d770700c1a4b4a9463598dff42bd7346fd16b5ab31fb04987eaa6bca3d5f7189))
(br 170
(br 112
(pk 7 25 0x1a7cda31aecdff9e4c8d9e981361a4c0d66afde835660d5b916ff854c521435e8be168ffe5716929b90c4d79cf04e141685b9e85a30388b9f57d2537790e4662dc141f1e42cb8f3a30b44ca61b74ebc19fd242b3608ed6b59c3fda3708b16d2d861c712d66a6ed198a694f50af38e59cc563b4677843dff24b73137ac55f1de42e7)
(br 184
(pk 7 29 0x79bb7d26f4f50b6e1afe44d0c3aceab472d347aadb7f9aa14d2d42d75554f2f492c8bc791e0f5eb9430e9eaaabcd67bf4dc2d039f485a853755a22af74756dc5acd3d3322433039bdbe459ae856eb6ce90abec657a84d211de4b576326a8c57a3d3a3535d71e949e0a3cdeb3c1f379162e8db89e986692db5eacdfbace534dc2eb46b4a7ac1734729168506abee9a9a530dd8a26bcbb97)
(br 118
(pk 8 23 0x2f497536cd0b4674d8a5feb749abec101d1dc5a6ec146c1e1fedf4315a5c1bc76d88b073cd1c074486c7a0381922fb3a4e2df4ac4e2db2af115e6dc67a3e09696ebd56c8e0757d6616d34695a53dbf2cef2934322dbea6abe9eacd2f761f4a98aa35ad63b792d75c2d0b41d5f7288a6f22d2e86890e92d44abee5c70ce2ae8cdda68d25dd9d9eb4acd3d3bc1d89a31cb51e43843e6a9a34b6c452997a53e51bbc74cbad25dd9d669ec9)
(pk 9 26 0x6d4a367c96f4d60a143fd0a5d1eafa9576761b7268f5bf5bae166e2e322c04a3edd0e78f495e974796a955f0700e3583e5b9a5ea14c1c76d8e4e90f576cfc145bf952a1576bd56d37668191edb3cdb8354aad8ba34ba679b39c4e5cf06aec0ab1e76c10049daef01fc8872734071166bdf18e77eb8361e09bc407afb731c7a069938b296c76cf337e3d4d21be9ba066fd78547d71b33d76d8d61eb69e691e6407bb23dbee22fa1d2a4ef4b12bce9abfaedd2ec1afb9cf2cf1dad46780963ba69e845b58a2e68286c73cd33caefe54ff4f701879bd678cea1c062b4cd14deeb21c6b2efcd3341ccde2cb71348f5a8b5db4bfd8c1b137cfa6690fdb6c47578384d792df89fac17396a62da43b45c0e3263cb8acfd60896432d4bd34c7af2bed21de68afe3edaf72cf462ee9a92afd9cd90aef4c553))))
(br 176
(br 131
(pk 4 10 0xc5a103ba61aa54aa3c0660f9abe9b)
(br 151
(pk 8 16 0x23de5d42a8b5e4cc372bd62ea2b0ded82b07bc5afe2c1e9de119c71e2b358360ded88235f2962ea9a6e5717244997d1e423b0dce70db965c429baf78625cedebbc876861789a0d8ef9524799da4d069a6afed9b6b149d3dc77a3cd60acd7c58772d79069e0a3b97ce583355d53aee9d7b5ce993ff952ead87a86e2eadf0f0e7eb0d793e4365ba4d4a4bb106ebe49833aa13552e256480da3579099bac22dcaabedf4ff0186b831075e1bed86d2e62b462f3cc77154aba2abeb34dc663bde506c15d3232dce71dc8c662f846b3837fd5b018fbbe35e4c8e1d8d867d32d0b)
(pk 8 29 0x3bba897d18f327c57574d5f2ec34eb178e7ab4f3ca414932be2bee759dbaee18697921859501a42b3eb3fc9352aec5f07ba62d831dde42d833acff23153d5e446e9a5ce907882999e55e8d2d46b7ae06295ce74a4eaf1ac1e39eb60f8f66b891615058d643f37515abcf3636e9e8c55a8678211ccdae43af88c2339c3405879c8b7875235eec5bf56fbb95f058ec79921b9fb0d82b11091b467962aa5e6316bcbb83018d6490f24bcb5c0d7105b7c8b7785071ca86560f1b05eea1b8acd70db7d173a87c851e9d64c179d90b246b5dad62d10ab10722cd70fdb0771e2be3)))
(br 194
(pk 9 25 0xcd5ea5b1d91044d318a6414134a7d5018e71dcd82c14d270b31ea3a82cc57ef335c31cd3a86a9a08b666f20359e39e4e5f296779076665a5db9ca280c73b966ccd09ac9a1885d89d4049de09bbbd369e8ef59bae1b9632e4a94ab749a548e1663afc5e63bb858e7e298a3bea3d35694dd699d6771dd0e059ddc56662aed4de64df34f3230a0b9b065eb3477e8298e62d71d6bfb735e3c6bc0287d935baec916c47e49759a4dc59abb28c8e95535e425f11f7c96999d0535c6628aee78f877c723bed6e3309a899ee39c2cbf39d555069b88cd7f228b4d0325c5a389699a0e6c871d78b72ad610e971debb4a80cc6669e94c956ba96c3620a06d88061e6e77cdb9c3bead14e0cb716f58a5759b1743301af7342d19843b1dbe1b4f5d739c1be6a40aa959afb53552777ae23068675f296dc7df31f42f1c79e5cfbd42d11d99d4eb8e5f0e7cd02fa83ca505a0ce708c0e5d66f3bd0a72e9ee9b72bd70f5f6ea11d2ef90acdbb31cc74b99b5c1996aa43d5dace0d11f94499)
(br 212
(pk 8 30 0x10addced19c4b42d3322f4d469d5bc0bbb3ad4c1bcb8e950d80d2e1ba014670b54dc69aaf4297fb055dabe933acebafacefb49b3d66475e95f3386dce63aef4622d5f8f1179a19ccc2d0dcd768d6b03c1c45c486c2ff3d0530523cb59af3a4c26d188bf21bc187641d7916f659a3bf54f46bcb88e1a4bbce0b68e4c7739d098e367b34d4484dbbacc72b753496e7af9e4425dcb94cde5a66a284b63382c3709a974362cd16f4c2d02c72f5d8a6ca6cf2d68e070cf7ae73af46534670ff4b7828677ea6ee8a21bf02f73c1b343399816b735c66d1f9182f93b89a7a39c87a6621dcb4916d82500a2112c4c4b7f23ce38bc73d5a6ff6a8c72d794258f4c429b16c79a3402ad68f131cf9a3d92d74ccc972f71d3ec9faf35daad0b0191c674d4499)
(pk 9 28 0x60d9e7be0731e5c19eb7291e3cc557a5f1c8e8f07b94f332bf5dd7ccf3af9a2fdca838528d9ad500f4631dce0d22decba6325a19931163b96ac4655f72ba9b246372bd2ee55fb8c06b31916aeca349a3dd338e691dae478e7c7fb1dc57c557f0aea470bd66e98b41a9339c2cc757d9e158dd3402f95c6fb22d2a0f5780c368f1ce0c38de3a7a371197f9a57c1c62bdcc716f4edc6bba65bf5acc0f7778092d20c8e1b74d4d7e3b992edd620ddf46e9a544142f0186c2cf643647a6a7a31bd3ac29f283ce52ef1b6f8e797498364606c8c2c6e3948ef77518ee77505c1846260dbedbeb3882c722d2f4d0b54d47126471ba0c2db70da3c65d339c637a18a9a9774c1d08427768c5a20053ab9edc01243ca03a68dc1b2fdcee9af7419aeaad758c694a5cda9093dee3fd9a663d95e98f1aea7d71118dce72ec1d7b85a9383098cce5396764bdf8b4be0be4f2a694d7789))))))))
(br 176
(br 138
(pk 0 0 0x0)
(br 170
(br 174
(pk 5 19 0x10a8906b9c73dd84d24c311f0ced82389a48d7b847e768c1d572258a0f19bfae5)
(br 203
(pk 6 29 0x15f2c6bc66422bf6eaef4af682875b26f07cfb9e86e3e9ac589d86235b909d35d56335d86eb5ac46b07d262f83c5643b896a58fae589d92c8b45d2ee30686dfd)
(pk 9 29 0x147ef428703b62fa1d8ad68b837b90d8761e6f07d3d7f4db7b10dcf574b8d69242fb55a7a7e843b79d22a9d97ee106c5c538ed6b915f62b59f525c2268290bf76fa7bb60f5562335805b6f60836221dc39bd6695708a3d729e8d65608247f611f11be7d715c9053d877a8ba5c1e32b355f0d7c6ae5aa34e80ad791c64abf11adf6c12d38c98ecf6650efcbfa664ff10e8d3d8ed1647add57608565ba1b7c76e3ab09ad721cf757caf0d4908b865f10cdcb7eb24a3f3485156576e1ea4b9c2f90edc0c2b1567d7135dd6412d47388cb57eedfaf852c6be57d1c42d8c79be2fa2e9242588be410d0836b55cdf39c06184635bccf4e821231ce055f8555d6b60aec8e39e345f0aa9477b607af5f8b5ad820235a484d7f5ec479591ee30d5f609fd4347333cabeff98a3b11b052e02a3ee2ca3fe3d24db9d2ad9cee3155044a3e6b5adbeab0415aeae1432abe33867610476bb75ad6e29ce2a87a561944756afb7c76ad8cfb609af607482f5dc63bb1329d917c556f83d1b9edfb9cf5f7a39ca5658907)))
(br 194
(br 157
(pk 9 29 0xa9176e2c5f2fe85d0a80d82a544a3d372d76e0d2554a9b0a9faf335d820d5ee6c81419767f7fc1eab4bba9dcab7fc05d75a5a9e78f2cc780d5722d528535d7ba0c0576b779e207e08fbf21a198aa24b42ef74963375eb4ab053741a3cff5f23d12b75100c8e57dc40bfa7fe99d6e27f35d7bb05aa01548758a317ca25945aabec12880c1a57d372d52aeb96b429ae97faf50c76fb708894fd4f57b995d676408f71ea574ead16a8974de6a9168e52aff8fb0a41dee3aa7fbbaa51c894b529ae3bdd8ee067f47bfa691d71e2f91e4b01a5db77a1f63c0feaad9dde63ed5b88f6d537cf6a36e2ae5b7625e3c5f3afad5a4bbcb290a770a946022517d522d32a3c3451a56090ab2fe9377f73872b73fa958251bfa251d9e61eea4b06e68ebf61683c06ff9642e9d1d8c5513ccd2fe9ce2547918162310edc5a9779bce6b85bc5820d1a446f31e4bde97afe25f1b35fd03cfee2c171b35fd28292b6c12fdb6dbeabf512c665106bd8b73ba1d58f7d4afcb9fc5a57f349b03577561e0688ffe079ed4657c4633794ba8bc781e8ba5cf7c4e80f0d5936d62b5af43ad053a54af5c96eaab8ec2ae2a197c518931)
(pk 8 34 0x1cead8087615c9bf672d5cf639d0be4abd592c1364dc5c68f12ee54788c3d7932d5ad6e337c3d39cdfa1c97134aff1ac5c227737e4e6504d86413f9c59e974c8c96bb2391f6e3c7e556be508d94fd005c2dfc3a6165c05ef9544b6fd284667f672b7c7d98735d6eada4eaba5c16a3e7f71a96e4719d630ab89eef43a5afeb97a13494b7395fcedfd38c412fa24bd72917862a94a4a7d9987a153da156b55c45cb95ff5c87befe8efa83c217ef952e1dcf61ba8f91617d45f3a53d5adc51e0f0f476aba256457c66b706a4dd4b55da4e85083569a60350efb45cc65907aae7477b605a241ef5c05b63b55a885a06a1a97abfa748ca74879ff972dfec978301a168b1cefe6b80b0fdf12ff70121c7b89d6140bdb218f4022d71895acb26f9d0e7eb579b))
(br 86
(pk 6 31 0x2d95193eb042d5a91c2ae239479dfe4e2f0498acd354461fe6caa4a23ecb4f2c14a2fd770b6f724cd2650b40a6c1b8d71aab8e77931297a6eb)
(br 58
(pk 7 28 0x4381211a59a7768c371988dd56f60a3f84643977bfb7c629b759d1bbc6f8051d8cc21c6edb07cb5560d21b887668cdbd8c3bc2f6da19d90783e7b199098c6ef0ff0de698deb215f0b7f582b719baa0142abb78ef0ac14c63aaaebd6f1bc097a746ef4d34028c5825bf62a81b96a1bec7602ea85ef39febc1d637dfee60a2d071d7e2d1a51)
(br 186
(pk 8 27 0x3b7a04648ee2b30d32dde6d50a87435d35296a936087399cd52d50b73639f7f847a302ddd1e0d3f6b11ec7ae52ed8c5672cdbfa3b129fd570acadfdba85b36fe8ef6e3bd286c2ef702ce2464482c1ac149876dc2a677f4bd3581633af5fc024a0116a2c96ee473bd8ec68d7604679b15f03520177310ef451d3893ed7ae53a3f47473f54ecb8444386e3473677af7ea02dcea97f02ce724c8b0a8cfa33bba8ec8d82b059457c9b973a476b925f949b9fe3544d21f55be035e86c2c5f718e701bd4ce7779cfa397ac3718077ce57b713a57c36022faf4b571498352c712845cf1e891ceafd5c9bfef58ea8525ae437609aff6a3e45bd771855fd478ecf689592af9a02e6d7a10e7b549d7525a672bae233f4ca5933)
(br 74
(pk 5 12 0x764ce37a75be1bdd81df63d21a5dbb9e6ca47a125d031dc072db72dd26e7)
(br 90
(pk 8 21 0x34633995c4fa930c3aaa88cc54f58b61a69b887f6973aabb1078544adf033860d0b1a66ce9a89ce1ebd70d8513a9b479aef5c3d0aac80b319d7ae15715ac3d4d99c2bab8ecdfe0dc5a152c91a95829b8fa478dd0aabb9c15288d30b74671470aa0e966c4b409f6ea45855511d39c6955c721badfa6168a37b999a34480b28382685616657ee2f83e5deb97ae082e98b5c4e9cf2e1b25cedbe038dc1e250a8163bd6f4bd5b877ab04363b11a5c2d8f1ceb2aaa47f16f9943b1215f2fd)
(br 52
(pk 8 23 0x2f72fffb5048e894c66ba072d23c48dd80fc5264724d977f872ec7048ee3d25b569d14f4cd3034c592d5876096ff3a6c534d56999ec75713e969a33476e933bc3bf7f85a3616c68844ce10b268d2d4d6dd969ed56b16c30e2eb343fe0e8f35a3dc157d4496fc51b62620339ee93de86d0ab70abf4677eefb12a355691819ef47285479de1877f23db6b77385aeb512b732855c4b272d9ab581d569eea43bc751aeb95737)
(pk 9 29 0x7d19ce3a5de35cb6bddc2262dcdcc19e98c8f8d2ece75baf526f3bfee11311ce2e9d91182f1df5203dd267781c72db7455eeeba35ffdbbc5bbd251b05ff0ba8051991c30e391911aa47f7db151af39edae896d8a3aa9319f42ebcebdc6223469aed04953824b721127a17aa6ad094bd7f1ce3a6283877a297b26db79c5ea4dfa3ab70b27b1a635fe7dbbb3406bec1c16ea396dfb725d739c5d48c9ae2ce81726429d4e806ecd72dc1d5677193e95fc582214ce1a49d5a05a4c76155aa3cef03e17999696b3a9d02fec3f4f39683a4c7a97590d7711d9f6f4f3858cb46256ed820d071c5fd7d97fdda7fb04ca2379d26670672db762d86988f2d0d8be058797b0c1e9555205fd8dfebd72ce7b711a5af49a37710a865abd47bed7f85a2f2bd34ccc895900f56fb31aa57ab74688b1ead635a186ba0e5ee8d12638f2c9dd3d3afdb1))))))))))
(br 64
(br 138
(pk 0 0 0x0)
(br 170
(br 169
(pk 8 30 0x4d5d9aa8f37f9098bef923775fdb16dde7143772bb25a16b5d2ec4669069231fe11f4c2d9b8b7f37eeb0cd459a1c6d72d020196c58f28ed727651706e35b6bd133cb77bbc75f95d80afd9bfbabe4b99e46ca082d88ec42ec8e9fade35dfcdd67ba6020977a697f5fb9659e6ba156eb301234791c11b3dd64765c158267a17ccf43357c88b2aed8268ab391c64e2f34693cb14c9a5175c32c12591cd742a55fd199aa3957d9a9bab611962758e7d34982f58cb1a21075f8cdeb1981ca2c775c03d7cd71d38e650233cd2b2099fda44b0edfdcb4d1cab28f378edbe971d07bcc64feb5)
(pk 9 27 0x2e76d275f430a92d6f5e9738744808be15072dc0d822b1686684b7f236c7e2b5d8b5e4065a9d1b0ef18744e47c695f592fe9a42adf1c19a75f6d0d2e1344aafc38a24622b055da4ebe1de35ba9a331680c85e4cb3c5bbc05671987d5bbc64b4c5188278285b9a1de468d16ef01199e81b999a47a407f733d1ec166a4d5f60a0991add1a6299e66a61fcaf119a595669b80da4231ded74bb2bd9543afc457f49632b5cbdcd2d47db747a4d823367bae18bfa4b2edae5ab3c339a8f7fd263301add828d3d65daad379fd82fdca6f61941d9e334d01d4431329162b2d48e5e99420b5f436fdd3d016d8ac3d3d8fb8297a651acf1d716899aef9df0aba9a66a6511de1fe748673fcb5098cacf0dc8c3fe394c08cac76d8667b7afe8ad811d534b2fe87f8ef60d78762d5b96a1367df8ca02b70ff7f426bf53634c12d4fa3b6d8fcc9a1311a69b844414ec8770546f922e7294ebd7e3370896acf3f78d3fbd833bf5e9092dff0efc8ca048ebb55c265a8d163582234480795fd2c8b23b43159ede60dffa891dcfb10f))
(br 178
(pk 8 28 0xea7a593bc3aa225eef09ae2c1e3b3f59a97757ee25fb0fb3dbd27aeb791b16413d5968970f17c64843bcb476bd57c37d52f4757ecef4b9448f591db5c2a28bd8cf96dfed2ee37994c069322cd70f5722b7507abe2f8544c7766994137ca3d56ea2f195569e8ca2fdf31827fe9d4467b4284c2adf57cb2c125d5c3af274d96343a321d756ffdd3463877d5fab5e2bf7adb3162b0184c764742abc2a8f25a95820f89)
(br 186
(pk 9 37 0x16e7f0142894a35ad56533ec7af5d2eeb4b6139d2017f6eac33a46e45a4c2a8f6da7a7b6e8be1b718643b8efec8b51e9387ca150b46c47beee8153275cfe7e86cbefb05d0147b05f6cd334ccfe23af8336277c1402009950a93119df0c87d60ff2d042fe9961c9df6ab15d890dd52f80774651b0af4c939d6b74dc701620a4eb5ae43dfb429d29e8edb645b94f62f86d1c47e39ed26b25ea3c27df3ab8dbae517cb2c6ab87bc700c782e347b72c4884233281162e523a4d6e6c98dbe311fe74d94168ff4224582bbf542d3a6cb67046f5e9f551ecd5598d691bbcefdde2be0469ba291e656eabeff91c0582f584669007751eeb803d51de5dee52cad26396c3a5cb0c97c72ff0131cceeb177bae394d2162f394ea16c746afcbbcfd3aabb169de5d52aba68f4afc5a312396a05ddaa526b753433869536ce7fea405942094dcab4e6965fca90bdbe32cb8eebf48bac671e74db389142752446746a6d34dd6b11a62ec915de04c73e85d749d6e4b1c14b480bfa3dec9725b119971dbecd3189ce8750ce51b0effd1e3ea18131cbec13edd509f7d1259cf)
(br 68
(pk 7 23 0x6e2abfa4b19dd61b42fb52a24b2834b624c7509651afb57b7595570a766fe89c6bad91681a633a0dff4b60f42eb7de68a205ae3334266fda5b6f84c757e995522d4b69e9de8d28c3154435717c42273655e4bb757cfe23)
(br 202
(br 66
(pk 8 31 0xeb147674980f73bb2a95ed9f06199e962ea8e57a7ab74681d9fbe3ba8b351e23548652342131273ae36fc48b4f3152246c932bf12b221b7c2aeee1d1e8966abe96039ba4bde85bbbcdf96c265146a6c49cef541e1b25a3c8fcf0cc33658916857fe0cb4d83075d5af7754877a877bbc368f55b345a2317bfe2d0cd34b53e817269554b35563288ca995c73a0be6c972b08e340e79cd7b714d3bbe5b8d8546522c3d15a38663c6fb8a77a84c96cf2a8cb572ae8963e084621653ae270ca651e954484ec163b8cb2074d8548eb3945fc4b19f7b76153296a5ee46c1529651e3bc481)
(pk 8 29 0x2cfab1ca21b19c5516647018cd576e933a9b4784b15b76ddff418cd4ab380f12ccaec669ebb8e86c0f7fd4bba192a9a4a6c9a3facbb19d7c258b52a1b19d0a7a836eaed5f60d4867120ae1aa48b2d474651eddc141db71f5ff0a80ef526ab52e89374c869b3855ab0ed497f8ea8aa151df52c84c0e9b63a10eb746c7b2ce0ac165668759e4f4cb04a263230d995276fb350b3d76b360b748eab35d41b8b5884c179680eb26328abe9b5489c338273204423311d5c19328ccee51a9a5a9d2c8773c8632372b662c2a4b548096b121913a3d260a33aef6eabbae7f))
(br 188
(pk 0 0 0x0)
(br 74
(pk 6 22 0xb51d47fdaac5f0f4f54270f197f476af155d4041db117dfd0bae3408bf7755787fbbbc55939631216b82995d40565be17aad218dd5721)
(br 98
(pk 9 30 0x2396e0384e03fb32957762347c30f1ffb75c472f91eb211e1c9982af417a3e7886473ebaeea9084e30e57b3df7ba6ef18649685155fbb04467f5ba3c9e89f1c85498be437f7ee42acb1c057ecf8316624178773145b272d223fb0bc93be98ec463fdc93cd355a42812a5762d7f03f3c5a5fdd75bb7ce85a75d6f570073b62b7329f476c70aa34b113baa243b574b6193b9d56341a2436a94b6e2c414c58646e79630d1ac15b90b1ecd2deae5bb294146359754484fd531444d8fee20ae2c3d56ab41392b7cc5b7f2ac49d1ebd3a0f23edc27b11286ca97f097a92607592deae03c495e2a5e8973c59ec51e0701c725d6e8f6f8be5a9ddfb8950dc5c696863b3ec5d2b72c5413f6e2c5156ef3e8ca35270ab7d56976ff3d0e8b204d1556eac755dd08abdfb9dcc6a9326ad28d75c7d96977bf77fd2e1d2171cbbcb5ea86c76459d509c2688dfbb16c2c1d1543d7ee458545f2daf2be244aabb7dd53d1780eea85ab22ce7857629e99e5f3e86d571180e251553d35dd416df8d10cb4378e3a895261557994370d9e7d2d4462a8bc59890b5fc6efd)
(pk 7 25 0x1d679f416ab418d22c954c1fb4f42a99b8b4dbab1c77bf700e46b7238cb342d3303e25571b8eb6e34c1ad2df643347548dc2eacc757f962672dcab86cf7ee837d86f4d29aab2523c7408b217aaeab1d4f4272ff0ba2511b285551))))))))))
(br 190
(br 138
(pk 0 0 0x0)
(br 167
(br 186
(pk 7 24 0xb483fcb5f2ddcbb8834e77d968e9ab5bec5b0dde63e05f99647fd616efaafb9c5d5ee231be169708dd2b385eefd5016ee3368c08803795d4b42f3a7aa72bb8d27d99c1ff1e0bc8c73d9c72e30f65b0b6a477589decd)
(br 178
(pk 6 15 0xe36d965f6854ff2f7a8033357eae3db5d2775bd7d8ad3fc8b213a4a3a219ad4afd34921a19c8c27)
(br 124
(pk 6 24 0x49b74985964778355f15b6dc40bea6fbcf24e971b6d2e42517ad3dcc9a2b3b235de892162fa2e3bce915b6c3cbdfb02e698c89efca45fa9d235cb67b579fa7f)
(pk 9 33 0x17d56fad6597ee21ddde20a8baad6957f91defb3645498a67419b2bdc694dd9a333b85afd179cb119aa5138ad681e3e80c1aea5cf9c2cebf605d5a5a758886beb4ab0fdd7fd773dd7a75c9a15a4d3005079a334d2706aad134fe9747864e5d1cd3a8165a973fa3d9a3b87dee434bf11275a48b1ea2e976d8341e8383d2aa5bd8701b8a3df67d07f92b6f347a4d9a2e85a56ef5b69755abdd0a0d792d51e1741e0482d2647a0d5485a2e758b4fe7ead7f61751e5be6a5e5455db2463e9bb6e0b6ec1be51e7de6a4c46df738b5891d6d7793947a7f4ba73aae42efac83de3921fa853b8bee2890ff5adca3596bad09563956be4b19766a3dc4464255ba4d96050eb039f7c85a3d62778629fa1734c5ab965b1d205ef2e907f9f64e2fa2e0e976d87843dacdd24fcadb5ad1ecd533952eb2270ee02dcfd5bee28938ac9ae44b8b7cb26bb8d2e66716290e3d9a2cee2cdd0655f75726ef9b053967b8cce5cd314b3a3242711abc6b3f9fb5f067d44d3c17cb7f8b5ab5ca54e6a3c673ae0c79eb96c332a5d755c6b058bcd51dd4415b74d29b19d9a6ab9cdfe855e7f7b))))
(pk 8 35 0x753aaae3af92ae2771924583b7c7f2382cadc675027f36e7f35c2d72afa94662302e7bb35577f4058dfafd9e51642c9ca6755124e594b9fe6cebc49bab24f1c30e75126d69fb0698684b22991b9572ea7f8f1b3260670c2a475adc56f96aa506ba838c895ca0f6d90d4624eb4d0fe0e3ffd9cb3e8cabe3b5eee54dd790cfa0b5ad0a327f28aae5f144b2eafe90b959aaf3fa9af61fcabf9534668566a5dca8f57fd81772b4b6dc62b12b755f448be7b29de8eaf56db8d5755916dd44b945f2cb78273f)))
(br 50
(br 169
(br 138
(pk 0 0 0x0)
(br 170
(pk 8 32 0x38c0e467a4eca5dc5b1d7e4272c297b1f62c13c9b23137afedd377f4bbcd11b9eb525fe975a9a0e91e6f47b2a49f5c104bcdb83d6b0ef2b7cb203a3cdf7ea68df9efea35d65a09a6ba34044c8705b8efe18284871939635dfae8451a023f6e58b66bafa4b3230c3aaa85d0f81d42bb099e6dc20ade177d8bb2a6969cab57f4fecd4ddd600963e45508b6eb2d10592bfca2219e867d8a159dca0fae5b6a55da7a6a944ec9faaf98aeb5f91d24d22173ed2376cebf528f4a8b0543a9a339aeb707c693140243bae118cff2bdbb3783eb4a553d1d9bf3aec152abe5175a9b8280d46ab6a1cebb746232eb6698f4a19bd23866be2f695081ab502b7e99e413c7b352efea6ebb57d8275d8298abf0cc93052333)
(br 194
(pk 9 31 0x31f340e855aca29b33c67d41621437943307ff5df03dadb5cc76baefcb874f71d2065bc78fd0213588ff3609ab3bd534ee2b6d779232d6de2df1f349b49d8e664df53adcb949b8b976a6995e5361358863ca3fc28636e3b9684158e1a7903394cc2e18ec8edca208957a9e80d723345f8c09b8e474da3d5b5e8d8d729a8502214b7c816b53cf5f12bd31a47f83d7711ccc437929b522d7fb70161ab7168cf52dc1a7e63f197a2d72db671adec4bd3ce39cb3c8ff3b232f52d55687ae98cc77638158b8d37ca790396b9e791681d8eb738b5a8cf3431379dce58567addd40e6fff246119d311bcb8d5f1c85d67815b96a338f3a45d6b0cde964e99702c663206c7ff4e571aec0632b72383de5be8f2ec8c36860f46be38fdc6035a59ead91ce8e95bed82df39a5da18edd6b4a0d82a9239dd0a8b83833e5fa57d9eb75d8351e471f7cb349fe6649c43859829eeb941abe32868b9ae036d8998e5d91f187446862aac425cf0ea1904f216e35a41c4d3c8b57e94536fe29434879a75c7b8d2e7f19287168fd75c478eb48103d4786ff44e1d118cd360d09d0b57)
(pk 8 34 0x747f85e210df2efe8166abc2f7911ecd5d8b20d2d43672fcbf582af01e1addc6fe88cb6c56905e690d52c40bf67a75c9775777a5beb1d53b4d1691bd09954d60bc88dfd19cf4555de219b0b25bc589ebf4940ee5be46efb11056b6ff55eba0c3fc76b483e2531552654f49ebaefd1a4d575a9a8058d17672c6665434f5d763571d59a8f86ab89b94b4baafea3c379fa2f668aaea1fe743bc583e2555c754b7c8777c267e1d50389476a97e80a0cb5be4221d694f46911f62c13153d6f977aa45efe88dca47a144cd53aeeb4b89c7e89ee782c0e0f017f56474ec806c43ae5aaeea805511ae0ff0b0bd4d5782f07fbf431d41404baa3d21c6f8f07abea6b95c58deca7421f8ca6db83fc2f728d2e2cc5fd038066c2d13aae517f))))
(br 113
(br 138
(pk 0 0 0x0)
(br 170
(pk 7 28 0x2cecd44496eb52896f8bd221dd728ce27a4652274d1c6f28dae5ed0e52d34cd231d774db2c102118ea340ec15bef8e1c0a9a6a99c074a3677e813b26b9229523887ab463af5c67b56c0aecfa4b60a5472b73117aecb8d5e8d1d74c46b79b8a3bf60a3498a6ff33)
(br 168
(pk 6 27 0xaa3f37ce8ec2f5c9d2a689431e9eaa0143fc1d777537565b25a37ac29f5e0a9b9fa2309aae1b41a9a72cfe1dbf)
(br 194
(pk 8 35 0x1d6f43246a9605df123b6459d6d65be6a3d1742a541a05b36e472e24b274db2fa94897f3a496e2514b83c750b449d2bb7ae13863b04a1adb5b8cc862fa3887d6f4855921f114aee65973a4518900a5a3ce39ac11d302cd4dbf8ee02460e1227416cd60a5cfe2325bd72c894263b6d8d86623ab8a9014bae54a7491c96c13f838ed1e2726e8f1ca34bb91aa42317444bbbe91fd3196dc334b66a9a535138254868d95fd9887d52e1e9d25935cf60d09de625ea775c459c1534ca324b66bae12e65c566f399493b5d37e99eca5a6a14a69c8f6ab4d5536ce0ba2f227046f2337582ee071c37ccba9f489774a946c73fb89d113bfc9a59e3)
(pk 8 36 0x8d313bb77ac596f166a4c76a9d3cd0089d372a4cc2e85e75b14693059451891960c02fe08502b719c744b6c696f1991d3741d34a1c6566b76d8ccef7a0ee071cd509c2f53426dfbf55c09cd759cc8107fc37167f1bc34dff6632d0eab85331473ad44d911efd0a7d5ba5473d3315769b85e331bddcdd28afcca6960a375bcd55f81db6510ba9bb05a923e0ca901a69d3872ae9a5107b1266ba8bd2e8d196aeea84e133f1fd62474dcd74c53f4ee348de2f75506e2c665160b360989ebb274835d59a8d128875a562ea9651ede339b2a1d0aa5714ab047e333bb054dcc54181c2f23)))))
(br 99
(br 118
(pk 6 17 0x2ec6953549eef4bdab2f4fcdfe991658a4f1927db1ec3ce84e10cf7d6a62f9c589ca2eaa01524a9bf027939f8c53afe71c66e3abdbf8442c75991892ee519b)
(br 110
(pk 6 26 0xd75788db68d11af4d20f49354f686b3238e576447acfa3cf63ec556c23e379013a5788c77a674c167b528951a6b9fc1bbe57c484603ab9c4fee980edc233144e3a6d79b)
(br 137
(pk 2 2 0xb3bc9d)
(br 183
(pk 6 20 0x9754ed9ab6e1cc78779a06813d9f5c8f118efa68323c1bba1688c2c23c13080d371c8e5a93712ea5782ef48d5edd91ffd)
(pk 9 35 0xb1eb35d6bf069ddca379d75b94b416a541a5b5371cbff22505a233b5ed543b9247a2c26ad84635ced06af5da3c727f3484b8f5e5823bc7a90ed2fd463a4abc2daab34ee253f84e1375af6dc43c7f5c96c27058938edfb6534fcb751053bd6d96a3f5bbad52425edfaed4d3a7f6aaa509ca3be068d2e23b6f9fd5ecd79428756ac14a2b3aed82f66fa9b121bd0aee5a9fd1e895db366cb72bc8f083a46a52d4d760aec2613a6f8c978d03474c7b6d1bfd3abfa2337ef47603af67771a64af6945ab76088c763ac0c78060140d15735b63b8e133ae97789209cef1d2e49fe945829edb62bb171875b6492314a236ee3bb98e855b9444e5eef9c616ff66c345c7a902dfd4aba62b09b6c2771a6cdde1de95ecbd8300af4062b755bb7cf6628d29b7f5331d0a05db88dc7e44a2998fd6fea14762509c68dff2eea0b3db0576df5e9d6dc3b9a3b6d81646492f804f621d362b5bb7d69757f0764b7db642377b34fec15da14462b139ba3ac1754d83fffbc6018d09b78ea75bee35eace24af5e771bb9692d2e05df83b8e84fd3fb069a155d6e33d91c4a3b52b6dbe2fbfa72cff5e0bcdf92139f94adb896ab27)))))
(br 170
(pk 8 20 0x2184685479676ee2a52de9a10efbc9980e85458fc23af2d5f4df1988c05c4565a8343d3a03836c47d42b8b28ac5d6a55f8fb6e0d01712c89c7d013d94d4d716eb58c6b1cc71d18eb72d5fb24e5a34231a4764b525fd75a9aa621bf24f90ebf8845f3a43fd7e2379493f87c56794f4fcf2267b2f4538d4b62f87fbd75fa24e9491d9fcf62b09bc90e01884cc03236e91d1e11e0a5b011b78e1a3a6ec135a9fd8d01b8e33b59768f29808cdca233a2bb1799276335b945fa63af774e596a3a2b46b6cb716a99cbfd3c899ec5314e3476e51584c8714d1acf11aecb2bd7f5caaf31dd22990e67ad4abb1ce8aec65d0f)
(br 138
(pk 0 0 0x0)
(br 152
(pk 7 29 0xb3ba62529a0d521e9732bfa7f47b3404b72d0fc74a63b47adcfe6a80bfae51284d62461fb1fc80e512ef154fe257903dfa3fdff384f75e6ab4359d76cf418eba5944b3f10ea38771ea94b9fc03cd08f04c7478108c5ae9a3c2d026f9f8ba1f94decbb5bac44a7f6694c673665074b7cbfafa2b6ee3b478082c56fe87a131fb7dbc3bc64781d9e3b58b1c7e6f59)
(br 173
(pk 6 16 0xe20d19944263b6092d0d5e03a9f9d2d9d2031d3976ce3368b89b7f679dd4d58abde52efd36fd705bfaea1ec7)
(pk 9 29 0x1e3d4453af728be458fe5372ac7d75d9132e29bd9137a0b7f5ba6bb6c9b63b95623dbaa93aec069872889a96c8b04d11eac2ea5b56c63eaf72ed98e1609a9e916fe58bab2e63baae93a1695efea99ae0b12dee344ac1751440207058bd4d715d88ccb244a27aeebf11996dc657f2ec6517a3c67366381f9ffd0b4d759baa9a25ea8757f5765b83a5e4af48b35d3d7732acc47be1d4b54d7701329d74a2bb2ef3f8dde8052487b64337f7c82deabae34298bc6665795da35ec250386932a0d66eb289ef1de5098eb72ce468f32aedbe1b8c772e493ca334bb3d124bc296bbe16b5606156e5dfb735c97bb02d6a83018ebb7484d75d80d945e44a16ce7f3a6850259fca3c5359d256ee55eba9bdc7c4e99be5af2c148ce8ee33118aae56f96a11b2acd823bdba14fec69d52517ce5805fcf3121b5fd7be87b2bf6cbddf217d36f7f9aa1a6d260bd51f5be5a5e954c74587a511f69ae33f219fcf706dd59ae4569b97fb05216688a75d524af92dc8c53492d3cd89e7cc838559ce83acade46a1a596e8e11994001525be62f928c9776c1248692485062d42cd96ea357))))))))
(br 204
(br 138
(pk 0 0 0x0)
(br 178
(pk 7 24 0x127ec1a64de96a2b0f4bd0f5e5ca64c775cbd8b88f7d72b35edbe7b45efc36ab5794d9a235dd7cdd7511bede594bd0d9bf5a6fba4bde2458379e6787924f2fa5e91b3d5fb60848cd33d2bdf74d0e7df1983ddb6a90dbbb8acc75fcc4924cd7b0cfc88d3dab9d)
(br 131
(pk 6 17 0xa6ea1dd7bc9fab386976d8f675ef9535f55a19cb3f5d507a6cfe9e944db9249ea747466afbacc5177aedf5584c569b4316895ca3b6f)
(br 137
(pk 7 22 0x728ae6cea473fa0d9a41f105d853e9b2f398a43331fdae18a0c8d5235c693799509d38ba92dbe85f3c515eaa5c7675bd9e6142675dbe62b944a1b5f9cb17c537f0ddf75e430d09c2351)
(br 152
(pk 8 26 0xd25dbedb1df282c75fd3f51ecd11c932846a67f2ef58aa42610a5bbbe396b3acd013ef6e484cbbc4a1e93b624299c765bf16b91d22cbbd1e9319c04ef1284d9eb18604cef96c3b2dc7dc96fba4561ea4e25135566f993cff4bbc377e9523ae519418edfd60a4d1e319b0c48c7779420d923c72154a9968ef5f18e2d038ed9a5326e667e82d82fe8fa33567f52edb7165366aad820232627f929b2be67bb95f3a2d19acd7ea95da4ceb856281aeaaf1d9eee330085a6e485d7f59a7f6c995d70691d55b05e70da155f4985a468f66e3805fdbe656f0693f6497794c8feb7f4fe8351)
(br 179
(br 113
(pk 8 26 0x4b85a5baa5de64b9d47bd725c6cfd329166be398e664dddcebbe3b0987a4660bc73d838ee3f98f1ee753043c91ddbc6496c2c9622c08ccca39d825d75203f54c76ccd837b9ccb7e72c641ce8e3239e0e4aec969e8ce6919924e719d0ab301a9589dfec759779fa9b9b231a929869861d2d97fa6d5542a1746758894fe83cd06537d46385d23c91d5daa563d6933280f7a4db1c77eca6bfa3d8a0671c76931059202c0f2556e73b977ac4fea21a5275e20cee517998aaf2998a7a1323)
(br 99
(pk 8 21 0x2f2eab2b7243a4e96a944367d42d0241b28745afe169193606598552c2c264bc785610541859ff7cd69954a9870a9ec2674aedca8b0d49bf7e5eb9f6767dff439e0cde9e9d71bf954d036a44641b15f641bf46b8cd6b5fa3dd4979b1d20b754f4410a89a39fecb1ff5d5b5b91e7655af62c7cb4fdeac91f65a06d6dc46929b6e655998a3f8f53d02dec463eb5ae72ad1674f67fb8e1264e748588d2d8be45bd747ac4fd3bb7c69217f53d3fa885331dcfd6232c58a3db65ca2ef7f3abbefb1dffa2502efc0b2faace59fa1de37af)
(pk 9 32 0x3a48fbd02d8e488edb897d40b7b2ea1a03fae07894830b57b1d4d6b85df8e3605885768f074712dc590a3d9a0591885ce65ad9e6b75ac1a8f1db90e973b95766557ac59a6f9b2e7fa1fa0f2acea6c1d723ce3cb8548b03cecf65354cde7ddeb943b66af04bf6afbb2de943bd46553466e5793c7c06534baad8eaf0b01d568f17ce90a909bd27be06ff7ce493366d1f9e3f5fd1ddcb513cd1eb73ed1d43916254ae7b1c06e2f37d9942b6dcde5bc2acc039a33bd95db9c8f19b1475b9ea44642aed26331ce779dfc8696c80719a3bc809fd76936388cb4ea53a694d3aa1baafacadaafd95fd785a231a4c78323dce02845bd4916ea99426df5ac4a47578d818b35dcafebcd37934a23db9880c53e28559aed263311925b2a6977ac48b4f4fe42a2196b68319bacbd4771428f6addda4ca2b10e7682ac54c107ab963b8f73edd77c02514f509d466239691674a7a7f9b83debc652331fc8056b08ef63c11d5e79d7d)))
(br 113
(pk 7 24 0x2dfad56975ad1e7f16f7ecd2dc59baf9b5256c3416833340c9069755377c070d6da6c5d12a5b8382dc5ba1a42ef9577ae725b47a8873d586d1f6215f7a9b6d81d1742afd6948b02ae56b23cd6513fa7af63ed3fdffbfea20a53758be1b0b4db6d56df1f65cdd32e3b88e76fc7816b36c8635254998eb8eee3ae039ade39dbe6523)
(pk 9 23 0xeb16d8976b68f118b5d539d172b656dfc03b7009eacd478cc31233ab9e492ee902de7df1cf6223c09dd3d45db65a81d30e3fba447e7ec16b78f46f1f6696fbcf9c85b5139d0956a67b2f52fb6972f5bcade39bbfbad601362f66fa892fca9e9b7240bab14dfcbd9b8fbf5d8f118165a428727bb74ab89fcd6c79fa23070f3bb8ce31498cc165a16b14fe5d810ba6e9fd94e24653446af3f9a5ae27bbe6f04db5aa5cb9e3d995765885a4d9e49efb6dff4f7cbe8e724d94662316804868f7c439dbd537e42872cad70a9db53494f446ee37af7aa4b95724975356e9a7531ebe5b31d5f34c348b4554198a927797ea93b9d27388dd5ca62fd83dcf6eb2fdbf7c16a844eb9559995065142638ee0265c466292f4d754e757bf49258bf7c90a74a2c29b9d765dd35069ea15e71d4b4ccb50b5b219d49520429b2b145355b95526f4f5d5421d32eab1d326af6b96eb1f232918599))))))))
(br 36
(br 138
(pk 0 0 0x0)
(br 246
(br 113
(pk 8 29 0x2e8a3535d33ac1652c98acd19a6e62b3b4552771de1b90dce378154e39ebf514f6c0e3da2cdb0f12e75944f54e5b1ce58bda7faaebc1ee764b954532f775523656c05524f71c1e3be9a14f45673b8a7d46e00a9a5b32b7496af07a3d6429c31dba9651a07df3afdf58551198a333baa46feabf43389952315103359074dc4863acf5af59a2309abd527e288ca1d316face34a4d36defe0989c12d1e9719c31af14463be8d7df5ace7e9e9739fd3728d82b374cd931449f5b7d670394407bb14d2d4d3fb043b377da34fba23cdf6bd4f51a518828efebab407329984cbdcd11e1)
(br 169
(pk 9 29 0x4f4b52d03ad23b4f4ca75cc72d477d78536618d402a698aa3588f07cf584551d3f184d7196f9fd34045aa08e109ab5a5c5519dd296d728d6da2edf1f6d2793580baaf44c2a85a8cda51716a9b84cab10f80f2179427846e79c3ae57f70a5b5342649c4e0fa6c0618eb0dc6b19cccc2b7d132aa407a60ff1d29ee110cb64f4aa1d35bf43bca2a686e35bf96221d88ec7e31013f4829d931f0874b286473fa3c46fecf43226de1d075d63d7ae8b8ecbbcfa1babec403977abec618867a0f90f94e5df4d8de8f5eb3c4c551be34327e89c2d7fea85aad3846c6f09a1d2c9d274e7a4b7be5af55cadb07c96c4eb486d4d3ade45a7e162e91df2016dbd5b5ba9afd04ea23a4270fce95416f9a904eeaca1f9be34b94f4c16f09c6e365360b7c9dee2dfc2d3cac14f728a33078095acfd3796a18dce7b1ce50d2d32d86e75b298e64f30a5cc30ee344f73fcf4e97a0f865d)
(br 99
(pk 8 28 0x7b3aea8aa3bc5a1f75405b69eb7c768d154f649e3c93f5eb31fc97b2d84c58f55c5a34f6ab1ed6262a687fa5b099d637af0054d3ae9ac5fa510fd535e61bf85b8420a0b47b6d6b4aac4a28d47309d3c7fe816c7757ae137f477ba309d8937ca2133f1b63a75c8b6f87fa5d822a9fa653fbc8fca327611d84c4e09cca71663362c7c94cf64c7eb6ea7a7b09cffd50dd56476f84d84904ff5ca1d42ed874fc0b27fefdeba9b7129b0f)
(pk 8 30 0xa6cf4ea8dd2e1752d87fbfa7b3a51e9b0e9edfd3fb0c26af4e929afd0edac3b56438fb17503a5bd58d23f94cf1d138e4d53510e9ee24139f9e5fcc756c96bb3d83e1b84ca6476f88f7ae52d4b2fe97b1384017b4f4e90ee795fe61de50dc3afe2175a9a330dcca535d7010b5d677c333f743ab525d8624867f199ed4486266138f96086f1e37474ee6ba1188630dd49e858a61dc2ea860e9b0ec68628e1970a5b4f7acde6eba8dc6ee11df2ea936fe1987595d5829b29c4874a6f643610ea886e13579fd1236615aef90ca21b9fb523b0f30a88b55e35ad29386e022a963d506dfdbaa6aac269b6d81dc6e505ba985b6b4b3d5667839bf2772baa6dd53f9d37985bef68b0ecfd55a4ea908d4d9ad13f9dcb5329ecdef2b13ae2730b7c3a273f7d))))
(br 274
(br 113
(br 170
(pk 8 32 0x12e9c8106aed555a2ad94d1a4bb3868a04ce39de923830ed19b804693249c15260168d35666ba941efb0392d1100a8c8b1aa6556eff4a8048a59cdd6e8d55c72471a5557a67d0d24617b62058a1334446b70c39ec1f0dd828d213cd0554932bedd931477ad21b84c27119bdb2328e48b24526950688b0f70ea57774403b62bdceddb72dd2cbd014701fec79e8b34c54999a04c9babd11526471932aad4447d4b6bf5865d13d83e533e91cd9588cbaccc32aece7d12984d373451649cd74ccd7d1149623c5b)
(br 74
(pk 8 22 0x2d2e766c5578e20a43e2cbd2a8765b6d8ec1b0f156ec92e555a41cb12f8de9707ad29b8be8f6e8ecef21ef91e4b86953c7468ecee9bcf4b13da2d124b8e93db15d99a3d1db6c8b058f60eaf079699b2bcaa8f31e5b6fac99bf626e9717ed2765c5af512861054b8baab455478ec952752e8f7571bec367b5b8cf34cddf24ee56d8ed8ee33a87a25c3d58764170c6f242aa3d2e896f92ef63b46abcfcb392d52cd01f446757)
(pk 8 29 0x1443102c274337a7a8054b62a8ebae71dfe9b0ba25923bc2ef7fc9652a5aa0dc634d0d2fe32e88ce58e6893627eaad02268ae2d56b34ee0fb7fa6eb49d91de530c3a7a33ace7f68810fe6218b290ddc7786e13a3d6768aaec517a8f42bec641ac1927f0c38ef3786ee8a3392d9ab3354047e462c4a2a655804037a3488c7211999c476a56e629b9233aae1189c1881124c5944afb57a6dd14673556e0f977bfa6e49d11deab47e1b80e27d30b3c960a556e23e190dfafa6e91c34023af6ab8a22737cfc0b4b0db02f6138fccea9313f8ef0ddce298e9d5c91088aa5135d4d35555788c2eba2b051a46cd4a99a283eab5884e7b5bb052a18760a1746974519cdf9aa6b447e9b94d3324a6980bbaad0fcef3a6373353d11a6eab47e7f288d23bc73bb8cc3768994f3a68cb6295dfe13c5b)))
(br 99
(br 137
(pk 5 14 0x17ac518fa48e7f356c037f1f9d09d36c106a14a213)
(br 169
(pk 8 26 0x49cefca20a14de136fd0df1e18128671c96e92a6b8f57609bb62b004d79ecb83d27b8fc52498f6966bf80527e52d4e88f38444e11a4e74f8446611da4ebceb7c760a0fba46b84e5ee14d9d84dd41b80fe3c9db69a6b13b2135c509ee3ba43749e1cb54d84dd5ca1e49d1cc3be8d57894ab4e2bc8084c76437f04ef50a52f54bc93ce7790d0b6d1a2d2fede160eb96d20f0ff2ef534a23bcb575468ec26df129bc1f3f1730c66c13baec0bebfd)
(pk 9 35 0x2f562e3299d3f4b149232cd16252ccfcbd9338b0a05ef92d8263e69678f02c6e1d4996ab14f43a3d06a3d61dc72e1d62793ae4379b06e13bcacd762581534e93f45f07d25be5886e9ecb8778712c305337859d4ba6ce94b6f2250dc7ee337ef4ac261fa9b099a29d92ef729bd6b07c56df128ef1fc9c16761daf0de8662aa50acd19ad21fe2b1557a0327534bd63977a7ab4a3d52742ac94b6f23f7b249271d44790b8d2f50c6907d242731f8715b3476435157bf83b767d1faccfea5478ec26a6e10e9a4c33ac364e131f8ed1a2b6eb8705abd27fd0a6af0f6f4fab17284c8b6084e512d51a9b02ffa3f02dfc5f429c382ced1c09f1c7e1d929b5c8be11c68ed761e9455ec2855ba4c564705af76cfeaf44ab48def696d1a6f9547fd4db22dc3b09fd0c3f74a5d4b121d1d26b9265db6497651e2f8ef1d7f23b2d93ca1c723b7ce5fe894765ec3b1a491b9fdaf3cc4af5d43a4561e88a4b2c4bedb9719b056e931d84cb523aedbe226bef5fdc23f0f)))
(br 169
(br 57
(pk 8 23 0xfd04ee9f2db28a3409f93f04fbeab4ca67a3d6e853ae6515b9426371cfd5575e8a6a13a55db225b00cf7cf587eb11fe23d6475bcb10ef09fca6d4d27ade3b0c0fad2e2c316cbfc2b1dca60dbef9ae9386ed66087ae52eea0de1af4473aab9ca3b1df30cdbc310209c9b996d22a86ec5b6ff717367284d1db7d574323c6e16cd969717d5fd16b2fd6127b489ccf591d3f0d9e2dfc09bc5d5a24fd58e0b31c4d0c5fd7aab9e56f721d47cbb16c3132ba6b7dfe67ff50a790132c37ec93ccca96c28e7b1c76dbe5394091952da8a2359618042607c686a146572dc8fe49f2c142b1c551692d9a8f4b83e764276b394762355dfd63809fa599d7181c478d2b1ca20e7b34feb95ae1)
(pk 9 27 0x3b23ebcf69194044d4ba3cf301668ccec88d1edf4d3bd3b244a1307c253973d8fd6cd09b8b2d2553cf8b679f7f8ef0a0f2d2d992094ffc9944eab40edd93124fe4d9016d3665754f619622d016f9e727b2774c663389d0ca26c9de0aa65138ea1469690e8fc766ba3d2dad3e76faae66bb2de09dd68f125d9869e8ad324f9608dc2d4d8aa0dfcbf803e4eaf2dfefea5cfe62ba6d13c969aa16eff356808fe73adc2ea5d82cb243aa25a716d4d1de58a1a124a9a2d1b8845aeaaf12a9a7f492abf433d8f275a43be542bc8ef2156b079e4eb1d2d84dd233e481bd5ca513acef72690b0c65c73abae4932f4d1e3d19bd675d884dbe9a6dfeab4273f9441e8dde42e8ff11ffadb2d279e2cbbc26d90e84ec7429f83fc743ae9195fdbfce73ac84bcf16b0a328d9cb1e1ba1b1ceb9cebd3c908aedc5ab957ac166bfa8f4707a2b47bfaa2865e509ad2c5b3fbfacd3348ce715cb647b1ca203038351a6f0dcca6b80f7a0f5ca3f6f9d15eee1))
(br 170
(br 57
(br 239
(pk 7 26 0x22d25c39452eb1432cbce3a13ab6230128d09afeb6d8e1178e3ec9bc92d76feaf5b63f0f0fb7a932ca3475b6abb1dfd514b774de53fc462aa5963a254af38381e6ede8ea4d8e86ebcd31cfee307c7eb4b7d9e3a5de9feab03bc171587d0f333cba607811180d2634a9a738fc568d65)
(pk 9 27 0x19e927b72a5d5613bfa3f3aedb396bde72cac58e74d9a9772bfaab9453ae475e9fd5e678d965121e19446c14f77d9e4b51f35cf05de72cac51ec77b2377a241ce35a820a3d266fdebe8ef46b958eb179c458a69fe9e9a0bb602e53f8796a3f3a51f17c7e1b25b8cb2e52aef526fe96a1358eb179c3b25b5344b94263f5896a591d0fdd0cf45ef84d2ddebd3c1772bcec771675cb52a95ecf42b8b28a4d1a7b6dac4f05c265abfae52ca5b1fbcec7b4874acf39951eb331407ad50bc92d955eca2489eb06ed90771d1ee3155be3e839ecb2e5458ac7d11b7c6c96d9ea3e6fa2c46b1638adbfde70ed7a1b2cb1dfd3d83e6c87ee8caf25153404467b558acbbead811196bd567d4b9fd9a1b965c3b1d13a20ba5aa50ad12c7c14780c3e9d011db6d8ef3b876ff57d98048c55d0b7ccae714d73ba78b611d9c73a3d0acd314052a2d52913264f747ac7d60982f9dfd3dacc46b73a0adf73994eb9379e8afc80745a8fb9562c72d5e770e2b2a90ab928ac426dd2d5fd60551f6db955e891f965bfd8ef3b8715da479fc9950a34b3485c3b7c06028f52b044673977d5a05b))
(br 225
(pk 8 22 0x84561b03d6a07f2983121bf9eaf158e87a38fae714dbe6fff5561ea5cb20715ee86e1fb6d6b07d248e133faac3d2d5be433db1c1d76feb94b22b4599e89639fd0c0da6b02af4e985d55b5e75c441d879f51b67118ebf939d94d70f6f84db65958f9bfe703bfbfa972ef0f476ab58b95d2298f72381f5e927286e45ad6070f6197a565e8a78e8f068fd9e5de1e8ac0e74b52f6cc1f03c8b3a52e5defec698247478341f59a24b22b03eeed3)
(br 239
(pk 7 21 0x430a7d00edc43266786b05a268f93c7cc71b3787a47729648fa5459567eef87516fea34269452efa6f9f965c563ac43d33d820d49a9a79c8cbd1ebcabcb23a3f0fdd1f41e8d3d9254c0f75c414bbdd79a2b1268f72a2d675ea249675c8e666ea94ebb0466935d80d56b0525cd207f29fc0faf00ece8888c03e4e765)
(br 253
(pk 8 26 0xdf1996a8576b159dbfc13638e8fd7adb0f30716cb73aedfe67b343c0e0207ad744c13e80d8b6b3230468f42df738add749b8b57962693f8ce8888d4a955bb0582a9a21629136762d9ceca4dc0634019e7bf6e42dd8092c89a52de7a3ec99e7d13ae72aef1596a19866faf3012ef47eb34476c1479bfe76d80a9526233aec70f562dfe2b1996a55194cfdd1d638faeb86e09a1ea7afeb7e34bbc6fee838fa2667ad4462bf23977d5e45a35265a87a104adfd3d8fdbfcb2c7b485a9f43dd68f52a4c2d7ce46b31e70fd110b9de4373c80a5d9ee2d4d0f56242dfe16b62af3d94c37468788d941341b35cb2bd3d87944bd03b1d814561eda51fba16a74a3c1f490f0399e550091b72a2f6980f11b04045aa5f9d4a0e80fce6511809beed6673aacbbead)
(pk 9 25 0x2146e87f9cfa9317696c043d1c3a2bb3976a69fcb5031f63d4a19ee90d87a254dc10b57db33ced10d1e72d1a5569b22b2314dd6b163b6d6b4dd8b6cd6ff4687ae70dc7f58d5d7220b3d1e936385d158fcb50f4eb94266f1d2f60f8fd1b876c74ba9a0755ace4876d20eb3c7ee360a977d768f2d43d068adca5949b1caa162fa41530eb4b028353dc551b458af024288b05673f5bfc69716a6aad0378e921bace138e97b3fcb546879a26c86eb4bf8048cebf273b28b52c43cfd0acb5b585756159256a34aad75a25ca1367a1e85747ce7304036b0f56229ad67e9fc3dc5962778921e7f559d7534bbc7787a9e89a24ef965cb6965194bbd8e8d28a230da49e0b84c5a2a8dc7d0a675827b07c372e649ae1b0f5a5c62a9647d0731c35ca55c7dfe9fc0e6521609651d1651f5eb3d26597f4df134b563ac43d1441a890d9ae42cb9ed1a0f96a591d0f15eeed3)))))
(pk 9 30 0xe51d3a428a10dc4e1646e3fc3b12578ef905be5fc0dd4db21d5598e1d75b1eac271db04b2e57f5e57aec8134c44148eb11d70e458ed361d977f4b20faf5fa0166a6dfc37759229c6854e0a42ec8d2f630534c653b0ef5b7ce2db25e954bdb48b4d5cdc907c42eb9e9ec263bcb66edc26994e74ba5b3a46ef28a1869013291b05fd3453d927354c865c9fa3bcef923dd6370535e8ef1d1a41f7e879b21bbf8db9b890ef18947f4324bf45f3d9bfe416c7ea1d6f84c5f5a436253f4f2373fd797ae317d12135827f0dc778eca61367b78077b3b2f658e1b74c371de2ac6be962862f882ad2420faacd50ef1b894274f4fe1fe7e9bc3a652f7cc9609248cf2af07d1a6f29875ae2fa5b25b7c37039fc272d14c470a132895e855923436ae1ecbddf35ceb05c52ef6784ec73f)))))
(br 113
(pk 8 34 0x6286ffb1c265c29a66f578f4377a23b05c078d18b768523ce407be898a8dc239ad8c5c119716cadbe94d7b02e8a34867c14cd3300cdc01d13146634ac4ef2345d55ab38caee12f5e611afbff74e2f3744453e84bd13e97ae9b29441a1b7147a1567024dc4805dc45cdcdd32d5d828ee67d625b34334cf4cfa4719cfe7a472629ec0b0582985d74d305116500bb86f329ed82395d9dc675340807acf486ec1774e98ba6884ccdb25b8b3a2773adb2752a9957a2cc4aae3a1ac415f61b8aa96dc581d9a9b7f4dd5684f5218a32834a6a9a3cde5e8bac13117ad7d155a0466b3862c7469bd361bba28ce3359f34a6cdc33b7549ddfa0a66cdeb29dd373548c653f)
(br 169
(pk 9 25 0xf20ff94b44ebd013ab63e404cae2c3fd694f4693a21513c8fc05d63b729ac3f32f4c3fdf3aedb05a75d71a4f59afeba8ed6909ac5bc423799d1b0c1f21a6d2d88cc560995bae533436fd1b8e54c386e65f3b1c1adf07b34750cde3a51f2eaf7511ede58e6abc0d9707c55728fca23fca90fd6aea8f5788e14cf7933ca28ea5329e4a21a75d0c85eb57a3c7a1be3ffab204f95d4977eabe9a0d6057a6511adc1f0ddcae2d4d0c4ebf8fd6dbc8cf42813fbcaf51a65479ac6574d1a3723dca65349e4e9e5cb69334963b799fca57a4a2853aeb7535fd47aed82f33d01f051fcb51d46ac4fd329cb8297758279a75f9d100ac46442a2f21b9948cf2eb1053f4462dfc90ac1478168d88b7781cfa13669fcfde2c434d0ef58b7832e933027bee53fb365b06b74ad48d2ef0f96e1)
(br 183
(pk 9 26 0xe902c74cbbfaab578fdd53665ca2f9853d47234e532db1f98adf298ce9ea6d56749b8930bd86cb205a7e644e0efe2dfcc74da4e8d479fae275c7e13bfa7b75559fceea23af1c3bebdd4b23a217e8fcfeca3a70c32cb9d05baaf51204c22608d5201b1e9a3d673f402fe7760a1b99e8d13305f20dd87acc357009abd53089c75de4fdba3ae544b6d564729aaeb3912629b09bab451f9e7ac3f139fcb421510ced5239d73b887ad673faa4d211ff44b68582c5b0d3199d730988c96a653b91b0c8e8936552b386e7f5bbc75d85edf4e98d2595591dca219b57baaae1e6c5faaf72aadbedb7161fead9d364a218a02516da7ab2c73a45feb0ccca29a889c53893ad578d05be5fc1356ef0ca62013bdd71be74fcdb7b14cb51d88d9efeb94b2bd579574bbfb1a1d893a623650051fac58804b451552d32b8b4f447e70f9cc21b95f8e0b2c81d56579d75449fcf74d)
(pk 8 26 0xccd158d5c59dbe77c964273f9688616cc3370a757589aa3f61cd3b994ab8fa65c27b059dd9e13b1d365ed8967acd175118671fb088745f5673fa8872c11de2d21364a63afe408b399e85d50db8c7e333bbc9165a8acc312ea0b2c84fbe2660abd0c0e650dc8e57f5baa24fe8d1fd343304d7aa6a245a86ea84e1ba6cfe0b2cefb786ed354d85d517ceab8ec4a2136d8ec0f70bab5e5eaa5e562f61471c267eea1bbac046efd559ecbd83e0de7adf75238ee4e130ff4b65111e41c20dd878746c30351e7bfe985fc2d0b7cbac2651ab9d6f33fbfac122c628d6e91db63b3f4a6b1d947e16ef84c65c2abb78773d9fadd938e8c4554b6e2ca27f0107fefcd9a2653bba28c4553f9faf23f31de4b4b13ae2c8e516fb084c4e019be74dfdb4bc499)))))))
(br 194
(pk 0 0 0x0)
(br 138
(pk 0 0 0x0)
(br 22
(br 260
(br 113
(pk 8 25 0x1a214cce043fcee639bd1e6549a6eaf2ac0e25e3b870ba9ba3ca29b864389eb00bf84e0ca75be8d668cea96f09d36717d6516c9c513d6bd7ee7a543bf8f8698eb8456286df629aacd0e988878f4d07d56e12bd85368d3d2ab4746296d37669dc273f87f8eea26a9fbbae131bffa6af3dbaafdd4d3fa4eab0baab40879620b2a69aeb4781d0a77fb032620416e2db779ae9d362a6e8d60a650bab39dc6634bf4bd231838e133f)
(br 99
(pk 8 33 0x2c4a6eac307d72973f4972fe384db63b6f9d6f637c6c9ca23115465dd0ecb663bf90d2d9958e1bbaa13af21e124d1ffd162377b8c563128c9ccac2e2cfd4b61313813b083e1bb942696cb7c813e3b7dc584d5e7e5d82d26fea38218665c7578edd61394dea9fc62136f91ceaff4fec68ab3ab109f93fbca75474fce991ef5d43c479d1fa1b0b6e241fa5a5101867b3ac4e2a9fe6cc737a3d849793b6c793a37cf585d2c16691d5e617f751f5be235795b0b755adc5a3c763f09baef41f0dd1afe9d531f0bfaeef3fbac1f860061e11de5fb)
(pk 9 28 0x977f4ca3ab5d578b56ecd3bb7c0442af654492e766186effe9fabd53067eaaac271fe1df2798d31c0ecf75468dc3a7e797f0d66c8e9fcfd75c25e171c26b7dfd2cb3d76bd0ec306e266e9d8277f57a8e6399ffb87c2d8dc274dd69e98ad1459ae236e96ab3aa4ee693a63bd508ffa6521b0994065b04ca6271873d2e513bb44d759cc54354adde0ddb20dd869a168ba618d37406d13b91c04cf6f0590ebd12ea187ccc5a69d4d984697e9854d51df0973bbe3b4d9aa5101669bdeceb1bc1eee9b9facd11e0a37fadd71bdfc75e11d0d17088c043cffe4f2517167757b8dd57a654b84d4d44a4e7b08e34fdf44b23945821388eea3b6e23e793d72c28471e5bad4026f1e43b2db7f88ec4b556b7d4d06ed93ae8d29a7e678993d5111d0fac4b6b20faf405cbbdfb8b43a556ff286787dd2b4b6d8e3a270359af225919ae1d074311ef4c7f31f6140d977f4dd8fc3e7004dea6f9de5fca95d96a773f50c5a9fda277436f7f45a89c6c19dd6e93a8eb79d5946f0b4688d2df258bc83af43fe37f451b705ade373f8460d60bfaad833436e510197aca16d34e53a73d07d1efead2043b1b844f40b94af6566a9a771183f0e5dfb)))
(br 170
(pk 9 31 0x1ca9731d1a1e8bf1658bb2793b3c9f6373b28d21c21c658e8d0f8d9fdcf2e45b311f9faeef021ec43d1f8efc9b63b1f86d2e071d105154cc463fc079fa21f8bcd3f81f2d80f5eac78b3fa981b5611b78ebba7372d3298287d7df9b9cb505a62d4d907d1be66421dd71cbf67b2bc3d57c59d22d337aaca69e9ec5547a970488440ff2b4c7693ab42d3edce627fd6e79a152b5a63e1df4c56fec1e932d78a07f7791eb72d526a59ee58b5d0d2ca0a2c9a3fc8cbf67d211a5d352b1512182c994c370f33eedf65aa951e5ae24ebadcd7018d243e707a03fdb6c7e9e93dc654d566baeef1d998588787b5e32530ee5ddde96cde3f25d778aafead2c9bd61d8fa0e1e8cb6d2d8fd1bbe5e875fc94f3cca32f4c651699847df0706c8e0749b756b33dd70f55719c1036244c4ffe501aad1a972ac1c7d7d9d18e84c9fc1a609fd5ecb4d07433d639f7508844d90c3b04fe216bafa5ad30ba33a5b2d5670d27eb7d6963bf74f52e9aeb16dad35d861cd91955aad0bae9918e7c145daac8ee71a4c4236287391cdceb885827f55a2f4d513ce00f5e0138e1a63d56db0ec67977d8f1f3a8d58ff59e9739fad69fd82333ad8a535b21304c8d9b5f)
(br 178
(pk 6 17 0x13dd153545e42a77eb37b94fb2c99f1dd413a7a64d1af9f7fd3eef4f67def8a2cf890e8b6ae09c4cf31aaf)
(br 98
(pk 2 1 0x1fead)
(br 182
(pk 6 27 0x6f4b69e9d63b340eaf7e813158b60f6f88e2d5a55b5da1b269455727a53669cf52b39b262377806ad60afa4693ae9ba9a65)
(pk 9 31 0x6ba49d955f39dab4dbeaf2ef55b7f8e72a86c317d00867430b64d991646eab84e1547d4bab384e840464ee5a32a9b5688544eb863aca3ebef634b0539cc9ae1d2dd792ebd6da5b74b74afd34af47bfa9ea5b7532471ee359e46ef80f6ebdba66fb9da21ed95ad19b7d4d74d72d1af95f97479d3a967bbc591d891cea688280c652edfea8c72cd7c47d7cebbbc6c4bd7c36320f46bfaab3b03e0dd8e1edf0d964b47b3ab5ecf3eaad56b7c095f55b7c3269bf2e76bd9e551952d8ece29306a5b68809971c4e3a9d46b7d2f571d39ea8f59d353419fec642ea37aa9e9ed8b6af8ea97e2a3c5a23f8a8d19fd9f4e5f30f763fd4f55653557be79e7867bbcc73beb26e2432d8d5c31c1634f5d8a5b2cabe656789c21d2dbae4375131a263aafac7f994422773d20ff7f4265dea6bafd9d7168f613df11eb39e9b09c9eb7d67757dbaa7b3ae5dea94b613534462d4d99025346954a3427328ddee986b2d099d637ab5bcdfe1d0e83767dad4d56559558efba6900283d2ae1876ceb1f4f744b059e59e2c59402aadddedffdc595ac4cdfe6f402c68156bea636154f75718945b2609ce0f579443cff67d44a1bbbca6aaa515eaaea968994ce34aadc58cb7f9554aa8466cd4f4ee9b9d755afd))))))
(br 113
(pk 9 33 0x4b0ffaa3c468538a3aadfd51ef34dc46741e8923c3132a9aabc746c309823595108b6f54b4455419948de2c46511b5781c077557d5c07639d98e2714705360dc55a19d218ab5e39e3c364b44aa447f14755eb257c69d52cd5c1cf5effa9bc595e3d478ccee5afaaa4d75ed2e03b1cec8351eb09c21b1ebd5642a5a3fac2711d895e269b530c7bfa6bf839ef4dd076dbed1a7d1ce1b4b0ada6897afc706e221fa5d0a760d8c63c29a7746ac656ebd3d66b4e723b053ae7d79b8b9bb04a6999fd7a866ba1475beb5a4caf33a694d7d0d2ca8891d1ae25effc64653d257e8b884d468cdca4b9df5888a6ee7ab29a19dd74b1cf829d71e31bf14dd16c83d9a5370dca62598b9ead15eca57e8b747398bed1b673acdd7db44c4fe6cb052da9a9ba890d562623c24b613cd13727beff35d18abc1ac151a5fd5b84de1b09c2e9ce39e0cc27e536c446eab34eefd)
(br 99
(pk 8 30 0x3f65c26c2611d715827fdf1f8c2727663a89d71a03decde234b84ca23b60ed9bfca6387a7d7ae9ee3b609fc27bae375066741b1223ff4c71db6c7ee35884c4e1d05af5befed78d6e57ee2a9161bac41ee31af8ef5c59e3bda5f8a117c5139fa31ceba5dbeea7790ebfc8a6fe3aa9a89c5db3c9db04b18925cfc059d7f634af13938ebcd86b27a47e160b941a60d6c478e476f98ffd09ba9635e7f6353653552febaa8366bf8f362510dcfe161d10cf4ebeab7fd9eb8fe74b7f346a1485820d09d3757)
(br 85
(pk 8 31 0x3fa74ef3d92f3d063f57ef874cfc27e83a2e57a3ee4cf5378c3bbd6b582db1ce363f65d36eac725e24bf7f11c75b6cd57bab5abd63a24369b4b99afe69076358fc168ddf1d2d1478b1825b6201d4df37f51a7b7516956a68ef469bf3d44baa7b49cede5c5ac4fec76b5370c0ab9edb6086cbdaf4682dc683378ff7ca28975133cdd516a3c3bc261cf0ef740e2c4ec3b538d31e0dd472aaface842762df27163bc4e169f874e11321b0a897b121dd5cc2f209cec63e8910aaa8d36283799953d7e91eabe0a6c51797f0eb3dd47e8905b069a1e10e61bb11dbc75e466305c24609ea4af65194271d608df0d367eb8b3969a5154db96e361d72a5d5eeab50b4bda6bf8cb57fb)
(br 71
(pk 9 27 0x7119d0eace1a141a3bf15a28950ef64c27631f47b34597734afde5521d91b05367f3f4c25320fccf648c5175a7738ad4c382613f5f8e53a47418fc27f246b09d9fc13d487624b48d3d8fe74c7c2bd448fe9a16ff43c75964593bc27612344c13e09847f9846e1d3f3fbfa1e9b37ef83b3d2d52da6e109a582b4aad828c7084e2a9fc2e88d4419d48342e82d1aea3ba9fd821ea686712cd7b3a22991ddca26f75cb15497f4d289b2ab4ee6531d56e349dd40e169d4f71d9ec2752a6d080fc289130cd8e03258c7c74fe23f26fdd11e5a855b9638e51759fd6f04eeb6b817d57a79862cefaae4285be51c3f19e9a155947e9ad18f9f88edebd4287fe69b3a04f9e5147af55732baa87066e8b2de3714d6f7f17ee536582eba6a14854297196ec4b237f59a8f12ccc2df21d2c8ec1e8f5ae1fb)
(pk 8 27 0x3899aa46844ebad911104dbacd7e39418bb2dcd2dd095b652190fcca2dd6dce5ba8b044b5c995e48c0dde89842464db9e14861a7511674f3869728ace1311b049685068b2b7139cb0aaf35dd496f1d7a7eab9ce8d13d3f3a21cca1de9ed88f3609ae5a5a86faa793a43675d06e507e19d63a86de288fe9a4f4363717edefe2f59ee95a4745a7948716921caa6eb946e4688c1f1b19fca9711b28b7cf06a3d6b87ed132e88e0dfecfb139ed4d0768e8d3f53d09a5054bb74b25355bfa0f579ecff8461fb1b3ec74fcc147a6c273dbfaab3fb9436de89df)))))))))))))))
(br 100
(br 113
(br 138
(pk 0 0 0x0)
(br 154
(br 161
(pk 8 30 0xca0376db60a652edb75b3e81df67433d649ffd43b04930eb69c9ff0f8be1fcef50a86576253087ad7a21b6bb322fa938e38f5e4d8f171b6937d9d3a582ea350acf9ff3ccda74e6325342db6191954d0bea799140b1d3d204d13ebfe254f99c461cf102e2e79d0f7a756f855ba637b2c2fb1fb8d174b94cf61b3e9e94aa871c87a51a51ff1917c72b487aab6383dc5f6c2e3598fda37ae29452c19a55d868f6b238adb361d8f)
(br 131
(pk 6 14 0x15e8b9ce88e6d6970cfc41a54ca97a3d193a71597ae30a8a5c1c1cbc3d5c552bd4b3a9bce95894472df9b)
(br 160
(pk 6 29 0xf6db12aacc6517183d2731c8a42b7a4de64b195b80434e95d91cc715248dcda31faaab7f4792e59e50e9ffedbe0e4e834e936b9496bb238d46c859f)
(br 151
(pk 8 23 0x71b6f092d0b6e0252d0e392d661db49dcaa68d7ccde03e65b5a7c77b870f12845d2b99b63ac55ccca166d9b7172d276a9129bca9e34185e49b992c9216622dd27560fe8876b5e39560fb8db4b76d98c7eead112baa6d535566f54a485e0b7f067b70dd5e3eedb1c56a87012b490b87d175fa9ad159fec6175323b3eb8a9ad12f98e3625d00afeadc68f6388ed25a4db750da0d84d4cafbb58de414ab68a6ff54ea16e9b894d1eed23d85accfb75df02ffe56ccb88bc49b78670e88e332d59fdca3f717546705b6966dfe1cdb535be197fd7eb3da472758bba631f0e613f076674471efa9bfb877c432175e0fefd674924d35cc2b56b37b87728670b4dc62fdd0a3539cf9d)
(pk 9 30 0x3e91d5e635fa55ff5b83f0a734912e74ec4a24ac945277b22291d2eb715abf51615d379a9a721d4b6fe57e1258af3d83e9f49c4b0a730b599f6d64fe514792fa855a223d28b2e92d65f329d788937b3af0b6d1e0d258145660ce45fee981258342a50e3d9d958514541b8e08bf1ab551e4b713299c39d125c4b0ac2d791e1152abeeb24ba538926145e0bdccd14bad698544c81ac233e621450e74e58217a5c85228346439f37b19c961b68d4864e5510f96b25708350a3d9953fdf4db1bb743b661974bd70e8d9cd4b6f8e1d075ff854a9cc4ae1d6585a20d3291de77642956b76d8fcab7f3b20f10e8537e3a4dd5d50bdbeda0350aa93a3fe5959aa4e9fcb5fdd6cfa716dc7f47087731f4be1902230ed7bd72586c49904b22528aceeef010d91c17c90d2caa568bed17259fa2cd79177f0af50bfb60f859eab5a14a51c8686a5f24dcc2af5cfb6fa595bb10b30b5eab6d8e61e0abecf8a6965f622bce14676f835ff3f41f0e67dcadb0792d2717d8e7f3a42a0e1c58bad6f37d9f52f2703835ebb6c37760bd56df6d0b)))))
(br 66
(br 153
(pk 9 34 0xc73f88aea8d6ab37836954d59cf615ea976e6f5d88aff8d6322fa4c2ac7513b91165921b003cac9ea44595676f9d31c33fdcb8513a3490a0f5e86d2d3764d21a9ad14889954d37da44bd13a817f59f6d1bd3e392581d764fdeb1f74b491892ec92cfe236d87a68ad14336ac98e3b30c4e27fab442cf50bad175446df1aa7578e58e91d52fdc4a7481c55193648d15dc43ad21a59576b1256142705e3adea68a69d35baa638ebd9691d8d1d4f4c6ac9b6a73ad581d1a42e3ace1db14ff288a2feffaeebd4c010418b8391987245ea51acd509c17b452adfafed105fbab12c9d71d76354d53abefc29c32881dbebee534d268a72c1e7f11728c33fa5c453a9d1441c934d0e9b75f0a1dbb17805626aa9a765374912de892fe438a6a6a4da4afea8a72aba29cb7556243935642ac4ecaadb66b36887257e65535bcab2889c13c6b2c971d912eb5a1437245eb38ce5dfd5621ebedba753a535a55e0f14d649f3593efd1193f4e57c69245525294a69f6f73)
(br 111
(pk 8 29 0x52839bc368b9d31af088a851d9866e444e80ed51fabc644a5781c75cceb39cf95e5f83b7da23aee57b28338fba3981e3419c1c7e2294b85badf5c8ca2e639d894c2e6af0760e763c867f6eb6c7e8d715be7361754ff18fe071d4fb690d5e28cffd8ca197aee1dc6077dad72467434dcee3575ba6a92585f99c2b5d344b4df444a0ef1c2f6d9fe94bf1555e358cee621be92d521056aba73e2ff09dc4bebe37a638bf078f2ad1fba2738ba9d52c7317473b5a6e6ad5c77c1)
(br 167
(pk 8 32 0x4a97bff1177d9724dad764997f915d60cf2b1a499d73924c4e653b833beb7f9aa398925cb39c9ccd56ff75f1068fe6ba31f3160d41bad76e2575491cabaf57ea9114ee1eeea73538e71edd49834aba3877ffa1c25625b6c739af5378549943ffdba22835c69a56c33c49070a05d7a5dc6a47024dce2d57fd7a8956c8e35b746a13857a99be5ccfa232a1dd672adbabed7e9574c672ff59c3dd7a770e62463ea6a3c1ee890ba232c3acf8e1cdeab6a71126b1e6d717d6ff38a0d2b766ffff976adc988a0d12ea2c13525f9f506e99073e4ff5a6e611016a80e39471657ee20d54a9a5fffc6a8d1db98e26aaa4de80affcb8d74455d4c359f8cabfa692ee66f29ca6d7e1072cb3e445cb30563fee0ad6d7f056d6f4476927fe3d125a5578d218d41ab3918da976b44e6545)
(pk 8 27 0xc31f4a974454a83404ee3558740529c7b85d6e91d26850794e7270f5ec112aae609fcc7c29f49895371c9d6ae37b0b69266da701d37a51f42b70622470ecfa1754d5288a23bd19db072e2d16136bec8e0fa1c4e3da342717c1eb93f85e9f70e252d77a42b9b45f724c252e382f8bd4c537a40f7eb4443074b8bedb5a648cef6a1d768529a4b6d72df07b4476af3f21c698e771d9ac75bd88dbac11ac76de10b0b6022f7f0fdb415536a873d2df72a17087723287eaa725abd0a539930b6a224786431b69d0adf2f94a28adefe190fab05e361bc47cbf0e923f4691dff49a9d5ef6498660b96df3683d65f6039fcf7124901e267c92862751))))
(br 74
(br 102
(pk 8 27 0x923aa5193acf8a2de4907cde655dc457a28a22f61bceee8746d570eac93e37e7fafd8a2da1a5ad0bccae3361d01e19ec77b8ace59bf2c7c238baa2926dcd754ae2e61453ac285b1dc426adcddaba1c6873ea8d5a4a6b93d857b77d9572edb3f11c16852caedff11c551159c1559c3472e34380dddf3075dac7d06174fa8888ad690eddf66d0d8fd57223c4c71531e946473bd0fc732acf97bff2348757850fe243a05c2a25643f156febc03fe6643fe27d2adea9b87b85d0d6a550f1138d8f98e77a5c05fc4eb99c6f41dc7750b3cc72b12c4ecd87ed68e7e60f55a5d723bd629b0dc177e03bce2442ee5aac55754f6638a63debd43b74779b5370ba9b4f81a7)
(br 96
(pk 8 23 0x3a964daa1c435da8d39d6dd1a4df6c934491c05c4ddf30f737adc6ba3f323ce9d2c72c35d8be3b3683d575f87bb74c63a0f5606add6b5da4effa5526e2f325a16cce1fbde3398cdefb5c967ab3744af5c45f2cb8dd5b6fb2d343adcbb2aa1b7f87eadac7ca2992ae0dd2a59c4ce431ee1d4b663368fd441ee9bb56bc10c352affd79d28ac7c1ee26f448c92e5c639b48e63af4dc02966f49078de3b1abd0b)
(br 60
(br 160
(pk 6 15 0xf7534f944de0692e48c8dfc42add15dff3ec905d5974c2a8327cc8d5c7a89f9563bff1e21a9d396989)
(br 204
(pk 8 27 0x1ad63e0265c8e938d543c31d67ef41e4fa15b7f6259f817bab490ee48607b724d6ee2b486db4c7f31cd8f1e4963248fd4c866d51295c4a6db7fcda1b5f81ebc974f8fded125f8d54395f6e329544b5ae243190cef8e5cb37c34670125bb5d1cdbebf49433db77cc89328cffce2898f3a05837ff035c6946a3957874166d35ae6fabb798e60e7fdc4654aa6711951a7096e63f328ca2ee357)
(pk 9 23 0xb03b1ce6db1d5da5d288ae151ce14721cd395e6aff8c8ec876bcb153eef13de3c96320d4667bcba0d4f1ccdf1aa98d6514794dffad67b4f85407651ca24539caecdae550e1ee8fe25d99f30d49ee654d0f727bd28e5b60b15a6ffabe5c43af7da5cde155a4163a0dea28a5e87b8ae7b63a7bfe3da8b6df6b72dc1b7b2395e7b830ba0f92c7b510a96e6705d27ffc1bd44ff13dadcd608a8549837abed8e5ed3aec2c357fd7a6d53aae9f7df987439513543a855b8be9221c9ea68ef13e9708742cffa4887478d66328cb926fc8f27a94c70b19d2ee679a954d3507e283db756ec9b84c6ea6f23d443de168afb1deb49b4617b28ad2630debc4be130f5a68fc391a94545d4a92e23235a3d3edd7314cc2739f1b4e7d458b9afcd531a96bd69309ac516d8a8c78f7b294ce27e3ce6b4e93527224e5d93b)))
(br 78
(pk 9 30 0x88945e6bd03a69a2ee53551ea70eb83e3517217ddc2a5558ecf551255ac31ee53a74a974ba888a356ea80845b4197aaba69a14aa54d398d6228fbf16c42e2df98fc7e243e29eff14b566b10530986dd2e50e47038c7a53b8f0586cc69355c8f591d79877135e17a6f1dd2e2d9cb31a2e8d316a91ac414b274f7f98577cf847c6bdb7dcaa54b87f9ad11f1a21d1185d5694708974bb135b563df546b2956f5ea725b5550200f86ad2deff318f637aae6ea3ce95e04415c59cb8d3090e61b12369dd53183eab2ad5fd31cb37eff37f9afde3af138248895e655745c169f1ad2e57accd825d874a9737a981df66d1ad363a9f1796e93448f6de46d398c77acf4d16443ad22b416b3ac47477baaf794c6b55bbbc473682e9536f32ae9d4d4fc0291e03cf94b4eb4b04a34d694a47c36dd79cb35487d335b2a8d2bcecaaa9e29d5a534c7cbd4355fcc3e3a4f90a555925d3e4fd5a6b02fab4ab67dbc5937cd982a9ac657a96ce07d2e52d7e173)
(pk 8 30 0x23c33849eab4c9a15e22a77549ee7b3f0ed8445968a1f9051ad1a9b1bdcc2ebb2a71fb0ad6974b66117415c55d834d74d1495b49b463e3b22cca62d677129e947b5bd4925128d59cc857395fe5a4889947a156fe654848aad3f4937b087baec3b7d06a7afc322a9b85d19c89ff91e19a7f30ced8642cf306a4dd4e277438d693cc9e7ff50f113a8ca22716a6dce2bcd575f9120e7d18f88a0b1da4adcde721f03a5ec7a39c286fb7551a1b8fb622ba5ce33e6319c6373287a52fbaac7b5deb1418ae85d3e0f98d44f33bc169baf)))))
(br 82
(br 162
(pk 7 21 0x2f26e8f4d8d312b74743b1270c0d21c1f878fd4fae259e3c6b37d65e64da183817f5038e5d372ac48676f4595eeec90f493cd54d8d4df0cb26702ec92a96ebd43ab9b60dc95363a2ad78b4c1bfe35478d6eef3962a9dd5e3b4e3f2489ef4ad26f22c6b53ac4696de1)
(br 204
(pk 8 27 0x4dc16c7b79b23befa98f371fe4e1bfe3f997103439867b42eb5b95ff0702c94921f137c7ab0eb687b3b7a4d81c75ff0112c78e2dfc763941a3c45e6d8f24dea683e6d0d8aacb31ca59bbb81692fdd5677038ed623bb2dbfba35a6953404ebaae9ca522ede72d0b9ed554f480aaca6a3d5674bd2a9d758894d492077e83b371219543bcd1105834dfd36832de9a691de355580a6f5e75ab8670cef6891daae0ba79992ae4adc673a4f3f)
(br 232
(pk 8 19 0xfc73e83ef65ad640f9ff51691f9d9c73a493b02eac596d713ec09360e5a787e1b2c24997693269d93b7a1d6ee886f9b891e9ab87f34a3c044e14d7f4dc33d2777d8f613aad2d8ef3f405370bac69c05b554d688d4dfe6959df697589e919cb27baf08bab2234d29b5e3dc2ea50099cc755c779b4af85e5c7a4d51a9f5c569b7097c7ab3af24339a47152994b25dea6861ded26c4f33ea7893a236e393c674dcd6fb1bc0c3d6d7aea3f4f579e6bda69bba25baf4d24bc9010f94d58b8d391e9713e1)
(pk 8 34 0x1a4ae578d2b4a1728add6894d75c2bf994d8116ff1ba720d37bcd1eb4a6ef48de9e0385f63fa9a2113dac405022a76889cfbea8f4d5a3dc68d63b3367d9290e9a1b994d14274bbdaaaba6dd0ba9bba294d805504894a6bf8d52114d8d575c55016ff278d50f44a3bcc35642f2e1a6045bfc049f6968a3556b2cee0f8b49526f0f869af29dfa15b56535bfdc582c044e53965d49ec73bdfc33c6ac464d1d1bc7bbd0876d716869e34b45371eebc658b35f6245c1f72c3a75cd579d5972778044e1578241f579825d90cf620227f4f8700e8a4e17c23fcd80f963bfcbd4f62de113e5c4f3bc4a33a4ee8aa6954bd63a152e6f16e43baafff66a2d697c27dbf9413365a4828e47fdd92186ad37493962116e95c12d356f5eeab7f83eab49e770d527b742ea34c9aab4ef8241f7b3f))))
(br 110
(pk 6 17 0x7fc7a40b7f91ead5a459fccc8674432dff82833677fd5723bf8fb16dec34c462d7bfcce6dd2956db98e2fba87ca7765766d535824f75697fad21a6153ea7e1)
(br 162
(pk 8 30 0x24e9cc94e34cfa4b6f94bbaa1d3cb21542be910e05f2a3907c393ccd29e8d0d34dbd2c13cc697783068ee35a0d1f88aeea5dfe395baad1d1e99524d3d1b3713cae3d3d308e1e9834fa5154b26ab380f93e4a87d1a65bb2b49e92948f9265a6cd15d5608d31fc198352151de0d59c43a6ed502a4dc5e47774dbf8fb16c925715552b3ba64f55a6abae53d341de6e2f10e9ab707a3d8eb4aae433a1d91a7568ef755365959c55354d6bcb76ff41bfeaba1493428351aaf3162292cbfcebba6b713ea54d59de634d5a1a66c178d2d74a1e16c2ea6e67057d341e3a6f4f9a93c352306857de6ba6585d54ace2aa16c3749356c40faad57e1)
(pk 9 32 0x3053508cd36b7fc35289edd476fa5c51a1527990dd2433e8a7d4d3446a8156c1ac150ba9a9356445e900744f48d26a93c6749e98ae57969033707b024fbd7d21aa3ab634d28559a8541abb23aaf6b6e87a4ad0d6ad3d90cdad57ef4a55f451ada5fa42ff6e93d126a64d1c5b60a00b4466ac37e98a574cebaf7a17ab195b93c3749c12558d152d583d1a6a53358051e2715c6ff4f9a99c322c6f48f4a19f31b4ce1985c36d2d356e1bd789e5934bb20c3803d284e6d53a890d3df6ec9d75352469391e613a89ed577fc460d6e8c9d70d53d6ea6a4996c146912cce1f087224b29f09e15249e0f8d259d0b763955cd19b9bffe95365c6e8e47b3894e1f07e3becda895048d513a35bfe0d82441407cd34d0d2671ed6e51613f8ed1a6d609a54dd5eea926aca75db6c96ab9dd7a4750f066914d34c4434dbe7b44a5c4f713d98b57b0488adfe477fc9651524a34a0d26eeb912956ff118ba338bead0d3d35a457689fa6c1a26b567a42a47b54b3f12d312594d30ec90dbbfd6e92bd2788735956e2d957138ae3d9166d10e670ee7cdff4dc2771051ecd2498d7d80512a6a227f09c370ba923487d5217a6dbc4a0b))))))))
(br 99
(br 119
(br 123
(pk 5 15 0x2b4fb8e15490175afdebb948e8317e2be3a0c91434baf5d5b61e201cfbfedf)
(br 151
(pk 8 29 0x493abf3fb1dbe0569ec7012107d5623973dae48b5bb7ce5b8b0deb9ad3d80d79bf849f6139abcfedfe308cc7d6d3861955f9d08e9cd621c98a90d8eaf3e8fbc6c141d7dbf10d39fc2d213ea793eaff5c6360a15ff8964601c2adf1309bf0fec9727bb405bad6c4846bf41945b389f0c8effafc2a037d9457313e0b64b155695ca5ee3559ecbfcbf25855d366a0ce3030ecd4fd27f5a01cbbeebcc2041531069864f31bb5567b01425fbf90dc78e8920c39c1a790d0afdb4c6ae993f72c27f2fd071113d0f1c424f5fe430227ffc63514b975a59735e15a70e75f67a5)
(pk 8 29 0x6f2ce15a025275b83ea50fc4e38ff181ffb6f04e77967f5cc35e61fea0f1d3ea75acc625fac572fd685e420be943a568379b755e625fad3c48b8fab672dc51ad2b31613603d6fa32efc846844ac4bfbd45296c39efe2e3ae41feb64cea9f49ef3f5e9c6b4e3f2ea50318e7357b8a510129b22c5662debd2b94752fd42fb082df783d270bd677143d4df5bcc059aadc9294a5c7fb0a54fe20f379cdca034fa4df63ac293c625e0671f08b7d84fd7adfe848d29d2ea3bb73fbbf0cea868e7ae5281c48e2e39fd09ca7eb18baa75d2b082dc718b8cd759b24a7219f38b8eb656dfe195b21020d30d853eb598f90f7cc2feee94a4bffadd18ffda594fff)))
(br 115
(br 133
(pk 3 5 0x12725b1c8497dfc3)
(br 161
(pk 8 35 0x26c5618ea549662c6abf28c4515528a419a501563ee8282d1163922432458e8d5376c6d17c820fd699a6d1b4ae152b46d9b61be0ba802fae069e23505b6c6215445eca6da271424b17d7e5fa8e188b4a7ae72ed9b44507d871b426a4e1d05ed9b7eb92f8e534da2f0aad87051a45d70e94861ee929a6d4185443d6f1587114e5beff848a8b760fd769f27c375a6dff615f9b59427b6bb4a227d349b2aa26db6c4723acda5ea69d1b5d2155115ff31688ab6c1469405245c50aa9a396325b1f746ea7ab60b416d7662c4fe2eb6d9224b28a4bcbcbf17e9fc57251416bb6d97fd4a325bff4a18a948ce2ffbadc5058177e978a92f1dd10fd56b754d76b2de8849e954bcd54bbd76d98b7b22aae274922b128ac7c1)
(pk 8 27 0x6f8fe16169bfe4f18fbb5aa93e5d9aadb888daa9ad655f856ffc06bb3a5db34e6763febb35b0cea890c56a95b42de230d5f361d8d12f06d116bacca2b88f1c23deb7c9ed5582f5c766d0192f08763736caa9099a1697fad15a75d2a02994424649cd535aaa361bfe2a0853e7f15867b1569f258ae115a15f7d5eb701aaa90e94a21ee234683c75825f075da7bc7f0fc2927363de8758deb8aab95764b27e5f7423b6a34ab3a236089c639d31a4e8307d360f4f92ebd3dc305695ff7284ebbe3)))
(br 117
(pk 9 33 0x2d60d71a491c48e11d30d13fab44554c5908688c62d46316978a885f40bb7c73aa38eb4e8d1180b85a6c27d31cadfb02a8d495ff50f52ed6bd739bec5f832c7d2c95037198ffd8628ceba7239dfd90e2bde8d37a4b09ddd6027317f1c1b0c8ee90c5868ee453ebfef64064b7ae9771bfa74a0c2b3e02faee90cec7dbb1d4461eecd6aa8d017da4f0d7622b0bfad6a9db44ac32ac569fd72310176b0b44a3114fa9120ed6b15494559f8854d386b75fd0ab8dc4da8b29d6fbe4193c2b42ac28eb39ed2eab0b1f470b559167b49d2ea2db7f8e69f0c869627e385159a8e912191817da4fbb5089e3ff3dc0ff15be7e862571bbbcfd610fd85fd56af27bcf80d291e3063511b4552bf28c453eb75b4cfebb45884089ea6f4c48a2280bb6436513c97fb2a28351a4c62f558d625016f9b45f6387a0f76cead78c57e0bdfc9f650b1fece28a2b4e6693e2b7b4834241a588c5f10e11ddc8bf869568aa4daed10cd4ad7b2231148496c7b73344246077a4fa6d84bdaf2890b94c583b97f68eb36fe6d818765f27c48b73de3b6c8b28a7f7d80d8476151be6c4a63f198e7f0b2894f726d31b7c8e27)
(br 74
(pk 8 26 0x1d403863b6b427c33b615ca02e31dace13e39f47d0b7b6df531dba55c6b902cb7db71ae4a2ba44d84f6ff66b65d672df7cc2ea9e75ff1f476976d83d0d63e02b399572516ec57eebb49edf06b553280a340deab388affa38471db739a353e9757b551fbb4370d359c9ec2da018ab88876ead80ba6654bd5c2fcddc292ea9d430ebb5a56f35dc46dc657727869872cf7ba8327afcca56911e21225febf3291c048b5be7465714907dff7aedb7d9cdd39f6886fda1dab80a5c5f59c2b7a4b7f512a7)
(br 111
(pk 8 27 0x14d059ccc2bf6d7da6d1ab5944271f475ce63f1f594cd2b4ff7a15a066f8d37138e384e5ea7fec208ac2bc709f6cdd3f9a8ae16f372ae4762d1f9166abedb648b35bf76578e77a9f6d0da1645b8df6e2b975247d90d58e734fbef09d2fc6e3555f994273a0eb2afd1a13ed97ae915bd75adc6e21f4ee348e4910e95f9bae3ac7c3a6fbe6554f3f640605dd976035f9d447ad2395c278fd27c746baab6159d5d80db47d3962309d366d1d7d8fb30ecd6aa8d751555d80f7c970cc75ac26bab746e8584e635c9b4e83dfd711fd971258da06df7190c77ecbe5f84e3f289087a0f4ff6b4e9019167f6108476191df6bf31ddf6dbe1a1aafc3bba42e99aa74c8c1a4f3752ccb57)
(pk 9 34 0x57a73bb75d5c59a514da7db54e71f17c45753eb1db63f1768351522e9b08fe5fd3f983151567615dbcc5a3b3bde98ebb032f4097a8dcd1074ef3e26e922573b51b3666b99d0e29275e707572343965470c45431769d759c071208a63a8a5feb5774d29afe5ff995b6a80b3155c08ca02a9ed4497e069b0d18b5db5a05df9c7dbeff9f491239b5575e8e46a8325b8c2865ab53daa90888c290a7c96476fac3bfe7d05bfa6d6eaf512a709d846a8371278b65e42e09ba4a94f3e6355ab38fea7af1f8630c65e2770d5cc858435355b60b00b29beac35c694e289f89daaa49d0abfa1ba276f1d86e355539c94f5bb3ad6539099404fa4b729fca2ad761c59c270139f317deb854ad8515aab8d226f6db0be9cc84570188454a7f5c62c05aa90f9c310b34052f1c8687d32b5586316d7f71c15f6be90bc613559ccafa4e72a614f7ee922d29cfe0fb54ea9ac4fe23f0a9dc354bd0835213b95a4a5e6559f7402dd18416a7651ab34ee749795c48f12131bd1097a8d1dbec5f716eb2aad27ace1506d5c8d0e9892f1515cfee983418f4c0b558523))))))
(br 85
(br 119
(br 151
(pk 9 26 0x3a717bae22f0d60ee31dc5c20b79f8f875e9c8ab12dfec0407df70e482f4945dc60f92debbacff0821045eb33a5ebb7fb4ed713a117778c477270ba62e4a73ac3c50c056e359f0fced0edec2f3af5c0ec312211174274de6318f809fc3af4a24e2cdf328ab301adc0384bfdfab02fbf1ce2e1de253f6a148b9a927a639e11091e382f3998dbeb3418d4f6b766a7c8b5c80de6035e1c677886e4f9fb1dbec21fdbbec047b1ec079fb585e0f8765d9a2527dcd8f242b7a613cec4fee2d6eafb53a48d45a3bd3cdfcd18b8712aac27b377dd30d9d73f6dcc3dad694fc43f1781f22cfd6b5e6b5b74555a45f11784c3f6539f9bc6b71b9a273c7310cf80ad2a76b5e6889fc06af4a8a82f038f70ceb6b69c3fc70fd3cdffb1ca8b638bea77314f5b30957bbc31435382f4f7e99eea637b24b7db8cde891f9eca28125394fadb489f6f9130c5a7722e71c4fc2cd57bf8ada2d2e2f81d69538090eee49f038edec31fc721f1a108b0121f1299ef66f5585ec71ff9fa723a0d5e63bf81a5)
(br 123
(pk 7 21 0x9b219de392dd20f0eb992d27e288bd730dacc6678efd9fce2c32e39e08767de39cb82634bb889c3aea1d1bdf31c1473f89d3fabe0cb59287361b716a38e9a13aa2bf010ecd9ade2f24bd79c7b493d4237f1edc708948d717304e9609c6a8e1d227c1073883c0f12711d496fa5d363b35a8b39b05722fba86d66159f)
(br 98
(pk 5 23 0x1cd1f1f5aa74f15ab49ecfd79ae404fe31f0c7c06894bd0861c4a88bfe519e95988d82cd)
(br 95
(pk 6 17 0x1cc94776e833d854044ba53f80e2724f110945f1b13e876ff61e76e0e7435b32956e4f79bef34a5fe91189)
(pk 9 27 0x2944125d9e6b4df3d86cede6af55e1eb389d79edf748ade7c9cd6badac50f8655fd30a4e730731ecc7f5bc6fc75b89cc726ffa73757da5896fb7f24efecf9d712a70c40bd3d84d456e2e6111d4bc3b036c23b9e8bb737d2c27e121c169d396f36289884b079f0b733b088d56eae7a5ee2e9a7cad2171389f66841b8de74d0a7c0e633fb083efb29c874f18854738dcd0cd28a0f944d307244da7817a78ed2a694684e92d69fdd15663559cb43175c4f25b354a047174a399698ca54b0d24b4af133c966b78ae5f1f2959e3a7c7d2f28a63e38b4f4fcd94a3dc3125a95089ff6155296b64bae69b189d34b09d3e3ab5816983ca8cf20d891bf76e5294a3a630781d8eaf4b84e73169abc5d346d3892458e78e34dba9c07e612e9545b1d79aaa9454a9d757a4a0c6207aceb28b9e88b7c0ea5759fd3c5f13e9cadb16e98f66966a5e335459252c19d3311d76b4ad33ce94e3139f10071ecefc03cdacc36b907bd732d2e8b9fd7e6f611f8eb3d5f130c3aa768b93e0e8d57c321f4501f7c86f679f297f240653fdace2abd96e9cafb0183c6cfe138c5124a1d27c42742fbe3e71155873987713d6df25acd6711b054e7fed)))))
(br 117
(pk 9 32 0x4f4050a9e919c462f76a80282a963085e8fbe6fbe3e39e3955a6a32153b5b9e23fdabd2a25e9cfc5a63575a6501b8db651ace6f496f94d27a3809bf84476ffd88ec35b38ca81663f7a0f8fb1dc6af613993e9ef4debf18f8edf647dd31ca242035dbfa0b244dadb1da2e93b89b7722f8d6d6aacc7a757a546c74c50e8f06e33162aa4251bde9557bee1cd82f229b64b1cb866f6fa48ec169a3b182f11efdef31b7c83ed6e86dfc1ce8fbd7405cc66d7daf6181c5f2444da3a2274146dc4c586e0b71f0963f7ee8e93922bd6f90bdb698ce9563db90dd63f6117c9115519dda426aa557237d2d6b2112e9c72c834786b711eab4cad95b1595123c4830ab54f7ffc077a431b9f2d63b278ef42ea3eb159c72513b4375e23c321839dac6435ea115fdb84eb21cd81203cb80e5f145873c1fc45846b5594cc6a92113ffe513ba6e9e24fb2181cc6c7b713b55)
(br 112
(pk 8 27 0xc25bb0a7d0685daea3128c9159ccaee4f493ae951145ab39e6da978db063bddba6cd0eb288716c6d2163f687f6b4e9cf10186a66adfb49603661c73dcdda2a0ce8d09ceb05670aacf74259cf92ccc2e29234cee650d7caac355e7c50b74538b4ebfe4b2105b6c05256e620ebf9454bc164f0d3216facc4bd6ba631f5bab6dd0179a444ff1151940ef43b5714517145873d5e7f09c4fa89aa743b5746a4ace49733ae2d74ce27f612af67304f91a8b405d34ab3cc4cf0a922e2b3f6c2b55)
(br 98
(pk 5 26 0x3d2746be6d6b884e2d338beab88aa71550a93c8edd15d82eac74492d7e51a5e0321)
(br 138
(pk 0 0 0x0)
(br 105
(pk 5 22 0x6e9bd0a354d57e129a273fbb4a371493ba9d3e02b3a0c96f642a89)
(br 161
(pk 5 20 0x111711899a2f32ddaae974ee156e82f51ab64b01754dafc858e89)
(br 89
(pk 0 0 0x0)
(br 137
(pk 1 0 0xbb)
(br 111
(pk 9 27 0x3a9d7bf17496745354fa16ca30ccf02d2c8d29a8d305e1a57cc86622595fac8631c20ba84e999c174ad11d9430e6a81b75a5a786557c3888674f88a423cf3d1ae8a8ba49aa954fcd05d03e5345e9e66f4c179a86b36ab30c95782ea3a7cca88d9816982d3bf869563b5a429f19cb45adf7859a73239221ad982c47cf63f680b0bca29fe6d49471ac92ca338ae6ab1c2d4f4f9846bf329a36cd7f17e1abfc33ef3cbf7e995ad6390816177cc4e216faed272bc73add9b34cb0382dd45f189d57a8e09dfd3fba0bd36338fd525168a9a888c4ee3f95cab6aa7c05c459447eb46bcc2f6ef54daec80a76e36d9668bb6f1c9fbd24e03b6d09ab30e21174e1c6c59c45016d6751ab2c473903c2f68a1cb752afdc6b469a4b582dfdec01e7ed64fa107e12fc218bcc71765d782081db608262eb97195b9ee769d8c7561b1c87b9dad546b0bd97e93bfa6c39af32df76907e6f1798c05c17c9355ba9f1ad1aed730e511213f4731cebefcbd5fee97a9f2897ae7e6058f7374b4b5e8873368ddf37421ad8761665873d555f6a6dc3a1b7df65df29cf3cc72d35607139d)
(pk 7 32 0xe34d710cfe6ff88a2bb47b431889d32dd97b0c5afeba8977fc4a0b7f4698ae1bb7dd50dfc5f0ea8c9571cd1847a63b6ece68e5deeb1c33c4a5e5da7afc0f033ad7a776ebaa249f3e5344e4b21)))))))))))
(br 110
(pk 8 37 0xf2bb0aa180c1abf23862d1de6e2a9eb3ad3c2b7a679cbdf48745688ad51aa1a5b99c0fb7a9c1cd7a8774516e72e9b5467c24bc6986af9eff2265ced7a4bd1529dda22a5c2a979db85d550f26252dc154be94c493230fe0c23f50223b751107c778952e9301855e6956ff768cea1d53e67d675357e755eaa55709cb2bb5983476a3e797b2f21c1ace7502a700c0b53f6f988eb75e914cf5ef90176e05f967bb5842753a5ce9e647f72e827f0b55112dc2ccb2993ede85c234f1f9245e76d49b706773ae02f32eacebf5354aa37fdaa9f6ed0792edb9db5e765fd6aaabd1)
(br 57
(br 169
(br 119
(pk 8 25 0x14ec7874a2aad2515bb7cebfe9873c43f48e94a06529d8065692201cbbcc00c97c3a8af5c872aea23071653e3ab72281aa531ee98e63c328ba29fd24062ba7cc6af109f86bda43bf59d07661880e4f3530a9511b715a3a4886f4bdd12ecd5e5fe2596b351c74e0873df01a7c073a2b4c1c72decc18dbcd8d2598690c06b4928b5730a6f8b7a5b31690bcdba970397efe5286ed201207cf009ea89f926b27ebca5a71dbd)
(pk 9 31 0x4d9fb8aa16e2dd5675a437610be068edd21288a2b29b0d84f4a1d7ad91807e60f294ac59d29fd5e138edb60f3b88a034de393674592e59e74da5d8da18be770183dd4c588ac72392c0f0a5e90b9e5de6b1cee42f3488a5bda71d6953c22a9f055709ba5115ba6eacf51c8b286439fd84270be9b217cfc7009d2950eaa99e0b1fceba439d382e34872f21808be4656c1e5a708ee68cf0b5351ca54da354ec2863b6202fcd3ac213a19feeceb5e3b88a6f3545548e7f7f585ad0d8eb04733e11f955ca1d7662d2ab33c9c9e4f4ab60663e098eb1f74f5a4fb5557850d1b6598584e62e1a6c9663f9bb5823b2881f307cf0943878b3138ef3c0b09c1e1b1d81fc2febb0ef755e296ce7c59c34f9fc76fa4694294405c367775bcb05ecbd717cc588aa1dbbd4129cf3d5e179fd0f7c0321ca87b8fddaab4629fe1bbcbf72883c2749c3637e1472cc7347118479eed6e8df933e751abf93e6b27fd7de90acf8d027851fde40f834a380e48124b2103f84c69f4688d36cd5cc36eb3c1c2ee540ebf76a9a0f3f8594436b9075c5f26f53656d4d6ee398e42771143417b373c07c28d3ac4e35b44e893b99d635caaf4d84f57b7))
(br 162
(br 160
(pk 8 34 0x2e9526e2df06e142ff16a5dcb24c6038e5d2bae3c16f372926a36ff529dd6e63a592e3d31e2d831e9b3924ab8a3d4a1abb0e4077749aec163585105c16e2856316e39548b52f18afd8e3395e68bef34c77ac4cb2ef4088ce7ebdea62f3451ef03a0d9e72b7c76315f8ce8359c7996536395bb267831c792037105f1e20977a04493b8fbcd1576536f866f9ac20c68cf8d60a4d7e459bd2e0d0db1dba2b6dba8d60b0f37f8c430b6d01c955e0822b1add52eb4ac56b8f23f1db663c28aacd4691e4aaf4f9d616c1216ecdab21252f0c5e49df59c0fea9b77683468ce7655e634f9b4e9cb57)
(br 168
(pk 8 25 0x671a92e7170c3ab3d6756699d716275e69f31894ac21cd500d65ef5a4cb318fcef3f40b6d9640eabaf4eebb11968b22cf57b415a9cb205cff58539321c7968e59f7163bcc1bda37c3dc62fa1a7fbaa74cb1658dd9294cb29894b20b0daaeb131fee4faae59c11d7fba1475e50c1ffbd4e1dbd4185d6e8368e96cbd11edbaaaa92a6fab6eb7ee2d0b36e1475261de200151f3e42a3c1cac4ffefd50ab7e22d4e3755c5e3752ba6159886d2e86beeaaa9a675c6760964d50ff669969bbcafd691de2cadc3f843394e0f8aa96cc7d60d39a6c11dafc0643c703f84c3fb86e8d2c81c3a8f4d)
(br 176
(pk 8 29 0x10c4f0aced0b1edd073a61ee301acc36150f328c1ca5b745943ed90e4bb4e53bdc22217752a0d015ba8b19c629bbcbac8e8f15117d5259c614a5031165b7a1aca91e2abac6b0495bb3ad5c8f53ac8e571bd6d0974e1a5ea1406770adc557b7069d10d4a354bb751ea7bd1d711593ca0a3bc968d235b64c52c31594a07476fa5cb7e9a7f88ffbb7417c548c153596e365ba949efdc6bb32942b93a72ddaa296180cd574c6b3b8c7c340756eeceb493bbb415f30a6b6348d0f21876a75ad3fdd51b2afdc6b754e9ad590b)
(br 105
(pk 5 13 0x33f3c3e0f038ecde035bb1c6dc2abaed1e85)
(br 208
(pk 6 17 0x56bd0f97b4e6f0683e7e071daf56f9e3a07e4e618529e34c2da1dc990a162157a1fdb309654a8f244da93468fc1eb3e3aaee3)
(br 204
(pk 9 29 0x38a9a92df1bc36c9a23712f69a534e94cadd52844a2dcd35555f8c5e40f839660241b5331aecc70725f944a0688e63eb304d16988e0e2deb7765beb42c0705f989e7268dfae298ebaefc914ab32381d1e230e907531d5dc93b0e587d274b625795f8e9bd1649bdeda03dc2d7607118344f8f01fcc74a98a6910ac6e48a7eb8ce08792ebbe421d9d1bd179e1d7129a4e3a57a76c77ae6d4b8dade7f0c79cf18e63c9def10402d83c907f9db94a9632495862f7afb91977ac4cd1cbea5de9732d4c316f22c1059256efb8b52711aaa803934d395cb58977cb70c2b29942274b945f4d34ff8110eef99e4a6d29aa53fdb01bd46d1d3df0c4adb9366a0c3a8d32b23793ab1e07f3e9ca979977b620b83a5b10e458858c06f52b1456fc999e75e2d1c7e3e4a638ac437ade9701db463a719f0c965053a52edf4f701a4a9ae5129bcda3636cff5a46e21dbd5c35b4fd527298ed8e252a99e55e4b1ff7)
(pk 8 23 0xdf71629baa4d6edf0d82e1a5cdabd197620569d1e0553c8f2d59c30b4e5fbca7dd01d695be127b90e3bbae0a964bfb3a690c06153764fac539cb4f01963b601d34375a74c3535ef7287fb74c7458b74f6d838b32e67958848701d27be0b69b7a4ff6d4691f62158596eea8d9d845b7ce50753e158b6c1625b342b235399fbe0729e3e18e5b68ef1be63abad6df6aae669ca79adc460d11f6c36bb865365dbaea98e22e3d65bf3dceb575e83c22d57d681d9e0f6fc6c9)))))))
(br 176
(br 119
(pk 8 29 0x23b7ca0a9524acb74e24b48842699711c5417e96bc4297f20f2d6864a0ec10d80fc60fcade69c47234754f0c1af20312b0436b91fa5dd21d9861d88035ba9fac074b21cd80fe442a7fa4077e8fc5f07bb562b912967d72b6239594fc58141e3a9771b75665906b05725696b22815d3a36180f360f1d8ef50b5855e8d4d80ba8e8541a4d8578a0d4386d670a75c9853f12e4d67b4bb750a4a146a889d34dc4525f062f8d5ebb7d11316dd0a8edca47a54990edc1acbd6ee28518bc8b512f3af2bc0c21b957a18c580e5ce94e5bf925bd184ad4392d24778954a9b6f2b6a71fabd623b15536f2ed2c9bf35fd)
(pk 9 30 0xed2490a577a4281d360f46aad435380cee92160361677851f86847e479c1a6f885985b6c0e489b6ece93c039d4d855e6ed01e697a05c29449ecd3da6d2cbb754711b63e12be445b0d370ed689417b966aad97f81ae157b7d1a3ae1d372b49ab4ed6a8d61a98a6cde3f7101c26f2a166f3541edb71b7c91469d1ac7ec39a18bbdb9441d376e8d60fa6d84da3bd56af2c81a5adf3cc1ad570e7905c6bfaa7163fbbd403150d29e77eb2cdc49e512ae59468d5bf76eb3b80e5cb7711d70e254b9442b0b2cf341e5bacd576da5c2b0cb70d12f7b4e6d2c80d090b8271890b9a7862518f9fdba971c9d2b15d8ec8e07578e1cb3d69fe9c16229eb82e19da8e57db80cb3538af6c471529c1ef4255bcd81a0b923d945a5c9e0d58a4a0d5277189097ca26dac97a5ef52897b0c5f23c480df59b1121b0dbcb78d10b6d290d4e157eec207b6a944ba969ef40b473fa426328834563f2f97bda05c294a52d3bc8edbadf5e97b855e2397c5ae297ea4dbabb5412764f483edd25b8d7a2fbcc929c1675120fe9c7435cd618d93))
(br 92
(br 168
(pk 7 24 0x7f5bb2efe9d80c863b660724db4862a47428721ac15d82f42a1946b7e24bd3405f7a740e0570efda4e2c62512656f35bb74c61b3b7f72de7f94db32fc547ff2bb11858bf254bd5c9b534465ec7aaeeba729c235350a6355c0634b0a9863e59abf76ac81a5350edd43aaabcd2eee60c4b55)
(br 204
(pk 8 24 0x4459e6223f1cdb9342239c8ef19365c8ff26781e1493fe8364a12edc4b937f59af21628d34719327a9ab77f2dcc73fbd13c8edbe74d0d1c867bf7921b691c934f33f880d43acd0a7702c878efdce901a48d237ed97bbe773ab9ea1dc6dcc759b8b3e3c2b47a6d4d1157a23f136a149101839d6088edd069b566853fdd9e5064246375d738f6885c5b443660d0ffac4f351267e7f3921a89c70451304fcff4d24e6d5277a76aa18c48da3b57)
(pk 9 39 0x1ab74a9461dc9cdd499cafb8d477927872ee0d4ea2a0960bcc34d7ef2d545142ab8844e2100909cb55c35634bb22514d9352ecd1fa6cfeea8bfc31f69a50dfd02e9c5fe96ab96512152b693472dd3cb7a696e06b30d3c4eb5bc79852676eb41e1d98fbcdaa3b24b77016ec91d7ae2777f6ecbf7f44493cb93dd5723aed4d1d977793f868539a527da860d27bf742e49869c324d51f9ff34514781145766fc117eec8c7d1160bcc7e7f1cbca6e14ed790127aae864af61bd2db057bd674bd3710e119c6fe122547acdff2636aabfcaba0966a5c4a64d1f8874d9ff49a4353b04371544ad547483542ce91e8404972ad5a249ba72aeae339d6b20172545d966bcaff09cab7f10e414ab28964c9ac221ceb93ce5b5576925aabb246034847ef6bd42b05676f827a89d0738fbd412712ccd80ec66d26e9c633ae9c36d3efa8264c6360c496f57144fe4be3cdfe33680b89641ac71f8f67056e4b49a9c0edd0eb69dd57091e58500d1d07273ad4ec62730562aba142704ea2d69fc9e02f79b5d784c11fedd0b76184c64bac6a43e42889d24eb9aa4f7bd9a631a46aa1236ab69)))
(br 105
(pk 5 14 0x33e3d8e7b34eb36eaae6a36cb94d711f8551e2f3557754a241abb)
(br 189
(pk 5 20 0x64b866f62daae1877d2eb295267228d574886b66a93b624da2264e9a1add9dc3bc42a0d)
(br 81
(pk 7 26 0x4b6e93c87eb9dcdaa680c3cdb61c9a0d677f43b76b303ef4f36115554ad662cee07114974e5952aae75c481d1c07850188e16b38ad244ee832790e4c4521d2bfa01d990eec9303891bb59a0ce92686bd6d2c8db93a755d13be6ae20d)
(pk 9 34 0x5e82f42eb01354962d5991c72c56aba14da5163b3d1e892c80fa89fe19e53ced9b4688f636f59cf2273b48daaafc622af6e13a3d12e992d2f118aa835280de5088407b73cde64dec92d52475e9220b0eee894b2792344aae2890bade44a2d011396e93850b6ce50e6da70f0c6a5bd44a15aaafc9ec7b32872dd5767964dab0e8947dac890342ad2071deb391d66af55a97091e25e782c6936aa44b8531642dd245571d23b554da9a12f755b6d816062290bccdb4893d8b603c789ed550eb355edd12430e8580d8485ba8f53b557f513260968e05265931689225fd5244cdbfa5785801c39f1a49b68974e7f40c276ab4bbe6acf43468ef2954edd1b2d9bf7c1ef64a311b1c06b3a154e157986ef798ca579f594b7aa2d86b61d25aa8fc85dc4d84e857f96e793a8523f1068dd19f4a01edd5e3b46a942d7a028e5196446853543a4470adecd57357106dd80edbaf526d135631ad9e1a8b536423f3f88d85dab39853c960347964369ad386e1e1d61e276d2819ce896f3c2b721a7806ec0f8ebf4a517875073621d2bf9e6932330d99e74eab99eb26bbe920dcd))))))))
(br 92
(br 168
(pk 9 34 0x17e86e29f2cbde53614dc4a970d33b5467305e4220ae096092fb12ff7925e6a9a8fdcc5440726188568d7b4767c918f2394fba65128d830a1a1aab12388abd258e55759a0de6bf855d810e48597bfedd55c3a7658fa390b767fcda31d681593bd03687034ce49a5fc4046bd629c7b1ccedeffc0506354324fccbd0359804ed352324d4600a8c3403831e059fd856203afde5621fa88173eabb08bf59b1d76db15a0d0d85f69580795730a6167332c373fa1719fa65f92863c6dc179853e83355d305eb7e263c997b1e59ed1de3fdf9daa7736083442e7e533dbde596186ab867b1304230d02f39a06add2e39010abb84a858e48ee28349b74b4db895eb730369c866aa663a19fa6e19d077e6a8622ab2c29f58dc85c0e6d70eb174dc4b2b30a86d8e970691c4a39ed3e97f60872c15dadf0d343af2ed1d8d536f360c4b55)
(br 204
(br 138
(pk 0 0 0x0)
(br 60
(pk 8 30 0x85b42319f245b108ba290b7f48ce8303951f7b451a98d2a055cd8f3732c939208dcc27c38f07b1f341a649f58c5ba8323beca27e23a3fb4923175e79fdbf12685b9b3de0efdd249b659377eed7b3b88f767166bad1e71bf76b76dc1acfafdba5141b0493dfcdb2f40e28c301f6c876b3ae236e18a8c87be7585377fe425bf11261b2e772797a75afc1ddadf01d0bf78f0d41aed39919c42b86da3d875f345ffdb26e523f893cee1f86a148ffb26e479e75dd9d08d7a7142ffb1c8fed1fafcf30a8ae4ceb390912b0d36d4423cf1466c93bb54926da77a72ed6e5bdfd5c8f89)
(br 36
(pk 8 33 0x1f4a113e5427f133b6c047bf64c5bcd8b6228e86df48b34f1fe2abdef2390f775b74eb53067aaa0e4d96e671a61057d22b49118869cbd09d6eb8670d3029b8db4dbb61707895e43667bd9cdef154d41598aed6e3af2685b70e0d321e25110a780e1a7d671129cd77be94ddb73f34ceb4d3770627e33a5c4a6328872b742a1bcd08ed3a6a76fbd82658866e1fb990c6e034d254da935ba15e5c430ea94b8e47efa537535fcaaa5bf5809deae7127cfb3f716e98d7b34ced978087e629b834d1cfea97927eaf9a10f3dc52e54e69bceb0185335fc3a72ab90b826edd9da86027f4dd2f28919896e3aee3b82e9aaaa0e51e6223534e6abaeceec14f80c9ef362dfd3243189)
(br 102
(pk 4 8 0xeb1abe926e876e394b873d1536f3)
(br 126
(pk 7 23 0xd4399fefdff1fa55ad713a8342d8e43ae6b824923b3049fa5b589897f52479f6ea959a3dc42a5180d2f319bde695254ce3f9aa0e1aae188ceed9f2afe441de87f4e845b98b4f835e6dd31aae390c3a11088e66ae8a7f4bd3c9781)
(pk 9 35 0xc1379ccf2517fd439fd263c8fbf6e8e5760119c8cc1251933b2a97d221df91c95dd47db81ac1892fd6f4d28754c18ed2dcbf4ad981e3d3e76a228f932181d3e1a6b5624adbe5a6c11d4ea9c2a9f6d30890662c6996e4ffa45551d2aac7f68c4c221a6fa75a6f2670c38c134533c288f3383483f3319cc9f510a9845fb869b752afa48c5b99d5552eab5e9bcf61b60b757f4d02a31555516ddf2f1cb04a11baa1edc50e7422869fdfa5ba84960300a14064b279fdaaa721d6e908895b7470e6ec1b151c75a978e42a9b2e4c434c4224b5dd38315dead35550a91c9efa7fe49835d14422924f5d82a72b79f5fa248318d37ac85fe93f1de7e86e6589525e4c22073187ee6ed3f96f524a908aedff11884daa95d88469c3f1870150e9787e676094675d36894fcdc3ee1a9c8fbd28d6b0ec2869b1ca602feeb213698ca21efb4dedf4794495888a6eb790186a71c5dfa7a5cf327d870f7da84ac316e3d45561b754cb1469c4a2a86990cc57ef39e3ac5575e6d824353dd8cf8319dda7d2fe463a2988cea7a68c6e64a9456ed68949e42d5a73e89350ebdb92dbaa70a8624757))))))
(br 216
(br 138
(pk 0 0 0x0)
(br 162
(pk 4 7 0x2efaceb9779a2b8c4a6f)
(br 152
(pk 8 22 0x4ee534d4eca0d6711fd2394bac7c42247aecedd1442d52876ba28eb4c26ae08090a11d0eb70b0356eee42eb1496b584042193d0e834982f1cbf559ed0ba9a517f1d6854d3adaabf03c12304a11fb180b93e43a49cdf9e6d53b6df647a9cfcc616e7e76ac1ab7baf1d367f2aca26fa9bef080751230fd24ffe57f88f2b3f9ed4e3b710351e42a7cf14526a73a7d9d93de3aec4669)
(pk 9 32 0x1894c478c41c8fcf9234a9c67ef95453426d20dd78e058d8551233a5b18ebb534161e8ad820753c9cc65deb253b962ff11f1e596e9d8364e774b92dfd0371de612cee2b93e0baa2431a710cbdeca76d3f176b731f231d9e0e9d9faedbea77b1ec1c3a34c93e5126de1c92a7449bde6824372dd264742aedb6592dc1c979d0eb694f094e3acfd4e026f797b504b082c4a6df796f570de02c262fe3f87fb701bfe0bc123fdf70e9ab08b30a492c4060b00f85ec0704ef982508d37e25d173f0fe9ab9378ce3af3e5b3ae926fbb871580894cb045aed6b5cc9ce8c59e9715896acab32ca65ff4e0b039276d29d8cc17dedfea8b7eb5fb04a275615762cc9908b2c628c4bde49ab8a34f36613f8fd370d301bcdc3bde6355d06a71a8a2848c23d664a5dc66d58a5b1de81171625289a2aaea73f9fa6ffb))))
(br 240
(pk 8 32 0x26e4de49966a9f9fa3137bde2558837757b4594b4cedf231a8809fd00f6c910c4cf831928696e172dde6ecfe2567c4fc993d65125bbca27d3ef71653154fe85cd48518bb8edb727a3f357fa0444668a72d4d14ea2863ba9a6a9b4162532c77805bc3fd82b346d3f4498d5776aaaa9c6a5ac872e3bcda9f1fa9c06498593e84e3da24869546f555768d33754c3f53d37ac6d9ff9062a2cdb383967b1cda53eb1baff1bddaff5613afc43b55)
(br 162
(pk 6 25 0x47ac83c79a5e407eb7bce58aafdc8f75c90576d26490b0edd86aaff85017ca3bb70179a211bb6d62fa7a63b5bfaa259f3aec12cf5fa9a64d)
(br 189
(pk 6 20 0x9b68a3df14c3c593cc63f4932d377691e49e4c06076b5f6639ee7e92676770eeecc28f497173e23777b35a4d)
(br 228
(br 138
(pk 0 0 0x0)
(br 12
(pk 7 27 0x34d25b86999c439a0dcfd4f3a6557ee51669a512fddd336a152f5dfbccd76e108fe9418c483933e77609534cb29a1737c550ddef55d4e63147b4dfc29f66d5834dda6f1bbbbc3fd2d809420b18fded698dff48aa66bb70a5e310c3a499677534a6ab21c31058127c945d82cc552b3861c4acdf2bf)
(br 212
(pk 6 22 0x3546ec120b42e316794cda76928be86659769f02f3df6237bd5774ccb4312b783c5ebdefb03badca19bcfd32ca60f36b194f7e2ff0237a783b59922caee9a1bfb49f9a77)
(br 60
(pk 7 22 0xf7bcca703af51215ed0590b44b1ac544592a9d53b16dd14d519df6834dd1ebb5bb353c1c9191d76856d0576e85c21bb6e3942a3fae48cd75c921319f32ca6bf2b6cf718bf26a1d0d1e7486a20d0e89ceb4e75c73cd4c6353a4effb8af30698f26fef11db6e929f0723c8fed66e13abb97dccd9f614f29dc4b2c2fedd8a25de9f857b)
(pk 9 26 0x9331f6b54405a9a0def5fbcc31bdda63a6808177676c7ad6c155d4e5acdf58945726f5ad0bbde1874386ac1d82c31bf09edd0603713aa79fd6a8761df6d343b850e43404599aade3ca6aeddc18f9863fac6218705a6d506a153906eb2d61e7698a3d7e13b080eb44283c17b24c13b79286ef15576c5b4b61bbdea77b0d3ed09c9e92127dab58b2a26d53f14a6769daeced37c7943c28d576aae6d33dbd4e2d3eb29f048f53434c4a04ed9b96fe4cf2ca9a5dee99f1ef64394734537cef10fbc9e7687a17c2059bb6ea760bcdddf6085d6590d33b996f2740ef65ec91ee1894de6d7db198492de86abaa50b6fa48e424fcd00f6e21e247ac894b70b037349e7de0a9cda71bb1f4d5512c98eec18923caddac6a4223959bcbbdc3e19f5fe288d5ed0d30586e5342e13a0d9a4f2b7c40b9533b34721877d29ba5e311aa34ca22ab7506f2f79cb7ee530aa1709d088723)))))
(pk 8 23 0x95ed02fab8dbaedfd538de38b5312e4e166b55b5f85a6db289c9c7e66e9d8b2c6317c47f2676874c7b1491dc98554eaba193c1a07e1cdcd615397a9e13944eb9b428df0d24714213a4fbcc29642839dacb6b4eb638f2fdfdec6ad3423df6b34de7701cdb6ebb4de7c31cf9de1121e47f12fedd9e775d9630a1fe7eea23789dec513f7ddac9f768aa4f289fabf1f9967f4de9349f23))))))))
(br 78
(br 117
(br 138
(pk 0 0 0x0)
(br 131
(pk 5 12 0xb5f52f6bd0cedc23b4b88e4fffc1c83758180eb25eb0e7986ce2799617afca6dfa7)
(pk 9 38 0x6d4f86dc73daad063b3f98d3ea901c302d16b3817be39b321d3808cce28f0eb472c0c453ae4b3f90d84beb3d9bac73258da9e6b4967f57d98c57e4fe135bd335b6775b8a6b577bafba70aa955794405a729e0cc58ad3aeddad92a05d6761398ce75d3775a768a8759d526f188e57ec2f5d9e88a4eda6bb3170d8e43e289e0e97bad2259a9d877ef451acc08876f365389cfb5907f0bca2ed51afc85d69b5da5e2f927cf36907ecb444525bff4e6f20ced8f26538b77dc33daacc69f2dc8a39b34194f3648964fe3630cf9cc161cb9f28b3cbe85d27498fb57de985b4782e16734694450e979fbe3b7ecda071783dd06e8a314f9fdd63fb78ff84eb49c08e6a603bfaa28d37c073c3bab3dc31ccf7670050f3c6c733fb182f3980b87ef5fbb45559e6c769bf873c069f36ac936fb13a38a325acdff2b64b47114067dd88dfcffe98c077300d3807eb67a9f5a7dbf8e6fb6f309f7ad5a572e32bc095fbeb3876f67f3ec8b9d894dee9baaab00ebdad0bc67419cfb401df5ba0ddde96ce5a4eea8942f3de795ec63fb5ab311543a0cc31125d3de8fe0283714a65180fe1d68e62f53ace5109d567bc78f)))
(br 115
(br 131
(pk 0 0 0x0)
(br 197
(pk 8 30 0x429bd0cadc1bb60c8d9af25b99f3d5e8d2ec67a721de89176e89074d15ba1efdfd1774e82da87ff846fe74d1b3fe65baec39bb30639429148319c5af211d3fae87608fcef4aa9ffc12ed0ab21d5eb16434b1d2a70e69a6345cf3b74d94e554f3bd2585161799d6f3abfa7daabfbba0f343ba253983f9e34a5ce3e8892d0a869f316d54fe229bb4efe97ccd5d83d2f5b92cfe9f608e57b6b19e732870b3a2fbc8c7d7e7b0979f85d43b798171ce4e67c68f73676bf9bb4d26d640b8502e7daabfa8e287f325bfe73579fd3ea77f5831e1fdaaafc2cbdd103)
(pk 9 26 0x86a61e77676b679b7ad6234bde4f3851d9af13d0ef43979b68f67f15eeb551650c59a76eaf67ca760abd8ecf428c674a65f3753e761bd663ca78d237090d1a8e3ff4e79d3431d3c1af4a7dd37fbf9da62159b55edbf2476aac767afd1e2f29c4fd398d43a9b0ca7591415b4aaa762f9ef1dc727f749fc23af1c071e473cb091c633af3bd6094e07e1a3c5f6d8d68d718ee78878ecf9b7315b59212185a5d8eb247429fc768d4db6dc6059cad686734babc973de38f784e99e558eabdb7e6da3cf3d827f7ae972ca197c3a67e1165ec4af5d76ff9fdca97dd33d5e7b8f21cf88e8ffe90ef451a6c8d229baa6419cac52f61176e69e7b285a2bf74cbf86146dbe433f592c3a2ecec692cbba694ddd2174da2bf4bc4133cc31ada2363f99d52f119fd777a244677592ffe8fa70f)))
(br 119
(pk 9 35 0x3cbac3e3a07dd05188ad12a767c1bfa7580ffe67deba64bd9c0fbfa8e027f58289f315b6f7fc8e635ea2567dd06751c1447bf077fedd01afd122f185823a0ee990bfaed53b0542cf885e69f56c8a1bcc5d6c07e980deba5dff6e88afea15464b3061a7d0bba6aaa7b3b4bc5a02513f807be5eed346a9c26bd73047b873bd28eb48efebb4450734f0bd4f5b5ebfa03117ecfb8525acef25eb1d991356af3ccde2733c39e10a373cf0fbd971945dadd5795fd32fde4e8c39f5667bd9bec70f1cc75567b9531c4e63c698c7313f083cc6ab3d81e2722231f3a1d1790c5613b3d1d820e4aad6fb335693a6301c4efe6e8f6ed235ccebf20eb39fb70d22d3115993dba3bc267a118544fe634fd6c4a396c7731cc276a95ba77913f0bda03f84de6aa5dd51292a739f1ab0c74fe03bd1db7b5e2f53cfeed19dbae8a85de5be21776a8a9cdf9e2f23)
(br 131
(pk 0 0 0x0)
(br 111
(br 137
(pk 4 8 0x7d3e2b3d8f685364689d82d1)
(br 101
(pk 7 23 0x12aaf354877e43cf1aed6a78e3589fef01b6c363e92d72cdf0db7b4477ac7081f8d30bd986ac1a736d546a8b44e6aac2fe3ef0a87579fd0d76c7511bcfeaf5591cf6d54f273cfed08e56d559a392137944dae37da6ce65eb46184ec657843f63b4e9cef53639239fc1bc2f28d6f9dac376a92b9f)
(br 95
(pk 7 23 0x39cbca2e6d76abcfedb01a7c87f615aed47d7274073b22c0feae52ec6cbbcd2d6c595b0bcfe07795f8ff852f2efccf3cf073d39f68de80673752f8033a0f67a18067203a2c62fa80e9674d46e517c3648c29561d51579ccfeea03851817bb86398277f2b42b9f769bbe408244e3985214270d37685ef2bf3dedb550b)
(pk 9 29 0x31c3ebd15443a175a5d503894a275ef986ac8d12bb4a6511cd795f362171b7dec4b13c8fc8a203c385176736de16383c8a36dcdbe1605a9afe14d8e36071390c73bb74db4c8696c11c8aaf266bf8370a5188a03deb764e75a1876da85114be36bc9cdda7b28b755ec6394ad5e2aa176f9edda75cd944fedd1790dca0de10bd5ec176fdf98c26304eeebd1850bcaa4a28d09d47daaa6f7f7479bd518ade3ed8e7ec8a97b09de50ab9354e686df61bb3081637b9ddb6ca37b39e5d8ecdf6d38a1e390731c8a3ed86540cbb3b7347203eb4df1b1015e476d55a2c68d6f8e42cd682fecdb5da441b7329aadde80f071c9d3bd6f8d6b68eeec0bfb36df67361578d9586365aad843b0758fafcbdfb679232a1bc2ce672dc6247ec2b369d8e6ee5df29f6bbbd17f74105c3ee85e7b43355b4c455c9f7b673c7f33a1d2ed63e49dd41ce6864af92b68b39651572c13a7ca1d2fbd73a63637ef9e7b6566d9f))))
(pk 8 37 0x214ad895635ef6a6edf3cf083d5ed13a439f02c0eb256c6c3ac16b3a5dec9d55bdab34357bfa1ef066796585cc626ff933e34ad91442f9abcf69f2cbb93dbb7a3a6f7779aa7652d9cb63a1728def49d2a28fd895d50bc62ed3992263579fd3e3796712b3e17d9de99f0a21121bfe2fba63d12d0acf318d90ae9b7ceeb3a1a441d9f6fbcf5474e7ebc429be55dac2e992d5efe25896a355e396725aef74ac3b1ad54bb79139648c1da072b25b087d5e3a01ab0079f12aacade45e633f944b36a8c517469642729b553b919098b54b1e9c75bfaed6aabf6ea7ce68df3214aa90a5f2152d8e592797b660611d5c86cf3dbecc6ffabd574d9fd3ebf68a34b2eac759e68bddd2ca199b5b7598ccf734f84eab80d1c2cd2db646a7c1))))))
(br 182
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 162
(br 86
(pk 0 0 0x0)
(br 160
(pk 8 29 0x31c166d7d90cad4b65fe229c4eb04629a629527d5e64f6e94dca2d76b05768f296b6e2b7da63886a3dbee29d038bcb275479963b0351e74565fe6fb483e4957630ab5e2500d52f560b8ab73b8bd768d0f5c4dae32c81d1e0f1d9f10ceb5d9d6860b2d32ca577926d55c0b9f0c5174f8bc1b72fd9259b1a0b42f9b9264d6e49c5b36aae3ae53f7aed324a7c948f7532dca6d1290a359a96c77bb6d268a3ae5c1f5fd500b6fda6e51d84d5faec0d63b3d7eb7cd27fb58293369ac9b4e341e658758c6f533a929d543355375fb6def15d78763dd9)
(br 105
(pk 5 20 0x214569ba9d64da4b5b82aa7a6a1491bd4f9a07eed52abacfb4c6255ebccf11bb9579f)
(br 90
(pk 8 29 0x9f753a94d2b528befddb625f798ca62f755c60f679dd0a31f1d9bede3f1dbd707c368b2581f537541785bec8f3af552af3797ae23cf2f76ccf3a6d0189ef5ce5a2ef79b64c598be142b23d7a3b29a14462f4d3791d632cc9f4d863aa1f1cb45d0a8f798ac8fe9b3cdf0ddde96c377190e00bcacffde53a71298dd537b8c776914fef1186e6b00b0f89ee1fb4de8d6db1cbaab118fb8d0a771d95459a8cc590d2e77755e7c46b1151722e72e4c934b2f4e8750db4065ea4f6c6d8ac285f15a2ee23bfb97b6f3e36debe788c7421cac05e569783406851c92d2611cd3862d21eb5c5887757def37ee43a6ad2358ab8e069d42a35ac49f971d9331e3ca52b7692b4e4f91ac97a865349e5327bf16970afeca68121a4ecbf53e6d5387cbd36cd76227da70ed3)
(br 126
(pk 8 32 0x71bd2f576c72583b0b86e30126a9cb7545f5ec95a4b21b8aac2dd9301bcb8b3c9b9d11d9e6f7d234acebf01c7925ad0dbaacfb730bf4a676a7dc49eb30697a3b49dda3c8df33eedd9e672f4468f5bb1c4fc23bc9f92cf3597a55a670e876f48e3931b96c737f816a525ab6518eb6e6e3929c32953eb7a929cd6087277fcdfe927caaaaa49249d7861b3960fb6c7ea70ecab7e430cfb6a71b81873af370ce1bb7c2aa73497fa824a73585d7d2aaa80142ffa529b0495bbb11b8addff5551a655a3f85b067cf24e9fc99e156fff70cf571789f23bc8bdd35298ea64b6e886a75288c5ed68599e8d36a558ee9db90e3d84db35ace7e98ed30ce8f4b69f7bd6723a6eed1881b764dc8c1bc98e406ed352be94fbde93238e616cbfb77961af)
(br 204
(pk 9 26 0x3f0577f24ff9b6f1fcf534ee532ec0b92e1637b6dd47fbe63d7b898ca68fef53e742b6d0ad1b885f2e2924ea5b017068d69f06eeedfab80b55f698a806a4dd7acee56e3d0aa506fd516f792c7285b4d34b627cdca6f481abf54946a5ab4bf97867aaa2591cc4a547f104b9fe4bd6d80925bed2f29a15e4626d678341657b4c189d61d932d17f375185a9e06bae0514f88072a63c78967a694bfaaa3cc35df6981d6f245d96baa5c96b327a3d6e9781de52649f152aff1dc624611aae0b03add1f3f0c4992eea934a86b885be649d1c92a33cddceb8f25d5e0b25b8b95e68f85862a89326391fbdee24f6ea3c0bff94606bfef35dc294d773ad8dc53a2952f01a143ddc5571d5ded356c0e8f9f0a51deb01aafb4c6728de6ed6ea3d52bfc461a66917625d294675a7c4164c4fa7f107f7b1fb4c499fafd3e75c7aa45f19358cbf390d328ce8e32651f93fe4677a7)
(br 226
(pk 6 20 0x1b813841619c7f9163a85b2981f3b8d31897ec5b6127aa4abb4cc2296ca6fbc778069f56fc56b487d4d129bdef6118d897f8370794dd32ff55a6aa6ef7b09ad3eed)
(br 208
(pk 7 17 0x75c993f5b9f2da7f33cefcc2cb3ae952eb15354adb2998d2794ec34c28b23a58a7ced4f1e5383b2df26207c8f3b239b4060b79aae3a65bc98f93eee27e6e47b4c36f698ac46072deef0bfc5)
(br 168
(pk 8 26 0x3efa8e9378b964d50d2f3395dc62759dafc0ecd231eb7517c5abf7d894aa1b0dc16db7bc3e253194cadd39d675c534ce23aee8da697aea3a3f18a6e259f1e65a9a6ab4f48c463e3b9da97aa47a4c1a75f16537cc46e991f4a9a62b6aa345a1f55c9f21dc5b09d753bcc746a9f8f3eb61a6ad26598d67188ff034f591c62f3537da6e256155d4e1fe634ff7791a862b3bc8b82fb4eb55c16bd32d3710e1b894c69ffdc3a4f9d6aefbb74288c1699d7c12713bc63e3ab7bdbe40b55d676985bc5)
(br 215
(pk 1 0 0x43)
(br 237
(pk 8 30 0x5b8ea9dede4af5c4b2bf0ee5a1681bb96767ad84e547bde761d92d8112dd7e43937754798f803a55bbb876c6169187c3b47988d50594a1a27c7a4c622d01275aaf6fd510f95022c29732ddae2c4388d4e16b16a630db8354e233a168eb4fad10e20a31f799965de1a6c1285b55ab3ba6232597f8c682492ea8fd524b5ba4edf0dce5bcdf48374d24585d31150bd6230fa8246a85a1f1deb17bc9622a49dca6a9615feb385a62d7422c75b61d55edd765be4a54291e4f0689e2a032588af3768eb8eca7f929d8c2d230f94c853ae98eb98acef4ed309e030357a72c996bde16e12f4e40df252bba14bf30b55d579b7da69fe3b91b4501a23d281f2d018078e67dd8770a3a7580c754f1fb4c4675a3cc4d255c7e59118b31e4706b7cda724a7391571ced3f317d6e55ddceaebc369)
(pk 8 27 0x3adb9243e152cafc31a19db8a35d4f3f7b8b155d08a94f3c236dbd355700d64f4a7d243ef25e87693a7d4bca4ff525bb41aab99649a7e9c9f79c78a6b247bc9d24d578511bb2394758dd847e537eeb14912b966597b1e3b11f988d31b97022c127a5ae957311d5cb469aa3b269378828fc4bdde2ae6f85cfa9a024cb0dcb2031e61f75794788c378675d38f324e894ed533190e0769e8b034f3eb0b1d73efb01a5caa46dbaae22d643f7f33f3a02facc524a6eefea96e0a9188f4ab3bbed31654d2588c43b8b769cb7bc5f24e9d84ee9369))))))))))))
(pk 7 27 0x46a872452ad686ae42ab328cc5b8807cf8681ef60e6d0a287a0c2ab33698b863cb697e14afcd53b749272b3378ce86ad9aabb4fb7406832338a0c6724543bfe396eace0359982f9cd236d6714257acba6d15fbace87573d40d41a58853c38f9b5411cabcc960ed8ff90c39662092c7c4e3ccad7a2298477485fa606df8f6fb4f420b7ade64b44bd7579da6798d57db8d5c1)))))))))))
(br 124
(br 167
(br 152
(pk 8 26 0x31c767e1e1b92b10f459a119e3248efde718cda4e3dfab03d64e1c7f0c3b82cb45d2ac1eda03cb7098fb618a7ff61dd0ae38f2e63d7cdb07008b4cb1a2d21a57eae6e2347f697b26e6f57c070d510c85b6e97bfe219354becb541acc66927b57c1ac64695248994df27a1eb37b71436631ad81544452d5ddd62b38c338e54321a0cf1968ef173f0fcef9e17fbba7a28c318cd219650fde921f5ad2cf4dc5a84b48b5537e328b5ff219314dd9236c4f7b6d38a7318cd06650bb261e9c4ecb502f1c6f1b31f6d3d0b6498a9725d4c0e7b4ddf62f)
(br 168
(br 95
(pk 6 20 0x1942f0cdd6b48c5169a3777321d6cdb63532c6fc222a7690701dec5feb26d79995dac4bd3b194acdf6d35d7e03d586708a6e65906f695f0f0d944bf7f6aa3f)
(br 153
(pk 7 24 0xaf8c8ecc6f32d4f3dbb7c060d3a4653ba0eeceada29bac28a659331dc08dabd3a4eb7b0197c2eef5060319751ecad4c6602653970c8659069cc592b39678fb1cc43df6b877fc55588346dfb82b531987f9cb4b62a85eb17e85dfef72acd26035d8cda22f8ec64b541b7c562abb6ac7beed2f5996a0775638ed56b1434283466027715544edbf)
(pk 9 27 0x3a45eeef0ba3571620a72d7dc439656215cac36adb080e897b28a197afe3bb68daed634280bcafd66d0561b1d98eec6d936295f021fe41cb63a4daca4df44dbb122c855115431b17b4837f3d87f7e3fb55aada43b433f98c3c1a2aeec4e971f580acddabf2d466d13285707bb8ec3b934321495a76d1a817c9aec6635bd2fdfced636ab2e5d86936addc6ab50b8b5a24198afc662fae4fc04766fabefdc438d2e1c760f1994f09697b7683d6fabe93261d0bf19db6937e5cc277841556bfea38fb64e58ca95f0bce5b874b6df867e86ab76141aad0c07de617fbd1270bd8ab90ce17078c55d87ae337d227e12266fd0194ed73cf052ecae42e6aab45a5a809761ab75fbb8da1fc9adc1a33631de15aa992dcbbeb2dc179816ed4e1bf7bb8a6b53acd7af8a6bd9338b72c775eb18a7775e8ff0d7bb0699ceb5eca8629f56e53bdccc31bbcb62f617c26f8df538bc4145f6ceb2e3f4aad2590d954639b80c74e397a76bf73)))
(br 204
(br 162
(pk 8 34 0x10bf56d10e92bb35c05ceee29fe2103ffabcb4ec65a8ec06f7a2e0b6480d3fce9755e6f796a8567b75dbf6208d675c73747a492b24a2f2e79ffe750ffdf0d4be17caa63a5dbea71b24a98bee033e96abb5ec9394d69fe16a9924ecedf79d23519c96e9dbe2087bb643058ec16bce04cb85b24e5adbecdb36b934350ff5b80050f4db0fa9d52fba16913d7fe4bef9f6afaed7e92ebdade3a43d0b794930dac6869d0a0ad3ca35480d0a473abbad47fd8dbe1bbb17eb572a9c5d396dc3390afc2b96fb4767e0a37ffac64edadb79c4d786a7364b7339d65a96cf7d896effb189f76850c66e47056b7b1cd7318eaa779bfe310babf3f1a52e3656e491ddcea550d)
(br 154
(pk 9 28 0x154c80e8f6e0f0d3d623f1012ff80daf6e313147fbb354bc7b0b0c4aa3ad1cde034203d2eafbdaecffc4bb147899cbb07aacc63519289ffce7e8fa6eea6dd9e93bdcbb6ca5e7e8097fcd5e77155fbc7131925706a579bb551b76e0f7fd5f75bf7559fd26fc21323544ef8289f6674275636d9bcadcbc422ab57e175ef493fdbabf661d4cd7c2b31b68a37663ed8fa4d5fc930359a160c6f212d08e8554b8db9e76d751dbfe036faed127e3870f5c5d5a321314c884e91a866f5d6ff8635f799d5bb930ba979265a9b857bf0af9e5dd9d380f3e8cdb82d4eb50f72e6d25e32471d87819adb757ef39cb7b4bdf453991edf4a62b2add18ffc50ee7a9ef61c7d1743fb6fcea33de369f8f7b603df0ff7a3d03cf76e711b108fe65ae0d285666703d4ff64b8fad76f82e494e6d21491d86d2e5fedfab0c806e223993e8f7be75bd42ff88eb37fc6434efc35c92d2fe175bca73fe85f697aede90ff06bd1dbcc16df759bcfa5fe33add66473daa42ed7d9416b78b595ea5f6ab3fa14c63f23a6e51108aad0ba28de90d)
(pk 9 31 0x31d1136ccb8772bec1a4576844bd3d25aad363e012354aaa464087d012d5bd3c836ba4962bfe0f456e54345dd6b65eab6ff98a65531ae360d9fbf893f3b697e4f072ad08f7be449dd8c7d7dad79e1f4fe56c3c3248ad44107b7cfadd20b990cf0eb4a61de6ffc98cb665a40f93bb0c93ebe190d3d81a0f448db279e448ba213162e7e02354bd382c53cf432ee5fe2a54eeedfec128b97fa5fef3d23385d3156e7d96b17649d4cc6a087efa7933d8aa5191d0ab703a11d7de92162155a355ba48c9d42cc62b10838c54c20a7ba4d1702e18161a06f2bede73a5766d35d3d6fb78920423c935d066d771fb46a71a90d586d6f7f5101631416624f926b8ce833ae9779d65b3f9d21e8d54e85dd54f4779fa639b85729c1b558eed6193bc85d4e8bcc394eb51579eeaa5b1d9b4fb6e369f506a7e1c4266ea7f3f1547d26f2baed171d81d370baa93b80c901b2506939724f7c6f63059680686333ba148e53f12d4a7bb29ebedf29d26d70ae1a3aa1444764728d0a635cbd95fdfe0b58e636f93d0db85d127a7679bc06c7084b76d723b755db7fce67fd87662bedbe6d4f47721a73d8d7b7b5f5b55)))
(br 162
(pk 0 0 0x0)
(br 169
(pk 8 36 0x14434c5a552f3f15da255b06334345c05734e53dfbacbb974dcc20e63c91a83277dd6f0c7bf4deb635244365a8ecfa86bbb71ff6f5ca2e97bd2f5d929cb556c04067e995850cde075ea10c866342d9e12f866eb759d0c7e34c281ddd9ae65195f4c8df2f75b3c5f7d12ff75868ca0e5eaa5099eb50ae59a1244fa216b9943feb344d22883806bbc237dedb9e785ed9e801dbec287b67a865bc293d5fe0d3bb44651cf4ba98a2d)
(br 188
(br 216
(pk 8 25 0x51ea9715f5de05bcc52d62ffdd85cca15c32c77745dc3b959e7e0ae4882d4562357bd6749ab2bfbfc46f5eb24e937e3771c5607588873157a2d4ca12acab35d213d235ae50b692de6572bad7f7dc3f6325cbdd2ebbd0b87f8aa75d10e83314c696c7efe559bdd77c32eea2c0a0b719946a428d3b2b5bac050ba8f9fd729767ac57adfa711cbd0ab93de9970e893cebe5ea8c16c0a07652f7de3fecae2f497ac65ef0b83299938ce22945d68babee1def0382edcdf3120cd465cf06f6b55)
(pk 9 33 0x8883b5fedb7199758345508ebd9382b8ec7fb193df7cb5420ae860c54836f7bf0867b2f3d22d61ecf45d97b6e582456e2d112ef154b2a3e86eb67a2ee375443abe315fcb6021beca2e45528bae992d452691d0a42f0fdaa9013b8cd5f62962e32d65ff7dc059e53a88ec94787214c50f2f53f093ddef71584bd2f78c04ee85755d7547d560cbb2e1d4ea287d45e99042e87b661d56882a74d33962b2cbaa2e1eb3dd91d9e1d0d4ced245c38d64f3bc9249869e35aa95f15d727e6103fd26d3b151ad57f724e32de29d62921e853793cee023b2e5ca926294fa8de85499641e2b3269d2a95d8aa3b45dcab14f46b35d0ba2a6dfb5aaa89da6f42a341fbe1b00fd5aac37ee213b5d57dc76e2d768111a977bf7588d6a22abac3686f794eac2c5de15391aa617a64bbdf2d46aeba8538c9aa437dad55265c62d906bf650c3b872896a85ed1fb557f))
(br 200
(br 96
(pk 8 24 0x6d1f87af3a701a1aa48eb72dca24fdd42af9fdaaa49276e3b54a0c915e91c06a742b3b7c93d99fcb520eec1bda387423ff6b785af7fb4434edd6aa927fb49567690a9c66afac5aa6a3ace90f378ddb0e6d316e2bb07adf5f2bf2406df715c05d66f7bceebd2ffa2db8ceb636aa319da57425ebe97abb114d65ce2a1715a9cd54eebf758ac340d631bd761b199dd7e2b4375a4dbaf42c146935f6e9de5e34313450fd86ad7e6185d24de7e8ec7d38eeccb4ef48e97ee8664297b0501afc3d6b451975146f3503defd6efe42f1a24e161aaec22c991d4520fccdeb74bd7e4221c3da2d55b0d2fdba05aa99)
(br 216
(pk 8 20 0x379dca8f52552020b1a92416b75193a5c3ff787ec649c3fdef19cb54b6654bb46846fdf2acc7376aa67aa432ca7f57d76f7834ebb05ed29d7eda538f742aa4fd6e3517bd3fbc3f6f72681b243f7f3df2ed54427f31adfb463dfa0929d2e6f2bfbadf4dd2f59dd71a5586d4231a89c4b577a718e5c043faf8d71fb78d50d1bf7cafcdc36dbcb2cbda31cfcc76e53aac55759a820d39779aa3f8d0d5fdaaaff25c6babfda15f3f334e9235d3b50b1ace3adae86a6e195c7273ea6eb71abf9b7be1f9bf2f1a69)
(pk 9 31 0x1c50994d70f2befed54867e96c369fd38345337b554f10a1e23e7a7ba6e7f2f41a7db3e113dd6426a53886cb846d510ae4e63b7bcc6adb2396ab7085b5ae79d9c83bb29cdf5f0cea4514f1b57a86e3278fdb67d5b8d5526f7f1fc34c94e3cc3c767e3537a5d6e9bb55770ec51ed146dc1a86d542c0f1903bf3c9c334e07f14331124f0cfc5524f7dc0f0b2277d62154a6e8a33a8a6e3bc9145174370edb3796ef4456b29c3f09d6926f970a7b59dcfca20b4f7e2c3221a715a2e926f5f75bb0bb47797f785727d7cf7aad37867b443569b9dcedb7239fa6a414f30d6ed6e53a78ecbde6e7e8ce0d4975b180893abebfc2b3f3784142c05aac694e3b57fa5e7ea977780fc57fe9da2b7c15c82b7ace214f29f0857154fd59d847f5f468cd06bf6aa02927f609076b09a4deb38ce8d3b9f59497a78ee660b6aad17056dded699aafee6310eead048566f021c6b6f036dd0637a9f6a8fbf74c3a6e02b5865eda70f36e4ef78be07b1864d4db85c079992cf24f187a594302c49fb556e317c766ba1835412b3b7f8ef322dfb5c62fa18c6670d319956fbc6b4238b7a5b31154348c93c630603aac2bf69bd4cf7cdd243b03e10340b55513082e35d9)))
(br 166
(pk 0 0 0x0)
(br 196
(br 153
(pk 6 23 0x219bd72eef93a6e06f519a5cdf7dd6e1fe8117778bedf396b9af9d75d60f0d8d45a635f90a17755ef)
(pk 9 35 0x5593a88de28a1df34557cd516a1baaf7816f58c6ee68ad15a50a6fdba12dd6a7d3060d5d994ebafa49f8577f0da33db69d0d24fc42a25a4cbdab1628445febe6328b44eb2b90a1df72f52649e7e1195da86635f771ac4a21e379fcd42122ecf3f5d4bbed28bea185b6fbeaf90ce3df615a4ecac51785cdf76b7927b91bf85cb10f7faa01cef9276bf8dec635043b143c1a7690b987a9dbd53fa0ba9c93f1606ca937866fd98bfead0ba436f8873f4ec8d6beeb13f9f05f09690c5f72c1defec63f87b543f7550d24eab185a1877f1bcd492a21ac18fe045107ba8d477a4bb8571becd5fc228a4a183cc6ecc46d631f08ed0a53dd9c50f5e9dce91a98e5d8e6d337fcfabd6fb6d695ad252ee30ae1e5fb764e61311ef1fd6eccc630d3f6925854493472cfcd6707f5b831a95b29f457afe021fa1b0bb4766f111333fde8bfe2f991ebe56c3463a15998d5f852156a7bcd1bd1f9441a0f31b7edcdb610798d674b9fca2ed1fcd5623b06a49beec2c7087a86c5155d5493f9f490da4f7bb22b70d621e59d247f765ca3a5c42deca4c38a2b483db4a697490fda36f0ff1478c0db71abb99))
(pk 0 0 0x0))))))))))
(br 161
(br 151
(br 162
(pk 8 28 0xf5ca3d10ec689863113fad7edf1a84b155bec34a2799b8917d4631b24c3cc3b66d8ad2e75630786db419c3ea8eae21b3f5e61fb494bf61cb8b0a9466335f59c932d0d49e571f416f7b0acdc6ecc2617532d0bad2354f59c5a43bb598aeeaa985ee22dbfe1ebcd2f2624d09ae15257943366f3719fedb7d9dde1e59d7cbf1b0af76266da4c565355a13d0e119ad6b3aa5ef0af88b4c66b218c92cddea7d89a95a34488ae26d7727f86f8c771ae15e4c2b6be57df54d6665afc2f3184d4a95af)
(br 170
(pk 8 21 0x2193777bde2a87ec9b7cdfa559cc8db4ffb3a6c502767ca07bf9f72a0ef0f55a54c516b877bdf6b3f31140f310af764f703e4fac32046fa149abcbfe7a3a54d56133d9044f34fdd7146ddf40517df665763937c1fc9a7dca88aca3daac5a0fb445703e9e15ccc6c79aece9b5c3d4a7d1543615e23749ea5e8872caa3e937180622a5751ae2652bd96bdb0aebf0132377468712d1179a4dff51f728ca654a9f5f)
(br 226
(pk 4 10 0xa6675edf0d8d6f79098d566d)
(br 169
(pk 0 0 0x0)
(br 74
(pk 6 22 0x71a18cde6974451952eb8ebf2e9feb94aa5b42e9eee28af9487122a8ca775da250f6dd5535fb1c36714252f54f4da4f)
(pk 9 39 0x37c9fe16a55a4dbd1882a556b2beadc385545b9345657c4817ca3586c058277e332febe41d2efb9443882a5405dc5ace172c43e588d3394dde5cc9cb4f1d7893df9594a33351ad2e1b3ccc51ca5d6b529ae4f7f1fc7f8af5f93e0d7b88295ebf314bfcd565012b58827f1ae5b659b62fa5b4ab9614ebcff0c539e8e35acd95585e72d961eea8661a594fea927ad63702a89b8dca45a1845b1ac1e833139620a1b754375ae69802771ca877fc454f7149a4b245c9a35af2be95be93548cc9e15c875f32a995e1e5794e69926e3155c9aeaa249e0fa1cb82f1b92efe579fed21b5adecaf1984d2f754ee4f72a5c6b35d3d059de3d83d08653b93da2195320d08097286c29990dbe8a69632f88a61e212b8841785abe7b1b9c7be7f1319f506453e332d622b05e1e7f2d3e615ebe22bd8574b728cbc442363916886a4f3bb13fdeca7b60be94b30fa7ad1ed0bb32f6d10f52e4f1de1310d2a6e867732d5ec601ef7ef36ea874488b27079aedb19a4cb39788765b88f65721c703babe957152e85d269eacc9ee307b443626ed116fe22dfa8735d96335db898dca42da0cbd8d69eb1d0d5fef))))))
(br 131
(pk 7 21 0xca328b509cddc770d59c320f8606d4f16eb7cfa1141bb63d83373e20e02f3f7dc11cc6405a2bfc646a6539b75dc549fe08efc4df96d727f31b029d958833e751196bc451cc052a2d688c86ad43f09b052a9bafcc592cfa88abce2e75f)
(br 115
(br 163
(pk 5 19 0x528e51a9bbcc2a4b10eeb06afe19ba875f68c8d353895c599fe57c8a19eac1)
(br 179
(pk 9 30 0x83d6d6c56852eabe2d1c8cc3116f4510b9aecc592264731b8ce79df5d615c0f1b55b3256d8b3ec18e49157f89fc3f57d1adb528acfbe641857afdf976cf4b388a8adc1abeeb0843fe1e0d5f4bf10a99f76109fb5d0c596f3295fcafa5afd37d10eb7184c5f0f5116ba11aa5e446fd370ba6b4fa56cae15d8b07866bebf8320d2c33bb14a65a31885d7519c915faec96afd5a213928acf0e46643e6107c695eb9b4b2f5d25a352eaefcf7b816a0fdebdc373f8e4c9271cbac2a7f7982d372bafcfa72b8c3c97d301e7e1506775cab98ac95e31c44ec4533f41e4b0ab8d7dd629bcf4eb8d1d089fa35c3bd906cb07e0fc19cb10c2e03e415cd2eabebb25d5a0f45f3453b2b132c6a3483c659ec6963d18414f5d42131b8e2cd2fe15c852f1a9fa0f0dcfed1bf01f3f514f0ae2d25744343d94cfd1ae3751d787af965b6f35d865c6fa09a16971ae56150ba0d65)
(pk 9 31 0x3fe2b7269cd2e2d27bd5314ae6ecb618fb7ce72709a1e98db62b72a5cae2aae9057dd3215d9efa33e0ee51b760d62251435eb1a465caf3a79da8d4f70e93b27b256e30fbb6b4ebf372a5455744af8cf444965716a35ba28e8dd8aa96c8a1501e5727e08dd3237c3d76db19d2e8ace4f481ec50cbea5e956517dd4390691166678f9451fdaedb3f321fbf483bb289d7443f8782c66d927f99457c21f9d60fde52a222d02433153a85e2b4d3dcfd4698def28a5d777207be92f85775eb02dd46b755baab35fb43f07e086a331ba2f7bd84ae1f8abad76e60afece7b68f33ace4c50f608b4bb2799bfe2281e5f0a81ec2bf6888a5f9915579c3d6098c1eeadf69843731baa17b981e5f2b865ff65b10a26a75746f381efa4df44554bc450a84f374d70f154049fb453dd6213815f7aacc6a2b917c9ebf5dacf03c510995c34db61527e080f22dbfef4b6b917da24f7b4fd19c27679a4ea133aee8546b733759f84750a93dc6ed0fe7a64b2b15c8becf61650e61e72da0fdb4e7d627bda12ec9e654a9442a2fba9cc34ea150f51a7b71bcc152fac5044ea15469ec8b0f52effa94e958bccd72b0688b0aa9572904abe8bac5c674964c596a6b87affd6c2be7f1)))
(br 99
(pk 8 30 0x77adac3bfedd09aadaa8a2eef30f6a53c17b28ef2e49fec1e7ef643fe987fd5345fc1f93ed6ab6be389f9c87f5e764f7d895b2d75fed12f3f3287e88ae4a36b10eed755880869da5ad546501c2c109ef2cbc6ba97888736fa92ffb58abccc652b6fe4f3ba9466e2512b7ef75068c4274696b097c4ab02da569456652fc34b586b43f4bd6b6288788516fb316db3f034b5aac318b25a5e2295b02ebbb8e5a9f4dabb)
(br 165
(pk 3 3 0x2b8cc1ea5)
(br 107
(pk 8 32 0x2b97fa277712ca34a2fb18848cbdc4eb9515ed757c1f5b222afd295f8d24f827e02f9e9ecafda3f816aa68e113c454a9445117b75676aa1557d82ff9aa810089886a356433bbd81622aa4afd5761a4b552f79648b05ba85b6b758c4f3bdf373de6b09c531cd3c5e29baefae53d559eca2ee52ed3717fc56efd37587287eb6093cae7fe542b9df456730babac3daa952770781cf0eff6ea9782c62a1d2a3974cf3ee855ff65)
(pk 9 33 0x21a9472c2020f444916aa2d3b96bfba51cbe82c3d02dcd373753daabb94a43bb57e3b9689139d4862dd41ffc6e9cddc9effa6f661ad9d2f1e6eee34bd662b977ff1c83c5ab3f11ce54d555613611fafdecbac9ef315c130b7159e88085738a45674a916df3d8ad2effe02d11a9bbf61ceeecc86165638bebedbbd5b79e56c737dac39f766ab17c511e9d2c296153db44454a8d5085603ee6df50e22b6da3660f7d9a22d1abcea9bb7fc4b0d8961f55a6e1a915d500fd9b99e7c7d9305c30e15b8bad8f86e3ef5bb9c50da379d6b1a83df6510a2a5beb0a78438721f8e1ccf5baaf9980f7daa5a202e296e9885f67e996bf6126e0fa94f222bb2aa5d9a855a1f09a5a5e0b0dba645b6d85cc56877bb4f45a3552a4473f640f22886556a0ae1ccad84c377bdda8722ddc4b9ead2978c5d12780908576659f56d8fab388adb411718d41eb5287fa4568c59c766f36da344559cf60f1a9f457a94ae7b752eafe08ab71c8d5d8798f0dc6c14356d782ff9dc7de53cf27445d47d97456ca63)))))))
(br 152
(br 159
(pk 8 29 0xdf2b61057bbab375b451378bc519b8db0ba4efb37d3d17d852c5269d96b52a4880b6f5c416f9d2851d9b7ec2d071b6196a1dd44dac2ab05dd88eb7332ecbb01fb038ecdac2ab7d097e7c794426f2d5840e9797666c771069761e3b590fd9409d5b0beeccdf13db484dc3886d617e22ab6d9967b03dbcfb3f47109888e5736c340d6a81b424a197948b0694db616d87719c7ba7b1aac84b42ab6cc79c29464b6ebcec0a822db36a4d277dc1)
(pk 9 32 0x7291a7da0c36a26d57e148e37d580fb6e20aefbbf41a6ea55db8bf8deb249c110edf08fc2de30ae93f185bc40e9b80dc3b5c5f79def4b80f82b30ef270d0ee7fb6755b437d5b948b10e7b865b8bc1baca650e4e17bdea93d2ab42e9110d49258b53760bf9c6761b41e1750c1ae2c1654ddd784314c8340f5bcff0c2ae3020a8652c5707e6775370bccc0f4dd066d212ddfd8466140d37ac84b3f10e09dc3f87d728b83eb61786e923ce778442c121c0d023fc2fd8ca2d3047b970f598aaeaa0d0cb21b12ede34194bdbd1ab3855824283012cbecd41fa34f6e2b0bcd2c050c365912ecc450bd373f8fe1a6ea8c4be34a1d325b7a48e4694aaced732d0d666ef9a8719cbdd526a60db857330c4ca5de8d3f2dc3dd2aa959bceb38d219657988a51a5efcc1851fc7f06174c1548d2390d0366f5fc71b78e155cb855f49cc67b718fc8e336092c26df2c9f4a28d93))
(br 131
(pk 8 39 0x3a826178382bf54b8fc34069383cc6320cdb62f17834d51bbc3fc6775a5b1543709441bee764068be171aa78efad00f0faa21c073ef13f4c511c6aff8fa0632db35d6e854a9eb6b4c50f81f4256ed213c7259259be18fc1e6309bfe321b50f5f1ade6e60cc1c2f078c98cde1b1fba9daac6fafc1f6785e0f3d01adb731fa0cf63b57ebc334b93d2f67ae5569e9ec84fa13bd0e48ed1ed0359e73218501c65daca4919e31457a920203b2ad66f7f33f04b5)
(br 204
(br 179
(br 163
(pk 8 23 0xa2d54de42978b526156d1b5ae49ed619f5d30e336ea579c2a65068cd66b1f3dabe4be2249f87f30e9babdaa977809019725e2e1ae96af07a5d661655806bf6c326dd9a156e1fc990b3daaa61d245156d266aada166dc5cb70ad334a1952868a296528d924026c7e5fa86baddcb5b7163305a5edb24f5ff61e94922c094b65f9bdd4645716cf73f4cb19d2f18bad171990b8b0590e355db598b5ef4b9d89792d541ce524cb85a72a5c9c9221d26425df3dc93f1625f122c973f05a977dac40487a33e532faadb0b4938620d9ee035482d2c6c2d3b0c397e9bd7c2d071c52d3cad937af81da10b496d9cb16d99249e1a145335992ddc024fdc48bea07db61b8c46526bf39685ce957c6719a5baf73)
(br 159
(pk 7 30 0x2bb325bdb22c0482ca63b28c5712b9833b36f12d443307ea398e77b96847ea4b3f3de59dbb68080e2de20ee8fd496e30a259ccbdcb6ec75733ab78dc5f809449619def533807ea6deb418bd22f9405c049460b3aeb5eb97a76db0387eda62d76e283a5041ea42e2bb1692e4c15d67d54a39288e6ee1fa786865a88fc2639a4fcabd038ed0bb6d57e6445944b0f)
(pk 9 35 0x57c662502cae00f5af54c061b7dd79efab4f453972fdfa4f21255bcc6d552425c9de77163492e723ed7d5227d9857af758ebb779d66a9190f6ecb727f995e064b72bedeb93d2722db6395f8ecfb660ab947bdca23c93799afcfb67d4b32cd09f404ca94a27cab5c4b1b798664cea0da123884ede67709ef66db25b7fabdfca02f6e4a86a331b25a5c65265a364f79f457bdc4a1877b225a38969f7615c72348c5d6354bb5f07f898a607fde1ba5ebef49724968269e1a06aec2eace15cc971279529bdfd473853b9097a5ecaa5d0a39db87cdb49d2f6b68d3d014180d567b0716b85512fdaaaf5fc7b065c4576174360d7d896bd6616ab7bcfe7e90a49bd943acbb943dc3d3badc365990a956e9693a2e3b57916e602e9e834a2853f84f88637bfa9bd2e2b177a891dc556af09a7ad54feda3f)))
(pk 0 0 0x0))
(br 170
(br 151
(br 113
(pk 7 24 0x31f74e5c61983ed159d0c26b96d84d327b036ecaa1cd719c316fcccbf3bdef2fead0e7ac02397a46938719e8872bf9bd795e6de50e5b60e1970e9efb0c864cfa865d4f6b77d93c721b4b2146fdf99ed26e2b809db1106d2c66ea07b584dd46adbabb5e72e545146912b6967d0cd7e8e2b74582ba6228a311789ec7d754f3b4c95767a50f4f53a8994ccb10e6291c6b1a56773)
(pk 9 36 0x5790a39bc26e1dda23c4443c9a194b7fcc50da8e7da5111b786b38ce3111d67372ddbaa5e5108cd0cb451614e98a8da7df3885da2b8b64d7623aed0aff8d60fbcef3529efacaf025b95e8e70fc9a9310c33db29d3b5ef8ca0b4c21f7acd1d8e7b529bfba6f719905a67a236f10836b7297c79f6c908fbe4b6396b074f1268e6d1deffadd7639718bb27887473683ee549099ef7d8eb5878daaf07a48ab6d2d4317bd79b78713f1c96a576b5c4b5c9ca1303dae3af2dac736e63811939618d7653aeec4f2f93ddb01ccfec1b482996fdcb779a2b8b396bee35b893d0bad7c3a61cb77687c03f6bb756dba6515cc56d93c67f645f462d7daf6c71b0ea1f711c9463b09aa542e5323a4d3c3339459cbdbee4d105c58be1f7151107b47d469394b4b36b81fff96fdde52f11668887d3cb3851ef479342429f6ecbf4b33ed2ca342f9966c518ace71194dc9e925705733af37c5f238cc1e856da4cd63955ebfb737a15246b49f58af3327dd95ecb73))
(br 157
(pk 7 26 0x8e1f7f3b6ab0edc86a311dcc47e2dfbb952e55a5c35ff1145be79446b7fc9e734babd5fb113dbb3d294093d5a90db4063aa13152e7d57f047336ebefb0af6e8621032ddf61401add4bd6af9cd2e4fbb2dc0d57b9a1788adf50bfca0327b896ecb3db755e9ea5cccea0d57dc52e86ca7588a85346ddaaace979a21ccae1a6d0168c2b7e2d211990b82036790a2de265c7)
(br 162
(pk 7 22 0x37d6c1d9be57cac7389a40f81f866f01245f506e783d72adceb8fd6e30554759abe0d35dc580c650fec721dcb84be57ee518c50c1ab36edd80fb76de1437e0a5db45aeac16e835679e85315c22b10dd17718c4da7659621b38551e65a660f278092b867255edb)
(br 173
(pk 7 31 0x4c16e78e485b63b5c8bedf769770bf6531087b8abe76b1ca64fa5718ac9ec3314fb9737deced930067afe45c1fd4cf12eb672ba55ffb12cbe1e8b4f615b5a7a7f4c380d76e1ca333e18e44530788ad2e7dc2a4c1e1f0b56fcf4fb0f3d29757cc516e8c85529d6d71a2364d9ee2daaf)
(pk 9 25 0x1da6ea5e36810f56c6dfb25fadae85215da134764be097c749162f9feccf7f147f3ed2e1cf46521153052f22d2e2aa14853785408678a5d750c8dc22d0de7c9a2a9d89e031a8b87c750f7b3ac041f3d86d6519a2fbb5e2159da2655783e15eea7aea8537835b7560d6da4b7993d17c76db490dcadb783badd5934c0ba92f0ddd4047636b7afc3ef332eb3a8685b5e7be503c7baf1ac6ce27a7ac363204761ee76439ed27bba55999dada15b82ea1dd6c4f408ec02ab9873d285d34da4d326bf8ecb74fef600dad3d105195f775c290ac1fdcbf1d9a4024bf12feb61c8fff71fdb43b3375af026956fe057e75a78873d9ac1b6942a8d01d14b8a2de4b1140d93344e52ac160a6e9b45f46bccdd0d28c9602c14f12ddac11993f8926c51e7ba7b0f75b93ddaab4c8d736b89bc96394b8c9a50a1f17eaf32028d7149baaceeb4376b2d7cf5da336a22e32ed110e4cc84ca23f53ac28721a11f44ab4262c9ef89f4a199b4136f28bdeeb0eb4a8ee54a994662d60b1cb34b297cd30e1f37cb32fa7b80936cf447759943465bb11d76c52dd72720ae0262b06cd6b1456a0d85fb2aceb6668a85cb587d3d52c3cf)))))
(br 173
(br 168
(pk 6 24 0xf57d9fa393a566a501a0da23332a4d7620da3270c5f078e6a541b4466655dae45f472178bb4766d3fb55)
(br 159
(pk 8 24 0x1ed2d7e852d42bb7a4d4ac124d0b463db297767da2ecd6d215faa2d0ae37dac2bf520baad28afc28ef89437435f8356be5043ca6512a98786c4c0f0f9fad54ed315baea7b3f24c7b28a3894512a843da82e7ea1777786dd527b95aab1c760fdf703442471989f3dcfd8e96c77b6c16b938aa2b38a30a02edf034c14bca36b4f74b607411755a342905d7dc6ab3b7c4afd6aa01fa33d27ade420741102faa6fb28950bda17f6b131bfd8b3c13053c1ac7431d8912389bbb9461a0de4cc510e088e6bd4425a72ba8aa2d49855473373)
(pk 9 35 0x1c433008aed5c11fb4466b35f741afce75f0ba9b8b4ee8880f99f53453dba01352a5971caf8afda0664f6dafd439942ea6e68f6d7f1db4dbad19aef38d54642958a3f63b858e64b6b55f013f4de6b804cb9ec062bb05271aca27f4f47e1cc3e27bf9f6de4b9f80c973fa22736b8b5671ff049b95c7335d0227647321c2bf557235bb9ca775106ae0d7cbf3f59cf4bde38d19eae5829b80ca20b5d8d6857df6877c705a18e5943442638fc6665314a675d17176bfe73afab62b60a157693c99f6ea07130ea26870af3945727f469bc7e9717dda9325ef816fb7fc84664f608d69e9440389f280ee64b018e57693433fb8bb4d70f25dd4ee854b6922fa7a1368d067b28b18662174f3965a9d326b3ae44a8685769453d3f876c13b78aeebedf3b58c1e136d1448476629fa862d3fb55758ae7341a345f47)))
(br 179
(br 151
(pk 9 30 0x1072774dad72d7baa134c38c7bf1282dc5d47bab10e010fbaa1a899b24f0db7ebe5787b2cafb7d4c13fb7bce37db792405c1caf97318939a3b37752a5e3380b8c472bb89ace0983f7ee99669eeeef7552d9fa458ede6bb4f2493e5c6baec9f2622de6bb16afea4af09d7c7bfa84135708afc93c59c1701724cb837d14675f73de3b7e8efd5589ef5492622d1baaa6b3924b4eade25318dde2ba5b33733b0db9aee5d41baaa9012581cc64f2be5cafe98cc0fc999534d2d9ecafaf94bc616e3afc9eede717f6fa527ac0cc97c0a9693866628efa96e6a324befb8cf352fd87c3b2e6c63996bbbd2d8b73a91625f143e135c5cc0fc9b1d7252cbb8e170cc1c7bd2e81163f286dbd0665559ed08365b97615917666fe549a943e3deeea912b44046aeaa5b329bd962589ad18e65741aac7349c569bc5f68d06abdf71b1cf79e1bd271c973d)
(br 153
(pk 9 27 0xf3598eb4b770198ebb0186abe4bb262b966666280fbac9cb7b319857934ba15fa63bd4968eb1cdb9a3776380d09265197bbb90b7e5c0f834f3a949baab3ba6af80c2e8af0ae626036da94134209f568aa5e663d7ceb2ebb18834d7c7258340fed85bbe0f5ca5d76ab4066368ddc0fc2809950667de3b9384f94046296cca007aad62724e51b85bd616bf4302f287dc9a1e9d26519a11fa0d1d90506e748be7e8edef0f58daa81aded1a0c06c7fb12daaa6ea23aa7143e8332b44c501ea3293378eeb36880d761b0142a0cb5aa9c5516d0a906f51f45f70e1b188aed69d2f3b1d2d26eb21706f984d731cc3c13356fa0ca39e3aa4ea263cbafdc3b7c5aeabac377bcc637b6d58511bf1c1eec98a174c6f61cc6665afac4fd7db1c6263835ddedf5cb6d2dac794767bd967bc94033644ca2ab3adec605732b0e75f598ca6e653ba0cfd32c6e0ddd63301945567b0f5a2650141b96398cb42d7d26eef06e4a0d58857ca1dbf6fc0f894fd6880a0cca2b28aacf6f7837bf1baf0d76aaa2973698df73d)
(br 190
(pk 0 0 0x0)
(br 157
(pk 6 28 0x9995b5f6fe749cb588829d932d7dc376dae56b72aac0fa881b2f240fbf451e22ad45edef3de85d6d54a66fe78852ee24f01f0d42abeb74b6e50350ab79398aeefea17406e68d)
(pk 9 34 0xec046621d2eb145c2b466e6e510e1e9c64ed547e49fec93d6c04398dd1749c6c2d579d836db6f052695a97715b8edaabf8032eaf1f87afb1d87e3849f6c98797754973f0edfc43953170d8d7fb211fdbc578e4b9aeada0c05e66f3f80d6e1b4ba50ec04e915b6c2d321dd7d270187aa537a2ce5bb127d5f4326f1983dc5ac4564298749e30f9b64a0dbde9242972486d6e6babcfedb1d9f95fc6bb3ed5836e31fbaa6541aac761b89926753f0e58ccb78ac4563f90e3175f011c52732fb07abe07dfebdaa819ab7f07abe736f6785747129d5136d1663742e9317deb8ae6f6da4e3f10ee355baaa60981fef4b6d55627e9bc56ab29916e336ef9bf7236d569719882de310ec3cf79f925cb0ff8eda6dd7ac5aa92e84a6df3ea5b510cbaf0da2e3910572b5a5cafa5d2c3f7f31f8c84f4afb83d25aa94c71e3b7aec496288b0fa88577d36c6f49298ef8daaa2eec89426f60cb0f7de96dd6a927ae476b5b7df67e9bca6253f4ba4baa138d097a206293c9516d8873f5f6f7bacf7a115fe37bcb35fbfb6dbc025f62b09af5d174bdc5b6cfc4b344df5f8d355459b64b7bc706f4b93becda0f764273d)))))
(pk 0 0 0x0)))))))))
(br 92
(br 204
(br 138
(pk 0 0 0x0)
(br 131
(pk 8 32 0x3b8d43f30483324d30c670a834cd5cd2f06733bf065cd37c47f1f77af2ff460769f0e3d0dd701b8b8b4bc550dcf61579c674181d36471ab143afa55ed6af71aa0cee152d17bb9898776f511b70cc5bcc3d728ec1e7b25ba8667e510abff9e278dd54946be2d6dbed389f3e79cdb753eaa6188b1b0acce54cf8ef4e56f88e66a15eb29dfcaf80e9e77021dceb8f9069af9223981e874bc06474ab6d9f0a47e0834a7bc869c55fed075dc021ac13990be5b69b31)
(br 152
(br 98
(pk 5 22 0x124da62dbbd575d9d9549dcc5211a8fe5aab42d98cfbdd67a9c05d67b1d)
(br 174
(pk 8 33 0x1d05a5b01f9508db03a1cf6ebec4264433710881ee67419891823334b02cd4c50c408077eb8b2318b6c2632844ddfa6fe57d91cd957dba62a5b745418092da29aeaf73de06991834f6130db6cdecf49a6e6cba29a4c5015ee4b5de679bc669a67eaf731496636daae0723e4c2e490e50cd8e22b4dcde93068ec663fac213aafb75d14666c808d59eda67ad67b10898ae1c6a67c7e099e3318adc855f1d770864c26077d92d821510e78d51e62af73dabe0b015dd390a62bf8720b0ca9ddc6acb)
(pk 8 42 0x19a1fedf7ae2b1d88d56c5b57cc5b6d9ecea3dbefedee31e1f595f4f5d263d4bd71dfbc5f0ee798e0b9b02d1c8b1378e1e5efba668d90cc43a75efb9fdbdf61edd6a97aebbc8b5a476b917c560f67a6c43b8b23ac65b0e9de83155fb86e631281c2f72d19e1e9777608c66d691546fdb4195b7f5fa4d2f2d2e2d1e97e68ee2a4bd0c8c5bcdb190ffa7b923ecc7771defdcbbd561bac4c635eb12b4642662ed6e8531982eefeb757e3ade5bf597bb764df6336d13dc726c236d0dadf6f3a57c08ee1bf70ed886dd145503895f61ba0d25fa31e6c1d3d98a1a696e6d826181cc66d1886c3715506233fb2c2bf9a1fdbc0bde837591d370c661b211298d9ea63fafc869c6d13)))
(br 137
(pk 8 27 0x12a4333211f90fed72510f49395abcac6d53c404ee5ea79225e992f51672fd90c1ceb6caf4f944867e2a1d0f076de6c2107e561b27ca9d6fa7d0db4b72104684433e1b555e221150464b7ff5a9e11a444a9d4fbed5ea9cd0da849ed69ccd24a812dddfa874cb3d92d7afa4725435f35522579012783cda5b96f119245667d1c91c33423142df9c45f3ee186897825f897039d95608341e8536d7c2b1f83d6b17c4a395877155e8632fb79dfb84c974e1dbb)
(br 161
(br 159
(pk 8 39 0x2b7267d42150986ca60dd0e7b3ae3c93888fb9a3e9c91f6b13f6cdb0d04ff725b74fc6ab17d86e1f84c3d7d92cc51aa7aa20693d96ff95b11d9807b6a2eff84c1a7e4b05b346ab129944f7da1abce09d662dd88f3872b22db647dadfb9fbab7c5f05b988f18c336b7dba71a1c4506bec55496ed59bff7e116db05ae65b29afb87a74bb5babb42e1b0dcf6f79287d59a3cfc7dcd337b43e9ff5ac4370ffdedb376ec3f27b68dbca66fd8464b7a669442d23024988ead5277)
(pk 9 35 0x1aa3cd6a135cac421a8302b05b3197fb6ca206946d712a22eb1c9edebbab34ac21dd21d2aa27904cdf30a8a7b70d7b2603dac0d57e28d96154f935783c36da1b4337abf32cf656fbfdc19bdff8bdbfaf8230686cd975bfebf2b2289ebf4b1dacd1c9b4ac9e0402d95108b1cbfc8c7f7a4b3d95834233936abe6290d98210f5b698732d2f4fc99ede60d0a9581a72ff92d67e40ad96dfc328d7a9efa75c13baa57614ea5694bca242a1c569529ef21f92656255ad3ea1c260f756d60bfebb011aebb770e8cdeb3646c988089495335f256fdda48bc8a35fbb4d90ffac4af32649ffc1fdea121af59a4f63958ef82ea1a44f3e922f7e255cba86e96f35d675ed337de34de862cb7960c7bd87d0ac36e2cfc34d945ec828eb508b5dae8a7f792313db423c724ebe027760aa4540fdae1195894d68dde8db273947a210f7513c5431486f52266d7c45ef5d2369044fbf2be0427b6f58378e1221b12882732319bc5930e7adbd5fa5d01215316eab5848afdaecd4795808d7af99b8f0ccd4a98a03661d45c3d7536d0e479091f0c910700b1ea42324dd24825aebf316eb03ffd82244846beb4e950eafa7fbf77fc0e1a11dd9113992c5ac12177adf1))
(br 167
(br 159
(pk 8 25 0x36d260b4cc32db7c8e4dd7d3353c599d9f63c36f1317ce4ff0d7d8e32b5249c28fa16b8bedff5999b75064f773f039da769cdd8fb33478d40f1138713c571e0d45ca69870d87abb558ef6e91ff6db76cd81cbdb42e279f35f68510f95dad65556f3f558d48c23ebc1263e4e5afca66ee6826ed846cd9e81c551de189089f4d58489cb356b36dec0f25e64a174f43fceba2b1de2abde7b06a4ca6ab5fe08cfcd210a7e6d9356df6c5589bdbe35b481e164996fc4cd1186953f61df9dba1bcef7c7bc8c2ce3ca499bfb4330d48eec92ee1f86ce9714fa85c5547ac53d0b423e2cbbd620b15527658bedf1af9730466d42fb59911351c8fb714fb70085846e30a27c9911bb08eac6c8f7c7a1331c4cd8a7751)
(br 103
(pk 9 28 0x47b345aed35a7eea764f80ba534c9124c2e49a1c937dc433d9ce5ddaa950e1fc9dd62e478e67f6b8d867664bc28d6abccd8685eb67f0177992274a5d66461467b3baf846cd248d9118672c26876413a4d6c5c95af7549bd957cfef3246dc75a7afc46b77d1090ab7219bd083daeea27c5d26489fc43113e83f736597220c95ac2871b37a1b5d5b7ee930edd248a2f9a7bcf66f12324a973769fc572e57a5ce9244021e7f7515991aee1c6be6b978e215ae7bbb0347e36934f9fcde63726a4e518b80050124372de7017238ed24411599b5b25eedff45876866f3f882f38ff2e3d03f6bd6dda029735d754f9fdb4684436deacc85a96b4af98aec6dff0daed3fabcc5196680a1bff7a1aeda3fcacbd36a2c048f674cb9ff93791bd961ef1445dd62fafe6995b75cf73b9963196bc9fc104922c527cfe86f3cb8ff7a795fd7860bc288dad4379c344fa1289801617748460ded25c88c298a046b9537a3b4f90d0bc98dda0dcd07)
(br 102
(pk 0 0 0x0)
(pk 9 32 0x23deb1c6b992f7fe6d114398ff7bcfe833da6e66a11fb745aedb31b7c8340eb7069442c7e20808bdb306aff045b3c7034e47662c555e6438f6ebfe1fd781bfdf3dd3fc41154fe1af68d239b722e0b0d316f325e3dba5efff00286ab36d00b9b4723b155ff6e991fd8c8f3103527579fc4532c04422da60ef2460fef58eb74b837f7063412332dff727d480b0d8525cf213405d63e1ca14a110170f78b87ad689e37d553976eea06cb877fb85b745f93214fa018f5ea4d064701acd5f27adc03548655262118103bc9bf34c503f2116d35491ef77fde74da5de4de5103999e4b79b9696e03398caad9add13c696bbfe973b5ec2df254988098bd61d843e3a14c607158be19cd9ed5651378dfdacb92239ad50e32f2bd4ddbabd0a8f0bd3326471cc2cc13663ae6a6624cc988ad8ecb93fcd559fcf66ca6ebe155e5b475930d26c1c6f0d2fe933da6c0cb70181f26f2af479b2074da5fda03be98e19afabc913e8d408f63a0afa7f498d4eb8ce49337ee3f2d57d069e0ff35098e669d735c2db3b77fc9786925d4e90f4560f559ec336f0b17bb9a174f3aa9eaacf631f79352f4b3eafe1993c1c63a7cd833d4f68bd558ff19a1034c40d024981a06162f7ebb))))
(br 165
(pk 8 24 0x2f55f06d0a95798be8222ab907bcb7d261993c133f5ee463307a104f12dfa92727012b0169395809dfaa27ba415e38d8fe32714fe0d3e7bce2e6514baac913a4fd32dca83198396fe73ce23244ee0f15baff40aaff52e9f5d64d1c23039c6de142aa85bb217212e6d6fe894139e8b5c2fe4251bd162fae7aa1f9bfde2d7d4729badc5b379e314475f86036d75c9c52ff17907cff087892ee6b975abe2fbcb7ff7)
(br 176
(pk 9 33 0x21475b70695bfe16b6b95c99c5971cc6c067ae8b1f49c5fa9d29706926c5b6d3fc5ae4cec06158e7b7be06ffc86264290ae7eb8aaec3311a890a8e5ac22a2f0a15f5fb0ec8b8a82a3edaedf6d882f5edcacaf332151cf65f1cdae8229e98a02ecd05958e446bb3f8d7395444a3bcd82cf70a479d9cb2e42a2ce96db7d5f039cac79597dad0a815248cc46858f6db9b871c9376e24db8462a167b35a6b56fc477a10671f2e5b9088c1a3123f882b2e01857e9c45615f222d6e4a26edfee182b05ab6df3fa5db6513dc2d7838042bf3fb8fc068de2afb2387adf479efa8e576fdd36e3da15dc80ce9e2d5792f8a0ce2cd422f8bb81a81c8cfa0349b5e5421b71923abd664b75a1576162128723fdc83927487ae6b913f6c0ce1934c525abe56f71ddd72b737ee1b8b52471736c877d66605fd8e2363f9af69ec0b037a75212dd44652e7f66bb5fb8fd5e6f790d879364dc9f1ffd)
(br 159
(pk 9 30 0x23cdb2b11aac23421cbb8f7a11c9cb4dceeeb55b468b00434ee623bb8b1465d499a4dceb99b666603867c4ac4ffe836b70ac2dbe96f2025ade71167f4aecc05dc4ba93bae2b9316fc4c4316686892763f083175e9bd277f63cbf6693ea4b701fcc282b42069880bfab32484c0edf6dbfa0b3780deef247d48f7f661d263945ac437261c57d54f4e82dac1664d32de42bbf70e3bbac0506626113876694d6e1b82dd723d9afeb781b3fa919ae5afeacbf759b2f2ea8f6e277313780c92cc2b4dc5b469e7754bfa0f792310340cde3875c2c764d87bc93788bfeb7cef2b61588c2c6ae1dad555bb1d4c549c93a59adf7f5762321c4a7aecd1fbad30ee53a51e659cb04d0dc6c568317c760eecd2175bd75d8d9bcfc622fb7ccb10e2b3268955554c22cfe7a389da0c31bd3cc9835762f81faa3ae16a99f8fa5edb793cc3453eb0870b2785406ed8be1ba2e93887715eaec56298d83646199f41cdb50502c945053ec7836152df6c4de2ce519afd068542da3dd675e6e49ef13e4d2a6a0b4cc9e1fa4a4c3bb712bae2f5b666563ea2c62a906b89d7765b996770706e551c70e9eeaa3c3621d2d94c66db1373)
(br 133
(pk 5 19 0x59cd83c93b588d30ecd0f40f8b84f9bfb17c0dea118be1b3d85abc0d473a89b89dd52bb)
(br 157
(pk 8 25 0x3a8cc2d2de3adc870091b8bedb4d93cb7a93c9de14a9e2bb7307ae4c7314724f6d82d464905c2151f24411db6d34ce5b9925441e42c60dd2728bd80f7298e4aad277ae4770edb4b93dd4675c9ec0b517f0b4fe6280b34779fa1e8d4a64272d567b319289e8b06edb1cf358e7512bde92973fa783719aaf94b719f91576e4891dd79344b8526fd90cc15b7773698544f1e919c59a7728e0c97128bfd55d958562627a4b8a5d4b9b23124919c50abe773f80aad767bbd)
(br 109
(pk 1 0 0x23)
(br 151
(pk 8 24 0x15565d7e9a60aed82b2493f6630d9cb211a0a49134644a3b4f7714562988c4bb65ffd9fb7c6f298cd26afbec231524e498ce590859c566152798c366f49ea1fbecde234a898d7129cb2b6eba7b92f2e882211b4a8e5ae6f056fdec8d74883fc82f32b25d7d6d88f92645f95ef89267661587fafe0c4227db97eb75999966b795245b7998a8e18cac26af352a42a7132061684dc55e971aa0ddcdb158f454adc85c5648c4657e208fc764ac9d3dc8b09abc4ae973)
(pk 9 25 0x24eeafb0356cfe01fd9672a6b82bad36463243d5585adaff6965992c9e5629d7857e40327f14af51b74b98b107245fa787a278a9e7cd07b173e80c8e25b9e89b99fc33af7928c98087b317f21b1d727248e62d368328abf0a4983405e4060f7ec9532afa0c7295a0e14a2463989775c62105ccdb3d9fa7a42f5543f0ab960ab2687f1e1fbf5378b87d1fb2edb4118bad60b1d8be1ba2c0ce7e1054e2e0db08d7876e239ed9b6f72d8f79cdbcd71da0c8710bc5eace23b51193f89e4bbb8c89e3dd060f1d78b0d88c329335d6f2a3b009530826bd6c95ea82a327718cdb9937f60d32ade18c781ee669bbf14d1735c1edb3f0fd9ab707bccde0b1d93dec95478120c160f7d93c04dba1cdebf7f0cb97026b05dae6f3f9d20aa782aa64ddb91e6b8d92ef620b9f9666fad8f76be2758c493629dc76a32415b260a92c97e2953db5debb8ab706e3649b58d72deb6852dd2cc5a4cc015c9a6828d7025114b80b8a160dcde3d27b89ee77ad2f85f5bb874987a8f0ac5c35c871da3fec23499a0a83db2bc7))))))))))))))
(br 228
(br 138
(pk 0 0 0x0)
(br 168
(br 162
(pk 7 25 0x17c1600f35da76a18ef1116b17719a990c54bd9f05583be27f8b7c9f2f8cd8eaba9c778a51f863340892d31bbdd50674bb54dc61e8be6a87fa5b3969f2c95afcdb19c4845f8c344887768ac55130b7135da14bfc8e3a9f710dc697ef8241b9685a1a09b55d32cbaf090d4e8963aae449d2988ddaf786ecb)
(br 153
(pk 7 22 0x2ca18edad5320eac15c1b2c85770ff4b63bcfd1efdefb0eb186e1d298ed0c049585eb3367c8b9fa6caacc69f0ddef7169c6668b6c599f50eea84cf6771882acbf206a0cee74cc431af8ccedeb3a6a37b8cb15437bf)
(pk 9 31 0x7e8c161315f811a4377d98d4e09f9118a6ee6142af5aa127d7ad18f9ed3e7915126af92d0d0a8feb61590d7049d6eef309926b7119dc665ad18ee042d7e86a33308b04a699dc042aaaad1a0d963af4654eb68b545916747b43bbcf0f7b8eef262fdc11d9abfd31dddb12308b41e1349abe660231bf390a666169baa7b71777a5b3fb7b9dcc61ba0d0b87b61c753f58d91989866bb1141ab391dd37ee955eefe80d0677f336d87de231af821d4aaf4ee037157c460402019f7bc1efdd690c54c3d0ab45d50dcc6777e86586e70ed162d9fa5df5784ef1ad32d0912d3335dfba5ed18091fd6abf9184f61b856f43b9f70ec123835be0372becd7ed0ce243dacc26afb899a1449e55f64755edcb719f995f027edf99936083466ea87a2fa1b88ac60f102437b3b455fd30839da936d38a77806ed98f0d4cfdb11da0f5ea6f85ba833d9b46e298af467f565f6198c6ae29d38fdc3758bdb545e86fdac6558ef9f1da22dea9df6594355cdab1318ef130e956ed09e1437553e96cfd31dee1d8c74eb755d7a1368fc80dedbfcd)))
(br 152
(pk 9 38 0xb36833caabb8a937aea3f277bc3b26d257c77343a851770eb91dedf22c5f15893ede78950a0b124ebad7ddc229a664d1d87a1e75a999ec72157dbe3bc1e2d59395b6805133de3ac74d3708977ac52d99a26098d32ac092de792df457193d591fd47a13b80f58054cc7930dbc43824f6ce969e355c164b7f58242256f19e6ef1550642e2d2dac8cdec8f0724d5f05acc1a60a7ba9d38e2c3d691942e116d34cbbd62f7a4e867b2103d4ce53d958dfcf212f80efd24c876c3a42b27590d3885a2260588d823242de4311b6a899e59f268c23e7aaeaf8550d1927bc28ef82025b8b63cabf19ebf9866d702c1bb6fe8e951921880da474fd2124fbc2beb6386ff6639aa5d8107a6e857106a4d4126fb1c06935b9641ae2078f1271dd6cf31d779aa691f6594bd112d111c988b71375a3cb40263c7b3f04c747bed2684c7fe839cf5cb6d3d2dc1cdad18d4cfe52ad0839cf3a04cd48736ed203e433a6e09b7d43adcc5b77b16cfa50acc34de4374f43b0ef7df65907b88d3d6559e64f46c1689a336d7cbdcb71df590e15869ebb4956135a5bc63c7bcbad9e0f0994c0e6e1)
(br 176
(br 169
(pk 8 27 0xcc0bcd57d065ee461d028f42806f4cdeef3f41048d9be5fd9235952100bfa0776b94fd6d9ae8512909dd76332d0de46b3957949b71a86eb59d2337287a09a8ae5c64ac7930e517e8209dabbfabb2b05725d437714750d6f5d9263c6af237ae5b6f28bac38d7b5fd592dc336a446c23379b75eca8080cb21181e142bed0676e851cbfef2b31937ae5da2301c79dd5f5d9d86a8d2353c96cabf7714d14bbcc226c90bb427f4c82e4b5da1bcaaefeb8cad5ff3215d7041d55c05fba8770eb581e4a08a3c8547dd313dc41b76d96e0ee3609dd575d959da1a05de91eb25eadc942b728bef5d824b51d68574e6d)
(br 84
(pk 9 28 0x11701d1d57957ee1de33646242ed754bdef5b62dd7ae68f1c882fddfd06b05d555bb5c62a45d8d4e5b80b4b0753b6c047445073e1c2e4cc6feb8cb77755d7612d3d85e4ee3999aacc6bb01bd754ac3a6b9166376af40411de8e696b33b8461aed25484ee450160aecfec9886699584b55f5afe83473f318b8d822a21018f6f0eaaee3728be1331b6d1e86612afd43d950dd4f7229e2e4a613784c3d76ad6ea735eaecee867569de5821e0f420e6cc7884ccfaf2ed7585674de396ee4717ad7bb38a25b703df5c8e93262b6e3a70b4dd6475dfee479bd6e252394f77171d69e22d0c1c8e6f15466b9eac11cd7ac3577f43341922db5a66f189b2ed3a407338de0f45dd5d312a115585577f4ec12c7b05d40f103d4a9d256b6eb6080fe46a250ac28bd35d0d0a2aba65e99f101c262a9cc43a0cd9617bdd6db05cd338879d53a633ce4c09f138d88efeeda11bc91cee6f368272611d5dfd35a8f3bd394fda0d4e9b54efeddac8eb8f1a8eddaead6b6c96c10189)
(br 60
(pk 8 24 0x17647f589f1e0fd6db5482c96e7c512fbbc6f3898fbf4726b43b1e2280d0ab742c5b224e28943e67531e31ee67d03bf76d83daf88709ac4c6513dbde1dbba73ad376c842396ef0b66349bdc44c78ee0e92855baec160dfa9dbfaed0e4a206a1415b755c39bd389cce84dda845ea17f534dd36f145fb972591bb64d19cc55311083462b79ba49194e9b8ad25fdc2711650d2a716f5b8ef38bf74f462d1bf537236d389371d49b98933bd649988f6762784d0893733791cd5f338f68da07717683c26b9b73a8ef094e03a4c38fcd)
(br 170
(pk 7 17 0x3fa0d955eabe0432b7e2758e53d4e7142355fd3bc51718a9bc7d2ff49079e789bdcceda092aebd49039cc9609f92af5699d57794fc4a79a6fe9982aa71d28ae41e7b13c53d599a4d76566f352ae15b9bb54f9a716d)
(br 24
(pk 9 33 0x5de21b1af47628d591ba6310ceb1288be3b0698c3d6fb8c6a848d1e8974c8932dec155206e51355d15fa5feab5ee319b88746131090b6bbfac7bca34e234ddfd25a3dc5ba93c26663f4940dd64a2bb57d43adc72429aa0def7ee86febadb48bb8cb23529d125bf1ed059fbf16253684fc8da6abfa4b1293defc10c4930b92769c4b2624b7bc9e279a927cb044a045bf177044bbb8d5a8baa5b5386e1450fbcb21478b453de8b9197791239ed11ea7311c917352f743e4926b8ccf6f793c6a4a5bf19e5b41c0eaef4f71645d129b9dc4df4aa409a13786e46056c5069b9e4add64b25a689d197aebfdc35e98b7aaafa4eec1548cfc43b8a8fb3d6b4ded698ce11f174cc42a88dd6377be9418ef37402ba60327c91088583371ab469a6317544381b91d88ce92836a96e47add1611f11a977a244f119d18bf4bd3c8982c75b62a7cc974c356fed0576245d3c9bc92ef7926eee93713373)
(pk 9 22 0x10d1ee635215b4ab9d289b21fa0f2b2c89f572ad44a749b684d08a2ee2cb35c427246a8ed5f8904674afc4a3cf62502479b4f7a247673eb7f7c8463a921dbbed1e4ef119a126e04620f38f74957d5d85f72917eb926ae21df6d80f2b5873dbdea93eaed26afa6e33a73c90b69db1274d3cc6ab4dc234ab5467155e552470142add765625369a89eef7a5580463d30cc26465bf93dea24b2dc59beee994517ed22e59a710e552603012c8df7dd4ea9cd16526e90e96476b709aededfd215b4ee16388fd597bd0b8cbbed1088fa679269f6e682635552230991e853cb19a65ea6ebb6dbaa6a2c9291f17797695f893899b99dc669d3ac74f6030c3ab2c13cc2937512390a470b334163a7b28869c5ddfd1cdd49e4a4abb5fd39046e6f37a27c4c9335e50a3a516d07))))))
(br 184
(br 137
(pk 4 12 0x612b1299b05a20d11a14a27b2c96edaa7)
(br 161
(pk 9 27 0x56d7a326b945857e5ec78e4b26d1b4d76eb0b7c861a33267733eecbdaf847b5c8b6db984a57ecdba68ed91639b5ef47338e1348bddcce412b9477bcc33328872c2b238f8b69dcbd0b37bc9ddf14afac388ce686722b79016df6079e86727dd9e3eab710e55f8f71baaea6d3b879c651893d71cc53ea877a432b0adb55624ef43c73393b9a3764a869c66607ed9446d435936d3df097bf67414565ef12c945da31798f04b0dd56e87ae2ad239f56dbb5c659288a20b7543cbdc26d3be78e713ad33ca2597961104a66bb94960d47a244fbbc1164cb60944bd6321f52f7083d12f63957e1e9d20765aad6263bdd693b908caf5beb11698f8c85dcb1073d530a8ceed79111cf7b1d3fb89fb63b90a887773fb1c5820d74aef097a93af9e4e2b3d0de64f446d1cfefaa89f3)
(br 131
(pk 3 3 0xe24f57c33cf)
(br 173
(pk 7 21 0x23cd701d3d5f01c8d2702c9fd4cf1510b1e0b21435ec0d1bc8d1e4523fb5c603e15d5c55a50dbe2fa4e3d01d0c15ea564788cec37869820785db14382e16ec436176aec1c5f032ecf6856690abe1531b09162be274d248e4f6eb9456af98e4ccf02e4db5fd)
(br 188
(pk 7 36 0x1679bbe37e4f422116d0655954eba397eeb112d44d96e9f8f8dde8054d34b6537932cdfedcf711be57ce709aa0e7737d08f2b5bb5c394d554a24f3b9bf9a95cf3ae99642d6abee2bfc0fdb30ff4644ae30598d27)
(pk 9 30 0x6fb5bacf7799778ec4b6e4aba4842c6a1e855c5c57f403fec2b7480c9edb920e33dbd5f1041e353a43d7147ad6831db8a72e4eab0bf620c403fdcf701fcddde023b20178720bc922c8617082a63a78cc6658924b777bcd9a609930b0ae14931e4f4cd937a15c197bbd9f20394224a82e480de57f86634df893bf22c4a353b87f9b2331dc1c674b65df93c9d908c4b41880baed272d609ea81e188380dd05082bd2f9bd17190bfd788049d051995b7db653302bc7ce312c78f3e605dbb6dd33b9880263cec2deab4615aee0c4919adcb73150f3dc04baadb12e0936f8a3c7d06b58698f21f3dcc18fadbe88bdd9efeb7ba2a0d626357c2b73796d02a083f7250ae629c3078ac6de2ab015db44ff855b35da191e625155ad6b91a32b3cee83c2d535c8c44f07cff0a93dab4c3877a88e9b5ef81e5be6b689e350e51f6e6d1b4cc1a72dda17ef3c9236f1af8dbb610f29965ba58ccb7e2f2c11c9c6ec3338c7add6b865d8692acf7dc29be0db937d723b6d996ab513757e39f1af86babfc3a8723b68399ee5397effb840f6f9ae51753690b041a36c999f1e07ed))))))
(br 84
(pk 6 24 0x82e52b5f737f8c77bfa14d17dfe1ccd0717cdfdb12c77a1ba80b79be6d32a724fb57210617638476d72a877537a2ecf0efdf2f7e998e553a7df8527058941e63)
(br 188
(pk 8 34 0x249beea0adffdf33ce433feb2d7abee68a444337f496c1039ae75dc135628c2e67f90679e3a537557d0ab728dad4aaffc228fbc8be38658e4af3ca68bbaaf4de3b71afbbde75288aed685f0a558e6a7719f7a8b99edee2feb8b42ec7cd24b7f6c70ebdc2eac77f40eab0f2483e198f271440e8ba10c73a86f276fdc1e63f18adb6df3255b187d3a076fc497a1441e2232cd71a2e6fab924b963e149aec5df9e493a34a16cee2ef4247e6ac8cb3b9d56f9e590b30af5128f19710cc57e62177347e4c38261afd38941de11aeb202e325704877c8598fcf6f9b6b70d1bd538267dd8b76ba3c1c72cb271f2848f2519eb2adb08cfbdbdcdb34b0576471c9444b2601d7af31d944567566bb67add8e150b0d583122f7cabec154aece269a7ed)
(br 196
(pk 9 34 0xe41cc3cf379b441768be42321d8901eae76a1d390f1c49df7695544377bc3bcd4c3b041a85722da1b6d3fca6322aad21981d4e67dbf29cb71484cf2f9b60753c5f7d2a3a70c5f3796b3b395d743b39376fbb34df32f645429e7b6ddaa73a9078763876e3728bebd68d825d36fbb40ea75c866da715da6d5cf0e354c51131c096b1d876d58b9a39a19b3656be57d0c74d1beea776b3f89be0e4059a02d8ff402da4df20a42e268a987009d8726f80920b94878706639df213bd6b2aea7329eb1cac33fe9da74cad439725f1de36c322f9e45fa9966f217b480b47efc23adbcb9e34f57eeef396ea862b154e365bc86ef7aaf27144758c3780f244907d13b73c82e422b5129e25577536bcbde1b8784b07714c66c90bb4512b369a26e9dba22350ecd3a1deef2497dfd0f43ac6bf419b43c926fe7bb5fd0abf73698c3d85c87d4925533e9de4377bccf53b1d7dc560f4f5e437155efdb5ca2e1625)
(br 198
(pk 5 16 0x35f312597985d9a658defd2ef5f7718cbe2cc13a31de02db03f4557)
(br 170
(pk 9 26 0x6aa171898ecb7bd82d568d76e9a9c96fe89e474292cd4df07c982ae271bf327d99c4bb7c121278274163dfd259845baffa78d73119e6e159de2c8af3417e173783dd368d2f19d3725b344394c62e63fa21daa5324cd5829b944ec3559ea710e2b4de3d7619fe92d6fd61f70bb5a2bc12c166a10e467b42de4e093049aaaab37c83273337ae4c936dff57627aec1ceb2292ccd5557d067352f923f52f33b0512f6aaeca63233ba64b7f48f60a874a8c9b4d76dba653cd025a46dcd238d50bbac67289845ba716e6c5b2befb5df3722260e692c7232355bba67d499881e2bed12f315a526339778d7c84f5960a150aff31c3f54cbd7f443a6e767f5f48bd381c84a21ce17e38248ba5bc8579a6625aaec731e3ce34e495123d8f373a630881fc4fa5de1536abefb6ea7de9c475dbb748ead854cb799469ee2a9dff1ae7a14e201f592c34cfbb1378ffe95f6df69a417e9c5dfb6f257d9e93da79be9e789ad2b35acf5324c1ecf19ba6393b0c8e56937afc85fa7d9778d59ba78edc7c11b6594a8afb59e9780d249e33cdd1)
(pk 9 36 0x935deb747a15ebb88e8fb02d641ed132ceb79b7726f6381dcaeaaca156927af4cb96c232c90c31f769e302dd7476879de41fee2a8ec373b7de6783c057a3b73d1eb74291e0ec171ad6b907a073a11a119fb7fb90cec07c9f1c93ca94e2a2163f131cca8a99be5ac0e0f1dea285ceba2f76f1febd32c5df0c434efdc551da0def116c1659ea60f3115474f05c77bde25ee8cb8a5bbc22d9bdf66d2f893ad99e2aac84d11f9ea6b73b5966d24efb3a07c338bc632c7a15165c51def7bec84bfc598e1deb21c85dda429bd6410aca891b357ac67131f3e2e0671fe752f01bf3ecb2fd165f61bbe552d86e8f3ef1d7a562fbbed440e2cad23bb62b1d99ea67e88701d8d7ecd921932db68576b3d4e2b5fc4bc89e3f1f42fd35f96ef0ff7d8438b3eb99641727b8f4349d97aa619682e5611b96719c79f6913dd266b7c9304e8c22d89efd12f216f715eb040ec71df6856ed89538861b5bf941e5685c86bd92fdc0fed29e2e1d895a427c9bca5e471c8340650520bb8bec860eb4887396150b81fdaa960a247eb8a2b0f4e8fd07b3ddb476b2c6e608d9a6d5ec32ca9c5757)))))))))))
(br 212
(br 168
(br 138
(pk 0 0 0x0)
(br 182
(pk 1 0 0x13)
(br 102
(pk 7 27 0xe6c9aa707a69f4142b4c9d7ba432b03f1cfe84cc415d1a9bcaad3e4d34fbcc75067e791fd049554e26408aaa7f120356fd69be89d157bb0575968550dd2db96448efee60a64d42efd1cb68a6e6c8ffde792aee63f7ee72da23acb037ab199ece6168e626cb57cabeb014f8ff)
(pk 9 31 0x117354bfc3fdc5a3558957efdc370aa60925b1a8d350484d4f353e219d74e6de22b55ca62aa0da345c361989a7cfcfd2fcf6cb14c844b76cbde4b64609b47e40ee6a7fad766ded0a6d18d7ad7ef2133f5822342996bb0276a19d675d877f46ab7e988606699b275e8d41223098e7e4e59aa1fe7e9d6cd3f0d805da5932ded561f9ce7c4abf311e4ecf22afceb7acb76bab35ee0d3f5e655f053653118096893a986e33867b14d6536fb7eeaabd6ab8e9827463965a1b337dee8a19dd3027e9554e584cfdbdca763b7c750d2d9ec7212f5bf4c754da36b4c5511af719c279aab0d9cb7ee62ed0d4620cfcd5cf81e3bd0df696c26af8c4b37e2f50c4c3d0ddda594fb995718bed729b7681c737bd7e377bf75c9b5f6edbd2501ec71d7586ee67b6ad897ae2ed57d06eb06c48aabd64981ae4163565e75db81396ccc33f99d6362a855ab609fa1de4a60af7d887f1279ab826b2168dc6b52cfa8b8946cbde8355c4a9718dd96416bfa1e4b7bd27933f4dd1de63ef3609c6becd60a1319a9826317bc3735d5550d374d9a6a96e9bf5c2d98ecbd1))))
(br 264
(pk 8 35 0xcfaf774cd57450d50f1df90999c9fbdc048aab9745b13cbb93fd47709859961ddf856997a2c5b19630e53b454c2d7db6453311664bacd166a2e2f90ffaaf8cd243666a7edca60d47a25bca73f4c6eb37bed25efbd21a9c2d6dab831b9790ff418aa2cef8dfef0f5171be24eefdce8356f2980a9d246d1877f344de37fd97f575ea26d2d549f08e4c1ac117b3f6e4779015d897b453b2dec1301e9f130df8afcd14a65917b17012f7a3c4a535fb797bfb98c4796c90efed0a1d9d0b624415cc21f50f71eb25cb6863a229cff1ecac4c59ed04c6c33fb7bc4144a3b9ec7)
(br 84
(br 182
(pk 4 11 0x9f029a6d13694def4914c3c2bfb6aabf)
(br 112
(pk 6 24 0xbded4f9ef3f6c47e420b5ba7c4c7436feaf49698fc09b5734370ed5c05cf86fb4a621ab0a77b9a8cd8ef7b7827246d74d258ef78fc62356cbf7)
(pk 9 30 0x96e2c1498cbbf2c84f13337689f7eed167f9bb4910ba2d6c428e09d5d36d545fe1d38ada6ba48acb28f638da1e6b7bbc3a76fb2d79e7e1b8bd3f73082a7d8d7e0d13cb7069ae1da1a6e978f24e2ebb0ea4e0ea2ed61d32fb0d8d7dd116bb7499c936aaea74fcd810575929f4f5fbfa353645521742268a75d5593dcfef73c8d73b4929a6fb5aaf593e33c2809c5a172494c4ce2e6fb7eeab8329779f88d5d64f215048ac16fb9f538cfbb591f79eab27cfccc49cf9b99ed6e8cf360964d7794f93c1a422a023ad6f9e195ee4f39e39b459abb041a5b96fd70aa74f90cd8671292b2fdc3fc554b67e996c77bd0b6837f1f1a9d7acc6bd218cdccda364fd574dd12a7799a61b2660d5be8b55771e70521df8edd6c70dcb267bfa4db984d1658f2ebd44c9159b4f2779faf78275755831595311e19ab4bc93451de2b793a3ae4a2e1b9faf78ef5386cdaab1884d9b7249250f2e5b5d00ad6980ceefdc7e998edf6024f1547536e99aa19f5cf826337965a6eb1cd7fa1337b5aad88264f34426d933c3bce9cccc33811ad60960a0d7455baae731301bf2c46c35cce620e48eebb71a83fd82a7a15766c80afb996777f6f72afb4733b42c363b2493e3b556f)))
(br 96
(pk 8 32 0x437d92e6a9cda5f6479eb8a014a6feea250eaca5f252daae77165bc374ebfa1b7c85aaa795f1fcec2e218e9fb552ddbdb44f42c567599751287eb2ab8166c90b7a5b3b9de4f704971c8ac4793758c895befb55c340f1dcf27a1b4633d0dcd94dc4a4f6fe4d667710f15048546a587f225e9ecb7bdaab069c3ad6e7f5613dfe4dd8a73f7ee75d29996b937895aab1ac4cf06dbf5c8d64ccf6f4f319b20b0c6480c0efb298de533fabe312be178241faf69d820d03beccb6eb5d573b95fbb10f9016f3863b6eb047e7f0390db6dc4c6bbcc06f787f8aa978ce3bd620d31bcadc84de4f75b5585b2f4af874c76bb7416d538d0e031549e99c1335166c56735a72f1ab37bf0d7bf50e0d55ca66ba0379ab634d0b6eb216093f343f04f3df6bd37aae3ac733)
(br 138
(pk 0 0 0x0)
(br 216
(pk 9 36 0x29d4d6b2824e1faaf512352699d07e93c3bf47787e7f6c956a675d1eefbd7de484a7eb0b2fe2adfce90b3dbcdd539b44f42730e5913cc5b4bcf29c6c5ead64586c4e2e7775823cf0da7faed662b193bc927acfc733e247b504cb876de55df731d173b8efb73f7f4a735128042659791657ae2a9cdb3d061efb8de6a977f42509bd827c43b12fe538589e9d369ec1e4e36a9cfe226acfd8c396cf3474127e6ff78de0ac64b2977f5c5a9e7abee805154bbc6a9de4177f7ee1b98c59775c8959e42eb7bcfe8943324fcdbf616512978ce4cd80e961c72fecd84c3d92ea2aa5b368ce7e815babea77292596ab3d989567b67b790bf5a4c7e33278cd2f19c568bb8b364266d608c5371182684fc33afafbb7d56631287f86e4f47648de049237d584dfc165fe7abee96c66fd00a7aea96e6c1d6f65addaa125edfd2ef0ff7167ec9df6b9248986e2505a9cda658ef7bcc6abf22f732cfe263a9e9b29b79759a834cbd9285449bd6ee5775fe0d59b92369fa9d3d3d9beae20cef60921796f9cb0d81c6a5318bf70ff17b4e8937898949ec91658c137db744a6629c4df6d1965dca7369bd1293d4599b73)
(pk 8 27 0x219658dc5a6e8ba9def32d7dcbbc1a91f6a824ed398734f63aaa6698897b5c094c551ffa65f731a12aab37c8a6ee14de5fc55ab9eba9d61aa377996759779966d0253c4a37f69254f9a6698862a7f33d27a550c54cbb24dbbcc85dccd5bbcdfd32c1ff5555f189b29b93d23e983beb33335fcfd34c3f29d3cb16f0edf6b13bcd91897ae60cd3c1ce2f90e4dfda38f5b694e043a7593478cd0afeac9e555624ef3e3986af58c8ab0262209cc47accdcab97922c929633efe877733553bde3bb2c93da7f9b)))))))
(br 220
(br 168
(br 138
(pk 0 0 0x0)
(br 154
(pk 6 22 0xdf714370ef199b3e5eb0e3976475e878e4bd153689426e322de5ebadd270f5637ae293f56659b44a6309a6ff7309cdfb83526ea1b894277efb05876b289)
(br 131
(pk 4 10 0x1e69dcccd828506a0ceef7ba6ab)
(br 184
(pk 6 15 0x5399b9d399f10ccac332a85b5702cc5d34181ee574d5f5386eaba0c8d77841aafba8beb905b16cf604bd30c3d10aaafa0dc57f3b984dd36d38aa037efe4f2616d59)
(br 84
(pk 7 32 0x1d3fa4c96587ac6bcb8e4d53f5e6253f99658894fe611f2d123a2e154bb764cb233bfa4b01b5ab3444e66aaf774d824d4b70d6084b0a8f4fa0d37003e99aa553ee2150ddfb98cd54dcfe1fe463643beacc6658d253330cc5542eee9b01a33a9afd3ef29b82cc55d9d7354d93f81)
(pk 9 35 0x1692f50d00bd362daaa8edbe377aaf9a313b964e32a8cec27b19af7534fbc86672c30e8bad2fa57b8c52f74defd26a6cc674ce981fc4726d66bae1791d7df2a5e8abecbbab95714d5fbd47bee9cb179860c4aab2619f128a6f2fe75bb8114c70f554553967b7d2591a44b629f0054ef77d98cfe1fe6cc2d8674f9643a56497eafa46749df69f7bcaa105fd0680ad384fe253bc2c5f4abee31bbc3bc0b82fa622aae2aba964c62f9ed76853b8cd4de65b2add34b61b895a2b71adf8bfe117e886f2e994d7e5658fee0ff8b87a7775658cb01fa4d45d0c3fc0f45d34dcb777a5b0dd7259b13f804feafbf7714b233a5b3bc4a93becc69f74cfd41b543de1baae9baff34ee1fec3d6254fb9855e10697792ef79defdcb203d8593475ef53430ef9feb3adaabf3b8d296df67e9ccc61b9fc4a65bae0716cf4fadf48c40d47a1564705e5b387b15553a6aab9a017731a99fa408b98cde4737bf49a757b16fd60dc123db557e3d9cd9639bc8c494537932cebb0a5b7f85c27dcdaa55e13f8aa8336446f79dca6f3ad3))))))
(br 84
(br 112
(pk 8 27 0x1b27e9ccc620a85c1d33965bd08844ebb55e62abde1ae174c04cb1aa4a7f10b3e85c0285e98d2355daae35fe94dd077b82609f691e42de6598833e13a7da73716332129daac9a531aa61cd0a8d705814dc661b90a0eac4f214d30119916b976a9d06537bc773c4fb98435675d07e15c8858c4a5db3d623bda027e94c414cb72c6c8edfd03b8444a31742255fd2833fbed0a41d5c319b9652d95604c253b11ff1c6fed9230a141b3c4f8998d574e41ddaae55c2b1ff7)
(br 160
(pk 9 39 0x3301ce88727c70ed58d974a24339f11c1b3700fecfedd8eb45d3e65905bdd0685035d633057e97d8ea0ddc897da5bfdc0649fa6d71843e2d935de70a8e59699aebe963a7dbe3ad94ba14722b5e71bbdf6b317bc286f4c023af3b54fecd3279d44ffbbf21b687712e32fcce65a66a5d84237e5b92d171aea7aec670a9d771678d2bf33eb1d7fd1845fd6785a246dbf96c35d863a850a8346965a633afd089f5b98fd648ebbb793e5502c334b996770a93fd576e24b839b4eb9f0d12e31b8470d60aec55419880f4bc970ef7a9876ae4980dfd259263dc4673aebdd826ca5b1173b435d9dd9ec719ccc930a02433102c1ea6b2ed32d31bc0b2af6e774f9664897c4cd2dbadc61b94df6bb188d4674196f7bb99624a13c93f48d53736a0c1b0d0a9f189658215715d81c8f89768d2fe3899aae25a7)
(br 119
(pk 7 26 0x4f9f7160834c6658941e5ea7dcdaa985649ff24f954f3124f9c886acde535cde93c067d2f7adfb80ba1745c95c233b7d120d365e4bd735f8deb2d54ebfa5b93cdef783c4ffb12b8c8b2996475739e0dfc4e84c08264202b5bad565efe4fd3f94d85ef2cd3806147fc7)
(pk 9 34 0x1d5b4aba75b92b240e53adef4bdabbde2a937364055b2e2e635fcbaccc4999a2e4ba759b049e49869c4e77613db564f3db3e12b3f6e42f2a72c9bce66cfd92b1237c1e2fa9c4ccb059cd250609dcbec8b155ef75e7b1c656eff80d27d675d0b683336f7598c4d9398cea7793ba25a22dc6fe9aad069386684fd189ce7c6f3399bda2abcf12494eeb31ccbcc98e49f774dd663b9cdbf6e6a93da2d742ecf13f26ed793b9fa1a53bcadc62d6bcdda48a6e7d49b459f76659d6aa06d74eddc4934f03c353a244c6642e893b15557759fa3ad56fca64949babdeeb00e9e3732cde21ab609da070d36576f26683b6dab2a8ab3783f373cbd1ce496e260f53884279e4fa783bb7ea7e8bdab629c53f556cf1de4f2c8ef89997b996f7a98a6e5210efdecf06a7cfae2b10972b43729576fab03b3ccc074f0efbf7d962cb24878d2746dc76ab84ab5fa4bed8e5906b844693797f9a0a6bffa5c6adc6fb6389f26dd3ef2896aafe022dc4cc6ab0e8559e6bad5415f2ee35daaaddbd829b8ee846727fe96394cfe9385))))
(br 96
(pk 9 36 0x38b6e56e4ceb7dc5bedfc845f3968b996257eecf66b8d2fed44aae6b8ad0c2727ad2ea08e1dfbbf24fc9b2ed7f14c4e1ca7b04f3768955c87d5aa9dd9f24ab49f597e5f80d12e2feb30defecf43543aecee49f236a7b55759b29798a42b23319f266e998c96e0e71a2ec13f8eebe75aee9cda1b6fbe3b557bcc125e6e57cdb4eab5d833bb24937f375d71c97eb7299aeba6962f4db26cfcd2fd8e0f3325eeb3124a4c6685fccf4196f83edd439d49659436b4c676aa7f07d7ce9afd3cdf337daef0485bd5f5926be4bbc9998f261546676678dcafac90cb2c1533f89c0f0d54d00a59154852f5b996ea6ff1f6e11be2ccad6bcf7d8cabe0aeaef52e6f6aac77bcafa793d591c5eb790f1d7e6181aafb8a5949157b70896c42ce78deda1ca4f08677612b5c6d9724d869cb749f21d869a71b7ce69ba337f57a8924e9c0e0d41bca11d69d856fda2c9fced6d0b1e64d85768376a4adc5541a89323cefd9ef27741b3487ec61b7368db2661bd167b4de89af898fddb569491581df609de8d986b71089cb9891dafe749eeb6aaab63)
(br 216
(br 104
(pk 6 20 0x42356f7fb3aeb7c677ee7b26e7b34a0447d423f7493489e15f749cc6ab9377f2b604dfcbbc6496c1275e824674dd52ab9278b7584a72811bf3bb55)
(br 188
(pk 6 29 0xb735d828f4983413cd57c2a8501a5f7c0f84641642a7a3b05f0e891d638df408d7d64c693aae37f0f922474b2fe24e167b79dc27)
(pk 9 32 0x5da3dfc9e9d49adc7faf98df48b2463366aae4f69c4aaffedbe3bc266c94c06331a8566cb1df4b35fd37f96ac3159c253bcb9924fe276aa09ddc891d076add739685b4b66b4cc55709d4e3f954fd29be93b86e739b21308463277098142dd883fb64ef56354c54e3b89c8562fb2cb5539a6dae81302671fea43544cd74d14422bf2ef19cde311bd6213cd1984e35794dcbca74f470e66b129a7a35c3bad30247806bf8e09e6820e7ac4a6e31d3fa7ac7b7c22be3a044e1184c9385aae66e130b05079e613306277c80556e2f1cfb1fe144f24ee1ab846de2d4e77638ec4a7e94c753d09d09258daa8dbbe4826e2ca63ac758b8f0964ee35379fae7824abba8aa1b82dca5909daa8ecc6fb3b9bfad0223fb554b987a82c4ac77ee1d67ae54e0b128ed8e9389d5f2f552bb7955f8ce33ffd964ee00ac9962ee4bfad6a7369fab17190cd98ce6c508c4ddf467825768535a66d3ae03233544c3758a5cde5371babfa19ac98a7eb1f099685b41a24e563a25066594cc74e66bf89733f8cde439a7471e6f593d773ad2526851d2ca6e2342d9086e5331b049275a627164ff3669)))
(br 72
(br 240
(pk 8 32 0x85d623bc23b7b3e1daba2e85238d9b33ac2e389dac89776869ba0e4937ef0d3249898704fd0cc9b6cbb8e2cd97f477cf8cfe4b17169b19d0b5511ebb9fed03135c2b365ec7bb5c72584064dcbc67020117df0b87ab531dcd9659258ee336becfd53a4e85b2ec09096475c9668dcee271284daf6a40be96aaab7f2493fda6a80909ca6c626eed354d97d2771a8ef9f29894c6eb73)
(pk 9 38 0xaf908c5d41e65d5baeac434ce59934d57ee59012b905a69a5b717a4d0eb3d7a0b03b1ceb75dd4eb75d558eba4d0185d34d0b633a0c5510a17f784ef6334274b69ee3b2c8095ce934ef3f536190145d577d86955e160aa4377885cd766c557509cef717d623facab99cf8599b0b13e046949cdd060138cfe69846ba6d3e0416bb31066d5bde480ee4cdb646e03165e15e812f7354cfdd8c312507b310203742253cdaaceba3bd3e18c9bfb5527def2c95647838ce63588ccef1fbe1708a173fbda25aa89747e164d00e0af72ed963d9284fe46119c97582c3fc4a85daa98c60bdaec06d540e09349a1f4c9f1bd24cc8f37a076aad77d964cd4718fc4640c93d9a6c03826d1c97b77da06eed9f57cc9a75cd32ca250b9aa588140894d9ed54cb12985d62719736d14928915acf5acf6c74193f0a530dc92c9af7996c1213b55770330c1959b55370192f49acd76869bac628324fcaae473ba158267af5f6c2e3bb921b894a66373))
(pk 8 34 0x66e5539d39f0ff7ee3ab109c77867830decf4b89826464ff68ee13f5ef06e553f94c8f03564eb4e537bc273f4edf30ccdeda497f0fe27f6c72c4de6ca0dc5aec1a3bd25d3199d3b427d2698249266989ed2edbbc066c8997bb5562493784efc6aa13f4fe1ef359fdb859346f3b52749a53075d1dec9b84cdc5f59d33544674c5538a7f37b55204f0999db7e0989c97b13fcf40dc7ee6abaf8a24b2d268ef1a896de3b3e8111d34219ee3b7e986eafae42603cd378de6a918aa74ff79e93f06617bccda281374da2b1ec4a60d7e97f0cd96dbbc66e130897b99bd98d25529e0811cd139ea0c557bc6acf9965375b9924deee2aaa1497f496355bb3c0e8b9d2f791cebb7d5736b8cb268a0b2164d6cbe91ab7e28d773738b773a6fe9e94c62734fbb66dad3))))))
(br 196
(br 96
(br 113
(pk 7 22 0x3af843f09c9ddbdcd192387312ab8ade39fc4e0783a9ca1c4c399717a742c7f2517bbae2c7e0f7a74ddb6fc0f7c2bf71692390592d373bb6458df8fc072abde83af1164931530f3e2b1d6e6a831de49bdba4b74c9b998e41a895116ee2626f129b4969366abc670b6316bf1b296c29b9166d6eab6eae271a1ce36e89eb24d25c5170ed0e66e13787625d61dbb5bf6b55)
(br 115
(pk 8 24 0x6d3cfbc1eed07eaf6d4f436f58ad7665afde61d394e83769fcda6fbd2f46f03cffadfd769444b39c7177ca1a10b86e13c1afc666f6f8e576f21505addd2eb9e49d7a4b1fc4d5eed4720e9cd717c6ef09c5a330ff23bacfc373fb8d62f26f57b18aa29ba94648c731f94c99f241b841aefe20de9e4859a719932d6b379f84e2b36a5ced490b589370afb4fea266bca9ddb9e6682ccd7f289f5e5c54e1e02df4841e21dfbf1bf7a8b865b59f840b2f77cdaea2b61068a74e5107d79c4fa9fe6d10b7a5dd59a3560a9b8cd6251493fbcabd8c78f865c68b8c5bd7a7dc73a89)
(pk 8 35 0x2f649ae3af85e5825ba35d74cb46a3f1299a871aefd419c464737e3cf66af53ab62d5db54f2af5392d8e161d493784cbbc2eacf5feb4c247589223f6297a9398961c3533d6058686ac15fc38ff9aaa199b2eb06cdc5ff19501bb578a17f4e9b3c629d41b746267a3af5127f7d6aa7919211a9447728bde13b0b642aff91fcc5ff10681bb45ce1639ae2f9bec78676f0e758d97adf436d09c4890865fcdab1768ef23ba878da263a9dab9c57111eaf5e1971631f4e2c77683cc68426af0710868daab928e5df07aec430c276aa4bcf1f5be2b09c062f86edb16a1bc89bf97f5f8cc51638cb74c6ed4b0e8d84c1feedaf6aa176e1a9aa6f21cd0844eab8340689539aeed75c1)))
(br 138
(pk 0 0 0x0)
(br 168
(pk 9 40 0x45c973ae1c46c157c1a1b4289465766d55cbd153184b4e0f17c32ce963d366bcb951ec16b4aa150f57ed6988ecb402ad209bfa6695c27597cab8453a3611f0a89e7f72fc947f70aaea63fb8466eb60b1d0a83fa43b265ebf4bded2fe9d765f8798cac613960f49d9b627e895ddf0c7ee082955ad319d897a16796330fd21e82319b6dc68785769349dfba8958967cb101315da072ec52c3dcd7f404e991aecafde11a7c6e396aba9d5f5551d5d8fc04a2ee792c4f3865def39661bf32c26b4897b15fb5419969844cfc06cbf68f69f75bde75a98fc028f11adc678475814df6bfa6407be58afa466ed7561430d90c3a7bb0549835ae6aaddf488de6332b3caff3bc75e107a0cc29fed2c7c86dfb8376a8fc7bbf062a70c862657eae1de679a3cfbc7e5ff4221b9aa4bc43389)
(br 84
(br 182
(pk 5 17 0x19aa6bd6db1c2a48b700ade6fe101490398d3e35805616a8fd374187f7e5dcda9d12ed79)
(br 186
(pk 7 20 0x75c33557e2b18fc5d6487f764dd5c6d82d575dc90219b3dd6f7e11280d1d3f57de4a17310988f92272f6f731cbb014dbac4ec119ba84cf79faaeeeed06746106fd2496c1466e8a352c7ac05db9a1d0ec02866df01c2616d55c363f04ed5188d48c199d8912d353)
(br 154
(pk 5 13 0x7bceb090809e6c49f18a7e2505954b1c12c434df534484d36a7)
(br 82
(pk 5 20 0xef1d122f86c84da7e99f849baba9c276b43b3f16f8557f279bdce3665ee1a8503c0be9)
(br 66
(pk 6 16 0x764a7d26255bbc9fa9b909d3e53ae9cb74c82ee2cd142acfd89aac7c20b759d67e831266d7ee65ef83d5702e7ccf3f73a6d3f792580ac427cd)
(br 54
(pk 6 32 0x828fd626116b57dd370794ec7d6499f2ef124ef1b853f1eb36aae1bacffb95b6b44524dbbfffc7cddbb0993e864fe16c97691330efb907e66d146a614fbf5660d60af74197b91894cb01)
(pk 9 36 0x6d1d38aed261e855d59e8550e415dbfbd6c7c2eef3f73b00f63c8fc5b66ba142a08b9de67c59f27d67e9bacc1a0fdd5c60f714f957b58cb1c0e0bebb71b3e67eb0474d3758e16b4ef73e9a0932ccf718ca5c1e2fbf7448ef434f9573ad2b829223907a641ef34dc56716c9e6f727e5d1265b3ce81e16079230e7a9cfa5b44cc2f79867cd47ee9f11e499a6ed19b2f360922d8d57b81df4b1a0c33335853e0755d4e3a8979d07c5fc7c3fc26852b6d6854c69f79db96f667986866b99b9fa2dcccfae20de9b569922b113fd683fdde5a3365828423f46cdc20b49d8e255383cc63f2989c1a841f7b1cbdfa78472c6e250155df4028cde3f859aa65de6113a0dfb98c60b664a873f4cb1f9185ee27c22507a7dfbba6c74298a0449fa4890ecef5996855d9d757129b54ee31aa0c273f4a6bde6c7be1a9c3fcf158aa1ba48ebe2420d3a39623c979c1a076f86ea705cf83f925bcf908aa2449b73698c850a2709bdbc919a0d8efe3e5bdeea70e89c859eb936b8e6c4292fd33c09edd76530d8eaae6d53a0db2cb29d9e3a9f59c84fa0fcc175bc41ad71af977)))))))
(br 216
(br 36
(pk 7 25 0x759fd2674c6e8acb4d8b6f784c969b798ac261160a3049131b55b23f797d21f99f85573148e662152a32f2745f099eceba1b0aa9aa9b3f8cefb8700d38d4c4c257c7f8e0b03a9c4a6d319ed0b619b54fe9b3789c7155e4a9c16074d8094426ee0cc4e2ab8b5884d3611e14237834859e7789)
(br 72
(pk 7 27 0x2139dd9f2edb75448945645b3cf61fedf58a0e9cc26257d8c7593361d589b576cf5117a6671c2d53088e663c473baef048f420cc4fe401e2c1cd0ceae49cda138fc0642ab98df49371e778524bf985be3a0b3ae9cd929ccaec93894fea7f279cf58976a29b93)
(pk 9 26 0x24e046450e07084c03575b9859e665f8e474d7129452a833f80b0527a702d4c23fdcbf75a0cfe3a7e5bb888c0e3211c9d0893a9cc7c8fec67d3ef007939d74a64275beeb0995f1d1d63fc7427bec721c21dfddef5898f3406d13bf01c3be9397efe6329bde6a5f95f3389126f56e633d8ac34c04168537b1ca2198903bb874f7d7ce2e3d0a927749c6fe312885f1c62927e0b10b9fb1db79e31dbdec9767d398c57f1dfc4e1a88e623bcfd5d94c4e0350a74cb5db54c750e33fcd8f11c2030c5ae05f48fc3536a548e89128aa9b1fb466604f27c86ac667fbcc71d57ddc9228bf8598526ae3e9c277a71b204eee7e7ebde2519bcaaffb86d37ccbfb84eb571282c93368327afe3f797d37e02b7a18efb1f082712b88ad7ade1160527de57cfcc623c1aae0999807c863fb8ef126be0213bf58e6861d1ef94c4a1564e833bbcbde68cc9d0884def6f87fb1d63fb912c69b28813c2f3be918bf712bbbcc69b4484e85c778fc3f836aa1a09)))
(br 82
(pk 0 0 0x0)
(br 72
(br 154
(pk 5 15 0xda6470f5439d4f9fd4fc47267dd9aa53e0847e20430e89)
(br 90
(pk 6 24 0x38b72d0b86decf159bf8f9b2d26bf74dc13e8cccbfc3318717b99d8a0c34cebe99a3f266d5509f6e97f8c7ad63e4d97d27d3c819125fe1871d84ec767a0d8462cd36788a336479324f049385)
(br 115
(pk 7 25 0x14e6d67b7482e2b333faa75559febeb616da6e1a6eac715bccd9189fad532c4a3fbc5b3d555b62b44b453ac67feec267a31f49994d0a3b799efc22704e2b31b8753b5c92fe75a88d152427b1248591c3b9b075e3e534283d8e0b6799f855f70e42e5361418e69ceb9b6099f7675a3a250c9b313f905)
(br 126
(pk 5 13 0x17bac6cdd75733419d639fd9ef3256aa80a870cd47c48fc1)
(pk 9 37 0x3ac71ebeb7d2392d76716bbb9aa9bc9218dceb1b146aef26320a4dbd9b54e13848b88d501be94c9751108999b2f34dc8e830d33f0fd0ba4b1d9e6cfbc9b3654ef38b61f8d19c57f9cb4a9aea6e7e66830dca66b94536eba3f73f38c91873f467a8a6d967f111259461b42bfbc59efe3e1a6c5b4dd6665e10754e1059266798501019576b8a20e57c8544a7fadef53cd87e273f841420bc4273adaad1869a6eb3c2779d3389ae9f167c5ba8959c6a7ea54d53320a9bb16c30e09fde4965927cdee63a25859f82613cfee753eb46aaab0e3542ac7c3ad71c91c6bf9eb5ef1e251663248a2406953ffc489195db89d768c27bdcf677330cdd73661f789257facebe2666c9f8e3d6bbb9239a4d9b9fceb350ff058b61a62541a17e90a27e9b92c166b81936b0f15df59ae9fba8a6e6174cf69f599aa85b7ee9bb64ccfd32c34c9f68fc8f7f5bc9fa659aa8909c08a336c13fb451d7849ff27b35427e3dba2b3e92fac63905336170e07679c7e95999619dee4fddc909c61eb7ee6aa151ecf71894cb07a4ed14345402f5a893e9b773ce0d88bd023f7594536bb184750ad74792b45b419fc4a3fe2715d84e7ff23450b31)))))
(pk 7 25 0xcca202530fc3fa7434f5554eecdeb0aa565ee0798bf9d3890dd3f0b45b8f23f3d8201afbfa43e333faa8701add7a3f198de77479d0ea7dba4b0b31c8ccf4fe68623a364d8dea1d3676ae4dbf8a3132418810c53fd665a9c6a43e4337a6b5b04cd6aa5f7c6ab698241ce99a8fdad3040a54951d19af4da5895cf8df3a642ba757c33c7c24907f9bc49fc2cf1ab4e89ed))))))))
(br 84
(pk 0 0 0x0)
(br 96
(pk 0 0 0x0)
(br 240
(pk 0 0 0x0)
(br 68
(pk 0 0 0x0)
(br 188
(br 168
(pk 8 28 0x4ad1742f34cc9afdd2db056686a267704c60a265fea6fa495717eefa4cdc170987463c89b96626a92a4ae119a04bd13e258fbd7dda30084cd585c6aeb4ef738b05e30b98b9a9a61d02dd533186ebeeb49cb1b77f1d269c7de396c1493ca9160b5a4331fe869b31bde565b9a8e1d2eabb75d50a0dc2022a770cde362befe419da50a0d5f77ee588af8ad5eb388560f63a15d5fbafbf5a89d65361196c9a1fe3542634e0a61516c9d685d854e2f8ed570ce19d7d4a242c7b5a642dee717779591ad36a89355c0ec7c21b8aa254323a155f06d8adc266134bc8c59b7e29b6dd5271d8e9fd2a96c3732c2a86e2bcafdbe6368c26abb742a97a863b5c87f9fd2d8aac9a5119bc9cb319585529acc08866348d5825157cd58914def32c3758b053e5e995d83436e1c3a164783894b289ed)
(br 216
(br 36
(pk 8 27 0x760249c4c16348e93def319837dd570672713d5f01538ac85643657e240e63e11d57a0b03a1512bbd245625df0070b2c6465b180f57eb939f98de6e8afe3e1a61febdc6a8117089a2996805588ce312115b09d6a8bdeb37b3d840e56484fc96c2fef14afd89d6c529fcd820261016c92584c4929398c7e261d65867579a629f88754f12855b84c16ee288acc6af8c52edd42965b66f29cebfac1146c4d5138b75d84e0d47ac648d40426082e132aa3b9e8909c4bbe09e9c13b1909d42fc9852e892784e1349addef32cc63f797f)
(pk 9 32 0x1bc0c4d245a5b75bee659ef19158ea5dd5fb8ecd74cf1393cfcc6a21fe6afde404177a137aa5412596e8ac6292a2ea754ecd36541285de5d662afccd922cb1ee492cf4bde9262e28a5853b977b94e85d66cfbccf138a75109d7a92c67e19fb779fabea74b98d171287ff0e0237d894120fa4d33c81121491885456a3be5381eae25b3f133ac05b6c7278cf75cdf8111945c75d0235f63864759fefd26819718af49bb779b24b45d9e7e29c0ac40e3f708afc9f7dccf13c213c04c5d26bfb0483af264e49f7996e324b18d289214b84e6a9bdbeab9441671a70100bcdf70ff1bec44755c3fbd130ebdec77f248afbba8838e2c76794604b16f194bce297debe915f02d92bf7ecd00fbcf284691faaf875a617bbad7784ea25efe6cd53afc512f70d3c52f777938b2c6539de1718b348f1d8d3241a4938e752ea7af83b85c49cd3b7e28f983a69ab8d744e7e30489ec4a73b8edc51a98d57130cd25b209cef82249f82c76df7bd5709fc8a992f797e69073ace1daa194d3589a4e2b5d0cd9be635099b2717c88f826095898e130484d6e475d8ed0a890ff1cc6071d7bcde13945ff05))
(br 12
(pk 7 25 0x165a2f93bcd349a0d9a13abe3de7ec2f266c5355a30993d257e6f7ee72db7798525da10f12c5a3933966a9124b7da043f61852ec06491eb31f90a5d9a93217857d2a955f04935f1d71fbb8d53362925bc92a2708a7e93472edd3d609)
(br 72
(pk 9 32 0x9f3c81490c9ac3e48f3ac3659839e19a12be167bccb61931d76d6538dca725e2c6589cc62ec4302d90dd3ef78d57b90895f4b4675d55f8b3bcd92616c92c2d7402a612df700465bc99b059356b059dcb19b1c4ee0b4da55c544b26d7c51138c2af94cee47fee1382d935361bf58ebbc2302221b2de5ef3ae8aa13b0aff0bbf8b3f0fca7517524ea34e5decf5e83db6ea2a9969f330eac82c4231c758827073adaa1b89404a65eaaec15d97f98ecb2381cf2af8cf8b67e110bae6c58f935d42d9dc85a309c4a3f4de935a285eb269440afb8fd266ab49afe2aec3c598271afb3d6605623fcd3887f8ec21dbd0bd36ef3f55f89dcc7fbd38afe107059c736250fca912e9373c7efc5aa50cc6252ff8b867126164d2f718fcbf8c25c9d10d7fcde9344a51930b8e2d37fb862cb3b805b2364cd26631b3ef5ee7f68c6aa4b8b3f26c9485023ad30c3261a668a2b67a2464d7bd2c91d6b3ccd33ff6665944cdc135472a92f6efb44888f01dae938124efe3f41af7e24267c984e0b1925ddc42c2cf09f04eb4991f36c38e0aa542732d7b9fc7f5f85)
(pk 9 31 0x1b2d18c4d515b6dd534d9ee1103869b8a355fb082c0cba29f8c43feb478cbea072dd0a8afc5957f086ebbcc21e5330b3ccf3f1307f97b89ee50a5cfc76c5b0fcc433e287ffba8aaa97be0a15d8964a6376f76f14c768f62daaabf7e8a408b54516c86e33a0c198e9fa3ca7d70b660a3319def3ad657f3626ec4e5bf7418aa7ee72fde130dccb197853cbf1857ecf2999b6d277bd34d063105869a6c9e1bb2f8b769da238edc5cf3882fcc139919ecb6155d52f7baddb4e71033b56eafe3985fba7e687e27fbcfdf8b9f3b476a4d34d72d1476513370842dfbd34da298ca6397da1ba13b427af8663b0ef0898261a53ddc08868a5385b37bb99fc2210c0894dda339719724779b3aceb33418d56c8cbbf7ee63216d4c72e484c1ab2626939a67f6e0a31aed34d261bb844a679a4898dfda3b4d8586f7d3ef708b0520d4d2db3500a923341ed14d55da69a4ac5a4dc2630dc3565a7833f780f1de4ef78be830dd9e0b8628d5db6c122b4da36153b2dd088673dca6799444c0d04e9f34c1552cd4f30cf93dd7bb8bdbc586f1e8bdc4fef0cf0bd715517309bd4c373193dfba7d25377dd9344f7f)))))
(pk 0 0 0x0)))))))))))
(br 84
(br 212
(br 102
(br 121
(pk 7 30 0x14e46859d5982cde4b36805651a1d1380ca33ee144b7d316d18d466239ddfa6c7d151e70d630742f5a5f97b86b985613990765dd101b765915a14365db9f11c4ed780da77f67ce1c169fb70419f7589)
(pk 9 34 0xcf3767c3255e1423cf2585d08ef48e7e42f92b685eb12614b22323af42c36615b59e4b59b053647e09fde534d37d8d61b91af493d64708e7dbc8511d7976cf0d0eacecf4babde5d66f504f517b87b94361fe175d1437759b435f884e7e5957b5b8e24ddcd835cf4f03fc76791a7cfa4281bc93d5e9b5de08923bc5cc55c859e92037982c9e6f59c8c5512d54f392f44e37e39b1c06bb6f9c6bc79ef5aed18d4f338a2c6ca7eafb29f946b9902f57a6c36f3e274bd10e032f4cb053c3df0d270dd569263745365be0b1af5e65f6357567866f45f0d958e64b131f5d4bd6bbfae28e0c9d6886d7a353d2130aee87ec7758adbaaf318d5f6713ab20e5e6742b570c88ef3c67c3b1d57bae24cc1bc16a723298653cd9bdda2155fb8b550dc2ebca0dd6b397ba16ed3647608e4e71a63884fb598276bbc94f1cc72b3ced67edf218586d13c68c7ab7dcd846c60180619fdc31da344c427de256c77a87efbbd02d1b5e2ffc81de8286e18cf2b04f5fa90fec9336dd579b46b46b98e61a05a6e2b639ec99279d15f487d66302d1dba2a1adc4569b46cf89f3afb4d83eaf09af46bb9a34e2275d91d83572bc7427d1b7))
(br 186
(br 118
(pk 7 23 0x19dc43b9e0b2196cbd6b82f2f90e24130e9cf1d33ac9d305a77e8e2edd33a5925a6fbeb33f4404fee5b3586cb72ce76ae0985f0b674ce6abfbd821cd9fef1adc55ea250b84dd14b21f0ef1d1bbce78e6384c567eb047635a24b23aeb923aced593e37)
(br 138
(pk 0 0 0x0)
(br 112
(pk 8 23 0x43097decf926273a1b2c81e2c89e7977577f43a959f21010795bd72984c4b61e719f6d25ec61d1799c21ab99e673f05ef0c044db41adea15fd0a835579f0ce1f0ed6c36cf0bfa87e0342c4fef2ac1de1e27218bf1c159aaaebd36b1c7ecf108087d0b6f7afbbfa17fd884273646a2196c2f63cd30740f5933b1c1fee51f98c4d567bc4eab9ac0327b1c27710db7face63af42fcd55c6e0efab2ae2b9f0a957590d7b459c70bdfc96cbdd9e26abaad42d86c1f1ac311fef78e47f1a2ae3aadbfa04b2133ce3b9e8d18add2f27c9)
(pk 8 22 0x1a99e4f96a743aabb5c27096358e06bfac7714faf63cf38cf3b766b9c83b3aabbfa06e381f8d2f76d3ef043aa6640976161af450dc1319019aa1ddfdb9d3037a2c99570253318351aea743b7ac72f41acf8f1f81b7e59c6e5df68664dd14675be6819935d8edc44eea9712f321b2ca5d9e7e07b5cb506beface63ef3cea06c09cf1d94c26dd33d160d73127597159eda8d15b05f1e21e18d417f59814fcb70f06f055c94d1b8e49e09d445b99fd6a3a9c53f6381a5667f9c2b7ed637e5f87b347f3535d3a3f90f351a131dbb1650bb9426b352e1b3f9f4657a6b1bfeed7f5737fc487474eb6979584c2a7355d1e5bde8b3f66ff899f4f))))
(br 182
(pk 0 0 0x0)
(br 214
(br 138
(pk 0 0 0x0)
(br 176
(pk 8 24 0x14e1d538342a560e8743cadfb8d6fd4287564a7ab8d589214ce6d29c93bd1ad1223ac89349f053a430d24d82dd99a47025efd875c4c162465261585215263ada431d3f634f7a1a556b17c757a165ebf7d190a6d46e09d055388e750abb0aa256a0a8171ae36e5e81d4e3b2c9ef8f1d25ff733f245cf7c4a5efdc379b056cd6395d99dd1415f37a1ae55d61ea6c330d7ba2e4dc68974f5e8ecaba9ccce91eab82da319a126d644f2d625ccc15b9cdf64a9ace2b21544f683bcd617bf5ad30aa114e8443b54557bda3014bc422c145baae74dabb7f5277bba2a3dd3214d57afdd1a3323)
(br 154
(pk 2 1 0x891d)
(br 112
(pk 4 12 0x10ba6a68d36bec3fc3707cc63bdef0ec9)
(br 167
(pk 7 30 0xcbad4d2e8b9e7de437ea54e75e1af4cd5087bf5eefdd12cf3c8d92eb29b278639987964fd6899344ffdc0ebd3b2cd15ae5e6492ff62f80e19b9b18c6846339a2e2f8ef79159ac18d7afc084e09e342f)
(br 173
(pk 8 33 0xe60b35d8fd69e377a699fa351281ba4c790f1c16cfbf60a9c62082e9ee6254223cb65321c6982045639d795fa224a258e8d31ced4e1f1580a5b3f7c819c3737d8d696c4a53cd8c4a692d113e345602d19c88f6601d25cca68d7d8ac62af03fe582021a03b88345f39a9c16cf5a80f67b1da3936d55c1b33e4808ad5e8dbb08736f20484c64d8791a1f851f71e937ee9734553b44669a6633aeb4696c6a42263ec26c722c6bf22abad1a7e9ccef3ed3627)
(pk 8 34 0x17671bd39371c3d1d87c85f6fea9d2d85e35dfae53682c77bde255cb3c5631578e22693278268e67cb647928add611cacef37d9eda1e8260e397ef0e71c134bc903f0a47817436156e31fbf2012b912c6c30af3bd25ef63f9d10f7c37161fb5ed1997ee35f97450dc55668be310d7ad9e42935679490170d25268f53a34551acd722c048ec4c36c71395e1275f0ce59f52feb6795f7b84e924b6264243179be5f6686ce6a61e52789b45613c36318e7392bb31e4cc753728c636155ca7fbf71ad1719c62cd1a9b51a250bc8556af42b3c279b09ed11dc38923443afb709d4f572bd7625b1899de4fd5d8ac3712aac80b5e632bdd331cbbde9b03e97098adef12aae48e6bffb862fe1d5cf7f5926247342c133)))))))
(br 228
(br 176
(pk 8 30 0x45e0adfe89430dc97bd2e99aa099a9fbe8d7dc590b5c97dc8935ae57a5f7ea2cfdb464bc5e4a0acdc4fbdc539cdf69e158bc8b7e835f95ee2b5f709bf7cd3c80ffbf594e1787f8ac557584df64266753a795ca14da2538d78574e5ee75121fe3b74d17759cfde7bc3bc2f739b01322e66e6551ac891acb2b907c56fbfdcd55f70bfcef1bb6435bf705efd0242a18ecbbc263bc4a6d2c8d66a9186d0f7de3a6cbad36b583e1fec671128d6835c964562301312bc0595b8a358aa421e84dbe5972cc65dd3a6d7242af54e0d22d7bb54bdfdc2b059cb355ef6f9d74d9a7bc08b313da42bdeea2b07c371deeb8d)
(pk 9 34 0xe244b982e1a9c22daae3ab990c048bdfa1f7ee2a9efb95f7011ce34624590d4c0be1b2c43af2b0169387dd6895f74b6fdd576f9961793c3c4f64d03fa2347acef09ee3259a9a35cc0e8518c30128945dba0f2d456d15c80917243d3244e469ac8d278cf45c6dea9e438d13caacb21b18e7f657fee53a98a629c3df16f0d2719c557eedf29abdf7a239bf743310a70ccb333ec170a43890ceae7913832c2d9e1340e3145d0a2b25f1afec368aae897560c923d5ecf36a25572d5820403bed1a45c959130af05989644c8c2a9fa96d72b71986e17b1c28a45b99b4bbd2607c6f0d0a09a988c04d1958ef7bd1213aae84ea59ed1d4c6319d83e49779088cb235bb40475e8d79d076e6891bbdef15572df2c8c422db3446d1012ef32c778ac27298d6ed256aa759ef423174c6b1debf7684eea8d9b))
(br 74
(br 138
(pk 0 0 0x0)
(br 160
(pk 7 29 0x7fa5c20a0f8f73515fd0a8352631862b13fa8e68620ab239c18514670c625aa256e3be7082977f51264fefee7f6ed0a5bd5c27927bd08398ec1697938771713dd3245ac18559ebb7f5ca24f262557429b4842717a9c933fa73868544bde3a13a9d3ec61ace6d14079df561acc617bf75fa3735daaf)
(br 118
(pk 7 17 0x9f53af59ec77ee2ae7e1becb21b8ef07cc6bf4932fe9ae74ef42a4bf122e43e34e43cf29e5d0e99f4f7679c6487cc579d4711e757a761dac9c4b5753eaec8e3b0bdfd7d9656e5e9d9f10adeae7e35)
(br 104
(pk 8 33 0x1265e8025ce187dcb38be996a3b3546307ff74d31debf29c19936b88b8b90cec175f4a7cf23fce21cb8eed6432f97bbe3e8d99ff61915bcc3463d131d642b5a9c4573efe9f8eaa296a1eb1c769f7d8dcfdc973986c555c8747aa70dc16597dcf87ec60d3594e3d4b9fbde034a81d723b7d91c3775432cb7cea1f0d82f6bb44e37ae28d72b67b1d9ada21a2edf3f0ff8a35a7cf3b1864ada36e1d1af4e07f3ce37a1f95b44735912b3e9bb4456593bcdfecf1bdd91ec74b6bb67ae43f3a7f6199e3729efc0fdb8743df7c680dc33a5be2b539fa987d730ccb639cb87e82e0ad86ea9720b8be0f3ad1159f6eb9e5abfa5903a351235c92ed9b57)
(pk 9 30 0x126b9398d63aa77143768afc1f35c9fb7f2ab84e4faca18e6c68d0ea77e6493e8457dba99e41796ae1cc69363ab674fa06add08b7f3f653adf8a5baae550ee3c6b60a4b1f40ca755c27432cb5ca67e9b9ba38ac7ce8d7dd2d5e7f23eaeedd6755c96ffab6794befc3088ba062efc9aa6e49b546e8ea7c73b76ff01f9339e4f28f3abf3984e1ba49e4fe5c42d8cfe5677fc96036eba6166ff27e4d081607a5cc98d4f5a3aa35ef22dad3cf2f019f806b51cae4160cdd926343f27e35f68974156f2f7f4dfe9791f880b3bdda93722cb5c6ff9f398185abd233e0be43f5796ed75316ffba16ba2dc3a49430b09d116891c3bb4e4d1ee271391b32a6ff35f26a9e4345ad9ce2dd6b895bb35cc8c5a14dfcc716b8d9578d64d3779c181f68bf71acd7236e52dafdd31d05e8d921dab1cd8c0f89ca6ed4190e6af7)))))
(pk 9 37 0x13352ff0ba427a446c15d159a3abdc56fddef4f0a2d84e0c4174523eff29c82bf737fe69f97bb1ae4fe3ecb02c9442a65d9cbed13e3f128ca9cbbcd07a72e5ab6099aa698bc2366c91ceae5efa304cbded6a906433629a4ac8b35e0c736fb3eb4675d4f8961af55ef78d42f6091d57798e437299993e0453b2c4a330fc5e19bf4778ce42925955ddb7e1f89c13d13896700c43c65ec1259dae9c735829ae7279edc5f9f63cd75b8d4c96fbfda30127d6a0196eb56d12a72b20e6dc4e5f9c57e5a9b4adb301c3582932fcbdd2e922f3a22d185a72601b5d3fa6479ced3da2717e8740fc530527ef76b93e4ff3255e710e8c91b71c67d6a27bdeed13f52eac808b38260a5935d6784ce6799d2df46c1331ae09d6a734a86a38b50344da23580a34dffc43a2b06cf874c96493af0e89c07679dbbfedc719fbdbb2dc7525d4d76093d723586e5906d5fcb55)))))))
(br 166
(pk 8 38 0x2c315959b7d7e4b3e8cbde6f32de70b8555c0d2d4eb340dcf0ed393f84851302c543a5a92c1f17d0be64fcbc4bc29f4ee06492ee1618969f55edc9f5bb55af0ee3867599bd0b1e47b3d0b8216ad918b5539c1a4c239ad0f9309a556e037d8ea162fbde7d0ae4c26d54cb07809856155c4913865ca9d85c60f8acb524c3dd2495b928b566a156fc4b753c794e6b1671c5ae7c9f932d56eea860251e659d2df07c9fd308391e8b29bac874ea92d4eeea6f3a8590eddef55c5ae4d9a1b957ea5a847fec7cf8a96ff0f07eec8649e1cf1273e927737aae3a73cd607e3816cd55d72b58ce35419fa4af949a9d1e743adf3deeab70ef1d67c79be4aaea712cdb554f33c162a8952d86e67c901e1f535c99e2649c35780cc1b721e390fde3ba24384e23)
(br 80
(pk 9 35 0x13efa16ed825aa258e618f2efb48faf37f4404911caad09cc5ba9f462af2d4c75ea17ccdd5ee065e94c2c8ddaf2610eb5462ed7eedb2d406854909eec53816688a7d63b5c6c8aa246b96ba264c176cd8af68d5b2594c0613a3cfe9b769918c1837aae2735436a7750dd06395eac46cca91be959b5ae9a2e1544b3dda9b4200986c5c665a26abb462fa44683098895aa3de77d21923939f788bd47a24eb748e9b494bad1b0497353091998461bc8d76d92f742c112ba8c4375394e2611b6897a27bcccf7d8963e468fbebcbb57a9d6a42bcb37b43c6f0db4464cf0eefb8c36e2a755ca76b986f6ecbb07ad43342892af36f657bf59241bc4e1eab86d4e235e84eec663dede85deac0eb6dbc8b0dd371881c5f3fa1753abddaf2d13962509f9dd4159d448542708d678e8f7f47f5a8465af5087575f4e57899908f3223355f4957cd18a6eeb50eb5d584c429911efaeda20fc2590d0771984e9b3a066743c8b6f8be1fedb60b6b8d0d0ba4d588cab7f752c84d8df673)
(br 220
(br 176
(br 138
(pk 0 0 0x0)
(br 131
(pk 6 19 0x13e6d6adfe473b8de6a6c8c4057a47e1608b5a776a14c28553868756445a151776b09f41f071dd835e1d73)
(br 103
(pk 9 29 0x574e9771a7fa2efdd08c5248633731ac97399d8080f5ea91af6e2f80e3b39ae564eebb3aa1b688ead8daaf4bf9d6e7d8510b2e8c88b7349ba83c045536e1378599bfe9d53607ab9d7b44f29f69984cd5e19dcc6202bdcee830cce7d67f2dee423ed24c45c78e5d8a1bb4748991f0a6ffbb5eeb7f2579ccee19b6aae4f3f8e5da8e399aeb96f0dee6c2a7e28e696d045573f8093d723b71c9bd0844b9ad563b37a49dcb3e70d783ab919e71bd3daa2dea7aca75c886ae3f5ae661af57ff96efa3ff57b3157238510aae8e0f52eb15585e92ed379cd6a1ae4c071acdeb93b8686776bf95776811d2a78f23dfbaad25728b9ccb26d71f930846deed4191fe46f97239c5493977dcb77f0fd35ba492ed617949c74f9cfab7e5046e353a5cd6b175732e4ff5e5873a40de9d)
(br 94
(pk 7 26 0x26c743d920fcaad6e3078864b0d2eef4ac4ac2aaf1757a9cda74d2ab59b708c423ed25509e714388bf67403abbfa4b53ac9779a42af5e7a8930afe9b5e46a489f472b50d95a90af75d9f606c2af31472cd7941af5666d470566f3a67791a0cf350522c8ef26d2d55eed0ac2c3b36979092d0a6b99609fd0eb7a148e42f2c153c78d777)
(br 89
(pk 8 22 0x3add660379cfa32a955cee933693c2b0b42c97917cc61309af5c3d11a3c845aedc0e837aee61070aae05ff4db0c2b104de2aa6d5e8b8d63259e3768db4e01e6c7605b9bfeb36f8deb25aa1584da49d396f1eabbfbd476a8a28ab732a921f93cb5c35ffd9698e48e41d99e5066f11bb847ca0460632eb18909f40e6b54a1b955eff91fa61fa53e135b94fe9e15a196e16ea2a8c7da7f27c9bd)
(br 102
(pk 4 7 0x8e15823323af56e0d)
(br 187
(pk 8 25 0x9b0723dae22946c17fd66475d95723a5d3a855e9b2479a8c4351252cb518a6ebb23dee857f42c232d69d5e1a91f06e63790a9d2a832cabc8e739308d7622b05ff5992c5539aaea73a77a8549abf0824d4dbb8d66c109b698d54e1d05ddcaa3dfd2a50b7be4974d96ebd74dccbd9749326fea9d57167fe662f618d79526eedf679a72d49b53a58b386bb3aefb068c48cf2bd11d795e864b35df6f38423abbfa6462c6a2339a5d1913e9d5708cb361b7115064b49bfe47068d63107dd8935dca8d65af912d26ff8cacc8e6f798fcd)
(pk 9 39 0x2e42f1dad6e34babcda73538eb8be4969ab6e99aa9b924752e6bba64f36aae2fabccc33a5accf30605bfa9b36a9dc6af9a72a0f6083a17816e6e1d2f256b4d322d72df17c1a854d83c868e6d57a9e4cb5064b7199bc2dc571ad6972d582adcabe919d34cd574d374d81d0b3342f5866e66d5383c635255c97bd254cc3bad354c651f07077caf4c96c14d306abcb507cff143de9b5bea759be94dd062fb04b50ec9ba60d42ad6315783ff7074c80dfb9f5575ee9325a9ddaffb0566338341e85189181de9725c9038742c19deb997b672adf06aae61854dad66d5383cd607df2fe87b2654e6314dc96c174cb5118cd26b5a9c1f1711cd43fa64cd82074c83dc3c94f45c6aaf53c79088582953ca1524864d1e49a792c8e11846073a1a11a3dd61ba4b781a4979e15aa1d330edcd64217959195e9e708e564c955e999e4d40701d663ceb19b77f7a88e01d2e746a1d735c91fd464fec9aae6cbb5366d53ca908d60fcd))))))))
(br 160
(pk 9 30 0x358eb22b1d8cdc535c2a1b8ffd5be65bde7d19926f0bcda23dfd67a2ea93942f951eeef03baa2e89bf2c81b0a7ddd864321f264b92f1e32a903b088939975658c7b76c8e1d3e0c63bccd74790443c8ebb17ae5c3b7cb266036fc08c785478ccc4178fa1efb01193f7de711f6dd7ba3d2ebce1b9aefb06aedce4856cf7d9fc0419975f7777b8792279a98ee676493ef3ec3c1377c773af35d4fe97069d4cd76850d792042c4afd8ca4e027347b8a3807fa896f86079febc1d9d72eb95d9fcc876975d9fdf5fd4490f946adf038f78ac2f5eede7eacd761b9ddca65b6a0cd571abddafdeac22e7245d7bcb92e07f38abc77d9921dcb3e49d24903cfe7645b8ccf31e3d6ff63ec4913be4bbb81edade00e6afcfe32892ca0cee6a2a8ff5e5df68e909192f7e3a2e42f9a53155126d41abdcce8b10f71a17755ad0a3bcfd29bec9e7f369d976aacde4a1bf9e4b9f5fd18153f1ce90791e061865bf1258b99dcf79adbd06e51296508fe5942d5c7fa7)
(br 168
(pk 9 28 0x3fa1b81c163363834c72f985fc1e61ab8d7863307accd747c317cfeb73085517bd7d808aa7dacbb4c286e647839176115614eb5747344332a80d396edd55d4ec7419650a8f5faf77dbb4c2273e98e58e6e9ee8c537768e7fba69906ed07aae2fa19fc09aa332303c73bd194bbec163095964dafec33b585aa19e38db4e0ddc435c2470c869fd7efb0596a5975f4c119ba65d3c29fe0bb722ec27d199aa977141b04fb53bb41b76392ce8866b7abba4217caecf7d5b896619ef0f2141cf37a2a90e3c3b2f9ef7f1cc6708c265e51f8e5dc1aae055cdda5935534c1ae2fdc8c0384f0b1dba5927fd3aacbd2555ccc8555cbbbd47a0cfe07947939976e2fde5386dd155dc5ee468f2d56e9379c026a9b82c72eb057840b4996bef76a1771865fc7f61659e787d103d64ab6a9da05f932cfec61efc35665b96247f70166a593162e6136ef7fbf3448b98f882df40cb88e7a6a6e60cb7fbf179d3c8664be2c106c4b55)
(br 184
(pk 9 29 0x33ccf1d217f605819ae6d499e4d5648b5e9cccb05692de9347b3c6318c2d64bddcb2af957ae2c7727aada2336783a0c01e151ff7e449f27781f36bf82f3183d962ca2c5e807272506e9aec74e4a0c8c840591e7957039779e931190999066702d16e70c738902f838ed1e8bfd90bb685eabdc805c93aeacaae6d2a86bda755c909cbe4725ebf808cce5862ecaa9e20c66e70b8e712abd3b553c84fdf27bff4860eaba9d2eea8971337d8db7b8e5df490cdcc8c67fd95747a257bb9f167da9cc82adb8189fa21aac83cbe92b11c99675d70e1ba5d17559bc1eab8b5efa3c0f9870378760bcd2a669aaaf3cc124cd59e6632279b52ea15766c81dc57b80c62337a1b7ec1e33e4bd5dd3bb44783aaea75ea25cc2f7a63b713ea5c85fba69a79cc3192324603f6ef23bd0229732cebafe048e607078cd4eead129f9474c329d3d16d545ee8408dfbd379d74235d958565ddeb997bc44f0f2ca5c655723e9daa80b44665e91dbf26ed6be1)
(br 173
(pk 7 24 0x1166d63ac4de2d47491b98959e15ba858174e689bcb549a0d522307b7c6bf920dcd240b777e8e66b83cde857eeb112a7812fbcbf745c4ab10ff3a50ba9e3c2ab960b49a11bb1edf5d86b2647278e6deeb44924de1e6607dc87c731980c163a41d9e39d38ed7225688093c5f3087b7cde7f530dd271dcfe8ba4e2f8ef777a5b0dd24dec63aed)
(br 204
(pk 8 33 0xfbde3a971da045dde96c4a1bc30def319db94cb7152dc0cd0511c1a3163c99816cd061dbb17f6ff68f864337f1004c9d2e963baf731e0c917d918464b7159a3dca3aea488ac74c9c470b37bec3722f3c8712e6b9922a906bfa71ac5f010793d56378bf350b563a799154ad7a153e9d6ae0753a0def2f71572b0e8382d0ea496c558eab06bf7fdf9077c9886b531bc8c1d03da25dbcc703a15768f7d26f4bae46f7d9d18c3154a68310fce6aac855d811b37a05ef9b77d5c6fed1a4abbe9233c8ac944bf83386bd5ac3d755ca2e2b22cee49e21ba24670aa9c96993c5f3683c76c96694dfc858dfbb55)
(br 196
(pk 8 27 0x3de9237f6a25c6bd083572fc1dfc3fc550dcd1836f9b4ec9bf9e0f908cde5620d5b40e49b3ceac43b729b50d9e2bb583b7d394b824b650c077ef4c9a3dafeb1c1d85cecac43bfe95ee72d37347c9f5128b8777d9e0776fbce2b31b49118941512640ef392ce592d376afb8ef354dfbf7d2842b1bf3d2e07216b52ae2feb1c8f0b0dbf98c81c162aefb1c1a7f78ae51718e665ce2841987e70cf50eeae55df5064bc933c353a0763b8f183d7bf587f3bc3fce5b8c3715466eb58b3d1285e4e0d7e2bfa0d9ee544d38fec677)
(br 167
(pk 0 0 0x0)
(br 192
(br 170
(pk 9 24 0x1e4b03f1d1703e183d477521838c7437ee56d145d7aa7326fd9c58e2d080ba156beb4b81ceb689d28b9937ef6ef3ec670ba246f9042fe3c93f84f1adb517496f91d12de03d3df66f42e64d4971653cf0cfcadcac76df7d87a3b28492f21eb33afab3d1264d42edbbc5fc96f4bb986acd3990a49184f01f7c0900e32c767a7a2c35b5ccf9215a2ecffb03f8b13ff7056460f44b3ef73acd766b088b5a7a19bd089ecf531a2eb06b942adf4f6791c552139674a9d13ef217337a69bb98e6399041edf63ba8e96f37fde278d4673e9180e35970dfdfe9e7675a133fa40f14e9c0e8b80c2ffdb7cd744f686f36ad6869e9ee2a8762faf54e644f6a884b58ffdf0b533a23f71d9fa9e9ee6f154e4a763cb9c50f50d9e354f74bf16004919aed12b2dd6bcf01fd81f124baf7920192a66470d7c5d6cf06a25cc897f0cefc7291f69a40f23bb59edf7d96a891181)
(pk 7 29 0x19ec77193e9c7173217cf07f9580f8e42ea66ab44976fa2ee52dc2cbd1e89633ea0ca44a6b320baf58171c9eff67f3f4530f3ce880c95c90ba2c79ccdaad138dfa4c1a5305ace491d7bae5f6356790bac07a6249d929ae48e0cc703a78e585e9ca7e30ad8edb0c63bee48d6f5c56531dba909d2cf19dbaeb6f394fe551fd8d1202cd77f23ac5d642026f39692fbed))
(pk 0 0 0x0))))))))))
(br 204
(br 138
(pk 0 0 0x0)
(br 118
(br 131
(pk 4 12 0x1f48e6869edb92dd5598cee755e2a86e13)
(br 137
(pk 6 15 0xef927b6cda074d84ce33e3bee83c95ea279222a9e1e88c769b6d855f6711b0792d0c26d7255f495c1)
(br 184
(pk 4 11 0x3685b9bf76d996531f8dbd49ffb0dabc55)
(br 206
(pk 5 14 0x4798ebf4bb1e5d3ef324470c1e5fd78560b1b27ef49bfdce5b3c5f)
(br 167
(pk 8 27 0x3b35dcd7233b5aff81c2081dcb248d84fc986161fd58b91f8bf2bef0e72be5b60f38b68623fc71e42c671add6071aaac7f1702d2e749b53fdfbb6c6b1fb19c47392de1bd2e1b927307a7faad189098d174b674b6cda338d6439f9b0e2d792f275b8a3e191c6b8584f24572fb0d96a4792eeb7369b60e1fcb645ccf7e1cdb60b03c91b67dff0cf13a42b72d170acd78a45ce7be38739a3c8b8d9f9cb1588edaff8be0712ebefced8cb7fce58171cf8a1af7c6f7dcd930e1e498adc556d1e86e8a5311bcc6737e8c359a885cda7f579e0bee69f753a5626d27ef40bab2a83befdd6e23f42e6329bce07af)
(pk 9 31 0x10bdf360af57103b3d6ef34b6476f80b9273ebb11c392f20f8be631f4bca4e96d2f0cc685c49c4603192442367b6462e211a7afcc76b8e2c565c4f8f0c82fcc3925f99dcc2ede6db6fbce0355a5d1f0cc66ba5d9233afc85d77a67a7db431365d67458f01ccef26b3c93727f731cdae233bcc16531c67c1d6e2f83eeabd678adb6630f00f3e1b203955b9de48cedf24af562f38941f7921bf24b1b3fec7ee33bed0b6c70db8bcb9baca75e1d64864ace5bd01b8b993d56bcae4670f5d64235218da6e1dcc6a937f4ac4a3f485ef3baa7a97a36eb5c87b3eab057248576f5c36355c9d2bd1ac3d55bf72986b9eeb0f8b7f78ceeb55996cf2993f276c1e3981c8e97436df19de59ff60be6b6f86c77996cf15b682a3bb649ef23519dd6abc705a77e399d5f725d6f79087a2555c2e72b1b9668c15db5d9b53eeb493184f72c8e62a7c36a3dfbe96e9f42e6347f98fad74ba21ff4c91ff67f6bdbe38b6c6b96c36fb63a2ebf4936f3ef4fc2b2f4359593c55e5260fdd0ebbd152f46cd745d1e55))))))
(br 112
(br 152
(pk 6 22 0x7f7ce1a3c1a6bf282c3d9e7d1970e6d32cc6311b65b3a63bf8c6361e9bde486ede0774541bed4e13)
(br 137
(pk 5 18 0x49e26594d9aa71925addb63b0aceea745d25569f8da04a7071884c1a5b8ffec3faf)
(br 161
(pk 8 22 0x1fa7c046aaf1c42b06e6131fa17bd087a15369a55b31abce613dcc6e71e8a398ebb8084f3b95b04d5cb2b62b1cc54e4fe418cbce622f60d1e1f8abdec7fdc5eb9621419fceb8d58334c044fde86e7f7ee39320ded41de93c7e63588c9d72f7a28be85cfa5fdb653069c5dc83011553b9f4ebec3fc70efbcd67f0dcb4b6104aa3903e6b3e8be06858c5626d17bb989ae475fb97bf6099283c3fab76e788376de83a6be2012aa0f38cd314cfb9505ae4da3adf5583cfb9e67fee1d31bb)
(pk 9 31 0xdcee4b38dbb6c161def5b62b4ac1b8f42a2e33834cd269a7d0af4371a82c749915c933db2155bdc45884554c3d05687d2e3b1aa0e544a36dcb3f02a1e95cf9bfcd9e8a27f11dc15588cf9743e255ee7d72c53921ec2d856da71317318f25bc7d33c34fc3428e60dea748e63d68cfa8ba5dfbb3c733b0e70f6c7749c7188946ab9558380fa7c2787ddd621e93f34c6741c302a566c81d177167de9254c8676257ee15b68c49a6de398daad0a5f07459f72dcd9e3b129bccf92fddb6ab1fef8bd7335c1634addd14626d9fa143675d726f7bc1a1a99cd631e187924e5b18b102c412ab6c765efee4b67e4fb680f60ef4d6e6339bccb29b3c37131cdc58e6352f42cebae4db3e9a63132c046729d786f735d8ec6b495ca2e0d03a141fda27ddaf3a170dc4ae598c266f1ac62df27e4bf75e8fd9ff667bec1b3a5cc6a08442c0e8bcf9c556551cdd52edb42efb191af7a9f3898bb4fbe281cb501927d82ce6921a016f13e0f35c69f3a544fa133a2e0d0138bb517399ddbd0b66c8accf351933dd71dfa29acc61abce0daf0d7be7424f69d430ab343a93c53727cfd34ccd317f))))
(br 104
(br 137
(pk 4 12 0xbf733a6d753e81c8582394b9c7341aa7)
(br 161
(pk 7 21 0x1de28ad3e6ec5dfbb3e4c36c73ec1e9f8a39f1298e3c2b1f96a6594d9e2623ef4a6d6b1df4b6caa4f96a1fe7acc644a50eda15b192eb5ca3b590e6cfa5fc951925d48db8233c1bb9c30d01a0fbf77107269b5ac727f79549dc1a2b40ec166bf7150b59f1dfcaf624717356ceefb07834967d2d409cae799fe4cf93bb)
(br 163
(pk 7 27 0x931fd8143dcad9ef393715174db88fa569c7cefec33a9e7261e67ed8e6930d3c9cd16302b98ec569bdfd0681bc9a0f0f8fe0e00e1f49865fbf8d71e49c0e3ab14ba8f72c47ff4932e1eeadb8b34976b90ed66f5baa4ee437f3f08b67c78fa974de0fe2a9259fc1a151b1268f862aa6cd43f95b683b8607a3effed12c1)
(pk 9 28 0xde03badb9cb47842e0b1286e569f50681dbfc1f9e49f779f73cbf0d3341c840be299e3f8ba5cbfea4aafeccbb4981c7ed73ab35c579b5a8b8ffec0738b7d0194d178f02c7dcf4595256efc84541eadf88070b6d73016a901cab8b6ca63b1f892e734c2a6f23dc40e96efc7347f538c991e8b07de8bbc076d7f2dc2b6d1304e2618d6fdc0a96fc79525170e7ca16059b7c83c873643fe9fc338fdc735820d02c422a3f4da4c1bd4fe81d6a035ce3c352a4ee4772af50dce240686dcb6e6f15a35bf71f9ae8f5e9b7ee7cf26594cdebd45c85cbf5ac7a7cbf36dd57afb124aafc0c0f3adf788bd8f6b8f20e2b37b3eec3ec78cc98debd7fcdadd23bcd52f396a7d83c0e9f17db68672f94cf0d35c9b93298cba8ad08b521c4afe5ccf37a49c67f3456edd26162171da19aefb6f9f97a41396531ac1624ecd0ed4d1f0c5f72817d4bd4588b9b1ac53db33d6afde49815d51f3e54c49c5b5cc72c2564f0d3fd2e4173f45f02fa9173f3bc9211acdadb079bd8c5bdf9e931a16c8b07be903a3ca9159a9c6ec0b5ad6a7282cda0715b8b7bd76b598cce54cdceb12531fb350634bf9d))))
(br 98
(pk 9 39 0x13431d08f6e35d2b52e57fdffed2e8d56b5883bac7601b9827151f8e75708b661d018558b2dcc81381d17938ece78e05a16bcd698b0aaae33acfa90aee39a13ce731f84e1b36873b71cd0d5deca0c8e13e2fe816888c8108a9112a830d9cd63e0f23c32481ceb892bda03eff0e95472ebc7efe9c6af76430fd5e75f447038e35275ad3babc65dab30dbfa151f9ccfab52483ae648ae41f6e7dc281c05c5567d6f8be0f9b44ac71a84e1375cf33f04337de7f2d6ecb9cf6d84eea1563afc869c0eddb87115c525649cc5f22c1db6058183cb7ea1ae0e4888a9780baeb5667ee2632773e96a1de21d3590ada1da76fbfec17f67c4fa176e249f0e73eea07f1dfde2890ab827f09c027da70851ede3c0ec54ac74228ea16483c3f4322dbeed68dbfc4aab6eae41e62d06b136a173c3f359a342abc159f96c3fe23a4be1fff4358e67e8babd56b968cfadd078d41f769b57ba0f1c35b8a2e1add2cf3e8d69cfeafc3776abd4ecf132554e3adb07abceb0e84dcc1b9f7605bfa2409bfa6ca2e3b493190bad9e8e2793)
(br 115
(pk 0 0 0x0)
(br 131
(pk 5 13 0xeeb503b3d06631a9f55e0576c05d06e2037331472328f)
(pk 9 42 0xb7c77d6ff3152ebd3d2716e62298e854b17e4abcb785def154a6130188e05e649952dca97315bde1b82d2e958b8d7d68eb7f5ef316f754b744521eb406975a37fde6951b0eae6ab09dbac398a0b12a55ffcf2dce65376abcc63f7bc398e79e02037f5de1a56cc1a379d6b86ee6d3ebef3c554a91c2637f699e62af75b7437bb17632d759a54367de2578fce632e2bb5a84b7303b1c541c9ae5fe975e94289416a968c6435c96ceb786e2abec1deb5a5c07bb01cec05c5fd7792f78966ca633f6d6a37898c44e0bb6d63b7cd90c4df6eaaf598bfb7733504c9bbbcd136afbde3c85c273381a5ee2ac282743398270867fcaab395cf3c3fbd318e63719fcb365583db82713155dd089bfbc12a40eb75cd6ac179a6d5e8ba1af58eee8f0a84f4e0ed7a9da309c2a356684c7e60b990c195215aad84d0a0707d561bbb6b41eea8f711bf1c35b6abca9a738ad5826389d06fe0edb80c96077dba9f52a5bc36eaa4e5152dc4ea73fa0d9ac104f775710a42958f53775a1a69ba81b17491557ee00c2d6c078f0ba357f48fd69e76e3aabedd0a2a0fcdf6e7f0dd26f48f8303734e21aee924caaf73a9baa4937acd1dc7a1746afe9cdd65a8d7b7bb9f))))))))
(br 104
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 196
(br 102
(pk 8 27 0x1ae36484e58aa1b94c1f419181d4e635f8276890abd3e9192c32bdd9f8e7e09f52f4475e4718c35e9c5648990dc8e1d923e8d9bd9e133333c4633350cc03ddc963cd8db41767b79162b26cc9d0a83e02763c36f118edb5e45adbf8c920f1c5e39d42e3b6f9f98e5f0ede9c60e4d9c4ef506df58589c462a81cfd32c1f1dba94de4d41386c4c32d1afb736c7eb0e923557b1f043f4db44de130a876dc939eb50ce241d79999ad0db457f6e13a9eae0c9f81c07215f9bdfd05a9e6c85c70cd795f12ab86c3410c1867e5241a5a9fd476086557b7e25e8ef3f54e36f50d7ef497f41ac10396a2a5ef12499b9f)
(br 228
(br 160
(pk 5 16 0x42f0d3fef608091ebbbdcfd76a0c37538aa533df5e63745)
(br 190
(pk 5 18 0xc1466cb4dcb7525a61ff3e396370ee69e6196ef3543379e89bceb8245e490ce591a17)
(pk 9 27 0x1d1279af2b582cc2677c1380835ca1eb050eae19a703a03be13e1608940e6d67f1a0c36ef8aacf6da0dc6a7058944c1d06b077c4a0bea04f0c5f750386e53955ef938434e0732cf789c8c6d8070a9d07efc706ffeb0989d8253010edeede0142aba25e4e5a0d4e2fba86e1e68aae93ba927130f468991dc31e4cbf71ba6e19d1893cc3a220b5eee9b8c77bf744f9cf2fa792d51e04f7c19c8b6158e97bb6850aeae8bbab8dfb955121bef9a2a6797bc3c475e3053bcd14fc7cc3c5b5a6e8a950ff0980a1af77bd2416af1827c87f83bcbde35b87109de878425e45b0ef80537fd0485413c15d15f4a6e231b60c0b1992e58467192f36083576b74dc6ad501a8f3a1d42bd0aa9d5e6d5ba4d41235e996e072c5b475fbf58da345793a0b06a3f35133e38c0e7195b6c16e9b367dbec124869c693b68073abf0ddc66d0f30e38579e8924d774e37ef4c33e0f44899bfb40337adbbe8943c2e8a9293894162f52c3b170869e184c3b24b9e8a436d9f30f523f043bcf29cdaabb4512bf0126594c77b3d0c3ce38e3f7d1bad7dd3e70ee5b046a53af309fd32bd44bab3d244a0b49c1ec16f33)))
(br 214
(br 118
(pk 8 29 0x1ace58cba2e132c2eba6d18d5befe3e431d4f83c16cf7eeaf3b2bc3e53abd8ce2359cbfa43acf5a95ed53c9895b48895639227fadef9b07167fbf0a1a4fbfc626a86c1e63496f185268f44b1ced9e0f4d9d325e7dc62507a2ecf63a6c07f4dbc9f72c7eb55e462fa78bf729c3e71631bfef3972742530c4e3e43142c7319bcd1536fa436144b3c1e92354f898c2daaba7f0474f08d4c52dfa2b8a4baefc354923)
(pk 9 34 0x33d622895c6dc04c50ba6a84735eefe924566745c13e97d0986512b5069861413dee5e8e63caf9317bdde8c8530c79b50b05055396158084eb5b3f08913bcc115354cf43be1ac2e3778659564e29f0b3fde09c90dc8c45c092e0750c8f7f9de74c829aa893aee12bc0512fd402a4bf70ddd73e08a6445d6bbfdc58b5d680cc152b3e5b8c167f8b098d462ef93f00a0e4fe5a609d9e048f49c8ea1c067580af79f305b72bee49f1327e4d969f11c4c96a3502e7d5e936110aacf479bb26e286037d38a10d460efbebd22dc744e3eb7464c52105efabd3fa3f21bff8b402f93d20ac47ef49addc6f2fdd720f96ef67b1dd6534268a659bc3cdfe3e8c3829d63a4e951cbe2cff249fd2790f3790b47da0ecf9e5240a159ec136b1ca61e9f2e9e13cf6ed11bfe7fac0f6f27de4cb7684e925bb7b1cc8e5d796eedfa4f32660bce8dae884da85c27188aae357a7d83361c66f93991e90ee4c1ee5785954b7b33177c6f0f30a14ddf8277f557069e41cbdc8d9e532ee6c478f5e9378eedcd03582d5e9349cb53ebf768fccf90a171a8219ff2e5a24d568996138f4b7b5a69b63))
(br 154
(pk 7 24 0x19930705af4043753af7bb1856be4c67d2fe9b6397615850d926d768c02fa6fd983f499d6684c367f689bd37c4eb793fb46cd3ebe961b744895b70682d26df0daccd72d54e15355d344a6d9b3ec121)
(br 46
(pk 9 28 0x1be1b35841af3712541a6ab7f8548cbb6ba9c268932c10232aba2e124eaf09d4cf7c0285d3def4839647be174de26e2cd4d118be8e999128c4fa03bdc6c8d746054d7ce37894e5a5c7e688f43767af709b043ceb613784c16073fb3cfa7e3e239275cdd56a6c3149678ef611f4e23a7b2a7c2938552576dd3fa0b4770e8933d67112d0e8b8e9af2de6e38a4b3fad82e8a2507cde1b879371889874f7f9cb078d6233bc80142685cfa25298c5270ba6a2480db66d4029a297675bfef3aeba28aafdc4aaf0dd82a79b26c5bc929c30c98ad1ae46ae285a6bb799aeb051eea232390028ef0877ef84ce8a62d933064fdad03894371deaf61099bdbfdc4f4df88fa75eabdfb86e2538b1f996088c3a77a140e894905a6c1b3e1de9f44bd979dba4718be6b70fe4e5cf533ceccf531cb310c83dbede5bcd84dad3608a64613afd08a73243062491bad36af1aa1763)
(br 190
(pk 6 21 0xd6333e8dbc7c9087fcfb450bb8a53916199d57a49f80fa7865389c93363517a75129b6feb60af73de467f)
(br 74
(pk 9 27 0x5a8ddbd09d4ef332bf31536c703bfa19bfbe77fcb74b4dcd73ce95076b6f3922aba9de66bbc9904e6ed6cd4ad86985e47e95cf1be6c32aba9d36f398b7fd5b25a6e0d9f0d56a1ac2dd91ef3a12546a5b9981b374d80eb547865ae42061a8c5bd42a25e61575215fa3dfd2d65d03be6dad63db9d58ea709d12c151e42d6997d07662bcef38f01908fcfce8ac5f1d995e86e3ec91b6ae3a8eccbce35a4e15783721dea4cf95735c97c750eea7d36a3e5443ec99b3c421ec2866b523e24ab86b441df28f19a38d1abb1cd10f6786cfb6fc41d30533c576950aaef95fe7019d16fd1735afacf4307909ae84fff7a7c8727321db160315a6018f46ba5bfe1925d6d03e5c9fa1dffe238b92c215a74e499f7d248ea9ca67d798ad3df388f71c4c86e92c2030f7364fa1dcf9ae93fe7e495bb333fac76782c3b3642bfcd1bc5bbe6ca63b353ff3709c6ba3dfad35d3289d1935ee1f96a9383)
(pk 8 27 0x953ac71cb8749dfcbbccb4d9f5be252984c233bcbdc630b8fc8455dbe03ef732d1e7d3a052e358fc4a6df787f23351f53623a6c27299361a8f5b9d1f61708ca78e449a84dd47eeb8df0dbf2fb80bc706ba8959afe9342ef7e89bfd24cc1cbfb37a2874da21abd292fd32db697df6b4dfd1ac2685cbb8051f46a66c7c201e74277f25a6c01863b8e638d9d1cd19802751dc76c85403a2feb46c146acdf7a24e3571f84c1da5d9a752462bf5e867be63a1462bf09867beda4bc201099d3430992d138427420371dba0f4786b0a4961eadf009bd1221fca82dbe4989cfa74a6ab909197e331a92da31faf70994fa299))))))))
(pk 0 0 0x0))))))))))
(br 196
(br 204
(pk 0 0 0x0)
(br 102
(pk 7 27 0x17e329d753f629d91df5876d26332cb73a86e2890d355539653afb12bc4c0fcf21775cd9e47f9d6bdd4485d622e9627bfc8277eb4aae51b3862a7c3fceaae133967650e49693ad9d82ded55ef050110507c46d1)
(br 98
(pk 7 35 0x2e52fd73e8b83c3fdc672d8a15da4c2eca1bf716a7eea58e382cc6250b3b97d6805069f4b55d98d5543fd175bb044afdebc3ac30b8644e7f02d4e262f69c758e6fe16ff55c72631fb34eb98acb2d26f89a17cf3087e0767996c5921da4ace352d4267f611941cb4969657a430e9e888dfbb25a42c3bc71281f5e63ed0d16c524cb60b1d5e2575099f430ed18bad55ef0510507c46d1)
(br 188
(pk 7 32 0x1fefed2ed85d626114fbe932def2957e33dac5b628947a5bc4362d9c68ab3d5a3d3bfcd1bb5d93b567923cde913062650d8b69f41a7acf129bcecb7f84c8ea30c5b3a7d61d11493b3c56e0d38d853f82491e9b3b5489715fed57051d7677691d6e3906b058b69e9bc62135997f9e975c588bfc17ad3e92253556603628ba42af6501)
(br 190
(pk 0 0 0x0)
(br 68
(br 112
(pk 8 39 0xfe10bbff7cfa1d0303f7affb34d1473841e28989d90ddef49069953e05eeffc263d2af7754c8e4d4ca1bbde7a5666ad7b895e06b84c8a3798c80c169390515ea61ec5b308c3a7caf766f45fe21e3991d09dbc318f03f3c1a01c28ca7a6ae3f80dbdcca5155dbc06d19a2a7daa6786b843e3f8eac4eca7c2a1381cdacfcd020183404724f5e99b97acf478ca4e0f42dba286ef79d73553e765c4a692bdccc06b34abce7d7186c96c5b49d1e85c6ef0ff07d3e2a944160767810ddc4ca0f1c9fd9a333ae59e4aae6ab141be9ea8b5ae2cd4621307d0baf74fe1347d14c57106a16ceb86ef7a49aa65ab40b77a564bb275d29a04465d1af77bd8430e055e3371315b2831fb55)
(br 96
(br 138
(pk 0 0 0x0)
(br 218
(pk 8 36 0x84a50cdea24de1b7571258343b0ff6d9bc914dc77a7aeb5f10d5cc7972bf9b84096a935bbe941b8b1fb8d79b58e3bc560f1f8e4659eea3acd2945561caf8cb299af325d6c321607acae2450974b6e194ba02060966709b59e8b83e611716e20f0f7669e94dd0bfa258a75f21679b475fd1d80f6b81351bafeeff3682d9ede12edc4e0cc4ad46cb084b327e3b07cde426ba13c9f5857dd4094f090f9c2a90be857d7c44993bb679d9b8874e1f6c6c4a57e5c9649a94ac50f4e1e19b911c34a744ad40f448182fb462d96e1f531b284fa44e9b8a7829d7200510bf5276fb8b0a61f3f85c661fc93b4da02d4a6d24e9c3bce8541bda498f5fd6efd22d66eaba1add9a6f017f)
(br 78
(pk 7 26 0x3de24ef6a4e3918baca1d1d6e95af86edea59f5ae75eb47f010f1c3e176e69be84d6874d70c382c91026ab053e8058298b344bed21322952e390c3b16cfa25a1c3370ddbd4dcfacf02895bd9bfa0ee15a9be25db914a55bfd233d6622b5a7d63e13312c4b470c39b472fa5fd5988a7de8a210d33fbb40c0f7eb019aeb71892c31c146643263b7e983)
(pk 9 26 0x9874aaeb27b0c3fca71b837864736b0575d2b73d7450ff42e2ad88e2db6477686d4c74550ff42e81180555c4a1381deb1fe377b3de73ebaae8a1343756f085dbc6baa60feb0ff2179cfa7e3ea23e90136f6874cade515bbf8ff371fdda657e9dacb0d72a90b3c42741e1384de73e9fb352427a6cb16ebe032d56384068107d5f669bcd9df49c1e930c3abced00b65fc1b9546cfd2e8a53af562422a9b4366f06bafe114c3d9e8955c322730ad7ac1ee01abfda76879fa65ac5e7211fdbc1957f0b3c74feb771bad00500d5f755bee8af61ed754344be8056afeb28846ba241edd2396acae26edb96e9610bb29d705adcd7759ae945b32675ff4eb1b3279a619b9d64dcc2d7288cace054389b81ea66bcd671ca6e748e38b5b933e9295b2fa71b72f4e1d95d71213d7c491bf7f0986bc272bea2131bfb4a707a155c35f8f8ed44f596a3a1b3e9123aca37e4c05fc7fcd3ac4e4992c32d9c256ced6cb7f9bcb0ea2131b2587eb027e847eb3f32c4bb709ebe1b4d6c23e8ca6be35b81e02ebcf09ccb197fb2e9275b9088a030996a3b3f885f4066eebabfc402b7f8dadeb11aa85d55fe61e8a93884aa0f18962ca3f4933))))
(br 110
(br 82
(pk 7 22 0x1d675d3fbeabd5f62d861d3d099d93786f130ef20a7f493ae6295faf7a4b77101bfef648e0d57d5c4980bcd5ef48b77d7c452395fa09c3d6af5875bb7f9d7010c3b16c422fe9fa9e8ef4932c26764dec2dd3231)
(br 94
(pk 8 22 0x308ed32a7256243aed6fb6d6cc518b3ce34b894cb750da1ac407365da8474c867cc5fe8442d7768bfdb221d195f19f78858b844fd7e489fc2261057f1b59e3a1b3f9c39056fbd38888d7dda6fbd4483406ff878c53d252b64841a364842eb5c6ede989da1e3674630e715ed5c3471275c1b4a6eb3cc5e70c9d4733d6ad5407cda3a6bbef57c62df76884eca5dd41d32c506a19efc767a2451b8f8fab511f47845a8c59336191bf5fbd50e6385d6b8d70d71af2bc3b5f753b29ea0281d36cf07cbd893783557ffb55eb)
(pk 8 23 0x3231493088fdef4f8af528e60cdfda76b09bc665368a18d5c3bd5e85d3632ab4d57684164f5af743299d7daf39fced930660a6285cebac26112ff3ae335eeb13658a5286b5514ec73261890cbab1dc5dbbfa5394cb1df9349c3203ed29cda1e85cfe882b7803eb7f4de7e00e256a4f9daecbabfa6bacf0ed8bdfc44310db67d0b8e5d99b0c9b201eff0d14f260359bfaeac76e8060f616f9845ff8928c6bdbb88eb7d7fceb033fe6be8de70fba3b3aaa1aeebe26e818cf7f93e1af49d6ae068ada02543d3a19f83a7785d59bdee2d0be12f6ae62c6176cfd89b261f3a6d8a844fb147647667c6509fd242675daaa3884edcf5884d7bb1c1eab926865332dff45d5761a7579fc3f27e9ca6ed55d9e6f6112abfdeafb553ae1f)))
(br 94
(br 113
(pk 8 30 0xd755d06a7354960724deb7457a47cc310b2f62eea23d0e15ad7315872452ea0db68899a515be133fa7cc599750c464c50b4d95b6a81b438d71dee95bf3a517aadd2a220f751d0bab0edd7a43d37bdf86b53a18de863a2779ba9a897331e068a97b1285215d737065220b7ae3b50eab97ea7bd2f625c50b66192ce241bff2cc3279e1a50a84e62a877106bfe71aba1480157eed366ce1e9316fd9a13a8b66ca4beb55)
(pk 9 36 0xce1753b2c757a8735d24fe6f28d06f3018540e13b3c365ec496771678540b0977a175094543abcd7019a9b251bcd0609b7e7193c318bac2bfae184e136aa311c6f67dbe5f9a9fce219bd6f8f08aea9f7127f7c2e8c506030d946eb0a9c69de6cf6d18e93abc8b50e7f4d84579badb5b663f50d97a6d22d439fd361b6d8d7873140e0ba56fb3f343b4927ef497c709d7e211d6bd9f0ffc71dd20b24f5a52ff465eb8b794acb0cef82f996d0ba35d3fc623f8819c585d6311529de6c735679472e8d719f380653b5d6779c3c17a2280f7cd733e19fd24df66831881e94652737cd757cd84e67e682c9f6d1d07a3aae5793f0c74d699851be10d9a0c629394d25daeb67de81d8e67c48c7e949fcd11fc57e3168dd7123412ab9c5b41e8537bd27153b46356f9b56a614f92be737c1e429120f3ea727e19d75fe27d7ffbc1c57fc2a1bb2d733c49077654f1e192548f7bbde24c298d048eca7c0f9a3883b1cf7d383d9e2113fb343e11d0a66bdaa816f4aae1a7d))
(pk 7 18 0x6a0b44ba83cbd59d3b1c6bb09902d1c0fcf4d9c585bcbdab9050ae9ca7bd5b80e7cf7b68657a3578bad6e87843a779be0b530e89cc38e07ac4fd9b37d36588a33d3ade3965185c6f137645ee11fa015270786e37e177160fd1e5115f16fde7c1fd6079454c51b13aade53b0ac48ecf07fbc3e4f86218b5cdadd4496af35eafc2a6c991abce1dab861d66c5)))))
(pk 0 0 0x0)))))))
(br 68
(br 72
(pk 0 0 0x0)
(br 60
(pk 0 0 0x0)
(br 24
(pk 0 0 0x0)
(br 88
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 76
(br 212
(br 168
(pk 7 34 0x22557eb11f0d57bddff70ea6fb310d9641f1286eed0a849b2ae46416150dfae7de711832ac67c741bda930987f8ef7fd1a156a9d609f680e8c5882d2dcf8e8ef11a3c1affadd0af7a194ccea74dc55cd565831aad90a7d79a76d9cfb7e90756853f59d6a549c31fa99fa1b2c83e2579cfa13355f7a22c7b475128d1548ed149add06f79a8ed7659675bb46b7e73)
(br 192
(pk 8 33 0xab78b3f55cecb7fac4879a0275d19adef49d74e2a86e4ffbd0608b072ef4028ccd549baadc7f3eb905b8b36b1cdecf66a12c44e20463744037b93c468f1fba2aae336f19c0e8d55a2f84e9b977bf74d30dc554186d4ed1131947e3311a7def6c91a5932a188c26195f77b9f9d7569b2830ff4648d907f84ef76580b233680a240ec7129968d0ab354e138aa3368ba2a0cd40689cb2652119692263f55a33bf0a31f51ca5f30dbfe0d31525e7fb749f8ba359e19d3aae66ac96a8916a1a4dc0c86969e1653efd0a7a41342e60ecbcd62eb3ea2f4f7a07710691d0a4292bf679b47ecd39b1cca89ed)
(pk 8 29 0x3792f686ef7a9c5de41458cfb5d716841d96f9f759f526256a94ced1304e4862658d7f492134dbb5964f9a8fd6e099987667d1a3f499b8a606ab33d0dbfa9f6f12bde1b826cb069dbc51a926c8cd371f91862ed21b3819ed23b8835fd0dd676f46b8b6ff758fd3693568b10dfb5ef078bbc829faab44a1757e76bdf251a231da269f016f074ef7169bafc1a233f7a41907908fe7a33cd11af49bcb39189c4f7ad621be35623f33649aa65ba9979c8d02250cc9ba1328988d6abe8d7445ee26e603fcfc779d744ab1155ef19c82cf49f231986e1466ae65332cca92095ce6c323fd12392d7f93e0537020b3d19d7a02355fe8f6399358b6ea0f5049d9cd0debfd7ba486c374dcca26bf4f)))
(pk 0 0 0x0))
(pk 0 0 0x0)))))))
(br 96
(pk 8 37 0xd72d5269ef580b79d75e896faaec154e65f6423780899f5370ce6a07b2c65df91a42bf53a6e8957b54534f17a6d435797aea6a53c6962b21b1355dd7e4024a212c7ac367d4d35eafc6a8955d4eaf790f81f0109dfad55247e239aa0fc4e8d7f4fb3acd6aa09e4f599e041fd7de865f69e19891b6ae63abc7e89593c9a9e4277d2bcb59f9960d6aafb015287e674e38bd602a70f5f66d2ca24fd32c9e9eb55492f4fe5c32e4bad7a3e9f93c84de361deb7dc9e8fd82e566a5ca6a75781679fd926648e9b81e77d6ab87e6383fca9c3eea55c663649be90cd49b81375fd609f46602338d4cb6f1ad3f42d57de0367f4e2c838e8d96d3f5ef298d484dd25b7b5563eacbddac2513fabe75c69)
(br 188
(br 94
(pk 9 39 0x1d0952bfcf3e1acf63acc370a06a44c72d67a4fc300ecf856aa13b0a9c91d19c474f9da3445694b90afdd5120e03c088e80f9ec75cc2922b34f47f6b6b4a5dbc89478f0b20e9b67b1c27539a8e921512eaaf71a352f82b31d059d8590701acc2735c74defea9c1660ad77c2d3e742ff9ae1aaf9f8c7f581aeb639aea7431de68bf1d30cfaf74abad1d43bfec135d252e0b3542f11c16df6f27e1835aaa789ec117b868d49f3f5231cf33f1eb3a16c6768ddaeb6aa31213155eda6cd5ee85391878a493f128bb3d7e4bbe58f7a5e97a1de156d45b0f735c06db27936def31aaa46f4946abe1cfb46cf638b335891d73dda6f1d85e8d01bfada6af05820e14f405c0480c768ba4e1782ef50d9aeb09c0ee23106a3acf4a06854456fbcca33153d1d8e4f328d117975bd2381a28dafe760b1d9e896509153baf5b7566018eeb6c17fdbedb377fa0b44884164b6aa35e1c292e9c7ef48535238b321bd27cc520d965312326193e938463c93144e59f74bd434744d29ff390adb5f1c4537b04eaeebfa9f755e9bb11418bffccc28e62dc4bd896aaca665e775d9f55f)
(br 60
(br 138
(pk 0 0 0x0)
(br 118
(br 104
(pk 8 30 0xe2e3e69f92dba43a7449d7ad38a1e4732a1d1729d1728b19e63bbe715392d26be7f54a71d3a248fa37d26f97785d07aad652250d5f3398e7592a74fda37fd4a65449d917aae38d7d0c364731b7d26897fd571f8633f52a5ef4ec3a6b71c1eb21c9f47d1ff5e79c43fa725b3f7f8a544a9c3bcfc2866335295dc31d137bb3d9add3f19cca35a92d257caf9c80f0a942f3baa46a0e3ff9e63c903aad68c56a53b96512aba9ccb54cd9241e635da19dc2f13)
(pk 9 38 0x6b8ea9c7dcfe20755ccb51003f1a75113964759d9b4a9d710b541ff1e2cf783f09c4aa71b73350c6da319c758bca6658fd7ba55fd7164b033ce2433ba05fd74a5b94d85be3f6e9467d4aa9493328e19d4f7679c377887de64b21394d85ba47db88734c6174cb5dd8806431d337e5f8c64851bdc8e9b3ebde070dc6737d7c12d12d69b178a9406e8a175ba33afd25e6afaeffe07fc42742718f68d9eb744a4bcc21b719475fcbce23f191329467a399f4a9510818c4c213bfb732dff57d7675c6735031f8b5d0baa29b32da3298798d24eb84dd6a53eafd5fb383a420f3fededb890d9aef32591d1715a95d69b5b8965efe68bace2b44e391207a5e7912cf4bde8a3571440eeab2196976ea5a257a537bc893b620ff3c4cc732c4b9b1f89caf98e218918d6a0745cf789cb2cf755131d4c2612e913f658cbbf4dd3bb90c53a74487f84d6931aae514b8c4b35e588d1e15a54a6b6be09992c6fb96334efc19b130b2c375ef2f34619eb59d4c5ee1155fb86e5967bfaea57d4cec75e162875ca75eabbfacf179fd6f1c6cfef09c32dd2cbfaa7238644c06ffb0b3cfc1318f8465d57a86e2c3d34cde178267e13a10eb1d8649ffa965))
(br 110
(br 88
(pk 7 27 0x7fde66be3bd771aaebd753bbfedd0bb5f0778c49db6e0d2de94c7151bdda064451cbd1fa9d3c4300e7d8e741a590b07263dbae52752b460344b7dffed27838079f6ebabfa8906b1d088927cf82cb20d5f9d75a96e2724c6827cf)
(br 113
(pk 8 29 0x1dceb8d79265c8ed337674c50f5eae52a1b7bd4b5e0de7c5fdebb883bd3fa73b5bca7153cd1c0f138274925e4e1874bd53c271338ece3570ef52ae8677591dabd0bad18cf56b754a157fc1c3989226871d7b5629f437bd24d928c9f1d5f990a9dcde1d3ae183d6b09c3628d645f75378d9b38554c0e165eaaf6e35439eb0e6ceb705a94431ae3ddd4a31cf1323b87546db5b82c6752b098a3f6ba59ec472683fdb25a30cb16150baddc718f2675f168c26ff9dc2a7f4f)
(br 182
(pk 6 19 0x6bd7bccd75b9067483c7314ebbfaf79aa08a77b4c8677c53c997a86bef7e1e638ec43b7cb2de1dc206d9d121d4f)
(br 99
(pk 7 29 0x1fe3a184dc697afd8472b76b88a25f1d84455fd7bfedb316df3791c1add05aaea54483a077a03d4e3f3a4761bb17e0baf2bd24dedd9f7194e7e2aa24f118631634af1ce391120fb5450ea1cf717bba76138099324c49e4ef4ee6f638e9273dca7dd1d88a8928aab41ac3d411e4e358ffd)
(pk 9 30 0x3c42cf6ec987f4e0d16bc5fd529faad09ca6130aa49bdbaaf76bfa528195eb54497a8e68f3cafc7178f3a5dd60329ef524de2f71965851a070a82faf2f5a3ed21d295f8ed702dc389f9379d43b3c5e4f839132e55c0fad5a417d2ffc23f689fd55681c62175ba01cea358436cf5a88a0d2940edc3a44ad50dc6137509cb20763b3d1a79ddabd695b9761641d2bb93e9338c34496a24c2dfd03b08755ec21e8e2351e947f7cf76ab95e5abbb142c7fcd06130f68ece27f8d1700f46282c9a0c2f4b809435d82c9f5959c27678ed68ccfdb159d7516a97c21cd9c5abba199f766b879d5271a76e397a2ce07da53714355cef5e46b3ffa00e7d129332ca6920d7128c279d49c0e8d63b3dfdf390cf3c9a241a41f124ee4473bf992ed73ad3c3c039d75717bc7e1324d64d74bbfac742a5bdf8a49a24eb85d7698b1152af3529461533d26a54724d4eea17769bfa0d1fa4b8df83a0738d3a255730819bd0d06bd01d4ed730bb6ee7d673b5765359cb541d7afd26fecf700e00e4fb4e93c07c9d38b55ea3bfa06cf724fa97b4a05db9db9e37c4ef8bd3ae28959d0c261393e0e25e7cb549a5b32ca60baf5faecb28d63b3dfd3b)))))
(br 102
(pk 9 37 0x1675aaa5e6491c69c179925aae0b09a993eb25389c3a7e42e78d7bd37dd8b5471c49653f5f9cdec72ef5550baa942d8b5326ba5d425ac9f85678b34e54c3ea05e3b129f4baf40e0315b746a5191c1aeb05bcd8e9b2c92f1a2d75a154f109af7e1ae4f6ee39d41c2663a8af4875e2febce87634e54375cf10d5edc59dd6a9e2bf31d2e7e6f5ea7c3f139112294f360b1445d00ed74d84eec548580ed7dd1c54c620b0986cb2d19451265d794e5394f113f226197f5e28a6244dac3bea44cf93e1644afd8e0b4da5e48744efa2bf882d1ebe4fa253e5f1c454f56b7294e5f29f89d48232f8b22deb97bbe35ead6d94e360bc4c2af991d6e388bdb6df3191c571744ae4fc0f83a497bacb8cc7e28ec1fa16c6a2f1543fdd61bbdeb149719673cbd0b09c178fcb2df27b794e0b09bce1b2c91c0e0d0367d9ef38d15f2df46cf7170c2ea4b75c6df2ca7c83494f31cd97e25deb729a365c32c86c1a890ff31a7ca713afa5)
(br 90
(pk 8 28 0x499366f8f15834d786dd44936b267efaae45c320f8664d2f0cb5a716a8f19d44498bdbe05f4f4a47449641a7e05f4b526799e5a85da51d2cbfa472a77d12dd0691e174d70f16add79cb26bb274394e05c345ca29735d9a8f9f31ca6511fb748f3aabdb936abbfaeab971a7c16515a58cea5bf1b3c8f59638387275b6ea45ea6250c3a56351921e8d7a9335dad5bb759afe82c2a05f3ae2ab7e96b4a36db8b06b7552b77568d9b9e4f91789a533dc59f8ec88f86bd45d2ecd7f47e34d52891af1d57f7837ef63fcc725191ccf3b01eddad01f8a711db5d35c9f27cee941dbec5ce3bfcfe9901c37099e4fc4bacfac24705b751ec716a554899316a0d245b6eeff37f8ba68f5a1fe69c5aeb74b)
(pk 9 30 0x11de6bb52addff0a9b7783a7c722aaa1dc4967d57c29ebea501a5f0657f1d6e933791d6946b3cfad19fa6c353cc334e893f965be52b1a7c76c23a41c69f86b6e46a399b2444a9cfb075f06906075aaae5e83526b73fb4647bb0939923a7c1a5971cd21b2dca9757d4399a979d751a16cbeefe1a9caad27c5d35d60a92d1b785ab3e0d2ef73378d43bfe1e4b8392d2aa5158534bc315996d82d7a46ff4438dea23e197796a1b45dc6db755eb3d4b4e23d9e93535929cb3be2c8e8ba3b2c61d03d0d175d8352eb737b3d4ead0526b02e390fab75444b53bcda35d9f52dbfe077bc16bd52d7c2b07b92f89bc8ebb6f98cc75171adcb510e9fa85d21c69111596a74afac98fc51d8739e67ff4fcbd5bd5c93755bbde764d159a0f058438d60f7ee8d539d4781e7c072be1df1ab5366f197f403aba940d0392eed2675bd17dd471c4b3f17fb35578d14557b499a5a817362d654c5956d552ad6ba935da945e7d12dd59a8d05fbfc5d21e7c912c3b3eeabb235f4066d9901f7c1efe97bd3864a7c752bfabdf303c9ee965aa554b9e3e8563b3e030792c5dc3d60c8eaec35ead296be17543d3854fc8b28c1e470596452c1c4913368d2256a072f7cf5b8ce0da9))))))
(br 52
(br 110
(br 138
(pk 0 0 0x0)
(br 72
(pk 8 34 0x12e7e070583e3b09d8ee3752caad0ff6783beb7556cebab91c1f3ebe94bf087ee7fd72d9e6d238f9a74198b4bd5b55cfbef54b3c8edd3ae88a0142683eb4b0bfb1a250eec23feb6fa985d2be57f1d06539e71e35be772a6259f0b870f62f277155fb96a257f746ab6fcb16596210f891c6556b3dd54fadfd69343fdc5cd8b267c69c51d8940ee111ae7d6927f084b3665c90d7325abf86675c89d18c91d57c12f4a1d1c0f0727ea42a954bab39ae59cc8640960f687e924ff6bfac13f8950bb46d5)
(pk 9 32 0xfaa50a8453e8764ca5dad4d9baf3b77f4e3ea1fad2ab3946ed5fe1f8face642affb5468df59350660967ffadc4a68a4719af9e679931fa4bceb728d2f06b8df90b77b9e5571957d06adbe959cd53ae533089b2dfe3b2feb0567133c97ff6af7490c4267a65f412792cef369f785d15f60affa911aa915f93bde7e1349b49d90ba2114bccb5fa78f219c29b379b2ec866fc754e21119df4aaebb60957f25fe8d54e8cd9b49aa75caff6a4831d1f59dac223efbc766f730a785dc1217f4e0767c2e136ff42db5699aea0dad1da6cd914e7e3b6ff2ff364cb37a484f049e959dd61afef32cd19f96be42eb05dc496094f42625222f49d42cb3cdaa465a780b7a7b5d94b9fc3c0c9dc32770f45fc87f9844d066a982bb0691dd519ed0c5bcf24a1e9eda530bb5a293dd94b8fcd742ecf8f203dff6abadfb96af3af77bde4a68da91aa4f518bff891179bf2ecc91b061979b38b52516aed7135d4aafbd25499bb297ab435616d24cb55abdc6741afcebaf79e92fcebf93f99f0b87dcf1749f53aec8fda1f)))
(br 104
(pk 8 32 0x23dfd9f55c96c3d6a767b1cd153d27d7789493622ef85b2c4cec1504b467732c3a1ce141a9c4a65aa4efe4eb6f3354c2661bf0cb7758a699845a3155fba0ca6594f98c4af7b366dd911e1c9d1905a5c3dd7e6f6792d4fd6dfef799653f907f4fe675e68d546d5c3fc12fc4ceb7bc422bf2ffc25f9778d675d2ff31bf9ff3cef92c93c56b582a73fb7f8ff7eabaecee513184c7ef4864773ae9f0498da362d8845be0767912a26f2fc4cbdabb097fa54673fdef6907992bfd1a3f4de6a0d7f2f15f23c3970c3d75afd3b935827e51490da24c743591dfde2cbd21ff92277c8f0f1beae25cbdfdcfd62f79bc173e639d94e498d07335fc1de3ba8d5bd3ab785d1d77b4e5edd91f094e7f296f7bf073841e25cf0fb55)
(br 184
(pk 7 21 0x124cb1fb09b23903eceb31b3e1b09cfea74b8a307e17a48903a4e254305d791a774bc77af33e4d19da1edf4fa49452f831dcabdba5f7e0d34947add4a32513faf729996c65fb8d7c39339a30581f9e13a7c727711e5e57db8f4dda955f299a9845d354dfec129f1f8eca3e6b55)
(br 118
(pk 8 35 0x1247eafb041fe3b05762469c8f526389d2f048b1512b971991d1d91cb2b4f93c8eef97787e42e513ac6490707ac43f4f75acd762f979b8a6caad66a698c4b247608ecc61fe5154babaa253547ee764cf865d4bb232f3c313b98cd923bdf360c5aff5a98eb25996470ba634b6f25f94d82dfe5131d8bb97fa7c67669aa97d797e6a79288d4d94dd9ceb5a4d90d319d7e923b87dbc4ff59965e8e4b50f07d69609d742e62dd5da323861d3d3b297e1)
(br 54
(pk 0 0 0x0)
(br 102
(pk 8 27 0x59d824a20f57ea53e6f07d9e176494dbfc511f58352a542abef36ff248bb1a31d388567832d7c1352af85d83033523b278b6aa6ff25df97b9a8a651eb3ac7e1753ed1492f4a6c55aa6bb445061fec12d4cb796ab5e0ea1b3cd14a6a78d4dabcf3d6175aad894a75af891a718cb579b1d2d1a6bab39138257ca25de1753ed71454acb10d973642e7598d79d64fc9f23df76c132c7f0a3ae57e4dfb5562832cb177efa7a0f0fd8c3fb497e9bb12d4bfcf49d65ed2b3dd582759faad4b6dfebdd12a657d4a3fca53acffde3d2de7be7c5a4c53f75a890ab74faae289d1469d9f1ba3)
(pk 8 32 0x97c27d44a9c2738b9f0b5449ae8f53b1cc5d8a5e75f04af866146abd4e13b04c88f6755c72a933cb3767f035f78ce8cbb2d59b841f54c2e63b3d3d3f2bc6a97afc8d92139fc7f6e0c557927a43455d2c518569aa171ad514bfd9698d43b0bbfa64c3a349cc6aab261a8edf57e7bcc549bb27ea4629f9524749bcc34475d98b67eb3b9fbe2b03d2cfe1ae159d5e9ebccd90381ed6dd97676419c926c62d4bea70d99f7ac735c7fef4b58f33d677d2fcc9ad9793e1a8901b0b521db7ed2a43a1b0a92de6f3ac7decace4735d438c5855f98d7646ad43e999319c335231576339ae7fd61d5183475f04936e47a4cfa978727d0da872d48e9f5daa7ad5728c1a4fdbe68bd924719d7e8555a0aafc8e93eb0689362a8f7f9ff8b55)))))))
(br 102
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 76
(br 118
(pk 8 26 0x3e11bc2b3a866310fbc621d9f29a49ae84d7f964c9a3f09c4f2c5089f6975944ab6aec11f97b3da70965190aff1fe7861192598d62bfdd909d67cd00ecf09cb2bfc76a4bd55cdec7bf1a35fe4ba6213326aad5fb749fe475b29d78e63079440ba7f9e65865d760aae9233d5719d3e7fe44251a911de59e3928aa4844437e25b513aebee6332ca6bf073569e693c7bd44d4922710f3c4c5e2c5841f8bcce8cfa4b1a866a582219951713ca7d260771613657e659232d5c516ab1435078cb61a71447e89c703f8b085445e61f23783d64510755c61a71fcf86af164f65146c43f6132e48474227145576287c892f4e98a18e4faeb0d965e74f8a757650c53aa755d7b8ddf7eb387f9e44d0b65a7092d4a75b5556b346a51af)
(br 110
(br 138
(pk 0 0 0x0)
(br 99
(pk 7 18 0xc72bc0d829f53bafc9d5dd32cde88b08095782ffec98adbada3934882f57898ebbae498e0353f68dd437d1d2163ee3b881a9109c076e6e94e0ac9de8851d5b7f41a23c494e27a53ac7e0fa9d3ce357)
(pk 9 33 0x388d70f4287e71dabdfd448d7bd444e2c58dfbab3886fce22a83315e6297ce0d448af9f9329622dd7f40c0ecb3273e6ba27c8f326c26aabd24d7310ed5c974f3f2e2febb54ac767a24eb9c80600d4b277a3176b3d13a312eb6de65acfb46eaa51158ecf30c499e28ef7cf66295fd793a4422138fc209d179d703965851aeb09ff2fea1445e6659d73467251aff3cea50f8a5f3c909ad25296b5e8e4f8cb7653c4727dda8903189d5daf386973c410deb5fc93e9f2a27a2704ed111e25aa4c1a472e43bd50a367c9f032ae4fc131d963a54a62b484aa507d782f4f8e41f12abd694440f0b32fcdb80b9353acdda2b67a24ab868f398be4728376aae6f0f346abacc7ea537bb6fc89c127bfa06886dd4a89a9df0eda979cf3ad67d6e75da36087241add8e86bd3152e9ae843d7efe83962c9926624f488030ef8b5c4f71933afde5aa25be4998ab74738adc9e836eb3d12c723d9863e62258a6b854859e4fa7a9d8e13d283bb63f4dbab1d9e57c3712bcc4a58933c4c277f454f1a7278bc768772ea12d7cb05577d)))
(br 98
(pk 9 33 0x271d54b0b3d82e2957fc1a33819179fa102fb79f11acf4a9885e1b9ae2532cc6dfef7bb2108be824c2cf0f8c23e71e7b71fa4bfeb34f406dfe75e8c1abf35d577a416a9125f89aec168de9128750996330a25d3d33e05b1d9e1a0690f9cf3ee89756ba3186dd2c675ff6833d6c2137141acf4288ac39ae0f4af1115e619857fcfeaf59e896faccc672d1876dc3b5a93f82475f8cf1e3192216abd62da1a9e7c0767b1c9109d854ec5b7fc457f40687e78f18fafc9639097e31e6419e2d755d52c5182ebe23a6b8261a2a5aedbb7cd18e8d852593e72bf433b406c1472377f96f66ab8c9a86a2399e139ead4d75e957c154a788e3a07cbfd242763b3d5ebf5a5becd07242a7e22aad1a4863fdabf66ba80331f75eb09c5e15518f8ad42869922bfd699aed2799c895ea7b9a807e65fa3886cc35ff818b365d27f109bb561c3ddd14eba145546a4768d6665831e60eeaaefa0ef59fd861ae79258a1d853084e26630bc8685af13fc762f0cc69f5846b8e614f0fe9cb1098c59249c745da31a81f9e4f44dec9b55)
(pk 7 31 0x27d1bd696ff74b9a29bd3d1903a5b58ad26baa0956c1e6be10dd240fb2c0feff3181fab43aa2ebeaf77fd4126733e6d2ac12fc670ba53196bf0f84701809df7bd5696a55a0e6fcb81f9f234ce13504cc16f1789b3798e1f7bcc66ad317f5a82472d256a13146a9164b503353891c96ab86e6956996cd83218873dc6af9b5b4e631d18ea7ab45e5a6dcb5679fb55))))
(pk 0 0 0x0)))))))
(br 102
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 204
(br 76
(br 137
(pk 7 26 0x7d0c9c94506462b32eb3e88a84f36e7552bf2a4fa660ad7bc46c6f88edde7abfe79f32f5baf30cc35197ee29608cdfb79f150ee683aca66b9a78ca8e0d88cad9d4fb5a3928aeb54afe14e20427c1e143403bcc28ccca270ea0dd64f6ebed0cfa3e991caa404275f855e65192e9cdfc1)
(br 152
(pk 8 29 0x10a0d33a351c86dba79ef73e9b2e8aa919c0b8336996193041d421b1891b751e4b55ba317fa88ce338eb30d92cfa42157fd9ec11c9b4d4324719d661547b74965155ad69bae06b759f9a079954a04423754b781b864a37597acdd1a6fc6d6387fafccadd5381d067d32c3e08e1a9ca62641b18835109fd8629e979c2eaf702cd31afcdf2428bcedd3e88ff6231925bb33deda251de2a86e84cac7330b9e5598ad668ad177f455129b48e36eebf741fd88ecb1b69c1f6d80f9)
(br 161
(br 151
(pk 8 28 0x13d46ab517679e7427d3d22b449d66521e2174cf354dc622288408162a01ff8d7ed00d9966934b1095be31e1ab894dd6c65ee9b8d4676e9c40e69b6dd3e9aecbda1b2653fd9fbfda345c0b63bedb74a4187c7d7a483ab431474fecc7484d4c6519af091e2a535de6b37319c0ceff65310552cf319ff9069a79a9b97ba6e7d1908b73cf2cd2c0e420f7fd17189a82a32eb834ccaab41bc1a7918fa4f01e262a81499cefcab4d7759b2311a92c65b3a9)
(pk 9 27 0x1953e4f4da247119655492b1ebf1a97e26a50a8be3ed52dfed184cfc56db498d439ebcf11f5b678543d32d9bfb952a59b44865079f873e5e7278d71e7a548554a891aa0d62ea1bbad36c63353d4a23730e2c702334a5a9f58253448fd2623515787255a9f1546a652986e9e1a6dfe6cafdd64b7fc3942690078b1d9aaf098fc02cb07bb8a0e4c934f13d4c326a210156c3c4f072958c8f8b807c4a84261bf60d4151983937324f3c3975b35f442eb1a804e462731f8d2934b24cca8bb1d1e75da379bec65327d23de74a3387f9a4b294fb9e67cdcf39a8ca9e35c860c32a3d37068e42b5bb32307f3e9b39a826a419657111aa4e606c98d7c88f4f898632a4e4e4fcef65ba5fdf738ba423e295bdb58731615793208cc914933920d3cf22335055c7cc93278544365e2d1867cedb1a9277e19e2a8cf30a8d5f5525f85493e271650dad41af91f8e5c73c23b32bc0883cf399b7e5c535d520265c11941eb3dd69b288e44aeabaafd3c3284322aed7bd52b301a56d))
(br 167
(br 131
(pk 5 11 0x32031956a9baf48691196545af9c86a3068fb0a35)
(br 159
(pk 7 25 0x391f5ff310793cfde7289e711c28cd268f2cf461eadcb3ad8da05cfc04b33ea88ca5179dcb425b995c4ce08c34d228859e58a7959b6c27be83456ad91c30cc9e65df0b5499fe6884f2460d72adc664f249cb7553d71cd10d98a7be11b78466fed733defb3b64cd84602bf755e5065fb99a8421adf79398a0bb655)
(pk 9 31 0x9e16a77e4aedd26ea1feca32c911a5c6ab1f7fcfbadcfad24ff7499621196ca02032d4239308f35bc9f069b71db2a4ff73c99432e555bb71a9f68e4fef8086c1f1701bdab727df92665197b6bc436f1e8de57b2a9856932defe140e4350c39436badd06cabf01478d72de4cd8ca5f9fc986788d77551724879d90c464f7d1f56eea9b1919d4865b7b6dba01ed49c29da6a06a4671cd6ea790a15cc23198cbb7499263f850cc783de235f21f85386ca19022a8d57f5f8e37bca5c360f56c6a749961ebb4e67ef3d6d1c618348b28280b86dff6e9d2df36a3d440d49943a794dda35210f4deaf11baac617be6bcdf69f334dcfa036eacc3f8f68c519ab7fa156e1ab88bfc7334869929e71338e6de75c8cb36c8c4cdeb13fc467b4234241834f8d78d719d4afdbe599a3f3adc7228b014da14665d7146670ca7fbe8469e4fcb8652e6f5bc90cf68104f11196efa4f6b86779c9fbaca71037a19a491e4ff9e2cd24d48932a05a31a81b361aa7b7c0dbf07)))
(br 176
(br 131
(pk 5 17 0x1ca9b57a48fcca316083496eb76b896a5cc2aa4ed020151)
(br 133
(pk 5 17 0x23a6e4c2adf0592d661b28aa41a022b7d9f7246feaaf)
(br 119
(pk 6 16 0x90a4a4c4aeb4ba186c8b15b88cd2ab70aad656971290c3c5f7538b066c0da55e838fc9e6f)
(pk 9 30 0x57f6ea4b278cc76429664ab5caedc8b0366ce96f9d46db642a8285fa1c6bba8392aa242f13aa0cb73ec5f0b7ae45baacc6466db2b02c3404a227baf13ab28ca859b37e5e196e6b8ec4a2fba8f47dc2dc9d43c653a994fa9728c33c9964c9835215be93f20d012c594550f4a256e20f1fd7823329161b5c9af6e7487a3917dc67f8e28beff9f566973a46bf175b7e142a1b4db6d723327997f71666b86d72dfb71af26da13c068321f1563edf0d8beeb7fc05521622b757205a4de5dafb0160a390cca4f016b4343d127c85536c18505d0f718b83202439355a9b9b75b3a46a7d99a0c9e5112ea7b996fda43070b57827bcc2e189e691c86dbab37ee62a48c5ff7691b88fd2f4a41886eb118ad2eb3af0cf6806d70d22a7dbe806ed15babd2754c4de76c91cbe2ca37ecdf60f43799b22a8c44a326f352bc84cc3607084038372c76074b84634dc4831c466da6e59becda30dc231a656339c521f3aaa9dbfb8877423f323a49d775b99db520460d3a5445e69a6155554dd269e9ef9774519dcd062a9abf77132badba4b4f1dbf63dfdaca6f4281c649e04971ae716c8c9f94aeab9adc8e33012dfaa8707a0e75f79c566a5af6dbd))))
(br 194
(pk 8 29 0x7efb31f353c63beb6c77e4fb71631bf36df77a0713c8c34835664b7113dae12cd7c7b71e78b9301c825b9d82a4f41919d675db88ca352af5c5120341edde85b09ec72bdfe2f7b723882b349b8a5d4a8967af51741b7f90e2c3add9ebdd129ea615b29deebeebf4f79337338b7db7fbabfaca288be93af41f10eb91dbec3c93198c8776eb33d262a14a24f7f2895c83c7e236349d9649c4d20bba98dc229a679ab5f4a5d260390e85255e9195998a3ae473113df20d5f946ad80d4aa9bee85b6ff2886949c194cca160d29ede3aa3e0cf4cd8164a9ae83c70aa257a071ca157ee26507d9ef24f6681)
(br 174
(pk 7 26 0xa63deb341ef81a64fefb28419f5a798c19237d6ff13ef700896faa3c9e667590ff4c63557b96396d906766e285b078cb1dfd069ca46154220b9b7a4d17d177b2b70db96a910c1fbdad3365d146727d049ef6fabd96047d47671c699d29b7f43fdcaa9016f448c4fed55)
(br 212
(pk 8 30 0x821b45c76b1299d5fd19a0d271da2ee57d4f7069948f831bcc9ae0254a36f147d72f1c75fe899f897c7bd14d6267b2c2c1deda0e63e68653c32fca2e5335011bf7c6d07dc5ae5171942fec938eca6bd25319e4137bccc060d7152e18c99ae67c298c3567debeccf073ccb625418c9b44ba320d0ff4b79a253378a5fe9b9b4727a52e1bbad171892e95cc5bfda14cb105ec506070da3c76e51f94d7aeb013f44a4598d9e0c89f165627c4832f306afc77bce3ed980c8eca836686e128fd17f2023cbd202ab4daf38c894e5fbc0b29b2c79b75eb1cd4f2e619c4d7926639b)
(br 94
(pk 4 5 0xf27f5bccb8f5ecf51285)
(br 160
(pk 5 21 0x45c1efb369b2bf7bdfd24dd50b78cafd06ee60739663188d5068932d5253)
(br 200
(pk 7 21 0x2fce5b34c766a790a5b12ac43711c32c4db4ef3f43960f3fcf318da0e893c8da2ecf0dd8f6e9e11b96f40667c288be289f2601c23e3c38cc189e04f87837590d299af28ee5a5c4725d3c36c75ea1506a521bf00989548c74f795f83e66e6f78734b4dbcfe8ed061318e64fa3979230346d6e63de82d2e8965)
(pk 9 37 0x1067e298fcfa22fc8cc6c8110b3b269345eb99fae43d81158bc9fa8bb8b0d2eb3333ea5fd20442c6c0b765cb37d1765078bd0b4b88c8bbc8d81f45d79b60e326b697bf6755783fbd4b87a3b10e3968b0fbfa6d03f280f9181ccb67a5ccafe83de4be09ee2dcc4feb3ae6583dcb589946637053238356b0f4fc76823ef6f83e07c2333516e5a552710ea973021ef43e1631334460e0febe5b1ccc86829fb6877f6e2ba44f3e902d0aa4befd6e59f47375c96983c666532d42210b6339082ceb88cd43d1f92db6031942835c4850634c0b2f97bf6e66c88b9ff97f4e90786b5fef023d7de9fb283ff2da023d7de93cfcdbef05f58c40f34c58a7d553346952a3c6665214d332cebdf80dfbebc94af890563223396655e93cef679b5f4a2436329a44c1b1188eca3e9cf3ca1147b344b4eaaaa57e1d28e269a611a2e1339b3d34f95bc57b3fde3d226eb299bc1b99e13448d364d548dafb4f0aca60d79c762f8c59aa972becdef38e4b4c6787e57ef5f9d929b3462e59ad3aaa35eef02b4185a5c3620b9af4a5fb448cd34c1e3b63))))))))))))
(pk 0 0 0x0))
(br 60
(pk 0 0 0x0)
(br 44
(pk 0 0 0x0)
(br 72
(pk 0 0 0x0)
(br 88
(pk 0 0 0x0)
(br 24
(pk 0 0 0x0)
(br 76
(br 174
(pk 0 0 0x0)
(br 212
(br 168
(pk 9 34 0x1df6e2b44bfe2abf760926b28f00fbc0f990e5fa42d5c13dfe314b63a3df2675dba3c8dbeebdd82cd3f216d96538dcb12529d6be48f46a0cf484cb2f3acd82a72d54c3e9d39f681cb5c1a8881191fba28ce96c371d3653705a4c49bd3d6dfe039b5bfc644b6e839f0f34b1cd3e33263160982b2aba27c94cc1b3108e8cbf23d284703b1c8bde8e7c8043eab859d1cf8e857da530ef834497f4a6a1de890ddc4159f0d9641f3990b6267eb055732ccced6a80f14cd57da94170fac370a83e1b7680644f68ebde1fe8d6e1d858367c06f5d5c860d322f5ab66c114c08644c4a28d12ab86d3e156080989270d83e7f67c03f7a34ede2c109aae76405621b895b4868e3054d12b20e43df6abacc8e0232b10dc1f12966fc6ab2c3a39013e8c4e5ac7d67239964fca87226f393e65827dacaafe5945314c66a77ee1a6130ff6686e3bf4683346cb07c135ee7eab4362983e130df69db3e197b43fdc583e2558afba6ecd1a9b231469fa65b55d0891b55)
(br 192
(br 138
(pk 0 0 0x0)
(br 154
(pk 6 25 0x1ebd736bcdd69c847607319cd8e5e8fd82077d8ed8e565a91cfbb75f9bcca3a958d80bfb8567b34269289)
(br 184
(pk 6 23 0x1bfed248b714bbc3758a9cdb3dde663728eb7a29524b7f33ddc524e0e1aaee63292ff60f7958a9c0eb232b3c08b2cf55f04b13b1264e3427ac4b5731b448ca42271779bcfccb)
(pk 9 29 0x4f73a2f9402a6edbbdbfd568cd83c5af738a6a8ec3ffb6ff12a15f9d9379d7506027bddbdd5c59778aa3d3d69a63cb5e7d00afdc6f42250221233c85607329b50a0466cf6388d06ea3ff79967dbac8b194690daa021b04e0b6f2377cbdeae079202daac60c90c988788ec55d9acfb135b255b729976edbbcfd59a958283355cc8d11a066fc1059b2e8abf19d06935b8cc46733506b7b82e8cd06974ddcc9ff279e2c1aa7ca55dee60dc845c59cb2e2ef5fec745de41e2b7ee23bd06a6f7316456e2021b9944762cf6d039597327b4e86f2c5b0c3af449af5cf8bab4b175478e43fd17f790d961ae5ea2c7fb04838665379934da9b9f89ede83c3663589faf7adc76c7379ef38b37b99d958c3cd24cc926a3469f58f4e6f1ab6e1b7fd9efb4f886c62fa7c36b70683fd779f4de2af531c0c869653a34b2ab59e078f00b935947a9dc54b2e07a597da350c16d5716b119716c0ecf108cd30cab4d2ee6bbc2edfbc80bdfd63046f43cd79b99d67ef7c9066e65a9943beb8927c9fa57160aab51a92655f966b243cf202f58fd128e4fa9cda59469956f574f))))
(br 48
(pk 9 33 0x768b1eb1fbb5829a61b92aed716bacd6eab93e1a06811f6fc935bc6f97d9aad54c76f2987e274d9f6eb379160b298eb8a4d6e3f03fce7d922f41675fd60c5cde974486cb0eb21e85582fecf4371bd4c4aad8ad24cb7f2c16d3c838bbde73c9f021fc92271c6d1ca1cd8753601df139fd8d26eaeca37ac47786e68d95aab8b4682776c9752313fda92c60160709aea7e91677a7a394b7e46f237ee024fadc6abded016b39e09c4aae16ede35ed4c387a235ace8b7ed6363813f28f4f54a63a700c69da8d6788dd5626ff780bea8d2340a982b7caf4de2b67afcc62346a24a64a159da066c07c6bad12ed3796477a94596312afbaaf25d9106c66cace0f211cafc1a31925d9f2abbacde9bcd27dbeb117c3f1b0e838d4d5756387ff6924fac9d62704e187f57319bcfd609985335528356e3332a243712bad24361380d13194fcbfb70d894659258709bfbe4138d31c0826661da144ff6a73b53d6d167a8dea71fb18fb793b7a198078af41a13d5c4dc84c65dff7376904f64c4a3b63acb3d12928d1ab88e4b48953e76526dc9e99acfcab606d9d06a56ff3543cc5df6e27986033471a925ab7f9aaed44835d952899fa9b73)
(br 138
(pk 0 0 0x0)
(br 36
(br 216
(pk 7 29 0xde6506a35e7ec8e1fee2c6a89a6985f37f28135932bfa65a5e48cc1f9de678afac4e09c99da17cfcc9f697139f8ecfadd19d375ee6ca6994c4a1fedf76a4a35d7ef3efa826c6890f37a261fcf69c355384c0e5344b16d34c666518fca781392493f211286e5332cfb6f7bd00ae504d8c6c1ac684eae13c4c4a3b769bd255724fd965cced4f5d642979b)
(br 240
(pk 8 36 0x729f9967319d4ec155687f5553718cf465533b2195c5965f64f3feb197b52e758c5bc1de65210ffb67adf4028fd6fd6970f4bbc361a6d1b05bfcd921754371696c7f996311a8979eb9895629baced54d31bd0ae55eb3d2e0f4490ba964086e3ca9cdebd75431feed44b18cc03a1538ed9ea9df7629b369555cceb8d0ef254dd2d91a6a4d3630d7de3b35684a04436505b54ed5882dfd6f2f4cc306ad6f0dc8e2aa0152d91be4f3ef3adae92c6f0265194fd3e7c4de6ccb167b4de39a789e7e5f7893cd5def27ac6ea339225e48ef0ef4275d155ef29b04766586e2537a6cc6355889c7694e7eb732da359cfaab43fcd94dc66e8a1bb55e69a64f46b8b18863248c1c17cf7986591be3c46c70fef567768de05574d31bc4e423375cd)
(pk 8 40 0x19a8d235f633f26bacd4e7d368e7262b478cbed4a4b4c666aa5b86231ccef6f92d87fb79ca552c94fda2608e36ce37a1269a7aa689234ebde3b44ca67169d723a5558919bde2b631bfac2c8991aa6e24f448c811beae1b89536651950d4efb2ef10a69a7aebadaad31a6e379d2044a1a32303b280a6f7dc23129947a2158db802de2642a9dd474c62555a028f10f15ef92e4956f129a8adb298c652bf79e776c48002a25ccb179332f4075e9e63cf25689350ddd6f79953dfd04e367c8f67af4746416c77f466ea3cc325bec4ab90175158cb1d3d12ab994d976c9)))
(pk 7 22 0xde7ea34757e2529a7a321d7d957eafeb28d51de6635dbeedf17bd5d9619e687fef0044d06256ad34f4d4658cb132f6ae534f1b2c6538deb21b7d894849eb697bd459928518aaee6319573bfc88baf512b91291d2e6d9e8adb7a2eb91da5cbbd646f3539bde637566f69f6659b))))))
(pk 0 0 0x0)))
(pk 0 0 0x0))))))))))))))))))),
(br 156
(br 151
(br 122
(pk 8 26 0x9399afd62568f0aa95e5aecf6a3e5d8362b91bcb33e8facc8f02708152b71f36b275c8c257c89878f7c4a9bfca667186db5f3018e1f3c57612c4ef2b1a347a52c78cf875036d48dc4e33ea568aee5d13e95e5019ca59f5234b8bee3f392c5316b6c15e15c88716999c6942b8338e8a4e4fed5e5f68479f6d1851fbe588ec3d72cfa8fae5a24ff13d9b411ed4a6c27b5cb222f323c671df92c8ea57d11d729392d76a5a694b0937cb94115a47788f8c72cbbde366f55a4b3cdaa3eb594e6c84c6909c7)
(br 117
(pk 7 28 0xea2bd1b4456aad068e0359c832fa122bbd97937f8d366d4abcb1192c75c21199714babcade78be6d4243c9fa78d62aae2a1c3fe59f0569fb527e4e6458cf2fb4c31a49e6c9f6d5ba97194b8f0327c7d1c56c262f7c06b5aad06975674245779796237b22f92f6c7f718bf8e719d5c7c451c98bbe660315a2aa48a5d79c938170ca2d47db4c96cf4da87279d2e2a12f64dac7bb)
(pk 9 32 0x19147a7c15f6b880c8f15ca63f4f59c9f2f82b9660367a2fbe98738b3e297fc5f1599e12cc36652a9b922dd445ff17cb32918ad266b39f496e2a30aeb3b58edc2846d0cf0f913dda9b7f31ca3f87cb2cc3386fc4737f0e6f1837d365749cc82ba4eb94def8c7ccdf84bd925b1cfef2d6be3714682bd886d2a71f50e4f4fa8f85fd48b11f359e6d38caeecf2c55b572a9a3a8db1c8b11fd562e28532f2746a6d5e0de13ad1f30f287f33663f8f4717aabd2e7f3b05eb3cf03eda0fe36676c2bb1cbe6d42f491ca0d66156dabd8e6d2b1c51b4f73f83e85cdeb595eea8f3f87a6f678e5d50bcad2e2f99e528349c3251902a5459991b06d2fe6799c9e6048536b17c29f59391f9fb51bb67e7308f78da49bc5e0fa7b8828b80d7657c78a4feb5a5c5f67a0d272b81e992d767911b76632afa3e0df9ea3f8481485e5914bb6ce3fca9b24e00ccf58ddf12405c3d14a61d815d56b726b1d2e646fb1d4d56ea8d4da3c6c32fee247b8b27159be5fe31ef0cf1e3b7c7635b8758916db2ffabcb189bdca2fb3de456bee9b469b42fb923c33af6db9536364ef1b2fe51bcae5438be1b71419439ac814169ac33b1ea984815b61f9f23)))
(br 135
(pk 8 30 0x1e7c70f85e63949447e9b716d5841ae56f3cf6b589e79e99ab22c9a376e5710689cebd60be821bfacf8af07cff2751f4abcdcab5a7a1b4def9b554b1cfa9eabcb25606945d3494f93dca08dff1c274f52af32160a3d9b6647056a570eb14da4e46af288354107c239f23b0b7dd20c91a34c69f0d8fcfe51505e68bb952752b08e92b3b035769637d6582332e48d4a3b72a4ef3bcd84be56ca688c35ca3b4f8cc06f7a4e6352ed866a5391b74ac11193f76f656b13cae713b2970a8f967ca59dc93e96799fa551ac7cf)
(br 193
(pk 6 21 0x1bef34255e5125a9576eadb71acd1d1ae2ed36ed42a15f6bcb558fd26ea152b9f5b66dc2b91189342731a7c643659)
(br 159
(pk 9 33 0xaea6a6e82282fb330a7c69b288414dc9c3355e4429ea27baa8fbd8e3ea313e66f32a49dfc4b51fdb14c43a9a58aee7cfaab2b08495a6ad64f5292d068d5dbcd0557b5df471bf88b9a0f966448cc88cc547990d054d688ad41e0aade4534f1fb8aa51abf010fdb69fa52cd4d25be9a3da875d6725d054d354729afe3b7051a021357e51a088cfcedd23454464fdc897e591b096397c0de856b36cae6d6454af34127a873355aa5363f46808574d0befa1fbfa2c52998fdc9aed46b876d30bdb560a5d1aa1223931ed3e6453c6617c234df2f18e327baa088a7ed4a748cca35c9ed4c9f2b38c476b2ce4f938029e33473226f718489fe59c63346e884ffb599464b3d9c73fe42308e7c04baa4e7b25b45e5ad64fdf235db3d3c8cdba7b4992de5a12d127b2247da875288a5c62f9eecd914f93fa253368b527333226d4f37fce19dcbcc9f5cfda6d4a4daced14abaf16392c15f8f696bf24df964dc251b418f)
(br 163
(br 119
(pk 8 32 0xcc68a13a49fcf394a0c7798c139c833325115a5157ba8297a0de41ab3da9f72e5ca448c5909e3439a542526deeb7964f0a1e4baaf65d66f6370ef7a12af5052f198feb2fb6d0dae359008bc668d7bcfa63529f88b91966663f424c6f23609cea8ae1f71855a31c946324f0209cccfa459fa0c2bf96eada8a4a2030e5fc6a15ca64586c66037568c721ad99c519f181a42bee1ba7a0c33f2cfac6010ca792d06978c64e09eac016c864d9244568ce904854e91fc522717c71990115afb1bc4e0d5cb19e7a1cf3c5cfa4195c79d8dc6590baa1d3c6d5fce50acc28c1f482547c72da86d8d66933e945f7e58b2e39780679cc84eb3289ac8c289186434074a11a5e0d59b44ff412950b84f09c8872e39b)
(br 120
(pk 6 21 0x651a4e514838de344445593a5e48b59cc8ac32234663f5acca87bb7925f044e09c45e504e917517c196089c5541)
(br 85
(pk 2 1 0x64427)
(br 107
(pk 8 29 0x7ca5ca2bdacde9b5c8ad3d2febca2e31f86c3ce5f6375505c6b92886f225344ff2dd352bca821bd13226217d2d1a979e593646b20b2469b5295f698e322d8cb35b18cb3d622c22fce9795c3f596d08b49ab62b6b51af2d5ee31fba85d5d86c96b93da954d27a6ca2c652bcb97847677b809db55b6b4f3a6bf86dc64b46acd2f0db7eea934f5d75e9b288c891bcaca826a36aa96454d316f3e70d84697d98e3bf2c9447e9b01dd88ad6982f321166a4da2bacdd33cea6e44f61b0249d7fa2eb1e68563f4a64420237843c98c9f99107c6c0fb8cb229797e70bfb50be8ba9436b95053d3d3cf766d0bf525cbcf4d046b2a29bfb)
(pk 8 36 0x9b2efeda2c171b5a1fb8ca519a7a1a6ed4633f39e7234193d3d535c9ab90da4ac7c2f00f78c1ecb86e4eb92358f8fdfc1ec7a93e738c0941c441f1c647ec8ad643f9181fac8f40c9ea52aa79a8ae1cc8fbcbbfb12719dd8ac1f211fcf29ee2905c5557dd722b3783e463a78728a717eed61fca23f608bc56d68a9e704ee99316b6089c8a65171a2b25f1e42fa7b045576c6578a4feb927bec0da48fc5ee4d27a9a426f593ef22647dec1b350449c8cb9b371f5176b2822f2c5f50459fb79a583f83fe74bae52a682855045666f591cbcb318ea291ac8ca6153d9fc271c9f6e931a4128bbcbb588a79115a2c120bae4be09d2de61b15a82a5e5)))))
(br 119
(pk 9 34 0x4a4bc8875594d5b09d6b5ca7bf6141238b527f6df6b4cd72832aa5053c067b0e42f9a42399718d53e5fe56c8ecc519e4d22fc9cf3c221c9be4c023bd3d641becdbef33ee7a9388ccd06d1795aca3019ed271759c960e7cb183347af1c76683258defbda19d87acb5d2987cb0848da2f2630d035d639425c67e7688d3d7f1e4ab32469345d5eb3a0c96d1046644e7f0cde78cf69b941ed2b69e11d2846321a848dec6f2f6a2afec6569708baab3abdc60d019fc2bacbb47e0bee4e9424fbd13cb5cb187df2ded06da38ccc6c6f3ce85ad63579fa359b40625792ca8217a7d84b93fb7918dfa241d0e978c22f82f7f0245a95e4de7e610fbac2336b6ac2567b6f8a08da8966118a5f3869a3c46215cfc2f42423320ae84f9da24f189a82f61054feccf3f59c59796741c88318ca1c8b7cd2a636a79c0d66515c86de5c62b6f83e0bc670919eeac49f2271b6be70a9645f2ccacf615e14f83ef2f2dbe6d331be34fb191955ad20958f86ae3efb51f49d0662d0464c646d29fc5f47ea9b)
(pk 9 38 0x5706df3bf9b57f4a98ad171945f3d295699cc88183ea3eb9158936a5b4d7b9455e1b632acc9e589341f0da4ff6312a634bf18f2376016f2ae5eb36109eb9c89fc8e6f689b5e4f3cdd5e8d3f1b5915c97f80957ace294ddb693aa5643d819f1a8b2144a3717fc002b02ab7e715c656b0be3617d64420631b7806e3e28d9a8fe442bf962ca2de401031694659d2f5f8b4a3dd797762ed44c4e33f83ef2d7e2b98cf2c5707cfe63b4d480bfe7c8a9f28848b6d25eea8df91b90b201318caff7f22f65e42e8c432c2f2ecc596f3683fb630bc9fcbbb34bc0e7c596b5b62fb9436ffb04648462e3395fc3fac76a2f8af52c210bcbdf15d6b289e7c221c0a31eb4f2fec426547d72e50de453e2b4f230f485f475d87f4dfcea3368b26433ad0a4c403b3006fe2f13fec633befc32b9323f67e38cfd45ef03ebf5cbedef31b7805e7eb3edef4dc2f52ac4fe3483ebb75a5d27e10fedbc8ae5d37286cf3cbd87cba682d4f1fecc454456729a2a4ae882f477905508ffb6b9171114232d79214bbf668f58b31a36ec67c2317d1abf22dca7f55b7846db41)))))))
(br 151
(br 132
(pk 5 17 0x1be6a4f871a3f4ba7d158c85e2b83c16f21b729ce15)
(br 122
(br 176
(br 187
(pk 8 25 0x59851a3faa667b041546e7549e619c3bb1ceeea5067270b7a8e4416d87b879b44871aa94cd52ea62cbc6b7089dc77a38b4a3d7272a571898b9bb4b3b50709cf31d98599a9506d139c0b7bd468f1cf693fa4a5e970ef35aa417f692ec61187ced8492db613da89ec237c2c8df40b478db43dad986c350f92763689b57d23fab8d720f3d8ae9792c260611c77a3de441da91f2e63754cb15c967b719029dc1eb9ab)
(br 177
(pk 7 35 0x664b0c61a551c3d149a68a031dea1c1ee28ccca23716054c3ae43d7874adf3893d2c66238f08f0ddc4f3528c62d98c5f39b37e349b6fa08d59b65f11b2725026c8da49e3640a3ce6c9fe4734151a98760509a4173fb8a257bc6c9b8f0ec7a0fb45e77b24da58f70cf3e45b62fcb84a972d218f769c26d)
(br 197
(pk 8 26 0x4bae49b97f337b228deab844a0a5a58c8dc0a28e088c5ad894b31e90bd72ea88cb4a5c2f519fe54e73293fa8c54bbb9d78736ab3617ae8d06ee4ca470b06cde76392348e5f2052128f01acc77b02aacc68d41170e252051c8be738ed3dd2cb946825bb4b0f173d52b4a72bcc9623205db1722533d05c9e269383e036d8de230b0f47667e113643b088e9b0b12999b6cf09d8873a6c4faa40a4d879d59723c77bd72c65c8145fab0ec1e17ead270f48152eb95484cb42bb1991ea5c9624b1a1cb2e8eb31de4bc2cde32be976268d2ceb67af1e059180b8c6f5ce70988c94c892ee3e0627a5952834a92ce74b866db39a503e0b3bdac3)
(pk 8 32 0x1cbe634ae4ada796657239ce1add8cba215ddc8f086adcbc4f2d3d9b5b5549995b22a399f2a2c6ce6e739f419ac4f3dad9ae4dadb6791847c509184cdb56dae509ed23c54c9e131a38c788c672e972255587a0f4bbab8a1a7b84dbb0f8ab2319ad28dda90e5b750ddc3902905d721f4d9d915c05c6b3d8828221ebb4b92543eda0f1731a0f12a19028d90c6678fa5b0171acc6130f504482e1bae5d72255bae10305715239f5e7424f31b967e49b1345c8dd6d8546469edb6cf4b0cd0c0fd5bada34dc95b15487a3598c26c881d99c317f6aed21e78db3646a590c8147222946508922b9dba5))))
(br 164
(br 91
(pk 6 25 0x1b684b3e3d3673a5d52aa44a8375bcb793db6c1cc78191e55530e3ed99e7764bfb2f39e58a943e78fa8f0c47a7e13cb6d4d35)
(br 120
(pk 6 22 0x59b2aa5e4a9b3717585e0fbaa55a0da2e737d174f751f679ce0b9b1ceb39509aa5295e593c26738ae3e19b48359f53aa8cdb229b76b2444fdd)
(br 163
(pk 3 3 0x37c7946a5)
(pk 9 46 0x864371f4ab756b2fc8fd4da27aec940d7e3b365061ee2d50057414d08b82ec00a1ca0b8e3e401447d10e3febbb4dcaa921245d5014c599e4bb2905cc6a68a886caf31ca0d52489098b00c5623be007118766f2111df0331f26c033379ca803338f1095653411105c3a6c162b3fa0c840de5b6ea48a9af5d230ac8b8dbde938bb95ebbaf6455412f88b28c7d1fbe393cd1e1376863eca835492203b34a88eb6b59a807e58652798b4180faa34726d6d9ec05d0bb8a45bcbd917c1ca384f32882bde8368a9a6f89b5ae3ea1cc5a54d463f242f661bcb39e94645661386db28aa698b11d8c5f2cc5a648b5aa1c2a27b450606dd2191ad623a954388dba15e536babc88f2af668f852d6d2abb352286a0952a63099fd5262c913aeaad064223057d6cd911c8bef26a153794ddb30d1f13e951bbed139de5a8c1ca230c6d955af88cadb4a82a46bb4458f6eb461b19aed8c153648d47ce79746ff526e54e3e651bfd51cf2d8d1a21f3395bc95970ae94c21637dce00d662fb4477bea51288ee77b20bfce059ecaca3f4d46b283ef782f59c7bc8b34172ce22a3e4647ca91e0fb18d6efff2e19e69391e56da22229d1f79d1779c321f2a4eb309b086ce0b9fcf3953cdacda51f17d))))
(br 165
(pk 1 0 0xe5)
(br 170
(pk 8 31 0x43823c5cfe163b105f6c8bd1f0aa1f796518822fd5ba9cb12aa3e16f5cfe08ca55dbae66032052b894477d7967774ccb0c016c4a16822134ca77796519fc6eadc407ceebb71105be0312b6cff57d45e1ac57cf3220e74fdf29f28982f0994b9e51d346d89a59ca51f07cae13018945f0ae9672bef6947d0f8c86cf218ec3e5371cf40efb62ee311f2684a95c5fdf0da9a335f737b6dd4e50b7b027da7b2b0ebbfca250583e3e95f0e6fb3c9ff66e21bdef461b058be29c30f2acf6f38d0c53fa187cf63bd9a2bc7)
(pk 9 30 0x33484465d95d4a2d199fcf313d6662ce74abcb01efef47bb0d7cc46659b097bef2cc6fa15a952166927f38ec46f2ccab3e287df4a979bcee6283193e38b53d295ec63514c798718cfa778d63cf331bde4dd4a489ba57b3553d5998b09205e3295c4c631c257dc8b38c1f71e6c072719c78c73d1db7c2ae57be5c84958de3190292c4ca584a5e024a6333d87c4a07c8b89f50cde3716faec72979b56c2a1e3ab2f26c3cf312fcd29a0de5bc9dd66b15fa944b090548e1e07bae2d03ee6ac0f16a78cc4f6323c9e4759b3cdeeb588cc1ef612e9b5f707c24c6f6698d04d1722c5f0c329fd9e0f83f1c2c6789ed80aa18988f4d11ccc4511ad619b78556e43195c9f1fd4238988f892c53f323e6d3d2cd2f0e5bcd1c66232b94d68bcb10e72d8c4b518dfc49725cf463358c72b98de58cc06e2a9328d8a65a0c496764ef371e257517f8c49eac8643a5e2338dfc13ea8be150f83aa27c7370905786dfcf18c8edf7992f6f22ed)))))
(br 117
(br 119
(br 158
(pk 7 18 0x416574f46b31a7dc614cee434f2b9fe6d0b857278dcbfab14f09367727b0a7cd23ce320f86985d63c9d069f2331c312b3dc9a3274b8772ad6ea9f1f98e1f610bca49b087754628368c9c6a3f2fc696313e12c26714c47b5)
(br 164
(pk 7 25 0x4bccf85c7226ea135561a97c6b254648d2fbe43c71ec265627c68329fe776b881091a7efa99be3f95847d45fe4d085dcfbe530d453059923768666efb84f7d38a64969b15bc3806f20252be58e7558dd4273a49b45f0ce3b9456462103114723fa590fcb1ce8e3ff68bc27c3099b5ca2b76b18bf86e246f907dda6f8489e05f99f)
(pk 9 29 0x2fa342b25f92b633d456c7e9ef295197111813abcf9c02f3cd9dcdf0b026198d1c91ca0a8bd8f82c266f53282bcee5239ec4123b2228d1348d4892efe0f8f6469fd2af3d8f89fd3236d2b928448fc6712b47b4588b55f513f7c71f567c8d4fd0e238ae15dd525fa2e9a7a870af06349dcec9ec6a29346ac1fdf93dce0b1b21fbb8997e14c5e9e0b0191888bebcee29525f975e752fce74f1f67caddc8fb066d362c723a52cdff2cee4f91b1c470bcf31c192979d3c8b0aef60b6315b7d3a46a474182c72037198c4f324b4aa109fbe03712495eee7f378ee9ec7239099388c80ce73b8ebdf9e742489bcf7c62bcae3f7487b754cbaf22ceba34de4df8e126f9dde58e94f7542eb5af39bc268e4622f116df71b187e73baaab118a5ef713b27b05cfcdc308fec9c6641f6d06212f2bbd82d0f7dce15d3de59bef2461575af395606228e5c44f13c32f603df7d0ce0599018e4df217d70e2fb1ca4327505c97b2dd02e543d7292c7295f3c0300a78cbe837d2f3dce5f0ce387e3b6d1b7b45e37c047e8d864bcac4b7b3b416774687d43cfe1)))
(br 120
(pk 0 0 0x0)
(br 95
(br 179
(br 176
(pk 7 20 0x38da331425814c3902b3cae4df54dff222cc937b51b672ca058aecf09baa97318fde5dc2bf52f712ad210f2e0b149ed26bc0b2f8bccb25ce5693da4b8c62f26f0aed131537418e47d3f56f3c33a9098dfb5009498caccfe237984ccdf9b1fe441a817efbdd0673aad52636d43e71aadb58d)
(br 190
(pk 6 27 0x54a351a62a8fa4ad20fef9bdc5bb234edc43349534f4269b011b54f19d344b770bcf28dab0a71a254f41f55f1936e37b0a5365738ceb4d2050bc1f7f09fb50b1a266563f)
(pk 9 33 0xb4bc0cc053603970171da7b9029972761af45cde4be8f8563b12a32a6659916f93891a1c06c3c63644de4af3f1cf9e4a86664fe031d82d859edbea3e87bed4af3784d567fded371a087130f7bf4f53710053e3e1340541b3439dc7df66c73e8ac7dd64d9ce137553c9ba6f6c65a909e48b8f83f764d812f76d34d93cccbf4226eadb6eb59da2a9198fd060297a6f5b237c89e3e8737ebb6539cfeeb516c81485e4040c01af2790b22cf0e66d1aee01843cdaa484a68d56de75da587e4dbe93d63ebb011d7b5c8b467739cc873be8729ef245fce332c7eec84a4bb01922c88e5e7210a4ce54eb0cefc96979bc843240be76117cfb4d066438ec401485a2530f712ddc2602a9190c92eed014a9205f383d33756fa57e8cf3c19b4fa9372a5d8195f7c8889e037a427b8fab6c525a871a4622beac1f37dce011336b52c8956924b1a4e754a7a1337cd8058a57d34d4da64f5350804e7952227395602a9ab4c525f5b3e3e4232f9cadaa53cab7d06f29df4bf460825be432a6462f11ad3df0a4cbb8279fa9a21cd90f71584d779e4bdce2eeacc559d43902a6e1339ebcfa19be3e0209e8c060cc175ee2332a6697f7791008ce6c95205679c90ba5872eea92acc4ae2f)))
(pk 8 30 0x17c1fe522d170f47e97750f6da97d854d33c4ca64ff52455b3195a4ee346bb536af645b4d2a326133298093802b8745faaecde7b3e8a472631fa5c71f2ac666a290a40482efa629b505dfcfb08be6f149ecfa0b419fef70f736b5219ca99f4d1b5eac63f2b36a7df39d4ae1d5c7cf6782edd017114d08a5cff5eda871fea134ff6e87aa3e78faad85a25264af0af3fb400dee7d5b28af398c7253214b8fd8576961986563e3b3fd790b3c0480f8c27fa9917d9f1a7555e6f76b8ca1154bde78fa352a0317cfe024a643270efc7361e7e32a734cb4471fab24472831c7c93c66288a353d213419224fbb053d52722ce0bb450688a8fa6ddd67679d467ca610b15a0300ca8bf911e71156732af09e67093de6d172592f7380c91678a629011f8533e3be125805ce2b95edef9b56d))
(pk 0 0 0x0))))
(br 112
(br 197
(br 158
(pk 9 36 0xd5c7d4dc2bf213bc33cc574a87aa6b9378cc255c35c986bc87014a37aeb321df9099cd1cbd752e9e3eadb9352a293ea6de590a0c76970db7bf47a9e84cc54db874b9fc36253b251ae54d754c2526454185940debc32aa21e19f309e3f9eb595ee315a6b928cc1741f506b0c72adb9345721d9afde5a5484c177ae80bba95a79f1475970177ae2a9e96da2e1eb871056b7159fe7185c5f367a9af389b3261ab536197257147d5e5dd92a3292f2d3eb5b8a60579a7de5d9ed48691088f9ad63621b9dd2cc2cfcfc60f8d24fe7b790ebc51f533d73249113ecff3dd0cabf349be290bcb938f371e12e46699875ecf156a3ea28eb648bcb212bdd774873e49dac110df6629726987359ebb24456b752ee2d1f09a2afcc5722c669f0a41f558e53e16e1c4127a08afcdae78552edb79642b5b7547d72ea5f2cc55e5)
(br 119
(pk 8 23 0x19d487e732199de7cf2432a60b93cdaee816620a80c2eae4527f25f3e564bc623521e3034cca7ce3314a92a85e5e5b6a82e9ee2aa48a45f70eea2a15d1f201582e01a793fcb859e3a656974da355e3c80e7c9f324f95c0be989f5ee58627ed567216e9c95b4ab3d368d00e7cef064f8161b46a8f90b69babba44921b0160599c2b92b82f499b308cd369bcf93e2689f331a71a7d87ce2f9ce4dace533d22f9229b9ce8316ed4390302c9790c2f095f727f17c366d341ed4338d019a83495c650673a7d9864645f5b71a7b8444b0cfd72b746b41aacde8d10bf8be1b2e432a643e667cf80bc72659ea7b52353e0f4049e42e339cf4a0de5c39b21a8f9e5f19ce2d0174bc645f7579037d)
(br 135
(pk 0 0 0x0)
(br 191
(pk 6 24 0x9fda93d72e3168fb1a2ac2c6b1dad2256d3719b33e8db3357bcdaa99b5bf21f338f8867d012c0adb05a344171a2e05b8ff99c7e7c22bad6a3e0f75)
(br 109
(pk 7 23 0x92354f8a7b511b0c7251e16695e399b36bcbe69744fc341ad6dd72f9dd5373eda8ae7f51f41179cf32cc96192bd4532b4baaf58f85757ee9667259a2cbf26e4dc8668df9a6de7750332334d4dae146bc8e4f32bbaa7856298e4d5b5488e39f27e1b752eba89ff34335cf0cd721b116a34180c9e2b45559e200a48b945671f0f)
(br 65
(pk 3 2 0x572ab99f)
(br 89
(pk 8 29 0xdc333b52cd5b28e497e6484a35780c53b515d3ddc3a4edad695078439f411417149f45738f861cb340514b9353dc5614c34154db5b1f0e67d05d3dc520d87c33251b87c226f5f9a0cc6c0619e1cf1f0cca8662e90f50c0a65276af2d2acd57cd9242c5b30de5d7dc90c14cfa6dd5715814ca088676af2e349ba3e43335256655aee3528cb91b1997f36644fd99f76af5d06cf9d981bcbe99d34fbcb1d90b0a08b6dc383fce3e8573f9e27e5572adf290c8605e0b014053d2cd875b39c574ddcb84353d29b8b406a28e3e568aa9e7e71f73cc2a3147e53642f2d3c32cd56dcbba83)
(br 71
(pk 6 17 0xdb4f9952a7f7193dc4133f8e4e7a42682fc26f797960601bd20bf6a12c5c76cf09b0c9f4345ca2a6ecf0f24fb4cc209b0d1771a0d6b38fd6cfae521)
(br 47
(pk 7 23 0xe4d05a9f42e771c8c7c05722930e8e19a351853e5b5146861b67aada35f92f1ee75d60502e3e3eab0d94695f5c4120d8a6a18fa54e77d1465260bd9f98317cce3efa74c017b32b41a545690ce462bf350afd700f756b75715ebada7110ca8d57b6ae3f2e89f27e18173aef5de5afc62f2b5bab3debae52b8eef5eb60f)
(br 53
(pk 7 30 0x51b461a7c81a0b6974a294c3dc0425e335534032d18afc9bed321f374cb34dd7e85c52316d366a5d796b390dee444ae0d51b0cb3daabd06b94115ad9e645b405754fba6fa599475b6ebd74f39536b47c9fe283cc17)
(br 75
(pk 6 21 0xdd0e3af4f85a1616c6b6a7a6198776cc399745feebc908c5ebae766805f0a343d49d7297f34d91ac32433e32be5e79ed5e5e59081a0cf35190d7fd41be514635cf)
(pk 9 29 0x184938db6d5e0243d15c02ee30d5a38895bf5c5739c861ac39845b2ef999eaf28f93486c3044614decc721eee9c7c50e566c1707a8f892f26f15ecc44472cff315ca11726a4a7dba60be1715721b07a8f9584f9c90f351be6645b305c1ef2d5b71f750d90e40c0619f5ba43bf3cef7210e4c46771b8a2abca342689e578bc8725e614955ba55cfad6431b2adbc9336f20e619f5e71ae3b330a8c25daf46c315c927275dc5cd38bd4c9850c3dcd056d86d37ca188a52e80e182dc39a11104571c83debadd1f7c9924bca8dd4e30f44145dba4bbc507bae10cb8fad6006a6334db6f8d063970e8b83d6b6d3302eec448747dca28cdd4f994baf26f38f86cac39309aa1e780de10e40fcdebaa3f5b7970146167a6c572e4fa0f4dd6cc3c6519becd9a55cba05ee9573e43835ac57c35aca321e107b740c0371f308d99fcaeafe1c1786148ca72f2e1c416dbd74c86af4b8aadbab3d6b09a518fadd019460c7cccc0b28c737e1a8122d75715ebab590debbc9e6e2bd742e82e5ae02b872cea300b904c86582ef2ecc339e61c190cfaf2c85e4069752e71f41d1f082e7390c38223e9cfcbb5))))))))))))
(br 177
(pk 8 34 0x6f14fbd72534bdd5326514d3c337dc32fe7be7a0f8a626831d894f78ae2daf0f393988953de4d14c27a9b34c896fc4f7bd970dba210598df99971588ed722507e193637998f4f5c9a0cdbefca6b2cb3af24f047223aea97fd77e5867c8dec7cf38bd42c4a4695f741186978b5c51546f7928d1e2d2cefc372844a0bd56ec6857d9c346b6e49b44bd5e0da784def37bcb79128aa8313e4a22335ad9edbb32844067f15a48b8946dd0f013fdf5f0c366d32dbc2712f927644da0de6de707b3cb497c9b5984c76ab0cebd251a191a8aeab61f24d96c321866bc8152e2bed21ba5cdf1e132b4190d252e1b15c1f0f5914dabee4505db9f)
(br 182
(pk 8 22 0x3a5ca1b45c638dbab3cae22c1656976dabd722f2bf2247816ab1bfcd249117bc8577640a6d80f889395fa8a791102d34979b02f6b0c2bbaa4b3d064f4dae5b6c89cb878706d669ee45b8a8223b158bc5f5ebb1bf6a132b73629dc80d913de84034dc97914d1f278602f6a2bdb31ed649c1bdaf507e8d86eeef7269d304452af6da193c062bc264457c39902f9485e8ba7a6fc2a6aad36928349d72598eebdcaea2b2050f1571eda05f7289a6ee5273cca852658d65615992050dae714b464f0bc560b67bb805bcda8db22af9f)
(br 183
(pk 6 24 0x5783e64ddf3a34fd06f3472dbc20dc921a45b27cc7c51eb405362a05f84aae4d31d24368d4d94faa67f2aec059161346ba895e7208990f98f0d5edb4db96cde48156b)
(br 207
(pk 5 20 0x2b8fb38d9e71579559166f098e4cb959eb9059b51a9b4f45f15d91)
(br 187
(pk 9 32 0x27b6b1efa29c00a431b6e90295fe60b3002ffc8776e2b6c932e334f7599ad01a3f0c6b0dccd4b87c7642209b51b4f5e40dc3250535a437535561bbf862080c6242dd1781f0f76d7206c955e0f8aaea1b93d3d6e8587486e185d755c9c7db672d69558553d0c71c72c2cd0f57e5214f0e65062d29253479b5e98d61b6d06eade23df79447ed4be1286e29916f23b4ba5e3964a6d4843e64da86e491e5704582d3debc4a65bc90c30da2e2088d8bc535679d18af532ac3779c92179129a853324b657497522c55b48673440b060c8dee83216de1959b74e99e88be523cbeb99388f17e78c78f28c55799bc31da853e48769493cb0bd25b50597787a15af5cb87611333cb30b19fe6e51d8820197ce535ad2de14a7845f9b2cb3771e73e3cf372db2e43987248fea1c8a708163640a478cb875f3e6d)
(pk 8 27 0x47f15697ae8b9d21ea7a4582de6e517cde1367813c775117eac72b9d20828feac75a44a4bc0902fc709b8a82e40a2f88162e05f2865dc6c53841bc8ae42bb6a3b79d9e2f837ea6f7164e6d76c3baf0cb9591104472bb6d8d65d01ed59a6d4817ce83097178079ae96440315fcb04d50882feaa4a0ebc15c8b06ccbce1520503149a974f3194bb2e0d82c66eab95249e05bc700c82219da8d82ff2cde924bd7b94a919c8a0efb826e7e17961ba490866553dc2ead2490dbd945c2b8e036692240a15fcc327749e20db780b325219254cdb6f780c8517796e579ed5e705f9e831ad4799c8d6e181363c7b69678d10cab3b0dbd7368becf00b21ccf944f716eb7dc1c86c3d33679b5cafd18b69c293927b15cb6a0cdb44ab34ba1abe4b6d068d9f)))))))
(br 102
(br 182
(pk 8 30 0x29122571a5370bd2ebfe19026629f15d9e8ef2c1f63ace429b76427f517922040679ea852370cb795e0b752783e6f244066a836893f56558fcc68368b3cdaf2c37e0af369f3480463c2bdd98e53057f2e6d566f7561279b4848f4d00c8f9b6d972daaf5df13cba921b9456b9239573e3f11e26e1ebdd4da61f795e064df1638af6c808e5c436c77536c9c9f22c5e0f0089f5b6e70af5f8671e188ac24de7ba9b69a63e0aa90e5ce3f18b440229f65)
(br 185
(pk 7 25 0x2921a6ccdc41f26e7d8457c614f960671a4dc784f8c7ee263ab2d61e66c27ea87114963b3e83db66309aa5366a011322570cc653622b884ce3f7615d1b0932821cdefb44564b7556265bcb31a49083eab7bc1fc74d21b9c2f10e6cc668c9cc603e3330cece3589b93d58d42af213ccc69c62679f2cca4b9c6644528e1243179f47e0f23c044011c38eea0b)
(pk 9 34 0xae57e17130f9651f291f4672225a5cbe19dd91ee704e9a653cf3cb4b23093686fe44526723cdb1c02237c62d1c726991aa7c35f3b34246f2b9673750e48b452e662d39cfa8312f4d12fbf5e48b08b52e9ce9f46b4552ca4240cabe240a79a58ab7df2c25e6eac520112115c027390bae00881700ce732330a1e6cae73afc6688908044af32621992788a0d7e9b6f8bf671e149ad59cca12d150e4b39d2ee2f2eee195e0b6780865d79f6882def4192f7c067d5da12e319cdf2face53009a31dba82c068f169987f767d126bceb18a986ed141b465717c29d7cdcc70de4843f55bc9f41e2a86ee5318bf7e431fb79bef23592c9e535d80d7e0f3e98c847e5239ca60b130675fe586752048d799957e64b796136d909f5d50dcc66f874d04d256b1ad56b96d83dc6f242030dc4172aa4de3f17d3ef2d9415c31530c4a473c2421c6e42744e9d5852df0cadc190f945f29a022639df5ba0fc72d215cfce70e72b8533e40a0d33239c089357690e40c9ff78761e1c8dc396f01f5e40a322e81fad333e95e4bf2c536bd940ceacfbbe657fc9613421947e3e123c0448f6d2b)))
(br 203
(pk 0 0 0x0)
(br 177
(br 92
(pk 8 35 0x635fc27229fbb6e8dfef5ac3366479b149fc778c7248f0099af1aaadb65f97e93097bc529e21995ac931edb7fdce424e7eb26dc6a5a214e78f3df08e29f9dfc3a68834f5fb4508be427a89e7e6457784022427c836c22b6da9bda13f2f21ca66f97e612ae499b34b93fe6435fa7d790c876695cf037c2ab5a56b4b9bd9e57834b8a21d6779d7bdf84d63cbb196475a57a1a7f443679cafb30a53c1f8e435fcd81bc27e0fe5ecf56d2a8feb1bd84b3e45098fe461b37399e5f11edf01c2ea9bd363bc5f6790ad673bcd2fda6603e19af7fccd25622f92d9eea7f5486cc6c7099bc6242bf7976aaf343f13cb39990d069ecdb6c856bb328dd45f12f0987cbfe3181bb55240be589f4f6d)
(pk 8 29 0x3346895f36ff95f09334b46f4681335ce3db1bcf9ba646a6c1f3f84d3cafc20f0a66a2d4786239480456657cf83d8d80ab6f3a0c1e47318877551aa3e4b5ca6f3566011ed7512612039af23539c5abb50e32c455b4a92c74fcfce2958f90c300883d66ddc70b4bbea91c136557ba69f61c88caed3b263755662b25bab22293da7cbe6d21acc36ab2ce120f1ec8eca35345d4c834a7baad18d0d28646acca6ec315948e42bb66a123559810364ff315520523a6de52a5a217573999097b22b46b1d561b05b6615c26183cda07e1f2c13ebff715a62b22424c8a7cd9bd663521791e787e59d5e9896325268fddaea3dbbbf1c32660953f0c9fdf12cc94852f2e9bf966711b796922f9fc7eedab3693ee23384864de0dce0118f))
(pk 7 25 0x127f2f7c8e431eab154a3058d40220a71c7f910640f53789f84f2cd215f69373e016d036f97375faced155b1bb5a31a85e329f75008ed4ab15dc7c84bdad482abfcd00584a4f6470088d53e2bacdda6d6d6ecc7191a5b5652ec39654937a6c529bafde5555a20116d5d53e6d217692d66e7))))))))
(br 126
(br 135
(pk 8 32 0x4e0f505d4b22b0bd667d6f8a53ec2af27a6e7f679ce3f0131b74a315c3256c65ad5798adf4f9227d8651807524929ae466cc03548139c2bf16786f0cac7c0c914fb6e1b7cdfcf27d8ef38af5bf300cad996b45f6da1219536632e29e46bcc84fe6f298ad3fff377ec438246255c4f60f86e55c9462b00cae4b599f79e3f3fabdbfe5801d0634c69f3eb88ae4f7db3d1c8d09cfa9f5798c049e3f39ca315d8e72329e7f2dc5a31a9f46457578adbecf4ff584637c3796c13a45f0ce16d8fc87d42f759ed3e54acbec56cf6f91c2a393327d721b61328fdd443ab49c4e21cf6f2c849e332c9ce178aedf159fcecf2ce3411fb7df6afed)
(br 122
(pk 7 40 0x1095a4691db468309a2b2f3fb8f8b0574c52df862b85e079188a357d9678429212973e2b27fb45a0ae84a7e1bed8ee315b7ce3f360b9c59a5ca96b645221c879f18488de583d2e8b61b08d52a22b23767138cdd2952c8a8cf2f7425896a50bdd45a49d62ea2da909c34aad67f7db0f9d7e4d9a9ce2790dcead9fd7e534a95c2be451f3d566309c3659)
(br 115
(br 179
(br 152
(pk 8 25 0xf054925f49d1720bf9d45b03ee547d2a748565681fc564432f9c59c8a2edb059e76d63bede47b15528a5f304ad5ddacc8ba62315affaf7714a2994c7c119bfcebb17c7a31e0d914892717fd9053364685ac684964522bb08672217806bc55c6a5e215c2d8d718be0110f28b95f383ddf15f9857067d754a5adec17e7613a466bb4988a6de72b72f6505bcd4392c5663346ed568aaa6ee986408adf9f89e771617dd285a026f2b784693dabcc62f15376db5eef31c92fd117cccab235ec5be41999717fc2a4b16b221ca137b0abd438bef3293ce2980cdabd858a4bc72f32b9e55e5301147)
(pk 8 26 0xcb8866da07c0f81eda2a9f03fe628b7e7c6a3e06487cf36f345d72db329cfbe29a6ca91c9b48bf37fdb69755b09b11059195e3fb68866c051a4b3897c16ffb7ce3e5113895500dd8022cac7a53c8aee37962d38f8aed82a1c72799a92ad37ae8e32ba994a8d4db144246be6bb6b51760d6d2a39f090ac7db7be9b46a0dd54f76b5ecb89b58ee350e4fd2918dff34da5472c888c7e29bf0793e26ad79e0e7046067fcd7e7f3071cdb9eaf0e5ad1e99e9f17f8c9f51465c572bed6b2c9588882b511fb61651fa348dcf4f8cc739f1f024bf45d53eca4f66f9220b2b99e25fdf90165732b3e8b61f682e3925f9cc7cc14bb34b1885360273b3ccf2bf12223533cda574692e8f8044198412adac7c7b99a547))
(pk 8 30 0x5acbb04edfba5df19b49b848573747ead7e7138da724b24ff615ed82715494ff08dbdda3abba931a0550b6ce7164cc13bda5d148fcfe135da5f1763b6db9348f1a83558a55e42375643e922b1fbb4fea36387826d1db7c671bab1a2f89c5716508ace37f45c7eeddf235f6719b4330f9fcbe2b1bf7cf6a1f09c6022239667c16a579862cbe5716a874d90b455b3157665790aa394bbab58575319c39e94529b7f297cc9107916975a311a12bfcf08c2731f741de463371a94bf91))
(br 99
(pk 9 36 0x38c74847eb84ef2282b07cd7674d1609db7ce9775105cadec85989c6a661987c568359d7211acf36717743d54a5fce92e9b5aeb3dbc9e72ba1a0c564b4215d3ce7085ba47110de79f750bf833b59b4f6738ac968354b22bbc10211791a6fceca4d93e121fc8d826d22cc6e356c209012b925acd2793423514291bc3fd4e9c6823518272b25fc69b3f93ccae4df640981ef9eec4671f5ca4c9c1f20ca3008ac7c2738f98decb792c32f56123dc69450dafe4f1986e8d20bf51581ac9ebd28fee31d254eb4a509c3491a8c13f5a3463e5149e09d9413d9f9809eed9127bad46fb3f882b901f140222eecc46749454a80d6423eae4d374417f346d8f89b22ce73d8a7ce196696361190c1b138e5d45533419fd7211a7ac4e3bb22dba14a8ce3848ac060110f3ce0aad98de82e33ace533c7ce3ec24f79387a6d3a472467b42419f9cff76378466fdd1389ee47ec879ecc8c27ab2c7fcc56a50df294a45)
(pk 8 36 0x750fb063b55a6d7edb22c7ec2421787e13617f1cf11c646e72968b62aa65198561886478252ef9be57e608c729e11edaedbe7b0590bcd8e35198aa8ad09b32cf74b351a544510c5fe10586573eb88b1fe27df31f55220aeaaf7114f6f3651f67f84371f7d29a5ef23f7b27b257753fc18c3bab1f3ea0d2c3321cf9f4cbe7073b4dc457b58a69b37dd477e7bb176969b6dfd866f3c8d28fa2b9363305a2edb210ad4f195569055ac658316ef94b9171adb0443660d4574aa326dc40b739ede5760f5994633bf4aa3e783e1b2c80c27)))))
(br 166
(br 132
(pk 7 36 0x9316407c3d10a81e478325bcceb2a6f9c8b5ff018b256c3f05661aef52cddf9c55f99a20352435936acc590ffb1f7e647a50b41efbda611c3ddde2a9d93a41f13365d66d5a53e17c829e3e5ae7fbcd56bde952d77653935f8b506279d84e0359aacd4a537565c409ea45447748d2b382b8249ddbcd6664fb7768cfa1b)
(br 152
(br 135
(pk 6 15 0x307c39b3d94436e36d88760a3dc1a94bb5483e8bb8d4bb51b5233068202a59791e93a58caa5d1)
(br 185
(pk 5 18 0xcc8cd0507a19dccae36d41b6619a0b8665c0637d8f9c7d1725a945f)
(br 86
(pk 8 28 0x493045527446d6473ce1e65869792f056191d2a88bfea1eb623799e7a5058a54dc36f8fd82bb3a4daf2b48b2936b6d947ec0f2cbec5f6d5b7c6017923b8a8c608abcde446e35282f1c01bb25aad25ff63ee909b9934bad18d4fa1645a63bdc9aac59978b3c57b222b74ea845acbca484d1bf7decdfdd5587845b91e771acbfe51bd95cf111103f75ff5c855a326974c565136db22d732633d282cee2c81bcccacd41)
(pk 9 26 0xeaa6d1dd311bc92f338600fd17b55ba62d014760bccfb0d38c16fb3cc94bf39e708e32f9e5e2d3a7441a07a598cf2337b11aff1641586024bfce6fa1969d2db026ad9d2723f52bcbd8aa9164b3207fb21c9be64768ba4aac5f11bc916157ff741c8106b4466656ecba12c1fd51552e9d372389cb46126e92c767702ee423c9b68933911846b2e2777d872da657e8e5aee3ed9a5ee8a3524bd87bbce1dc033923969d7064e65e1ee7d1a811edcb5295666c21c8725b2659957d3319cb613b918f62d396f3091ec93e9e8c31668e4b3b89201bca3df9d3f3926123506826d05529cb58962eec30c77dd21c52835a359a6fe4d1776e8f66649849e40fb3529dc8c3aedff4c6a693c81767ecc78d16da6c63513de6623917df7bc674dd76a956ce4fbe3934bad1806fa84ba63511acf6a03fce5992e1965a22c86924c99de3cddd1066031e867779aaecc867bb588a435ad4a85c3441320cd1ea532d59a85f434ba49976a1986db3c79545999be8ab8f2ed66f6596d6138e21b8a6eeb21884c3147ef8a55a397946770cf1c7d7da54c6c7231e463d13dad288a8726f0986e323947b53cb4694865a08fce1b1f41))))
(br 122
(br 120
(pk 8 27 0xdf5d9df3d7253368e4b2e32d63152d4a10eb4ed53e9b0bef66aa79d955a95670b45f3d96b16cbdd3d10a8c152fca0c9ba6d2f17c9766279fada778f0ed2e1dd29edc50398f9b51f17c8fe2a94fdb5b04c51348f0df9fb5e38602cbe8f0f91ee2771c965464784a4f354134e40647dee2d7779fa9f6fb8c76977fd76c1316193fecb74978b5649fea1e25d4ab5c33be3859ceed15fa0e18be598f1b)
(br 169
(pk 8 25 0xb3297192fd186831adad714b921c873652ac67c9f2f85b0449ee9bb58f3862916a7b86eadec9a21a0f82c87d5772025c5149a2661b10d3fa28e0b41b04a3d48654e8907366899a05094c500939c20eed125e5ae2a7aadad13c8fe66f26e9619449792717dc5238a3d50d51f3eb049396a6d02a585f25e4b5c88f9e995832e85247f3927b15d9e6da5ce059f24fd351f3cf0e79664b17c16776112f3c0b2d7551f12d1e81427e3dd30d967aa0f7555dce8c025b5a2e9e7999c789605c63764a56f44447e30e66cb2a3edb87b5)
(br 101
(pk 7 20 0xbb0a43c29e331c3f9e6fb476921a993fc393e720b11faad6da61b319f46f0e4a2ad231f719c90e6918ae4da663e9b6b5f50625e73a30f4d6c9463950e46683713da6e7c2d88c32590da29b05a0c7295473bc785f2ecdfd434864759)
(pk 9 28 0xf646fa5ae52e9a30a5de3c1e5cb6aef3c5c87d6cc19522e7ca6b5b0f18e4bbceca9582bb54a4bde27928250311c073e65094d129c10ec1fc40fbb37f9c03c4bbf3fa30521e16928982a21d52833298a777fd826f16f4c11f8e3c5f28b6c2a45bdfb52b697a6ed65ca7c6623ab09b8f0f284453134c54abfe3b60a7ba95ee18871f47c23bcb1e59a557a207f1867b21e10be4771393788c0f6d6b5f4096fba2f2f2c4671f1a4ee74f463ec1c3059a37b1f76ad68be3612c1387a32983e953bb45b55903488e393bbd2df53c392ffcfc4390f0667336b389e468313f46ab37c33467cee72dc383ec65c96b1a24aa932bde9511aada331576c1df86c25907bd9ea13f72459bd3693b6e0c268a56b74cf6d11dc1f689f4e3e237fd821e796963ed1f0f2fcf0cc6292cae54d028daf508f0d522fb8d369b88d3e6fcbd3d5d9d5b7ce0b2cb08b281434864f1f4cc46a955a486d3d3db87078fadadac0d6d3b83ebb0bfa312e5e43c259c7))))
(br 177
(br 101
(pk 8 28 0x650288163d47d2730f57167bd94a8ef8e71ad98e1aad949a57e48a5462323bbc91c79d72598a25799e79e01a05609beca67dd936030d28c31766523796dd01b0a7c76519c73c5f75205978653e11bcb15af7c7bedb7b533c86dac7ba90284652439b08caac2db6f0a5b536a296ea5e6f0d8bee2809653f1ef33336aea9f2c9028a49f0cf6a97b45826571258b7c887365db52222ead14a92ca38f2c9aa62b0576652054723cef09)
(br 96
(pk 8 27 0xb2af0684bccf5e7dcbc1e84a173aef2c0d8196ad21bd7bc8cefcf2262786c32a52057df55efc1423cbd8a838601a8c3b6ae940652f5cf87bd4572259f41b741e03750d964fb40a5f0d233771029452e9f298fddaa50f90c40b5655cfa6e7fc1b2fe9b6c534824f1f4f75a5c9a975d33b8665ad3fec7db95486ca5322a886fa5f28c479917cc6bb036eb6c434f9f1f9484393710dad74a325f86ba9028df8e06c9c190dfb0f30d537bd3e51297c92f3b19bb63c036df9667946593b63e13b5)
(pk 9 31 0x3bb1c0cf95f91c9b01e8c77a1d56957960f0ca97ce7d38bb536a6a3b8f609e4ef0986a925e2916a051bf0d47de58eff8d45a0f60a12dab6c9f9e2948f0c365906b8ae6ec27a5f0cf2fedd34f91dba518ca120f67c98a50d8cbcaed8f0de5b74a267cf83ca36160b6c774f218becf61078cc985ab284811569513cb5e63dff6080b922654241f1927c79221699aebfef26517dad60baf6a2b4c5499463b548011be6e1c7d291fba47b8bab058e320f98a51b5a93b695b13c46a971297ed2aff8cb0618085f6513d52652051b08d4ada01f4c759735b6f92c65a986c71908e3eac40bba49c24daa8fcc49b8a540632b928d6b75a5bb0a6e22fbcb1b66c5698a063b54b04cabb03e4c81565b67921c9a6c04c6951928dc50dba902a3c1ec12cba62d470651cfb197927a8718aa4c5425ff5d8ad1a40324dc572447ec669537e6427a679478647a8cab2050f0676ab263bf17f562050f965ff6793c67c32ccdb6c697783)))
(br 117
(pk 9 33 0x2e58e7d88b4f01aacc525fe597e8898b6b52a65371a8cc8323244ca937fd764bcd1fb36b06ff85f0324facbfce264dabe8fbd175fccee79bed1e9bbcb119dc6a3da44d27dfb236bf63eefc05764dc5dd48159f2f018ccfa774712610e9eaaabefb51a91fe59dc7d029b88c6f5fe19a8ad21460e6d25729eb19f6392ecca2e527964701191abd979cc614bb91f9e934b8663ee83987844ff985f378eda37552758bceea8e4992c7203796235d9bd177ded52ac0a9733f6ca3f6b0dae48f5ad47f6a8f14a3ace23d4a2223c95efcf7964f919f6ee4fe8ceef1d94567796bf11d589f0923d8b4913c398f7d0da5427f99268e02d13bc188e1da4c4b9f7601796bf3b9ef290308e9fcf47b6de59b59b01a583b3ee780c5fea24ca59eb17963532d84de1b494f4ca134253e692ac9789a6cfc27a5f1e2332a0c8f34d7c31a3b50e3f0ca36ecbc52228820b3db6d84cef904547d1e0252ab5897b519424c69386ccfb9639e741a050f85af7d5e135592d273b2748be9e9dcde6d0585a69335d47af76b405e6b9d12052486dec93704e5e9e4594423abf44d4d128cf8c8671c3f9b6dc30649e6d17f453ef60d7abece922d269e9b51e6f79809dd7240a1f3ce10d)
(pk 8 31 0x1e736cb224ed5028be20577102fdb7cfb297936a626d232388152f4b3cfa23967846dfc22059f06ccd0c591658452079d3ad9de6c06515a430e01a2e182d844add27ef90c1e631aaacb2e9a54ebb75ec98525565949c1f05a54cb1ce455a5486efbe55dcbcb1e0c830ee09a65e598c6a09b7e49c22fc3df21ac852dea67dbb24621c40a961bd6744c76d0b9df754ab3094b8964e432b93b419d923369b23f7688725b467c278b35b45d815f6f28229717d3e3b51f0d82c869fcf7106ba8c78e463492da3b57591e3c0049ca7b6af306bcb05ff2371114ec94643cf0ea91aa5bacf5daad82f3bf2e90cc88705f232903272469f6d5d686f31e00f17f7d3dff608ca5e0d5ac8c35cf75aed4cdae391da326639b5ed09))))))
(br 176
(br 132
(pk 5 16 0xbce48946710d799fab11adbe136e944137ec565993)
(br 101
(br 110
(pk 6 30 0xaababec26bd71db6c8b3b4663bdf42d86dc65fe67b642b0f4301f19f50b1acb275c899e87b557aac73ab7366d41afe06914cf36f8cffc4ee11818fd09)
(br 120
(pk 6 16 0x19e67cdb05b528dc4b4a23697db6cee0bcfa0977dac88575e5926d9fc638e1928efd4773233)
(br 135
(pk 5 13 0x4724579b1fb0f9b893d828315d76c24b1fe7abdda0d)
(pk 9 32 0xac57714e74bcf6f3a5446156575b799452f1d84c7234aedb67b169ce011c2630cf227f1ffc9655edaa6dda5485a5fd5e5a2133ba0d2a246ada315c1e7b28a6ca934618d74359b09b8cae77330cfb42d738e739035725176a6c5f079be663b228d1d4a58eefb11dcfe611c4c2bf7a7a2f8828ff36234f0ef9e12a38b5da229cf827da08718af413f91bc80f100b04c8fcdaa4991c2f2b957aac7e73819366d47ddf418b5ba5189bc3079ec86576164506fbad9d6549be3a080a7aef90e6c5f719f4cdecbed562d41e785732e271b95f6950e455413f7dad38fd06b60e6b695830545f4ded3516c16cdc0cabe33463177865cfb205991bc063b578df846591ea460aa58471a95da21491ddd5e612d30b7c2cf69781146504cc46e7047913146b754b27b28abd5692da8c4adb23413bb8c779b0d046030c1ec22292dc65937f3ce7f22ad27cf06ba80492466b6d49bb924b18be6789847e4e77f00d367e05941cfed18a471cb9ee1c411ad24fe0f393b8eea09485b8423ab13cef0faa0e7b8d44eac619ac86611e7ae45a633bfd9ec97a54137702198189fb4c9643738fcfbed36a655e0d2b8f))))
(br 112
(pk 0 0 0x0)
(br 91
(br 135
(pk 5 21 0xfe18b1c837ee4f3741729ec561b6daa5847667f183cb20357b6abb)
(br 107
(pk 5 22 0x38df6ee7b86645445f07c7e71e157bcb6b1e2291d115d9fd412c946ed)
(pk 9 36 0x28280aa5df008bcbede7615783e0b17d91529dc551acc692939445fe364572af3a5f60116105baaf363e3f3fbb41419b77758ef567b8f769411f87dec956fe6f9dfc88a1279ba53d80056056df191fe72e546ffe78a205c14173cd83ec2af860b644fe3f7d8beed1b009da97c795852d15ca875a41f3184c7e251c804acfef2979460b0089f5daf39ed22098feec4dbb8e5cf219c65f93943c113a4ed0b1ce26f3e1ef8fa374a3bbf8777d47959c60b0f388df02775073c1ef3922570abdfa568b8ae51f82c8737761ddce0600efb8eda38c64356dd6e2d3dca2255a572488d64f73cfef38cedb646820110117c561cf416441626f2c20f8fe7ea94f0a471c347c126ce30a59bdf0cfbcc648894a27b07e3c9b3f1dcae18efba030d852944918617b74fe1b8fc8936cfda9efa933fb55e38dda971c8fc1f15c7abc3db61dd1e7fcf578580b3bb223907cdf1e3f37dfc4f322b7694a36a9114022bbfb60c240990e6cfac2b4b22976da08abc6c85bb93d3fc761b710ef1e1f1ce64062a678be26f3c20b8e6183ed13e3e8e334a44522515e721b642bbf8ed7222b94978f00883ca30ac98e2778f548fd82bb07d9159)))
(pk 9 31 0x38cb4b2fb1aca20b09abdbecf8f148107f1ee77581a562bbc99fda40a014f54b057609e8e1311467d6e3c0429ea1b3ca8bfebb774ab74060f964641647e455edabb4ccca2acc62915bc84c720b1986330a73c1e7f931ce3311c7d79ca33315cc7e5d40464ea1a1b00c78cbeb11f2f3d9f822d3dd5f6b96d9dd62033f24d9e0b45c36f6834dc525154aadb50f9e5fc3f19b6b5e47f69063379278fce3f3ba8355e814dabaf234a79b2286153d9c6da2283ccccada946df4ba48b742aa1c523bdd5091330a995ffad9fdad316f219e094aee15dda8f09b644541e7886dacf0d8d6ea65608cdda22b748e39738653309d496433e3f8ca8eae76d4450ad0c9e513d9aa261a199dd2a0d3ebab884ce72caac768140d36b6a3b1c93cfae2199495391754332b9ed82c741)))))
(br 85
(pk 8 37 0x36025c6395acca54e97da122b80c56f3916df17c138b56b3fa54e7213ba0da2848bef3b7c562b80e18bdcff8ee307a1cd873e48c03a3364f20fa0dbedd978fdda11b9cf6849c7a22181a10579b6d5da25188d52a235c8e4cc231ca8c511b57d98d0150c8dd3334190806fe13ae5da5663b225cc3587218cc56c251b1ec5d4022ed4242d02017f68a0cd93d90998f115e668856eee28e079dc06e213b291138cce9a71e08da9194c84f6514db75063923b8a05126d9966960c891bed36d12107b1c86dab7d8efb3d9b9611298e560f718eccce2957390d1e3de7664b424167732b04816826d6f52bcb)
(br 181
(br 135
(pk 7 31 0x296bcdef2f7cfe92e2594d88d4186ffb94c60d71873aa4450187bab603bea08cc2f31a6d1c65833b8ec118355222d9a4e64af0f26cfc03ea6d41aa97571278ac6aa257a581f85f67daa5b5528e4a29b611df682ba5cf)
(br 183
(pk 5 29 0x1f76b137bca27b1d9bc7e4592c4e6828adbe9b5793c93e349535e580ceea088c022eab361)
(br 173
(pk 6 23 0x322df0fd05e59bfa81ff3bec49a5115c3475b5b4641717f94a0dc9dceafe6d52c721ea0c5636bf67da392da315d090bd726f57a22c2c889dda9b)
(br 169
(pk 7 26 0x23afc4ba02514e7b586c990caef2f45660d316f3014972a0c726895dff933414be22a9a84827413b969e321dc81ab58e506f2d45b1553bb8ccaa092d67c4b591d093b87ab96fb8de5acd4d505cbc537cc839d167d2809c1a8e2a93d417294576a9a03a2322aa88accac461b)
(br 134
(pk 0 0 0x0)
(br 91
(pk 6 26 0x21228ba64f12694d557452f8673c980b8b4617a6c3bb220b84d98a4b3e3535da3f0d8aeaf6119)
(br 120
(pk 5 22 0x6793e4d9115d2e0b1cbfec150464a2ad61eabdd462d980e19ddc61b)
(br 187
(pk 5 18 0xc5139451f9226d126835a34718f8aaa221ef28b46938d69e9ec528fbf9e67810d88ca361)
(br 179
(pk 9 33 0x24f6a2f894a288b194d323b11809ce1e89342a76a1a230f893126b46c602738cf11279144530e8b8943d7139da33c7d563b13035eca09fca2e4d3d87af7858a5332f1c850449ac107c57a919b46027b631901acd1d3d06310eabeef0cf934e939dd301d10cf2a8f87a88895175ca489c7e282534a0d481b2654d28b5f9f8e88fc21cd15343408a0b224f019c7fcfe5b46379c8cd8d2f2942a335347e02e20332236d0570233534a623504a213018bc0b0934ce1054ea321b5e00f9ae45ca8b9cea3e17ae457578c972afb329a4a9870d1c8fc51fda89c6886858670967111e7330da4bc8fc059168d7e033ba9af2c46c22b991b3504577c11fce3f16ae58ce70934c8ae23834d8dab336a0d697aa7a8349894c5a4bcb609b509acce74f5d6829b4477dff2822a3f11967c73c2cd1f3c1ae2c259d04460368c2f19f3)
(pk 8 29 0x22f41da83188f6a4f19bcb17d5ea9379fc35da94c0bab08c8728a3108cc9083243beca1a6fd785f15fcb22c6791b31d9b45345f428ec1a9635eee98683186ed53cdab9ccaf2c16af3b8ecde022b8529917de5d044a0b52abceef2c5f1fdb5c601949bd2ec697869947f02529fd4156caf9119e882f9fca28b80cf624db34bdc522c1f0db0abc766df640698f6a2f0576d42a65615786c6273a5e230bd661bc437d413fa49ce1a1a97d57666f1d9b4644fee513396ad5ef2ce7328cf441f0bee507d47293))))))))))
(br 185
(pk 8 33 0x5e613f82f9b0c94e3ad6d187eb2c899a6cc7e52885e0331916b589401d59ed362928a4eb90b30878465f18ea6292898ec62ac63e292478e6c315cfd991251fc33edcf1e2826601e44fe8e71ef8162915d2ab95044e0c8cd72739ec0642f31154117f1d940342dc6ea06bd8a484063317c3257c7a688635078ccd8be3f4a9cec201a691c769639c0441984e65d4a2fb5adbadf01894caa0c242839103f8e3f88ad91b8dc5534fe7384ea932aede651832461a2f9f73fc9647710088ed09dad9b7bb55e2b205)
(br 99
(pk 8 40 0x28b8c3ce956ef19839133328043417a3d0d64c6ab09a9387d448f208261e01103f088b8e4716b5914f5057e37b0a9510119f1dfde63b32247a0df70cee5191c2c0592c3e51ba411c783e8b3ec6387f23721ffef7c1df8cc607fd91c6645b7de6bb28b22eef3ce8fd69245f0c551f9473608e3d064b1faadca02c24799a9a3931eec87c695609fd6b3283c8b6f91cacc108a1a01141bc953c62b0172a2d1c9ec969b41b458f1e424728f6a06f68a318e04463490e6c86a22b00cbc93e49bda88f0163cf6d1548b34d419914b6090eecca2289c63c79e6e32323b05b506b083dda814c73b8045915c9448f13bcc453fb6aeadf76b761224db336b7a94fb9371)
(br 92
(br 168
(pk 0 0 0x0)
(br 160
(pk 7 29 0x60e7c371b3068827b7288cc7c8952271d87139dff1aaa6cd82bb1191e1ac894230cc713a13c697528a50da34bddaa939d4d3db6980c45126a12e528ecd9ea55d9dce5bde6639f82f40a45a4cda59)
(br 154
(pk 0 0 0x0)
(br 96
(pk 5 19 0x18f913b6b45a03335d91ec886941c13f84e84a95bde64b0fe4d82a6e6d)
(br 175
(pk 6 25 0x4fec3403c23b22d9ec1424770af09ce663f0358efe5584c67911779ec88be9501b051c2b5ca8c43c4b5bd9c5e331c04449ade71a056f826c73f8ac1e40ab3666d)
(pk 9 38 0xbe3cf6b90273fe3c9528e506f31ed02882b122c02284b7c19e3e10f4766451dbd2e0587b89b4437f716127a5eb1219fb7e4c3fcf08c1b8edf1d98e5663d043d078ef0add53a59149ce7cf60a48bfe6459e8e06ddb0403a6a12a56f323c447e3b09f98f06b979902a4d2e7f36898638567f09c052a73c7b78fc815c6cc3d4b8ec09d994f0b8702d9e9398c7fbe011079480371d82b7582bb11a823bd9e26b5b7c7247a3a0c815e62995ae4387138935412056fd9a9ab5b8ae5272933cec3d318fd0952a5dbd267f8b81cf1e16636fa5cb2836e83d7684b790293d41796a5238ed263f645c59e96034a9231c9dc7ea687a0f6457684a95ff60b89873dbcda13bcc392c93c456e9bcdb2638c7a551c24d4b205fb1ba0bf1d4a0be40a4749426cd9e9380441e56df609ec40a63c791c9601107bedc44684b7d26b233c56c752a4ccc46e2c892f099efb6388c96722cf09d80706f32cdfc205a688d09499fc4ede6d1b8433b8478e229fc1a0f645764b711db05bce711f858e4b239ed0921cf5341340a205a9b331cfcda06c98da5fab01a8f2127a491def7268fc8ffb4111bf94c72b3225f008a12df7110f3f098b66b933c3cc713bcc815266de3))))))
(br 134
(pk 2 2 0x4ec2e7)
(br 78
(pk 8 37 0x76aa5360f791cb3c8e74ddc6f8c7d835b86632c946eafb38fb5a771142ba974d37414aae58e6d51fc6f3332a72204c09698e4b7968809deecc17f26c4e06b9c250f2918f23cb4c283130b05e063231f2a31e3dbe273edbfb523fce01998c6c73087a8c391472b9e7db9d829b0bfe6466d5f611e8297c3644fee355965d4060f3645aed39cb95ac8c2765047b507a056f33e12afb313d84018635a5eda5da8afe4d4d)
(br 183
(pk 8 38 0x30f9dba7f3bad62522dbe738acdfd181fcf8f7298594c77b11fa9870449b66bb23c8ab91e78fd17119f66a30f3e3ae6cc4e40ade594ba6d374ab0a3e25f20b8ed85b5bf26848a6b3c16de09c799e7e506a5e48fe273a5d279864de5a125968a5bb408ff3b46e2a9126916bb32a12682b05ff72c370e256f38f3c7e29b32054ba932ccdabc0ce8205627863d7665118f3e389c8f255adbcc7833082c7e7f126a0d5693ae4a2a333f45c50933e6c520571ecfb3fb7520549bb55f17)
(br 206
(pk 7 35 0x8a21335fe8dd5722ba098eb24b61f424fff67b6d449b6683549f6e711eecca4db3f880c275299ea311bb48498fe73d2eb76aa54d636f2054994d63b05c4d94bcda475da6eeb59dbef2234798aa527bcb0f5da930d13e5d0a0fd96591534fe13b7a5e516d5da6d67abcf673a13a2ab)
(pk 9 38 0x4dc7f0b0de2f7b945c52255f9e739c2fecada397e8b03522015113f0c98db4186153ed6479fdef8a911c331c17e77148b31f94f611ac9fca089d8423da8866c7eed3ce0434a31c94175021c88680b118866c36f7282730ca3f6a3e26c061f2991b903418c4473e7c776873e63c8b88c394bfcfbe2a4f39196bcc96df28da376141871e0b42c8f46738c7a0e0952eaed2b23846814c750486b5b22e3715b53f965729b25bcfeda328c7273b7c848169a71505c6ed6eaa456c18491e534e7149ecfe3b754db8a2b63b6a8645b951f4128c073c11c7c1839e982b029b2fe19bb1100f500914c39e68ce5e64dd48f30da6a0c750dbb3a7090ac8fec815dc537ec8ee20273afc4625216d416ed4d9410c74239117ec176b167755b79afc8ee5f39ed85a36f84e030a3f60b22d367b6d5ca879eca47830d05cb912c8088c731edf23dc7dec8472a22b3fce2b08aeef3126a1266deafb3))))))))))))))),
(br 135
(pk 0 0 0x0)
(br 112
(br 137
(br 111
(br 180
(br 99
(pk 6 15 0xdb0336443111d88890774ddf21a6bdd31897f6640571bb2ff69976568576db69b745a1548806e7)
(br 114
(pk 7 23 0xbbbdc763f2d0b5ae929f2576a076b487e495a1c9503026d4aba4880684954f056bfdb54f84d49558a952926ba192229ed4769fb924e531d8870ab8c7dc3d07a1bf9c4bf151f8ed5b59f28263a03c887933956b42a3b1f72b82d15e5462bf418875495245210cf5b24486d7fb)
(pk 9 27 0x15efcda6a92ff8ca9bebfcb38680a23e2ba862a7154b6db4c2ada8d65750c3d6b8952b0f5b63588315b2b765f8aa7c2da96c82a5fb5d2ce25f8ae4b31b38d70e95c95d182bb61e967672542b2dbb2fe195d5487f376a8d70b4c2edf869ba67a62280aad88f8fcd959d43aac56a6e0f1142a911aa364b0f7e132fd5d3752c5a4dc91bcfc4ac95fe864a91f837382b9b9e959c0c1bd3c85d62d58d5cb6c4335dabb515d925783836da80ce51cfb511495badb0fd2c43fd86b7f3744508a4135d256c7c3dd6635d6b5017890c0cbbda6a1cef90adb51d0d6f1956fb8df6079392b7225c32ba1de44ad95d88876e239cad4baf5dbedb43208963d13efc4b6e8ea5d6b911489b5151ce2cfb5794b4d9c454f27e4de44eaae92a7794eafb0f420d9ca7566f28d4a9e484ded50a95d3cc32344c3f7901bde530af541559f4ca94f04e48fbf21e9082a96ad84cc17dd2cd4510b890e1af226b67cd208fcf8cea90a95d2bcaec89ca74e5bb5f9675f8c6cc15ce8ad3e1b93e0ec8f100e1862bf59c0e1521d192a3150e22aa5ba0f72a494c47c76af258fc37f635abb0188a18f13a20a492c2abf078ece5b7cbfaff20a995f22d85dc583ca63bc2a57496bf715ee9f8d33)))
(br 99
(pk 7 21 0x2cc913fb8cad254ae02edb5f92c2d2cf7e3f017492477495236cee33fafe22da649244092cfc447c1dca92fbb245b657f111f3f97fb5f259c0ce23b77235ce36f8b6a5750c959248afd9115a84e218fd04daa101715)
(pk 9 25 0x3a6f0ecf81c2a43fb0fbc6866bfaf0aed74a915e5e72bf8bbbf9b055e5aa517178666112baf2308df80fba15c0c9128af48570afe5661528a03350acfb34a5ea08546a1af4d0b94501a586647c4f2223a3f06b3b13dfa159f70fbcf719845bb8d71aba7715d664df89fc48a35671fa59ca5fa5a02a08a8fa4edaac39dc766cdab6c7722fb1ca2a2bb9b5803e985e0bc57150d67dc6a0d4ae3ee9bc92576a31236ecb96d34adf826c1caa5d1ad274ddb633115247e59c1f49d57e5b5a030e8fc06af3f9585789d3716d457796796b3a35b51ae8c3d6db5add0aa1b5c6ba584bda81d3d20ebc97b535c268d60f0f4763303b8db6b91fa7a2b57aff003956a90f6adb259f706bdabff92224b12eed223466e8af959c8f9283d2a1e0c23ed5257cb5a80a4887edaa7d0141ebf22b7466861d8197e6a4ada618aba2d36496e71e7899155b78ad079f6fe2b3ec1c2b066bf714d7e27388f87b569f3a11f59c7edf3fb6cee39f880c9611fe30f66c9b711501c76197e1539dc4dedb433aa49c76d0c06fb4b2ff87da82a3a07c94fae53d158fc0ee31f70ff22aea1)))
(br 103
(br 99
(pk 8 24 0x97bedfd9d5f0cf1a7d8dc8df7abcdb57c96daaa572a61d77334ae0ef1a37ca7cb96d452535ee2b71a7d2a19cea347763e59efcce7f5eefddef4a92d9a5338c7436ca9791a564bc33b29fdb5e2976574fcd92f42ecd314eeadba6afb8c45258ae739f6488daf91b5e9f1d1a5c6bdd113ea787de315a843781b9b7ddf9672b9670245659f8a134f98a494dd53b8e5e725a5e4fff9b5196de6da02996af6d4ee92d9468197ef3b8ccd329dde4ce03214f4568d4f8a875e496154bd36db6054f9ceaf3f)
(br 91
(pk 7 19 0x108e45251f6fad8d9aff697d6db6392b79a77da8372e4d884674f9df23c63ef94fc35f6a9771a54ee3f1cb2c72c93cf7eb39dc7f5e06759f6acb1998a929f7d8fcee43d4339dc7ee71b6e77559cfa2a36ce7c8af7d750728f9dd3e59c6de41b6b8fe34390fc55c53fabc9f6b95f67792b)
(br 164
(pk 9 24 0x6f0a4266f3f93ee50153e3a5779c5278d8bf4bfd910e9f516c2680a0f9fc9e1e214583610dff2a5eaf93c45797176c43d517567f3f5251a53bf445e4f3ae55b5de4aa0ceef2d25e46b46bad16cafbc9de029576b4fb6ce92a5872be56fd0155b4f9bcb9150fbca157397e1e4fa2c1ce52f2e283e22fdad69f3a2cf7e54f961b9ce6f0a9dde48b2110ee5aecf720f862de29352e22b8af3b68d78f9276d8192f13d0a4a7c1bb78f3df9bfec17ab62a3adc93c7527cd2ef19b5bdb792ff8ab5d1f04f9533aa435d9cbbcb3cbc3381917f3abe5c8a9dde5c7c7b22a7d6054ba0abb9732a16d9bcb5c537bc366f491cab6e28cb2cedeb5bf729a4f295b93a34d71162a5d8ea6cdf79556d044de9f1495bdb49cd746fae83b2ae79b3ceb3966d71e90dcb3c9c1e1b4bcffb5cc406150ad1fad701bce15645b3cbf26113ba7faa5f8df6735d3749d7b82be597f5f0553c39f23ebbed3)
(br 100
(pk 6 21 0x80b2a975ae341edb1f8362b5562bd6afc338bd24653f235d751f2ce2b9b9556d6b3a1f87c263ed7885267cad8a8599d72aadd46fb3caab6f29231f1d84cadcf9d51517ee41577)
(br 109
(pk 7 23 0x1d5ee9bb6c66a2dbcb6478ad688aafbd90b53d6703a5aaf3cf9a251f79525e7a47eafe56d856a79e58de0c95f279616caa5ef2fa16cf8760285aee2b871cd9f72e47e17a4936e949ca5ca65963e5a4acbc97a797257ff869168ad563eeafaa4314f3b87df2fced3)
(br 168
(pk 6 17 0x14c7f718a41eda64ab8c6eeaf3df8fed74ff28e98a777ae84d2536393ebce938ff9d333f1ae951c8fceeb3b6435daa0dc268ce8fa5e777579d67f6415d873eba856d7db79)
(pk 9 27 0x7925f8a1b8ec365cdf9f46b2fcfb83ce2838be5877f06ee2ba41be33ec74afcfc561f75fbf9911d920e9c6df57f49f6d742e6aefba4feba38ad694cfe8b9d003ff9f4e87461c377979dd2520f9d5130eacf361fb2c4d9376779c5f7da5d3643594dff526c7efb3cee9073ce6bb69b05c792ffd1bce925f77982d81e34433e379d21f9ff74957c671b7996743f073ceb386fd49279fff1a7567c4239f2672a25b3a3eee2ed8d71517ddfa7d91715a174bc4b1ab9411079f7ca4ab2c8d3f302f18d8be1d3f6e537afb83e5c9f7078a4cbc88e33587e295983e771aecb71bcb49dfe00bdf996ea85c29d1cb60190b5af2cee2b4fa22967e70d7c761c8b8ac8b718d6705d2e88ad67779e34e9f63bb67515196151d1dee31ac7dd5f1bf22831bfec0a99bbbcb24c6cffb255d58a6e5eb9169eb6c63e3b644fe14b141f09a7c3b367d8dcfff18cb1a5cf5234e41d06ccd66835fb5e555f38c9571a132c268d75796da6bf4bece0cce877ed7b8ec1e6476c3afe1d45f9c19cf8a83768c26a177549117ff916741e0df6c2bcb5b)))))))
(br 183
(pk 0 0 0x0)
(br 99
(br 110
(pk 8 23 0x771a9f0bd565356c4a2f8fcfe7d5fffd0de43d6ebce9787b8fa3fbde97acc7f0c2982213622437feb668c2fa8b3e7409a9f1f9f70e949fc9e2084ee43b18fa5e1788f80ba0a152c7c9fff738faff8fc857229f1aba2227d869f09a39cedff3f9ff3aadd7804a7d5e7f1ded91a1b13ffd74268be3f6d30f70173a07bf155fb75f36cff92f88a8216d7c31b3bd93657e11f432553fc1b22cae22fa14fd967b1f793b76444295d8090f7e2a342637f18867c7146cec444ea7cfc2a1c86f7c7d57cb3dd9b2bf7f38db75f364d956749e13149be51573b67d2232f6d356c9b4beecae9563659c7dfecab85c1df39f89bf3cf91115c889edd0a8d51a979d33b057229b3eebc217d7176d7659dce257ed5fff03)
(br 166
(pk 8 27 0x96955584d5d904451cb75e70a2905b532c6af3671b520df9ce012f2bb4a967316fc31f738867452f3fbc739a8415ee35e692aa65680f9065e77056deebfb3a5e35a7c6a9e83e2b7bd25e76e98a4f3b9d13fc94ffe145719672939ce94ebe19c7dc08bf12809f5246d3e350946e779b020b9e190ffe5067d5f01af097f93a7e219ce1b4f0cf3e439790d5d57cb3df1f826f979cec3550404e72f719fa6923f3b8189e9b15)
(pk 9 35 0x163b51593db6e324a980f9d3f0994115b7c273e0ac82ae897864bcfc377142629917eb9fdbe7fc0db4dc64309b7dc60302efb1c17dbaf27c953f719dd670aebdb73627f6c363e88f8d99559d410173a15f18410171faba01fdb6ada7d325cdb2b6dc359d6b12ba0a1ba7a1e92b3ec0ae284c826dfae1fdc9fc87b4c867ddc6ff86cdb59bfe1b09a1715d674fb8e6c3ee7f4fabfec0181728a1ea7db6e9897fff3820d7a1b8a135749f0ded661c1cf5e458a6fd09a9e23ef3b7cdef2b39086cfbdaa6d721eb6cec423b5f36afb57abe5d9d245d3c88209b27da5c9082bfcab7759cdaeda7a0f857d3249f8de761357c959f359f637e450c1fb0b9679b6f336add53f84b2471caf9cbb21c922bede8641e9820c3530d9cdf78425f9fc8aab1593dbc55754a69ebde6b10e444247ce8ec531451dbf4db6d67af0e93647cae9f8d99f36cdb7c7d274b8eb35725fdda6c76211cf7e860da5db674bf359d25fa9876df5caba41da842d558fa48ec964aa787adbf236a84427456c8a6d5e5749edb03293cbfe7fe6cffed4542186c266f644577dafd2f791d862dfa792d732a0193c26e73ca444f150576c3ee855f0ecd8de1b099f474aeabf6b2409)))
(br 97
(pk 7 20 0x1ad59e3524cb970fd41cd1bcc5ff9e4e4af7f216447eed48d495ee42a616967598af2acd411797c17109bbe45a831fffc2bb5948fe076d5266c9237ed47dd911ca82576e43b0d5ff09aad67283531ab92ba59a0d2eb959d457c171ad171cb2204b6c83234c57712a871aa54f3d04e71cf4c6b82535e48b5064f1afd31916c0910d495d8634b6c952b7b2b31aea28d7823113a62d15)
(pk 9 31 0x2d091310ae821bd414899ace6b6be7b24f25f67bf40579cd902994a6de713c2eed58b6b38fbca8b462c6afffe5fe978319a7a49e516be048895c2452a9e02bf3aeab3fb6a25f3764aa5e6a738d93cf7e837da1a2218afd3c979ad45b50ea08d273bc8291a5e701439579331732ab39a895b48956b1a92b36822a1ce78d2fdf6cc26cae55727f0cf3e41ed59157bece740579d0d45b50e1acbc80a9ecde98148d55f4366895b5bfbb1d9cee9bced84f8d4d8a4bfaf3917f8d5911509162855dc4ac91deaaa57ee8731a53292186ccdad490bc57219f74f3cd991ae9c1bce2d28fbc9bd6b4bae46b728fbfd9173cd78d639356d84c539b3edfc39067d34a96cf85a3d3e4fcaf279bde51afb02791515efb14d9b6427c691b1159dfb225f9114957a5dba9f20b6de759c6a1041bfff90a9d77ded421ed6347eaf7d9b4e5d6b728acaf17b6c8dd68b42a314d2eed71dc7496b575b6ad8d5f7b557c7e0701718add53673a1))))))
(pk 0 0 0x0))
(br 137
(br 118
(br 111
(br 168
(pk 8 23 0x3cafd561529806fa4bfd3e4b11f59ca453252f713f2ab3f58699b2d692a9bf95d9e522bf2b8eaa4948ef27ed23d37b8fcabf2bf1ee37881795ead0a45ab39e48f988f49459796603353b83f293abe46cbc95ccb328d5569dc1f6173fdacda30b4a4f6e2a2e22ace72cfd11f045952b8529649bb248b5568c7c9e454152491f0b4a404b4665033c80c527edf8922aee189c6f5dd4b4ee7e8f4da5f7c4ea169ce2959de57b8950ba82afc324fdc6b99842d12b7fc9d1)
(br 175
(pk 9 23 0x3aa4da18bd7246a6c2b3e0a61a7ce6d15c928df733584a372344a9b3bc3f4e71b0b8159f9fe1580387173a05e1b73146dd3a4fa6d2c3add71f1c57337ae51742e761d02ee2c861b3bc88abaf5f944d9d0dd1b47c29c337d5d4f8ad6b7139e102b0d47dca1f00ba6c7edf39b08383c10b7cd8951132cc6532e4fd0cca4dd1f354aea35690ee82d11970bd8ae956292adfa7417aaf8a0c7ebededf22e05c169ab6eef3f447c1f430247bf798cf3ca0f0e9c6f60fb950cfc079f1ec1f8d3093e85b60255b25acc05d0d6972894ecdf3e74cd6e1126f2f7bdc586c75d5714a60243587c23e4a2d46afcc6e611f12f050dce29c4d96d8ec5af61b5ee736f95cb3bf137e22a0abbcdc938b4462c36f6ab1ac63e4b2badd15d23ea082b5c4269d6fa828b8c276ac0b8aecf972875f27c8b9fb99c4295d8ac7e7b3169f599d6f86f94c20483c11f1ad8525cccaab42ed10d9d8e71cebb06fc5272b896e649ddc938d9c4e2575f92d3f5b2fd966c3b0a92bc43f620170d9563163b2907e18d60a65497ca710bd30e0fa02b95b4c963bb90120ffb)
(br 196
(pk 8 24 0x748fb8e4e458c5a98ec3b575ca1dcf843865e71a5e1b4b3092c033a15c8876220af11dd7ea9689ece759c4ae37efb60f0e87ae57122cfc88c30ac53c3821f092f574d54ff49c776919159d097f9916a86e25445c50fec22eb394a5e5fe6f3aa2d9ec7688972505113b8eabb87c8291b6899456953aebdd4103d85c57ba3dc44314b5870e7b5c92d72f1de778d03e2bf964c387ec22907ce3e4e3670bce85336860f3094c53c61bd4d5d30bd70db6c7e6fc3644873e0f3b10f0f0e0794e34b3a7ce32730e44968dfb2348d2921234ec3b361df65ca3f26f6d9107973f615d2c8d88985f6729d71a4e88a349649fd7e36b185080da26a8a7f6e1c3b9f23e39d110bc47c65e32f2d)
(pk 8 24 0xfb0439d3f4360d9fbec376888f95d2d07f28e784c619674dee51cb62f5e2e45b7db66da4b9826b0ae4d056db9496360d9d87a0f1ca743d6d9bc1ec2978ed47fec3994ae4aeb08950bbeca083c3f238a1bec3f7b5c8ac730872915ceacf944a0f6117852fb0c4fc84c69783c57c88d1e3c64a9d1d9b7c4671fa7fb745623e0f5c95d0dc2ac8bec4bcac20731cf8e603f1b7b0acf8ac47d66b3f2b740e93afc45dbc3d4f9d71cd8fb38b98547edf218fded67ca0f645844ae30bd4c6595d51f71ac38f3f31115d45bed3e9b438d))))
(br 103
(br 187
(pk 8 27 0xa5eebd05f8af20707ad64229ea3dcb607a2d814371372635171ca0f2ee1c3b016b8eede0dca62959de4de250380a7bb635cf67e75b9045f9faec0aeae2ace82293f188b08770e15d575e57df9be484ada6f629c24dcd75ca089952a4589f92abc3d330ba9364ab97184a2f6d8a5623627dec07588a51771709bdc3b6dc66b86cbe104af0d71794aec4a88a8fb0957d62e70f242d2c4c677491346c7766a365c2d148e52fb64054b88be651f3a51a59d1bd524f657e10df14c0ae1c5a57f14de42db0d8d6eaa5c2f4da7dca8b249ae39c9e7b51f952be5c305e5547dd28d2552da2fc9d)
(br 195
(pk 8 27 0x96c0ec21b718ec1e4176d8e948ae6f4bc2f7ae3b0d9ec3f96c6b51f07c2a0f6d905c6f5fbaa157ae3b319ec1ee345e68f65ee5202e1b85482fd4ea9622e7ceacd6442a4170d895b63f25cb8669fbd8f73e71e449f293a8fdfa27fac905357671fba5ded7e9f148dc631efa838f63a8bb2245b789f1bed9c637360d5950a6ce749e154b92fc8bee742915dd50121792c9591fb1ec8e9f6d75dbc9362a5a03598950755bd77d83db615391afff3cab6317d271f598080c7b95f9f65)
(br 203
(pk 8 24 0x105c4bd7b5f6d6b0bc366f0566dd36bb8745cafeab3afc85e4eade644d702ac89cfb72eb34f5cc9b82d93614b98da58d70b67d1664473b8fd8722e0d8d76d39f4f591db39c1f55bc8a5d55e920770e7e25fd70f04dec3f9b5c52b3b8aea1bfb17c71f3a6509f3ecfdae4f8ddd2b39bc367332c9fea26e4a75c9f1bb9cb38383fab39abcc55faf74f4e907d27c8cb128fc1f20b88273493ab1727f905ce901285d2729a2ee28a405e5cde4f8d8731b496b966f347c37b9a2c3a5f7b950a312dae0aef65a33abef2da239db0b6541ddb4abfe3957f343b0b93e761ff0e7ee1168b96b98d95f67124af1d1f83effb450bdec6770e7345c37d47ee3fdb3f775f5d3d70eb3a2e2a4f908a4de370673a0f86ef5c9f1b157b75ecdc89c3b6ce6753a0e22d3e1f5b)
(pk 9 29 0x36ebeb3eaff80bb9351a74baa4f4bbd94f5f6278f62f10e75c0e154906f0bed5e8d080adef236ea51b9e08836411f5d56631f8c52e9b46e05184de179b747d2efb80b912ccf1f7da2e251efaca83662d2efb0ab8a0dc6b5d2cca4583c5f07795e16bd9972a7aff7c6e9aad5f7949669ce1d759a7f51fa3414f143f0a934fce6f692179ae399d8a43dd91f3757d9d3651ccbe363cc5236116364177fd47c4118ad65a3b17c4ac886efb57fb2189ec1f3785e9e8a46b90e35cfccb214ddc6255787c9c4ad1f7d8d797096d7354529770e766522c1e2f9e5d476e98fca0afb60512abe8d70e6bbd907c9c72e3e1095f0dabd851a02608a5967c8985ae7491671c9cf5c3cca95ad832829921b39e2e96c4aa3e45fa88bf53dd88be0dfd9370a4e665abfc8ca5a1be305aca3146babed414e30da2e54329ed2452e309705950da6e45b87adad7273a0a4f6bdd24a3eebb675423979b8df620a5cf3ca9d2751b4b32885ae888e8be0f9f587))))
(br 83
(br 113
(pk 8 23 0xc3177af0db6b9d10d98c7e278af93a2397b0fdbc259f30afd3e6f1fa7a0fbcb15c08d11d97fb6a2d9c7c72d6d7a4e1b37f14bf0ecfb64c2af07b341cab1d359c615f0887319bc7e9fc897615cd22f0c59ae60d366cd8e3ab6d8973e0f0bcde3f5993ce69be98939687785d512efd9139873e8d785af2c4bb30bd4c0f072bda29e15bb91adbef5c1e3b0de88fca2b8cae867c29b3648737cd2ccd9bb290f70d360f967af5d80916848aeac38aaa7dc63343e198a519cdff2796acc3918b2d1d7186dce56d6739d5eff949527759809cea296759c447b22f742d1485263e71f37c1c93c63b4b8d)
(br 125
(pk 7 23 0x7b7d8ae25a0b85e9b9cc5a152107ad612d7f0c987d112c54bfe50a7a6954decc48ed966a3092737dc6bbbc80ab62b8182b8ddd1b7cafbc892a2974c0617b222bb345ad1938f297c6855d34fb224f96a6fe585372236342ebdbbb94855257ee8efa29ea7c3dd5b012f7f25795c74ddda25a3be446881a35b4deb88a1ee1e978a55d00b448f801db779b)
(br 109
(pk 8 21 0x1e5b642bcdd3c3de5e6729f223e3560b93dc61b79cb4f275e595b0518b644ff642da085aa31f1f0f7a9147672a4b04f0701c4be654d902e88fbcf2a06b33b92caa8d93c8385d4bde5a6e5795c3a6b0eed93cb97d58f35786fc7972f1695253910af515672a84895564b9f3ca6e073c81e54520faaa80b62554a7fec14caa7c4b3600c5a561f8ebcdf847f34fb9f4d810d2578a096d5894699248732c954f83e3398a7db54eed69462c7cb4963a2b07ccb5397056f6244a0caa9b872d3f61067cab629579a2532e189ecd7580c6759ceefb6132d57ec9d518b5697afc4be581bb39e5ff95755eca7d5e01afd3cf203f39e6cc2d4b298d)
(pk 9 35 0x86b97d8e9463492d5e5144dc4f14d7c35cbed3605c0b40b92ccb0f75ca7895ec4fdd2c3a6e671cf85e702aee47c74dbdbe518ef5e2944404c568cd55fbcebdc0abbcdeac16bb8ef5f670b4673e3e0768d7bafd670f711f28d116e8ef3713773b75aa27a991b560e5ddb2e3e0ac8f95d2286974c9e739bdba9516b0c245f8ac04535e1ce77724dcb9dd534449515cbcdd7de0510e54a37aeb5b083c75670db02c683de08871b9a34f63a7152b5ec8a8ad1939bab94dc2ad115be0bed326e45254fbdd28a46c45370aae60295ee9f29a2bf6e87b90a6f5b00df4e6ce685f665b950d45b44543abd1a3523612154bb30e84f37b983eab866cb45847ebf07b2222e68c8e6a7c2b9d0168beccb00b36ac4240d7f1a2181a79dd2f72f9610dbaf2fa0aa95050a7028d62b5c8fdf6c2f3aac573cbb39570e37aba0627a8dc69788af5dca4051b13d2c4fbf1ce47c037708ba25c8af9054417952ba2507908a5115c807ba2b8b49523e069a7e68aef961ca5572f2abf5c55a35451b72ffc91))))
(br 91
(br 113
(pk 7 22 0x17e7fcbf4f48862d7a83a286d993a2a3eea3af7b8d5d66f346ff089e3d2fc5e514bf27c24c88c5af399dace3ae84290cfd39b052e39b24b9d997e6896811c7d72e98d4056b1c90bab9c22345b863c7e7c87095ad8581448aba0121c8fd56363d79c4f516e0285a4f9ee3d8914fbdc7b435f80bceeaa29d3b393dc537649b38d)
(br 109
(pk 7 18 0x2d298a556025d41554f7988be0b804b05c88bccbce5d12ce1b13fc94dec8fffe4bd115f8109ea7ad0fa7fef3a45091b1fa122aaeb12dee6592fab0113dff42585e71f8096ace80a01b3222fffb23fe9ec29f013d997a82b3e82982f1a5f92257)
(pk 9 31 0x4f4f887149ec8a52faf1ac7ead8521ed3d2e15305c044a6f94acf0c3bab1fc6ae44bc62e353cd757edb0ab956756cac658e7d3c23bee8299749c88049f3623619dc8d60b8d97e29fb0ea8d9f578959a1db9b2c65cf4db32ccd3b7b0ac764273aba1a110700144f234e762cc17212568275316e635cae4af95fbce15df0821049b9702f117d95e734fbed7e88b5d077d78457a7bef22b3ab60526a8a9e04818f69b6dbedd33b82a2f1ac6aa959dd6bf7937ca5564bcacd94df6991a4446ba558a754e7731ed091a2b9b21fdc914d2fda60ebb98af2a518bc15aae4926bd2f59ce721c246843876ebb9948888efa80910547c8d3f394acabe31cb25570ceb848dfbdfe1b32445617d8d62b4d85f620d7a6af2564811c72aa3e97e4426d1aaf4bccb644ec6bd0515c9e5180972df9ca2b6613ce766fa51711475619cd3dba2514d9a088e6aeb7f8fc457b2ab8d15bb39bbce3521549dc4bdecd9aa467244a929bf1cece27e0a256cec442950313fac4f0713c08b44fd6ffc4f248722924aaf0519c1f8d115d325f3edb29afce9e17db5c312d13f2213ebc3697f2b8dd404e721d1)))
(br 155
(pk 8 26 0x315a297e6aade714d014b552a080c05373448f8ae59cadbb1dbc9ce433699ccb41e155f3acef82e0315a57a355b7c17ff8ed946579e22dd0e80c88eb5ae16b75fbaeddc291d114ee3b4dce7169ed520a5951adf3d98cde3b07b8d0c364f3bb93537ff922dd15ae574d3d8b96723744bf4f22e51576dd27afce3e6caa594845774c8bba70c04373453759cca3b217fcd186eb68c0562179c7f08d523e77af8020673bc8c5a7b8dbae515)
(pk 9 35 0x59b8ce5bb1672a02e822a3e514c58aaa02bd96ea22f3bcb872455f3a6ecd8c5bfe70f25671ad7e6f1f90ba75b6d81d413456675170bc04e7279dc5f0dbc876ef9408fd6cee2ff293de436f65e7734bf512bca2d4459add3b922afbcf9127c54adb8fa3427ffd0140c1b0eaccc5f2b5d842927cca7b1a91729ea2aa45ead2e2b784e63f155cd6b4e70eca9ca9bb5cee1cfa8a9d53e7b55b46ccf0050dbeaa0bd7d12b7662bd7cafa79dce726e2a7ae3b247d93d728a554b3ff9ff03054cae3ed686a03952540648855a2b38ae974dcd901196cceed7af2542d0129a22bddc3945923f745db75e23e3f6101bfe4a81654dc95d100afda39a32838ae75290523dc6a9f4bc05d5852563ef641effb5a8bfae013abd77b4fb08ddd81d03950ef6b9a0aa09dc0e1527923e44f74f3349e7b3a2033d2669cb142a6898b31f2ec2d65d689fdde1cbb8ecaf81335ae4442d4a81f935a3b66f4c03eed3e5e1d8c588d99ff73c6c3))))))
(br 109
(br 166
(br 126
(br 160
(pk 5 15 0x5acf61eabe3dcc380bbce0738f8a0dcb837090fc083d22d2e7547c02fd5b5)
(br 99
(pk 7 20 0x17ec2e721d0462d47e65fbf5526845f60228f894c932f182ecaf5d0098b7dbfedf3281bd913d559d6d4719eef6e33c87def1294601d06f7261f44167f373816de46a45a82d1014bca663e0a4cf5f)
(pk 9 31 0x1ce518ad3d4fb4aac5268dff0a45b7e357bca2a6e848f357456863e3e0728d4155ca8c4105fcc975ae72ffac5faa7ce22f2c29f64f3af9949e75560f8ac1e628b5521df29e84c6b57f9bcb1a4e3e7d57c417b253459e5856775bcb495055f7b2df079c7d47d2a452a49e1e914aa461cc5a825f94554be985ca0d9c48d8f82d2091462d69e69e135ebae732af73cd8af613c077a537796ab497b23d9d0e9fb090ca56b0e8b55e4f30057959dbe7b4c39583bc5daf98758b21c1151f3cffe1d22bec1eea0613cc2339d71b5a35abc1e55a99ecf37e01fb201a8fcc7d39c3be59c7d097aebeca64f54ffccb2f1ff4bceb94516a82af9f4a3427ccf679d4f9c7b50eaf93c07a23cb16f985b373ebac9159d5f4ba4f39cc502075d3d371d6281fe6ae9e61abe72f3cc9e3ab3a6e45cabbbdd513ca4bf738410793f6b271d70a5ec760881d7398a84b8d67f37966528a1327a8fa6e34c1d57409e6a65fabc269771bed2ef14f303007e701585e7470e7f2798a91b5799475d4569ef2727bfb2ffb45ec97ed55f0e85633bdbadec94df4a4aa5376d4053c7bc2f3f13d912ff23d99c526d66e9e849e6f2976485b5f3ca7babf7e38a7af755ad1afd52692fd47d1c2d5faa52b41014b)))
(br 122
(pk 9 35 0x30295d158e80315b2f2a5ab59dd7eb4a8b6b72080664af531deac0ad35ac825b2f5496bf2c3efec8332ff64bfde4b8cbc9ec6ac1109905dec9afcc2ad9738e1714ebfccafb0e57bb2731cedcf3ef0765ded8b09fe61f730fe7e4f3af28ccaa9316472bdd911d5ed7420c117bc3d1ae22798577cc519d2791e5c031d88911532aede6e0e721ed5e66e888ccb8a75e79b72bdeceb9297b89786e35aca1c942d32c2fb29b7fcd6e5acab25167872e57992bfedc7e47d9d57a3f14f32ac645539cf7e55e63e09420a02994beac7b732bb3dc1472e8323bd2eb3bb5a32c51f662a4eaf2089a59c8e1ad5dea09420f986fb6171a4e134deb72546f577a84cabaf3cc79a8e6e3123bcb9cf38222ae1b0bedd4973a2aad65a3cc2d7a4c70ceba4741129b0a7dd56b0f5bef65ec4ba1b7d8b169167b15a604d62e7bd1f02e018414465d674c385b5e83792d76eea79adc94f373194b1fa08797217298aabdf984d7525caddde888956e1e0ed59e919d52135d49639d0f5f)
(br 189
(pk 7 25 0x43bf8606a624f98bad139c9bd7837c3f34f13cad3ce451546700c9e4dd8b1554679d9c0f105a24f1487a3dc79603e61b4bc5694635689ce33ace4fb48b393e13d4477b28b6962d3d59423caf91b54f07ce94f8ce470afcb114a3155673d9962205a033739c67793b8c7ca35afccae8526b7bcf6eaa3e65239d09527e29b19)
(pk 9 29 0x3e561d5fb6a924a53222673ce8a7d076e2d1d4bff2c4adfa19a333826ef8c7fcdbbfe5ff9948d1eaab796da62b4d3dd115983a1b419ecfa35f3e6e36b1a2535e0b55f6e9f2ba533ebfe16818d27b7304a92da83e4e01bcc5ab0fe5b45ec8ea52ae9cd2f57a228e12ff25745686357cce83d8a51847d11ab8d7c6d4ce7557a5e3581eaf4bd6b3ebdb6b7e033153cbf223e44ad6a7b96e95e2515439e7cdff28c6a0355aad3152c4b9b0fb92c5a0481100c5a987d683d061598f882f33cafc8b23b8a9faf0b6c395f5f2ad2bf7e51d585b36798ba023cf532d3602e228eadb4d61c2edadce1236ef27d26dced179decb6ae24b7fc560f1cebeab77255c51127946af15a6d2f655f78b9ec41079bccb1894c4a2b3656b2fd2c4500f98cb59e6e5f98a6a2598bfb97f06af0e7af4baa3e0f5add6c38ab4757b54bdd061f11fcb14cc51d195ed61d2a86afab46736aef092fc8e71773cdce15ba279c443dcafaf9e4c7c0495530ba79a8cc5006ae6c064b3299))))
(br 160
(pk 9 28 0xbf05bc409f40e01e340520dc7d522b8e2990394c04a298a92489f5dc02b79bb5a5fc443df2a79e657bbfb22be8fae50453e070db949fab65194efd4af809c6ce293ea582540573a6e4b54a22322b6552e05d72abd373aa5a0e54f66f7b2d688a2b5e62b9dc6b3ce4bbf194cf0916e4f31452f67f0af067737a7c7e80a021699cca561d0ac0da9f2ae5626f19314c6af8d5ed6706c65373f4247392f7b59ce236af1ce7e53bf38e447b7f79c950673a64953f1586ef3875d4eae371b90d8630443a565fd49723ff79c6a328f8272ae657f6dec32952380dec9aa4f0ce8dfc321d7b14cac7f5e0cf1acf91651c78dd46af3ace3f5fa5805dc53cfd4fe04bf7ee1b3146b3fbaa13b5cd32cb8d8cafe298f50b992ce51d8b95e74dc6b45c3be632cf8af65291940c73db6d44a86d3e518114acce701b6e485602d503baa5d20de655457008d4e77fce62aab5a088ae51eb4ea455b91f)
(br 178
(br 82
(pk 8 28 0x1f4c28e0f62907223d46f735569a5fe4c22f2c3a7395d29ac385e13645e59cea6dc79f37964779f88175ce7f31219e7ccae02793f8ad6b2ba02972d04be50ebc47af8f2fcffe7539a8cb0e83772c3a22afb2829f2c5ac53ece6960b62216b14888067debc260dcb927431584daa1d7b848697b2b315ceeaf91cca643a711eecb2b2f25a8701877cd5233b6cb1e37b14f7c7bea22cd67febe29c18f3d5078ce972985edfaf2be12f2c3a04149d39946e2f383893bd899d43a5afe15d491925baa5fc9ede5b7eac1b55fd806f3159177b1cf5e57f95c8e7fb2595eae81e19bf91cd)
(pk 9 28 0x53f309874ac96668ceb30336f06473d89be69cc671ac5285ceaf67d3a43fb0a6cdce7d85674e679dba170d9e647c4a9b8c464fa31447ea43a29339ffc83a529f1f74939f961f7e585e5239e0c97d72aaf83aa90eb9f35e5bee1239cae18150d4d6979af073c5dd45a07799233a22628c86dc6fb796473a4b021dc88af190e711f79f30db239a435184d55ba92d6e79c07cb0cd98da772f34733447ca4738a4cf2a7f15f09dcb93ac889467087ba5c7dd3efb39abcc525acd6e8307654e3e7b58f96e369baf701314fe1df2c6497e45ef6e83eb1e6322b72baf91f74fb224b59bd9a9161fcde5dc9bbccae25e36bdd3ec88e92dff28cc515ceefa1cf85e5ec8ae8e1cf86be0740dcbcb4ba339f4ee7b6dabe2bf9f8875828739d5780a8cffc1a5c33dc92f57ed9d5fcf2fc8324a9ec57c50997823f2f45e195e73e8dff6d33f90c9532044bccaba5a771ed0db62b25f2ab9a9255ecaa451aba2b5ca0c410f707bc8199a1d16aba88baa80a1ee5ec32adb1915d7542eaf6d8cb99fc5747dc67c8e6e74765))
(br 100
(pk 9 25 0xd6cad7dff99fada9bd3e134cb4bc71d6f512ff26aa0bfe5bbb8522f1aa64af970ea55171f4a4b3f57d8bff37547025f3295c83df60e3dbc81c778e696e92b3d11b2046d7349f9b91cd5379ec229040ef5d7dc240232e35f25ce65b9488acd1903ba94647c66c9066befccd7a4860e2551fa8ae61fb11f4402922bbc91f3a8d982afd6975758aedb29007cebe0c95cf97ef5d3d29f7d9d4a5a3ad0b52f5fb34067a5e45251b28f3587bf7528c979bd85374f83db6b59b2519f4664ed4bf07de497cbadb6894632b359d3e65758ae77e2128aeb08ae524bb61cbfaf4bcaf32770ced53f6f5624bcd37bf1c66ee671af8f3737db78367157dcdb20b5cead1ce80295f41b456920e54454fa829d7085b412dc5b6b0b4c8522fcb4c8de4a0f8aeab4299bd595f350cbb8a0b896c0522f2e1aed05ad28d944f020ae5e122e5cad69ccf1f3da8f93f6cf35cace4f754b494b461994db39a8cdb5caad189949e95e2495043c8656399ef8ce24392514438c5a20f15901597087395ea38f17ec757db0caa39b614c37d8acdeb917808a0e107cd13)
(br 184
(pk 8 22 0x1cda26d40406475bf966f50420e13ee48acb96165005372594f885a62a0b34ca6f6115d2452034fe44cd25e622b996bc66812bd9452d139a7803097a93dcc5be44b9cd396180fd541fb191e5b33cc8a2b02933578449dcd9606f365cb9e32dd915746fb9b222b7fb716aba734f39643db615a4f3ab0c6870ba5040ce2a548b0192d2e33a2770b4096e6925e1259cbc79cbf34737faf09e524586259e0cdf4f0f773689a24a4b21c442579a5d2f75cb7325874468216a23092e5410baf2c33b79bb5bf345c49e654b92cbf2d3cc1d6b4bd3ec23273212ee2fcc9aa734fa5e8888e9f6e57b8c96b950e35b8a2b6d5d41d765af5327bcd094961cd07b84ab4c44d55ac64e5a5ecd54b0a7ce7417b)
(pk 9 31 0xc211efd9a3eea60f72bdef225e2d5992c84a3d786db7241f379fc3af3af9866e0f4ae9f12f2225e88c95f3ccc39a6dcbce86c7dd914ff1337ecf33a9e7cd4312b8e57cb0a2a7cfec25ded17295e20abb2a3cceabe20ae5d62e0f6d81d2e8ae47c6b44df279b05e27b19cd15b91f3cc44f2d4c9e4b1a9dca30bc050957cfb3d8527b7331556df4f41e1bcd3352e57521ac522b9f12f220a46572477bc696d4e8f353c4033e54be8daf1737195229fb13dca42f71a2ea3eb915a98560e5c879e5b57b1f72a722fe11f68d79bd410e9ecf2e6796848d79a14bcbd10d83c7be338b60b563eec88a639a5a23b5012224b669e59a7725f99526788f6292b4bc7faf3edfb6b170bc373545545775afb36b72e25cbde4ff64e229115c6db03bed2ce236418a4e6575cb0a4b74b03bedc6b14ba8f95de296f0c95715fe17befa8fa180beea5e40fa21491f754259273a6d6e6a4298641728afe54cbcde6fcf8fe1e6d59af65b95847ebfa97220b941e1b42e4a91f6f9e52caeba9c67d0e4b19b4c23e6411faf4fb94feaf83cde0742e3eea3645e5b8867c95e47db65))))))
(br 103
(br 114
(pk 9 27 0x1aac5b69b028ffd52e0f4f855c671edbcf6a1551f7b2ea9169ea48bee312e5217a8f8fbb6af64e9f636c89b5731b5950566fd41bcf96e45c458c0d1f9a9636453e73f36116bac1127d91b10b9a972a7a3eec8a486c74a985d8ca3f85635b074fa76ac8b1c9cf34a874e907a08b8c0e737d916a3e93a5e17baa9ea48fb8be1b19d8d115306235bb752cd12a545cdff5da953eba62da30339177fb59397fc60715bf32797f6e59e5ff6254cf112e67cc88136c6b14e11338a7568dc3afd535613149e3e9f0ab8c372b156179d7d9567564569bf3b8941f14bce17290b9e7bff310eeaa7c58beee4fb9c66d379e130dfb22634bc083be6979972738dcc2fbab8db62a148e959f9a312fab0aca47dd2e773a3c95968c5f98c63726fb57d259efc7dcae694c938ac8b4b83c8e060deb69f0ac55e70ee0fa7c26537995bae18d)
(br 113
(pk 8 24 0x2bc0432ace5a32d781bcdcc5b9c7e3a022ff280b884737b470e91d61f8a2b585e709efe30d6f44316eed159d7e6536a1f9d739b5f64abe326d5b2b68e4f6884fa87e79b9f09014bff66d65a07dfcf085a744a62a7dd40dc82171dccdb8a7b1d01610988494e738fad62492d79d5ce8f9b7a332ab68334761d24e6eb15c9e658db62c084d2dd371a34aa4b779b9cab82d8b9b0e1b68df9c5405af2d33c6ea75d3d68c1e922f86d5ec8864f674db34bcc3384425700cdc33a21d636d462ca379a7864f6c0b1b9a38b61c2d328d9ebbf807a8d2470cee3e9b8aeb727bd9889060cb9a12ce23f993e84a30219ce714736570e6f373db8e711d0ed49f098e7755784ded1a7f64525b54f4b)
(br 111
(pk 9 27 0x12b1a738e775730a58d69166e7252fead405234d768c7bbcc4defc73f28986e9f29b98549bc6bad014d7af0b65e27d488d2db59ad8886bc19ad154b1ce6413f6a951337acec2fe067ea7f0f72ef4bd067b37b1acd1101b0ace1516a10ad1975b5a73a6e1fcb496844bb3cd8eb7eaf59dd659b9c2695c346cdd359de77e034baa96b5014569ae7f3192d110aa6eac42c27e13e5f8a96cda0b66b98c4b7384d1a65967af35a35df498d5e2bb6a58773f994622afc64f30c52c0e2a8d01a5d7310a350673acfd5dc1a5b4ebc6b2ce150190f528c2b72cbc4dbfd4a4eb939c4acf4d19ce5615ed887d90ae342b88aa4ee3177e5f8ac54f005518c59ceeb9b76b056fb23f8a990e947ebc1edb2096b2ac47e458ad5ad0bb6dc665b946c1eea39bf81d5e20d8c97b518b10caa7888c6c912e8f840579abdc71b2a4b1ecfc19e02a7aadce1abb50ab8cff723a83d47c5b1a297281cfe46a795825c6def8446f9aa4d7753c7d044f380a1f9f7b50a635c64af503abcf3c2e7b1f3cc0651908d69378d365aa46b98de8433b1ae42ba378a6b9f62bd980e55b639a365e79df91b111e7a35f8adcab5a22db5c90dee7f05606db4ba22bccd759d49d254cf9)
(pk 9 30 0x691f714bf83d2e7774c052fe55c8ac2d7ec9d2b7f64be7c7dd5e73056369710050a8ec055e56f6e6cd190afe54950af46027780a68d7f525a0ea8d5e153b80f912ff31a5f8ed829d18f91bf6978d9ea85b4f47d0daff0bc4d4f50b9faf39aefb3cfa33f1cbf6c58f75e0ef5a3e079526ce57b7ee73316b581d47cd60f719f7b63a92e7655c62957b6dfc93996a3e7b4bc6b2f829957d9fce53dcdabdb6f38991a3d86fa8beaf06ce873b60f718670771f06c1bf298b51f1ac0f8147297e76541edb57b8a2b5c615c88e76dc11613ec361f9ae0bdec539b3a1c59b35f192f09e11c736179ce6107dbb908b8d0192a8379019d1aec554836f29ee8c3ac58be150ebf83c793a0e016f8c73e10f7369213358776c07309484c075fc69c8d1b5d52f2c2738d6db0ab643a9b613fb6ebc4dbdb8d09589bea9b62fd789e97e452a39fec93851a3d90178ae36d9d1cd9146b0b8a3a58f9c8d99cd))))
(br 111
(br 98
(pk 8 23 0xdd1caaf62d06ab4c38967e2bb7ca4297e87e0484c39d15d875a56612090c3c1cc6cd152dafbbf703b08ac30e7b55956571cc3e33ca9d87e19ca4e6ca0c6e72b2f1edfb87a0f6151f22c82e9285c7b8609aae887ad23852ae8820f1589f82d79beea35718941e6b305da896cb305ab24e1db9b6aaf61718823a2ba5214878d51d9587e34df1092a5273ea3c17f82e611255b228d94432f3741d0647ca00a41739829ab1d9a9352f15a66593f5ab3114af14a875c88bba47163e6ed5eb5b4cd94bcc2265ae60292c84fb2541e0b9d296c83e4e6b6ad6d4c222525a5fcbe66d47a4941f1af372a48ac85ded824572ac61cf3b5aaa8d236aeac6922b948a9294f2aac1b54ab6ca5e6d6bcf3aad3bf)
(br 168
(pk 8 24 0x83759062b948ef688dd0baebdf817df9688d75cca3f15c779fab3a5e51bde5ff6926ecb1577ed110e1355a472ba5ff841f258d4ef17493ae92c5adf188aec18e97e8fc43a7c1f09bc9863b1dc3e298d3d9c63ddfb19eb83826e51fa7f6c4baf4a3594294dce97e57094f693361291b247eda623e63fb73062c58a5a2dd244bf6ec1891650ac0ca3fb4cfb978d50146ba35d3f28ad161493b8ee916d0ba6cb45750c2d35fb69bed367b8d20d2cbf2b99)
(br 99
(pk 5 13 0x106798ae754b485d759ca285d6d315de63f6fa1df83e4bab)
(pk 9 35 0x7715a7b6d52a84070ed0df884e6fb59cee338f67e35418ad2b6ca076888708736cafd2fb596956f361394fca295d42e078603b19b507e52e6e985336ab59c6ac2978ac0e968d0df4b4d81db60f1d61587688ad7f3742eab65842bf05e0fbad1b6a134697fa4baa3383e659aa35419cc943b26ebf2954a61d172ff74f8f81eeb9fa68a5ff0ec23aeafb86ed14fde532c43ac585ef3d95d078fce9a597f989ba6955869eb0d529358025b6b9134fa6cf6c2eb5583e4b2ff2d0b4fb4d94b09de10e0c7ee71a4d95814baee6ea80c75df1f6e95b974ea9a4549af48bfe170a5369f558fc07c39f7568ad94da89b8fdaa52395cde96107c976920d7fa26e8fbbf3e3e7ec945cbf499b8d64aaff26e56eb0e6f4b297e22aacf65fb54bfd84ae92ccba205d3105d6a949d61f251fa6570eb4a2e433566e4b688aceba6a0fdbaa2d9461177c6523e031e94b3db0aba2fd5d85c4beb1aa566d335376029b4f9561df6b9b590d7dc9f25ab6c22b50c7ee64db451d7ab03390051693efc5a58dcc04b7cafb5506e988faba19f4403df95a10ddbf355d7516d0148e5180c451cd5d68c9eeb38f8ad2a3560057c17374ad0ec1847bf137d83cae2cf1a8674cad55561cca85c5768bbf5))))
(br 116
(pk 8 28 0x55d641ee9847e83cd21b75b5578cd653a0c7a651cbc62dd303194dd3bff0a7ccd9616eb698ceb1399227bcd0e80cdb6a66c1ca81f2ad5d1d3b9acdd151ebbba6a0addd9a515b5426d98734d96a8488560c0484673b85d6303fa265ca1ac5fea108fd47370733fcd3d9aaab758d4ee4266b18d68bbaa6e60ba2d68548a39bcc452ad149cdd505b7ae8c5a2031a9965ecc0300cfbff2ba48b9436a1c6a4200e5405ca575468300c8a65f215e53e75f)
(br 89
(pk 4 14 0xcab60719c5f2ba51a1b0a5e0f015980dad)
(br 113
(pk 8 33 0x35aa0a1b7d52b3b6dd6024b58f9e6a28c4e6ad063393c269088496020719f94394711536689453452cc8be2b8766e730e685b4ca29f1f4688aad948dd6b42e9aa396db7eac8e16cda6e7319c2d315ab3a1df873e33cf6c5f432fc9e27c699115ad2352c7b71f1ec3c31bd8eb6ca4e1d1a7e14a347e93375e0a6fc1e4b61688ce22b750c9ea1d1a68a1ea5f9ccc5a0c6a05bb60ba76bd85721b325748d4f59b75ad65)
(pk 8 32 0x6316574faff83ca315a33ad62b8d0ce46d055eab462eb41afcc8d53c47ad819cd6bbb62fd1d06293f5ba7e504f4beeac576e4431fb168d18b7d6e9d12216865d762ce32b4957d19c7b2b1f46e6c32194a9d99a723d9a8666c1e8606398fcada38373603ff85aea471d70c5ca95d27a82f633ace86339a169875ca7fe17cad6e9e951843cd2b674cd4dafc753d2f32da6579052e09eae8ebef350686c59ffea0f7298f82d47f2ca3a70c62964240924df6d497bdbd77d98b3eb75439460d51fc9bc05071abf7fc56a6dd7e60c5376e8ce6d36e8b5955b25d05e47e29b32cc66d0561d82a5e60b0e546a835fbfe5fb54568ce59dadd6c679259b2eb6dafdd05337fee98fc1eb38a5855b3ba1eb43b0a33568206310cfd61d96bfeb36b407448445))))))))
(br 134
(br 100
(br 178
(br 132
(pk 7 29 0x64a36d104477d0d8a3e5799bb562b84c3a76876ee37fdb628c1c6eb640e17bceec8f979e7c4293938a2b492d0b95a4ec5c53f62386d6a47cbacc93151a2da8f7fcfa3959b742a5a8d21355aa45a25555497da4dfc6d374e81258522bb8aa4a301169f406ff91c9e7f17d0c269f4bd664b0a81c5db8db95f9)
(br 167
(br 113
(pk 4 9 0x47a7f0f5f2e89fdff11f770d335537)
(br 119
(pk 7 18 0x6f8dd8b9fd2743b771389c6adf417aacee7f072fcefff3456eda376dc64074a959b4fe0be4ad25feff87c562f16aaca28cb5aadb446736b75e7340755a979f433f5aad2a2b91f77716c157dce67f1d9aa2d794bcdaab68b8cf81f2e5dcda7d1cf740643823efaea3eeb443bc9d2ffb89492abf1bf572f2fcbfcd1785a671d2fe6f14a7c47cda7393)
(br 116
(pk 6 21 0xe9baa8dff1d9f4046b3b87ccb559fcea567fe18069bc5c030724df74bcea952b81a7aa54a5ff03f5987448373)
(pk 9 41 0x1561d71572ad1bfbc8e443a5d0accead8bfe67995c7f4aa3976645fdda8f3417922d69fe1484cf9e655c24d62fcda574a319492fd2f47cd3cd22d697fba7315dcb007e5baead19f467293896937097d5dfeebc8a424580283ac5277b2025bbc7681171684aedd434ccb42f7e75296b4c2b94632fff174537461def0ef097fe4e28ba5e92f79a2d5851d5ba8b4d15c5a014577fcd02f149c7c04df17339baf26b0cd07bf4bc04671d9bd5d375cc2979eb2fde4529f4f2e5c4da072fcae38d5bf8d62950e32dd3997f9bd3e8f2628c72d2464a98b9b55b22fbb9a2b2ee6e3342fff30fdd9c4e5569f1ac8e0e2bbace68509794554a7d26aeefca1a222d83003a2f9aff8d27a45e659cc6b336acff7e9f1bb9ac146739bae54cd19293ae226695a0fa65f95707a2122377ec31f11526cd16b5ac720c5de6db6890cc8b7c4f315cffbf12f71179171f4afa8a472f25737e4e3aaad24418bb89addb21cdb320fb1717b45c518fb5a320608add79b1e2e7d689c01527a1c17b6cec335b1f5466dcf9b6dc14927aa2edb368b4cb3fbcd828ada319d6906f448e2b883ebd30b67dc6ddff77))))
(pk 8 30 0xbb2d52623e3207c0c2f09a3d5d0b572ee2bba2479a20e04b688f6db77145ce32908f773792d9a23eb7575cb8eb357c23e5b925b52eee31caf0a5eaf93c6c1bab1df6c7995c317c1570f53fed16dabe2f9dcab07fb16e055dc8facd56809462d6684c72daf28bb8beda2ab7f126325185eb959a55c5bac670db6b08ae7c21c7bc87dca4f1e70d1e23eb32bb2a3921df8be1dd7ee52b5bbc856d20a857be4382a03b97b66d9d6dd5fe271024e2550bf2bacd5f36f893c5efe0025cb4f5baba6b73)))
(br 184
(br 132
(pk 6 24 0x3754e228ca22f2833cdd50dec88235db9172f9171b24f8b7e3abf63cf56542f558be1ba486ca45bf5498f16e53667f15967c4e28edb23f8ca777037f7a21cd6a935ba49de7c7315)
(pk 9 33 0x169c2ef1e1b0128f1d8ae930312b8b28d2d85e058d7855f05eeee21bbf8372f8a4c78657477ab31cfd2bbca9700cae86fa88f7f668383fb6b8e48fe867c109581ddc7f66aad062a8af7e6312baaab452e3a714f0601e6bcc5f6d8ce0f430bd562ab086e97b1d3ecb23c361b83d662fb8d2da9db6ab434bdc4a7658a41bc71fe7c93574070b5bf92dccd41efb75ca2fb1caea9d5f2fddc521bfb13e063fddacc43a4dc55f37c65917e281e8b437778aaafd39b52463e1b6b4e54ff50ad2cc2958f27d2f3b07635a4b94fa66f697f1f4afc84cb7162536da5fb6e1cb7f6e7eb88ede6fb71aed3e34b5a5fc255f830eee31e931511dc54e9f0dabe7f01ed96e16fca97bf63c5ce284e52b3a8ad840c5defe01a4d6f3e01a4c54b74fd7c5e07c2d62efb01272f15fba4edc6b0a977ac4feb4f540eeddca6a8d2ffaa5d52e8557fe9374519de7c69dfe357965730aee3a9cf274cb742d92df752e1581854a7db20dca9f57c2ab1fa4cae6217eb34cb55b44c629016f))
(br 162
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 186
(pk 6 20 0x49a86d949149462b7553bff124d019f403db4bda2ff9d1fa8375a9c126c9b6acd9a7f481d9324d021d80f8cae98d8f560187c67588ae9f)
(br 194
(pk 7 28 0x2fe545f15a7ccb5ad52e27d20b916974bc76449a0e350d9ca03fee2b55af2bee516c8f872feffb347f854255f126858877f8e3f424d29f78414ff19e51715443996575c61b3b38a6b0d7d53a0f039cd4dc2f01db2da24d01e0d5f1fddc43aad0cae8a5c58c075f95c1f)
(pk 9 39 0xb9714edf969936f8be5ca8c51aff4786983c07a725acc2afe83f2fd1555680fd66ffc140b3bdc6ad8a407007cd7f0d31fd844fa03811a8ffc5d683689d7d2c155bf7a5e632ba13e3a3b72a121b8abd7569a6574439fae31acd97d9fddc7f6d639e4fd3d22568b89e7de0b1feddc8b62aa5e097f179927d1bf6e99423e8f7722e9bd5a12a8c779f659b2045f6efdba9f3ef928dfa1b11f689ddfce97ec632c8714ed44f91722e7455418ffcab328c7fb91049f0f0efdabe97ab0bc7f1b95d29c740b8f154e585e0ad7c1cdafd55a291fc29770e856b755a23fb5498543a52fb63d5a5ed1f781df7d5f18ee6d58c8736a67420159168f1959df4a5f7edd4d37bc47d5f34516b44ca9fda80fa1773a29754a31df566d19c5778d82d882b3fa5eb4a3d0b1c8e5750c3621dd53685e57031dba1fd9fd2e520ea5c374abde527f4bc97268f3ffc5b671472dcac1ee305edab30ac548fd13ed1e1638bd4fa0f014bd665a8bf95014dfeceee33f4376d99615a70ac1c25b124d)))))))
(br 178
(br 116
(pk 7 36 0x12f60a45a2effa4cae85d7141e9f2ad71bfe0f1268186c0b6c6681c74bdd98ae98b46b4931d6a638a852575babeb3259dc126cbcc515ceeda7f2be0e5da4c6b15c49bf6147761d9512692cfe6d03aaa98aeb57c5a358556e833be8c2b73)
(br 121
(pk 7 20 0xfe74dd5cc5a4e6d1396b3bf77711cf1cc7290eeda04772ba17dcc1c6e958ed4380d2f3fdfdbb8d9af33ea4d37718f15dfb2493edae2c717d859ab74790e2bb565991d1eea6c94d2f45c52e2dd4dc5f24d)
(br 115
(pk 8 31 0x15f8aaaa7c1f3963593ce33747b745aeb38f90f43ff13a69e1ef365e8f1963583fe47ea5e2edf8ffa33a15c0f89f522f5f7099a2abecd6d335c69536a5c278efb10c624b0184e2e7f0ba6f28a794bea464daaf8fe2f3f4aea7d37730aeb6a7c96d19a2b8b25ee60b5e42f0983eeaaeba67e9ad1761668a88752278dbe257793887da36e9d19c32cea7dca15e123392d1eafb7c2f315ba5195d7321c07d0b9cb4f45f68fc9a2bcd3738e5e574f6534f8a93afe6ef4c2b563ae694952359fc8e1524d1fde715cf32f1c85fc5767b0ae6233956fe5155201f4cbf628522e853373a6fa8cf23fc5f7429324b0e92693c7122e2f3ae3098be21c49a7b2ba4b9492cc7d4ea71cd3f92f08535f4f92f797127a5d5f4b78e153681)
(br 113
(pk 4 10 0x18ee275a36145c2a6d1485aee73)
(br 101
(pk 5 22 0xeeddcc870917d1ed1e2ea157db7dba5186c04eec29271b69e49355629)
(br 89
(pk 2 2 0x1ae4761)
(br 109
(pk 9 32 0x5f8ae0323b8b34674f3f9b22f15d5337ae52464d15060f9b2f221da31e6fdcc8539d490af2570afc4e917130cb73368af8e9761077c8ae66a7818741c1dd1e37b215e57eb79b8790da4a7af7df70bd525181e5e9f3f83e9bd58bf062ca958567bbf979fd3e0f88720f44e801e69224b07caebde138bf62b856da041a379a98af8297f9b2f2743353c6b0baf2743e629d71a4a45b8bfa928cd6f3a4b469f4bc2f5580fc4eba2748e972592683af3c15dc41df895cd4ddbaab3541dbef0679986fe5b2597ee641d482f29aac879792f75d829ff45cae7717f9bc6123fb347b01f3fbd8d675829cbbf4b816e56e32ff23928cfef62ba12e67903e5e960d9b45651aa59a7fd18734bcbe6e01c5e1479a977b25811fc3af784737712a04a4c2739f0a7ec793aa9149fc0721cee45a7c1fab345e4ee49ad7)
(pk 8 26 0x4b7b4fb76ba3dcd9ad13baae18be852d2fe2a9d292ea424db793e95c49a9523de5091593d2f23dec9572cb72b82f24dbf02f4adf8ffb66b2fc49b371223bc271cab4274616949d2133e3f89f97ba9fcfa773f41f3bc221cbdd307d849e7714843c253e24dfb01c2bbad3763bcba9d021d4771e740fc6793cc3a1dc72be6bad2f0af829dc96ea9f39d48761d077fce5db316631acee4b47a7cfe1dc224d14befce0bd1eab07d373baa47b36c5e1d6df9beefc8bbf8073e03926b08a51c15a3ce95f70128cfeea0fad30d56294971a153efb97))))))))
(br 194
(pk 6 22 0x1ec2be53c83b34b56ea3caeaac4149dfa7f9e6aeabebb6d9ccdbc63456ee2db432bbf89953d53e4f9685e23e369269bcdb29611d)
(br 94
(pk 8 36 0xbf0dd133fbcfd47235bba717c4bb31931ba6e32ba8324d6891c5740c2fc4af783c1f3185e51d3dd91cae96a2fb6dd311f0701e1a1214a9d3cb31557c093728ed720f56fe62d085eeb32de4de296510bec1f126cf80e5a9fcd705bde86326f148934acf37d8ae2d74c565391f0aa12afbb8a729dfc1cee752d01cae53cf8aba7f253fbdd6753bb2cde24d13ca789ec7f19addea2994bac632662da21e82b53bb1febe5fe158fe6503396de71f224fccf9d6cb0dd190b5f8c5a349b8dff28c6a4891c395ff2a7dc6ed063b169269272f1fd7647cdb09a1ebde6f4bdecbb16bba12746f0985716a13e9a5e4b11f16852c631cf45f25e3606f75bd4c6689bdbc9fa65e38fd02dff08747b3ba1221c742a2d11f126ba6652b6d)
(pk 9 29 0x5a17a4d3d0ae33d8aeab36506eb57d9a84b1cdeda91eff8a4c0753d5b1c53e30a807a3e98875d9d4fef67da58e7d5418f79a053cd23a0eff8aecbf73613795c2baa4cb28c6b32857e21ccd934bdf910cf2e37b7558a9c6b732fd4cde3b3844385e03e6aac84b5979e4cb661574e1b4f8c4f6c73780d86ef4415faac24741b7436e996a6d8f33473e9aac7b97db842bb534f9b57b9b2315bbcb096a21ccb74cf297b9aae6e06eddd379d06422f80c8e5740e93479a2b70d8be575d34ff4190a4fed0d3ee32d49343db9d7c4cd13a649d3becae8ede78d8416520934a77198d7665b45527d94ad48f5bf123c1c8e0a6ec36fdcc61b83ee99fdae5b9fdccc77d81dc6733a6061baeda2f2ca3fb68a673848da737b2125757c4c65ed4659f1d37f3968f0183e7ee1771d)))))
(br 132
(br 100
(br 184
(br 161
(br 117
(pk 8 29 0x104ca45414bda2ab15d0154380a6e15795d9f566dd5b9462292db60bb5cab622ed3ddfb1236e58f88b6a084b06f27df14b9b33d9db24d466d81e1f296e4b3ff1866349fe6e8664de5c3b3d6641d68418f065bad75ad68c6a8d2ac09cbbe1f959ecf185435bfb6d0cf643f954fff8df1925ce5df6ba0bd567d6ef546ad6bc805cbe72c3fb1cbc517ce922dd52442a4f32c370f5569a6290715833ade338c09ca87b624cd6fe7b00acc2a4f0f4fd3ecd62b6f9ee344f6e85eb0e7b3f809f8d1ee85e8f377d93fb5adbffc442b49a7f9f50b9fa02ab0f5727b72baa2f9fdb6df0b)
(pk 9 27 0xb53ccf37d8fe12178af763edc639bbcf2efc9e6524210a7afc1e9759e0471c25dcae8b5ad82e8ce2d234d54121013b873ba97992cc52ea2d4cc183f05f9c5c0827d3e6a0b057d0d7ad18a7a5d5981c1fa7bd70d41d669740b8ad8c5ad1aa12e1d1ab49cc0e97305f3434f024f625059adffc79764533c9750484529e02a91ca582bddbc90a0c965ddf95512c16867f56c4a291c9080b94ae83c56a54a31959a83a22ba7ed317b464b6e87e65be7d115725740fc5e33be9eff625d88f505e88bb8d74ad0cf1906c58e6577c866343f0f1ccd417873ba4f7fb07a9ef653703dbf3f1ce2e755dc350a7977c2e776fc8a1147e02e0e3c9fbd906f8ce6229a3e52b30492b66fa44a7b37f3dca864b3ec8b07e641b74451aacf447b1ac56ff6e1fa3c54150be9387a057e27f15090ad3740aad8d678532a07b989f1ed125cd44f3163905bd70f44a1522c04f6eac1ae46fee93c35a11bad956c09c54b8be7e01217151ead9224b2aabb1172fb7ffe4bfb21e60f7eff87907a27fc97ecfb45dfdb61bb7fd51a8520e6ee7856a101e0c93a4403bedb36dfda28fea1fa5d03c30b71fdfefbaab6682b8a2ad17ddffb6da2518e70450cd155a2280a42f34badb4307e593))
(br 159
(br 162
(pk 8 24 0xff0eddbedd56decbfeea15ef8a5c6dc2bf9308ac55b4451b664b16f0cfedde2cb34f11d677e1056618a3ab64b147c50741097c56eafca2b7cfa47a5052ea4bb37148a3fbccbe25b7509275a89751e4cad9fd26b586cb5153c9273eefa4817a2fc5c30d8853c35f138cfe86f621792b4df7e885c5c0a255e7064f24a45be1b6e8170cba546b8d6b14b75170da55be02e931537c2a4f60579ff91ae30ac6c527aef2b467d1acbf0b6e8d4fd6052dfec4bdfb38f)
(pk 9 26 0x5bc7a4dc5110596aa096b05c248e0f4490a1975276fc78258fdd37df4670d7c9ba475a886244f0aaefd9802df11280b83d815121eb8adf3ff18ebbb96b79dd9be7211ce4b0f6679e222db839b744acd0cae37f463bdd91eb5278e467a0927b6104a09dec5eb967b686920f03c24424ba7f936fa0de5413b90caeb303cef11114fa2a2e63cbb1fae61bd76faccfedb23cc58ab76944b3db5a2280bd76f94652eea55e6439310c782a5aea0bef5d9652bf897c91eb5396ec7f1b10bb85cf836498a91e564fc31da2e55f1836fa294ee4e1ba1724e2facc721e88a7ea17df08a5271b7c3e34df5c8ea8c484d077c9e5f712cf97e292a9bf044df75c0e793fe506d3e3fab0ed47d273baed564f85c20baac97bf1a47d6cb72ddf5ff6daed47c5728fd296aa0bf957248f2b475dec93c079f931091efe17aadcaa096a3937e95241e5ffb))
(br 162
(pk 9 29 0x3c9ff0564987ca03218d323d28a6cc2ea6e32f36e9e69e712d2837652df9672e798a0b2ecdb6bf6e8a78c86f371436bf27aeca5df8d09e291b5a8e52fcbb2bc3f28d718d4837952a3456afdba9f6e46c992e80f468acb5199f975f8b5c6e2a09161151c362a3654a41a585d168ce13ecedc853721f9248a96a495d8d8b5aaa4aee94a5f26f2632cf621c2f7190e486c454b8be8e1c532de76cbeb37dbcd767b2d56e6b7f14a7e91a1e2572b7d7f2ee31da5436529592f170f31dcfcba34652abf6ff15241529504b55ba188a2d574bf2ccb77fefd3e2f86c41e2926b7d690f8a823cd9c24d6dd86b7f1fbba47ea05545adfbfead8d29e85ba75c715fa7d9a35f488506327d1ade46b2e97e7d03b8eb4452fc079324d05cbbcfedf7b1cb660738c31abca8274b7dba8d338c0afbbf432fe6e0715af36e17cea34afcfddf0bc96e182b6fcaa4affdad469d5e21b396494864df931537c9e7b0a86cfee37959cba0d6e22ca82c8b245ad5991deca08a8f81c9670efe9f38e5ce32925d5d37cc8ad38dbeb32b4918dec149d95d6b456c692eb8bfe58f93c6741d9891e1c061aa0d1c83a08a1119d045bed6df8bbd5d86791f60d7e2915a58f)
(br 109
(pk 6 18 0xf72e5a9ee7ea178d278c7c5719c2f7177e82eacb8ad2a1ba17498061b8f9996e57911c1db6ea7f)
(br 177
(pk 7 25 0x14b0ced2e5baba891da1283a5df8d4bb8a025ff104b1ac6421e90df6b7078f097c9beee15a49d62a0bcc5a428915caec3794f13e762a43128dc631b1bf661ba1a25e4931e412354af284afb8ae8923981454fc718d5ac3c577a9ecfedb)
(br 122
(pk 6 20 0x1d86b0178fa5fb114670fb25861b3ef13cc04cb9f6ead980e9704a978d37d2cf92e8f2099627acdc79458c7ba2bb90dec3713f0c544bc68797ee3d4fedb)
(pk 9 30 0x3ca08d9aad5b7146406f645f4b16ba8aaafc0e2b517115e67902597071fae5627d3788a3225dae95242bb4a2b49f7d194bc4579ef845793384fdfb38f2554a2b5d5ad55bcad4033ffe6971c92d4b2652bf8028f7fe4c0e4b16acf44077712c97792fffe3b754455748f5a876555a2197724de7cc019325a4a122aa9f1149e0e11e9fbe2bbca2193058527d02e9f23cbed1956b44ad29f5a25abcd99beffba1b0a5dfe51bbddde74a4a1b5a12a4bc8380f3e6ea3cfbd4df1b117574de2083d56e2d27aa3f3facedce5491ca872d56e849f445155ff7549e9f17f885765d24376b5f655897dd1bbce0bac7ca1e0dec8e99eee2c2a148380e05d2ea491d0455d061fab260ab2c3586772195db737eccbf1b2df895642f7e5a00a94b51515a3516927090dd6e869e2ba588569ad66ab2ef376173ccd475e7caea0c77be923e95d1525dec3721786297ed0c8eb12513fbe2846e452972b0aa154b64741bbbdd519c8385c8b4915a9325dec2c4f17c35cbad6a532ddde254184a2933855d50dd24f6498587b770f72e16e2d6ee24f439f078f8d)))))))
(br 196
(br 166
(br 120
(pk 6 21 0x33c932b4b115a18754ba9d178b5a1b9be3fc779baefa338cdcd18d3137745a09696277a714647478ecee93491c9a94a77ff9c61a3ab65754385d114a31947a4d4a776b42d318fbbbd3dd06f3bf)
(pk 9 36 0x42224db8548e5aacf3cbf27dc6b597fdb83d2e32cb4cd47771788679af14fa97192d0fbd1a7dc60f437765a6394a94603e8b632a715a25b70a85acf9f41f9e7596acec48f6ba039760b5a91c2ab323f8a18097bcfb3f078123dbe5feb7431f86a5beedfcf70a8d5529bacefb435cbbba8c52f25835772aaad88a5182ab1fbe4716b74c6951defcd1f1079f4aeacc73ff34635a6bd668ecd0bbfe1558b04b88b48fd1456d6e9528c8e22acc8fe39e5a95d195f85ad74060c5fdd9dde69f0ac0aa96f9a9c62dd23b2d3bb0aaccbbe2bf38bbe6fbdeb318ad4a2dbe95db107d04b723d0f3d627b0138ffca2dcb93e16152defc97a09d83a3b12d16c3759854df1ef3e7ccf50619a34fffc86ffaba631ed0c413fe86761b88f8632574e5f779a90c3bdfe1c155c9b4df863b3dc7fe1d3886043a5750fed3e5214fc606fc7fe3d4ebf3fa527c9f3752f1e5741e6a85c3add3207df8070486a861064b18ebba3716b970177ee1756945c4aa50bf1ea915d8303cc8c70b90152e8e19c123f437b0a502aeb0498457e2ba92c63f150e8d69c023a1b8ca9c1edf54baa291ffbc07baa93becbfd5d437b2471d4baa775b193))
(br 176
(pk 9 30 0x1ff16a12bb0d92caebade652ae68b635f94052ce18ffaba0b1681de7ad3ca18cadcad01c5e3876de8a01ea5baed0e490dd5ba5764c05a963d6b719fdba1b2ba525ac4114adc0e2f9629632bb79ba9ddc38298f9371a5c1e1bdf15a2447a6edf9337e945a47f1715e541598a8f7b63c8096a527fde3e51aefc9d76ed187fa485eb31f77c577744515d4721995c90e0891f61cff4a52ed8ea6e95a326588248a0282f7dad37e5c958f3f91e4cb101490bd8157686eab92b24969dc86b90bc87c658b6f10ffd8f96da127997498a4eb2402ffc521c49d0be931042500bdb8b4ba5fe1fee907e6b38f07856e95d7e51164997f6984b8ffb12cf6b34dc4a6a47be804b47bb7004d45a7df2056ccae1f4ef1e2d79848ee0236294863c52395ba4f89e5677638d66f69bb9403e4ee955b9fc2f16aec3684a39bf1201e9412838bf1e775ba25667ae36e300ef8e34bb614cdc2dbb3c85a709212f3e70c47716ad9772ab33fbcadd12b5cf)
(br 214
(pk 0 0 0x0)
(br 188
(pk 6 21 0x3be122fb6927922b0d87f728b99e1e1fed94f0c3732def077c25bc4a369a90ba4f182c93630acc95d)
(br 180
(br 161
(pk 8 28 0x1ba3172c98e9faf5d0cfe0b5d877de18759c1e0419a55a9d4334a867e83ca5f79fd9ee531671a5c19ba2a01a1c7fd6be6004e8a5835ffdc98c854fa4b3911415c2bc99d5f95d5184ba5f21bfe64bfb1e72675c60705f8bfee4de506e3975d4717baf78124dcafb257cdb648855e57f82abf0f0ca0df45fb5b26f31142a7d1c95d5284a515eccffb5af782d2683798559e575671e1089be3e9bf2a6ca6e32741ecf3f4371f8bcfef797f94ba379b700adc85b6155f96e2f1b3d71ff3c8fd6a182ccfdf0fc3c0f61106dba8604ae81e5754bde191577)
(pk 8 30 0x2ce897145b97f6779c7ab62ba8fae4640eb3fef6fbae2def3ba0c3649d6aa5e6ae861c8f1caae8cdffb223ece8300bd2f14a51a641c0514b1e8495931fd265699fc57602dbf4abb03edd7367f62f80042fee0e3d6e1daba0f4b86dc68923c32d67e1bb674dda34190ba2b956a012552232175061e869a3d2e8905bce4d6657441c79671947810d355a238ba019723dfae110c3a4cf7cdc75c95ddeb217d69cafe23dd71941acd0937e2b6e940cffd12df2ba974fa2b87aa9715b693675fbb8411cadf7bc5e7ed9cee31eb456b46e2b89fd276e72a0c56a25c48465d151e52c9c0524d2ee4d71acdbe75077292647d2adce2de77208badf9d7afece34ba3c0918c5719f78168f930ce81ebec763f5fb3e942b8e95deb0e83f921b7c6e15))
(pk 9 32 0x318aedb18c1acad25c9a75ba36c7ab678fa1725d29e7870ae9d12930dc2a2942e1927a8a56d44a3dff7aeb5ae51753c9c93e781adb45e8ba1a4d4f6e793b0ae4a52b3d1e931f69cc60b0abfe896da1a2fbe36f192a3e9c3e7a4e6da521a123d6aa93ba6e05b7a8205c5c953af315a79dd9be6d1ae4cffb3e9c05d2adf5a56d0de6cf25a4d2e99e57e21bc0b3cb5f267f18fd7ee1792fd92a7dd28bbc95b6b5ae4ee152cfc5c6644744bd75050dc649855b43c6f6eb7b8d2e5089bbc5d3a492de6b975037dd72bc99d0ba2283c2b6125aae62e1d070415d4b53ada10bfe78e567d280dd4be190669cc6ad9fc76e1cdab972d2c78a522f26b93b0cf3e28d6d385eeef1545f54a49254a3a033ea3d09096d6ff68fd916a323675471bf1e5fd38e4a32d5e6a93ea1366890ae6f23a494f4a2a192d2245ae78545777177f62b92cfe1fe47b79ddd477a483d9ee336f1117a7239b54a2b6dc52c5dc57eef31adc58deb523fad9e473eedc1e12fae12426a7c9f95d))))))
(br 166
(br 176
(pk 8 25 0x5b92eccb54dde64702d35af5e188a31058d74168dd92c4bdf0ceb51dcb8eb0f890dd486972679a82ff8ed097712f0d0957401f99dc268c9e697ba4986a155a0cbadc973b2ec4d1df8bd88e16b2fe657493dd3db445ab33bb884d022cca093c293b598cc30077f765e94320ee9403267d192229649cbb2e17c8a1b598b47e7771151ddadeb7aef784d1587a7644a37cd6257453b1516a6a58c98ad0be3b9dc359b8962049b82d8c151cb872415433f2220b3ae5a1630ced30f6e38444146b97754ec9d7434b6ad27312a94ab4d42de8a833f7cf38d99bf6e0bb2608acfeb1dec43fdc5778e580baa2567a4eb318b4652f6148765de174524bdf168fdad1f682e2834f8f)
(pk 9 30 0x2830dddf4e36df754295de358316533dc7a31f10e9c6b7eeb300e8fcc8ba0b877f500a2c7479b7cb55284d4359d3ba9ef03f653f194e1e33e3ccf0149d3afcdf3ab3238550c1e849f81e1ef160ee932ba1b92fcdba7b2383d06f780949d5e31ee1bbbe1703bf5404ef0ff20e17d1855673ae2b51f0dc1ee2c3d5fa4dfa7bd275ade6eacf4241f623cedc33d41e5a15d1bd183b73bc2abf716b3713aeb13ace8764cbf1b91d765ca3c8e83719915d2d1ec08321fe1e949fa8268e1235e28fb753a9cf3d0ca475414242ff16479f8e6e2c3d7dd294b621b8b4727647b7c1e85c22aba86739235a1bbf1d42ed1418eca31bae924c19070c8f471bae94347bae7d750dbdb463f588360326bd68aae8cf672c04a47b3f6891f7e9219353e83ddc60907a191e4c240f432d3aaee822123f492395d726bd85369155dde1d9ecd6a09fa3afb15b8e947316bcdf7672e5394647717520e4c960ec0c7aec2b6dd690dca9bf3ae869e0109ebf2bb3724d06349f4df9273a0cdfb469e1bc2e523edd6171deaaad0d9d4b470ed935a823503e4b191e0d5ad2395dea0706e9ca7f337e5c85c3cd194bd8bfdfa75f7791e76759ac94cb))
(br 178
(pk 9 28 0x44a948e3bc1e32d1b8d261781c96134134791e8fa2f3a3b37cbe038f0777c77b8b07a248e3b17faa5c2a03917d6ac3b94c59451cad7ba042bd6c93bb689e6b5df875f5667bc656a1d199503fc9dc7d1949b8707b8def68edc2d45ecf1b7530294ad6bebc80c785a80f547d6eacd6b2d54aa3e7999df1272ab5ab67d5996adb1f65d76d11179432362d7c9e6ee0bde4faf79dc1e1b47dbfdd380be4de6e53b2415e9d124b79909b34bae37505e2d529b527b714ed14063b79acc2eaad16baadf46006fdb56f1e16bcbaf10ae52c7a12c61596e5247d299036da6ed39dd080114922d19fc6ba7dd25a485d1975432131e6344c9bd8df0b406b35adad0fa7ef2d293c43e69768c7966573896a360ddd9e7091d7773c99db4a586322c695568d64f688ad1968dd44a921342f16bac024bfacda7d1691c59be8b7c8d64f0ba7ebcd2643d6a24a5d18f38a256a7f24dc579338f34b7668bb9e573093a2e4f71ea5158be478daec49e3de5d5b4d622faed722586db296123cc254b6b084360212c38f3fb6f4652bccdbb3fbcf3463279ebb79f)
(br 176
(pk 8 25 0x219c60e7f59a8203d291fad01fc86c2549fe69526d1a4f9a6ef252a78c89f0956e194b6627d04f656a59b45d72d61ea48de77ad129d3c9c6fba5498955d0912ba5a86d6604ce03ad65a72a4c8e1d4f16a4b44d16b5e6180c37764ba9bb8c573cfd9b2339d716b461adca6a2558dba24792e61b8b589d2edbc56db259fccb497ae1de37513cd620875064a1be27b0a8f22d2bbfbae5e6d14994a56ba9fc3fc3d4bb46168a826bab6deb87a659faf526a4eb31d17ceba5cfee592491a9ac42a550405cabb4256e8f7516b8a48d53c0aa787ab17d2228e4e58ea4ebb16f27aa5c97a5297c875a25a1bdf6d)
(pk 9 27 0x72bf92c5696a9315d1e424191f2eb3b8926741dfbdfbf29c57f9200beff62d97f90cdce54b9693ab3b7512dbd190c756717dbfd7e0ecd7cadd2fedd12672fd245576f27d94b2e86b30bcdf932dd2c0c38ba05fd26f20cd239cdc43a38f0fa74b4c323bf8df421d4315aadb8aff25cae7f0e995ff14178aa78f32e3702f348a4e5c7b98add15ff07b7c362cdcf6c72b696afe49a4baedd05f148c9f4450dc7df845b721ababb797b254673d877e4f3370786e150da82e2c6bd53c9cbf620a34674e117f4910524e3c2c649347bccb51959a4905c4f63de756b59dd8776c1e1b020d1c785946478e874cd28028bab66c9d93009f74a3b2ba0890c0cb38af7e24fec1cf67df13fe4f549efc925ca8f0ab5a4b23cec3717c4f86033daba25ceacdcb762785eb3418e894f67f68edca41b3f603cb855e4fb72854e960544bd78b9be061b8be7b295048b493588929db424fb0f85c134e203c7acd0b92c5f44aed6e7b2923d961074639b78f6fe0f36894778d622d56e7f7fdb68495d58a172d0256ec99066b53e3c373dace4735a434f5748601e2967d9a34fb309fbe6c9241cf633db87566b739dd92abb5bf9292dcffa28922c5ab136f5))))))
(br 121
(br 166
(br 119
(pk 8 24 0x1735b5fa0de77fdc4c87f2a472f77759c132d2e4ecdf192b0efff194faba1597f2a7fd5d713b24ffbd8145758c6408aeb7c3b35d59e632b391c2c0d7373ce167d4a8c9be7e9eff8d247710dc670aaae4c558a436644735a4ce61daba6323e5faac7e3581532da6ee3b38b3e1d958c4bfe223d0403076625005733e737995d15d15bcc06637101290f4263f3ea4d417b0b42a2b798ef0603239b6dc4fbecae87a05260b758d6b75057ed9)
(br 161
(pk 8 30 0x3203f75dc26fa356c1f3ea8d66fa5829ccd94a87abb5491f2ec48995f810cfd83d3bafd5d0dd23fa3012b3549d2bf7b2a08a847dd359b74aebec269bffc0f576bf02b3098d6b77df9807e8c26eef374e1219a50ee09946153545afd79dbc197f2668cf36f8e94014a7bbd3de5dc60b75bf0d91154c2d8ad724252a2e80a9aefc17c512e6b62c5a658376ba09dee02e87e057ee3778a50b9961f03c7a079526b5317e3d3f38a07bbbcc078adfa956e424fd7bcdc3516635bf3bbce15244c93705882330aa5316798a7fe19833cf053ee54208cdb8664c13a903df74103e14cdfa92e20e6e52a606b9ff7e45937b5b057fd527e04c3e1b8d63afb4a86ca63d7e873d6adc4d03e5ff9dd896c558a104930f09a3abb52976fa3f7d814f)
(pk 9 28 0x678eadc776010f3744c390999c3a6b214a416d5cf804c45581bf00f59c7412cc0d0614aec2d3abf771df8a94ddb749805f6ada7d2a850986e7307820bce1346b5f9dc4a13bbdf505095280c77b74193fc5273704c857fcfbe701a4c8ef6456329e25dc5670fee4e86e4b8fc849939a7c6c1e8b08fa0dbab706efd413ba4c23b5b76a549cbbd8642140a4e5dc5413bab6b17548b42524762d193a7b32e171a34f6f8df498ccb9f647c568ceb39d1dc0d4a63712f8049716a7bbd71b0c97c7b148be2698b4f8c5d6a0afc2388e03111b28347dff424bff64e2ee1d4ac2dd823f2e823e716357721dd53762ea0c9222fce9e4282d0268ddd528308b7f66598f7146555e738bf6716089046e42e8bfbe0ad1dbe8511eee6e177be399d27a7c23ef60df3c56c29d5a3eb3bcefb0188a71f22d0445fdd11dbaa0db8dab76f952664fa8b910a9f2e5499398ac6d4a931e6b913e1436a0b8d4a51cb8c85ff2e47cbe11f63711deccc58a847c7e8d647107a877ab71682848664d3e6fa79d464a4261ea955d)))
(br 178
(pk 9 26 0xa2874a7a514b2264514844514ce47c2667dda7cb1e24be4d6e18d0a79e552625dbb8526465e775ba7d77f487d54f9c1427a9fc913be0f1ba9e77422d5ee17a7c47e6e194a8c59dca4e34f078758d3e890a93f9e4a8a7ec630713c3d15b69f6063e89ec5f90ca2431c7fd3c42d4bcc523f8d9966321e91e94df0d8eb3d4e0f7ece2a53376046384889df294b30113cc9e77749a956fbe743bef8adc48eda1303b3ca55b0bae35f70f5beab7fcf3a6effb7695762288614a34ba79d1eee7de791e51dbd381dea4bef852334e894f23aad2ed48d145a6713d66e5114a37fcee0355ba89f6e33b8a248e1e7ddf114694dc0651b748e637fd6679874cdda5d29e95c42b6d2fb8cfd866dc1e79c1d9fe462926c632f62ed16ea8503ac52493be1784d5b3db75f6f34ba5420d394f9e6fc9876261229c65c69e8f1f73c040e6315bf)
(br 184
(pk 9 34 0x1cd2752519bf6e9745cf61b4923b8b3d1253c7b8d0979a5e011911c64e6dfea63bb1d815e8d41497291c2ae28917d7bbcc77521e5148f1be9e7d5c95d012255bd383dc467db9cd66fa1b5d88215f282dba03376dcc619f3a2e4744a4b3cdf1ba5c85f29e02caea7b3e4ce2f137c1e328923a499f094bbbf51692ba7a45f5ac72bb31a5d3d4b413d76fb8c084fa70107854c61077caea82476ea3d128ba4b8f98ec2569fa8e776848fd0f0128dad17cc627c9b8b3c1efc2f0bf56cdeb74dc4abba75594eeee2632904a53ca59caa12a0836052f2cc1724b9cf17c2d1c7be6f58a82630a46cb992e22f9e40fca719d96e4a72bce177e7197c78079356d727d6b59e35a82b73ba5ee3171befaa1c0e4177fde603115d55672bb9e6dcf3ca96e93a915a33804d3864952f5745fa5c5f2ba250120b4931995bb8aec774bf60a835d4d3a9476e56785e59a9fedfc8f53806947a3d86cc632e9a4d121e8541edf2baa59f)
(br 214
(pk 6 20 0xe3ea8f17d913b93cf2c888ef633c67dd318b152ba8ba24ab2b026cf8e991ea364bfe93e90f3edd6fc8f5da4d670788fb8f3d4e53)
(pk 9 31 0x12a166fbb3a5ff49a95e566e2b0e14fbce83d2b3df30e1fced39bf7dcfb352efa9963c8f55d1d83a0bdf6e949b871d948ac6abee6595d757e9260e1d82fc8bde1f078525744d38e78543acfe329dec9311eecf6856d0f79e62de4f274ae91e2a1ddf3cb7fec6fe8f223b86d911d4495d0a8172226789b273e27a973a1b7519d6713fca24f22a574e37fcfe1571325db8d984f7f712d0a5c42a6efddb97e950a81d85fca540e35bbab125fc375b9c7a9aa8919d6755857220e95d29158ce354dcb32d23e35a51b7f86ceb745a14dfa5512151583cdeea1f0e8c94680a33addff36aac8e15719309e735b86d662d59efd123389f061511f1a9b7460f5ecbf71752ef8d7dd520302d912ffcc29850a4ca27ce645766711cf39d47cf89e2920c8ff3f19302cbf4f4486c0fe414aa445798b557f6323a33ace2b57401aeca5d4ae9f73e0fa7a2bdf3cbec5f6e93d26e32bb4a59bcdca8b81de576934f4569523e1509fbea5710aa5b2ba9b93d2b11f42ef298707d7e6f6d27d4af2bf15bd811121b11eed67719f71e57409765a153ab685e1b83c47d4139cbce2c6a23f0963)))))
(br 116
(br 102
(pk 0 0 0x0)
(br 70
(pk 7 20 0x2351c4b9a88f4a46a8c52b7ccb0bca697e57f11c772231e88fe1606ec6b0d4e5bcadc954774cbbd19e8098c63470095df6f644549bceed1e855b83cae8d6522ed4685478b56fd624c0bed4a061521)
(br 109
(pk 9 32 0x2a6ac09aea57b31a54c24da025ef082646bf28ea04ae0b2ac1c01eaf65bae397804a5ab67e44198d31d888490ccc6ad2ea81cd76fa95cadb3fa999138ccad22b9b4dda5679f8ea6b81eb11cd7234fc1646c33fb22961fb3d2f5292f913ac699c7a4a51f95da285cd7299963500c6a1225a725e1f813966bbd90d9aa1042d2bd5b47c872f9c0a85c632094c1607009ab3d099e8160658c3756497f6d957261065ca6a702f2a5688e3ab27b72e519cda8b8959e2aaa53ffb08e23812ac032f0decc69966ff282c0eeb35c6df2db1b5fc6fb6f188d023969464fcd742ef6509a77b14a7e6a9b2634959ca63764f5644fe85cd61e6743634667748d4b790cd3891d6888e8c16e50392fce0c9d753d95ceb9e75a1c3d3e6f3ffc339bb53a2043740a4997fd4a22a4d6ff6319aca4928d14b9825d28c8d429fb03852fbcf0fdb4bfc3a6d2d07e3ab4bec6b560b318ad3dbee4f6c42b05a98c6cb0fd7ddec08d62f0fe6aa5d4b8db4af3b8dff023529b223a3053f299ae86b323ace97caa1252fd8179fbeec4025a14e88d67331)
(pk 7 18 0x8d11d8c8d1e810a91a6a0114e886a9794da3d511b258b07e522f1cdeda33214b476c15db617a5e06c4751d326b11e7e2960a659edca9745c065740ecf369ce7a2498c976946908d48f9204c92b2f23b6c5542a6d45d9f5631))))
(br 115
(br 94
(br 109
(pk 7 20 0x149ba51a55ff21f98cbce7e15df6d73ee7cc6926f9579eda25e7c9799645eec69cbd4297da48d4919518afc64dfa56b457dd3757f2f374574bda35ff9bfe75a24327af307c174e07fa9963514ad146cdd8cd16eafbcf94ea64346bed0156b0198d0a20a7c4c394b4f13c52ea8d19237ec8b37694c66b67c1a9b496f37579e9f9526224dca554c694b7e754b1947)
(br 104
(pk 8 22 0x8f03b6dba47449f65757e68a523507c6fc7c3d1df52d875048fbbfd5b2ba353ce1f1aedf8979bed9d322d1b2c0f4aea95ebb6c98707345d21dbf2925bab0b92e3f90ebee0f2fb838fa967daba4df8b1a8ff5265cf4954787a4b7160f27a52a968e9c1ce45a30bc8bd39f652a64379a3c8e8968d3f9e258aea17a9bf2e514bee7e9873f856ba5c58859fe297525a3cfecfa71fd7e6a7ded99623b755b44a9562971a95d3798e7c8f1e89924a73f6d91dc5b4191dda7d18d4ae99e873e635f8a89616b4b9705878e8ec7e21cfa8f12e1e3fbf37c3d29c32ffa8264bfb27ca33eb742a0b5a50bbaaeabf0788709b189bb1a7cbfdd5969aaaa9ca45ff521883ea1fe90753ea75fa8a6a04d963aa758a4be97512efb97faa46a5314b458d)
(pk 8 21 0x748ee9877aafc7e0f3da24390e7fe42478f1d38f8d223b4cd11d4fb46473cf2f549460f6d8f6ff2e8ade88e7cc36cfa1b228d1518a51ba95c5fa947426d39a3489bf4a1ed39915741e659fdd53e42f4e0fbf099d97bd3e65bac68a73f4f89a6f8eb193ef7ba1234ea28e9c68a574d2a83dd4bb4ec8a1b452c1e8e859d33cea77dab61e948290b133d97f1a4680635ffcbc4684d064898e5dd335d259f745c63c3a752173a5fd3949bf2a7b0c174477694da69615a1653a95221f89b895c315ed1ca53ded99)))
(br 64
(pk 8 37 0x65c454d5a214de74feefc8437c290b9885fc8980a75ca9861506ba929a16cfe7e6589b22539d1077e5ac4d2a659fcc8c7a942ac6fa4628877f521089e7953912fc543710b983768af79fc158332e6e25efcd53c3cd1ff64b059a295d4f6da1b8ba91d12cfb10d653eb0523a9e326341b8a242a5321c51a2e78f87ab907d38a57b8ede67ddb82c7ef55da3c4f4b7fc4f030ab8b3c6735c8e26eb398e8d2c8f540a5174f1d479ae86897fc8e037119cfc47a79bdd627d5affaed6ee2c8fd8df06cf39a1717976e289758d5ec32bb318d6ac84b6a7d2f)
(br 178
(pk 9 29 0x234fb86cf36a029fc47beb5a8d23e120fa723d52748e891f6dc47469886b0d71a21cdda931446efdf73aa9d090780dba6d28d4b5b29d1b0c116c0e51b8a248e0f0191f1a267da957647424c49bbecbf0f427afce368aa79ece3569f0260fbfa70bcc54f53e469d04cdde85b25ead2ff2247432fc55c4d6d2b6d3cfe7b55994bdff19cd91d74e29c6a8ab5a888d76b77e1ee892ad4b0db7e3d4f1d4cb644b2113d94e2f9ae891d7fcc1756c2a29759b2a93142d8ce09ecf1489ba91c068955bff7f3722789116d3431971497992c523a1a647b74f9fcae1c7ce53a446bbf4911b37eb4b9ecd14d90aed7448c68e426a52f7bc06f31905559b8d66d6b5e6633aea70d553f16e8aeabec6b2d7b4dae98a294f082e2df3235d7b1aeb45bf4bcbf5146bad94fc78bbe0291e3dcbf38784addedf7583df6f31de68ab77556b128f664c5bee4697bd397fba6265db6442235cce2798a6e294f887174fe15d1)
(br 204
(pk 5 24 0xb8bbcd093192d9e574d719436d917e50a9f652ffb8b6ef44b04aec8e7dc1a5eab)
(br 214
(pk 7 34 0x14f09eafd431ae35ca4203c3e159297dfbade653711d9bcc515c4a635580ed3c2a99bf4335dba5afcd56ff97e06bb13fb10cf56edb3db3cda7160f1f71e421523898d7e53ae78d779b697f0c6119e826a623f588ede53ed92ec618744ba7a207dbf4c64ac34f42a9e9744f7a48e0329e346b609bf1a52f5b857bb11f6c6760a26e67db44e68f0a85d5bba68d6c97dceb229f)
(br 90
(pk 7 41 0xf389ec6fddef129bd9135c2683d0d7dcfa9fef5d27314767e8d61efd84d0795d52946e2d6b9b6c74896ebf9528f44b3c6b6da5a0c2aff8268e47aa4c875a2cf3990e3954add74dff12fdb6d067fa713c3e7d95cf3a48ce45a2424b9aa4de7f6db891d0cc637efc37b5a7a250627d42971fa4f63fb6952d92a65e5481a7dd6ab)
(br 92
(pk 7 22 0xe234a7c32ba4b68aadf77e315b94e9ce2b74bb3740515d852126a7f14912148a7f615b24c66b46e93bcf7e154f035a72bb7e7f0f4f6470aa265c25a7c2d8986a6afd2109bf35d3164b3f8a5d35bb8a6e26d904bb7e896b43d2ba3b8489cbc92da60975d3eeb)
(br 76
(pk 5 13 0x9c19923a16c8d1579b7576ab1a31ad518a6eeb)
(br 103
(pk 7 22 0x8f3443283369aa3b1eab5d300e6d8f54a7df909db26ecb4482b6fdae0a6ffcc2a27a22fe5fc1bccd74f9b5555bfcc5e8996ab43ddb69bbe9444c53f854ce418c9b4dec89cd014d7078a5b61ee9ba7d113f855b2ab)
(br 196
(pk 5 14 0xeb20baa636fccb3c62355553d2c14bf6f36a7d37)
(br 58
(pk 5 15 0x1825ad23dab0675cbfeb14922dd3142a3529edc8d9b9e7769f)
(br 52
(pk 8 28 0x20dd48d21baa54a3a93aed368ba646cdcc504dfdf48e9a275f3854838d56cc225fe6ebf98b3cf3705f8d7d2a7e92927aea6f529ccfa519fc4398a315a476f74f15283296d9bcfe310d18d4f74c4c3dcc229752c13bb2dcce5b9a8877eeadb44a3d91468ce3b090976d9bd3efd9e3a9e9ccfebb35cd135470d5bfeb375b45fa7d3b8a658ec8b1d54a3d263576c89bdb67f431a37e4b4248ebb379fc6bd4151abae33867099d5f576975d31ab548d29d3db4278a5d635915d9ae86065ff587c356ddec4f7d23a0f94647759d74267dff)
(br 176
(pk 5 18 0xdf7ae8ab45d5555f491cf3c7a19aea7b04862eb946eb25bfebb)
(pk 9 31 0x290030f316bdc97634f3a7091308e26d747483ea09d5528c4f4b13eecebbfeeb20c3c0e032395d31a4ae5be3b9391e68c199e9e3b31f525dfb3ab6805ddbbcd74c61bb965b1d87cf4baa86fb973ef6c359d0d504d3c2e9f635022aaa526da5d276f3a9ae94e8d3ae78553ceb9b475d629e989ec51d4f8f899a44f13c371298d24d74eb98a34c6b9b237e130e267bca53c87026476e83cc532b775b6c526d39bd892a54f1e9b71a5ad28c2affa259e475db6c533d3f94e31663448bfd59137a188d4f5f97e654e628ce312917e43634f378ce05106522688d4f1e84f29db2fd1b6906a2fa7a1b6cdec89fce6fb530be6de2c778e53fa79bb4e6ba248e7d9cc0c64fbdb12eae9ae1525e9c8e8574e0c3d36c070c4c1ef58d5190a4e2a344cc64b9d8fbe67f449b662e9a79b485fac4444dbb24d609b3c5229efd9e13477a171d35d244fb7fb1fdb413dd75cf5ff0c6d1bf1abac673152e80d2c79d568e91cc62b6fda2dd758ce6bdd826326daefabd8bf468e5b63a653d3198a3b18a6eeb68bce13521489b8c8c6523b10f2ecf1be9e279d19d4fd4eef45877f6251de759241c347c69bcf646b9a7a7f7ffe9))))))))))))))
(br 109
(br 166
(br 161
(pk 7 24 0x28221472ee79cdf7cea437b589527e1fcdc771d7985ace5f96c241aefcfe12b58d474bbc05dc6a943528a4a60b4f15252e61ae97f34245a09a7973bea55050fec7da1bbb8c7eb1f7884df9aa3d9a0eb5376ebccfa6b8a46a4a2786e86ea9ec167d6f894522aa31759cd2aa51916aa7fe979d5ff317a25281)
(pk 9 29 0x35ce34b2ccf625bed7bb5ddcb3a130cb36c83743a097bcbc25bbcdc43a0a381368c1f7fd626a98c65e775a827b59c772dab12e7c45213666ca5e3b9df32cdfa19eb3b5c35e7d620fb3c7efb4959d2cdaf3d5b8d110a4cb862d11f8a85c8b3ece8c812146b1ae0e48251e8c0a08accf62d5ac67749159d6e1dc523f36c285d59d6e7dd4f9bfe79c2416bb80ad2f79ae29e286a99a0a949f35a1d58417e8977c47d126e9e35c1b19715ec8b4e635e137e4585274bfe312cd747212f3278a57bc32a426867b3bb74fd7dbce8216cf85601854442e807ad0d671afe635e122d1d0ed044523bfe28db25543b8d8c88aa3e458ac05e725a1eb4324b18f80e887694df1f6d76fbdea0b449e0f8d74267c6c45238ac5223f9c79bba14054ad13a6057bd2785c35d1d16425e7114a351f15a146e55514aacab3f873797282470194c565cbb9fad127897589dce87c32473eae5222911d67b70dc4246dec504cb44eeb7df2588e19b70dcf6a092f74364c91dec93d6ebf4a909d13478d9966169ef46b1491beef7e9ba5ed68ad75c289f149f6cc0f5))
(br 178
(br 120
(pk 8 26 0x490d7549deadd4324b3cfe64a86d3c955dedf2bb74555e74aad63ab1f0aed50cbe3e60b93f04857979173df5a70f74e0e105cea39e6a716b68d13afb36a9cefbfefc3297689e7ba2d52b892d2f23acf8cbdc724f3bacd2fd18eecf1a5f4a54eb8b4d50ad4f18a7cd917479d2de6a92a417d5a5d4ad12b9c7ba97a7dd5bfc2ecdc0aefe9cd7432fd464701d2c33f64be7af310e530d753dfbe8eed17b4f8a91ad574e474ff5eb)
(pk 9 29 0xb7048dba7c9fe5e707a5ae8f9d232047d773fa5e7901e23ee895605ce9ec965af3c67f9862dcbf429f7ca19dc04ea7d2f679efaa5cbf03e134f46b148962f7b23ebba180ff62b5563eca9a26479fb6c8294aa7e8c128bf3defb779d2f016b69c3e8c8aad3808ab32137752ef388a0151b89bafe7da5d28e91486d68cfb7f6e972df2242e7b6cf202938cd397fc6428cbb92bf63e8ce89e65f660e813d9e6fd2eb354a3b3fec555c42681c0651b6ca74b33ee50c4a2b4ba5ef2a71d13465e3ec0a54fee51794ee505e56fa72a9fce5873d9ddb48e0168ae50c56932e7de4401fcd66f380de4faa1cee5191d0d2ab4b22ab25819f0acda863df909a4fbfbac9f774bb45910af4e9b88abf28d6ea90ba724445203a15b457be0b5b51725aad911c8a44a368e7452ec6d7))
(br 184
(pk 9 29 0x79c7349e18c8e766358ff2487c45061a39adf23983909d1283c53ba14fd10f3c913b88a8579c6ec28572b71d3b899f092ff0593d72939aa7da938785b32d7a2f22fdc6b373b71cc73a74283a5c5fb46cc0e0aa79b3246fe15e7434bef842614d42e8eefcfa0cbc15d39924b1f50848cb881caea0e092787f1b53941df1ce122a82c0e51d49e6cc6a22a5d0a77f30fa73a723bcce90d953c6d1292ae94df53813cb5c2f1e3e92b33cf128356791b06cf1f431aa825f92d38f3c65e53e89beb315ad1ad6228dfb7a779c0df9d05c479bf6b9e72fcf1536ee2358d70bf750de768dff1052f2dfcd09950e95fb5c2c5bd382d413255d280b6ba5c6a037927882dd7181fb1a30b4cb0d4ae15c4917dbcedb5871fee40b1ccdc7f5191c03b2e18faf3c44954bcf1952b8dd4de979f)
(pk 9 31 0x2b3f8fe4f5078ba81d27dbb7f9f48e07f2523ee89c55fc92fda30901dae5bbed911a9b4f20b7fab0a509d182b498639bfbd872f3831ae41fab6d86c7a5207c7d3afe33fa8acdf3adb4b8a4579f3d8522bd393e0f3caee8f4a5d4624b3d839914f9ec659fad1ca7f59c5aa732def22d2edb7515d62766e59f1388ad9ebf6d13e769432912393e3fb462bbcb6c518f6369a82cc176457e953923a4f9f566f45da2a7714b8a496d70574768acde71692dd41cb5c52f392d4f9ef38631b7f8c4abfacd72976dba9916f1afbea71d430d74b54b894882e319fb0eaff5617922f3a18526f0f5ae35e7a0f91dc6a6043ce0bcf6b922b0e4752b75919f02051b5eae7e19f464574b92c7281fb2c3a9789f77ee327fa8873ed4c03a2a712a12a09ce5e27873b745de74bcfa076d91c5665b45bfc369713e17ca8236c913f466b))))
(br 119
(br 162
(pk 5 14 0x7913bf60517dad0bc26827066d4f8c66b0269f4131567)
(br 166
(pk 7 18 0x1d8399f3a9491c6d21fdd2810a6ce7d9ac293ec726b770daee43a57bda3848269f344d741218ae223598ca42a8692a08b54a3968956d527e5f0642468db4529741f4267cf648fa275a0bd80f84efcc69f168a5064a3a41f51f32d6b5048b12b8da264bf419ae9d716be9316d1be83ff38a40413861b1d3d71ae7c1fa4cffbcfb1874f)
(pk 9 27 0xdbe474fb3f3b8a41c36718ff3d561c7f67fe487c39c72707cde433a4e9ecbd856fcfe7925cf80f97e74eeab5870a84d9e7e7f9b93735c1f4faac2b910da7735d06953eaad67fb319fccb3653e7b178ee8337b22b0e65854fe6d3d8ea7cc7a33ad04da656c4d21bec363b1e3edb3e49bee25b2dc61507cf66f18b6b8adc591dd50f3cde0f8a46b8d8eaab9f6d3db8cfc1489a438fb3f58b9395b35c39573f75b3a40e291d89a5cd88be659f70c2a0fb8ccfe2f224f8478756339b5e4fd3a33c1d2ab33685552deb8ee053ce24b5d2d8eb8d2f42eb1ad87f0c22d80b655b7df8c8bcff6471d0ed4a07861b2afd721904fb7489efdd9cda71f92e4415add57938ade17a2e1b24d58ad0c52d7322107cecb0e87c2a2d73ef6c60850d2d7f9e6f318c7c6260402319d750dc41790aacef5cf66418b62e1d250c2f099f8c59e9a34a251b6223905e7439ab33ddc7d321cb7a5ea0b229f848ad8269dcded72797df45c63a991e335c1d175c9be1fd9f4cfb383ffb646124332659f7410dc2a7b53)))
(pk 8 26 0x6d2b87435e7df643e332cf653098deb3a58967b15fc8c8139d285993dabe42a4aa59ae32927da92dd0ba4b2253419fc9613214f809afa2098fe14bf0aa7c75e5dcbf559687348acfd435c4bab316b31de198c8b1db72789fd48e2f80c683192ea5676ebf2cfa90b6c8f4105ad1b144a33a22fb368e4d516813f23766f34dea4c59dd126b8e674136f11de45a7e05bbcea38ae2fb3cfd3719c96b397b9ecf58d7d9e5d4628d7300e968d1b7cb5c55d0fe689bf6453f0904b033e58759c5f427ecdea097fd49f659b4e67d9cea5911674a80a321baad798eaa6342bc28b42b2f)))))))
(br 124
(br 113
(br 157
(pk 7 27 0x1c482e54f44aff808fbb22b9389d7fe5199b470c6b3abf81f9fe1341bcc76329fd9e65bade583e1349e319f0cbe7fcfe32f1d781ea114abc267e8c5d6e733c73d7e88568d05d1afd271cb873e8f6e671a79fda23dbc7c870607e7f85ee56f906274e4329fcead6b)
(br 197
(pk 9 30 0x38a75ce31664d1c899432f51ee5c878e7cf3983bebaa3f4e39639736659bc3dde77285e0fbb47dc1e0172528ca7d11cad62917ce7eb8f4e635ba0aa90dab6757385d1cd4685168e451d795fdaab188fd3ee1c95de5852316bdda42350992c727fd1005c7aa2d8aab9129ec5f1adda1e797913ab47d703d294d9ecc655b9c364b098be7f7ae0f0239f3c29010983ce73fbd7f304e9df4302bebb59e208ae2ff54dcc5a22a757a15c634436889cd7ebeee33aa33ad9c29c89ebee95fe62503ce68715fa34446b01796bf7558f8ca49579ec4a34bcb07cdf5b3350e637684da268d9c37c3738e42ba13a879da73bfb3c3a2186fa44fea6309a6ee63eabdeb84d9fe656ce728d7edd0f7644fa02d14b1f4274e03666caf2d52bf09ac7c570a946a2db7543a2232cff6d359c84ad996e72b7a2b9e3108ae6ed8733ff)
(br 205
(pk 8 23 0x12083c6b07d3d1eca419a71327b911fd917fe4e59c978c3dcfa2fd4c26e34f06ce6ddea3769f44ebc45f2c39913e8a7a84c5f0dad60faacfd3b3aa029451ca49f45f0db468718cfe293ee19ed042fa488ca7832f3dfb298d37316a911f7962fe18a485ce1f58a33a225897d4c5f103684f6bf32a0c47c654653d0e4368a2e42f3ac3a9dc4e2a33164b39dd319331ed4fe63a83dce489f4c550e6517cc5a2e514eba3bbb5)
(pk 9 31 0x15e5f8525153d1717e9e852e8869e428ba6e635187dc875a3e8a8e62928a518545f67a2e1b2125f995be315b579cc8572cabf33365d2447a833bf09992bcce0cdd2570a6e928a633168b811d2eb199d7b4727fd09bd2e8cee70ebff193b40528aa73aed46745ce648ee94f4390c4252e375191ce89113a458ad98b5b7d41916a945c0463e71f71b28ca667b2e332192ba5d0cc447399c1d19dc51965f38fba23ce652cff85552d7e3288a78630d8747a1309ae2c319a7075f7cc2122fabd74f1f38d5b3a9eef345d4fba3e8fb0c6779b746512d7ad63a1b4bb723d81badc321867ea2b5a2f5d42ae43d213a758bb743b5e88bcec89ff3245a412912bc745f70e0245b8ad6bcc65c6c58750c0da589f1117f6a904bce13505b2e58b06daaf31f6bc8b0750f1894e632a28755edda1c821d26e1ba8a4e64f037d50836a35871cf1))))
(br 121
(pk 9 35 0x1ce74b167bb4de971cc972a77df4e8a9291b1fc293ab3877d76a68f8ffe1d5143a670e814bcaf1ace707afe3f43c971347dd363d8d8fa5653899168b874ed2a193fe1fc60d9046fd3faecf1cc1c7f7fce714d2efa02bf09a20f5254e40f0a72e7d295f86b3a07bf4ffd0e10fffe91f7029d6bcc58faa0aad758c5cfb54f29c02efaca739bd4d7e22ad6837715aab57a876e9461af7c85ea747f2b2544d22c73150ec5d3fdeb9d41c3a4ae5104a7131db3c653fba8e53fc2a323b7aee5104263653878bcc61a8d6b6a1542b39229b57990398b03d6eb8c755b420767a6d5fff0ebfee714f4676f58776376ab6d181cc581b33ff105d6af733ce0f5cd9433a247c07936b0e7394697fff6af30bc7456a7f81e414baaf7188687039d7b464c662f88733a329b9f52f5042aa1c05a232a8ae262cc791)
(br 118
(br 103
(pk 8 25 0x841b149ec82317d77301ffbcc0243fff9cf5e6cff83665d203189a56c3769cf2e7268e412458ee324d95d273b2cf3fcea638b9d65d127ffb23c67aec59270bd4131ace1495dda430a41f977338bc61b8579bd690ebc1b3dd0e244293ffb59750ee34ff1cc8255e45364b8a456891ff9cd8c1967b29b8e5f5a74a7fa6c5705b1c7ffb91cebe9c32733db227fe5c8b12f0cf6535cfae37cd80ba7fa2eea43e3287a74ba1e14128c6e1ad657aac2fd184db9c32bae5da292bd734e43ea21a44f67eb02a9cb0e425398cca1b871b147ebad10cbcd672b470e9110b929ec6ce1cd6e674488fd51f7961794656abd7247974af1b8c631d3f182b23d790a49bc47733d8a5c610b9faeb58c772c594e646be873a87ed89b3dabd6b7307)
(br 99
(pk 9 27 0x1be23bbba6743dcf8fb6a88bcc1ed6f9d2e8e4d6a441d58707b8c721b65339bb0142443ddff5307d39ad07bffe194507b8ae960d3ff115ad95548764b0eeb4cb4da9ddae72bccaf368da262bce957554d55137d5c6770623dd3bb83da2526307c9b3ee3bb9c7204d6876acd6ed8e72e3ee07ed4732f25eb0e29ffe96bf28a9e114a7d695fb56e9c6ea422b07c373fcdab7dc6d11c8ac8436765141eedf01364c648bdf0c74a0afdbe39538edb752568de6dd875ac56b161ad7fce94a5edd3de4b4370e636ff0bdbe174e715bd431c885336750f3a8927732a9b7dd61843ed4daee9d67f9d4a43b274db22e664537c636aa67dc74dcdd527114ee97456a7add558fbb2cdb754bc9673aaebc020da452f07882014be1b223db2ce39e8e66931aad366eed4e2d79ad514e7a71d4ebcd3d4baab159460f7aedb25f74c5f691f)
(pk 7 28 0xaf1df6b5b0861b98862e6f9c945dac3ff97fbce9790c8f8aeed1c8ac7de5c0f7732b42b65d0ee3dd221f739e78957b1d8d69e8fb83eaf0721ed80fe586f18f6bff1c914dd21d5a5956dba1cc58976d8a486f6e69e93daf1f71054ff50e9e7fc7656c41777daa7fbcb768fba5d1b1d41fff6d53d128098de58aec8cd829772bce744af31b9caf214ba7b0da4e0fe3)))
(br 116
(pk 9 32 0x76b6ceef350eaf07b8d2f434dc04c59da1eedab74ff9dbbaf360a974a311ebc9136f227d34e1fd0aac76f7a6c56174a379abf6a45109a9b620bccd90f723acedf4ba155875149b254e8135a36ceabc8a3492f353d7ff9d5cd8287bb1a98ac05d2f012938be71efad6719052a3b1f7497fcdb3ac8bb55edab16316f5c416d8edc60f26fde31662798f71368618e6e3a70fe741fda79e455e5725e3152f2dd1874f5a47799ff489b6c58fb9ff60bb7fb8cd6d389151867df421dcba2bb2352769d4e9fc36e3437aec8abd36a7189ad5146448a3a97a9f6cddd192408411def85497ffe0c6b4a55ee310d38a2e4463da9b7ebad1bb9918b6d88e2162c8aa9365438541e9bab6077fc57d11ff3b54eb15583e29431de977fc0f5386d0dffda9fa769d1fc52db0d3db55509ad5143a86ff8edd50dc2f6d4c55e640e65b9c1edef7698b0136b0d09456d87bb054ba518c5e36f8fb9ba75db7fcffc1804d433deec143de6d9132d1bccee2b8353bf510e1eed1a7fbcdcd43ae443a2af4b758adb998b68b8c57f2c738c53ff5b796a1c6731651a11ce39a177798c5d79e595cf2db5152876c9d41d2f0e8185)
(br 92
(pk 4 8 0x6f6d9e867335d7d2a71d)
(br 110
(br 99
(pk 9 29 0x7120a9c37dafdb1c8f331ffad66d879372453256ea9c411d841472c0bc371d7a4e21beb6ce58792f2524f25f4876451e9c4fe847fe6c26b7a5c7f1b27b9fd7e37d4e6cbf3f87a9388ae2136bc1bfa5cc3ee8dc65de926da8a3e8f4a43fcda4a5e8653fd204db2fdec7789436ffa5c049b6f14996e70a5fa6b43dd2f3cf89ac9b22dba3f9d9ce9383c362fac42f36ebd2f718a52fd453df8ed2e1b379feac1afa9bc532907b747d9797e1d942a7378a54d61c67d681e7607d89fc8643537e9816bc29f324e73714bc9ff4852e703dd53dd2f9bda9beea4df18d67dc20e5c2f396afeab48fba7aab379d4edb6df79f68515fce36f79853db6e9fc5fa9a48f5c507b4ea087fdf7bed2e35e971f736ca4f3736d7221d73ffe7eab387a1dbfa9c7d2971837b609e53beeadb4ba4880b87715089413d84ae650517c97e28fb671efa841dd1ecef8b1f5e6354a80b946dd0a48a80ae31d83d6e8edec7dea7d2045178a71ed3cc697381efff798d3671ed3fde6e8f7b6e33f8a4d6882dbb4b7cfa3f9f7338c5091f7a14a87abf6d32787b8911dd2fdb7d2fc09ce123115143b1cfc4413386779f7e19beea3d8dace458edc610775c5939d)
(pk 8 27 0xad9e9f3efa1771405c914d86edd038ad9e1b1cc5e3d3670f4d9fa936568ff271cd5f63e57d3836f30f0d67a497ed39f6a0f76d4e74f1778f7bed7b22adbfe1b078fb809fa359ceed379fcabcf6e9d5b6254bcf3e4425af0139c1b3bcff92f731f6bc0591b4cd9d5ff1ca11ffccdd03cad4d8e6432f0d7015da73ed4353985e36dfebcdacbc72451cc3dd626c9f405ba9b1adb6528e4d8fe0fea76ed4437b05eeddb1acedea9b730413b274f47bab0e83c97736d948fb80a7ef862f7d6d5248b49c268a45373768e6bc3590bede447d504744357edb98fdfa457ed95a1cce82f39bd729358e75ba71b6f6af07e27fcdf35e3))
(pk 8 29 0x10a33beaad0d84dd43b43ad61d733cf6ad1a1911b4ad69385ee5282a2e9ea4a7b88286ed1f7539413be76d43af9d8dad7fca33148e938fbcb9e7f5c36070776ca7634b83e6444c978b47462989063ac898d172549ddad1af3236b0791135b61cc5317b57d1b69b317a8a33a41d7ac398b6a87d283d58ce97698b50edb0fb413a50e7dca0c9dff03a1108e2a14d8cef331463a918b2d76b472f0261597a6c8e1baff36dfa7f27fd79ddcc1d3b3981eb7c49be3)))))))
(br 121
(br 110
(br 118
(pk 8 25 0x29f8809cedae8ce62f8ad9e20ae34b8f756a771453b0b8c7e778da541b71f57fe61755175395ad11cde6505115d559cc54ab8c7ed128d5f6659cba0e7ff68e11cd67b355a2e1cd7aa4e74d8ed2e6a34223ffbe3794b0916dd5383647d5ee639c9c768bb8ce87ffa8fd911480b80972ab63915a9d2bbf4a7541eb922d671047635610efaabdc6a5030e62fae708fdd5917183984c273b364403af27b447264788765c1b75da856c5c970eee9d8c3c41c51bd71ec1e9c030ece8ac72a76d40f4b09)
(br 154
(pk 8 26 0x85675a55659cfb98a84916ea8ec6ff561172ff9ceb13d88fcd83cff9c916373e10a7c6c93d76a0db7cfcc23ecfac3a22397af6b0ed091b3734a1f76d4090856b7af84be2d6531b6f2d2a56d4735e27a4defa48d73eea2fad2024a6bf7ae427f731d585f5e64587b922397aee2df28dbb173a876ffa2e2f818fb9bc36e5796fbcc3d1f80f45c763ee77bdacef5ca69eaacff2e25dba762fa08a8fa4eab0f57258b65ee7cb93f1cdd24fd782f96c9f1e73eb58fcf3c1aadf4bf52a8a3fe7eb31a8dfd51bdf37d5648b886dd6121f8123dbf94a7486cf3b33aeff141b4254a5cffc8f92eaf426ce5fa82531f94bd4feb5e10773e52ef86d16037be74bea962e74ff9ccf6c25322c1beab4aceb58e5eb8096ea9517cf)
(pk 9 26 0x13a3583ee128bcea5efa1f73b0083b3c7daf0ea14b92fc6012929c3c0353565794147dc5f45c7fdf5b4d66eaa4e363b38f181c3efd41e72f7d58a5d5eebee93b05bf3a3d81ebe81dc6e27dcfe97443fd260a52f78a61e6103acd4e2685fda573854e3a297e9090a41e071f7fa6a452bda9d9e5a6bc1e294bb9cfc1f4077f56d188f9169eb8d09578a41f9114a3afbb50eacc76e3ea86d2e5056d54ee71efe900dee2d00c243be70fd635e19ddceb3528277d181de3d0284f39ce9e3b9cf521f839a3505173e355a3ffa7d4eeaaf14afb8e4fe3fed5f556b028a34fd041f9fd3ee73d2ffa0d5222acc06ab6945a54b1468ec45fe9ea97bdbe3f28d0af734658f17fca3f39d484fe3f07a986ca990baaa0abcd4219f2b61e0229f9ceb2e922391ce06505463f28a2680f24b352947099b0743edf8bd3e7e7f07bab029fa764438a4d54916852cfd1b0abc35b3d252e1ebcf5447db573)))
(br 104
(br 118
(pk 7 22 0x6c0f091c9ffa53980e6b0fc7a4dce88701f84b9f094a643a5239c3c39cf22c33c6388386dbf170cb8d5b71799d8e79701cc36691143e107a129710ea579d174d8f6764b8dca0d7ed42d7fda27739d52df1a92e1e32a5a7)
(pk 9 32 0x21c284905eba9de719012e549dff07a94c3be62c2fc5e75d4dc37689ac3d7f2e45f45d667e83ebc7d972a41c760be7c538f487308112f17a9ce6327f3ad7acc857d275d0dcd6ff8ed4a9754a7dec19a7e338faa6d4a41f46dd5cf149661edf5795eead395e57d3997194a42da80ffe01809c7a33f83b9c4c019f5292f0f52e617ec2436529fa3a643a31666a477418d2424acbd092fe6ee625eeaa174917ceef2b93fb0a7c04b960a60b2e733f90bd8f497cdc03348ee4352ea17dc6f09f77d04d0121c17a1233aa4620f19039cde5d6420bcd24bc8705f3eeaa6e6b00952a5078f4a41c8cf5455436eac2b97194f9e0f01afd1720ca5bfaf29dc466121d18d981dce7e350e86b41885cefae31cea70f1f61239c6b754c9d475cc134e7af1f5666f528e9066509da83f4dcfd3f80a11aa5e6fb9cdf72bcd5b1d85e9233568e7d601d08ef158ec9bc96d5c22350bccb3f8fd2f62b057567c3a733f8d6074f81803bf45fe365147632038aab9e7c2abf8eaa47f024df8b93f4e13f6607529acc5bd70994cff438e73f6bc33c7419b))
(br 116
(pk 9 27 0x30bb5b5198c52a9b7581d6b0840eeaa6d5e313fa8c517c9a93eed4886b61c3321ad95e9f8f187fe06148ed60571922b951cb81dc5974519db114daa52ab0e8375c24ad80d374a01a6c611636d454a56f88b3b008ad3b316731417fe39f7cda90420bdb1957569b51db44339f70edffb46d7b49207051ff7f9bea0fe844a740ff5882c89cc919f1cf5e75c2316a5a70edd531bccac429533111e298b7988282db7c639555a4991ea9b57b05614bbc61994a858a4b87695ff19f93fe7ffab7c3c9f1d519ff039d0a0fffb53f8417b55f5718a4b3b6b569bedacd81066d8e7c76fff050cd61e0b675f5c79cb80db23658a4fa6d56da8a69c7353a8c03846cc8ebb53d8be2b03b8dbe1b364853a7f539e7c29f2446a84a9448a941e0cc0ffe64335e03ffe9f3de8432065181d09679faaf365ce298ca9403ff310ef90f6d7582aaab46e668cc601b9c6a731577)
(br 117
(br 97
(pk 4 12 0x5870825d52a458ac4145d8563eb3038ad)
(pk 9 38 0x7141f9ddf0ed39be29325350e2f966c23219738a5b5331722094e9dd279cea416a4d1c8845453ffd43a7fbb4758028739cc77a8fc913a42aa75a55ec21398717220d387420d7a0ca934d49a7176a7fea7fd8028c2412f87661dec7fc777de74c3a0e6ceab3b58c67f769db66747dc77c884c7ef2a1cdf3905f5e15889cdeca54410914a9cfa999ff420cd9cdae4189dceb4660bb69b6a731aabd72d10ad3ab6049e75c9732a3d3ab7cac28bc55c92f1ce5fcb908cbb5d053afa5ccab4473f90aacc0b8ffed55ea1ddaab4d9d4fcdef2083bf84447abcea0a8775cf8013bfd4412749450ca447275445e715091979870f45602e26802452951a999ce023eeb976bca874d80b6012ffeb81df6a3ee730aa5e9f4180bca6fa9d5ce7f0174c3abe22193ab91ca2c1f7c2e98a4eb5e731904dc89fc20f14fff0e0bcbe114549b958048cc16d5b0172b59e254540509105e41c56c68451197b9cee2294da284bd77950e2f92f0779c67ca3a9d617b2f2549a9ee45a874c38cd727b2156de7115a220b9456078b87975c05671cef8c7dd6458c9be2a4880e56f5decb3db556d8b02173990bf6a228fa549cfff3a39d670219e123ee1dc8876bc738a5b5332565e0ae89b54d95867cb3d5b3b))
(br 85
(pk 0 0 0x0)
(br 176
(pk 6 25 0x2cc2d11472628e7eb03d3b2245b3c3dc639b07d663a97bcc092ee8c7804efe473d4ba91ec59360dc7f68d49779dda771c8b47543bcae46497a5ece827ff743bbe1da8a95)
(br 118
(pk 9 25 0xa730ed46acf71ba8eabd61c88839ca453987e048823b305db4c55b6be7069eada9e7b0ef64a3116ce26f61dcc731b03f0539c7335ff9c6af50f410a7f386ffee3445ca3b1ac79d45275610f30c244206ed21204c27dcdaa2cab07d7e6f0bc74c5158a4c2e7be4a83c52c636bd41f521d9b0fbaa4fcb9af0d78caf14bd94aaac912afd70a65db50df220ddbe0087f08fc854114b9cb934673c229f3660ef53aed452af0f34366ffb8c0ef2518a70e8a57a8ad504068f6b4e63975bcef31ccc2ee6375baa3f1b14b8ce39b2cce98b0c5b3ff9524b9d010dd914798b79de6911d8f284916fd391ee73cebcc9e71dada9de1259b9e12139103e9ca79b3b4e67eaf212ea3ac24732e8b9d053eb83dd536b329f6aaf0a45ae6424ad0a6f7104dab9d8c294ba6d5e169d1781e0daaddb8473a779c849cc1f2e14acc068be442af0c25da9b3190401b3791d759ce73507a83656abf467524509974e29d8f3cbd090dcf2623eed10703b8de8f6ac88ed05b15a3f57b8c6d52f67f38c60e3aa7ff8f2f31b79c91587505855eea2b4cf1)
(pk 7 28 0x73c45ec8e5e701abc049454ddca3b0ceb40eb950e07dfcc25e6eb505060fb9ecf38fceb18a4fec2047bbdd67c23f7557a49ce1b3fb223a3eedaacefce3039734e63644fe29f5c505ce64324bdcfff0cb6a70e7566c284e31d7507accf3d066c0762c4270943f579cf69b3f83d5e8bf6f1143c25660f2465d6e8677c8f0d87af5d2e0f79ba8ea6c7ef2295052f76b997ec26a95))))))))
(br 118
(br 164
(br 161
(pk 7 18 0x15f21a873ff5b387a507b9965c63a09575ea63d7ffc790d568f689ce1b978af8dc9c1b35f53b9087848361e2452e32a6ab6131bd92f05b25e824bba4291950e568e9939ffb94255f07abf88373fceaa82bf9b)
(br 185
(br 101
(pk 8 30 0x7c21736357f88bfe3567b768d4642b1ecaaa17d6ef701710402e63e975c38f664875f38a17f544bf0a58da65548a3f6fb972afad2259fe19a0b89840d4caf9ac3185e31768d69ffc43c4247334667bdd24c75b3d8b0feba647b1ee7140b9143ddc53556770e9755b22d6b016c22da220fa7f9a820c44c7c10622da69ee1ef4119485a2abe20bebe4ba0603fdaab0f03cb1f32afa82533581f7142f4aa5e317fcc6a0b9fa9c51595f2989618556122f8d64bcc90c3d53ad14dd459c9482ebeed13966f6b44bf512bdae45f3a44d21d5a7f8d674ad9cd092af89c3cf720b64103e3dc43da299acf5cd4733380b6a080c641e6b654c7e63a87cd92f3abf463e281fb48f7255602eeef4d9bdcad6c9c68a98ee3233b450b8a6d97b016d62aaae20339d360f29)
(pk 8 25 0x7ae32abe2b3fee69b86359ffc2717aef37b32471cc4d1debe518549a269d2bf5b1ac3ff0dec875f20a5d70e56cd6bda5d03096646b2380d6b2112e0386e6e1c410ccbcd9352a4522501bb6870ddec6a0a987dc74843eec61933ace229d884634da5d798d629e21e299855f3288aa939c64761efebc2456ebe54d0e73715da2b5598c4193856f5d2e8d6ab4255f3d7a1d364749c773fc2084111496f2ce71d6a647c321ead8aa95b635f93dc209151c4bb38073fffe27d0e97509195a223e739dc843dc648b28a976be11dcc65327389663e0312e129755f3ff363be2a0f5))
(br 170
(pk 0 0 0x0)
(br 69
(pk 0 0 0x0)
(br 186
(pk 6 22 0xc6e117ae2f0191cc6295ca98f643c31dcb882af80bd4e5e942e8f62b351a3860f57d4a8bb9dba93ab69fecf)
(br 189
(pk 8 23 0x3a3b3d707bd580ca0a20b8a479574114c0d8cbf18ae4c709283c389ea0b8a6eb39a2ee739c50866cd09f7848b5aa5f3a5eb329f96713c7ce11ab0f0f1f9788f8be7ea3c0601b65410bacd7386715e735a4eed1c57afc52f25882ad6ab019452cdff59c65baf34715a23e14a1276b949cad3fc4f7129a88fbcb25aac375870175f82fdd0f73df0de711f888415ef11f01755ffc504c62288f89a56994ff06be70ba7727916b303166251498c845af2dfa653b86a2291f047c9e6b2f0ad11f032ce8275d13f35cc017775f85e4f00bc322c2b694ca9754179676398cbade59dc962d59c2f7ff88eea0805cc6774bad1eeaceb37397e5fbb8873f5ef5872978759bb59a174e60fbcb1ed3c03e273c24ab1ad7e17a170a661c37504f60f87f5)
(pk 8 22 0xd4ca82738410f865dccbd420ca95f3ae5083c50ccf73a51e3de12b1a4f50bc740171ef5f4f71c9d21f7211d07c5688257ee4a0a11f3293e54421f0ce28a70c5f754a419f5cace20f4719698412514ae5a34f755bd48a1d21f27ff8873c5245fbc415a35ac5f01a54c6178c65688b4721d788add374926322cee3a4f21fbebe950184122b42f10ebef788a1793d2a755ce65504afa2ccf50ad405018a52f115ba9502e194a8be033dabc7456b8a470fbac3abc752ff3ab65152eb75d20bcae94af892f74a01c367946f3238f6929e38beab0eee6e9583ce771796d6c240fb89ff0f57b8a0ff2b4e95057dca6d6cff)))))))
(br 161
(br 119
(pk 6 17 0x1de5c0e39ddccbce9793de5e58375f066c3ef9086a4526ee61cf61cae244694befffe0dd0e3fe3680a9fe7fcae19f5deba2b4976e497e1cf5d16af0fc1d855f39f1)
(br 117
(pk 7 21 0x3b7c4b514c3725cb79bf9e458a2cb833ad7fc269e3e39865cdad2093286675a45b956b45c567c7c97d6d43b7505b7ae8e5725144548802e573fc392460295b19017960254388a4f425bee560525805724bb0e7b405db)
(br 113
(pk 8 22 0x3a3d751b163f079f1f4ff6b464747eb9ecf1f559bf73c6e1ce655d78fca3e753fc1f61c587e37fda273ad6e1ce6974df3f1d07d6c03ec8f1fbcc6291c9cd5e3d750fc7be1d302d1f792d5eab106e4df3f14c3c4b1f9ce1b87195140adb93c7d3fc74656b5588362ffb871f83e4e2e41b8f547c7e0e8705b143bbac3882b1016c82e2b49e6539c64960f76b5eb961d08533739ffe939b23618bdfcf0b9f5c6b31b445745dca739bc1ff7ad69fe9383c75855e3f55f1)
(pk 9 29 0x38deb982e31f1dcd6d876188bce04e634a127af2710cbc08a05dd2279cbada6863652c72105271d158f5f8d2286c5879eb5b2dd6525c0b847c7b7707d2f49ca6600a3dc1b0f3777c1ee65611fa1b7c7202eeab74ad02eb9da33143dc313b81b0f7e3682977896439cd2f3148fbcebf7915c48c9c692fd97fe15a0f725ffd3c717844a6290fe028b1db2c4fc6d177280979b8a2b58deba0dd0e9740e0af8a1b378e9ee12912adc3f9cdb7bf081046d221e31c16c7b00ec65239f0dc97e20c9c588c894a6c2db2871b7aef1a029e3ee1c860eb5aacab8483feb85fa83c66f1ccdb8ae1d275ac1e0fa2c68cf61b31b7fc35041e358f67e06debbbbccb4be1edbcb334debee658c6c585cc6b76e7f9411c548f19ccf5c871c99673809105ca251cdec2993a121d43318d83c1b039ed3fcabc0adb3f97e23cb398fca61fa1ef2dca73db2aead7ae927a1cd183a8f8b131f1e29b6ab458451e9c52d22c0a716c3841dd6fa7fd783fd699545))))
(br 158
(br 168
(pk 7 27 0x13fc07e8f7d4e97a9928a396eb95853fd661e93fc3c413aa2d27ab1ff0f15ab320a0ed1e7a1d87c650f5d5399480f473ad7e2e5990dad56d27798a45ad159ae4a3650af097968bca8b1eac68f19447c0cb0fc4756483e5a54c68d88b4c647c978ae0321d363194f193d715ca95662bbcb087041266ac53b62991ec649f8dfb83edb07)
(br 162
(pk 7 24 0x6575589163af2d664df7c84ca43ac4870f5c585ebee35c90a58c4122de5aceb69fe321d759390e5e6df1346b5afba5e35fae11f6d9faf2da37aeb3195f75fa5eea2fac708754c296f047f6dd43c299e90c2917b6deb9bdd53d97)
(pk 9 29 0x8f87dead6245908d68ba17632ac5e629dce2634359d053631ed88f95b4dc918c7df7fa9c65e32838b12cc21cb9eaf1826c9e485e86496fea74bf70f4a46f99434bd5b4911f57d4c00f543715d2f796628b42d92b39dfac24e3cf1bc93561b88f98c3d08fc374d2f29b3d2e290f1e756cf3b2cd119757be0becb533b8765727fc90af360707f948652b5e59dc5779d278c86df33f56db94fc1f03e7ae5211f261d5f3ee29e30fb8a4ef5551725d1fd6c33c39c72f0a45e14f8cde7716996127ae57f7d728be7821c3e1e14f11944383817ef8642f2fbd73ba82b5a2e92073783fa81e84ede138c7dc527d2579e8b925dc7c574ba852ff87aeae3488ee05ca095a4ac787733ba18e491f01f1790417cff38cebff939e73b9d2a0d28efe58c632531fbad98578b87df08f78a457ea534b6978648fa7ac0a0fafbed92e88f857dd1550128b9ff394dd675c98ceeadbcb28c1ef67be750fd72e31483e23e2b46715c65dd688e77cffd9ce3195146f71eb4e2a44299b9462aeb61ef66758b8134a49132d177771af9bae21fd9994ee07fcb38d2f24c0a97d69adc2db849d)))
(br 167
(br 181
(pk 8 36 0x86c239857436f26c95249e1fed1b09963f55ac43d411298cf08bdb8707c025259dc0146b1b25fe7029299922c6ddc739fe6121ce1c2bc33b025822e1c6b1b1d8831701206c7e64e6a0a1160f96610487a3f79f31ec82975c390cc8e73fced3b1ce6c7b771b012a584886c259d9c6c870148647d1701250535096bc1289b257b1b54a5b11f2988707c52af0123b6302bffcca730315a48802dbd92b9cd8485e12861049ffad9169740642409b32b609a454ff55ad68b91696de5850911fda67fd8b3fe6111f432080c568ecca328f70e762d7e42a2dbc80c0908b093201a943bfff9c7b59b0ace0f8f7da96dc390bb1909af0b5ccaf61319ee19e00be78f51c38a4d000a7e9162f9ce0fad6d15051732dc7d52e9c7ca6229d4ede00af3a02946605f3df)
(br 197
(pk 9 33 0x178a9bacea915de4ee7390b356b2829d8f787bd870ab4c6754ace9bb45e58b6d322222c8247257e7f9c171055b6051dd5b117cd1e2bcc9d49e6f32bcb9500bf1877c52157ce2d6c1eea3e52182e23e5556cd758a4a6631680afc412dd114c8650a6eb3bcb56d8b3a8e7417194bde4853759d2a9ee8f719c1760538ac5a8fbcb252be29f387b0014ea412be5eb0ea3ee7ff1ce7779caf2bd8c1fafa3ce93ab162f8a78718b1b4ebef2771daa41f71f54ff56d814729580a2be7ae816ffeeb727fdc3abdc62939c04a41202da5d3652f1cab662c1ef72a31ebb5b0e6362512af7d4e0b87df02aac648200b663ffed303705be1caf86016f8a20b7d527558e6be28297c52001547c51faf94cdeab4a90b8d6b11404cff06ce67582d8a5568f191cb74451ee2be3645d87082af845b0f20905305bf3041ffbcc84722928d5fb9b30d6396410171c91128c0947bcd3fe5c12ee9ce7379d05b09a97bcb3b8ede49e9570eea228c86d4507632293541105d6b15af2d8148bd422832eba028f737bce58fa8289e569c176056eca93ff6983f62c0b64ffc23fe7e05ceaff9483dc447ffd6be004f53b4b8a43dc05d8511016c60b8a78a6f4ff59d815baa289562e1ae49528a720f7b3a5)
(br 189
(pk 8 23 0xd6d584a06904c309a738d610fc5eccbce528ba41250570eb9558fb98c7b25537686f3588f9ff1dc02e049942556f60fb87047c958c039048e21f73ea18f8b5a1b15c7bb321c25bad918c321940dcd4fcc254f43d318d6ab016c757b794f46b798aa7de5e39cff087298d6ed713a9da574bc47d0b9454257dc43bf75c8d6f69e8f7ad493cf56f30f4820fbb186b53726a5e1e8f70915c4112f190ced07ddec5eab07def39fa909e30a47a1f7beee1c659bd8c08ca848de4fe307c554f4e711f1d7def67759ceb0c7b318bc74f0e928f3b)
(pk 9 31 0x3abbabe3a4ea62ebe0338bec866bc74dca5e2b815dd32a2092c3a577567a51d054a9048a019c886b615bc3867cca347b883a4ae20a7b0c6b4917cd089edd4de3229457ebba7bd0cd4dd2b4a502e104777bcf63ee92c7c515ea0a74f0e558e76393abfff3b47e3eebeee1d5e23f3fc7b88ab67e8fb8a43d55a6e9eb461afb8ca7375c192977194d487b4c4f2b4862091f0a7870fc32f6f3af9eff2082f7272be55439f557db4ece2ac3d255c9bc520f94153dc137ae101fc207dcc7e9ecff3de25630a62507cef856b2ce61309f7af9ddd570e3140c822ba7a04d00c4a41eaf69395f19cfcea3f731416f18baae29cb3f405275c80d3fd3d55cd826b1809bd45ef7a7ba4e2bac4e77553d3798c7e9b505017d5bb70ba457cce73558664ec25214806b1ebe41f816c9b2acfce9134070c7b55a1c9b31b0f3c317c451cca8411b06e7f837e405c33ba23e8b3fe49cfff50d993afae848b8a6b46c835f38a3361c19af95a195cd1f0cc30ef1f712b19e709a52459c5082363f4f52f4a8be09ac67143727755c88b4ffe2191ee58929e720951f01d99c4e2c693acef2c20d7dd48bcd041f787e7b57ae45f31b76bf24f359abecd4384f182b40ca574b8d85e67314a3c9128dc43717))))
(br 190
(pk 7 21 0x3ab7d2e05fc5fba7adf07a5c47c6d245de5f8fb809a0a3275c77c5b63cfc62bf961923e11f7385053bdf52cd83633a5d3d01a9882e707d721b8ec7dc72a54aa5de5b944a97b45d5e41c1b03bb8df4b81de5b9a5e73aac7dcfc7329)
(br 170
(br 157
(pk 8 26 0x2f9ef0bc3e7147de19c7a8ea2f51f0f5250de63947ef87b17e3dd3f5c7b07dc6d643e1ebe952380c796438d6df2117cebb74ee651bbce0bac5ca02e7b732184f3ef5fd18f7b8d0c2b43e68ebebe70f6b4a91c077202f21cbeb912b874a80c8ee202da19487af241f08f8f4657eac59a4f73094fbbcb39c7e561cdef6c8e033ee75d7100f8757dd37bd3d0d65f0a2a78fc5e7515f268251fdf94d3d5f79fe1ec5f3ef0b8dd2ba3e3dbb8f65a1fb9ce66687c0f95f7bcf19eb93ee7b12f187a0f4179fbd73f456764a62d39e18cbb709)
(br 177
(pk 7 26 0x2525efa18be7b0f53d07def1ce4ab92d35e514c5d7ccf4706a7df3421ca4df37d662b366bcdf02f799018e9e22127f928c878af905720f7df3162b4061075ae3e715ebef6618acfb33ef0902b17cdfeba7b14d887b83dd6724a934b190480b5a1f70307ee8f788775424fb882e22b07c522507fae04b6309db)
(br 181
(pk 7 26 0x2124548867974e75cbcb396bd3fdd42521c5f70e86425ebba4a112828e61051592f731cf3fd56b9af689becc252cdccab49a604a1223e769294c53e54f6bf7cb945dd696c47ce702299cd08f673fbcaf215ac3d01a7fa48959a50539b875c8785325e982f4935845588d6508b7def0ab4d669225559ce029e94829d7cbc360f74ce714bde027b3f)
(br 162
(pk 6 22 0x3293de587aafac4eee980d4cd19948fa172cca417cff728be07dfaa1cdeb48524bd9a0f32d4cf6e282f105691b3f40f35845ea750f89e87e7fef93d6ec5c7b66f1)
(br 201
(pk 5 14 0x1baa5079ddd76ea088af4607a8c21c4d3ad7c871e09ae928707cff2bfeb8ef9e0371)
(br 103
(pk 5 18 0x31612afb8bdaa6425da7eb581f0321205b21325d49256b10790907fd743504ee2919)
(br 197
(pk 9 26 0x21c375a41e39017478bebced10eb4b84572b172d3d218f4b5ae7d72bd697089de87167da17bb23ae8b54c56754f41f0791f1ac4ad8ae5209016d7dc5f1084b2a0fae5255f5a7b53d3a9aced2b479d6d650f9aa3e011e8fdecde3d94c6cea9fe9ee42cd1cba6b5bd7013786d09ab14ca457e7f8ac9fe01298becc53e1148256262dba2f82f57de742456ecc9e9627bffcc9733fd56192b0d82f0f8e58d619664b106827fd8b27f8c96205c414baf3b4659c251fa89647a098b50fd4ab1fe74afb91e3d2990cade623ef3bcb016d5f729c53f378a4873ee163d4eb3fc95e4d1ecafb547c3d558ab02e73c34f4de295de578514c5c2572921eeb5bd705e21ebe769a95f5676b9cb3a09dfa8af1347b3ee2915a995e3ee9eea0cff728268fb817a52ac1b531f74ff14cd6f38875ac1f5c805dff28a5583e5311f3b9a8f6363dbfe4765166f61b7962d11f7979d2d9281787dce00ba3d040261f5037cade1e8be06deca61e2beca57c8729cf)
(pk 7 23 0x11f32192790996be354dce707ba8c8e27818a60fd6caf996fc454bcd107a5d016d2f5f85e03a1d0925e01796ecbb5a24262a99f737a182517dfa4ac469108c8a4d5ad69493d8950c3e3b44a338555967fbd73da0880b79e1deb589405b018be1b9fa6f7089d29fe1e157da1f7399e5203f9e07fb5423663293cb3eda09ff77))))))))
(br 162
(pk 9 27 0x59b887c7eb494c3e1e85d2ef128c447cde8bf1421ca73d7ae13cfcdeb345debcab845a308fcf70193c1c23e648b45d5f5999a23f5b555087e20f7d680ec50f47178fabeb4faee53f10e7e62aaa1ee5de5357c3d7aee2cd19599bd17e2bd9eb87a2b6d9bc4112b8447fbe11f0ca47cf5ddc649e0bcfd170976d66e236f8b7bd9d59edf703aeca379044a2b493964f48fbdad2e98d050fa98d95f00ddde4cde2b30876f796d91e5b890e6fa9bf41690e3111f22da37ae9ee6f45c3607d4dbebeedb708d89171053dc05deb91678fb3425530ae7eb175436312dde549a07f8b32cdea0b845a3ea3349eb781cdb21dec7b2b857ea506d265b7c395bc362f16996eaf4c5a7fe3247c6f6f949a33d71b0f9b34624995f48b42d23e0fb6d47c5f7b03e30e3964adf75569796a60d8f4079e81f62254ca2fa7ac5e587fbc9a0a174439f837d65e47a545292fa4f6e27e80c9e91faf)
(pk 9 26 0xb7d412e4abcf70e294ff7d17245439163d9480d660828b9f8d8f629496f99ea3dafcfd32d2517012e51f8ef88438794c2394ba312aac1ee05c8b657939da3314f1f57c5232e928a7fcffd7cc58a4d1052ca32be72765987853439ff8f07b97ec58e49525b87134b0e2b5d55b78fae4ab1fa95ebada67532009116c7bae4529939d8bff9a3af8a6ab4ad0e0658bff9ff4739e3cea195051ca02ab6514a357dc391f7320907b8564b5589a5055ca3ecf7cffa575a1da7b94662dad24543916afa7a3915baa2e84883c42fe127fcad28d671a8a45a23eb1f078e72b916d69d97782fe20bd4d4381d79240fc5fd5ecf787c5f0f47639211eca51e316fbb87083bee52be4a534f41c01806372c42da0bcb1fd5956f75e02cf74deb86d2485ef03ed8295faaf8d41679fa1e8ad170121045e0f6fa95ca5312b6c7ede97))))))))
(br 100
(br 117
(br 161
(pk 9 32 0x97914229880f4e81e552e2b70e1d220a184d03eb440142097293c569127f6c97996fae4df49dad011ab028aa857e1dbaad91435d2aa4afb24f6175ace4889f5b2e4750d671553d93d85d6df8f23c05fcbeffc0825f5a339087cac7dbadb4b28a3879b7aea2edd2794150ca0841861d971b25645f0906c3b65f809a81f504a2eb435f2431d3dfb607310e8c536db82d80f99ea43a6528add7724edf4117f7d00b9272b416c0e861344558f9456f9c9b68b37ca2882074bd2a391f6191602e93a2e97098fe51fdf49d2e1327a2e7e43da8121052722dbe97b6eb62478a3ffb62a70e9507db51a9169f55b5ae2f29b615c1b8a954b0c0a293f61505e5177d1454be5cd956c1d394d92d2f196d8ce0756c0852fe1f862048725d814764e23ef7110645ef28b9fcdb311a98d36fa71f00950512e05fe0b8748a45f7472df72c44844fb93a9348f114a2c16c7d15007944d56c02e9625f2e4584d15b6dca63424914db4623eb956c2bebad68197d7b22b8f115cadf5caab4cd6eb4c8fab4d6e8c7df5d2584d218fa74268d63a935414bf9b7ae8f6264f6fca9efadffce5308176b55b158c92e7fed31118ba6ce0baad814026190ad60171eb94d11890dc84d416d63e444552eb7472e287d09dca5897ad0e991f6b75f)
(br 157
(pk 7 22 0x1d2b58bdf48f7f1c3edcbad1ae42fd7dc9a30edfbc8b0c452f2571a90915d41ab2e5ef0ab9348b5f742610321b3d6b1ec82db15a128b87b3622ca0a2f8549b02e17ffec24dd7c45818fe9e678f47b6d87c4322f3c451adb7ca2b26ca55f3e4f916714fe4e4fb947e85c4157c0485d572eb436301797e7dff70eb957c56f5d9e867697)
(br 181
(pk 8 20 0x6fe784126fff3e8491655a6e224db787dea1acdf68fe9f3b3a462cbe17dbe7e4f9914b947f05e7f3f10eb1099ec1327d053e11fed0d7c87f3f77af2acab76d7a195fef0c819cb6bc25884c03bf1cb14aacf685c2f76a82835f9fe6c2bf24ff2acec66f244097b222a61cc177aeb5ab1f22cd6b7c23e97a2dec9f4dfed62c76147e23bfff14227e082530fea4d38741a452f4dc8759c63e3e95528ab0ec00a60b8fbb4cbbc769fee9004efa1271f5873161e9454055ac8b58fe050fff588d98c5819d)
(br 197
(pk 9 32 0x27ee5ef14884943f7f0f4de3e8fb41755988a93a7ebc9f21cafab1fd569f41172ad6a3e2283e6f3f52771426764dcff027d49f14cd9bc3d1de785ac4ee4521eaaf092701759bf745d6213505b149f55e3f7bcdec0a1eb0bd820a3beaea8949389b0bde1eac41f59badfb80b8fcd61db19d435ae44cfd3197c3f8efa8820f967857293a2e1e98cde5c9faac9faf72a8f80ba0b7da05727ba6338d4aaa82311a552c5ca8677522805d1f362558b02547d5f255c1770ebf3e90bdc38a08bc0b9d66c1899ddb272fd3e22fa04a6bea169a5d4314a0b670e3a2914ed56705c82d98b20be8e0bd1f01217c41214b05ceb63eaf9907ec45567e0fabc3d76be0b8fb2eb0862421eaac775f58f8e5814e0bb879fee29270bf7d02e939dcfc72904916ed31a7fdc8d180bcbacee479152f217d1a91fb4cc175f9111048e47d62dba317d465c51d6f2af1ac2f55be8fb3fdda6349d7e1f8419f4daacf6761df56ecaac7ffe7503e6f4fbaae5a30bc29e1df417ca8fa763e80bcff18140b8ec8a31622c16c229ca8ab33a27c00140b7361358fae49b904b0bb4eafe57c9c8b2bc0b84d4ff1eced66e5416cac0bdf4c6bf59cb88736ed1d85f15abf87d7)
(br 170
(pk 0 0 0x0)
(br 178
(pk 7 28 0x18d2ebde84bcb7472229d0171415f4e2d7c7bb927c5e755fc2a295591d47dca2b106ead7a7cfeaf93fc527c870cb753a475c87c84af8ad3ab0e9b91d21f7b0870bc4179239edd58e184c6e9ece8c17e28ebc5af85e155591c56e5ed4b9d874be43cf)
(br 159
(pk 4 6 0xff370dfb8be93a5e13)
(pk 9 39 0x1753a5628b9044941a815a0c321d7ee4b94581f32b39eb83ef6848e976bfe06438b93e452088bf6a3dfb5128173a916fd3b53e7b4d33f4ff5e74ce2ba66d66c17d795730e8bc318e029c5dd3a98b949b7f1155f1ac977b5962beacfeeb3180feef23fb7a4e37654fb2a90480054f71045269e0bbd74e3e75cf6a0a5d1048c7c55460beb50151e0fafea08825414da73e6f28a7ff871c93e05cc5ace28add7fcfb5f3ffd43cb05ca934732ab94bd1eafba95f62dba8b1ff38fa5ddd3ff61cf1f305c55505b7b23928a034a80bb873e914e83ac6179c5eaa0a7f8d61d42f79edebad68b9bcbe70e631f40d2f36462427eefd4fbc898b90e8f5d7ff8a987259f619d9679fe21f6a1d6ebf8c49ff2e82a2218c876a7f74168231845c33b09a2fa7fbd70f47feac8bea315051179208ab3ade21b1d893ef611f3fe63599ff031edf420914e84a84888170dce28abd755f69b4c7f4f9d444fa849ecde6b2122621e549e5c437557c06ad875b58b83e04c5f5e938be973b75bca782122f0dca939d2d1f785e2f9fa9709bade55e434db19d8ffb19d293a8f33ef785e6593d368b894459ef76f16644527ee5eb9bc52213b5dd2bff721cb9d48b7f17c2089b941502e39455bab9768befa22d0cae425d2769398d112b))))))))
(br 116
(pk 9 29 0x1d7729d5f334fe296d8093a2543c21def6038871da173c107ad0dca253da2ea71d83cfecd3f5ebed407116077c8b72bd928c453aedb355fd1e4357cc830f627bce3afae517115b5770c852ee459de7fc0c770f0fdaf94629cf23db75b0d93b3f81d1f2ea1308cb032f1ef9f3f4769781cf7fb877f5442e74ae6d5e4daa7c57c3e052f0bd56743adaf58dddafbc86f2f610e1e004ca3d2fa732c063be312fb51087cfedf4bde4f7d5eb80475ebab6eb0bc061ddaba9488452eb06443a1a72385fb64783b18339fdbfd69190eddd8d56ab6979d5e7de55b6477c207af0ce3ad88573affdbe43324fcff00db29755f27d628675e357f5a71d39ff93b04b7ffbc33fae962209d0d4ef6d4af95f9f47a2ecf4180c75d6a7dd008573bc1d0a5ec166c1499429ec4571abcb19f6d4a368d091aaad60a47754c40bd72747fd5f3a459d90dd627b15bdee50d937b73e7ffd7424db7fc3cdd8b88eeb9e6ebfe4d9364afe8b864e9e62f27ead2fbe37cf6afb6cdb7ee4a741ec66f9e76dff07d789f1d9757c6357ffecd57ed407bfaad3e84e1ed)
(br 110
(br 154
(pk 7 18 0x6720a22af7d59bfe27fcd5eeae1d72755c39ddf37f34ff9bf5f326786fd7395acfeea7491d2a228f70a51bd7718b81e61cddb0e29f4a2c2a2edf3a332e4f83c337e479789f1a52a9bb36d92e5ad11b6671deea86d2ef3323cc670a397e9f7f1a27f7d75c3b67a08973a060833edb4ba93b051cafd5e57eff9)
(pk 9 36 0x4f83bd5ef9ac7e293f84d58f8ce0d906be938535e19cef3e0db7dc3ed87e7167cfe7637eac6758d1f3a1d2ac978c22239af85e57ca44a743fe22b0ef1bd95f45a5c366ae18251227d179fdba290a6c4eb8cddb94335b2e22987d7159167ff6ca3a729cabb90f239ad323445b86826f8292ef4ff3a4ea4e7f17c76b95f83c5686e1df5c65cfae45b6caf61a09469723a8a0fd7e2d8559dc6dd1a91c654e1dc32f064d93f4bd8572adb7cfa47cd05e7f718edeb88add5891151467097fedb504ab3583c8e505beff9942e4bd16b90c4a52e4be6f50b91e9861541f37551f2391686978399a7b56d0c2681dba93b7d4ef5c5178c8b1dbab6f3cafa829f79a9c5cd7f09a2f36b4fe970f21bf76a0e8bc1e0666abebf3fe64069e71a9c4319bf6f13fc3dfdc3a7c85ab5671ff7c0d33fb78ce8360a98734570e29196ff7eeead7c6f194ab46470187e67eb00665ff28c05bfc33d619dd53fc2acfef19a4f5f9fab132b4ad61efab8ab6de197f1d747428e40e3ed99b6af4bc0edd3fbab8f7cf4966e30cef8d9db03bcd533f41064879ab3346d95acbbd62de5fc2a7d5eeabacd66c19df41e3fb3ecdc472bf01f9))
(br 113
(br 160
(pk 8 25 0xe73c6fffa124f19c5a128ce071fb760c54bf8fdff3a40e523fe04c9ca153aac67c6a361e9ef86589d67bb47e3d777ca462c4d27d2db78ff173a429f5c7e839fb8feec82652cf16ac78cce6fdf7396ac76bd8527b75cd147434cfa5666721c187e7ebf8f75671bfe7d3a4548898bdf2b9c4077f1fdf56293809c67f3f44cb149c3d3b4edaa11ff05d7f53b8c7eaf4ffff99c95091a50c05d1b33b6a62dc508fa2a213959cb48e7ac7d1285b6634c0db78dc2d4dcd4eadf28a640e219ec72dedf538699ba9feaf437eb881ead1bdb51fe18eace6d7accb069feeaf76d58fab31983bf)
(br 167
(pk 8 25 0x3fe363f71945261c4a9f578befa35b93572414ff0ff081c8bf0aa52721718366476b58a5bb562d7111cabc6452359ddbae3b39c5a3e2fd3fc6f6a56c76da67b129b262d72514c2fa291e95b094830cea8b006c39f5c3b1879ee86c945290495b416cc586dc39c852268c5dca17029fef787a4207f08e5a30bcee83431f81f3581f5a6ac35af0e6e4b907a6b297d0c7cfa35d98faffa79bab0e02677c29004947e17886d2635cb875ad3dd3fc7b1aa61dc3ad663f31c8a49e7f7d223c5c71703fab41b870836b5c8e3e3d31bebd74179c911d68c87d2084a7e137fe5cf113e187e527fa7)
(pk 9 34 0x9a7dbe098273edf425399cc20f7f23c0eab2f896ab09af5d177b2b186039f8a71a0b3efaf5d4349dc4268d94e13e3375e76617c37ed62545f8ab932cde02da4ec0b9e25db927d0d383d5394efa3638eac3c07290fc5e7ae3986f63f908c8fa0729deefdd527caeb3865dd5b43352e409d3b7d08a52e8c4438cab63f07c4b6265f6b56686488123b1ebbea4e31f3f47603f0a5d245676b5662f83bb9191bf356c53b53a6eb4dcc58c47d3913e3f3da14242f29ce4a7b97bc1ceb03d6c13e32b67d5fd880e5a01b31d97fb5191aa78073f04f8cdab8e1ace0c5accfb9134f9bd56e30d8839ee34114c386c268bef5dc9a85dd54183c1f0ddef32c76866f7b1bf9e4a179be3bb11fca43bda807cfe2684def7aceeb1dafcbf1b01eac33f14241bf3d2d7fa217ac5b53bda413ad8cf51bab371b8a14590a07cdd7fdcae1c7b1bcf7149c7f132ac94136f37e2e07fae84c27e0d1e78953dc72f37b0f55686d23dc18876a024cf3bed1ff422f86d0c1b7d6b4e3073f9737e430247eb322ddaeac65c826b4df8fc2983190ca2c9130a786a62edaf)))
(br 119
(pk 9 32 0x52971b3acf5784deb91c4885775922129d4f8ecefff4ba2bcd9226f1488a9383e17a5ddadabcace2db35796bf3238427f3af2970ddca1da5c4186504ac68d05673e0d89841ed1173b5e0dfaefa0de10ec74dacbbb585170249f578372e8b1094123bfe0fabc7ef2779f6883f130287bc94520ff14b8dab662c8b45cfee338a5f8a3b094521ea5d9e7f57a9c1c9b71d982bf990c1d208db948b0fe5c2b83a2e77e23b598bca2a54ff9dc57194718c52133b8aeed6781fd738a7d2e7d59db557bb420a7bb8ce81d9f277b0afba3cc91d10afad1edddc506cb42fccbecd98b6e9457aecf7191d2a07849ff23ab7be58759a0d375fbadda7f148fc743f973a58463e62e5d58729c910eb8f84dda74f6ab3b0abc22cf80ffc9fd14248485e42154f9c7cb43be6115df89c78c2befb759e516e4863affabc0c20c7675cc5be8c5c6da9224abae7d091115c9138fffc7fd5b38fefac7c91317e60aefa4fb168357a5ebfe27fc5e47127a76d536178ee6985f4bad5e9f2d041710f2a9b7d3ade67c623168eaf8499a0610be82741798c4c5a5e8321df884ae1d8193fc635a5c31ea994f0e957ff6781c6297bc909f566ed35)
(pk 8 27 0x57c3755adebb6d06020f798ecfdcfa644c43916e30fe7cde3164aa3e7866c4366d864fc073920d46039ad27a72bce99eb580cde83309fb8c6b6625f413798b55a2835b55af32ba6e852152c5a3f28c328e29df6fc6a1c8118bcd0fd410716bbf039b1f41bcd3cc338ae75f9eb49e5873ecbc974f6763eb163edf9923bc867758dbd6abfc969d358724552d691fd744da8de6b0f66335f464f6a757e8822f9bb875367279fae58736debeb78c4f21a02ba63f474dc059a505d662012b8ce23e88b4ee4fb37c83f10367d3f36c27c61bb7c6717d0cab03979a449e1b3cdf405de5c6f5de34e03d8718ece7c9fed27fa91c072e239eb87b9b4f2cfcd8556eb1b18c3709cb9374eed29c9f9a350769e7991e6cef7e3ec180f6add))))))
(br 120
(br 154
(pk 8 32 0x7d7daf099422cd689fa8b80e10ea828f49672f25b4552025fe75d225798abeecd5051d24133483e45ed8ab2af080ed8ce75c8b4907abe1717274ae21dd51f722e1bcd9675f8b5ccdb42fd52d80bb6a0d6741f71de1de6311cb3465439f49283cb587cb5e88766cc08044cb959ed708a0dc9173e16cd9cc6c59faa7e5c6b7a9569125ae48eb33a456e556ca6f34da876135a19e6dd40661bee74ace07d5674763601c5c7eafe283b6dabe824fb9baa1316f9)
(br 160
(pk 8 19 0x12cf63f66994e93a9d2fd5e5f9d159d3daa7debb4e1db0e095d2760da7d9158751f58bcb3588e2bb160edfcff1271f779743927ea35a14453a9d9cfd707df8db512e0512c0819f3eee995fa9097cb3a65a3394e6b38e821b863a095cb5bd994e35cbadf863e31fc5cbf31887755cca7af0712c6b27b95c38942d7332d98f627997ab870b4077b0bc2bda5565f8ad32b9864942e25f2c04fdc741ee19d8bae46dc63999639bd83dc6f2e7c54bcdec3a748de687bb598a012532941e1c55d04047e253d9925ea0f963de688be338cb5ebd385779791db)
(br 178
(pk 8 23 0x156652ff3aec1474fcf6ceed15f756d2e07599d303309f70fba78dbad95c13c1f094cc6a95583e131db6c86754e04c23bc6f23b876ad3eaf39bc8fb98b21c2bf54a76d9e45732b5ad18edf5c51f41c02f2eb83772477519708bf073ee15c76cc023a3587746b127ba98b5fef60383e2b750d88715cbfaf13c573a7327c2601ad8ab4e24c052be229f39b29d54f2e0386b7dea92ead91c5758701bccc67ddc627c1c1699725785c6a7491d807917986dad1de29c61d1b1cbaa734bd9952731c88f7b84c6596c650729f5af3155253e3b0171572ea3ee3e83f843b66f72f)
(pk 9 31 0xfa4fa4abf2d41794f5d50bcf6c62fbfd28651bade6b3c222ff4d5ae41ee322d2e921bad221dd34f41f37eda98179efe935874fb82b5e63ee7b37d59c535df8674bdb6a1d4ec8fae9cc13f41339dd4e4797799ef6a2e4093f4ef321b9b6a4f4b29c61978aec883b163161680ac386fb6c8ac46b7929874fbb6abf39cdc5fb1841c2f7b954e0f25f22359cdb5d183ef85b655d3a7a7b22c43ac46b19c9eda9cfd712c720f1929ce62b89556458cdf891e31cc6cc2063083d87334e7e631eb4db9701ccb9f0e77efd38e6e53e44c8a5e9722d5f0d9ece7d415c05e617ed94deba5c83bd71ed5617819d4a703c75266a5f6a38c0b6af3663b133bbc262d4f71ec2f9f152577e952a63ee1ee83b521ba4a70985e3ee07ab21ba8fb98b2581d569f3b27a17e136a17d87315f49feab68b082f3239af))))
(br 119
(pk 9 29 0x7b2e53fff1b5d118c49d3efcbf62b5a7f2fced3ddec3efe587e2a66d05f4318faf77e3d9d18a07135087d6380a1cc6c0da113b33cca735abc7dc0a690ae9fb0e1ecc0a266349d2f5caadb5bf5797e76e34fa3893bd9816bdb571d9cc221af86bdafae06d4d3dce922c2f038365af5d723afd1ff1facd27bf718ae4590dcc763a3ee294fcdc630c81c8b5c8ee7ce959cb0fe718baf8f6587e3f5c2b6fc570757e376603a3810b506af1c5f2f8cbf4f19082fa9ffc5159cd6217a49f5275adca2970eb39d23f359c7915cb6a38c1cec7437fbedc98b5ac7ea093dad1ac5645a7b8560e5cf18cb02a7fd38a0ae5c6411fae957c06d69cc6c2d60e84c6a716b5a3b718cbfe571ff9f1d1d86c655f15c8e04a08e9cc8b6b40671cff08b81418e824fd1cf836572fc0d982828b59f1a0c6920b8ac643257378fbb19f42f087190bcfac14c518a494b029fbebcd8bf2fc3217a7cd67e7e8ed38a4291d1f80f220d89a09b98fbb6b2e1ece94c3b561d250827dcb907c7e257148eb5cff74c3efca731edbcc2261fcda7b8ac1de36219b39837e5876a0b3e1d3da2c3a46e2e6887dc22b79fcb45ce941ed47bafed)
(br 114
(br 162
(pk 8 29 0x4a928bb22536131a5c25c3079373ec883ee9a5c1b3aafea93607e7c75913f54afdd5159f0170dd1728e5e4f96bd73e91c9b652cece4fc93bbe90975b0565e7d3b8d3520abf8930cdbe986f7e03eaf15ed35a5198b2e4f9e7e2bd70dc8eb3f9b22c222c910d9d0ea8dbd712a2f0d2e4f44db692a97d285d913f9fa1bbb59ac37dc5e0cb3658cfbb45e3a0f644fec20d87d5e434106d3e8b9f55ec28609dfad20d9d504a94f7ae62f6a18b4892f7d27b0575485b536b41a7)
(br 113
(pk 7 16 0x3ee7e5c9c61f7420e043ee9e9f22c25af13f6a0e41ab57b6a1b1d73ee5fbea9cbf6518e0c75079f1fdc384c2f491ad916d53f664dc7fbf6d506f5d259b36a2103cd85456b5a7710b149b3f799733e0be9ea44ff1b104179f8ed527432c94c2e92ccaf74aa5f55bed)
(br 176
(pk 8 20 0x36a31cdabd847d3a54a6c7426d392e3f3b34697b0e3b8ce424bff82db921338cb6286e36a9797fd691d3c9dabfb465811dad193ced338fa765cd1ffcff8a93dd2c15974eea1fce27fcdd6c658ed8b12f25d15a719cab6cac3ab60cf4e9b86ed790dcb90785e137ef840f9fc5a6900bb9364d996ada21bbcb0bb4ef411c3cbebf6cb36da5d4e79db6912b68e79fde16e44a934ad2c2af2c4fbf18659b27abc6907c8e4216d596b3ee9726f695ee26c947e1793de47dea4dbe989b2d0bdd527bcb08d2266d8107)
(pk 8 22 0x646bccb49d6b4b86cd1911ab7509b349662b227713ea4db349f95e5a7e84a978fd4120ebd9b361fabcfb89b3a6b12de60caff11bf7598ab39dc5a65a83843f875ca1bb87afdb0aad665b342566ad61549c76ea3f41aa53d59c6ccd132e4fb90bcd8ad2fda13fee4746d0d4e97da8db3a10fd41f92d7877aa5acd256cfbbb4ff8ad6b443bb4fe7709cb8824376ed40cf3743a5dfff5cdb7ae4b9d3f84db51fbff4e2a488ed46950e74d05667a4ee33ac3bcc3bda43098833653874cbce9f84beb9e60e09b6b5e128b456130b6bde43776edbeb1b8da3637993c367e84d1ac7e25ae5ad09ae1e9c13ea4dcff1367eea0491675b313e5c71d384d3fbd7751add35329d57b64da5fb46df68ff08ed71faf0f))))
(br 95
(pk 5 17 0x7ddb5bf01a4e6ca7da31c8376616b222f9b26d9bdaf276e1578720e7701)
(br 113
(pk 9 28 0x714fd3f8ae0f287539f943a7abc3a4fdebd48eeda8da0d914f47dc67869f06cfd5ec63cdebdfcff3093ec3843a2652b4a1c875a1f687ea53f19d33a53b1606d61d957e71d0e831c8c98e6c9b538136ac8a9c4d06c9e4fa9e6d2c74f7f88594a315fb4bf1ebb5a736d505b1b7aeafc56a126e723422035280a9755b20b64b51813f5c7291346693cd53065495c3df68e83dd8d067a49ec8abde7a2616892c4a63768aefa1c9dafa80a8892245ab619fd706e19eb89aea311f9da86c23f7aea365b3039c27f417189944a30bdb87149d27f0a9950a7ce2dac7ea2c2ff0bf48b32cf625e51077ee63a722af2b6bfa704d36658fd3722defe31915f9f9567b86a74f70bc8b7ae268fec88866d4e7da926d3ec88941f5397dee585a2e535829770b53ed17534522045739abd8ce2a9c520fa4882c217b871c9bc7eba08809399f55e9f72ad6a9f3070878c6b1f85ee1c655fbe8e877b43a9e0dcf93776f53b)
(pk 8 29 0xbc829d751f1d9fde7382ee2a4bdba6adae5d59171876acd91cc3dd53febf0a76dd551f58a4b230a07e15799a7dc1d0ed0476748fd9153be867fe0cd064e750f0d61f7a9fa6f716d6d04e914ed4a70dd6c7faf36f8c328668ec4a6939522f2b6fd491f7f784fdb4bf028a0eda15d3211c8fa5ab3492982f7ebaa291ac86a3eaf59d27fee7364ba9d5e4dffdb6519dc42daba62d4961ab0ab97edd05c73e1417b104de7342eb359c373ff50ec292f175599bb66da14fde419a554645e368b8093645625ef61f8485399c3e1af12e7b978eba6eb79c85e280c64845af2354ed855b7fd5e57edcff69e49bdb4307f0adb730a7341cffbce07d87444721db6d6745c7dfb4d1df88a5181))))))))))))))),
(pk 0 0 0x0),
(br 170
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 126
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 138
(br 121
(pk 8 30 0x1d47f689b6740e1e73bd901aff8ed181a06950e4738e97d1e1a6df0457f5391a06a6b7baa65a5d5b1c894fe594bc360f1f9d1f72308c26154686c7e0f3db02baa17478e5bf6b31fd92b782eb3275478e80f8c1f8c9d01acd1e8e05b1df4eaf5dad018e9f594596f91eecc759a4e1b01a9d828f28f887f2880ba1705b6c7dde56bc7fb0653729a3bbeaba77eef7a4e7d3fbec070a0c8ad1a5815371cb6c8e073adfa5)
(pk 9 32 0xcf2b87dc50f8e5915acd1e57099448c23651e723323787acce8bef5d721ea4e59755acf6ab6d4a23ce2b754f674369c1f72338990260a1f73bef3888ebe59fd846ea1e8ec5f42a3df7be1183a474e8f0135de5b1e5e0d85f5a48b5ade4d74bdef3ee130308e0c9d6faee9df61bb1c5eeada9ed56034bc0d85738cfdf7563c680fe273946658305fd9b791bed563fedba91d06160680c2653b1eef8c1bdd457c556a91ce048a3ef2cb6c6aadb8d5f6fd3aee9408dffce0206bd80c2e97dcd456d6a484cc735cf6020371393ebec1e6dbc99404e8765e17dce0e678348e2ac1de6fbaf9e5f182d8e328d54b04064be3ccba23c8f2d46850688a0fa7bb57d67012a1cf60048cac0c5f1451f8e423b0f5f6d1038eaba03dbe156085ebb6d55685a73f8570373ecd2f1cabe0cd991bec5d8afd42c0dc705e065daba36cac5aa94f5071a6d8954a4297a0d1bc646abeea0335dbe3f1d2ba42a5118d6ea85e0e2ba8f4d))
(pk 0 0 0x0))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1.result

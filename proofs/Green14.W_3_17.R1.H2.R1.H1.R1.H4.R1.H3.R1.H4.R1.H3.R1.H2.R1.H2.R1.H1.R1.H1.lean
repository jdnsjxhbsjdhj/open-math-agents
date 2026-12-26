import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1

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

private def cellTable : Nat := 0x100076800301ec7ae000b90002a800724000b60003e799e58000240041e00022789e180001c004360020a779dd3beee1e076e0002f000153b2ec1da75cf1bac791d5800841d474cf3ba47a1d1800221d073cf4b9c7a9cd8005b400100e5b95000cb800094000c4e3b8d000de38ae21c870e0015c709c1392e04001b2000a86f9bd37ede1cc6ee000cb000508001f1b86dcdcb6d000c78007f4003b8d9b650001880075c003b4d7b5c6c1ad362d61b46ae000786a9a98003a1a869cdab4d0007e8006d400348d1b45000a58006e40039e000526799d8008b400028cdb3500106332cc19c65ccfb2c68195342ca1a464e00175000a68002299063cc8b1d0006e31ac619262cd2b146e9898003e400158c3b0d000b88005398460e000f06098130ac04002a6001e5001128000817c5ee001c65e9798007d1785dcbeaed000c82eaba17e5ce00165000b52e2b81725be000ea5b96d2feb64001fe000590003b8001016859cb4acd000af2cab2400148b1ac45a9618005840007a002145795d8005195c56e00073000a28000615855cacaac569552beaa40017ca9aa5000cf8006a15053e001805394d8002d94c52ca8a94581492d6a418851e000db0004b8007bc00020a1a8500023282a04004089fa7d0002827a9e4003589da745113980026c0033a001b30000e8000a1344cc9aa644d93126e981384bca2a5d000ca8005f12c4ae000b04a9298003192849c96a4d000898005e4000de00082489218000d4003a6000270000f8000691c46e00013000052328c11a45c8ea2d0010322a8a40043889a24479118008a400076002170010121a864003f600032429092168410e41e0004a4190521e8211040c8fa0448101246804002ae001a7000d01fa7e0fe3ec7f9f4490f980037c002f6001763d8f580058c0035e001b63c8f1800630f03bc799dc3d0ed1ee760f83ac929d5000858003d400128739cc3a0e580027c002b4719c5000591c2704001e46f9bc390dd800454003106d9b5000f880013c0000a00043000ff1aa6a0d634c6b9a4360d1800520d033e001b0338cd8005a0cc32c6c99500081192644001de000d0318c518e620dc30c74984518c180038c0009a001d02f8bd800760bc2ee0018a2e8b9800260b82dc5f96d000b9800608b42ce0009c2c8b1800438b02bc5a95d0005d8001ec0033600219000fb800000a829c5494d000e514a520aa28c55945000aa142500ac27e000f62789d8005bc002204d935000f48007809825e0005c258958001d09424c4c925000831224809c23c5691d0006b8004340021045914230898002bc002a2001f9000dd10a42400090419042188110e404002ce000450003580015c000bc3d8f41f0790fa3c4002fc3b8ec1f8750fe3a0881ce000fb0005180023c00402001ec1b86d8006886c1ac378d41c0690e23440017a000cc198650ce3207218c468c5000628003986017e00087000c30ba2e4001542d8b5000e280077c003d60021f001090aa2a05614e001f2148510ae284003ce0000c1384d09e2640037c25894160498006604811e000650003008a2204610c2c884178418002d40010a001d5000e18006a83c0ec1e875000360721c03e0dc1f86d0006480029c000e2001c1000e6062180320bc1985c0d02d06a160400ae000c3000720521440019e00105000c98001a02408c128440982104e104001a6000e00781d800614001200d835000468001fc0006e001e2058158008801404e00066048118008201003c0b81d000498000b400070058140300901a0401801c0c80c0700503e0202a00c3080430001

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
    ClosedState (140 - 22) 279 (0x40000100200000000000000000000000000000, 0x20000000000000000000000000000000000000000) ∧
    ClosedState (140 - 23) 279 (0x40000100100000000000000000000000000000, 0x40000000000000000000000000000000000000000) ∧
    ClosedState (140 - 24) 279 (0x40000100080000000000000000000000000000, 0x80000000000000000000000000000000000000000) ∧
    ClosedState (140 - 25) 279 (0x40000100040000000000000000000000000000, 0x100000000000000000000000000000000000000000) ∧
    ClosedState (140 - 26) 279 (0x40000100020000000000000000000000000000, 0x200000000000000000000000000000000000000000) ∧
    ClosedState (140 - 27) 279 (0x40000100010000000000000000000000000000, 0x400000000000000000000000000000000000000000) ∧
    ClosedState (140 - 28) 279 (0x40000100008000000000000000000000000000, 0x800000000000000000000000000000000000000000) ∧
    ClosedState (140 - 29) 279 (0x40000100004000000000000000000000000000, 0x1000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 30) 279 (0x40000100002000000000000000000000000000, 0x2000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 31) 279 (0x40000100001000000000000000000000000000, 0x4000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 32) 279 (0x40000100000800000000000000000000000000, 0x8000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 33) 279 (0x40000100000400000000000000000000000000, 0x10000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 34) 279 (0x40000100000200000000000000000000000000, 0x20000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 35) 279 (0x40000100000100000000000000000000000000, 0x40000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 36) 279 (0x40000100000080000000000000000000000000, 0x80000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 37) 279 (0x40000100000040000000000000000000000000, 0x100000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 38) 279 (0x40000100000020000000000000000000000000, 0x200000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 39) 279 (0x40000100000010000000000000000000000000, 0x400000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 40) 279 (0x40000100000008000000000000000000000000, 0x800000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 41) 279 (0x40000100000004000000000000000000000000, 0x1000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 42) 279 (0x40000100000002000000000000000000000000, 0x2000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 43) 279 (0x40000100000001000000000000000000000000, 0x4000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 44) 279 (0x40000100000000800000000000000000000000, 0x8000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 45) 279 (0x40000100000000400000000000000000000000, 0x10000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 46) 279 (0x40000100000000200000000000000000000000, 0x20000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 47) 279 (0x40000100000000100000000000000000000000, 0x40000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 48) 279 (0x40000100000000080000000000000000000000, 0x80000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 49) 279 (0x40000100000000040000000000000000000000, 0x100000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 50) 279 (0x40000100000000020000000000000000000000, 0x200000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 51) 279 (0x40000100000000010000000000000000000000, 0x400000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 52) 279 (0x40000100000000008000000000000000000000, 0x800000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 53) 279 (0x40000100000000004000000000000000000000, 0x1000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 54) 279 (0x40000100000000002000000000000000000000, 0x2000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 55) 279 (0x40000100000000001000000000000000000000, 0x4000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 56) 279 (0x40000100000000000800000000000000000000, 0x8000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 57) 279 (0x40000100000000000400000000000000000000, 0x10000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 58) 279 (0x40000100000000000200000000000000000000, 0x20000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 59) 279 (0x40000100000000000100000000000000000000, 0x40000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 60) 279 (0x40000100000000000080000000000000000000, 0x80000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 61) 279 (0x40000100000000000040000000000000000000, 0x100000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 62) 279 (0x40000100000000000020000000000000000000, 0x200000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 63) 279 (0x40000100000000000010000000000000000000, 0x400000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 64) 279 (0x40000100000000000008000000000000000000, 0x800000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 65) 279 (0x40000100000000000004000000000000000000, 0x1000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 66) 279 (0x40000100000000000002000000000000000000, 0x2000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 67) 279 (0x40000100000000000001000000000000000000, 0x4000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 68) 279 (0x40000100000000000000800000000000000000, 0x8000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 69) 279 (0x40000100000000000000400000000000000000, 0x10000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 70) 279 (0x40000100000000000000200000000000000000, 0x20000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 71) 279 (0x40000100000000000000100000000000000000, 0x40000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 72) 279 (0x40000100000000000000080000000000000000, 0x80000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 73) 279 (0x40000100000000000000040000000000000000, 0x100000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 74) 279 (0x40000100000000000000020000000000000000, 0x200000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 75) 279 (0x40000100000000000000010000000000000000, 0x400000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 76) 279 (0x40000100000000000000008000000000000000, 0x800000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 77) 279 (0x40000100000000000000004000000000000000, 0x1000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 78) 279 (0x40000100000000000000002000000000000000, 0x2000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 79) 279 (0x40000100000000000000001000000000000000, 0x4000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 80) 279 (0x40000100000000000000000800000000000000, 0x8000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 81) 279 (0x40000100000000000000000400000000000000, 0x10000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 82) 279 (0x40000100000000000000000200000000000000, 0x20000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 83) 279 (0x40000100000000000000000100000000000000, 0x40000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 84) 279 (0x40000100000000000000000080000000000000, 0x80000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 85) 279 (0x40000100000000000000000040000000000000, 0x100000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 86) 279 (0x40000100000000000000000020000000000000, 0x200000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 87) 279 (0x40000100000000000000000010000000000000, 0x400000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 88) 279 (0x40000100000000000000000008000000000000, 0x800000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 89) 279 (0x40000100000000000000000004000000000000, 0x1000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 90) 279 (0x40000100000000000000000002000000000000, 0x2000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 91) 279 (0x40000100000000000000000001000000000000, 0x4000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 92) 279 (0x40000100000000000000000000800000000000, 0x8000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 93) 279 (0x40000100000000000000000000400000000000, 0x10000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 94) 279 (0x40000100000000000000000000200000000000, 0x20000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 95) 279 (0x40000100000000000000000000100000000000, 0x40000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 96) 279 (0x40000100000000000000000000080000000000, 0x80000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 97) 279 (0x40000100000000000000000000040000000000, 0x100000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 98) 279 (0x40000100000000000000000000020000000000, 0x200000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 99) 279 (0x40000100000000000000000000010000000000, 0x400000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 100) 279 (0x40000100000000000000000000008000000000, 0x800000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 101) 279 (0x40000100000000000000000000004000000000, 0x1000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 102) 279 (0x40000100000000000000000000002000000000, 0x2000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 103) 279 (0x40000100000000000000000000001000000000, 0x4000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 104) 279 (0x40000100000000000000000000000800000000, 0x8000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 105) 279 (0x40000100000000000000000000000400000000, 0x10000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 106) 279 (0x40000100000000000000000000000200000000, 0x20000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 107) 279 (0x40000100000000000000000000000100000000, 0x40000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 108) 279 (0x40000100000000000000000000000080000000, 0x80000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 109) 279 (0x40000100000000000000000000000040000000, 0x100000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 110) 279 (0x40000100000000000000000000000020000000, 0x200000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 111) 279 (0x40000100000000000000000000000010000000, 0x400000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 112) 279 (0x40000100000000000000000000000008000000, 0x800000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 113) 279 (0x40000100000000000000000000000004000000, 0x1000000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 114) 279 (0x40000100000000000000000000000002000000, 0x2000000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 115) 279 (0x40000100000000000000000000000001000000, 0x4000000000000000000000000000000000000000000000000000000000000000) ∧
    ClosedState (140 - 116) 279 (0x40000100000000000000000000000000800000, 0x8000000000000000000000000000000000000000000000000000000000000000) :=
⟨(br 136
(br 119
(pk 7 26 0x2ed7a066caf26436c90ab97d5ae8e17ab2150ccd2af9288e0f2a356bda50da6db756d129529b28582b15d117a4ce9e2f49503609b67c4703f7cca6c2494be4394e4abcd4a4e808bc1504a7990e92b5f3a02804a75e9cd322f68f77963a56736fb7401f31ea244e89ed2e1cdd17bdcd936f5d2dda8c7774d325a30d0d936e7)
(br 127
(pk 8 27 0x4a9b1a55778fae1b58ddb23b4bb5df75c7a923757a6d3e5711f562552ac2eaa25f5c1c0776cfe61c368e7717ad3a4f332aa024b181c6dd7cecfd14cb1cefa4a27fd016e38da7c1436f79dfa4c383f76ca78f46d470af8baa95577f5d532a75c37df93e2a4a1879535f054ee6cf5caaf1d3f18e06eaa579d88aeda9858e6fbc04963364aad2b4948eabb6e9db5636b8f8213b0f2b5dc3a2b71054feddab60a12859b245a052b7d6be9509440bf8da0252b30e1f95591692bb48e25617de69d7c85cf88b4fc9e4ae092b8b17a479ddab17fb8141f87e508e968acb35571dc39b2252a576a0104a8c762d0b6ab49e23d3bf6294a2b012b8d)
(br 131
(pk 8 32 0x264144c368e9ebf2a61c5edba7ddb18dd7b05c62a31c5946389b882bc63b6e35cdd17c43c9e463d5d2b05134ca2b95464ed92e6582d12c263e29dd8adc52b05645899ba36ba3b37533b71afc63f5e2fb0513f8e3684e7c18abcab8e89edb905ad3a1db6d456c585393c07c75a75976c478c6c175e36a31fe9c778dd7b89fdf6aa4ab8edb0be0e0b3b77122d2b5578e0128b7f5455df27894857ff231f6d4553b6eebdc48e15d6654492b9b4956e8a73752ad7d2570e8ac1645baf7dc581cd9b75545f3746dd592786cd5d145e89768c6252d5a9cdd52900b17ea515bba03c586e56e3927edd5578ddb1b5d7b04dbef95503463be0d18edb916d3)
(br 163
(br 170
(pk 7 37 0xc3b18d8c688b0495447acc9f5558159d905a561bdd815025af88fdb3af12eeb57ccd962c56649537cddea511e2739834ac57367a9cd64c59ccd8ae6cb5784f00f9eab09543b56aaf339b8cdd539cf5423baed5e60e10fcf05b871ccdb9514b1794dee8c7)
(br 173
(pk 5 16 0x3a4a321463fd4c7515602cf6117ba91d3b2cd1)
(br 103
(pk 6 29 0x2fa583aaa36efc93aec5bc1e282fd60277448f5c47706ff3e8de8477d28d845e9d91dd50b77531d18e59)
(br 107
(pk 6 35 0xab8be31bfdab6bf11054e30bf556ed5b5dd0d78cc80d09e8911e75cd80557bccff4f8288f213cfff716cf3ae0e62f01778aea523b68ac2a2c8c60f94364a52dab2a1b8c7528bca6f7)
(br 129
(pk 8 22 0x30131e0e1ea4fef305c561984f5510d5dc3a760f41f1e6eb5596d9e2145ef92428993185492071e9dcaadf5de51535616766ab1edbcef5bd09a5c6319baa73013b2a722b65e9b54ef839df35dc395e6e96cefcf18c0738dd949e6efd24f423f36a575e7d3569592cf07bdc6eff909d977c1cee27b2ff18dee420d79c957c360ed5299240c85576aa77aad3203a5127b20f2eb48f5fe535290f79246c7aca0ce4838b60c841ed29da962b3b2369d8877f4cc6b9091dc9e7f6529a97a638cc79ea95aa5b7b9dfd58c6076f9f40eca52931a94a6140fe2eecb)
(pk 8 37 0x73093d1c477ff5e1ba5b4edb951544531ca3e9447ec927a63b76a2aeba22a533402e2548cd64255033769c23f01e6c278053fa63908da3b48319b013906bd84f5293744a58b402dd854ff08fccdb8a017d393750b52b09e0df353a94894b87891cd1c5f8891693d12dd8d83602a552da319059c6cf55584f52912962c8515f4c23a493e7ae22703e6dd9ce255b54a44a58b374e7dd22b858bbd78a1b0355639a3bbac16c27baf52929d5b44a5c58b42dd77f9c838af2a9da31deeef29a58720f29a0aaaa98e8c760b77a010630fe984a564dd4501dde8e75f8703d14b27f05fa4560c7f18ce317aabdf22b74ce482d27e13c8a954ef05038105fc7a31c0dd32eb483ddec27a2b4201ddf3671bb26ea2b7796c5f03f4a128103cbcd3ee77c2e833ee872643f06298501a1972a2abefdd6abcad5))))))
(br 94
(pk 6 22 0xe57dad126b0a9afa636f5cd7fda011376b0107b2a4ff5cbd71daf99af5522a74ff4d6d33ed131eb3d5279be5d)
(br 80
(pk 5 14 0xd6eb9a66b2fa4a5d60a4f1395b29d493fdb588f0548be62ecdf23)
(br 86
(pk 7 29 0x7324f36caed927c560760b17b5556d37654428e0dd55c76028b5162ce39c6ed07a49159b60bb623dab03a9c9236edaae31b564aae1c6bb8e153a7de2b927b4c230653779a638c95e9251c6b9fc853e95d1ef6a503727caf372038c72cbeb58bdd7)
(br 72
(pk 5 22 0x2355ca70f68f2e9a695b1ec1132ca5f32fb8da6affd4af6213ff32cb94f828bdf5d7)
(br 171
(pk 7 28 0x18b7feb34daa4703bc6888a3f597dda804dd49e3949e2fbfcb795c44ceaa3daf98a3f5baf60b1b4ec8e9f2e9a62693dcfd86fdca71fdca01531bd1932835156addf52807946d4a0725537663a4a654a878bcaac77c1e7677c6d15b565e80f2aab94ecf21c1328dc4997a88f257ddc5d37b4638daeecb147f37513239a66dd1)
(br 116
(pk 4 13 0x75dac845f71ddf6ace307cb49ea3c4cd3)
(br 170
(pk 3 4 0x38fce4f29c53eb)
(br 115
(pk 9 41 0x3873d93daf8ae6d909b3cd3e92a522afaea22f71b636f1b016ed1171c1b05a63b166e955a1696d503b8964a6ef4639a6ea031b718eedb6ec040e4c8c63d3748e2981dfc93c3dc77f88c706aaa1caa253ca99704e607ab037cddb60bc653cabdded3b77ba9a6ebd9e5971fbe198546af98c69f75e0aa496518e5334c8ba3c0ab27b5f60b298dd11513447b561378724fdb515a8a4a60ffbdcaba11279b24fe3927c12ef88f7b8c6c160b6ad321be4ed52990bfd46aa40bfbb4e3b5f769fd82a3f1e0704f27975e360b608c6d5bb62fa22073740aa2ce3819c71aedba257a42cf38e1e2f4c67fa3c93d15b7dfe55c6c5d8cda7bb6c782ac168881c5f67b5631e9951c5a485ee4aa068993de322c38d2a0778c4a5dac166ea9dab22d759eff6d83d93dc7494440eaaa8f69a308f27b4aaa96e2076abbdee532ca31cd3a5)
(pk 9 54 0x2568f0795ff4870347635150570e4c8995588e4a7dc169d947f7ba853d2bf5d499765b70aa454a3c2531fdd28f55d7b2cdb256aad7d00bb51288a9c9545d8d73750b62cb2e22bb281b4c829a46cc6ec88f00f2a664a8301fbbba466ca7d255797d70182a7ddac3cd4af601c868f3753e9214d4e0a36929f77faec1647364157b62cb3acef8995b7fa8f55cc3b6e42f756d375c44c693d0dfbb8bbaaba4f5decb29f93c554ecd1eed4492aa9d4ac209511774bd42c5d8d749e21e24ab75df62c5717d946c1ef94a72a9dbe9baa549e4c91c60e5136be1505456ed20b7596ab8beeeb8e6cb8a4a7faef6e629f5f5e1081cebeb100eb0624ebeea7c03ebf675fde5b1623c9ee22718e24f3752aa77d03456c5b8bd8ae59463b2b98d8072a9f765df62cb2471bd7aa1dfca63fdd13d0b6dc6355c4318e718beedbfca735ead24ebb5bdd824aaeeab694e5e82aa52aa3f17dab10f7d3b23aae0e1e90a31ca775e334917f8e35a9c8e0abba75c18ae9f49e9347bd89cb458897f925a3c4c0bea7039ab556944a3330182a2415134c8928c6dba237d41651f1128f49e29cdab6a94c2c9503136d9ffdf2d848b4ec8ec59b2eea63965cd18ed744d3)))))))))))))
(br 138
(br 102
(pk 6 33 0xef36474450b7d1346f214954a8193c57ce51f2a7652ab7957cdd6ec6f53692151ed56477d0573b6d778939e4f74c51e95cfecceb752a2595afae3bf3a2d44a7233103363)
(br 114
(pk 5 16 0x17ab45ff711ce81dae560f4f81bc8cd6f055c70d)
(br 127
(pk 8 38 0x1c61677f6155c58af94d52a63a2b76c25284db1bf680654aaa64aae0955e9aaeef7d054b66e8986ac6edceff2429f7d93d2b388ae1ebbaa44fa4e353f69e6d8debf2d8c6aaaae1ed1e36587531276ee38cc6f2118d5752d1538b93da48781fdb3da39c7ef1d7647360ccb88256ab6ecd91b534125b697b5f8c6aaab32252804dd71c8e479557b9d861e4fd24fc16497def9c5279b5d33bc2a1ba6aaa96c576907beca8dd3e2f431a9bb6b79e43c0e49bf6d9910fc738f555a704aef8dae981f2a71fbd47be82a374febfd7122a6db4557e515ef4c72e9dc43e46e879b65b263c9263999949ef5c9de02804aadc56e1b2d3df07a5bf7d08d8de9531ee447fa6d98ff64ae58e3a3dabf7)
(pk 9 41 0x1b72c0ce33bbb64adb1a943a5abd512645bbef7807ca6c6c6c7b2ac8b7afee1b72f560180b15f13aaee99ba592142d82d5bbec791a97de4f3ddd738d27a9c636ddec150d71c6d555e47b87bfb06476167eee2beeead24b7438fdd1d8da954afae42357ef0240f542d2c150d8d0285fba9c8b77893ee744ef20156d562bbd8cc8276d2c668118c068457c82b6268968c57216ab3d01cac15c1938bad5731c71772d9b2c7a639c681f72882a15d6eed23d28c38ee02cdbb4cd9375630af4fd2b1695f4012949c5ec2d31d55219224b559871e89d00ab69051b089513a32ddd3a4a379a6ebcdb176f721eda566c152ee0ce3515254d8e3f719bc909b6db92529c152dd2a6d8c6578de411dc77a90638fdc53427beab254aebd1c76ed344ad42fae16e8f8e3dd1b8ec2eba162ba566dbaa63a4a42a5459ed64e9909d24ab65d34c6bb1e61dab22caf768da311a9ba6c2f630f25db3637bbaea57570e2ba565b838f277bdc8b64f019ab5d1e40d98767c7949462cd191c8b1b527bdadbaa561a4c6e212351eb34fa545f3631b1bdbc4b529bbee2762c7a71bbe0b7e2a3eecad72b03a167ba1257243a87609a6531b55c45a349ef653bae368c6e3aab7e0f))))
(br 137
(br 179
(pk 0 0 0x0)
(br 130
(br 131
(pk 4 13 0xb774d0ed159ba272d8bd2d25d929a31c8b)
(br 99
(pk 8 32 0x4508887abade0bbb38d7ea97d0b6b015bd2c664045c679ab8f313458bf60addf052f8a3844d0547a5350082b13a31c6330867ec22e3fd76921670eab0230910bf659c8a839df30179a2ee85f3320addb696ab4025107054902b4dc76c613916af3b0232b1bbc29d9841fa676c59d7cd5f7cc3aac0e959df45e3812b058b5dc64516d01f1630b6cdfada8b08bc2276ab402f684b10222d81d2ce36c60a3b33edaaf1603ced8a93b6221d53571c6ab91e56614595c62ef9de8cc82a95a166996d574639169dc564b2c91c89a2c0525365f5d9df459e4872bb09e3af80477d82fafb7916473af593af9152de5759b8ca38b13bebc5e45a2b848438be6fa01059df4daac55cebf05df45631f96ab74fd82ff5e2bb7a15cabfb4951591635c4e66527aeb73cf5375b7)
(pk 9 45 0x74d28bbf2cba276ad112cba729daac05aa46371d66377fc4b0ba6106245f2f1b325aabf3f8a92f839e7af5bfb2809328c73ff6e7d33f05179646e7b92e3addd796d3b77b494c96db965d729a0b16e8ed8cb317afc47bbda5d740a767b47b4e3dc4f7444f93af0715dafbaf8b1b1f64ebc5f456d33c9fcb6ebb499ba9ed15cac09d4eebdaaa540ba6ff694ed122b8a754b1e8160b8eaba483b08822ff217da7450ec5bc564c8b762d4a69b1ea9425128160bc88f1e97aca5347765b74acb26e85bbcbfc7ad281dd82ad3b8775e1fd6ea96c8b7472ea12a574d12597652b2988febc506da9f764c9405b74b375d7ba6eca561506d82b40a1dad381e889d092e94e2a49beebd850b15c99765b74ad250bf2cb28b038cfeed9b6095d30ac9da2c892ba2b75dd7861cbed385b8945696ef085e6ed6cff80ade88b7f684bb295b1)))
(pk 8 34 0xf2ea5318487a6ebb6d365e4b2804f2d560a24f3ab2cadc18c3d4be22cd52daae8ab789c85a5e4154e805d469d131e8c7d5afdb696e74859d769cb1de5f1a63da7b222c69f5d44b7adc34af6ac1c1640eaf5fadd1155453a2cc5aaa8ed9ec27b8fdd03d5815bb718b754aae45c2d16882516fd76dd2b3745b853e8b654fc82c12a1d9baebb6e45a57c3855d4eaccb156252e3ad3a160eeba0122ca02dbbb2959bbd79025f01baea8a762c88a2d1af375b717d2b319c7211d35153e0aa5bb1b22054f7e29cc6ebfc8b75b3ae15aa28c481c156fdba162d97ca72c6de56d52bc63223d975e2fbaa59df64eddea54025d555c71b9642de29646ec25d06ebcb6d511edb94c2bcad25146a54a74a3a48a0e961aecaaf27fc66b5363311b)))
(br 131
(br 173
(pk 6 30 0xdb91e98c6edbb328ac1280921d4a4b1bbec59c78e35c99792f5ab76adcd88f1b55549e2b8574ac6d5576e88a1d94e95363430331237d)
(br 105
(pk 6 28 0x6dbad5932ebd82a7613c0591e45027196dc76be45a31c48c6391cb2b78282aab95dd9032f5111b555314a9b1a1a4f)
(br 130
(pk 7 41 0x29e31d4a45eabb561ba3aef8b74bc6f0bd09eab9c68abaf6ac11779c3e02f20541d6e03a556dc6dcac14e9f563c8e6cb28ec5729bb4be4596b5f38c63f740a7963792fb058d9970e459b6ac82c12baf6e80b62d4ac7b38c68c7c559157ae3a1d980a4930da651143)
(br 76
(pk 7 29 0x6cae86d20f22b15bcdbf93193ce33658b75ea55b22dba1b6ada61d8d5b76aa52c63857a5236a2231530dd372a45ed955e39c0c5f237755714e5b74c5bebc8a5e4674e944615115e54eada8acba71a31cdb22ddd3641593c060aa31fbe4c7495d7a4a945e71bb65d36b3933a60ab8776cba71baf2d8bcdb9596eff)
(br 171
(pk 7 29 0x36ee2ecc95efaec47b6e96453a332577665436d8d4a2dfe927a9cadbd789969e8b13ff16f2512aee9dcffb74f8be31c2b9b80ccc36a9870e463a4567caf07b77322f4938cdbe38ee95d7a05518f8b03657732a97648b67c026c6c5db)
(br 107
(pk 6 22 0xcf2fdc6c463239da6af6e8aabaaa35e017695c8e2aa29f5657199595153bac07eca9b7d562546d22aed23d6646676d15e4707130994e5f52807b736f1618fd6c64953)
(br 127
(pk 7 25 0x6e938c6aa9c729c9765574084937618250545736e4f22d112da54a66ac12c91382b27a54bd449f964595345631909e369b18c027d8c7d22aac55b7b62ab23c876696e8256be0a91636c12afa226da0175ec594c6376d2b14ede26c6ff13)
(br 85
(pk 7 21 0x47ba6dbaaa63d5e23df8c6368c76dc1a25aac152540d1d31fba1dd95078277658b7fa67b10a7276c623acd25f46cd8cbe0ae479514ed8d82fa4acb0a795555b7067d2fc9e0349eaab041e8add796e22db1b8a5be957c47d289ffa194d8b)
(pk 9 30 0x3e9d35fb1e12a5975824744b559009b8998c72ddd90aaf1163027a2269b35bc4eaf53f5292e84a5870d95f18e71a2a9c8c74b03f66554a1b471ae93fba318638ac6dd6c6e77bc9e76e491f9c6c1362de6ac36b74ed6f13abd1296f38f3564cbcaab1d98f5bbf3a61df7e6cba92a31e55e41fb686e2b2380fb236fdd46383cabeeca226c91c1c632b97e535dea2aec853e7abceea3b111ca7495d7bebb26235db74565f0c65b989f46ea76c604ce3d5557a2b51534a4bd31b2bf5b59bb2a736f18e56da5389ae6c63736c23f4cbe8c46230285b1afab368df9f30eaa8b198f6e76c56234aa0cdbc938cdb38e5f125925e235d0e9b6cbf1436d2fb8aae0a92ed2da9d689fef8c164f855dd016abedc92e99be274fa2a2b6bf8b17f1cba719b72788cddfe4c29f1e5b8be71b05a6fd66b79a7ae89c9315121bf267b106c180fa7454361e2f453a548cd8d8c1bca3927c564ad28c78323b37c5d931ecf6d857371da6c7dd15c5f967752a3194f55d9ea50314eb763d25fa27fec5b8edd)))))))))
(br 133
(br 119
(br 90
(pk 6 26 0x2cbb693c76cda1c0bdf0da3631aaf8f7d516dd256a91d4a8942c664ee7f29cb1dd7033645f054d8dab)
(br 193
(pk 6 22 0x38d8c5eeac7d8920bedb3d1e5380ec9f8c93f7f77c128180faa0dbab17d82d6aef9b2f484df60be8f4073b9bec171a959e8f29c1b06fa8761fa16c164fc6bb6ed59323777c879533b644a48b)
(pk 9 37 0x127562444388bf6e4fdaa5e8da49a790e8e57eac6c999357aadf41c915a87a66ebb6ed560f6ae0af56fafe44887d591e2ae4543a45fc251e7bed5b3c9eb324f9f0da1e38deed91512d8c6e48a2b1e85b6d1b4ee4214bd077d43b31215bd3e92592381556d252a2332eb8db15693c1295ae1b02b1291503a4a4fa49882a2d6f7f22bb814f722a2b3247be71844c50a876308a91522d93ae6c71bb9098c56ed807912442a6243aadc3a1642c8f46bc82d572c729d2a3797c138b1a1c12829afc9e2f8cc843d5d4e55db255f9975cabf7d0be382b2f4df4568eddb49217b83019b717d7a016d96ab11e3d3b8bd71863095cca4f21ca7e364d7e26fc5f0561ee9ef63305c669ec153f05579821af18c2fcf88717f6d27ca7f322f42548aafc70be6cf0e01cfe2bc182a874f89a3331791aec7b874aead6601c8afe578d7495827795314f85f06e647742364a9e8bd7d0a92bab29e43bafdb1ecc4a9f254bc96419be31361b07254cc8b3ab5e82fcaf1c7ffa916c60a7d2830638a069571efd8f0d762f564aa25652786b80f5f2b5d5771db7613d0eca70551af63d27f5df46c129b4e3b579e8f)))
(br 113
(br 127
(pk 6 18 0x155aaa8f476304a5b239ddc72ab4ad9558f953b2d56d8c255b195c8515b5f438c4286c72a63524afba4f)
(br 176
(pk 5 19 0x6be4e0e56b515fbed3d9fb568765ea8f28f3303b0522368d56647)
(pk 9 37 0x62cd5a224446c6665dce34921956dc99609249f8d991fd2515b7456abcab7687625288b04149917c7fc5f7c000cab5642912db63ee88903214962e55a709e36f2a4ac92648522e9d058454977a424ca45b1fd762d988cc1c76c675293c82dbb17c17af24f5388ab7932956c6c59b2ee82b4f51e1524f0fedbc4f3b7a79a68cc9b631aaf2a77c8f74e35ceddbcd20e4aab5c95c558dea3dbb05774d917fae127b6d8c04b54a72beaa6df0583fd1492c89dd706482dfee9b4aec64ac27336c72a578d748b05b74901727a8957d4a44a40d15110b72595b0116f55455dd3b20e35d8f3ae070a926aa2fa47be0315cc57a2d92aa7055d71ae93faf16fa3cbd2c955905b6453856efa88b44da4ac6db31279a655b1b5f76dab55d22aaba6eb8daa3d0e1b1bfa3ad493cd59e1db9536303d1eb51b582c578a75b1ba4fcf5a710e93cc16bdd50c27ebf8b75cd917cc9fb55bebb449fb6cc9fcbd0927e8ac955dd5a725712a5b540423c6d25436e82e54b352eb8321b93dbbcf37c3666e981c156a8be0159525787a3c5dbba31aaa53b546c6d25577dd720b3fb635aa3818c843f3662bfd7e88e7b05b09ed56538ff07a7d24145f4729f6d36311dfc150db2bebc538d8e8f1b1c5311ae6c81a4f054aad7aac7)))
(br 107
(br 99
(pk 8 25 0xa70d74f56d5550b52952dad504a4ca4f75d82dd79b2ef9163b6a7aa5d7488d76092a8be3a6fe2fcab76d576829332b14e4753f1ae5b63d82c82ddf52daebdbb0575cd922d7a29cc5a392a06db988949455bae9da5670f255a7a3cf222a29f553648b49ec16ac5693d0b76d31cbd54993f21cdb43baf2f53b19bb6c7f75159d3eb81bfb049546b82abdb6c643bfb1564aa14edba5546bd15d362add7c9e8ac7fa3c9975cd2bd60caa4495b65da0a4595d6a239b4d7c8724fa3d0b36323916b4fc7)
(br 134
(pk 0 0 0x0)
(br 96
(pk 8 26 0x1593c14b64738dab5fa8f6dca7495dd163bafed553128f24a14a7f4d278f48b77c18be439c63a747edca3d2a863c394f69e33271a28d57a28a4b47d5445654af5d78317cdb054417ab38d8f22ddf21db7538076b636dd7ee88883213c0eeeac735658f80a4827062f8286aba2eedda4e32da4a3893fae3f952abee75cb1ddd34ae92b74c7ef27758acc612ec506256db6bf2796674d751ce1c5b5d2700fdb6891bd6cae2397c5d3d76c6dd1e59eadc675cbb193c8a9d724f95c90f477dc3c83959d73df616db68a024c3b5f5157b63cb1e94b630c7a1d4e5b147a4f050565b53b56a78b7a78ae51e669f4938de5b714e6c7df35f35488beb30271a955b16bb1b4f76a4f38e8f01a1d8f02ad8d2b950d91acac3b79598e3efb924f2392bee1615d163bc7)
(pk 9 29 0xeb92582a3c12fb222d7c954e319a63b488e0a4493e6abb4780e5730e95a88e9a88390e09582dd791cb1fae1fca823c9f61ad1e2b9b41118b2a28f4707bf04a5014247a3697a858aeb34ec5fd581ab95edcac1fba3d9ee5582ab89c6d4ad63bcb4a63ba65b0782b1e9115fbe0cc5fa3f8e239c383ac8e1c87a3d46aa4ae4a538074880fd3549d7951d7efad80f0745339592a8b01e1643a4548e5e9668a5b7921d0b2f45b58effa3c9115dd704affe394e596c60d7c955d441151e81364a0274d478bd8aa2ec8222c7ebd49650b7f8ae3d25656276addd2578eaa9b196c1474a7064ac2fe29ea4974e39562c955561ecec955550db95d591425424087abdf8197656a45f0548b479146ed67af829744eed2d9c62fcac12b541521d0b51fc71e6ae8a6d29db736393c17cb1d22c16a29db49160e3630bf22a9456eb96c8b1ae4aa8ccacdbf7c58e6d75e3a538296527b101d223a95f7))))
(br 95
(br 169
(pk 7 28 0x19e163e7ffad4d8d8f71d479da5e95c15dfc250af44420f5bd6ac16332ebcfef2e3bfc576105514eddf280bbadd8dc49e80caaf58b6dca0ab62ac6d55d6ae38ccb05baf77c128ae416a23676d5771d6af77f7682a76ee830ae8b17ca7)
(br 135
(pk 6 27 0x8aedb760a2ba94c380b74d0b3639512b15b747965d7bbec162cbd34d546d2165f22c0c031e82bb2aa8c715824fd0974d825013dbb9fd0b5291b74a5e8be6c6b1c4adfb8e2ba6495f7)
(br 127
(pk 7 33 0x1406a419950dd1edbb0582a7405d7a2256bb5f02a058ae87635cdb2658f29e23c66ec76ad25af86a6c7148776ca8ff6c6e26355d0581e8b6a9c4da4aa23551b1e13c5ed291290453571a3dd78ce5555859167c3614d3eedda4f)
(br 187
(pk 5 20 0x55e22331b36c5f2c9fd82c5a948dab1c573632f56ae3857aaa76094a7)
(br 164
(pk 7 26 0xffb744f1ea290ad4ae17c1501bc97d529dd285ed28da870324382baf8957d80fba5bc4ea2af2ee17c0dafbbadf06d0fd58ba17fd83dab072a74f17a6d638db9280a97cae0678f479e7b45dddacc9576932b52ca94894a22ee94ee3f7ca3e88b1ddaa52252416c5b76ee94fd7a4f)
(pk 9 34 0x2cd2832afb720b766466436d4b05b76e1d0b38ca702b8f48a9dd8c97e7a7f3b9ee8f376e1f5f28f36c108afd90e5d0557e0feee788bedab2559b3b81cfe2fafd7a5bd1db7d63a4a0945771d4441490427c9f9e318a3cf4be51efe2f59f5513ba6c279b28f5d105864cf4520b2f50e51fda3bb3e2224b27a2b27dc7494fe5ed1e44bbb3fd81abbd1e153b6a3cda3f97e352d8f4db49f4790e368328f17a49f7eda2ac190eed17cee23c9936ca3f1ecf24f7fa527c613ea45ff60e6ed57210dbff3c0e889df377b71086e2b03e787aa02457d9937693d4f8a76ceee7a2293cd58d9ad1e1159bcf7faf4071115ec5e98db30e79404bd07bcd280ec7279a0abe1c2a2273eec61a9275631884ff360fcf01dde915d29b77faf45de9d486d9b7f06d9ac52155c152d83d24bd3fa1c14319d78f4d97c24fe1efc2faf45ec4414a760b75e0a947dd8cd5b6c992fd0e0d638db16307bed47a7da4e31390ba6066a0a2fac706a2f96d1158e0ef25faf493f8e71cae36d3b82aa4632f5639b494a76f8e1eaa319c6d594e457f90f9e0dd1efe7ffd76ebd6415315dfa4f3fba66dd1ed2aaa95da23c5f7919aec66fd1957b82c75b76d55cf63dc7b5))))))
(br 127
(pk 0 0 0x0)
(br 126
(pk 5 18 0x6da93c98fdd37124aa88a946ea2a072ab58ee1d2551163dab55d7)
(br 91
(pk 6 25 0x2bb56b376976566c9fda5da771b566f72ecafb67b3538e1e92982fa60ae1e871ce114b157ae24a851b1a2cf6b1e25bb70ed51b)
(pk 9 38 0x29c114c9f8d68f38f4a438be52c9e0befe571ffa745b6bd013af808d8f059be03375a980c9477ddbdb91b774eea9e5476ccc8a0db637b333450b0fd5b320ec6c7b09ef7774a37e416db0ccc561b3d077338ac5fd16df6ceff664416515eda226c9479b777ae77cefb6c6c1511456eea16edc163b7d35d95265663b20ad1e5193cd4ebeab1b19ff5493cda58e1fcda9c6c663fbfc7958ed8e3c52c75fbc9be4206e457494146e115682adbb06bd0b5664d9955e876cdb959d36cbba4af8f2a17f763520b0576b0149eb33a6363928d9b2870ae1292abd0da9daadabd787f728b892288b2aaa82505494481bb82a36a941fa95dddb91638fddd7885a546b4782bd1e416354ec8b21c9558f7eef8bb04a2c7ebca3c556c2a2e987e074a9f19edd570281ac8d5d1f552abeedb1db0aefb7da88b56095bb17dc3963a8a290e5977176d8c17e8f445571b4d8db664954128f525a521b684c41515c145d9ba956dd25143631b1c95dd0ba3d4e3d8ba5f6ac88c2dd92d82b1ec129d573158e6c6aaaf413bdc878acb1dd37657632d82a4a2bbeaabb50b55ca75290ef86622d8dfc36dfe438ae956c6a3c15dd42f8e25622dd8bb254be4ab8c58fc382a6e92b8f4245755dda438c636a4a5796c155536329dc74c9d))))))))
(br 130
(pk 6 49 0xefb8d113634c7456fa4734c1ce317d159b1a31ca7e52ab04a889be69a2cdb7bacc6eddb4bfc14b72d1293d6eeea16a53161365d5c5ed44e45eef15c4cb1d8b4955dc729d2b672d)
(br 134
(pk 8 51 0x5b14d336da79634568eeaa06a9198ae8121ddb6116f5c6e0ac59317a76f21555aed1b82a22c593ab8b4be077d054bd22c6377d18ecf1b4d8d0b4a96e93d0d940ab040e8c758f4b08ab49aae08eebd0b7195eb78d734d82722f83c6ac594c1498ae6ea24bd4abeb5f4ef6e3563d03054564d1915b73a8ec1372150ee3c23271d962a58f608c69f38dc39165ea4f15eae3be431fe4bd1315d0b29c8e5bb9554d8c633b94f1ba04c52d45ecb73d0d6388dfc08cc53adba762167511c591d2c45796094edb9daba31c4dcbe853b1626e68a4f34ddd1782acf03a1ac775d948fbc27c7)
(br 120
(pk 0 0 0x0)
(br 132
(br 127
(br 119
(pk 7 18 0x2b6963d4a76d7cd91b60b56ba2b28080ed940255656d9522fb45012cfb08b858b1d55d28432af6a3d5775c954928c751e95aaed59169558ec55b5fbb1925af82b264e318d57a5271d4784a03963a56c16095afa54d96ac876e84aa370b22dafa5582cd906bf1622598e29e5)
(br 109
(pk 7 31 0x20976b550b8a0152a4a98e3314fc8e3976a3c6336db78c74b163a9e51f0eca3d7458fdf04231b8e8e4f0928f21402a58cb01952570588f2b01206bca93a56e1dbb7129e7f5f9c6c16848251997704c388faf84aac55963b76efa4aaf0b1da58e515692adadb32e9b5f4032a4ae02aac84f4c7256941b858e351f2ad7c255ba760d9955bb057a26111377e52517a014b3fcedd3105df915638da8abb56fd7)
(pk 9 37 0xa924ef0aae29bb25255b88f299c8c68c74b6dc859af9bab7494c5a9a31d2d11424450b463f6c1d76b5622c594dc495582e39b3571ba0e037572bb8f14cd2b01c5296e894a13aedc9f8e36c80b00be38c6e49f97a963b478b70da3bb5c9f8e9b2074ad18fd3954ec29a8f76db6975b777d14eec163d362de7236c16ef9bfde8c755db2ada8c718cee5d77c71d1ec16950c7af86bd2962ca3d05a16b705442ef77d4daad7e2dfaafc8abe5379ddf691605c4fe6ec73479d76d560aa041af17bb258e53a9108bc8f1b7f3113bc0a9bb4e1b23903af4ed9511e11f11a3dbb63ddf793169dc639b74aac711172858e36ed0b62db223daad2ae3afcee77de50ba7e41642d8bc04b1d6e222dda56c5bbd4c66580894b5f2ded39bb01d4cdc918f7198b03b016ab716ed821f8d717a9ad3998ed92ef6914cebba94c71b715a777c367f77dc3a56e29577ad3f27ed56ddf4c5b84a4ef53794942d56dda0466d7e5895ed928a614a31ddf38e0ebf179320addb608c66da8f37c478cdd3cbd7)))
(br 129
(pk 1 0 0x4b)
(pk 9 50 0x256280c34d63914a534dc389caacc5a3b059b6b1c63d1d132a34cda0941821531aaa71412a3c0accd5bf11e331eb09d39126ae7784aad00a047a472e89c12e022c715d6e03d7d9e52857c2e3081071119b87134479c63d92b97d10849e6991d638c6095bb774bee38b1c18be2cf88760dddd56ed75791140550ac72ea256f6901f995768bc4516f3b984af15f50ac76addd2f8a5c2666123c7a2c707715d31d08570aac75fa252b19bba5d2fbe81a989f89c458e2c769a562c72b8cdafb0a4a23df412bba5fec8e44ec4aa8895d856396e51ed304aeb15665d19bbab215cbfa3ddd163939b0e427556805b6ac76be2290ecaee511c203ee82511ecfa2b4dd163a2cdbf4d25ed0c254bd5f8377547ba6ef9c65d62c5e2fac752817dc6efebeebd2a2f2555bc0d4a50ec12b891d2571de52b777d8cca62dcf6c23690e33277aa52ada63f56277b75e98418842b1cd1eb1d18e2c7a2f2e3b4cf782463c33a055f4776c5712ab6ecddda7476b7a6397c2feda36b8e84d7d75a5d940220d121d99ab6aec65bc8f2de4d08f3d0bbe49d3ea3c0b6ade892175e5f69c2b410ad2fb930b8f8260b6ee3b7c6991c47a24b79294631dde536aa5b3c0e920aba6c5bd930992f5c3a54dd774eb8f570dbe573d7)))
(br 121
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 135
(br 124
(br 118
(pk 1 0 0xbf)
(br 122
(pk 0 0 0x0)
(br 85
(pk 6 17 0x4b2b97a35ce3439ba51f0b22b718feb6f6416ed1fdd6015b8be368dbaa98f51ed8cd26ea6485d294d8b)
(br 129
(pk 2 1 0xa54b)
(br 164
(pk 6 27 0x2df692269be332ddd785b4a713baa94b4f2c74b3974d524b1e90ed0ba6a5134a708f444fee1c4ebd1dea443a7ae8c7c12412bae1cff4792bef16a56a970e9577b142d44ae4af1653)
(br 181
(pk 8 29 0xb716f55774dd42cb1cfe5550b549bac7a22d3d82ef93235c4e96d590885db2da4a226e94ed5b6d746d357478732d0ecdd74d454aeea162f96394ea3d0e1df88da58e85baa89c6959fd883fc44719fcbd5b98baaab2d9ab1ef12a492ed5bf792ae231f2b2ddf75163b6cd9ee98f17aefd5a9cf677bbc021a659bab74c92e1667e16d313765636c96872f86032a8726458e5f217aba516d1da09255439ba53dc512ed016ed9c8251ab8ad6e2f9b2d7ddc74e2b70e4aa876d7d80d2a27baf035f2a22d7402f4f4ad0ba3ca51c699368775e8a75b8697125543bfa6392b11ed3c6dade59ee8f70e2ff745bb49fe0117bde255dc5f76b0176c5e93d2895e9257ed32215d8d31dd78876b1e8f29d88b1e1755bf)
(pk 8 34 0x36c29476ef0aacfd5b5b6025edcc9bb8f0c3f74be7f3baa70648afbe51fa795b57a17cfe97527b4572b3bec7a64969533258b70132baa92b3698fc5df82b2aa959ae3752d0b034f835eef932c597bab0187a3c6deafbaef8fea2c05c6e99c81a4bb8cc29299325edfbbd8b52c08336ac6bdf9fcdf55c6d3bb55213ca7d27b3be5b711dfb685b8d5213bf8aaf757a4adba27f1ec3842efd31c6a935c8597da46d933ab3b54e775ab163b8a16e322b6e90d1e557162172ba7752b17cbf29d0e6fb16d3c1597a775158daed96e5eb175551779bad2d5932c525)))))))
(br 118
(pk 6 17 0x69a138cf70edc447a8cb29c968cf606876e38c6a26c6719748e94256fcb28ad0ee5ac7374ae865a2b6dd45c704ae9989b19ed2d44a7478194f2b2ccdbc26ac8cb1e31c478b)
(br 115
(pk 8 30 0x38a0174cae0575d5546997e575b2bc82d457bdd7bd8cc2b9b7072d8b5e92d6496074a4bf5336e159157edb457afc18afc5ba6377d92ddcf73eb301bdc914cccb2db06d5b1332d09c70ae825db6ac8b6c6368c6bf0ebb2e8d71b6b769ba60f5997cf38f1b1e13c2ddb66eebe2dcd376e545baaa6ee9e8ace3210be95212b5c69adc5d9db60bf9877791653f74dc76c6a76dc2f8c3b6e160be34e95de61dc38f42fdf8e34ab041594e6ec2c2fedd31db634fb5527f8b4790b36fde60b574782b18e25418be2c7f66eb16e3d5c3631b1bf8445b1bbf91ea8b5f7120a16c3c76dc6baaa71864bfa9214538e6d82ad5a76c2bf5b38aaad7c572de943633d4164ec36e1784a72aa5718d3ef25f389e631f7642d2ad5b04d8c849dc94a7515255a7de779df7ea56ae2b29663d1e4c93b5e9bec5b1)
(pk 8 38 0x77547b0b4b874ab1651e4572b7eabaaa5feec06ee851b6b22cc2c4adb1aa5bb512382b692dcb2efaaed318a1ce2d25ba1606c126631c6c7db36c630157d37638326eb162751e923d5f8525014edb711e804df4c729aa2ad5643b7685b540f579151c51f2ac49563e31cc5a17450fbc4eefdd92e8556e2b79a6a2603e6fdd9402155df81a63edd82609b79dae918e17db49c557cd8c63c1ac8d8e172c60a1daf957daad69c8c73d62dd344b49b18ba8aaa82915b1aae965743b0aeb2213ddf845ec2ceec32f))))
(pk 0 0 0x0))))))))))))))),
(br 132
(br 127
(br 188
(pk 6 23 0x2562ae5ed391c5d94f36d8240ebeeec538d0ddaddb042615c5d42e6c860ebf4b0fa55cda3c61c8fdf0c6262f3b10c1d8b0ac955b)
(pk 9 33 0x85f5e1b1291d2aeeb54a7bebb8ab52e95d85216fbb6d916db48aa62995c2da2de2b0b78598c10f5eae6df792b1bb9a966d94dba36cc5bae71a7642795594fd9df58e4245ad88a5bf5cbb0b1e2f11085606fdc5768287ec118fb6452611d0b048721909871760ac8722ddd4ac2e502ec58e87c5fb77a9f8d23f865d75c9deec6e53ceba55d32eb4a1631c4461f8a59705c88c362d2a6d916477696ec4a53c2e8709f82bef96c66b50ebc536fbf82e69d79587e2ecf4768ea185394b0fd3b1b23ba9daeff6055b90d16650890ede37c0b210ea1d5cdb21631bd8da1c532390e459d786c5b5f4081d945cf4017d77b1a18bafc6672daf176824846371953f9ecb753f60285987256638e9681531e18d88622a533ff682fd7dd90d0e0db766e8ea07aedb1c6363a7f6aa2796e076be9de090daa95445daee8985fae7b6aa27a04e5bb2b5c27e609766ab0e470c87e40bf882c2e8661d027f0ffae4382aebcc64315476ae1337686eebbdc677516951d1f2550d4f8a0a7c53bd4edc582ee87c4c7a968737c9a3ae267f2396e1f850ac0795896cae362cb28ec1282a3342c4ca797a43f368f))
(pk 8 31 0x58e21db918e1c52d9648628f8ae7aecfca69beb0baa596e2bbc87d42b1d15dd5a616d94e2ea20b727dc653d0c85af82ae68aed590ee68f63d8b775942f9ffbe95a8a162ec274ea4236b09b62efab5177a4036e376cdb056eebca158eb45dab18d9e3360ad5d710ac7056ca5bb76afd192646bad397d2b67bc8bb56ef8c69dbbac15aa8bd94eebc5e21fd47bbc5ceb3d6a0aa253717d49f57230a3d27bba4c8d72f8c6d5a16ed056087eef6ab16078af646176eb8bf0c5bdb08eed8a415bc7a331b46efa5d0fdd7b16eba19188a8b487663a2b51b7a45d572993))
(br 120
(pk 5 20 0x6c894e7258e5acaf686262fb1e36baee39185f3926d4b5ab83d55)
(br 134
(pk 8 34 0xa2b48d0b6ab596e057439371cc3b5685a562e02c57c2d30e951ee942c5dec87057a79d4295705e647fed8abeb1defa4f18cd8cb78abf63c2ae63463ad3dde93cdb2ae464c150b1758e1db7f42c059b3f58b1b5b9b626e243b9929bbe0ef5f4b4f29e2bedda4f2afc71347a07f27a2cfa2667140e6c6860af388f045aeae3b5481d6f61326afc150b49e31b1e5b8e28d8b3f8075b91695ea814e8d6efa369d8ef6dd94ad1d852ca4fe6994f48b5b6d3c468a5d7b375cd62daaa57d2dc7ba82a16b1ddf304b7050164c9870457e89ec58bb21ca7aae4eccd9f8efb4c9e8b02a99df3193b58e25fd07ce71676c613867109b97b49e85a5623d5756b5f8294f608254b18cd8cb763f0c9310b72d24f7faba19a6c22ed66d)
(br 164
(br 166
(pk 6 39 0x19c942a24b6076da23dd5af909d76d24872c71d73ae4726c3b0bc22ba284662275fe53c4d42fd9bac5bba532d38e8d0c3b943a5dc4c5eecefa5e8da91)
(br 135
(pk 8 38 0xc1512eb9aa526dbd75137def09fea74b3658f4ada6777906d15bb7d7792b83dbb4342ec9c90e4177d0b529ecf636c7da6334318f426cd3e16ec9c61856ed3d5111f7440f6da7f3b95d4a6175c4d19a95641b5169ffac7069ff8257942eda8a7cfea577c5f8a3aec3fecfddb6942d47a88547bca57b9111d851923da75f285b12e8f5d13ce345768be0acd9477648f4cdb0be2bb565b88f199a69f61539d325f5d5b5d5de9f2e8f51142580b3d84678f24748d306e47afdb2c82bc8eda4bf6421f18cffac59452e08bcaa3fe7f9125d25496ed0b3be2a950c6d639bb330d3f8524434d14b7217afc8bbec12eb3f7b4f87f5909c869fc5d9e770782a9e75c1be44478f594b5d52d6f6145690fbc8c67fd6f6d522c0e58eef8b82b1)
(br 163
(pk 0 0 0x0)
(br 137
(pk 8 36 0x77db6b7654937513d193bf3b316ee1f7995a4b9aca55696ed2c80b1b1b78093b3317671eaa548f90e41228a40adf229e845440ba6591b375d74240591ed58f48720b010fbba13fdd8816dbbbc8058da5a110edb8210f91b3f98bb6631dfedbbc6daaed0dac9ba330b68f4ba71a2a761f215b180b546dbb7690efb6b65d37c7ac114d087d6f10850af3a894ed20403bb1b7123bf65d762f6f2b7d15bba6d229da6ed35f95043e0baf77c571b29da2b15fe48271b0987558b5e4189713cf5e8adcdd36690aed362f9a0aea942d00a49b619f5e98e0ca2253a5b76eda2db5cd3752a62fdea8a7530ae625b37515ba68aef76bba5bb9b9dd45c372b910eeb073b8cda257238f)
(pk 8 42 0x490899fbe6eb6d717640ee9fd7562ca6458dec2ed807d17664fa54b7aee8bb2bd4e53768a7cfc37db629c0e76dddfe34ff5d94a94e948e26d1603f894c2214ed36d7b9962acd355562ddd2bd0ec6dd6d77a77f4f74dd7b9ace34ce57fdceda32f4ed49eec8deed91646f785a196bbd940da355518d52ca9693f3bdd448ca72e0be7056c1314b2dd8f690a06d4ee2ec8cd2a4688ba6c5e10166efb9752b75ed314e4f75434f96be97aefbbd950b1715f67bc829b6820d389740bbcb5948d0e597b392115dd7)))))
(br 166
(pk 9 50 0x29fb8f82c78c68923a2a0169e43a05cd6134c79164439be2ecae4138fc3d720953a49b28a5b92f294f76d68a7d5a8915d7eacd07d6385718f669c7cbd719a3e4558e02ddb0ebb35d32997a5b07a092c75a6319acaa2dae14b9a5396eeda1d8284057ebf82737167d53d9a4243963adddd34d84fe9ff6ff06ab37044b4f90eebdd7f666c04a7e54aba69da290963b89a6abba87dc8ebb34980378f07769baeb83d82810c72c4c8f94d703366e08bb7375f31f8b07bb48b13ca3376b866a05172b915f653ab30e53dc74f9fc87615ba4f74ca66987c8545d4a755d2a5a5f0b1d9a5dee86aa9c66db3863faed3dd78bec2c155ffc82ed21cbf10e2fc5397cdb70e6cb09f8f1b78275e6838fcb0a48cd94b6b9dfae75fb6416dac18256eebca78aeaab5f1d75bf1dabf676e5429faf5721723dffea8a78bf0b3c8510a170c43deee85fca7b58e2e7412f09d7facd76c66adcb1ce4424c45135174c4794c82c29633755fbb7d719b8b19a5731bdd6b560f177b431eb2b39c60a6d6783a5390a1637fec790efa5e905aa2e58ef7713913466291)
(br 168
(br 135
(pk 3 5 0x1ec574577a117)
(br 163
(pk 0 0 0x0)
(br 131
(pk 8 35 0x3ecab382dfedf8539bcedca8f54a92f6c3d7e69269a7b25f999a4250cf0b05442da3d53b3f6aa948f0daaf9d9136012ffb552812fc1beda8bb28104a5ba9c53cb2d771c54e1128c9ee9b4c93caf86ffca627ee0e6a32ec83f4a8a95dad3f754ba67b935d7b995f9c653402771304502ce826761cce8712bfebaf23a6c1079b21c822e0a94daae648e088f5a79fd02777924fbb0a333850fa77695f86adb5f93f3b7a50223c8b5156d7e14ec1e0e76fb527b4ca6ebc5f8168fdd9cc38290ee98bb1339b5df)
(pk 9 45 0x182feefaae897929a7e2b8e424ceb4b750dd34ebe76f9a7fc137a2275fc1631a49c660b2ba226cf5cc15e83ded85471eaf3bba0723a894ec21ad6f82f26ca56425d0391dd73af9c9810594f475addd54a4bd15d0b133659fbae0723b9acffe1bbd6ed734bd21c4a5c74458b365de4736d15844faed307fce962b97759afbccfd53b23bbad7c129a6c2cf21369d7e822adf5d12f9ae4f0e39dbc12b5fae03f5bc94f2644a5c7456abadce3a99d7318b756d959d72bb5642cdb9c71f5af545af84971c8736f05e467d75729e9618b5ba5e742d58aea54ecee6ebafedaf82a8b3652782523bbae6b09a6fa538beff362eca5a0458e2c3f6c29218ae3bc88a0a1eb71bac16e2576ac432c299b2dcbaf20f9207917af8b18ae4ff6d57eb9a6ae71b4a35ee6a4aea0a1ed511e26a25c4a6814b6ac7c15dc5570f76fb00b22daf8ae5bb56971135696631a4b20a876dd61a5ab71cc390e36b0482bf14c2994af54a411d61f55dc6f2d56fe6ce729df584d31717c8e0749eca5aa2ff9575e467262f7))))
(br 126
(pk 3 3 0x8c75add7)
(br 176
(br 108
(pk 6 26 0x35a2c5d8de66e330ed58e369e3dd2d66b77a6b0f77c4d55d95ed9f9ad4e3686953108bd644c37b75f399daefc47f2c7c5391d)
(br 130
(pk 8 34 0x24fd67b7f30a2c2dafa5388f40288ba669eb05730fbd6cfca7456d552e026b93c7bd715b68459ec6f0117fef086e952d24b677d695a235b773b74d2a3324165e94ec1688bea2f5c9d8fd02b74add4cd23bc81cd6343ba85b8bcbbddf5322dc391c15734d34acb77f75d8499cb387ff5c34d8bbf39bd52becf6c3ad6e1f86a8a56ebc8b3a6b7b2e7b0d9439a63785143a9c7a23da54a51892c913f52a96f63651c2001dd8a73bd37845c0c3b0dea78fe8ae3066870aa576579be53c7ad27761c8aa241cfc3a3f0edfadd2bd6d50ef567038ebad8b2ec4ce75cec3)
(br 135
(pk 6 33 0x1fb0f5cdb3f49135a794f4ab1eabbca1304afa957e5fa36be86236f97e6675c45a3212c8507e596dad7fab7621ca7bd7fe7f9ba5b752cb590eefa162e5b97cebd13aee5949327731)
(br 114
(pk 6 20 0x94d25c11715c7ad0c8ee6e7513179d95ab7352dc69db0bc8be69a190434bb338560729d5723)
(br 129
(pk 5 14 0x1ae582a16438bbcb548e8607354db1a412139)
(br 119
(pk 3 2 0x5fd5e717)
(br 137
(pk 9 27 0x1304faba643d7448ae0ccffb1689176143b4936c5765226b76a85d9a2dc2715aa422ec2d3da79916e31e23ed382987176a734ac66ec0b74fae05298bb2c6ed7780b89602c2ecffa4bacb0a7669b45bf3442b43419ae32d4a7f19934c05b5596d14b2b75149e28b3484fe5d2d964dd4515c1e5f69360db2a045ca776b09fd25156e5b374669b44327b4ca895113fae0acdda5a1136af0594c1593afd35b9165369e36e7005a89c78216d1d96be6e5a058f46bcad774dd4a6959464f19b2a2dd16212be69b162e88b0d5c18b265f8a6982b1b5255729b1ea788b307ae2195a16e6b3bbec5a544d0859aabafcb602c7a53c365fa119aabe18cbe8930754a7d10dc90ee6ca562b90faac9a33716539da0d780b6ac8b36d57ce24e094f22d577fcb111ff815b99c11f14ee415f975d52f05fc4ab16d59fd7eb74b7529e81491dabf5ba9cda2df08bfb)
(pk 9 43 0x3052a07f5c8b52adca6377ec20bc1039c65d0f9df31fb75d02bf2e8f5df01e1db012ccb5b875d6e6c29bbd3c771f8ba95c79de0aa622ccfdefae1f9c66fa100fbb0091e8fbbe590785db0505c512a6f5445f346afc9178b14dee4f3d82e724ab72995a65386cb59fe843f5c0ae4f3686d27b8703b4f6a94cebad331952fc9087dc5f58f74deddeeebabaf198dae6a894e69a4f2ded12b279a75716a5a224cb55d37d015ca9659530afd7aae2d36858b64f4add48b734a707a8b070b34335165d18d2b298da33517d36d255708b3065b3466ebcd34955ccf27fb2d9094e5aebb0ba6ed45720f96b55255729a29300287d9a6c4c0f839411654eed9ab74ac84ee531b71ec22de4f755136c665a0f792f89526484df49f9c5d8f44d1544a72c689365d52b2dd2c5f2d657963cb9fca7b4838c71bab5415a8b566f94f071b6385079876d721da4cc7f8c8174f77c118a3d334997cdd22f91b3ebaf17c786efd5b80c17aacccbd42dd349e4dcc94d03baf37512698db1ea90af245b49fd2d84be5be08b4fe66b1e69be96e363e19a5d6c66a9ce39c68a97942c4d7d5134d9a5396e93dd319bb485d794f55da515d761ff))))))))
(br 180
(br 114
(pk 5 23 0x167b357327e576faec6d265156d8b734dd20b6085b52b4aa278bb03a1963e71d)
(br 129
(pk 0 0 0x0)
(br 119
(pk 4 6 0xcbfe131acea253889ce5acd)
(br 90
(pk 7 35 0x6bffe223d4a6d94c7c21ce6d2b2cf5c4cbd62ccfd415053ffd6d36acd66d7782a7d85f4d65c6721d72aca072396a285f1fc5a6d17711b72b3758b016d7dcd1b8a26a27b05fe5b42cd32dc6821d79d8b6027f6aba82a45a56d59a633239681d15ff572c739)
(br 169
(pk 9 33 0xe8c79b6fb3a85250ec8b0e998d3bf39777fc1dffa50f677fd14e51120bbab2eda16ab90eef83b9117f9c605671aa453ed08cdb69db0f42ceb767f4f8b79d0a7f85badcdb38f04e95ae45a161fa12fdca1db5f3fa7c14ae77e563fced2baac710e57696b3bbdf5c45c4ca636863ffcf7e4ff2688f3ffbceeec8daaba54fe9256d26b71d93badd12e9bbdc41f9ca695a95d4f6745d3e0796cdeb037cb216b954097aeea76ed4f8876d7f58f20fd621c796659638a925563cdbb729af993ca381f3e210ab716f8b3bf2b04259ca92ba72aff43b3b8cd2b7653b76a7d8b7754ca734c2ed698f65c221fa01fc177d6e888bee6bb46f2134f285f01215d329d3f1463c15af86c9bf40511456425a0f5b9cd968d7bfdd37753ec26994e0e29dafa9ac986de41fcaf6ee94cb5af385d5a43b8963a16e6a761f4b6154bcbbef62dc983c66c143b17c877acda04575833d6c175052d96fa5303b09ad4e6eb1636a5669915ac717d9eaecd)
(pk 9 40 0x675b9638f63395bbebbe157c0aecac9c82a2ccc722dff947356e92a25afeda804a643b267bdd4cbf496f26eb16efb0616adab1c7fe59590a886b38da67d6cd0cd45ab6a16eafa32e56beefbca012ab77ab6a24da169f1b59afa92a0580ba90a22d558e7f497fa8b3bb4e434745e286690e0ae68cd6e3a810d03bea8b4f39374a61f617f9638bb6c676691d117750ed0242d7c7435f4dd7f81d44e584a658e2fd30e99ad322a9c334356394ee9a88cd3ba18b368d66c51292c729c8ec13bb29a65b9696c5d85ac9835c8cd0159a4d2adf57ecfc7c2fa78a6db2287837c982d63bfe3ca9a101830ed8b3377c8af9929ac722f28b1dba6d97ae2a242ef616ac576b1b59a2e5a3a539b2f9acd6cd1dab8d63cf6a053b2f52f76ebd2b29b54fec5e74fb09ca299d2c5177ce325a1716da5b25f90dc95b88604a3d792f54c10f3778b226569f75d6536166818bedb356e8b79214aca6a527f4fb4f42df57ec13746d67ca698e84b6ed6f4af5adc8b2f50b130391df5cd1b3934d2a2fb29ac60adda677fc31ed7d85b6edaae9f1a7b6aa545bb3fa58e4beeea2b75ee2b74ace34abbea52d3dcd22dd59d0b65131b5638bfb))))))
(br 188
(br 118
(pk 8 29 0x1185330162ec35141e2be49a93b151dbde809176b78dec38d68c3b0c2837aa799e7e1a6959d0ac1d8657c8a23430a4d359ad1e522343149143ca7e3a46b62a874e6e3c4fc464b23d77e358d34e918683c558c819eb4ad2a3a2aa184fc23d613f6714e9e0e8c38d6b1556f2d8bb09fe97948aae1d14fac3ad6876f35a33da12379b68ec059ad4f5d014e3d1173704b71d43016814ac6f4d7b1567e91548d32a86f91e6548e9f8463aef4448b01695a4f42c523362de55748a9fb294d79a6d7a41d46d66bf66b91ddabc157dcd65fa316e95b0b55d545ace8765493cc146a20f13796b1a5b1f)
(br 174
(pk 8 32 0x111c725a7b6b9e5f5acdea2c790eabbd98afc7434a9c6fd675f448b2d86cfedb5f9d7bdea9ef89c7494e88eb4ec8b528deb445dd35e2c71c9e6ef09a6d5626bca6ea2b5bb9a95ba8981c8e8a7258e30add448b6b3a28eb1b2234eb413e9be23464ba719bedb6b0a1361774d348b9a45989683c821a7df29ce32cb1e5aef7b5b9c82a8ecb1c270d111b50b1765f70a7fee95734e4f76e94f62cba6da7bbaef238b1f1e1a2654f7cd361430deb17068b8f6b7d66d114131a45a891e3223c6decdd2cafcdb3e1729eaecd)
(pk 9 40 0x12bd6668d6cd0f775d474dbeb0477f5e71acb2e3e4cc66c0957c2498594d4455d9ad65cd634363e1959ab71d29b933a9c15ddd130fb9b9c0dacdcf0b4acfec253a44ce03fc86dcebf515bdaa5380b2da7cfe2ec5b0adc5fb36d389525e0ade4436ae99c7df758cd72c788bca489df64899ad3077d9a2eeebe9b70e85a3b15f4465466c56d76963c2936d227f34cb582ca45d8987c346d1d58e6b93c19aee95ce131a3b0c16fac871adc7af46bc5729e1f38c5e4f42cdb4ade58b056f6ef82b548e0745432d2c7359dab8dac43bd4a22efb9a0f34c3345ddc1eef756777d041b66994b85acd7354fe54361e18e5a85bba698aee9a24e4dde7763a891dd5de0f66a1b9a92734980b5b83bca8ba950daacd3445c44ce2b46f4976394f66adf35e33b359754cecbda20c08ceb6d51b493b8aa0b72b967ebb6bf769cbba86ef19b945d5777cd34d783e581e196134d49e1f3fb4988b45ad329d9dd3765cd456edb1614ff4bd735db456ec81c1e7741ebf45626b55b6d3fa48fa6f480f00882c5387d13bb8b5494447bbbb262d85ba29e4f3166ec0a1b4dd7ba6b75294c4c682da7ecd19b9cda06b4d91f723)))
(br 136
(br 196
(pk 9 37 0x5b8d99aa54a5a782ae690eefbca0145a4f67ca85babe94e88a883d3e369bb5167444a729a048525e41e95a7dd75898454936815bceeedb0482ed067e8b79f4add30f8ae26341161ab74d7a7c99360a83ca777b4f75674ac4c876b135e45e90e72dd87e8ac8b375e41ed3cda02f1631e1994dff8265e2ef1352b29de44b375cd95ef85f85ba8b7fa149b4fa4f21d115107b546d0d58e2c7ee9115a77c3709d4368d4906cf89aced3cdb0797358a3acc1cec167715f0565a6eae037af76db4db5f807eb37da6b7f8da8ad14d7df794ad2b454a5e9baeab735fd107bae694cee5d4fa76262e07239c845d6fab721d3e533bf2b9d2786c2dc5fddade8acee85b54ef54a5a7beafdddc167cac3ec2e26c7c31f5dd94cafa26f6ec71357f6f06b6c87da2087c5742d279b352c1065dd63c6d3dcb238b7a8de652e71abbbc1b241a1ec281f700feedff82438be5132ae15bc83cb45b8beb0ada26b7d6d3cb1de59e884c6819eb2c724f1aabbde97a35cbe61da783f1e6b0d22c9aee85)
(br 200
(pk 9 33 0x36c0f0ebac66ea59d844d16eb80b74d27b6d445cd7567d60acbbdf25689828712c3ce4b58a82b2d829771e37e3201fdf7d37ae2432ab1c3f183ac2dcd9ef58f4b6ee878282b35d10fcb1c0ec25b57163bc99895ce5cfa34d316b3b050b49e35869b1be059b688b1e33224ba05fe425d2d05064efb5b396f5c655447bf0b16b4e554c6b7b7113755bd6e58e721a75c77cf4d90b1567ebfc7a04ba8c8ebf7d02e65b633148f3ed3e425ebbcba269b0561487ee9a22eaa2fa69b1e262a4870fcd94cd3d61ac22fdf464678b304bb14fd9d570f24f1a715152ad34d845cd342aafd5281f71ac35fb199377becedb43f056e69b23a94d744d7aa5d7d53f755b8efe57d29a9fa22a2ea93ddd6aac7054d3133397464665a0b145b0c01cc1eb9bcac7bbe93c15a2260f69db2e4212a6cbb97dbbc8eee9a6c2a2ea8c98f765db1ebbeeeba62b9a62e26f71a00e6ddf6abb728bc506c32a759aeae9f2f8a2b76ab7693cb1d2cc592faeb45a662e97c2fa5e099cb7b4d7c3708a3ac75e1de72d6be1a6c1a5c2dfc8cd025d76c5f2bd8b4f9cb5f21c840e5334cce5c4d87d99c36181fee6d)
(br 204
(pk 8 35 0x1e307d81f9f5adc372784b75f586e556ed529cf727a486dcba89a2c0f3cebe984ae09ca017549ee2fa6d639ae22812557493cb1dd44d4c7bc5bba93ca6e2eafa725389963b3d135bccf80f26b5b15c7bdd87be8c8cc1430feec597aee82a551177c8b07b05def66bfd71292552bc12a4ba6ebdb69875b83cbd3df7c5722573405a564394f4453b6162ca729a4fd757358ab95cdea948bb6befb9cb8ddb582b757bf7c22cb20f3debefb3a229f7d35d1755b8999cba325a0a338a36619f469522dccdd776bbac275f58b793dee6b2e5494e95963a56889a19dd34f2e353e1acdb87dda7cbd61757745dee0723a04e4b1d0eae117acd6a7490396389b291ce4ba96171a6bed91dc370b4f40a7fbe5f)
(br 108
(pk 0 0 0x0)
(br 216
(pk 6 21 0x69b397614b2d6b14e5f338a582c57d822aeb5a6a20f24f171a0d2ed0e34dbe6bf6f7338b8bf0cb7)
(br 105
(pk 5 17 0x38ad13652edb4c6d51174ace4df60887d61af77b06c3)
(br 99
(pk 8 30 0x93c5d95acd65f63c2fdf0beed9b6c7b5f29e02dec68249569f85cdb3bb1e4ab13c8efa1761c8782f70781758e8730eef83c43e3c43a2c6d32a385f6b2d6777c7c3691dafa1db5ef2bf464deb4fe9a825948bb7b198763d1d80b36ceea313df461c43ac736cde8bea24253a9faae36b5e0bdd0e540daedf4d2556be2f85fef8bb43bdc86f2edb1eca504bdcee6dc4f35f2176ca7bdcdb412874fcefb0e470db82958561b65d8f77c43c9e34b7)
(pk 8 43 0x2f8257d76d82d2a6d056ef8cc9a6770bf685c683cef4a589e2685c5fdaf438af85af2ee658b22515f6a974128cc9b43e953afdae1d0e2eed7afcef513dec6d3fa68872edb5d1db2910ea780b16f93b61f434be8714c3caeceb816148afa3b1372aa2782b82443e3cd65b5716fece9b0d96d36dee21c5d87608a601621f1eabf5ccb4a6bc12dd2b3dd10d437bcb02e35acebd4f05f874a17e54879f85f579ac34d31f43a09029fe9770edae775fb9a5e97fb6529c11760a743cb8ec43b6c2fa099eae4570eb594a560f8162d61dbd33b58b9b606b5a997c7765b7cb74544f0a12786cb75e2bec13b90a29a60a0d2e86f2877b1b6b9f535e1f4b2cbaf5fb3bae5e83db5e44a025b5de415b060935869dea27ba69be8af7437686d2ec1d3c2e5d8e1d0f1d8d36d94f25e3c97949e56e63d8735cac0596d3f))))))))
(br 108
(pk 6 27 0xb498225f36c0adafbee69683d95ec4d2382a1b68bc9d6aeee96e366286955f855e575a76070f84a4d84542942dcd07faebf0512bac14da8693dbb17218dcf14e4b1d8f1d)
(br 130
(pk 9 32 0x7be95ba5f7d8b19ba6f784c38c3a197c8742ce4152c94da658ed567778ea34a64df595d731127a85f9fda677794aa5fb5ba16d28a7b6275ef76b54e83ae43bfb77ec3b848b75e9551435b94d7ee2cefa275749e2e07e11692998b3b22e9d9161be5a4eafa17a31420fb76f4e75dd617df16ed33d99b29176061fdd1c162cd317ab9d79585c6ecdb775049b2b734c8775d4ee6bb4dde10ba2dd52b29b16c4eb9d7115d5fcba662719df6d82a41653cdd67c105645bba77da621c43f5f1675ea4f67fc295bb434a66cf68b8f18a642dfbed53748b1d0db0bc91705aa8588b538b7d7c8b13dda412873b82afe1fceeedb096d7e92d2cace597d22d6fb69df1f8b781116c52b0d8d264a669b1f2a25a9dd72c89a56c2c7bac9e4a875f847f77fd9a675e6fcec1ffdf9775aac8beb9b0fdaa266953b6d38bb28906f6dbd8b7df277c5aacd9edc5111fdc5d7d6dc21638aa7408c5a9c115045fc8241629d6ded8588e379444db62dd729d8261cc5bf9638586d9fcba2b74ac8af61f9d18f5182a779735df5175d4c0cc9b62e89fddac2d2d7cbd0552a95b9a53ba9a66e9162b8d2feb)
(br 114
(pk 7 35 0x6cb59b60ad2a594add70d7573760f88b04170175c0ff25a2527b1f49ecaea477d8a6b16d62f3a76c2862e6e86adc045bae43b8fbe6d83ca7bca566eb9a53d6c58ba1693f3f1510394e2f9f59fdcd3232c71d)
(br 137
(pk 8 31 0x2afdd2f94f016718f69597a77a2be6cf759570422a6d805a57bb3ae0f82e083fe4bf45a52cbd4ad9585afbd9d0e983d7db41e1a6a245bf05c15b8dda9d4c53b5f775c39ba8c5b8dff20bb64cbbe36892b71afe2c28d76abb2d275ee6baef72b76969d6930b7d12d26d3ca7b050b34c2f9b4266c86f7c57492304d6ee694dbb6ab875290162e963bed0e55c844d19975246d734576aa58ef83dc6ecba6ea95f5c8b62c95a9e70abb8c056e336d57eb99d1653dafb08b86a896d6ec59a64693c5f360ebd5f3b09e824a762d6e6db0a483b7482a5bae379c4d29e0166d55d84a75bf7dbb170d34d278bf2a12c15c3a940aa5896aa9fb4add2b7514ef674341a8c79421e53ff76d2a4130eef8da4c90f8f)
(pk 9 38 0x29d18fcdb6daf22ba5b55ec6c5ebd91aae5917a6c0af35a67ba26da0fda5a7f5d0fa88c86fdbb14a485b680b7b34c6faf97fc01f2ba6d56129de52d45ecb7012d3c6f4597c75fabbdda42e4fe4176c9942ddf21c2dcb2db58b793fa3b17c21eb8be6c6692791bff43c2eeb55152b15c63c718db083c6f2ae3e8762d2b0b5e22d542216c843afceb9b22dcc9b6edaafdf62c972b445aa6cf740f5b199742bc51a636a569e71aae3351ff3ff6d3f8bfed638b9d1b48a53c1b69767fc05afc0ae4baf15d0b34b6cc126aa460a9c0e61f1e35d19837e37b1e269debb2860a8a793fe5fb6d4a35d2dd58b29a57a64176cb7611712bff27927cac2264f52a22ebc8b24f6ebbaa91d15ddbff44ee4cbbe2d77dc4991aec1079be0abeba8ba4f42d2b26ce368287df7ef81b4ead56be2baeb164c8a75b14db1724a32fbba8677dda929b2c5bba2bfb96c988f1e22fd8580961b16e68aee295ce3ed15b817d8f60863b9a0f67e8c19754b514acb7257e92b27a9f8de9afff7184393f2698d)))))))))))))))),
(br 138
(br 127
(pk 9 38 0x294ca81de2eac6ff63d0120addb0541294a1b3ede6546650d24152cd1e43ef219b4932caa95caad5e162172add21cacb71b1576c8c65b96e439876ca949754aed9552baae95444638a3370e0941fd6e8911ef3de95365b719a1c2cdf3bf2b3b8892dfb4ee77f0e3e3785395f13b52a9dbbdc3a95df59bc82576dc7d86de687a88aaa31b1e61d821f3ba4a23cc1824152f51da8f2c65d2dd6662d809764ad0dbad8a921e76eec74004f7f1c1576c1eab88f02b36d6eb3044df496c8de95361de4a5c93f6edc3a22959161a01408cd8ab5eb5f449dd25735c4154a9a8bd4a9b8a5fa3a7f4ad8b1b2dc0e873e1fe94451b5b23791cdf19f6b9a354a9b78629bca541e31b9a3edd8e968d9369f6ef5c1a836d92971688a161ac340b4f608c6efaf5662dd75121b2dcda474760f1bd2579eb947ca9be594f914ae3add96b552d08abb6c6b8c616d765159baef9096e7b5e8edf78b3d90b05bb3b9be9671f1c5a966c97a1aefa2b054dd1b2df883707bcf5f6e92334a9652b4456c6ae24b7f7)
(pk 9 35 0xca2ea3261c6e1d1bb2a709c2c6ab311a109f34b2faa53746b9b18dc6dc72d7b4ab1e254db1b424715f209dc63dfc574450b270d7c59b18db2da5f11dcc6b724b55a011396ced0905b70fa29ddc4776e94c5bcec1516e57c8e5bc706b80af16eadc5bad8b64a98d22ae2369284771afaa70e888cc9ba9da5b8a384e95c78856af40aeee275ba3b36c87b63f86c9d028a928ede5c72d4a986229d90a2c0d81bb68a859b72a84b19680b0746a57d17a462f5094df5da4122d3e6ca767f42fae61e6a56230bd46b64d6686ef229fd3e9253a2b176e690b8e2f9ba8636a2a53768d74a95eec9044e2b9d7b00cae6b47bbeea118ef115c4e070ead99477bd4aea3fc09d76251e8e1de0f2cac96b44af2ca8ba2da313a1389fc2d061f496d93227735f5d732cace33313f7))
(br 134
(pk 8 35 0x1c68cbe8aefaae88b8ed5aaac78d59e962f44a9d2b0abd1223d70468bb51355208a70f36ee3820797c8b842f97260a8bd8f1ab559e96535afa369b1a4f5fbbdd4634a96e863a4edec2640ab6cd8fbef24e75cc613f6c22f7d2d52623193a56dd812a9e9fdb8efc96dda4c53e6eb010fa761f9b1b8c42fca2796cdd36db70fa761f9b191193cae1b193b6eddebe0c769c570fc3ec14edb74454cebb6ff45b89c1c93e1e71c720b2e458d91b16e1cbd67a56efb491d0b496ac5f38e756db631b55500ae7b877d71d2b75499593c15aae451b72788f0322c5f63c6d71d2be6b550f98b749e2e071391)
(br 136
(br 123
(pk 8 25 0x14c7def2493f48e7b938d94e17e13de252d3b2cb3c1b574e3ee374d91ca73df09ef1296cf9f1e839b86761f8cd12a52396e53b57efa4614b4ed15bb65396e92d5fb8be882b9a697eefc51e5734dc5ee963376f6e0fdf4b7420e9b4db7f7479b738c4f044c5c9264e36ac5e3d2ceda98e7b4b5314ccc9c6544ea3e4a3cb74bca34d82063f3eca78b138cc98729e71bea7653b3da45e43da2b6baf36ca721c7a5bb4cf72bb3d8f18dc73754790afde5dacb11)
(br 116
(pk 6 37 0x12fd87dfec065447a12a93b9751207dd86d1c45dfa093054d4a165bb1eebfab942df2a165ee2c1febcc5d1e9d9094e958a3fdc9e7b36a7dda0aa8bebdd0cd3610d)
(br 165
(br 124
(pk 6 17 0xba5a9ddf29b8818ae2fa56950dca8180497cd9078d78ac8d551762f293f9c42c5f22c2b55c4a555368a6fa458bd13eb4dcd0d)
(br 129
(pk 8 20 0x194af6ae87a3d45a58f17db714545f55cdd368b01545b8c367188f63da5e648bdd7c36ab971572e2fb6c5d38c8b0ff7c0a97bf492b4c2642a5e8c28b8aefc5fa55613c0be4a5161502adbb4cdb81c94dbcb1175706cf4b83c0afd11d641b61ca745645b1635c5f3cc4fa3e5407f94a8f26c82dbd1e34f1ec58beca55d7a4b4cafc0aa99c6692e2be0af8e63d5705692a7e0b6b0e20a64153cb2f7d8b1dfbf4588ad16a702b22cbe6962d2565e39a55517d8f55d25f5a631fb6a4b2ab7)
(pk 9 39 0x5c191ce1c77fa11f25e423c22a5d74d254c73d11de67c27a536132ab8be61c6655536dd3cd9742ff1dbb74d84f531c3b9955d1163c22ac27a3baf7962d45cd104997fb09e416f4054dbb7b42efc62af872ff4f7d766de80b76ada41645b09e7f5342d31dd3602e688f7b1f44caf30459cde419b2e6965f46f3ba6406fe398361c4771a245f4453ed5957b710fb8fdf0ae45a27a226eb6ef63df317d1137559962e2b0120953b2c9d7a7d0bfae1cb1b89b27f36bb4199876dbba6ec80b3f8665b6f6a52252d57144417f99c69f0fd8b2e7389093d7f39d8a22e6cbb79a7f5f7341291e563ecaa4a894ece30f94d2b2cb8b8e157797a0a79b38cfefaef63ca6f6bf3af1f7921446558b38fcd768bec27b87ca2646d76bcafd251288a7d943efb9ca70be4572a6f457da40c4ee3bb5571b545115b82ef7d1622cbe5396442dd10856e389c06e38dbbe1f9b6ce7f734dd0569f17f6e17caf9b70f55c6d5151e85b882b2c36e0f9963732c7bfdc44af32f94e5bbb595a60aeff495126cbea7645a16eff3779a6595f97a0aa565396ecb9e7305fe638fcf16d304a04bcd1b01fd2653b2f5de2e53e10d)))
(br 109
(pk 8 32 0x75e5cfee2bf77d9ef236b870f94d3b0bfdeead5239cd5fb4c2fe176869895e65d8f74c95577d79cf0589aaab87602e6a8f5f8252f48f2b255165915d2cb7aacad7569dd7a248edd9ba2dcc642ffd253fd65f4456b7e69e50b2dc872ab2d8fe39e76e811e56eee2ddfe5f25d29e41819df9bab7554269bd501d1e533dc07d50f0b2b72bc5f76daac7b8e07df096665d1745d0755f0ce0095ed3c6b83c26f9408dbaa9cdc5adcc9f86d15abb7d1bab2a3db77f679a7941b7990e318ccb055751ec596340aa466f26cbfdab2652b4c72dcd3769bec30c8c6ad0e1633016ab90b36b8ef2d7db77347f7d7bb5f29d541ec59ef94e25c5bf6a4e7)
(br 95
(pk 9 47 0x20b6ee94764387f55515213ddb6dc0f2a639fd5763c374788f255456e1daa928da0795754ec0393f2a23f9a2500bfde4e6ff53277a4e6df02ff39520e08419503974bd529d5b5531e184af386151b6e555565c42f8da26904633b9fc1ed7dc75541521ef39fd1cde658cc382b38c636ac992ab36d31ca66f965c5557d88995b21b3fcb768aeefb3c14fe980cbeebd8ab7551e4394aad2a22cf402ed4569d9558254fb8be8aeb739b4d9dee1a5387fe3d4e439dc43f93f8dd9237532072094f43b5fb99e73cc7b8da5b73874a8bb0566e9fc994120aa1db48ae92db9c6bf67bddb217ae3d1e43bdc9937d7ea28b39c44d5b497c06bf17ceed56938cd701c31e68f31bbe249877143a3c0596318dee719be35d9ed24cafeae71d45a614f27e8058f23d76c7c1e6f8be932af7265febfaa9c76d8687a0f974fe36cd931b27e2ea2c07a4fa64fefcfb9e1eb3cd9a59fd78127ea72aa20f93566cbfcf51e0fb05d34c6571a618fcb3ccffa7dff712fe8bde4a6ad2522b445254edc709d07cb3c631ae176c7fd33ffcf3c4eda2f73c87a808b2f2129319b288b8748ab3c98f945923c59556d218f8cb5ba31552ddba2bb8743b74d1151e36b3d3e9db8bdcd3430d1ff94bf2b)
(br 179
(br 127
(pk 5 20 0x712e54f1c6360a2285a1baa257ef26c87dcd4ac6d2dd3e967bfd)
(br 119
(pk 6 18 0xd8be330ccda02d576dc1bfd4512556ef6ae162940e6f9a6dcc3e930533cc9f6f96ed52cb3cd3)
(br 170
(pk 3 5 0x85d1edd8bfcd2b)
(br 108
(pk 4 12 0x7f52b7ba25256aa5965c4a72dce755)
(br 133
(pk 6 17 0xa3cebcbec16298328fab9b651fc75101c2d1128baf460a9bb20b2e236982f8303bcafdd43e533faaa88a16e1d47cac0c1e426cfe0aa2292f2a2a556d21f4ad4a859a7cd)
(br 125
(pk 8 24 0x17e8cbf2cbbe0c57a997edf3769996893bbfc1e42c5f257820c635c0cbeec88baa89d6edbbbe38dab21c5ed57dc5792c67550f366087f075bbbed2ebd020f445b7e69d97f80e1fc71b18ce33f839652b0db6db7374ee13a59dd12a91f6025340bdda694aabfcfe88b6e59fa2dcf75565f78d56ac3c6643f7bbfd127f77964b9528476705de98e591c736ef03aaab71068a9745be91fe38cccabe3d03baf779b70e8ec850b45836d1fec98f545b879557f133b7444a647e4d375)
(pk 9 32 0x45606ebc8b1ae1f8ae71bb61e8783ffe6bf8f3cd5cba3ce9e5d265fecfd58be0fbb83fd21b38dfc5d109e7f3758ba3c073321b4c85275ebd44c9035ed561f74e89ee3b6cc798ca3cfe31fd3eb4cff51408be6981a6bd31cc1c58d754a49fd5779bf1c7fd241f71c1a246bb5629cbe1baaa8f18df41e1b201e3a8f35598c04f28fc5974b222d7be431aaa1f1b74e35df47e693c98c297d209761279cf5b8db4bb5f44a2203e8faa904feef964e367bfcaba88da128f1b71dfe3e07b3f89afe3c5390e086c3f6aa5b012f4b2cf0fe92aa630c6d32aa0353df82f9167f0fe918cdf2e86359209c3fd106aa3a7ff3b9b0d8786307c24361bbfcf1087dc76ad02ef9fc1adfb2249c43cd8be062a4dadc1b0f8c947bb8b78928f59227c940389e0798dfc5903495b607b7c5baaa42532bb5d08ba3ca777d5536d525b89d9fab08b07c67458f139fc379eaaaddab6defc7f67a88c6365303977e9a629e62c7c3306d2a9557fd5e8dcd77a952b)))))))
(br 98
(pk 7 37 0x1b55cd946d7d252ab4ecba6d94dc58b21c6315d9cccd329ea3dcd0d7316efe28f432ca22c594d82ac1af15dcd36d9c34fe824cd4eecb3db777ce66d4ac1c6b7ca499445122b8c6536dcd322dcd6addf73253c6d4ac35d9aabbd95bac29f)
(pk 9 38 0x316177185e7006a3d5209694d71987e4aa61ceeed6791c36be0a86813e5a50d5b9cd2dd47aaaff70e921f23e394e1556529da7b8e55716231f07ffe8256e16ec3b8e2fa9fb4f60b560d7a2b412bf6bec5d1e55c1fa9c19454dcd67730d069767998342f9f6e7336b990ba9e34a37f80b47653b9adb8c6c58da11fcca61a6990bbd3ec2cf86734e60c4479c367177d0da56e817f98af916ed98706ed29e5320b2e57afca74b7359d85d904aaab1623c3ec12f5baa3dc382a377296ee9bddd4350e561250c6c0637809a612490738e3e2de4a3185eeae8f7124fb86cb7fa2dce37f00ae0b37879c78ec1f81d4d1b9ae6ce1a7336a56071adcd97dccd3ca23cf7533051546a2319fc3e3799a4a6ac181d6e8eca603d1e2f8ccb6e45b9aed4ac062fa8f1eb6ec05c7ca53d9eef0d1b6590b08071fc1add0d9dee1b4a031b7be679f1aa85fb8c6dbaaea3dd7909ba5376b8eff4edf545d5c41e0ab9a7f77d8457731b4d34929d9c342df56929ab53911c11ae4584ebd476efb2b6e5316e5717a45c2d9e318637f38b4cff2f4379e06ca53476db194a9d0e8f249a6c051142d84a6e645f1c065b9fd9ff45eb2fb853adc3c35199e7fb38f))))))))
(br 131
(pk 0 0 0x0)
(br 130
(pk 7 32 0xbcee176884b0adcefcbf68edd79d76a25fc2fc7b761df70ea9b5f23bbfae0708b0be6abc5a1d82560adceb1e53768f65e2fcef1daf9b3d71c73ac787cd94ab5f76c2c3bdf1ba5a2b71698e39d86d5055669596b3bea4f651317)
(br 129
(pk 5 26 0x36dc3e7886aa439be2f974991b8878eeff32160e6c69db54e68b1349e2f4b17712d2dca7)
(br 135
(br 133
(pk 8 25 0x175c755cbacc846d06361f73582e1ca634e8f3106efe1645b1652c35548590b30487e1c0c6d43b2f4feb6aa916eff5c8581b631b186e165ff5d8b71dd34377c6ab31d36c65f1e42c8595b42bb6d1594c95431e9fc397ec390be3d1e98e8764c97a734d7cdad39dcdf2650ecbd34cdb1b73c0d704c43ee3987a3fae214399e8b77cef6c72a10e304d787457479110777b5f1b4e362cdd43b22cbd63d553bb9aef9b1fb)
(br 117
(pk 7 24 0x5bbaf375db13acddf21cdf55c5d80d7a41657842f1eab95d479058da5b94ed3fdca516cbd5a7bf6229c92d597d8f0dbc7a8f1b7dc60bf72ecf7ab9d32f41998ebe8f3b60abfde4b347a228763535c876dc82dd977d572f4be17fdca78acd7deed8c0bfeeb2b32f4d3d25b82b8f5a729a7d020f791ea4a2b6e066c6626ea64438ebe8f21d89b194eef933c707f5bf74578b)
(br 124
(pk 7 31 0x11597e5f93f64e257208ee87549872ef3271a05ec60d78d720d1e3be4f3b3b2ed8444c99addfe0f1834bd410593f5b83843bb8bec177c1eaec0c4b77754ed3e98eab8196c6ca029294c0ea55901e82a7557ae3af5dc57a7bc582ab321)
(br 189
(pk 4 13 0x187ab76d28ac6aa3c72bc154a8affeb3)
(br 166
(br 203
(pk 0 0 0x0)
(br 169
(pk 9 34 0x540945f16e3396295153f81c5b002453502a3b9aafe54252967f03a2c7185edc2dc58dfee376c948d6948a4ed6fa8a65b1af68094ff8f8f55719a4bb6960acedd5da3521cbc2f86071f574c635ba63b0584f073a999646d253e37a53df80f15c6e69b7d4669236595b85204a71a949552509c13adf97e22ac27bfc7c38c1e0429efe4a2fc7f1ef56dc84f077fda70456592c0e5b29d59955d2466ea5769f21e7601d4ea6041ed4f838d997640bb2771904b638e013637f116960717c6ccb24fc9f4be2b7102eae3c160ab25ceca7e40fe1496dc7e47f8a0fdf84f4a9da4884f0337eed96d3b2cb3f96296fffd6e5307c121fefc0e9d9670843b4f824bcc18618c53e0926181c6d152a77f11171e14b4a8bcd46130c971dda42781cb5e495fb8c427cf8bca938d7ec46090e2f208de8a5d8fb2ed53a5bf9c433abafc7c4449c6c6fe9f494b610f83fc483e48487add0ddfd9d44efdf13b82a16d4aa249585d545390e0d577f0487e3d078bb24b4d751dc7cc50e3fd294a276c616d6ed3e7be3adc5f3d9a88735ceaa6dbaaad305bb134e5a16ab8c6bf17869b10c56cb300bba4b1e9281d09c71ae57)
(pk 7 26 0x1c382dd4f1170ebb2f05dadb325afe3b9a45a954a587d94c094be6e88bbf2fcd86c7c78593ebf14fc2c453c873509e5566cf0d48b1c72fc2c4e4ef3d83b716e354242d2a2f1390b56b315eaad3)))
(pk 8 34 0x17e144566dd8d7fc0bda6a7088c235ff59a7688916abe3cfff6461ffab9fe14b76db5b67face8851ffc23567acc0e8896eec8b68b3ff0947f97c567fb8ddb0d3ff1aacdba7f8d4eeabbbfc419ff8d5d95301f52a1b5fffe394f4aa2b76dcd21ddf764ee7fcb271a7fe5b87ec79ba5d31696daa2a9f5fbde13fdc605fffd7679b6a776cee272daae4d408f4ff038d44ecf920ddff5bba8c653bb6d7d24873baaa14bbe0f2ba2908039a7d7ff6e7f56d76bbd0b))))))
(br 132
(br 133
(br 196
(pk 6 17 0xbd49494851927ddd8654952fbe8e6a17d4eded24ee6cf6937e06d09ec0487464bd4491c6bca82b5793d57602d551456d5b16318bb3746d2396f485fdb8679eb3)
(br 171
(pk 8 25 0xc7eace8082b177dc559c9e9f233a4d5a65b624f60eaefc93fe9824e3d289574491661df5af82b02a45c2bf69ea8264f17c2da8afae0d3456c16db6bee69ba4cc56089df5d98f9522f8e55fb63ae958aa2e6bebb675c9dded284d59b645ea45bb78b157e38be5d44f1d770f5777dccb162f819dcba89f15db9262cda734c620b445aa42d5b0149545c3b9aa5b46d17cb7b7108be6c1deefc381cabe9aff5c9df523bd525563356c38ee15904e0b169f1e90811e69babdc53753b24a88835291d97c5361fa49509ec5dfbabc39f4c39c3eec5f255214ed31cdede8f)
(pk 9 33 0x30a2249437def40531d45ec7cd768bca9b68c6b19ab737041be69b49570e577d2578e0acc390f4780c4ab5f7d6d8da062ec667d3877718e8f63d979a70e22a32a8f8b1130b8e84dd8da63bb642894957a76d2911f636faf4ecc3d42df34851651f8b17eb82b9ab36536be2df7a96d1153e002410168ac18578777c6371c9963c15f9bd725528f28f95c2ebcdb1b5ec8b375a67344ab17cd756ac4e4ae3dc722fb6a9cdc16d8f46d35411e0add736d8215402fbc3a253b75769631752a7cc3bdd1e38edbebcdd1b68b19c9e28c9eedb6e9f24f30e4aa9bb63351e5ef5df4eba112bd7c04dd0370e69927fb75e74d4790e9d9b3ae8b0d9762daad91df56f6475174d1766fbbe8762b908d72648703950aee1e4f38749ef60661ccc6df5e3d129375cc82b6dc6a8d8ae425ef0ec7bda7cdb056a5265c718c87375d79b2d375d66458da5f1ab71ce1faee6ca987db058be5e9a636db9cd1717dda4730ed5bb60ac6321d27d1ed50e3cac52d79bafac20602482cbd056d562c6ddb6dfaf182ed9b602d3e2f963956ac87056476a8d763cdf1385413a2df82ad576cbd71db71b17d16034a92bc737dab21dd4d36dcdacfab92792bc71b62cc3818be319a6e6513c6d0548b05635f2fb76a90c9)))
(br 178
(pk 8 40 0x4a8ef954179c4549ce5e8092ca8f0d85495efc599e596eed75449774c2ef6252a6e1c8b3652b239b63771dcd1b58253a185f9390c154a96e9dbaafc6688a05c7b738f5d30f7db9cddb745db156252f6a3dd7b1688ba6ed2e8970e53a0b17ad94952a33c456e3179faa8c519dfe5618bed432dd009ff39b041628f6e8c63d0258ab17687724fee2c587e92ba6954add5125c6c95545dac10d783fe729972ab44a4a6cbbcd342dae2e1d2b055d329e592bcd2da7c6fd70317d859efa69a4f13)
(br 100
(pk 7 30 0x6df3a552dc3a574791c6e6db05c7431a618cdd90552a43dac58da56228396e20bd7c4a46d25779715282ca769cdb8dcb0a682d4a365bb5f494aadc74ac47a252ddf382f9f88dfae67e6916538da062fbb6c2fa69a4f13)
(pk 9 35 0x616dd95f44e8f177b04f2c326486e3905b9a69b5f5f9096c5ee1c4d27b1eef8ae95baf514b0552a5b8bf5ca716e0ee5e290e376dd2e55c3969b2ed36cb6e6b05c74ad0c35fed2117633e38bd6c9128cd7ed2ead7d2a4cf6edc1515d8f18d8b18b5e82a952141643e1c1af445c4f72b00ef63305692a95a6a46ca64288971094c5dbb402896be6d8c6a92e8cd7e817b719676b5f4bef8856dcd174bc6fd740f5db6a0128f71cf482c7baf3654a95965aa533aed9fb01375cd03a1257afceba12d987138bc3f3b91f2e70d7f38d96fd72396b29a693cdb9340bea8a58da451b4322cd349e368cb0c986e5b8a8a7d08ed6be6e916c782b8a9596e96698da93fd8cfd76534da46d49f7e136db3c5e3759b7c084d31a70ec982dab71be129454e0ab16ebcc25d7687e69947b6e4f10497aed217126a504aebdb6b161fafd2795cc32a5330cae284dc3a56c5aff6e2115fead16971b3746e7f59bdbae865f043d1e4b6115da46df4a7a560a94fb70be9909cb6df28f31a0128f6e85febc8ae1f16a234d4c2713e262c4eed8da0954fc6b93288b1e959a68766f90970bca871c5f4385347a564f5af686eb83))))
(br 123
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 97
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 133
(br 119
(pk 8 37 0x3e53d1daf46b93202c159c60941af1bcd8daf6adaaba76e1ddb17ce3b64dd44415189fe2fa1271f2bca2552a255650177c2d31c1af1e931e76e1c478c39b77fb294045f85aae4aadb4ee93cd8ff85a638da8911e157da3c42ff55cdd1382a6ca089f0da878ef2e1df7544f98af50ec9949ee3b631b2db436254d86dc7a1445f7bc37aa317749e0abdaae92871889c1536516036dd24e355d8f77839c7d585f456dd27a3b4452557055abdf3cbf927d99dfa4b337)
(br 171
(pk 9 29 0x2ba1ebbd9ba0a9b727a1642dee4ac7bc2fa4f55cdd899508aff2598e77dd62b127e1ebc53778d8e3289a277b7cefeacef9d9252728f01e177efc21ef361bca2177e4161f76d808c6c13631bb85b6c5f699457e93dd7a94154c927977a61deaa6c64cb2ea98f1b693c6bbbeabb6ed32ab4ed12377bdd765555163068f369df1b49fc7249b693cbfa3c6c84d5bbba6cb3e38d47baf666acd96dd8f3746adba4c9c6bb1b4f36f527b36e55bb3df687a82c9535c5f0125fe3fb6494ebd1675d8454dd52da0718c4a4ebe8a5492f4cd9364946c85f012ebf1e53f9522c02ce318c04b6e6d9161fbaf889d7bff559d375fd99edf5c6ac8b4efb675faa36319058be1f947ae3321152da4f3762b145526c72add92ac4d26d3b1bbe9fb28f69dbaa7b4a9b25f3b66ce3c38fae6d8544442b278ebd15a4cab1e2f927d999ef9d718cf7b77664664d3faf1ba153b9ab8ac37bb37725d7cd59d7a8ac6ff19949e6c61992fb5f3752bc7599724f5990fd1bae3a55df6551fcd)
(br 183
(pk 9 33 0x42e3b8706499490f80b476d243ca8da88be8c6ab82a9d8be69aaac23ae4e1a693d875fb10e3a574d37ac5bafdb2ea294b4fde5da77a289ffc4eabbc9058bb5a7255b2c115efc2779060a8efbf620ddff68c3dfd73bd55b2c2c9598e18769a27bb442da637a220abb7bd27becec5e97ef70bd538e426d06ab95a5628aeba76d3de54fdda2edaa636ae8f30947bb6e1c8e1514df4c46bbfceff64769d99de216c791efdecd96576b162f83d3b7938c951a70b62b3a3da5ab55d25dc36f7c69a2c0d3625b496fc57254dac30b22ddf17d5749697691c1c470db953b75d57496ad27be9173e1c79521daadb8c69f11efa53656ae8f04aebc8b62c5f77cb68a92fe51e2b89d5b5d790bbe459b6332889c6ed9b2ef2f50b7f947e5264635f82aaa8a7e89fb751e319c6ef9c3ebe6d84d199ae7fc6bda79aff911c6bbfc2a1eb29b4537fc9eaaacc364ef4857c288b76fffbd73db2bfdba697b1b71e34c60bb7a4d97b0156ffdb8c61ef7c8ad0bc781d112ab3ffbdf4bd3048e29ffbae85bbdf68f34cc7025368eca2eacd97d778db5595cf)
(br 126
(pk 7 22 0xe1e4f691b54a892f47a85bfc6f30a1364a5bf17265da575f9479390a2b3e9bcdd24f698c6ed927ff87a2995db27ff787a23ddbaa8d95e9554c9e46677c2dd3c215cda51494b9b05efc2bb718d4788e92f94c703955bbd4a69c2420ae3d93f048766d047a63a0bed9a7764c7055deebc8fda08f93d862218ffc92977b42fae37)
(pk 9 25 0x17e75ef60e13a875dd2a146557217113ac9f479dea642dddf46c6539290e1ebd1e4c85f2bb1693c42f01e398f15d2797516fa3014270eebc2efc42d90a90b528d9321b77a17d71c9cc050b9f28f7fd1e0caec654bc9dcbe0ec63fc0cdf0e4f91e77f6a220ac2c57693fbaa380578724bfed2d59b289227055987a955b2a7d11858152be0b0ba056fda44e9f859b247768d838dbc9e470576c6151b7c74395521d7e2bbb6abf5e75c6d1144947e10313b4a7c57a271dbb1b1f7f4c06fed8ca78bfc3bb6c7a946c6284665d7a8e16ecd934c93eaa773a838daab89fbe20b1059aba9bf3ae6602de4b4e0ca9772a47f06a548aa2b8901f5ce36ad159dcf4b6a536379a275fbe55dd7a2b93c457452a9d749edb222eb9b66ee4f17c841e06df1b26daab002faec160c8708a92aae9e4f693faf366ec893f3606332c16eccbaeed911c064a60b1b293e8955a4aa3cc27b6c6675f180c45d724f0a8aef632556bec168b24f1b38f222375719bcbb32333c72e70e7f289737)))))
(pk 0 0 0x0))))))))))))))))))),
(br 138
(pk 6 21 0x2f4748cebe53a756887a2c27b3655db6519538abc3684b25fddb77919b05146d5546312a8c5ead1d654ad661ae5c7)
(br 134
(pk 8 25 0xce3cf7583df7d42c3fce673199e4f4ed859e6994eaaa043d05efceb3a4f73b76ac1cb5cacdd3b90e0ac575129c4ce75b77aaa31bb7cd3e217cce438fdb9a1bca7df513f3b5831f3555de145fe70fc0eef18dab73034399e5b3eae671c7b73744d37ca744f6ac634ff1ccec39ab39f516fc47f85957719b643957ce029d22dc4b25376a4f67e392793927f78b4b874d5cae66999cae3ff533c76732e4317e3bbc71a1cc7222f)
(br 124
(br 166
(pk 8 45 0x3a752dfba0f6d7444573ac76b780b3a21aaa1c3b2560b087016b7297aab6b6d15cda16e75ba1d536ed12d7cd907b3a9f5b97c6d29aaaa5ca2dc2d8b08b4ecc395e0aaaa43a1677bc6d971dd30ed7cd962c1570e96027ae2ea73af2b387721ccb0586d6eb7689f65342c6655552baf365afa5653b160af5d1c725d816fdd3a5337404a89b6d7c1538fafcd05b9deb8bca8bcb59ddac293cd3232cbe97a91)
(br 116
(pk 6 41 0xefa5561f91d6f727e7f449b2accbb4ef68857952f495ec812adc375b52b2980f9534c8eb79fe4f75ecee99f54e354ae2c59872c9baef7b42dd717652d1a68d57)
(br 135
(pk 8 28 0xb72342e59051d8376ae46b71be2dd4ecb5e238dc572d8b11e2795da894dcc8fbe7141eb8cab70af0b2bb5148a951df788d4e0cfd6f2f8a2b6bec5bbad590594be3df7cd9012d7ddd29c8d088c8443a5446b7f685a94b6aa23d521655f3ba1949c7a65bf2af907d96c9962cd90b6adcebc2dc65390be6b554484da5294a38e17c46b8b68555765225a1507dcdde5a53f5091ebccee96ef6bee69edcfbe929096f2b256e6912db56725aca472377955425392b2f88d6ebd169127f757329d0bbf394fa8970d)
(pk 9 35 0x1ccb9ceaaebaae4af34361eee82ab36a8be9da25d4e79585c5edde69873379c2e3b7cc5d13cd911ee334daaaab9acfd512cb2b3995dab29cb73923514b239cc8246c7a165c785d3674b1fc8762db5d2b20916ff2c8f5af9b2ed15e8b1563faf56f3bfccef55769ebf1eba6458aeed7f611dffb4482614c8b25af44f55c5b2b9bd365e94fab1f7bfdd17a05757551cfbe2c95ddd511a729cbdea6aea4e6a6c9e0df32019695ade8ec0eaf155076ab75efae6ba6cec5a560f79a7707965a7b16ebcdb74dda7d93d808d94d2bcedce4ada6ebcc15d13ddb74dd78be6e83cfe57b015546d665843fd5386df4826eb167d69b9b4654734ae1ba573b9fca696f7d184db75db44eca09d95e8a7bf4ae4f1bd7d0714f8b3edd8c4b7f4acb1b1684abdd7ba6b70db1b69a38426aaa528e7f70e69b16d2bf4634b465ce2e72465a96eaa34a4291))))
(br 130
(pk 9 31 0x13f31d7e6dbbd8da16ef49e957d608be439a62ba97a9ddcd23a19c96b2a5b38bcb771c073ae952f1a6fe1f3de2cf7dd6ed0daf92cebedc617f78eb97c767b53183ec3f6ed44a7916074ef8b544efaeebdb722d0b273ae57055cce837945deee89cd37d4562b83bd71bcc61c7475f117c755e7622d1251c5aafab225645eb74a85f3566323815e2d57316571d063ebcab6e591f4ad94024b831828fe71123a18e8913ab16f0b55db694db71f280ad3a56e38dfb24f255fdc72af8227030f95771e242f8ac82c1f4c92a6c933ab22c5f0518c632fb49dd2a87677a2b9d32725471916ef895117637a77c71b295ebc2fc51b38b1a757055f904eca597adce389d440264f17fae49ed5b8ec07b4d5b8e6adc72640b050fedcc122d8b4aad38ae6c932ecbaf6dc6334ca6eb9d03bd37f453b87c4e60369ca02ed10624a7ec8add344bd8c71f4ebf732aba29051d2b1767539d7869ac831eac5397dc7a234f886fd8826884a22c7e4b2f1aba2dd87f8b17655b8d34c8b183f5b8ae07e57e28af72a75e6987e96db51d94cbd4714fb73dcacdd355b89dc24a8eb5f516713bdbaeebfaeb)
(br 116
(pk 6 34 0x255bbdd1b4c66b59264a60f1ee75135f6d0b7d49e53a56e3a76cf6117734b4d322c0e44f1ac1236ac5dad8ea8f)
(br 133
(br 166
(pk 9 32 0x39a35f01bfe54a7366194ae4b6bd27ddc43fb1b7d34b32b4a2ece35548729d85aabd5f92a6ba949b6f6eba56c3a9fa1057367ae0e29f5602f9deb97ad588f2ca1fba93c61ceba9f98743829ec8f7f9be59698c38ebf8871de21b16faee6b2bda4f4565e8a3d4e32539389d076aa73cd3aaf40a60b8e1ca886a23d71061bcae69b4ea1b3bdd00dff0d64591b0ef35a63977a1bbacaea1d4375953a99887dcf837619bd735eddd36b04e31ea9f9fcee61cd949eaa88f7fb6e36eff86ddbbab4e556ed617b365c5554acee9d392aa73d6543695d94951d6ddfed3bf858060a75cbe72d5054577ff51d0190f0c0af6eb80e1af45e8eedcb85d0fe8073690e8a56ea2f9b2591beebb4ce6cc76ffbe82562ddb07a7d14bd3f9dcb2d56ec5d81c876dc6d1712a6dd4fa0a971d0e3c5852d5056556c55809257ba2532b49e4abba43b6e025667711ec597a7536c2cfbffc4715554d8b6be0ac0482a5ebfdbb6aa4f42c877d6c8dbbfcef2a36c336f95c3e76b)
(br 118
(pk 5 14 0xdb0eaaa94157773b8742c93e55b7374271f4562fb8de40d155234d33397)
(br 112
(pk 7 27 0x6e8d74576cafbf609652a2f8ae858bb18d55764874a0a93c0a72a7ad91b41285547e9f3d11e92bca16a52b9d75f25587599dddd65ce43eb955e6927b28aee694e7717dd77b0ac72db6b24f699ecb67231828e695278ae3945bbae6acd0b1d6707bdd3b72bd4368561b5d72966d36b958e328fb054576bef)
(br 178
(br 94
(pk 8 24 0x54895ce69bf89f2b8ffc4bbbe33d4df85c2533bb99dfeaaa542d2787db6a4a6981d52ebb0e62ca92e93c3eefa6449e5c997bd5853ced90bbda4f22d82f24c8dcdf49447927bb87d0b2f837e230fa45f0c65705615222670fd279dc6daabbe0a8bed5c2417da54a5dd77d077d5f7e4f07e9f5faa5aaf27718f3a172b77b5889e5f91ed2ce0ac6e69c9eebcbfdbbb64c9bd2c6d60a3687e341b3bbaee65a4b85e4f712fe8a97f114c7495d93abf82a5ebbd0b734bf2b86c6857376b3d)
(pk 9 34 0x3ecadc54a71770fd55734ddef932438dca72c97a7b21c15db75d4ae2458b2bd38a64572e3f8a7c455f2bba8e3db375f6aa256abd91ba4af64ff2b0c671b640945793c576efb870889b9ce21ab21cdcab881a949ecbe5905f4c8096bee2430940e4f1c693ddf7b555ba14fed7aa2a01caf5c86ebd2970e95dcd1b9e8f64ae542feacbb89dca55e85eaa2bd0e4359133279a6e1ca2dd7346fb7028ce4fdf0af7b362f9dfeb9b6538750dba38e4f7d21ac828e3ce5ce204a5c2ba7f38bedba251de04677198dbe1b527a570b257ded616532718dcbd08f3fba641660b6f564450ed51bc9e2ecd5e2ddd2f4991b477d8b1bf0e8597a3693206ed6a95cc121cd7ab602d54f9fda40ddd1326d2f4f4d3053871f7564c8cc168bab54bd35c7dc1052f46b812ef271c695eddcd0559c0e3656302bc9e0aee9c64f552abd79acbeed8d))
(br 101
(pk 4 10 0x1d50b5bc682b4ac6d75ddb2bacdace3)
(br 184
(pk 9 32 0xf49d87efa427a54148717a3d2f9712b2e0e0f18c994c71b4ba32e6965f48760a9f8bbed8750e94958bfeae69e8ea1c44172fa4f7346e150872e7b5ebb60a86493f4825650ef14948672eee1cea5725616354c38fc95c170e86d7c36cf92afefa304c3cab76e1c6bb5f9582a43a93b616ee9dd27e70aaefd842fab715bc0e7f389dc6d057326b8dc7fa7e848becad2554aad3f21c9534d27a64ce369a62f82a2bb5f03b56eba766795bba7770e17f6b18cfdb652e65b5ddd22544f15cbd7f1b9ef7c2565f1f364ef5af90e36ef932673d0f6fd3e0a58c6adb6bf03bb50b3b9a6e6b38be9f029b2b92adebb6ee8da346ac15ddd15d3f0551db5423dc6eae69df7f93c5f069e916a53a9a7c4718503b397a24fa7e6d2c615cdc0a0d6994e2f86991727cac93ddeb6b80e6d1f0f4e3750a78defb4b287c574762fb8a959c6d2f5321278d6c837482b88be39960b8bec9e952650b73474bd03bba2f9a657438ea576534fae1b4c61c6d597fdd21c630fc0fd436929712561443ebe5e93b7217c8f3745e9d0dad7df73975b6b)
(pk 7 26 0x75673bb5857efa4f1ecba4f17b9c145faa85d5d95535cf618c16567572ced6fe0bdf932318e5fd0e15d2b1be6303932d223d9dac875343185649e49e1fbaf04a29cbe2550308970632e5e916570fafcee0ea56072fbbe144785785927e759b599c3ba940f2b2b18c5f34dac778ad87195c158d716bb29732e9ab6d66980b608ffa4de9321f4fa3b1bcd597e4f76d551acadb)))))))
(br 137
(br 188
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 127
(br 112
(pk 8 35 0xbf2ec15aae332c5589fed690c66dc68a0df6b5f960a18d0ecadd97fe56e1b4ad11375cd470631295be2c71916ed4b15d570515f3b82b37513cbd477c76da1c6ef98247ed8ccb156b715c57c365db495d95b87e8ec150ac7a38f8e43b6d44f55d2beb9d7533afdbdd21cd8d76db6f608323d0fcb7ac92b663a812096f155f6957c6b8254c742475025790582596da3df213c8a87ca98a0f65bb96fc58b3af9e4372fb24abcc948a23ddbbb0d96ec5acd25ed9db4a445e54c9614ebbca3904bccac95e5a3c1b1d76abdbca6e396ceeecb76d7e59329f055df76cd915d2bdb859ca5bd952ae1d82b4e1f74dbb11e532dcb44f4f932d22b82aeff5)
(pk 8 22 0x4092af71236ea473887b7671cdb42f05c6538a6ea278e390f17ae2dcbb1b407c3d6ebf4f8da6ea2794c8b62dc7ab877db6b71b42b0db40ad98c3161e07ad7a7d02b72aeeb85b7ebb1760ac6d44f375b694fc82f52bdb4adc643895a256e4594cbd75355cae2cee94c87598c6b1845bae2f8e71f2bb431a25d9078f4a7b760aeac1961d23b76eebb2896be7f057535f977e361c72c1eb8ade820a02c37d55863dddf95e2c90ec58b2630889ab725af5947b6f86360bae38e556e593072b87ee88781f27740ab7f825fca8afa09051a709fa96d48a95e4729e6da3c04b478c651f2b1b4f8dbb7))
(pk 0 0 0x0))))))))
(pk 9 45 0x125a3c7c2969790552b76a27bf7a3af255303071a54df1f047ae4e52b8e4954efc69e855ed7cbf34d4e03ea80e8c5351ea9ca7b5f9182aca2192f10472fc9c71fdb4c1dc5af9b2ec82a105512117ee5471a9c69abd4add91b2af4e39b1ba0e329d0595ae45a280eaec57f614a9513d7364f6129ee552b62c968c996ed6e0394c968c6daac5eace845895b4c57071b6f1d7a6bea6743a47b76ed65611b4b7746e594aa4bd5f52788e1874bbbd9ffe3d76d6685a7c3f77c8704947f29fb3bf1ebb168ec6669a8f1728f1b5ab69e4c95e7f62ddf15c52a646b9d0151e53a16f2ef8ebd6d7a75f52579ddde7f2e75dfea3fddf86dc6d5b4bbf37d251b03bbd0b3ce9d786597348e3749e5aca46e59c0aacbb751af56d0af27b548f9c6d0ae93d4c0f4ba295e1793d4a5d90f95c6d29a1daca01445dd449b285893d1221c9e095559f052ab2c83f385c1d8bfa069594e965b8bed5a76ef23053857ef01e55d7916edbf05b46cb987259991dc600b2e29fee790b1f16482ed42d0c5d455d7b48ccb66e95ecf0fa304e8c117d209bd03e8c551b03ee393d3b77bb68859cf1b20836de844df1bb99a9095bf462ecf54a8ac6cffe69b08d)))))))),
(br 138
(pk 8 36 0x2490bdb955e68877741af2552b5c57d0ecc3bb60a87d84f4444a5c397a095df20b054acc04f74ab4f6c797aef81e7ced859dbc45fae22a26ab2a0158a556416929297a0742d553875a9517eb92a6d24f7f4857134aeacee8da9586dd5c3254951ecf625277435e950b681cfeef0ffaea524aa8886032bee1712450a92a47b67b4db84a4af35c39afd29db866e97a77756ea95968bd1e979c6942d2c432b17ce6985d18be0662e2ca27ee10db221d6b9a20b958cca2b2c8b8861658c434a932ebcdd55e2eac77b062f14bce2aa4aeaf9fb226853432d45eb8d91b16c17136cc4661f3f886ae158879d0b654b1a8be6998a076e42decad76be0a92a9d6bcaa779dcd6ec6dd44a51156d43b374bd6c8ba5b565ac59a6462b8be356ba3cce42b317cff8f29d44bbc7)
(br 136
(br 118
(pk 7 21 0x1b464767ba8522f37c1529974c7a9cdd469dbba0ab084eb7555d7178c623d72c46a2e4bf363998d8eaf40e091b3f61172e94f175d39387e02cdb064b17f2e54bf725f06d022307734ecc5fb14eb1aab7e31b8c476f258c636f6154990391da796d6f390f12e165b8d)
(br 82
(pk 9 39 0x4f8e6ca6ca59f0571d243746974b6b0665736b23a596d1e51719042ba2a278b6a7374d6e30506c2c662ca89ba8bc755cd32995733a9cb8359d2f6e6ba3c2bad6780e5ad6476539069cf316a596f9e6e5436d65a1bcf77c155729ca69284a053b7334cc62dcdd3929dcd3b67abc35656299c6cba58de5bb586d1eaa5b9eef2f466e39a636b1e8ad2575eed490dab76be0ab76a542dd34081c2d5b88f74d257555dbb199c59b2362ba762396b3f2b9aef87f427054a825478daab82a494ecf4fca82672cb06ceaa8b85f9f5c9574c53c3625a9d550c629e5a1688993f95a289c046b9ba2aeb309166059eb706702e4720e2af805cb03eb16f4a33e5ad853cb449badb8b7a3d9515d7ba669a8a38634be6a3254e47f5fe70d18b5391d19d736897126ad2caaca692dd11ea503717555d8f6ec6d8b15cd3399f131325d0db3eab89a02c4c97d72382b21c6badf7)
(br 74
(br 116
(pk 5 14 0x2e72a285839b0da9c360499434b71601cdf4c4cc244b154af17f7028646ef1c6f0dfb)
(br 124
(pk 6 17 0xff2d454a699cb386836556f32bb8b775d68af6a878292ff28682aad5b0b59e59b45c1a0cceaa9181bd9693219)
(br 170
(pk 7 15 0x5f7f35b99b1bd6cea576fb28f5375c15e28a7ebad0d92a35bb7351e5a3fa9823aa4a9adccb19b065d34494dd70f22bae4536ed17c112bc1eaaedc2f970d925685cbe0ceac3617d4eebcb0b8683)
(br 178
(pk 7 21 0x28f36d56b0d76b8e6b35e086addb739f5c1aa66989dfb1b5a0d8d2e7b3786dadd79651e722dc6830e3071cd558f34cbd539dd12ed3fa35eb7408ba942ba38a731807954b5552a8635b0afac6b86dbae6a3)
(pk 9 30 0xe3f5d2a3d9b0aea7057956ac284e760d6bc58718386d4eed4ec7e1beb93b5ab70a7c04d371dcd46103ac4cc0519ef28a7eab71fdc8697c2f9adbb237195e810d2986c7d6ca0c17d6e6b98711b2b562ba641ad669bf88faf7e2488e9fa9d94897240c1d7e4097f8b602a905685ac614e8769a6ad04fe35e8f06bd3f2d29cd359498705601f2b59c8682b2f8d6e344f30e3f3561121e090df30c1319ab4c87e7f36cc39d3a22ba94fe892f5dab79251ed36771c048728f11d18be5b090568ec6b835ac6ab53a311b282b1aecf2c06db14e992d071af161a69cec17c2febd594cdb34d0561f9fd13cd69921e0909497ac5bebb176ed713745703b39c96b586987775c6039681bb4af6b234967f64b670be0e47d705f28eb1a66ad14623ebbaadf8e15f9e3cbf63cfe1fa120c90e4c9826338c5fdbaaa4a94ece39e66085f95554683653caedc1a539cb4c95d6170d6b6dc192ab428f379495ce51facb5cfd9444b18ba35551e5ea9cdd5b964b6073947db)))))
(br 126
(pk 6 27 0x2996f5cb7c1065db2e822439b6d58de61d8a9c626bdb1e2e98c820ba26a051d82b20b1eedbb60936cf8e5186d7f11bb97e4cad97eea43bbe1fc514fb7)
(br 110
(pk 9 35 0x4c91a12415bcfe23d60d3d4f7c9229044d30822692518296d6fc729a6bcdf00a8cfeb79bf5202d1d9b1cd7635c2957871a3e9c6b6793ec93d71d74c9be5ae0e3a351529b2bae69a02ddb95209fd6f30f8269ba737f991523f8c9528765238e0db2fb32855b9a68b823fd5584c105b3382a73751837ed145ba3613ff326333edc9af254c7478920483f61cdea0967ec5a3b1ae08899efa8f53c1340889a8a54abcc6b74124c96f1328c4aa32f48771fbe539218da611c977d1da099563bf2a962ecd351565614131914d248fae1be63a3c4abdb098ca3fae43a09477d39d7dbe3c8a0d359b054b2694e7c9f31e9974e35c5dbda4aaae3e9e2312badd31c64ac918c6f46ebadc11adda79dcdf4c8de893fadeca4e3aa8364d9f51e67dbb8d5c6b3669a7c6b7365449b51ea574eb786e282b6e18eaa6996c365d2e57560b91b05da96af0b8544f53f30ec5547b8eebb6e0ca29fd24e6d637a559fd47b6f3e0cce361b35adca65b75e541ae60cc7b6fab05775cd9ffd9d7c26d0b6b733cb0d0d76983f0cb08da9ff7)
(br 102
(br 206
(pk 5 19 0xa6ca9d94e92e22ee989b9b9acfd729e29d47887d96cd9d72ec51f824c9c6ededd552303)
(br 178
(pk 7 18 0x345cd30af479fe54d8e15ca3adcca734f042df661c5e6981215d9cd973eb90b2df5615c539bc5b15465dd34d3b7357a09424fe810cfd6ec5aaad5abfda7db7e204d5bd76b965fb98b71a9f18cd37b2f834876dcfed3def582e6b8e9642d6e0c29e5aaa31a3)
(pk 9 27 0x1acd3aa8a68c35cbe2fed88c5f2ec46dbf4e1198e329af51f52daf45652e3887d3c1a37415f162f8d3557ec1b2a1b6b0d3f9a6a73d8567b088b50adcb6fd4fab064d34fecfca7a120ac6b90e61d8485ce8f316c23661d7ee6424c9c6a618c6d12698b7a3ca2851884bc4aeb409fca6c2c04632551a253b17d9dcdc648b717ce7479c696e2899f2a76f8274e2d6513238115efe3166300267130882b16a1c29ad1b67136d98709bb7316a982447242bb2a546c111323a3c5e16b3e0b4f1735d8be6792470932cec5a845b3ee6aaf5c15d6e17eaa4aa3118ba9c235bf5c227a731c53ae2fb74d78b73054e5ae65b7a3c35c615a2be35dcc827f2bcd3499c1bf11863421a5342547afdcf8e6ad553f9046bafc5c158a7a3d4f17a7da7ed7030b722b5b3a9c9f42612135cc2159ab16e1d3e322fd18b7d744956a3d4c42c632644fc6bb8e53056db8d16b823dae8246badc6753f5d3b67e269b1fde9fd3b17ca7818bb3bdd5b0bae61c858aa7d0967e5792d3292356a721613194785643895424bd1760ac9285ab0d5b81aff8e71032bdc7db9d72fc1085a9f05c6e78f)))
(br 94
(pk 9 33 0x3a814ac6154636536d59d72dc24386d18008e3b4c3635dfa9ee6ed163c5baf478de276d6ea1ab71bc992f86fbe77eaa2dc22ddc62dcc651494651e5ea418e009ebb52bae956155fcd5c917c0596374d37d956f0330ed5bda5482d5233f8d738f04c3556dc1ff7c92630c8bf67efae82d0da934c1962a7f21dab1c6ca63c1490b9bcbfdb85f6d753c60b57522f478d382928fbf5b554bbd38a90da3136b5ba959c34d306584196a4a7a7e69a1b7e31ad178c81fadce3d3c2dd6a545b8d736b9f168631dcd91bb704df1bcbaefb4f20847cfa1206b7a3234f9f82d17c8ceae8f61bf0564c8185febbb48c51f825d26649fc5386b8ca9c54a3f3f1d788bb5ec8cc6768b68f2676e18d242337705da69869d75ab72ef1c29ad2ddae7c5a6ad6e46e393273ebbb48738d24374f0575bb586b3b0f7f1e21ceb9b2632c671d6ed5106fce36ac92d58c643a250b445c7d834e7479ab439b0c6c5f6869bae477b5faddb834be2dc6eaa0675d2708b8b4b716ece58dcc5c6c15a27aed62f85b2acfdd752b6d29a3898eb59fd9b775d9fb41a0e7cdaf7)
(br 86
(pk 9 32 0xbf3bf24f623cb48771d12c25fb29ae496bb6a484e3908367cb5c54c5fa1394782413550dbae43b70926db3eb776e0aaa2f9251868bb4f6dd3213e08b2ba6dbadea3cb64d2dc15fc6404705be06992c6d576b0b596965ed3b18c359bcfcb5da2eaf069ae535bc301269b1c8335b3fb2ccfb6e14f558257f37c3936466f9337e29cb4e68f092af670398738d4787e43e7fc76d70185c696919fca66fafd6c73065a1b2e46b7b6ea3e3227cd82be49b18d7e9975ca646db9feaa3916eb5085acfec8ce35fb8e5337cb67f411eefdc740a122e318fe1fa9904eb8dbdad8d390893446339463fe251fcd706f14844369af578298911edcdfa90e4aab64d8c6ebb55ecd37696484b58ab6e53209fd7fc6ae069b6b774d371d80a76a2474f94eed74dec84b584bc3fad8d83654379f8341bae9f0e6ead6eebad17f7)
(pk 9 24 0x728426b986f7cdba771cd351f8f17607e857ee9f6b8de6b51eaab8e69bde96fb0121b6773eb99cb76e63f3f2d818636ddd70c73e06025df69eaa8be1bc21a965b178c834cfed47968ba583feb0d73952c66b2f95edb9b06b5b3dbc2df66b36e3df8b5cfae0d857e6bbcc623ca74f96e72bf1773420d061b0333f2faa56fd59ab17209bd37c8771ca6a918d6cda2d26474e478e5ccbb75c2fe177db69d3fb0beab39a644ca566bcd7124af1367ba4fc7b2dd2dba6bb2c637832e9a2fbb25951e2906839260296728ca563c2fca8b86969945f5b06b4c9534cc556e6c769e53d9faa5190fccb8f37caf35c154b653d52daec78566117ede5fb0e2c6c592d191c55729b24b4d84df4256f17d586c3418e45cb4350e0991d6eeb8beaaa55df393579c5c0e7fdc96c24a8b86bae6c6f2f)))))))))
(br 137
(pk 9 38 0x45459144c8ead82ad22a368bd4eec8ae4cad48245714fec38e4716a2ab55bd8923d318c562264540491ebd2417ddf38ca7bb285a48c68ac57049fc882291563d5b5ec1c917baba8f3f80c2fe955ca020ae9bb24cf7fe75e8d6edb9fe466cb6e9142488568ad391467ffe0b08a57ff33211552955cd91bb4955b76393f67a7d12ec9a41f010bfaa3734eec63305da933fcd9928665d7854ff92135a98a38d39170f2b0c6444946d97828c67f5bd8bb67187c66464897d4e29fa6188bc0e89fd0b892476e1c6157e4447a9d892369d0b77c8c9c910755d24151b547aaa11846b7a230147d3055388e245f18d00b882bfeee85f26eb2c18ba722c2bf053f83c0cad703bba9f7646d555445f960bee2d544b168a06f6a7ff6e8138318c07479c3d54e326aba22cf3162d6829c19336557168b50a222d0a7f6785fd2c785fab8ff6a63d46d2dc31cb1a49d13750b34f9a0630aeefeacef8f63e415fb8cef85f71e0b0deeee3d10155736c665fb7957c2312f5b96f60295854ab87c1562dd369c8b3c85478daaab6e6e96ba9b0d04478b16be958b7efbac8b09c4c692cf2cc1c18cdfb246ae8a42a3cfe0f1b5552d0d95)
(br 133
(br 117
(pk 8 29 0x18945d56f2bcb6218be6fa9334896ddf29f24c4ebba7114fb5583c57715983baf18a9c145785f2bdd7263c322f508f62b507f6c29e89130c2819cad47d163cea06162213ad8175585f1b16c2fe3fab55905882e1925093fd2198295ebf38c8747989d64bdc3209e1a29640ebd16f8acdfc7f37126190e2bdcdb51eeba225e817af2afab6a90bba5b765af8aeea2496c5b6286fea2a23cec85032174d4ee28712b523303829a407950529c82cda76e9867aaebdaf92a15515712da56034a84f0d15479096c2fa18198b5517bf44d5f64866eb315ddc7ba1a760fd223cd369c848724d5f6415aadfe03f118eaa2bce4481c82cbd21daac47b8eec6acf)
(br 105
(pk 7 22 0x3be1dcd40666a3dca4566a21b394231f2b51f2a1672b1b55575eb577d2a8bd428e73c95f1c3902afbf56061f18a1c8237afd146bb9aaa80d7e7f1ae36efa57ee31aae92c7a245f71c6d051a47)
(br 99
(pk 8 33 0x72ebb165e90e98ec05aa33228f5be6bb24705351d77295ab6aaa6e9a6252c5e0b77bbaa253b8e95430da95495cd77dd911e98eee9a6c5aaaa29592b77a2b9422765e8455ca6392ab554a4d3375dd11e252a2c594f9e77f88c5a43e350554b8e426cf508f1391e4ac35e4aa6ea63cab1ec5ba2ac4acad93f2f4d3357158ff92a24454abec169156ab199774016c48701eddaacdf34e2d8ab76c6f63d12abb8a4a9c36d6e886ecaf9a6dcd724a630e3ff2bcb1d544af48df54ff2fb8e36828d05fefb3dde071b97ae690e57)
(pk 9 30 0x1b7392a1b4ddca9a48f52970ec582a2f59c2ab87a3d661403efbfad3a4a078667b534c866e436272d5ca9ba0f52936cd944905df1b82a2f8180b774a71b77b9ab148f03bbc5f7f8871decabb62fb3f77a3b5540f490589eedbb05baf29c8237afc6ba49b2897155c5fc58d319f358f0df8e318c67c146d1a29cdbbdc156028a0cb559324176c5f6abfdc5d92f522f62bb159b3bae253d4c787f3da3b93651235d8fc5993f03bbda415821f7745724aa737544d44a9c6efb014482a31b56e3bfbaeebc22ae99aad206ff0787d1547b929d44715b7b944d5dbbdddb1a3317dfe7f905c45f54c50db15cdd75f876af645abf8542d8d539c7da45d351ec41aeadf8a97503a3d15d99412416c5932eba546d5556ae382aebca73b851cb1f3e393ba1028d4ff666a989fcd7d4d80b89d35015a712ac64a31e1d3b62ac75df75d4957387bb3a2eb909cb3f7875353145d537522ec97ea3e8b8b3a55d707959aab5cf))))
(br 130
(pk 4 11 0x77c2bfdb7318ba1e75f94e272d)
(br 166
(pk 6 36 0x1884d4a769a1dca7ce36ad2d6b8eeaeb8289b286bec5e31a4a88ba1aaacf599883dfeb7a2bdc6ba558f67)
(br 112
(pk 6 31 0x13699dc5f05356be0abbaddb6d0daa72dd1d8bd6f608b83c63555c767aaeebad754ad2af76567)
(br 134
(pk 7 32 0xc1ca1f07a2231a01375d337d022baaf2b2dc0722263cb7692082b9a4f9b62982db653c6d856fed536f820e385a56fe0716e1586dc1735ab5716c9a6f8abadccfe95cd36e486d157718da4976dfc1589ab76dae39b6e6852536a9898cebf1d69c114acc38c6fe0a2eca782b6090ecfddf1b5159b6db89b2f3b16cf55544e46d8471a309c317)
(br 129
(pk 0 0 0x0)
(br 115
(pk 5 27 0x1a86b4c4d5538d95d71b1bedc5f60a18c61f17a7d57497bbfd660f77a2b3a550b)
(br 125
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 79
(pk 1 0 0x2d)
(br 131
(br 173
(pk 7 32 0x528274baacab8b758b2dc5554eb52b1b65e8096eb9aee8b75623c6c5ed2d545b8566f16377a3323762b3166ead9db2f86cc8b6ddc78b761c6ef7c5bd5d5b4eda8a55884ef89c4cd2dd57ea95bd8f77cc3bb25b512654e5fee0a8adb8d46371c87)
(pk 9 39 0x1142ecdaada6c94e75f8b60a456292abba75fb680e3926dd2a68addaa72170dde24edd4d55cbe70ed594f0ecd5685ab6bbe6c94e4e2e9154ddeed42c13edd4eebc955df060bf8b0bfb74970e1f1c3eed4c15e20e3e1d57539582efaf6d82ec1d542a011250ab617dd7ad7f933872d29d1527b2430ebd0cb46e9f369ddd90164d2b402abbba88a16e2e68b8c62fa2bdb9b66b9643fd8b6177965df35ca7065ae6b896e0e0d7777af3617f1e2f3117e2e5bba76ab078252554445f767af3b45d9f14b28662332ef2f6540f8140b5b4e3921b54f38b6c1e776a85f7f55d82ff1380cd70be6a2f2d937352a1dd5327552dd112af88f06b8afa2b69eab8d5243e072dc0dab17eb69b31612cd10452f5b71ae379567c2c9db155c9963d83fe2f965dd18a5970c4b89da70b72eabe2dc18254329b16dd0b90c4940e0a5eb8e5d655b4153644cedaae95858edc3330f84c2560e936cc17c5125b7faaa62e6e70e24cbe95aaaeebfc6d84c4db444b6c7b9a5baae95f7))
(pk 0 0 0x0))))))))))))))))),
(br 130
(pk 0 0 0x0)
(br 132
(br 184
(pk 9 44 0xdb2995e50b182eae869510e3f4b3b9722d82f1e70a7944c282a5692bb2b4e596a81dde471b32c558250573b05b9a135384e169667eae988f02888e9165a6eb1e9555dc585e35115c6f8e4a83256db02d92e08dee3b9a4aa4cbc9168edaa7225253ca64d8b42d8f01695171b05545571d7577b2a56d30532e12526d7da60a1fb17c387d0c6de329d452b5a5f0e5696415855729ddd7577a8a552b7346d0dec745d95e3369cd3168ecaef75511d774d330caddaa97915c5d9ba8594e1f7b2c8dacee3b0417987691103e5537752aeaefce7379a16c2699ccea599426db5d9056a93bbca5665ea60226cbda650d79256daecad3b8e95851dfbc3f039ce7734b23aa54b867336a2670e738af15250fc6d15b5f016c5bdb8bbd2a8913612c81bba459b295a1bb5ccb8d7c0e77934af38d9eea5ba9a6e23657955965852ae63b8221e721c4a124aa0aa49640d440e4165b45645a560a36c79a695716142ce7c64ac6cbfd7)
(br 176
(pk 7 37 0xf6a586476163cd975ec137545d52c5755d2a5b94e5aca53eb9ddd7cc16894d7d8bef96b0482ccaa7b1e3650e0ff795b7c60a8e385a2b4a9baabb552dcd75e2b8998b42dcc9b2d3ce3056f2ea5addadc8bce75cd856dcf0cb742e5643fa699b63cad2f8b418e874eee681bcb3a948b4a8da2f3)
(br 200
(pk 8 28 0x75c4cb4743a570da0deceeab822d6fec88974adcd3b49b56284c270b2556e458f9ec5d2aecb548f0217d20fcbab85d0faf1c686432e75c4f044aa6f50e967bea43170164387e97024471fd3b16257ed948897ef88596e9688f7d82e6bae53da79de84cbb01643f4d045c53af0eaeefb9923b16437195717576066278e3c790b958afba6f92222f048e6f7957ed23ba8d85b42f8f22f5e2bee658b1dfebc322d2b4c8b74377183d73745770e53dd35cd62d2b38d04bbe7763c2bce67f18b4772e5f16851ca3a8bb93239a576c8b357a8aeb78e85f959659c929b7b6da8587c6d1c64e3d791760ac177f3)
(br 104
(pk 7 35 0xed8e8a7e67defb046de3c2f9a65a8ede343b6ddd365db22d8082a5bbaf652c78b8e80b60b9a597b431b0520a56270ac36f9ac61e32fa1dccae0e4155160a16368b94e5ba1a1fbfa55737dd7)
(br 169
(pk 9 38 0x672e99054569eedba6b05cd42d852b2c6a26786f2fa7267453b2eaf652eec07651d3642a7d2e180b0d2a3aef41d8a2922a08f4ddad9bb23c05ce88be8e938e6a1d5c27bb29c571de99144eee9b2c5b1280b32e73b899872dddd20835f14ef405b4f3658b4b13c3daf3396e594a9c8eb8b0b99b2289b2ba9bafa77af6330e77016d3c294ab0b896e04e68b16e2dfd9dd4a4dea00b4f3bd15c4f8f21d11117b495afbbf39718fce6717652cb9a00f7c6c4e1ce3d82dd7b2ba9b245b9a0aa058947ac39cfba77fea98f6b7173a7869f401e9a3397437d2c8e99ccf0ce4b2fac78e8b9163bf3ef80b0b8ee9e2af9c77046739734154580e3cb2fa3a4e6cb7c49ce39e635f2f573389b98522b0e5b39e090c5f4f09f5ae3b73bbdd2005e78643888149ca6fa9521e52238f5169e3ae6458f82f9dde270574d4a9bec7b0b4f517d39f19cc88e716ddef97199c4d0b617d3969eca44fc328be71d34f322f97185b7352b8cb7fb40bb6c5515829657b4f0f934d36be77a278243779eaee6b1ee29f22c6d450d0b61754b7d651d730f8280b2ece6363a96861f13368e44d154adae57b1e2ecdd17b6c2e5f)
(pk 8 25 0x16bb97c5c5d94e1f2dddd54952263aca27678a67f6733682f977bef8b7a255cf64f04f65bf4ca13e78616a997cd977644e89eea85c51b695e62ec3ef67b368296ec1734c589cb7e86e18274cf6d571ec0e5cef86c1775cdce8733f8c2e3c688b765f3b2b04a77d0da4c8adb3bfccc3e90434ad5dafb76772ee6bba8774d29dc594d34ad9493221b16e68aeed055dd6574d4139dc655c98da6d8be1b79f9))))))
(br 138
(br 176
(pk 7 22 0x35bba718093d95d13cb182b62fdfb8910e15e42fa45323c6fe520dad921e29631b63ddf0b82b5bf5ceba1675cda4597ad65b794aa5653db9dafb0f38c16df399d6338cb77324121d573d19d6ef72ca77117cdb)
(br 102
(pk 7 27 0x8bf5b2c582b43cf2504a75fbc1b73a5686a24785a36b548b2bbbc6d0d176d33a1d28d733a1c0e11223c6fae36bb52b0579db73180be758d0faeb717a61c4796ee98afb9a094154abd8d04b6bb1e8ef3b0535fd774e69f6c2b9b25bf7dc4efcb29cdb03)
(pk 9 33 0x11286dfbcb1bdf72bcf4db7b23a16e9c0d4fdad04aa514d329a872af0976c2c7ee990ae58cd70d721de41ed3ca6bb7cc92f04f78ec14ba4bfb97db738c631c385585c9faae8918d18dbf2a2932c460e236988f888cd9053e865e8eb16e6a16eb91d4a61ef4adc874da1c7dd0ceb4f6094d8545d48ef636bea94b5ac6f5983de71e34b594fae5aed86cfded6ab55d76dcad7368ea1db598721c6362cbd20b528f515b5f76dbb5a71b718ced9298ba9892f48255d8b18caed56d55a45a545fd8ebf7be18d576b7b6dca49fc49b18fd69d916db423e94b2ada5eb168945374a9888c571fde2ba565a374b98fef93b0c6c575a568a2b9ba8896a278bac63d036d92edcc82b44f15cb2a5444da85adc5b957d6ef4adb7963db640ea54a8d71bd2d2b76d5277977d016c169f70775b3d72ef68da16ea45a5695879c35f4ac2573515f5c0c79cfbb777c7a5b20c4bc91c95412b597a23c3769f77bcb4f7415566447894b9a603f50bceb4e5bf5c5cd34adb2e2539b64581dd4e45714cd36de58e1dca37b93)))
(br 124
(pk 8 48 0x95652d4441d0b676ae5ddd62d0b60bbee694c8e2afd9ef9329d98f073ac045e58c79de22652a94e5ea16536be896ecd9ebfb0ed543bdeea0b9d60b96a884f17779b43657d672d612ea1c2afd739651c9f9d6a9dd651d73acaee45bab49b22ee994f2dd7874f61d77c992720b766cf5d82d5763a165e87fb2a21d738f5550e6f9ecd9753efa86cec25ab70750e6d34d091948e02c6ceb10557ae75dd374db317d2dcd37561ca150aabba3261c6baaeef9df1ae5ea168e06b79b2eadd8da24b7ae2e7286ce6994d95f585dee658f9582b9d0f0d746b317d4a262f)
(br 122
(pk 7 41 0x1824ddf69ebf554bd42dcd15dde556252596be36eca958f4a9baedb772d6e03ca6ef6dae69b7b1e9ad5512a45eb532ccb76c7bd7df35aab4a1b4735cf88fbb1cdd6c46dcec269b5512faa2ea5a959ca194e46ff119d13fed85cd2bda48b3de3c3d47529cb39d7317b36618dd0631fd7b4faf7df31e74ebe791b5f3)
(br 114
(pk 9 42 0x18b7ff36ae7690377b8a8bb2f62f94e69806cfcdc39a6768f947bc8b3aa0b39a9e8cf68d9b6ff465a40d3b448bef6e20941534c8bec9cdd4a787cd376c5f5b1dfe6ee5ecaceb843779c44d942c791b7b44bbb9e638018dcae8bb20a912905b6ba35e4aa5e91643a9f96f9f5ce6e4ff17ddd42cd34441577a570cb71d447baedb73b872552f5009b2e994d0ce512d29d96ec206957b36ddf948c8e0a074b118dbbc37cc7fcb6ed1d9c92bcc6fae741d1d73b2ddaeeb8a17fe3d29ca6caa2a547677673943233779a3294cb6ebdc545163694f255765c3a545f29cdb61365117350b34c148ef6eb96e72864607778ae96b21d75162ce34ab76d7ce9198217fc3aa73ff2a161f94d0c7aef1777c873bb3a94b26ef1d9e5a095e5473ab0474aeada18fba0fcfa2b2c9b2735dcdb7d8de654afb4eb2c4718d2dddd7c8ec6a2aedb0112962ac191d56d7752fae653d23bc1676e288fe4b791d2b7747a6c23c15dbbb11d090c7db5b98211fd56f238deedb29b25bb8cedcae70c6ca96dd5129c0da45f17444d3714026deb)
(br 180
(br 119
(pk 7 29 0x6d31e53f7b9a2fe02ce6c90e05eba247ff79b3beb688f33b0e29c3b3ff5423f93f29c8be3b4980c944a9b264d9608094530ecd328da07df029b245a54a77b0fd8f1b20b2e3351f303a56ed1783affe0eed04aeea01231721d2a9750b4a9ffd939733b9d4b2d)
(br 129
(pk 6 23 0x19a9553b3dac152acd2f5dacac3d78cda5095a2cd15dc516bf5bab69a6071396cdd731301ecd72733a5a2f)
(br 169
(br 135
(pk 7 34 0x3a81eb764b782548517aaa9f2d3ff2bb5c4b78f92b97fe0a7fa2cc12f6d767ed3cffa209ffdb683b029bc990be32db90eefa4fb1fed63e274958f2689627ff71775240cba9f76f900e5eff9ecbdc5df42c87036dddad66d13c15bb66fa28daab83cee17b973)
(pk 9 44 0xc5894e13d94574ef0bbc455bec5aba35d5249ea0f25c3b77ca7c7b344c0b59aa64111ee6bbc005d4b77b710aa71bbb94b4b769257afd3e2b8522f9a6c7f90e2cd19a337ca28bee2eadaec7fb133758b4125b07ad6977ca719b2a07016e6aa555179c6efc13c9b0b4e775d7db34668a47b66bbb7682513cb6b43f0781d11549c6e6aaa2f4577d5d9ed3ddb13bfc0d459c1a7ffdbdda773fc4c9c77f2060f8fcff698061f07dc6d7cd3225ff29a58cee9fa2288e31f36c894d330ee2ef60ff99a260e133351cff63cef4540f34dcd0566fba66d81e0ddf6be92d1653da23db5d4a26bc975092c67755d3ed2669bd6ee39fea634e3b3cf65554ab3d2b0e22bcac0c5f7fe085f14a454158097b22de5db63d5734d47a895b35a55719be40c5f34cdd69eed90e2755544d8d2377afcb06c9c79c04c3a491ddbbb11e6ef5f1df05db6c96f496091dbb0701e4a412d7e54817bdb56e2b83ca6db9521f01644a0d791dbb70ec580915ddfaa92add7373eb0e3b762671fdb35db6023356e337a6138ec64571d6bc26ddf9227e2cf66d049c6cf17c1eb40e4596d2a270542c0c5ea2ef735959cda6b2e3d9721c12b297aee9a6ebdac148e668da45b9bcce6958bb9))
(br 109
(pk 8 35 0x19a8ac1e539dffeaab6e07ad1dade53c135f1c97dd21ddf374bd2af0b22dd4d64cd312b0b766e13d0493296d307b3c0c4e53aaab40b74afb75bbeedb6ea51bc16ab29b553e5a8a0a0f1bd139c669b45d946083b5a894e459d0ef304dd66b66a4a7cd31b595ccb4be3c92bcfaccfcd36c8b12f5aaa0777a56ed2b9ba6785a95aa9f612d6577cd31b45c74a5e667ab9acbf7e7533594ebcdd6794ecab59dcc0734dde771607ce8ba094d7aae6f932cf65132f1decfe60704a4c052fb7394c87176ed9e0f734dd04a6db8818bfacca5e05ebb2cb45be582db83c5f1b53e69b3c6c03a7c3eb7d6e6cd95)
(pk 8 33 0x1d390ee7e607334b4e65c04f5e93b92ab87375aaed94e66a5cad2a2e9f0554b29d79914cd72655b9697c77b3f36b1d16b345fe47788ae5d4ede795e6719ffaf4f14758ba32a913b1e36aaac587cb765396722ad1de982f94a577fbbe95955699ff196971dd7b1627e6668cdd62f34eb6a9afcb168766b85a639558bc665b694c1f9ccd44968daa23ac272539a62ee691c557b62fb3cd3cef5eb3ffccf5394bc46d3379ca9b0e88938e7cabbd94573bc5db7ff33dd4294af4f32dcb40e962f254275beb3597cef7e6b0db36ae30eb734b415b729c223af052b76cc5f93a36a547ff7bcb8ed6ebd8be60bbfd2b3b8f35969ccb35b6eee17ab83)))))
(br 116
(pk 7 31 0xba6fbaf7694e95b0b162ecd75391b2d4367bfc1ed2c1677368af1cff9567b5f37a89e86a7f825af476c79ff941f39bee0932f321bed8c2d36dbbe7fd5ddd42ddaef1737c9921ce4e8073a8d55)
(br 108
(br 119
(pk 7 27 0xa5dba55db69ed27abd6c8cc9c6d5637825176e1d0b1b41ba37e4719b5aae1ddbef10616fa8ad25f14ba7385f23c42d8fdb82b16bb9abd74558256ab76654fcc3afd69dc389c5f76c84fefcbcce66dc6d39e087f2a60e3dcd26436a39cfdbae2eed13774d34496b34b74b77d57)
(pk 9 37 0x11c75d79b389c51c96b34db8b59a3a17c952d66a9a8b8c55758e9159bdf0ebac7654cfcf8e7d17c77a6730df9ce67a2f86d2d66a88efe6d6fa4e3eb91cf34af3c13eb611d1b5f56e8904fae59b1682dc5d675bba9594ee2e9b04cd6eca6472d51611b6550b34df4e44c5fab8d3ad9c74cad6ef51e60efb75acd35b99cf05c73343ad62d66e3cd64c73e3bbe2671c7eed9c613c13ce7fa78e73cca137366b39c63a6d8a6de3b1ad17d557944f74ec10166c9167194ee6a569dbab6d42ddb77dc777b881c4ea22ed66926e672a634dd3b59ac99cb3d5c3ae6e2732d669adcd2cb7cf0ec49beb9ad9dcc17f98b5df6693426b3d55ed82e2d4b2ebb62fb5a3b1bd9fb359f1eeea059eefaabb719a5ba58be3d29d5571c5d9c4d145b8beb67d5c1996696efa3d03bbc8b171371c9929d9c15cc74da06f3a4aef4c742cdd402a574daaa32adb94eec81d2b75d82556039329a76fa698bb765a36b2b98ea249c26222e3cee28923b2968d71b5c76ddbb34c5c75ccdda566ed6ecd17fcfb))
(br 100
(br 196
(br 126
(pk 0 0 0x0)
(br 102
(pk 6 12 0xa933798ecb7133e923bea77ac6b95732735b38eadc4affc29ebce513ae673772593eb9553375d5cb46bfaf38e8bee62689fb0efce194a6d)
(br 228
(pk 8 29 0x113ccb736d52c6ca5db3644c2bf33b9cce9ccba0944939cd0e0fb6ce67327ef8e7db154e7a7853c9c8c7574d63b2c60f333452e2ff339ce1b0b59699b8f04c3ddf173b676cae95bdf32381fbe813d39b7a77e6bced97643e3b6bcaa96b80fa78526f9dc3b14edb8eb72aa3b2cedc126b731d334d6eb8eb3adce64c5b8a773951daae086ddb335a78ebbe6f399c99ad3cb7438e65daf1e6bffa921626431d2e4af59ae29ce94a636f4a8cdb8eb1eb42e176b1df643d536c3b14e74a4bc794ca5461d5a19f211b358abd9cb294ad0237a3b77c8eeb83c4d8f3bd526691f37f90fc9697c17e6338bf5cdf76c1596efae64bd79d60a59a38ecd6b2d46335ce093585bebce462dd9b1466b9e3ca5ef9f5c74523dbe9)
(br 214
(pk 7 32 0x3075b54bd476025a412bba16fade78e43b297d61172d713658f6dca7134db76c6b1fff4335a32e9c76b3a608e91b4a4aa57b76dd763d84ce5daf9876f3ce6d1197c35f6d8f5bb04695bd179751b1e18da435acd)
(pk 9 28 0x2aa58c71d85da46f269c5bd54f2462bb8fc43b2f041eeab826c91eafe7e76c09ad172329ed7e4d382ed669c9c0f1bfe7994c9cccde9c66b6c264cdf26f8f44c4f5704d6b174e87f83fe6091818e758ad48137048cba69a9af3bbb6ef9aeae69ccd1d8a132339970396eec91d2cb4cd2f9ce093ae3ae6ff477b708f989c58c26e6ff22ac058baa784fdb1ac8ab29fe594a3b1def3ccbe29fd8e69d5395433eb2ae74db270aaef8beff3b8f85f0b71b55df5e75919ddcccd3997cd38cd5a23ef88f6eaae91327b34eef03a287cb52ccd3690e0b88f0ddaef21d1561e63af574ab6e2ec1d78f043777f97e646812d2dd1473c13a1d0711cb0b7ce23ff29a8bb68117d616fdb16f8296cd36c15c77edf36b36c9c4311eb35adcd6e6740aa1fff3bb3f2be675a668f79eab82ca45c05a15643f1cfbcdef46f0fa3b0545771d5554935d92ddd48eed1b03a5b153b6cd2d40bfcbe172959a5a07453391eb2aa95edc95f7f482e86eb9be9523bb6f6436687c197177b0f303a29b54d)))))
(br 204
(pk 9 31 0x21f30866ddd15d2be62ef6ebe739f93934d84e7de5a465b9b6aba59ccff0a477b2d3a1c91dda8905e6ce4e23073b8999ea58b3bd735ec4e89e0addb36d5721db7557ae09cb067fb4ccef7d933cadd4ff3a5ac22e0a7feec9b6ea8bd7183d7aaa27bcb9976c3b574445f480fce6cc11115bb494ca7055d77d04a774775521d82db76ec5cd371037976cdb9525a3d605f9d2a19b6770396eaba5969197c6bf28655d6b08b95e0aed8bebf1b63c1651afdf58f76baef6dd92bacb4bd5ba18150cbe733ee2aba7317233d305465ba955f352530bbe419aceda0923baba740bbeabb1f523e163363d75cb50dc40d2c5f40975d4527d1763ddf17dccb62a3b06da322d8b2f5dd298ae14bab76c7a56e2ebca96b98abadf5aaa52b582b8e5d1dbce9668cfb721df582e987dedd4e70c0d2517dc776d8b0bee397b2b7161779cb8713364b70396a5aae6d)
(br 174
(pk 6 28 0x1db60975143e57a25aa45cac179bc99a43aaae691c2979b4dca18cd36072dd2c6966a3132d55c6d)
(br 220
(pk 9 34 0x61e65e94ee68cc82515dd5f42f0c5d828fa6dce07132d234b09eb1396e2550d1277cf5736c7274e7db6780b9b715711773f0a502c117687079dc43e90530e6c9b6f2a7e965bb34276909a1e60f94b166404f70e379b7ef9b660e9e2ecc10246d9ef04cc94f35e3c47076738675da48d8f07f13399ab734f13061ac9f5d9c74f3cc13ebb6c265a2df38e84fcce70d5eb19cccdd6e6d20245cb1a3b30eef8afb6ee1c6f22542acd6e78f15de4e6a78cde9a86af183cc1b4f55ea43bf3231388d9a3aab8a42bc19b5141759a6d3baa4572c66c9b613ab9ad6e2779691d438b4dde7257ccdb1ad6ec7b34747f8e1ae287cba77a6da1c8244fcdf1e80b74d1570a77a6de0b291b60c43f6c128bb1a729ac4ac799a8ecb1b4d04f570a5d7975ccb12a041514d63aebdcddd1d9b7d2cf33426f1c77690782e9e2dcd375ee666d48b1b999aebd9e5d8d353c3a2fe4e6ce669b4ce03e6f22ed571a45f3f1ce66d358bb66b3e542676f98e99acfeb8cd796dc4c5c4d55c4ed6e63acf4755)
(br 212
(pk 9 32 0x1d3ade9b1cee5af0eed7d3dcc8afbf13a00875b60a8eca691299f1ee9a6c974c166a1cef99b15948bb37d2b338e8f20c2ef4a3b29eef0128934b59a78f71e6cfdb8d79c4d2b63cdf3356e16396daf07b1ed3cb744b8ba6b29031cfc8e8282fe52dbe6df883cb71dbcc19b6af1cc2bb8cd5d098e99a6b58c5263cb198f8955e2845669ba0afaeadbd3f2c65a53f266f8ee91ae29b2668cd73063654f439d7335b70d9e666b4e3c894b2dd4f3ae5b8b59a3b571fe389592bd742cd31760f6795e1f60b9a6e91c05b4f1b7789f9b59a696e66f6c01f6c95939a6eebd91b887bb737dde02f99cc6cb9b596f9f04e6475cf4f338547775930ea94afd15db03057d69ee25e96ea7b8e6b1df23bbae3aeb956929baf62db744b89181bb63b570d6b78a1f66b3eaa476359198b44bd7672a65495b5af4d6b711c9e0888a311ebab9143f5546f7321f7bd0a54fd4f0ebebc153f3056326875ac6f1a4531db6cab8bb16369477b7e38bf3ae623d6470fc1f9f8d65d225016aab8e95a91353f067311ceb5aaa0ff2cfff)
(br 236
(pk 8 27 0xe608d1d9b747fc4c6c43cb2d4a887cfaddb0985612c2ff9d7d65347a472d7b39733bbbc3e02c159d229b59e15e0ad2876689c69263a54bcf336c06d3fe1df0f992b9d0b70e272dd5702eb01b394f5a22ed12dab4ef7aa961eb9acd96a19ad1bc8dba460ff80f99d3fcd64db6b186713d655c1974d7fe86460f1354fca6aa5e5631488b01933059a6b335b63346d1bcba53cb5e8021e6b3345273269af1e13336ae75dcc9c3b9d5e60a548c0c74cd29aa7e335b61d5b95753c4e55f1e8735b38cfad6e5a86a91b48cdb1d73348dad646cd1fe3847fe437794b2b67116cfc72570be6264adfe46951b67d67339e736b3f6e3490fac0c45d752698d96bca550c8d9f8b5ad2af6721f0160ac873ac54ff15d0b794ac0c3e02c1590fcc4e66b4d)
(pk 8 29 0x1fe448f52b34dc5c73be0c85ffaaa54bffbf99c736ef64c07feedeb3389a58d65be739432329a43b98ee0827ad9c1ec04291721dcc776b9ac3e86eea6bd09c138fb7ce2e465342921c77de99c744cde155d6e3a1a2e70a4a6aa4efe62e05674d72ac3bef4e68758cee1d730ebae1596bc8e3b39e3ddf1116b050543e2bb1e2ef9f6c2251ddbaa4f5db1296e0ad8f8249c35adc6fe390e2e2be02cc13d4b06535e58d0494f76d9acf1d7d6271d6d82fcce6eefa8a6d96e5a071d4b1371d9e0eff9d76d9d7c15f96ee640df4ee130addbd622ad5559a733359e267da52d6b47a43a031d43e6465a6712af1fd7d62d66f9)))))))
(br 196
(br 92
(pk 8 26 0xe9e65ff91a94a6abb4b047b16f8f1dff444ffc590eaaa955213e70f79eab2a232a9f7e4b5158475ceb93822a28aee82515ca7d54b6c7b6ee26c45a317c25e788a8b88f45f69abeb3b9553c8ae0cf7bb6252b36ddf0642937d8f04ae3821f75daa0abfe1b4ac190f9b415775ecebbb9de748daf98df0bec7bbe6bab8a4e6409476d3ca7957edd2b5b6d7644d29a34e6fb6e7701653ddf6eea4d302712dc111b596bb1cbbe4e66d0b7d214b6e2eeaa69ec135f6c1be66d29e009c1f2696d9cda6aaa6b1485df4e69ab8d76f4ca46d62f95f0b47c7e6b3056b08db159a21b4a95116eddae3ccce6d5774ca62fa28a7d63a465c6b66836e7992cb739460e91f327cf)
(br 84
(pk 9 37 0x21f1f98e617a57272ab63e54e70d95f5aaf60abae92e70d97d14194f32abc11bdc71ae8ed1655d7d21b7cdf5557739f74e7843079e765433bf69cdcb9929a35d1d8bb01653d8f775daef6513eddb6a258b299b68af6ea95e7918981cb52cb777d571684cb4a72ddc3a3b4b13e09c75367b16e65b709fb69eedb1e750bfc7ff04598715f70e6c94d0b0545f37555ffebb8ecf77db7734b557477448d2a3638e29eb763dff8234f5c37809baa2ae6879d716bfb6ff365570fdbb0548777caf853dd7cae0b6dc77fd8dd9545a239f583d867372c2958996e5a074b36823652741da55b76ca44d3afacd66f69e03b5d167ffe0f42c874647a7777aaa369c9dfcd9eefaae74166a76e17799b45ab716f1ccf432ecc7b6c5d399b4be63cd6b70a39ef953550bee391bb5c43f77d9e5346d811ccda5aca17f591e91bb6b5ba18da5b1416f459faeaecd)
(br 24
(pk 0 0 0x0)
(br 94
(pk 6 13 0x1950ceda31d1769eab8773c1455623e5738be2e33568e9839e3351b0eb33ddb3b27415743a6d)
(br 76
(pk 8 38 0x14f43e38b9db539521e3cb6c10d9ca8a96d82a529e9752382bcdc43179f995c17e3b0511734128be5b713915c8f2b6503899cddddd12bcc2f0cd9710bb9065940e266d0aa9be65b3b83d2baa33b491d0b11eef96d8f779dc5fe6ca27da3cf343672382503bbdc457651360fb39e12dd9e965ae99cd1a04db55c5d99c1bcfec259b3ded9952911ee9e72f412b8b299f0585267c599f6ee643657445445eaa182faf9d4ca736c6032c6ce92d62c99d7c79d7ab84cbecf23d6ff33ce5feab9d)
(br 119
(pk 5 21 0xbcd9d020a89cffe3b54e3e5137748cb7754ac0eed55ce674b52ccd)
(br 50
(pk 7 22 0x6b231d614b63d038a99a1541ed5f1346f67ea967828748911fcc4c0b2c479e66b289568c328111fff4e23148e6460fc54155266852ba1570bac749523e666a058f0a5be230eb9b3c8cd75739c1205db9b7c783214f4e23ff2e83ad65b176793852abb1f8a8aa85424a6b291b58f0a5bfd7)
(br 170
(pk 5 13 0x6695df45f172d1d039b25bb8a59cd9a6c3bd3)
(pk 9 32 0x6773276d796d0480ebaec9b6b2396dc7be1bec709f3f398645dc780919c9f6e1d3783c2a9ac74a7b1ee629a8c6f36ccd36e2a833d3a042c6414249c17fc5f41d827a5768befa5a36e14c1e6676b4c99a6c0a52f3c7828e2b2a4643b99efb28beb633f3653917134b03b1ea5051d610dad5d06773364ec7e2a13add94145f8023073913cd94cde385c47cdad4a0bff523152309f58bb29527e0a2f949f94fccc549a6d9b0d79dccd8de439acd7dbaa8aaa5813c725b6ce78f651630aaca4b7fe81e9c19eb8c163dffacba6b53cd66f4762ec3058f77e55b7ef236be62f99a83b532de2644c87e0a55a04a65d1484dcc1b358dcbc163d946f270ee2a6bed8b4320f17c53d1852815bdbe0ea31ceaa2be02c6b9552edef4d846e755609e53457c18e02d076ec7176155ef72975c6f35812825b5e5b11bafdf36c25b71e1494fcf02873aa878175d494d9e74ed6b681183cdacdb067ff4f3985246233a66bb9cc2e3a5b955d62eb34d8e5dce63ad68c07e09adccd8b982a65de386c74a28ffc67f30db3eb23eb91e3389d252d36512e26d94ec79b35ff8522ec5f09bfc9a0f3b9199a33574467277a6339b3b91899ad9a3b57)))))))))
(br 204
(br 92
(pk 9 41 0x6960bbb9d151dbe94f35e3d946b90edbbae7269a322f8b7494b7eb80b38fee59af6eef2da94d72b62c8e8ca2818dbeb9a86cace95ff409afcb545cb584d68cee5d36ddf08bff35e3ca710cd3c787c1c5c8777d55779dc5b727412b9fb66c8aeebdc7775f585a4b594ef5575cd3034329e813917ddf2ebc91d48dacf2aa89295c4bb1e95bba554d25c6bb05027aef1d34cdb12ae73cc117a6de3860f6d1163f3c574adc5170875efc9190c879ffdaf982df3eb1af3a2d82d1177b89acb752a2b57dbbaa2dbbe8b818be865a8c9a681391ebc8e3a2ebff61231b5dfab875e6c82ba4a7461f37a5ebba02cdb62db777bdaaaefa56eb8aefa5d63c292985f2dc4d5491deddd23ca76da798afbb45d5a2d8a2dc22d3491d17b15dd729eb3c9195e6db1e2fb5e09ac8d026eb6e2b8b76b2303f5c96ba65f251795a4acaf9ac8eae79c1e39bb377841f2574a330aebb8b76dd539ecd)
(br 84
(pk 9 36 0x1cc6df9bbcdd0545775d55cef62fb8bb5dd3934c73739efacac2265a465b81d2ddf4767755c23d21fa2228e3d5737a0adc7305e0addd5145f6dcebcaddf7348e71c03d32c9968da5416f2b5516fd71e92bdb7742da55fbe60e0b16e15b1e5576e7b88e701f5205e399f1e3d4395734917396aa49bb9a48256eef8be43b6e7763c8ee6a55d52b6998b75e3213cfd61db37cce6e7bb55515c5db0a56e1c4d1dbbe5baae5a074b369bb69ffadd0ed159fedd3bd711affd166bddbdb3fc13fcbb056db8de46bcffd2e2f65eb15136ae6ba2698125b6cddb5a9cff5d1ea283d1921d5577b3c6d393bf9bbe773a4a8d7522df1fdf0367e60b097d1d9df772562fbae8ef6e1bdb68155c51233ad6e14d60acf53554ab8596ba22badd2b21c292afd715f4ec602c5d9b6194ee2923828dbb6d3e09157065ae7321597cededc2f8126de3b1c96f55d232cb2593733bb6ec5b55dac2f6468a36695a1ad6e2b97af7a4d29b9903c10272c57dded541dbb48d16c174e0a36f7a77cfcdda5d54d7570b632baa924aeb478ecd)
(br 68
(pk 8 33 0x1796ceea0f26f5c5fd617d5e2abac876ddf4d317395bc9a3dab94d36c5f63dfe6c05137d7539ab9ff8f6ab0b9929eee9a619f5addf45ca7391e9bcfc0d0c4bd68c5da3b40847c770e6d832dbade23962ed6ef90eaabbc7a0f3b8eee4e9ac261df5e7abb1e6f8beff034335a34251da045de9e35d5d8f7ff6c26e79746776f5a89a6771335edc5f7fb5585f4e594b4d68c51ffc78bb3d0c158bb2ed48edd63593557ae35e7a535a9e33eb959acaaadc0cd37f94e6df4e595aa2e5a13cf4335a33ff1e8ed025d21c9c6d339c94a58b17869290cf4ed818be03a52d8dbd54f42936e44f781ae87a89c78aae723c898ae2529677534d69ffcdb08e919cd4a8ee7f3)
(br 212
(pk 9 32 0x1d7d6a596ea2cb967263dbcdbad16878de67315e66681f8f3156f52ccf6f31553c57f639cd04e3e7e379cfc9d71d675b9b1a59b02315e6d566c70380b4addd2dd8f956bed99a2ed6f476d3ca79b637e787574d6334e7151d19a02ad6ea52d17d182f9333466a3315e6ce5d36f046dc999aee6b35b3e2ae6cf39b3918de6f58f2e8e9b68cb6fdbf6118eb99759d830770c2d6683c337ae299303f39a7ad02695d19b9e863a290b5c77f3f2770ef32d3d571ca1b3f6abb45396c2078a457c532e75f59681977669a4cd51796d80f463341ecfad9f9a63a2ff6caaa1e08de1b7a4ee2edb74648f3c67d6e76f19acf1d5d157d67736ddb416fbfcff1329b1e6df39feefa3b73235d8f36c4f0467d72ac5b54d79e69b29c8b96918e7990e865d2730474dbf32eaaec794a0a71ecd7f83)
(br 228
(pk 7 24 0xe7cf9c307bb6d3d552e39d5739cda6cac25b807cce9691a581d1d8bb36c4cee33bbee3d54db3d9373206462fb1e35c873bbceb1ccd9b646db995acd68f8e6bc78d3c8f2ac6f2f8df6de94d257ccae62e29119d3d6ee0a70436b4f20d9aff)
(pk 9 41 0x3aea51b45ae6cdf4ad5540bda1918beef13f355cf2ab8d83d8f6967d604736d65379d2c544dd38d746405e9ea515f763904db652f7a0f29e3785211a5baf2a2e2be14b87790d7d7572af8f1dd555d2aeb4d39e2ddafbe15f0259a1d7905f8643d20f678e91b09e7bcef27e675eae67b6cee2ec3b9367138bbcb3c8cd3d62dc2dc1e728eae55f5974d7df36d2b6dcabf5cdb91f92ae365ba38af804c311b99d7597c8ec2f57149c75a4a8366901608eb9d15536f286f6e3b083cd31ce78e81fde6947ccebd5cebb6c5d9dc2671f38ceb73606f23adb96b08bb3cd323d635f71dacd86fba77643d845ce9e95185c8e04472afacdf6117d0f04e3ad21d8520cd2f2a92d5d11e7b34553cb48b7af8da02ddf769baee82a88a950c8f494f7b08ee69b2996c152329e1e678565937c88abcee83f39b714837a4748d842929e873baba67270333f79859e563975437751da27bbc1521d2b34c4d15f042f894cf35c3be45f116eff1f99dcdb176609b613d2db82dea739bd36fb6138c84cbe13268ee87732130675fcb3c8f58058be4a91f1c6bb6e7953c47821ce570585da9681678be776dc95f3df32b5a39cc8e186d69df06cde9aff))))))
(br 178
(pk 8 27 0x38e77ffd9690fd71bdc719934d045dd2c6965b8d71ea8b343f67bbc3a5c77fa75e2b389803b0ea23a849dd2bec7b5be7334d3098aa96e3f9cd317337ae33b0e2e6991299f8e30f8f62db74259ee23056ecd1bcd817372aea7713b494d8b43b5129c4c5da278ae6c9a6db84faeff3dd601fca56ec16dc8b0395ed63ac39c738e750b77963679bdff39452d176268c463aff8606fa3bf0cd463efaebba9ca289de5093baa45d9058f4acaf61c7471ceffaaa5a260c6b26c4ae65fe5f)
(br 92
(br 174
(pk 6 22 0x2552c8b7326db4f6911795ad9aef77d1d9d7232dddf36d8719bb71ad6eef9dce4b50f1e75ccd2d959acd6cd45611b230669b6f74fcdd5b8afa222bcaa19694fe39af3f177921c6d)
(br 220
(pk 8 30 0x691c5dca5064efcbb4a6c10f8d27ac11aee3a2a95254adc4db363bf7b091f31d7aaeb398b5a47d4fc0cd25aca78fb5c1f3686d13f1ee3ccaa04bde92bd3cd3021afcc86e3b01674d53c5b82697732997586ba2a331ec384fca7adc8bdf15382efa3b1bd02e64af399b4dbe958c7336f6ca7edbf934d0bb69456deaacd05f998f723a2ecb76576b481c8cb52db76b2714d69ed21b35a333f334f3a3e01deaf84772ce91b998fd60244fc71f044a935a50f1eb18e6447a7e9451381bdee7e1b29a23d2d341f6b53c6085c238ff26b8c98f02d55ff1db1ccab88aed66e88f1ae53176a2538da1767798292c6cdcf)
(br 170
(pk 0 0 0x0)
(br 212
(pk 9 31 0x1ffcdac3aff2736fc736e6f01660bfdb67f81208e580960f32e6477af484a8afffb991e8bb2909ff1d4fc192c6a960a6bcdf29e8a43e9e2a4e9b77791f36bf208f6ec14acdb9769e7df1cf6ed6ee053e3d3f2d6b2c7a5159544d476a929e54e080b77cd359a0f65f9b58a732ad1956b4d9bb72ddfe1b5da7ca96e959ba35ddf2bbd2af35939a680bed82ea56be60a91474e651da59b75f380b39b5ff84bd72a538d76d7b3f2377da47469dbf3016ff34b049a14ac66b7353c4a9ffaf046b94f016de8c1177db1d6b2d7b6bc8c7aeb9bd65253f4f71c13eb1df236fe45db4b36aa6b38a2f30decd087a93d19a3a0c476cd19b95009ad9ae645aed7cdd5129f8e3ac5cd78d706d9a576063a531545cde89caf21ce5cd0f4833cab65deed6bb2bdad9fb0a581aa5a5e705df04e451f8d3a764719a75f58b62c649af3ae3e83b0aa1fc77b7032dfb669a0ebc9dbdfcc296b3346bac60ef36b2dc321ee32cd298b72bbe860c95ef22717609cb39a690e3aba3dbbddfe667d63aef8f)
(pk 8 26 0x1775da4e8cfe6f6d0b21d1c5dba9a6e26d8ae176743b2b71c5c6ddd5cc9a6ebe93d308b830f54c77f6036571ef0bf90bb8eef860bb2ba3e660b4f29e5b8eb9b2dc57ed84ad573e0b6ed45111734d9eebd8f0aaa2f3f1ca70323d631e5da95c394e2d70c279778f70e539bd2b8cbca8831cd31348b5480cd7db9bd7bd0126dcf2b711cb34c2911ee2c79b6063dc11695f3ae86058a2a4d7731f9e6786be935d8bb54b2974d15f7bd4080957835f1e3be0bc80be64f31d9c71160cba95a3b408b5c5bb6dd35158277412f3a780c6bb054f304a794e959dea16d66d9ed0c8de5a6e65a7a3b2dc6bac639eddac864602da635da7a3b176065bf6ca96dda6aacd)))))
(br 84
(br 220
(pk 9 34 0x6c0588794ba6db541560aa5c4a715c7bdfcce72b34ca69cddce75506f9939cf09cfb4e3a313476ef96e5a074b25b1629d18dda25ace951b12f04872dfae2375eabacbd712ca559fa4a5b94de3b6e35ca74acc3b8745305c74c75129c5d9be0aa56471bd21354f01eb0782b42dde02cdb21d553b8daeb9dfcddf3a19c896abcc8cffd66bef80e3b609b6554dac79bd057db0b5ccda2d71ac6f8a30eba83b67e2d7399b44d258bab78f8f01b4f36436e913f194b4de83b149b7259b596a43690e6c9a6b292eb7a1b45d8121b63b1cf1edb0bbf7a75c28af80b0b5b21365e09c7e64e6256d92eb28b5caf15fdb94c29135a797ac4aa7e810168ecdb0553c362ec1516aa1a6bbdf34bb895232f4d3c1750123bfbd408de0d36df1d8f3b80917682427fa4ebdf2e8da53d6e3b9ccdaca504a3b0160ac136d8f77da7b6cd)
(pk 9 31 0x732299a68240ddb36d82cfc87071f294f23c6516eab794d0768a5a16f1cde8ed821b7bcf6680af39ae0f1b2cbcc65e3c3c79cc6d958b4af9f37d5160b8eda929ce95aa73ed1ce1f1c0f1e5d476071377cb52c8dac02ad2ea1b5e3c8ade8f45aeee399418bb16c0b29329bdef51d80977d9a3a391c9352bcfdb92ce6ef551dfcdacbe14f5ff95532bb6cd18fedbbacbcc01fdf8fe6d65f19a8c74779638fcf4f2aa6b9ce05fe3bf99dceb86f3eb21cc24cb495b993b9d2335cb3597c3a159cf1e66e0895c123cfa912b3aca5359d4a5a962ec75ffc1e8c94d4a818b7cfac872319fff99cdb673c7877be1d0ac96e64c67d6ff1dfccf3ed9cf3c9c65233a0a9c762ce3f5c3bfe771b234aeb76d8f35f308e5ea55b73aeb6324394c5aeca51d829ad4acdd4575ea2db89f1ddd2dd528ca55cc919bc5a0480b3af5515f16b6eee34d55177db66837cc6bb4f0165b9b766e7e9))
(pk 9 32 0x6f8ecd44f2bc82817b1390e0be773c7bc8af809e25b42a85d6bda7ba64794b4aa50044d7328134d21c2b7f86ebafaca6539a6e65a4d64dfecf2347602c2df1e4392eaacd1d2ec08f16c27b5f29c57c82f66c977cc9ffa7b3cee69fe52b7348950ab064d3466e3cb1b6c668ec331ea79c706bebc1557be6b35b350c8ce66691974b416e895ccb3da6aaff3348f5e09040582b36d8fed90c4b26b59ed6bb45a970ddcebd55523a46578d95236568e9acd3c7b0b88b728786cb5ac745ca6ed4323654b36c87b78c7879dcde1de9345cbb9f8ef020bf331ecd1bd4603878af8b452e389b07490c3a5ca6315e66d99a6c439745466b98ea3a94968fc813d7d735e744b2b4a1919c90e3a4eff0e627ec15794f315e69b67774ca60665639479fb73d9c77348b39cace4af0ad2aca7aaaed91c4c3f0a5820f34c8cb74aa5969745d9b613d6ff2f8959b775d5521cbd2fcc261327d6c784a8df640eed8de813b91e32cd7f83)))))))))))))))),
(br 136
(br 119
(pk 6 21 0x213fd9ed31e940746d57511c2c465f4ac213fda9a481dfe47214492a8bb1aea547d9164da805daef22c4c6c5e1a95)
(br 179
(br 131
(pk 6 29 0xd89e4d114eb22f4ffd165bedb45d9b6e25375e889476ed23d43b1b52b555dd7b87ddb74c8b37457)
(br 137
(pk 6 22 0x7d5525e55761d826c89dbb71cd9afb6eef87fae369d7ee955fa7762253919d7062f86de4f3520a84f7ab)
(br 127
(pk 6 27 0xd7d0b77d0efae1b2e3f5c3f76eaa2abdb4f7c442fdc9938c3f71cb2f19165e84a775de0737435edbbdc8b71d8253ef37c2da71b89ba8adb6bb65928081ce505b56554aea2a75c8f0c7cd4452b75)
(pk 9 36 0x3d0c6227af5c3e0863e69b7afb1f7e7f0795ec4a5af13382d1118fbe06359d7d116e9df82406e1d0b43bf73dc1e7f18de6aa375df07866bf3a637e4b41d5569dbe54fbbacf2112952f5c5756d7104aaaaa16dd424af044e303afddf2db6e6d9fd2b74f29573c9df70e85e09df0d7aaa35ff382d8fcae2f71b287ae6ade418dd457d7bc6cf7ffb2aa5f38736898f945f2c84efe0f1bd5b45778dee8890b55c5c90ec8f38bbff544a71c6aa53837c55284aa8384a485e319977db755cdd43b494ada5f5548701631d10665f77d577967a94aaa493195ae425d78d1172512cb3da7546ae8b3e1651554dde6947e9c703b6d18efbc83038db9aabb4f60b5541e7f6790887f74fbba252a515c6d17db688f29ab6baf29dc7a877fae3b26c630fb565374cc1dbebe796e9d7c794f0bfdc3d72477db774f73afeeaa2ab13d31ddeedbbe6e854efbcbdc146329ed5bba6e9380a94b6f1fcbdc3de1d6c71da5e7aef77b42dab375b701f1e0ced9baf7396dd8f52942cdb13b8f292a8e3b54dd6edc3a63bdbdf28f3afedd3e65ee9debd2174a65ed92ab56252ff679c6efaaeaac5655412a229281b6e77df9ba4aa6daae532f50ba2a392f8ae3690a8ab694e8b))))
(br 169
(pk 8 32 0x1827b5322b0ad3f5f412423317f29162ec5eabb1e35cd97746d0c660ebee270e87663f627e4319afa9b0e5784ca7a40f98c2b389e8f7bb9229cf86d74e18fca13290a13ceeb073c6dabd7689a9c1f134738afc7e6099f949d680e268ed4a2f8bb19aaf5577dcd03deec04f67ed3dc3f9ca876332678e92aa83d11717746dce1e415554491d0ee56ff492c90b894fc71b4d80fcfde7f87c5e557382b734846d7bd62dfa7d6763c5f2eaaacaeff709beb0b2a56aabf830728fafd0eca795b1e6c8cddd1b53ee6aae92f77d1ae438323)
(pk 8 47 0xb52b266e916094a6e2efaaed7dd5d7a1610edc665c3932c048b95bc6a9179648e067ff688a3b1aed58ccb63d74dd90397aefbba85b9aebc4f2b5bbdf4153297c6ce435fbf29f493f965a43f78c1eec9ba3d03e709938cfac4ddd71d2baa9dd6ac6d04a959cb3b8ea70da26071b6beebcd929d2b76bdbc60f2e916c78beaabbddf42ddd393579d97dc138338e5f1ebfcb629fddd32f43eed60a56ebc8b7115c68720ab3c05b2a0960b30e0951dbaf18f1ef2aab6eefb596c8e0afa6d97ae3bba859fe5d05109b510f43deef19f4432545782c592103cdaf478cda99ffab79301289baa9dd71f48c60b5c1af4cb928b5fd614f1ed583a9c72d7cd752a3))))
(br 130
(pk 8 28 0x3a9d256343b45d30efbc221db4c28e37b438de53bbc9db91382ab3436a968bb389beb2881db84cbe5af3750ec8b1718c5734d3b03b9a38e0f5f0bcd86ee3790bc0af3fe362bb01735245f255af82ae69a6025fe2b8beeda8a1d9163e38ce818bf5c361a5381a9e29d2a6db38dd5c0784538a7c13ae5c77d8db0db89e1c025f4bc89533494c4ec3829159d673ebb327189dc7036bf2aea36c759ac7435459c86b52e5af10e33a1bee436b370ecccaa12c29deb0d06fb87e3749432fef807d64edb582c576a8bdfe0a81d8bbee3b9a459a6c2594ac7181cd94ad6f3bb4819fd24dd77965e50ec6b63afbbe742f72e2ce262eca6b1a3117dd76091daa0ae681b8ec2a54ed66e2699ca5626cbedef0b)
(br 127
(br 113
(pk 1 0 0x59)
(br 137
(pk 8 33 0x75d80a855587bc9f9160250ec9936caa9d7724575a72171af0cc84a529ab803a4ca8af55ada5b6edc70db6e3b62ba278d727d25c75521d02319d0163e54536dbc8b7df38eefd5c950fa4ade095c3b9a8d7b7687ae0afb71824e5b6ecaadd7d6dd5884db8d7f05a1199eb81afebdbb0bfae6363d2a53de32658202c665d7d5dd15618c454f3b68ae75f8e21e68151656ba012af15a22858cddf13eeb283ee39b6532f4ad74abfdab29e0777db2063928addb04af1b4f6ac05b1e0add77942ddd36ab9b456d71c0a85bb62f1be08f4fe5360b59bc75509eae13b6436b6eb64aaabe4aba48f8d589497aed8092abcd77c129b231b8fb740bc955ab9b65b775d7a2c40a487e5569cebb12bda5d0facc4e6c47812f35c9f9b7dd969f5f376a687d9d44e1f09cd828ebda37b74026cb8805f7c777f15d120fad81ef1795b6db1)
(pk 9 37 0xf186ff8d64f1d291994025789c6d6ab3956d2f5c6554ae1dee6ca56e6b6d60a25daee8ae0b7e32e42e1deeb7bb500b05662526cb9a8977bba108c195f23694d135ded59fd5524b6fc6ed829e3333c75710d98bb7b92af776b05bba42c17785a565d13fb4ec777c64dd43eebbba4e53134994128765929ed7c2918c665d5fb5475e48b4feefcb85bdecda2b22dd904a956a87e85afafcbbde958dc5e177f1b775cbbb8e7be070e99792efe2257dedd0d7c9c4a5cd44a8a81db6a01375d34eddd71d2bdba2b767c877b01eba8a87e2f44ade889ba9db5477924381cb2847c2def67b55688f5c8778d0f685c8914c2a14ec99764b302ea09adbfb5b3ae416e38296b9a4cd4ef49476eea0943b764db76c3e1f8daefb8eea9560b039fed4776d4718da02583df63ceee39322e458dc1e9f0fbdd55212de531)))
(br 124
(pk 9 43 0x7139a513bb65c6615eae477b233b646e1d1272edebaaa0be3c8e1675ce64a1348d0b778afcd118bb9aaabaa5684e8233bd7694ad84e5ab15acc0c508c5c60ac665d5552b265feeff6c78d744acdaf82aea73d76117458bc0e33746bf16090eaabffae5973515ad392ab5f037756676541dcc57eaabffaeeccad391c6bbb49540dafbbad594c1575599d3610b49d5a760bba9d8d73107b0ba6724695b545dd5ef2be94e862669968efb0b8a8acaa1dac957d116029d9322f23bb28929a5a8ad76304a1df58d82c7afd158dfd44bb2b376d14c75a7538f5db06feb74d93ecadb688f7754a4594459fa4cbba0a5110545723c82c62277a02eccb4c566eb014ad4a557892a8b2fdf6d3a18d3f46ba94b156eeb5595da1dab6a2b7691ddb1e9162b964db4c62167ea9ddac2b322d4dd7ba63485afdd4b465959338f10e6642da6d596cf60c36ce876ae95a55ecaba9c6cb8b5096f63e30ed9d0564c977ae2e332383d66ca8626a57d2d34e7c06dc695e2ada6992ab040daf9b253a046673d742dd5aa0f4e9710e507acd0c4df4b4dab5)
(br 121
(pk 7 28 0x78d18291c18d19a92a916893b6697b921160586d74de3aa8c7b762ac36b64ad73ba063182ae9bbf158ebb8f12458c6efe0927c7eda5d30541569c1e3ca2eab570c655f497c7961c636affc0717fafd6015e1d6dc9e335c6efacaea35bc8bd21353584a21aa9acf46d35c975c1aae53d9e718d346f6b40b0d2b)
(br 115
(pk 8 44 0x16cbad4c4a54ec8b34fd86bfe4234cd9ec57078cd6a7b2fc13a4942e4e3187de4a75541d2f127ec2424586d9d70e3194e4594d7636da6e90eba75d98b052a2bb4f1b1bbaeb54ac22a556d577c187532ab94ee9916f65d0ed4a5a7a765e98b052a42355a8dc5e23db6b874adaaef82549585d734f5f02706d20f4f9c613b0ef25d7f970e88a9096b3b3bb870f98b04abeebba6db447bd8dc8b6ab5f04b12b378c15276f6b37115c4e1f315aad19ec119b6b96354a3b652e64a7957c3e06a2d594eabda94d34d5551569e35c5f63d023d7f9ba5a5b2121ddf2d4bceff8d183a5ddf71054d3494129644797ae987d8262c22f7b78d6a374ad66ebf78066384a6578d86cbbc6377b85b9a47650d)
(pk 9 42 0x1f15dc508bc4aac4437e8b11e33235988c2f29e85457e3359b4c698e342610c5c6d28ad1233eb8db761567e44642eb8c67189dc45759e13ca53d4e8f7111f5f82a02d661d366cf5db717cc44a4e33740abd237115dd6096becf17555daef775f50b29c1b14e63445eab974b60f75495ffd17dda876ee9bab4e416ebc5717fc4b916341c7d718d144f29e0559ab698b7636ebb4c5db8b5f3a46ed2afb3d55775f4572f50b216dca7530aedbf4d0c6981d2fb1e37016c27a25ed1607cef50ec563334d55ebb5f365d96addd42dd3231c6c7a4a858c604fb5c82c0eb4fec02d1118d8717a48283c843f69c129957e25a76c8f645e089afa61ceba6461faf3ae0e0175714dec283e878e63d5508b27516ec0e420a2f496918f045c531fa76fbd337660a9854298c3d1bf304296c84532720b79491781da61c727549b5ca7b2a98754b55b8a2cb6cfd8f6efd87e698c65f9707a482edc29b7e17e095585f85bb2117ec98f38c5f159dd0f9c66c8c65f3011b20595ae5ea1661072d3852170e8d4e1bac6bfe067f21ddf))))))),
(br 136
(br 124
(pk 5 13 0x1b82d2a1a26d58dd6af2cb1ca08e50e4acad8435da61b369d79f)
(pk 9 45 0x676506d497d1a1772f1826fac38b51239ca4844271fa59bd0669a71c55c1b397775152d84dbeb7978d327f3ab3d3f0296b4b139577f056978c1b0e78c359c6d2652f043603e6d69647679f33b8c8238e35cca69598778cfe6997ae691d4485cb397f8ef83ca248312e48d239c94c85e3fa229aee3869b40b25c6d5c1a665ab791b4a61ef37341382520f372893652dac1b2b0f41eb94cb8e3363f28e7abff21361bafa352c97ac372b3ef33cff94c2ee5c63b65f6e55c0591daf9876dd0b217c760a258f3652c07d6f2f1828dae6a22eea579e54657243a226e94d8b0538dda9f29ce3ade355c6d775094ed8484570d1334cc617452d90460f50a7f49444df1bb2f9ca3da69b0bc7ec136edaf8d86e88a759164df0fc0dcdefb2cb165e5c777d45504a3b62c5d945773216c853cbfa698602662ec6b9b26eb98c69dbc9b7d720cdc8c68b098d5bd15b7466beefb6d768ae92c79ba594acb71d4551dadee23680b2f4d82a88b9aef62c8585f45c4dd37312e55dac269e54494e825b729a2a5614fcdfed647256844d2fa8925d3ef1b05e4efcb18f391807966bc7829fda5571b5e36dd2b061b50fd7))
(br 124
(pk 8 46 0xe61b4ef9cf566c19445946bbdb76ebe77698beb8a890e2653919c96b5566962f116e6bb744c54894b1cc72d782a17c4f263cab6d0bf49df70f158bb0bf1ea556d134a3d92e967562f98705616d374bd29c6baae9586ecb1a70455b412bb2957689cbd1bdcc94557fe83e0e7d71b3baf74cfb8b257ccfab4a24cab9a68cfae6bbe4391b9b11a734cb2c4d374bd4954a4acbde20a9d52d0b7697a57209c7bccaf68ec15529b39ead44a76a86acce8752debbe8dac5a1c4d948cd352818bec25d42b5)
(br 118
(pk 8 34 0xe6e7e74a399bef6a822b322c4c5e0729d2c5ce6608c3f743746cc4ec1719507f9a2ba32d86eae730afa392739285f31eb346925d456a5202d5785b54e72b174b28a5fd67119782a1b28fd674b17eac6843cd4c2af9f9e2ce7d739eddece6d318d8438e3fd5dd492328b040c5e95aaef2ddba97a9282a07452c8d17119bb2303f5e583e1a53ea82715f216511e094156ab08fa561a6304fa9a68a922e0646d553256750ae2db76ac31b57ed9f58e6733ad8f671f67e0658cde96d19135b753f3bd37)
(br 122
(pk 4 9 0x1d439c4c6e5d265df71dab)
(br 112
(pk 7 25 0xc39cd3a46ed8be472bd69e54d30315ddd36e9a1b1c8ea572ae22bb2bbaa526982b4fc9539a514ee68ee74ba8710e1f36827238ae5d2d9d39cf0a53def2f7c964cffae38e31d1407b79cf65f98ab937567d62f)
(br 178
(pk 8 35 0x2f62ad796a82ac594e35c6d6addf35fb612669b3c345cd7f4d72c31830bfd31d78c8dd78da549937ceb9691b3d2b7d750d72750d3877d2394db77573412e2c5e804577b37c9975ef18da548f8e0b62eb678ba59251ae98bdd79326fb04752a376f01af38c158b7348b038dca7a22d5eb1d7d66cd7edb774d124538e85b9a7d5a2fd74ac53ef82ba9c97536fab4aa58df8c2e55659734bd6ab365dd1a3b9c36db810f3b6be7aeebb44e9f0397ea6cb566e91cb20be349904a6cb0b482f8d8a9f38c3e533974dd791dedd76dfeb9a0688f4ffde385c28e51617e22b81bc73738ee3de0d85b5b3c69957350b3643e9594f3f3)
(br 184
(pk 9 39 0x1afa969360b49185a4ed5e363d2a3ae64cf23274ee13f19fc8777dd5c86e051b96f8c7739885be3235ab3cfe173ad66778c2853d6cf6978c8c6e7a43989347f188e97189763fe3c2e6f6ac768ecad161cbfc2ceee3bbcd58ee78479e623a3e0a0fea78bcc7445cd1b87c6f05ced7cc71173a98e1f21dda37057d71c8ceed639bac0c38ed568c66b369cb391bc93271d7f1bb604568b4748c5dc85903f5276e59f98ce07cdac5be3e643ab5271ac8eebb877d79448bee32b03b9918188dc96ab49f172dce4d9f240bda82aeea562e0aa4afae32398784b55e582698da3718c3e9f262f96363cee3d0378c6f779fddf42dc4b54613ca173a2564f8e6ac36c58f2f49942d956a8c9bea5238e96ae43bc5f4b237734ebc73bf312b5a36be919fd85e334c6e2eca951b1d63f581a742c6ff1a7d8febb552b0389ddf1b4fe2ed6e63a78c74db28e6577d651d6278cdf3c5)
(pk 8 31 0x98acc95c636adc4b6d55282a45bba85a560762ddf1a3a3709a576a28da8be36be9b2f1f1c4025f3f82a0574bbaeb8b4da9539bdf3acfbc658df5c46d0b1b8bb1facebb561f65513bb6c78daef9e3318d7f4eb0d311dce077ae955a94f198378e1b5af4acd66d075af3fb2af99d64ebf8c672e96dd19cba2d44a721c4d76c5f718f7adc52cd60daf8be38c6919d4b6d4edad7be35e0b3a245eefa286ead9e4b6791f934cedf8c98eb9ac8dab96f6fa61ca76789af1bb6438bee32ecc7cb462fbda7cee073f89b3dde95b9a5ea16ea698daef90ece5aad11f8dab1d170d7d73240dad5a7feba80e98e3d9e81c14d965257d71c5d88f1d2e0685b8b5b3b3e4f3)))))))),
(br 138
(pk 9 40 0x28b875a5295c22ac7fb9efaac0ebf22cdf1b964dd602e9b55d7baa2236b9afacaefa163a861def456dc6a11f11ab95990b58987d135fd5c048ccaa4d917635c872c7823186091e21cdabfab8b1f5e0cb8c91ba7c7f0f3056d66271bc3717951e913db03c899f1e8da49ed1d1b392d0de6e49438d6269f55ce3775ab21e289fb6135bdb85c47efa55b636db713f23c97351da951735254af379b761d8f734d3cc69f0c66d3bad3cd70bb37e3205cd6ae95016c7b9aed18d3e92290d514b191c2a8c6e69b73692a291d2d171ba9316821384e6a7a13f2366fc6cd9a117a36c30b25d0ddcd5fbe7092b16367da5db86d8a498118ddb2168443de424d739b706b9d0864cfe442827d19c6374db2edb8a126457045b6a3b77d8f3786df3a157818fb4a3e18efc8afe5b36cdd3b94e0734c2886451eeddafe72c6094fa571b3883cd91dea431d15db73690e1d90c2b205dcdba2cc4b48c5c4362d0ec8b18f3a103b5acc317a78854f609b2d58d7858cc4ec7a94963016318da7de4febf445af8aeabbe8da6a430798f7c872d9b6539baca2f9a7c7)
(br 136
(br 127
(pk 6 15 0x36e8facee810fa5833962cb2f96df046ae5b2fb99629af16166583f8e7b8dceccaa6865a4edaf8cc97)
(br 110
(pk 5 18 0x1ab17652827b653ddd71d1484827f55cc3bc9c62131bdcdf)
(pk 9 40 0x49d62ba763768aeae9f3f88af598cc1858ffda6b2bb8fe43feb2f81fd6f2eea164c8ae71ae86b8c68455f58beec8ae3190853564d4a6e965ee1fdbd7657e4c8bcaf032220005bddda2f5f3b2dd3cf7cec9b3242213c4c99fb80dc717908a4210a60f953f29e7fd9e5e91cb15771e0bbe2f9644cbd376592e7c965709f6b9a85a765367818bd8485afbddd7be8bb99b58b6dcd3457519faca3fef2aba2b6a8daada6ea169d9a676a29fdc58414ba3187d7effe66be691d94d6a5260bdd8c6c5b9a5e9b2476134d94ba8d7b87266b2f4f9e46c9558f375dd1b5da85a4acf7f90932951320cdb78e24b951d3e2f1fefcbd04aa289492ab15e58e3f79582fcd04ab8d8c61f60bc932cf17bddaadcd2991ddd4c75f89bb8d55ff303b05e4df62dab065dadd9b2774ad252ca25dd177f9a6cf614b13868ec871577b95c47a8bcb0495525528c6edb56958da7690c8f735d79c7c55b5f0abcaf8b5658d461d8db0dbab15dc76be6f10bdc12b6415e57dd38905a9836f1dd857438f2842be877257450cbd18dc743b0fb559e47987365af969c67c5eedd6986d15c986d7bb1edb5577129a55aafb1224a054ecebf0531f5f95ba60ff1d84d94ab16ddaa485e729965ad)))
(br 129
(pk 0 0 0x0)
(br 137
(br 127
(pk 8 37 0x263ebec4668245d825265d7b058d70c72a75db3f42580987775c76ad0b608dc5b9626b36d957c3e60d5c7f2989a16c7975827755f6e11d80a276eb31ba1623934b4092b570f44fc9386d98d0ec2da82482c128ae4cab6baf3f9c6eae682b602edb6ec5c443129b762eddb6dd12ef1ae02c87c14fafd2a92c7aae3742d118a36c975771d0b59965158b6dd1609bb72cc4da238ea2aae2b8e337a22d7dcd2d3bf8dc143c4b76cab16db98a1)
(br 179
(pk 6 30 0xe3f21f36d15baf377d99611f71c295a71b03819afa096f582dde2c65f17bf9c51207496c91101c7edf220ef235b5c3ade3317a7d7eebc128af57776594dd52b678da0f17214096c8b)
(br 99
(pk 7 30 0xaccf9088ebbc05afb760f81217e1db8e2f91008c8d6d859228acf460a8c8d5c91e20717960efc8d6d46bd4a584b247ebc57e9bba928aeadb9097ac59ba0639121cae6daaec7a322f2645f774e96c8b)
(pk 9 35 0xdaac47f5e0a4c133f83e9a48b68e60c946d1fdcdd53fe24d5f683c0a2fb9ac1ab9b7e1cff49377745e67a10bf222e632b01c0701722016d5ff9c3bf871aaf2248d12122c4d632ccbe02bcbb291a27f04a2a9d92c67f5f81d8f59bbe2b694f82524ffa72462b038a761a3048808917f63f57d97682b6f65afc8aaf83d784c0b3fea4b7e4c1b4e2255b4c3e081bb6bf3b41d5763d66ef813c0374e4ebf63c8759b7a134588ae45d9130164584a6304d223b922ff892ab5991ddee2ed5f82b648915402f6dc1247d01245fd8092369c48e0e0b1824d1637928a738e53bb68ad6692ab98d522454e0596c9142ee91618fff760aafcbbee3acc0cee0a268f4b1a8e0863ddb0a4a64f2266f12286de499f249b45397922c45d6b2c4ae4471aaec2b52645f199172cc1216be8765e98b07d02319c68a592bcaad2576445a13d1921c153baad382f54e07c1d507f6d0876a6335392b45bcade5ee10c3e097bd78d706360a9c45d175447560293a894f09e1da222fbaf70e574bff28978e37f7746d079d))))
(br 133
(br 126
(pk 6 20 0x1deed8da319a62ee488bfc7282fae22f2b1173cd4c703ad3a24a6ef65777546e5d1cdabb28acdd2162d44a7)
(br 132
(pk 8 30 0x16dc9c6c11cedd6f613fbb43a4edbb62d2ae52b3636d16ee8e4b8066aeef9c66cb90bcac8eeeb05da1f34efc6a87c727628d737c5f52bb5dd55c5e0423e2cdbcace34a88f61511d7743eed3fb06a415d9a6957b74f8d72765f6ec159fce372065b77582666be4a8e4beddd9317db76875a634c5e56493d11122b6ddb72438566e925c66aa3bbac113ae8e729c398d0b44b96ac871e9c6d7d4fd8f1ae1f1766ea7c664b6aba88ebba85b2a5484da1d0a1de384e73f44a9d42d02a9182878e5e8bec7bbe369fd25d7afc665d55d2b6ac636dd4ef2b3)
(pk 9 32 0xff34c6dc78dd0d3e65654495e7721ce35fc3377225b49e3bfcdb1b76d6a0f1bbe825774d338e7428e5ffc387788eff1dfeed3170eeda1673d4315f9b23d6beb4ee3a76d58183ce8b5f72d52295223df17d8b8e2578fd3e8f819943c63da31079d3ef5e7d0bd42fd139387ff9586ab869136d5704ad5f1c8ec2366983ce5d5ee62ff5e8e3a7c951b5febd548f48597a6033e02fbd22abf44bec375254d33629e4a75624776b08d33a84363f93b2f86fa80faf8629db4f3681065111dba9bf769e9be6bebb2b11416fd6a0cd7cdb438dcdb8ba92a22dd993f9daf44ecf49d834587a53a55afa0b01a774a11654af4d94aefc5f2ec6db6ec31dabc97e6daf80dfce9838ddc84ab648bea2ec6656a0717f8e391b65f769441a949db889be5d5ab8e17ce5c71b6e3835292f7be0a1b370be87182dca0b1c88a837728b11ee2ee0323231818d92faaf4a3bd128c952a71efc55ddc8b9150be6e2f41cbf005af5dfb63b887e390597a2feae19db11131eaa70519936e47b8bfcea5d2f84cd16c92b951b86df0e870a7e1dd7a2c17fb6ee3b782ed3887417dd2e609ab8621a2374b90e34f8710fdac2efbe988dc8b39b3)))
(br 122
(pk 0 0 0x0)
(br 135
(pk 8 39 0x1cd1080add6adb729e43c725545baf1eb168ac574b1b5441e777790eee836e517dde5564c81ba5fcb2f1e2bad4a6a57358bf73f8d5df3948aae9594e5eba8e687d094e0f31c176a3b2f053aa9911d585f94eac9f8d35d57a7fe7e71c5b40752da42ed6dc165671c4e8251dd29c72f9c3830295ddb3fcdd43b496ac6355c995fad4128bec32c7a9f43779fcee43bbe4acc45ea50385f574362c37857e364bb3ffa621d4e4491c79fe962bb936e6dd7a17d329521c6d5a8bd2b4b6523b046371cd471e47bad371)
(pk 9 50 0xdb97aeea162e2baae95915aae3736cbd15ddd62d126ca8a5931952a31a58ddc69584d62ddf2d78f5cc9be77a330571e2b15c2f4b1b794994337c660b13cca5d9942b1c722d7e954b63c6e2bb8c9c5c4cc14ac87198dc150fb622d15b2bab156956a8da94b8825444637f3974d5a74954a51d94c8d7c52b5c8b235fdf6a8db882955a0954a542530b7504ac5cadd3257de2b96c8ebf1317db8dba2c3132165c26db15c8b2b920574aba6e1dc5aa6f8e62adf69c0c804e2e7636dda58dcb91ddd1371eae6521b29c7d524b69e2bbccb2b4a9265ba8b8c049cd84e36ddb6e2f4948986459128a50148acabaf68556a53bbb6c4bbd0ca69589b5f112e50a3bad92984d9624aba1d6f0a482c7aea36958568738be6a539a6cf7d734ee625a0d35a4c6134d9e4c871ba23576a8be0722de53ebf71051ab1e31bbe627f71c5eef238da581fe4415f7cc46e9f718bb365dd62d7e3521d02e396cdb22d14159e5363cb46309828c637b7ca6585be8da654fa28d90ee68c71632c44e329b5582d8f052bc6abf0569f32afc996a94c158f54a12e6a16ed40aae6d179891631a58df7ccbe7390b724898b725ed5fe65670f)))))))),
(br 136
(br 116
(pk 6 18 0x3d8687ec5a892e18cc825209dcf6862547ddc14e5b202cd78f34c573da98f6df29e1a2ea2590ff88f5db)
(br 138
(pk 0 0 0x0)
(br 98
(pk 6 19 0x4acb15c8e36efb5fb62c3684a775730d3d8335b8da59ce43b3cd4ea534cb5da89775ed2c4e184bd72a3d0f)
(br 82
(pk 7 21 0x13733075a5b39683545ace6e59cfa5ccfb702ec3f3c525e7917043e6b5b2ae4059689a76718b5cd8e2be2ed94a76374ca60f477a42e6ad6fb92a369583d83cc8345c07cc4d9cbad65a57b6e6f358998c6ef9b396c3)
(br 90
(pk 6 27 0x2afcc99e65f62c6308abac36ab88ae95b56698d736c1435dd2d7ba585f4321f32e2d07c29339968bc767b8790dee0a1f7358f18c574addd76e722eb)
(pk 9 30 0xce2e615ab435acd30fd24febf77cd67a0adb5c4cc76824e3449efabc109b15c40c3bf3050d5fbea4a5d2f86af04867a4d652dae2f81a25c4bbb773233fb21ad3976b0be8299d849ad585d87cce626e9e7dd64b0c7acd3396ed47be8ef1e06cb211734c04899f61e86bc3012a2aed829f63ef3063a6f32f9ac7cf68643397b8c82bc5437a366b8baf41ad6b1bb80c957b0a96c384cfb432186830fcdf028fe7ef7073865f670d1c95d3b2d776b713772ddf67e02d8f7bb8c267df4e33f068321f6ddd004293f87e154df5fb6b80dedf5ef193dddf65538dd8ec54c39fc3f0aa6fafddb0245e935b5e0d2f90c870443c76e7b029a6bd318865dcdc4db4b6b7b96eaeae1af1f191ef14996d79c6f7aefb5f05672dd9b631b56579fd02452fa59342f57477d4433977dab2ae34f64c9945269f56b5a25c40d4c966b2d4764d43cf0d71712fde3dd4a6d58e66bb39a65adaf0c2273d5d444d4b712afab824e61a5f21b3b590b564656c519e181263c2d7dab957c217cb5d13c5d8d7763a9fbab56eda64059b67185f5dd3d1d98f33fbef8f71943579cd9cb5c89992cf378e66dacd3450f))))))
(br 124
(pk 7 25 0x2ff386a247734a777a54153107baa58c4e687e719f983c4c5e169db54e7c4d339d9b05df31e5e85e16d3c5da2b22cfe96e68db55df2bd2ab32381cd7738e3d1169e4736e5a898b8d024162fbe3317c99f623f785fa969d1de859d42b5)
(br 112
(pk 8 26 0x1b71c718b7619cbba9597c69e7e4327094e71bae69b6bf2e91c159d9fb1e35fb63cc3318e3c37bca392e752b9cdb3257c59fcce64315dc7950bde78b12bcc8f33b28ba94b5254b6f85ef35374dd7967ece79f9cf04a7b290f89916edb3f4f1c8ee4d95ec6c0bcc731d80b350d79b3c3ea2aec82955b8a4a9607613673f62e86b375e62e99165a72755719df7da54e56f43298be3be3)
(br 100
(pk 9 41 0xd7132fda94dd054d34adf5e31ab6eefb540e1a3a4707968dd69d8b29b56045a9f0e08bbe14955c5aa344abd4faa74c72e816ae698ddcd4b34ad11ef64c1ef2c176de31d2fa556a360ef8dabb6e02d1d9b2b4e8946bfe91d2a371b48ab04b2072d22d44a75a8ec374c5d9c46ad5437d750552b34c4c5cb435c8d7ec6375ec58bb65253dab76d82ef868be3ae9a546d6af1a18d6dec785cd9056e21d1cf8c5fd9ee5b486d9c6ff6a25eb69eeeba65aed77dde26fad2f2c78b82b18f5613374634ab56858bad6190c45da89b596a1ad5f135b0e457bf196b2c2b9e315fd8da5b8ed58de0a8631ad48f36e262e9578daf4d5f38ea1a094bd0f0558f60b4ad5db31f0ce42f9abd8a7391d51670bf0c87f4b8ea5c75aae2070d778bb2bdcd38c3e535a8d91d0b05eeb58346ad3e6cf)
(br 122
(pk 0 0 0x0)
(br 94
(br 184
(pk 8 28 0xb45f6916aae34d7db16a9ecf238da1afd2af23ab563de30e8b876d5e30d726b0297cbd612c9c38bbd2ab8dc8e6b5a03d58d866618bb2a557ec7bcad5e3e3857f1fb79756acf7c5db1329e0777c7a7f1dfab9b2ed8aee234d36a31a548b38972d72b1ed63a1d0fce437b46404b04a7bc9c6bf17d8f079a6ef9cad4b5845cfe3acf6b218d338e86b5a9c9a6b1d78d8e7e074ad1919bb4eee2c2a2e6ad46c8e43cec170e8586f0df9d899f29a62197f60bdfad5c9ef3cce73f42fb8e6a83671a29eab9887b5f3)
(pk 8 42 0x3306e09856bcb9aed90498d7374be0ab59fd0b23babebbecf78c75945c6d8f4a827f55b4665946b94eed9322b8ebc63563d2ad5cacf185ddf3a5a1ae56a0d623132eb1d78d6b9c18cb97a7723b8e621a31ce05faf6ca85b59ecd4fb9fcc427c6e39b828ad391b769ba5f23a16ca6a2956be8d06f506bfbba0146c37b6ab2ab1ac59dd12ea85b7686adac24aaf65f1ae02cdd3648ee686ab4ea57794aca70798bc6cbc74a80aa894e5f7b2e0dbf087f5ab265d78aeed9b6359fa5662f3df63cef9d6b5a887c717316b0d878effdd581fe4631f61f8d8f651d5ae71bb8ce3a1bd8575a2ed6955ab1e7d13113f50b1a95389763cd2e3ac7fb5ce3505f3a1be91c15cbf1cbd395a869c7698e4d50b775af984d9cdd9f57))
(pk 8 35 0x7b31f0dafafc6322c0e360ab76f2eda545f39c94f34d2acfe063d218d1b83d94b4ce2bb2eb67b0439bae565ace298d793934cf7e367b2a194f26173a5a8e50f98d443e6965ab517f936fac1aced60d1e9cf32d33eb2ab26dbb76e3a54fe95a22c165e8bbc6729d94dde78fe9a635dcc726a065bec6e357c7338d1a8de1938cfac0dce7285ba94dadb717ddd17e61e0b8dcd32df6a272c10aa848d4a61a2f81a194d0d59df43d42e1f339da8bdbecfab88643e75715ce6a551039be55c2b0563cba5ad68eddf062d6db8e029f61a25194c72bdd956d48a916e99f695b68d19968c64cb9aed9b6f1b99745ed64c0264e2fab04aed8d727e849758f18dce1ba6ebc666de7715a8bfa41f22d0b4ed02cf43039c868eb56f1b1))))))),
(br 138
(pk 5 18 0x4bc79d2d23fb908b486aedba2b8eb3056907889d79c43e4ce633913)
(br 136
(pk 8 34 0x70e34b22645b9edd0e6c84fdf445a797ae394c4cba9c630fb048e9f63d7ee6837fd9e422f6b6506b932cb328d68655683af1a5dce545e7f735ad2d9492932d5b0b603365338c3f2ec59fc6336ddf6bec123b1eed61165c734c683499161772e6a7d7ed6ca1396425f0de716c304e7c1e2ecabf61f71e569c716cad6077377c60adcf76b5f60b3296e75a7034ed8091cfe45b9a862f177bfb)
(br 137
(pk 8 36 0x75e6242f6458ae00745b558f365e4be4271b5f456adae221f7fe75f40d158f365af97ac16ad158bb3cc4ebbdbb1b52a4ad5355854c1adaeea162b91c6e43ba6e21b8b44b9a5a38c856a374f9fd9e45bbe075a729bdb16d7daa0a93246547345f2ac27a1d9d76d7dd375ef20ad0202878990fb3040fbbe4ce0b8cb26bfc707c9ce385675fdd3165338c742be0bdba2b4a9b7318b7e52238f946375ed7db7727e92b8721c3ec14aa16220b889a41c9545e7)
(br 131
(pk 8 40 0x316356442bb8c1562db729d25daab83d2dfe5f4c736c6ebf2cb9ac22e9515706e654a719b692b55fe8d788f2c814a747e82fbe9b6a505544478d727c9c29fc5eff4edda594abbd847c2f7e8b9f76e4717a95222fb166c27c40ae5eb39140a1dbb5db7782b55d820751457d4561f6dc5f6992d6603f8e1389b2cc1dd7a8bfc77dc17f8e37529b60997c6e445e957b91dffd30a7fa593efb91c146640eebc5d88c5df38c2884bb72578753fd199054b258c82b669a3b626df1e3be8bccb4f63d82ebce32f8719bab8c4cc2fb6463d25d795f8d7264623fc52cb99476ebc180fba6dcf5db7b83dc48e312cff8d35e8c6169f0b28f66911a4da281ba631bb6ee89d3eebd0b07852ae7f1b02a5f2ebcb762748bb4e31ea7c8ee9bba85baf7107f1c0f612bf3)
(br 135
(pk 7 34 0x1fe06e3b6ec78182515d1689e8a92aba2b2d76c6cff43ed663d1a90eef9fddd768e690e062f9683cafee15c45b191679ff2c53f7a167b8d70571cba17af73129afc6b4a9653ff973fc6aed0fdbb29e43bbe0f1e9fddd01bbbee912d0556696cf512cb0f106b97d7c8aff3fc187bee0a6dbd81cc46dde7bc8f3)
(br 133
(pk 8 35 0x2fc1894b05455df70e6c8995b726ae2ce1f766987c4ab934c0e0f22c0f09854cb3fa59488fac2bf3fe2cb25eba6dda38e67dee0bb9f685ad5dd0bb105768d8aee3a88a52e1c1951409a6494f5f8cd8f057e82b8e55f74ddd76cbd7b22dda38f16de5568d782a81693d5f9d9a27186e486fe964776283494dbabc363d035b114f7c9f48237b5f0330eed8cc4e77a4c96588db5e9142a444ee245f38792bb415bb766491e385f0670fddf65c638b3d9a8e3b48d5226259fb84fad310e853e71cc2c522f6ee82916eff7891630b3da46cc7b421ea72a61616d63c630562b92a835ea7e43bb53b12903f4f36ef5156be18caf743137df01e6d0b0124aae243bb4fefab35157753b6bf76303f49dd0a931f561be1c15570d90f1d256ed115a8d48590a22b39f03e7)
(pk 8 52 0xf7941ce51bb1f11e2ec4d15d8f790566dba6e2bf75e4458b30ee2f2e9a12c54572f5d7b8efe5355d254aed42c87dbbc8e6a3671f560abdd2a377353f9cc59ec269a5be9689ddd131db5ad24594f62dab0355d7e8a9f1bb546ddad7de41543488c69577cc50b039fd8f71ddefa96ca22b6ee68cde522472f43f7751236c142da5c4156adfcb43eaba5957fa659f29916953103e767924ce4cbc9f736a04ed56878efaaf9c1280b5f97aa5492d9b642c05d78aec7a546cd979350d6160f02ff8beed41d99ed390e0717909eb334cc38dc8b7348eeeb3cb7d98b6e277b87ec2fa276f17))))))),
(pk 0 0 0x0),
(br 138
(pk 7 20 0x2b88b4226f6350d7277d945d5a63eed621b325898bacf482794b50d3eb317d585c843eed8d46e9f1bc7f2bacceef2f78f7d234377fb9ee5701d746e9f45492c67190acceef231df84c3dc705)
(br 136
(pk 7 17 0x737246d6e38bce60f81f5bdc5fd42615444224b9457f653a8bdd6e57d29dee2ee6d6d539231c837750b27fbe392fae8e73ee3afc5dd78c6f2ea1f07b045ef7231a165111762c6cbd17a9ce4dd52bd898696c3)
(br 130
(pk 7 24 0x398d25b99d1c7e7bb015b11d363d903457f9ba4545b76ab8dc1ba2fa868c6ff3a332c16ebdaf9bed56db5d94918d577346ea629cb9646d67ac311bf3599ca19d4c567acebab2a0ffd4a73bf36ac75a58f17bdbc9ca19acb9ac29a78e26396b1397df0632f5fd1ae5e5)
(br 137
(pk 6 24 0x713741dc70cc1a48a73180f6e0a9d774db95c076dc5707b77ab0abea744ebd94b12d4e8c04a75645ffe3d23b9a1a951b)
(br 133
(pk 8 36 0x23cf0abe86a845f8552567a9511e69abd79aa24a15355e81c5e97f9fdeb322a2c77df908be62bb18cded66d585b908ab882b8e2b94e3136df57e3516cc5aa4aa06fa848b1ff8eb559f51575f96463529abbe459ba115055cd71d0b0d5082bfd66d51baa72978967d53e0f313a0d508427616f6ddbb2f77d0545729d1c0d9d1aa155d24fe928dc577d7368836ac6b94f26493576080da589047fbf3561544838fee92097dd791754068b1e9f7a9c3fbb8bb6f27b879ee2f8d74481b8b54cc950aa52f453a29b8c6029bafdd4ae116554eebd122fa946338c7a458aeeaf25d07f1c630b7353e47598d)
(pk 8 43 0xf6741cb253b561d95710ed28d88b178528c4581e583c6be768b57fcff03a4a373758f52c90eedcff893bbbd9e43897ff660851874bc5f057fdab18d251ea94eeef70e9f07b167190e37679bb57775df42cfe2eecb76ea86bf018ce8743b31c4ca1f1ea2a1d6e916efb546c187694b765da78250ed8a55fad8826692bd2fd0e5ff7bbe742f4eb0e072e36459fd665f4b055d43ec1314aa4ae1c6ee68bd0c8ce3edc968ae2616831925062b8bb1e8637190ad44bd80e946e415294f97d8b054981c8daa85aae922d23967f778bb294c6d2aea294bb91c8bea253a161f299d353ffebdc1a54e332eab6957fe98fb9efd96daedbaf1e9451817a3f7e27ba2ca3b75982bc9dd140eef1742c6826aba4bab1e355f8bd682a4662fa36954b431db5)))))),
(br 132
(pk 7 36 0xab8d37c8cb40bcd47689e5e987b6456d8b5afbb685a3b60b16531aeb643924349fa2d20b2f50ad46e4cb26ebdb1e0ec52bc8e354ba4aebcabeb492a9d445a4c9517421792ab8539d26565a78dc3bedcd7d5aa186b977cdbdfbd9d054059b2eeb058b2991b8bbc0eefb55cd36e6d15bb2318aec2859efa91508e6b977d5747051cfd2c9baa253b8e9f59f3)
(br 136
(br 108
(pk 6 27 0x76c8b29fcd77cd7512551762b8a58695728929bb5c5de53b0ba8b89a5b870bae7f48b1b4aa591dcd1a0bd35e1a22eda01517750b6169e0ac57365c4a74b7d39136adba6dfdbdd8f)
(pk 9 35 0x357827243be9a6ca82aee87e3d67e926d8550238f964159b73df2c6d5219ce1398a74609e57eb08d11de3daba7e75d62490f2a5d76380b4445db871ae85887fad658d4fcb9afb435a65ed2426a28c4c8def982db07c550fd4fe581ad646fac5baf7c059be774521cefe10d397769b61f8d753f0c88fb606f7d5ed2390d29dd5ed0c4cdb06a1cca5fdc118d397b4330f8f15f35653a1635dddc121615bb66d963065a45c067572de52487330341a4fdc72c392c8c35db15d848709febaf340df77706f1a15b4f6b36de43ef6cb688095e3353f37a1fb4bf8ff1f265dd6ac2bc60e79ca84e4a964ba58327f7346bc6c2305a227f1aeefa772cc5878cd99b8cabeb91cc0829e8cb5b5280b1c9712e8b748ec28c47e495ea39c10f44af3361a460c9dd42efdcd4b3578618a762dd4e7f4288fd9e34214ff7deae3af1a0ba9e1b5b05d57ec7b09ac99b629f9aca65f64342132c78d05044ba92ba6ebd8ab9bf5e37bedc4592f584b7976a3b23a2b9a0713c16a746a577db77b29b99080b62d85fe2e70e6b137bff174bea050252361756992d58ae26f2c10fa58d2ae06c6a945dab69b6c2ebc8c5793f40e0a470fbcb2b0485ed0fc7))
(br 130
(pk 8 54 0x3af34b7b08b4518c12b0a35eea92e650ec05b058b056adadb94ee1f8e23d45009baee965daf6c7c37b8316c2142aa765e8251b29c7ac27a4bba597b6eddbc786eda54990fa8ad5ab7163c5777a5f7dfe37397d12ed7296995cc9877e1f37bb1eff1bbe96b2995cc9a08efa04a7b9a88b166c855199dd52d258cc3b05ab29c05fba1bfcb52ca635826f4b18f52544c3bb66c8d99968594dde427bb5dd054bd47677a2ec9905602d02888cc96d3b6add79b653cdd18983df2082b54a6ed77afc997348988a9c538c685f1d8f0eedc9653c7463e98953bc4626cb4ffe1aea71fe8c708356444d175e8762ba95aa0a6eb0a017b456951b77cfe31b886e2cff0d693fbcbbe36594abab0a2c45bb48ee2361aeaef073d9b92c9b2eb)
(br 124
(pk 8 32 0x39a7cb6fac2cae22ba894e859c96b1eea967323b0b2bb6692b4aa57e5b55d8fc273fac5984ae73439cf8a896a1ba877fa59962634db779afb1e8ac573648b263ca91d0b1b0bb92d43735ed3e1b666a539608db9a472d4aa7dec8b411b2725af69f22f8995ec1c1eff0dd982ad5750d3a3bbcc74e70b4b0a71a9623bd9d273e9cca71a9645675dc3a97cd2161ae7520ecb0d334089829cccbb66cb9a2ba011a96ba7330b9a955715d15b9a352c29d7ae674e68e7327ab09b9d9853cb73447a194dda4123a9474fbcc15e9e6dbf9b696e1c04987056777b6ad2a36ed972f48b716ab9a07617d39430550b1538f138be51c5572eb463cbc7603f53fbbfe321)
(br 133
(pk 9 38 0x8588614cbd62914ae60ba9e914bb218ddf4c5ab0ac3bc40a85bb80b0dbe8eceab61bc976cdb886a7a228b1bbb5528cb8777c77e49b7457b18c1ebb1cabb4dd36c156bdb1ba87a4db916f69f18dc3bb417c8db7f1160949920b76c45d2b87445af8e911729f2198c3ad5af4e3f515eae1d36ee56c3bad916eda958970c3f1e19de90c997bab84b13d1d835e0254fc6334d70e0ac872487ab24f322ec74e5dd1badb9dc8757ed8e664b643adb38eb66dd89769e070e95dc47f85b050e09eaed2ed98a496ce4dbef0750dcd4a9657ae3ff9aa5b1fc9cfa6c92e17750b18f53ec561f0ded5d1d9743e0ab8f24634f83dd323baf22c572f47aed8c5f5aa8a6ea2bff73469c71bb0b70e77a576f63d76c0e02d8243bbe45a894f66391ca31cb17682bbae3a894e3fe55c72e8c671d0e0aa2bd83e14a5462e7786b33570baa16b)
(br 121
(pk 8 32 0x1ac35f1f29d8b1761ebb735cb1dbd66b89752870b4c5f577d0b4518c5d2c9f564b75e3f691c0e45a35e0aa3b264db732f67f17614b62cbb0ea0a5b4bd64c8d71721c6327496535ad0ac39a472d933b77d2d1ae31a4f542ca71762e97949ef4f3df935ffb49ca7d0d57231dffad3d82439f0290fe81c5707cabfd4648b67e4083edd851ae1afd7a638c585298aeebcde7deccfedcc39575bc71698caf079f648b7c9c77d5b27cf4baedbfc68927f270e5196d5d1db49df55d25022ef8e4961ed42ddbbfc5d8415a1a7d57233af30e925a4ffd2ebb6ff1a71cd7b762c5d85570f91b6cc5bff5666b3359ad6a1)
(pk 9 44 0x599d294bb046eeebb58544f7d46d2a119d86fa0ebd93236468bcaef42c22b1f19afdcca55afbb4ef457cc3905dd69e17e6f5766db8c79bab8d7463194515a28aeef734a776405847b9a3ef2aba948c70b5282ac16a8b92bf4686e1a2e6df09641a8de5ecdd036a58f7971e889da9c13a9f6e6eb8a12a52e82964dbe101f29e4b817d9d3d91e9fac29c34e8b9ba5942d8ff85effa14b1ebb643ad5a5df3b9fc1dc79fde552a525eb57b731621d7a88905c2d3e57820bdbe3cc618dba1fced5cc46cba5a55a791c6ee6bc617b5490fe754a31a7cbd3104a23c6d2a96c15a905a221f78c6ee691ca6c25703916f6fad5054b4054b58f5fbeb1661eae8ec826ea29b6e1c8b21db771039fde346ff095f1cb450fd24c39ba1f548f4c582dbafca6c2c5b1e477354a5e9dc8777a16fa2e843b0ddf59bab286b9))))))),
(br 138
(pk 7 22 0x118728dcd262efaf69295c77f63ae6a19fc152311f7df5d44fdc3a1a5ad6951bb7846e5ee814239137b271b9ee1746d642b379138c77e3768c6a31b6efad63a5aea86374f8de42b313bce3c15c767)
(br 137
(pk 8 34 0x5bcd22d57678bddf6117317d42dc382a4291335fe891df6691ad4c417ffbba7f816272bdcd7646cb6aba49e49bbe8768afd9fe84a96ecff27056d7734129dc871345646efaaeb5311b2ddbcffc216355c870162e497049298c3615c7f660b624581d8646594d8b23c1658c82a52e1d4ad5365aad5718cb2cf6083cfe0ae994c6ddf62dc773584b5f53e962f311a4881b494045d9b6db9c6db5d343b77c82dbb1e81d5717a24153748b7b00fdff8ba2b775c59e9f079d67)
(br 127
(pk 0 0 0x0)
(br 135
(pk 8 43 0x6ae167196a6355db630e9970e3ba1c0e1a356a9fc4ccfb4f456ea1f05582efb3d660f31774ab81b041577ce53e199d010561f52c2dd566620f5afb91c5e0ae39c7fc2eb5750791c145ee3f6ab6916911b4a94ce39fe9139362e48a2c918a21bf76ad708c437662cfba317e853ed2ebd4549948baba65319a948e0aefb168ac242d19d5883d67cc7fbab3f63d7eabb4f43b76cdf3bbba9f765da0e369511e7fa97dc1e7f979fddf399a9181fb)
(br 133
(pk 8 37 0x21d094a061b5abb866a566be8dcb85c28372e95070d8cc8e464398ad5f7560d83858cd9d8178e037e397892c685a55ab3118f6c0dafa77df1a4b9c7abb8742c128164477ed8ee0d3b7f1b22366f7c36790c0eccdb75eeeb54573b46cfb0f4194c8bdefa76c29a616312ba7c1eb321337a8ffc4db47693ab3498b8c62dd456bf75e330fb558f71c0c3572bf58b456c7932d7dd7b8e07b7529b7ed01b65e4061e371ebb6e231a1636c6f3c76d8f536e146df74633e2bb9ab31a6ecd40d95316aad394c8e46c5a16c169f7b735660f3359e423575e0ae1)
(br 131
(pk 8 40 0x55ccd360943e3beadd99264b27ba98cdc70256db014458223cc4972a8ec66edcca59e2f6ad821f299c6d9044efc08372a357752c0dee622ffffae287691735da458ae164f42bf3482da46602ddf55d8f54a04b67f495f9b66adef227bcb2d5bd66fa70ec5e4cdc27d337162de9511c5fac615c0b35d1d9cd952080cdb5f2fd5592bdd85b8701afd115bda5ab590ceb680fb363d15a46a1f01671b6eb7b566dd2b07fd84b60a2cfb8dca6e398bca318f36d6f265b773253d828a02d4aab8d4b2f2d58c7feb33653b56d6796b16531b034b1798a442bfbf5e7dea9f00fba3542ddf29b16e1c14fe9f2301bdfe9b62f1b9305763d2aef33522473757e36590647d3)
(pk 9 47 0xabf97bb8718d5b48b0c60fbcca85259721b4a9170b1c9aedb8197e92b040589c82b7bc8c685c321461ca32142d4c9673f4f2fa0fb96dd80bf8e709851cd5bcada764b7d6dd4548e87de1b11bea16a572e6a229d91d85b74503ef90bed3c83c85f4b2ada45854fb341ca36697075e66cd054aa76ef8d80b735f4ee2776cb21c6356d22c0dfec2db98acc84e5b6cf4c737c5e370f2cd77d0ecde90be94f76cb56d0548b37c0d14c53b2991d85afb6e87c70132af07b48c6f282466cd463665b736dc96d4a85bbddac2e69098a7d6647051bb3c5ee3a1e2c464cb8eef4edeec2d577c1e7f4f98acd9e2f71174c736c6e8ac6df52fbaf6432623134c737cb62f36c6e6eb0bda5839b74b353645702746178a920fa9b6e35678bd4ae55b4b2ef23bb50b7353b365850deed5d5222d47daf9558b58ad7e76f2ed7b9045ebf1c9a82b1ee3a59ba3686cf774cd4a90964a6c58db8bc6d02e996d5771dba6f9b64272269515c66fb8d48b6a5acbc267fb59a440626f74976bd90aae910559b8eeeb56d25c2e72150beaad))))))),
(br 134
(pk 6 22 0xfa35fde60603fb61138bb2b5f54767737a89e753aebd59464bba3515771bde71ceaf0ccedf26433733f90784d621f73f1964367136ddcc5e44ce265e459f)
(br 136
(pk 9 38 0x3b65ed6e6fa6809aec039791d092dbbd0b7363df50eca5a7f75079094fc62b57288d4bed98717666534b684975029905caee2a689e4bc10aa7f16a1c2f8ecdb39e3cb781dbc724197fb6f2aee897944dccc635908c6caff739561131f1fed6abb986b6f2aee9fde3bf38b5f36de1d95dd3f83dfe2645a76fac16c05d45dcdadcd3293235d7f2c8163d5707e778fd82f5718d94b5fe2674e1e0c72a825cc8af809673bd78c15aafd49caba5b594ddd61132d07e906c57e71ae6da94b559b2ea6de250b4ecbbc9e65afd45def1b05dd63cb595844dfe31eaca24207a890c937c96a23eb794dda4be25d07d1c97f4977e18f56c2ca0fff86db2262e8adb916070d4606b6e5c4a97ce17d6849fcdf5177afc3ec163c63737f9cf2bba4aad315456dde37750937cfff44dc62646ecb6ac35f45c84a7aae4383)
(br 130
(pk 7 18 0x12c95fa7f8e9acb32c195773257eb8cd7df3f968267a7df2c60c680f5b552c6b82a439c64cfaee3bbbd66fa264bd6e65bec5adbbbe8897a6ebba2b82a458c6c5a166db565ccee63b0cef1b6c2274b751bd651530540e865ace458bb1)
(br 133
(pk 8 27 0x8bea3a86ce2e8fc6c2b96efdf4bf772eef018d6b0c7edd576cbb6a7e0ad8a95ee2066f8cc376edb40eef47677424c3a94df056e2ed9b713cdcd63eca21edded0b0d779becafa71cf8d566297387899c21723b0b058f6929beba8dc0d1b9508e1f9c2bf5db8a26fdb3e8f8750e318ce5eb053b0550bd243c37b1ac9232190f39dfd4b2c10f8d5affcce3fca535ce2bb876254edf5adaf9b0dcfb55444674ceef13b7636e9d821f4f9befb0c1f1abba1)
(br 127
(pk 9 48 0xd30c70e22c3a518d0b713f905bbd7e88a5b28aec7bcfb7569350758a6b0cdd69e2e0f0d4c67d176edc5ed95d500a0b0b89b1e992c86a15b9bdf36eb60a912965a4ba50d038aee27bef3aec38fd98da482ea597d3ae5476f22fc13762686ca59170948a7b42376191e528990485cf8bd2dd48b03b283c5cb26625fb7543e99945efb75531dd65f687d790cdbfb15da5c4ebb172cb765ab3078bc1575c58ed364eec7c34fc33b96363c9956d6beedb760af7cfef2458c62e8040eebcb566c162c5e0f4b75652cb8ba633298aee696f56d51dfed8b52bb5df40255f0544d764b2ead594c1bb7375c50cd85c178d783daaed0fb045988b6ea535742d662f6ab365dd21449579692b9aea216841e812cf7a1ca9950e4ab6c139baadaeca0121717ebaf716beddb540ee9bb66db0524b60a9648b2d734a631b162b88ab5dd712136d353b82542dcd7d3f8d9ef77fda546dd5660f4b1b6425fc647317f9d5b77b6955c99227058d82a955fb1e85b56375989a483f2d3ef18bc80427f61e7571654aa5b48cc6d0b30e4ca4aaeb31bb1ed58bdb76d84d13f265420dedc84b60e77c85953e96b31bbaa2dfe88eb1d)
(pk 8 39 0x1d4b428ce35f92cc64c8cdab29b6d6eddac20a81a1acddd177511bdc57d10e56dc07757d431770e92a5d142c07757745c4e859ddf61d71a8a5a27b4aae922f6ac8f588fbc6bfe7f9b83ddf21cee7f06aae1a86b16ea960addb2e837d0d7c6fd861a86b0dbb28ad75e6886358b038aea7e2ec636dcb1a012d2f46e5b7180d0bfcdb7b3a8b4182ad5d643ef1ee1e51961c2c9843fe70e472dd50d2aa25a6e8ddf4b2dbbc6d61a8ecfe7717b1)))))),
(br 138
(pk 7 18 0x8a5b1b23bdbe8985ce52dd44c87dc266e7b8eaae421a31dfb5cb6518d84db6dc6ad6ea1b2e9f1b90accbaf38f3db5b56863d49217b8d44c5cf6572cf8a5e73d9ed0a1919885)
(br 136
(pk 9 32 0x34ff2ce362db729e461afa26c24d513bbb6722e863dcb612da8b04df0506174e71e3f6786d2d08968176e082b3cba37a120c8bb4d7b15032dff885152dda5b1317409ddfe7f3d0781e72f68606d596d7e1f408ee852d8f108567d5c2b8532d440589be8ba65df4256f67e0c90446fe2fd1d5c8762adb96c3f18c2bb88f59582d58c62687142e0c918792c72d6fea2adb96c4c7c1f0a4e17258c6c1174651860672421387b3deddb61926b12e4a35bca6cf2fffcbd453f8d8ae77613086b907cf43dca392ece1b6b425cc5cfe438528894d048785c6dd107b2edc4c71b0bfc5c1e1a1748f67bd72dc5da272c8aee653055aa6ed1a89ef3c1ec5a281cd79db70d6113356970c4a85067fce7c823e9e6c2a2967bd61ace422e26670f7d06b9839f288aec7a55f40cfe02d8b529040eefa7d0227671761433913f70ddcbf262f54d93dc443f2afa129dbe92f58281c85da2ec2a22686f72f)
(br 137
(pk 7 34 0x45cb44ff9b28adb82520b039d3ea8ad8b6556d2f4b26eb5415238db9a3a952552c97ecf684e3146effce34a31a21b34441a0e88e8bcbaa56abb500ab6a1d8948252f5dd053f8c6abbbe36597346e513196ce3f9881a3b774146eff1794d8bf6ea1fccfcdfbf26e81d9495b328979106fd)
(pk 9 42 0x4172b9cb9ab160a6c87dc5eccfd435370d5ba17074490c6dd5821f7b459648ee689b55dacf4fa220abddbb611161e532a194a9fce2f17b519ed46ad7d0dbb1b4afd3103512319cd45e588c3ce406bc15d38f43e56ba762cea982d963d7e6dfbf0c6ee99fd22ab4e0755c8b07b56d289775da3db155cb692eeba631f77f90f521cf91b092ac2375ab93bf440ad2d5bbaef9fddaea62376123b312aff65e6acc1e9f775848ddad551cf0a79b22cae599a94788549b6ac6f63cbaf20d79fd5723b4bd8dd992556be777746ca118c12caacd84f529754321c4a414577115ee9d25ee0ab56d2d5ff1b78a6ae1d6a609be7e622bdc725749374633a631932b56aa247257456926ef6cb5dd80dee876da929705473df0bd5d45d46ae1c848b039646dcd4a8bd2221678bd2c6a91756ae12385c8e8c4bf7ca0a390f50885198bdd0dd40c6bcce9f58f1bba692dd975aa3579432f4864c36447b1e0958b4ac3ce67a52d94c6321b396312918c128dd938a5eb1e0aa55d3734d943b232c8dc8b038ae6db8a242acc1e7f9b167fe0dd446c4fa46e3110ddfe257fd881b3d67ccb3c2960d9b81a5c88d)))),
(br 126
(pk 0 0 0x0)
(br 138
(pk 7 27 0xae3a1a7b26d62e395afad592c8777c5dc45706d086ccabbfdafa7115d684cc5ad6d86cb48452137f1d0df422bcf8bfb3bfab69ce0d232d7d6ac18cfeded0baf6090ed50d6b7d602c2e6baad4a8da58d5df516ac8c0ddbc78efe7bf1dc5c4c0b1cd46199d23bbc4e719456bd9c5fc0e23c2957d397513f7)
(br 130
(pk 8 28 0x5dcc4ca6c5bbdad2af66bfa3a0afdf365aa194c4d8b1b457dc2513765c6b6be2e5ea22efa5477da1ad4cd9663259f6d7490c8b6775177b2199ed4b5efa54db9615d94930dbbfa78507c352d8295435a1b7dd58fa5a4beff55fb1e860d1486f8ec27522de23993336a99a0cfa15fda1a240defcb1b7effb4b74e14a1cb653c05832024ba13f6d7b29176330c710e17f7093da64d782617bed86f061bc23fbf14961a86d5511775457f2586ff6ea067a199ac345cc3aa4ee6f52a2780b6f4db3721bd92f09adbeca5a58f6addf2f)
(br 134
(pk 7 28 0x19c991b5bbcc390e0ad2a02da7b88bb15d8f18df40bcdecb53e3717a584eef72276f626e48736c3e86ef9dfe6739fed8b4e5afc8b5d5ded62d6b29e5e82a2b9a428dddd7119beb0b99309b389d023781dc42aa3b67e53ddb1ebd8ae269329fef8b7c874d4ef31edc6d8983)
(br 118
(pk 7 22 0x3a472ce515b722d446f03bea1bab389bbd8f11bbc47452511eadaaea0a89be8e826fd2ef228fd9663cdc68346eeebb4abe6e97ad5231d11f7b094a5cb20bcc1d8646c794d8b07bdcbc1da9428d2c0e05515d25e8de2f4511e0aa4ad529b16ceea3a2e02c6379d635)
(br 110
(pk 7 30 0x19dac74b453d2cd6e64e47448d6a799a6dc34c3bbfccdb97ce39e76b4bc106b5b07e82ecd397323b07b67302e776bee2cb4d8272ba179254cd6b76968efb962bbbeca5a7a76ef4517212762e42c5bbe8ae4fe1487db713135e4df2e828696b05ac75cd184765ddeef9871305583db1ccb21066b2f1444c681c8b730ef78fa8d9a2ff7)
(br 102
(pk 7 26 0x3482cbbd9ce18d486d7a4d72cb46e3562d1dba68ddc4574b177577dd7969b6d3dc6c17b736b26467b33b07989918352503bb48da53ed562ea911e3330cce4326c26a37db8eee7430d49a551d8ba7c8718cc1d63a84677d752c62fcc34cfa4b48c876ad2dac6aefe3c5e4b764d25d45848df4845ecd)
(br 136
(br 180
(pk 5 11 0xe7991968e70b39b615fd9acbc72f647c48a8476487d944e51cb)
(br 80
(pk 3 4 0x77dd45e423d)
(br 192
(pk 5 14 0xd2e5cc2e3446958669c20d6dbd85f3bc90b587ab42ef6865e6728b97f)
(br 112
(pk 0 0 0x0)
(br 204
(pk 7 29 0xfe87ded9dcc413cf6b869987dd4db62d2ac5e0cf6d524ac7661d0202c04b56718fb2c5fbe19e08e6fbdf0d198dee650d82964e06cae6ecb25d13bee45c025f419f716868c06397344e55645a181d00cb298e655daeea55a3b4954ac5ba8b9a7f36701671e90cceffd7bc5277ac4b47e4d5ad)
(pk 9 32 0x1ab62afa2e3d036af9ef4953790e7c9f15dab2ca5b8c7aba19f578a812d3dccb2942ad8b457b1ae8f404a04a6a7636af8648a2f2d8f54f034fee8a17873e2bee64a7afc9cf78ec27578e302cf75f8bc3f2da0094d69e57e09ab53f0da3476edb596a27a156661b31feefe7569a7d3998ffa53d7e4eeac21a72e15549fb6b99e7d894af2dbdf7c7b8ccb7568a02405a3b1e831ddb3f9ee718f50234e5357ecef653ddbef9abc12bc3770d75ed833eb181a5bab0166f427e855b997b194f6550bdd581219c120c734d2bcfe1f40b6b81bef8f304a7bb7df1ea2d49ee517181bb8b619a7f1ee6404a3b4ab6b21e735ad1ee5a848b5d2ac57d8f655d5f6c25ead196373676b2d754ab2befcf77769e02f49ab6942addd4ab2a9a6831c661f457342a9fc1172ce71ed3d9deca6f7c7ac390c66d296d6efaa59decb4ef938bdf4058560da30d73405b1523b5b394f6095e5aea71bbedb1861f9))))))
(br 184
(pk 9 38 0x6e7dd9b223d121f9dda5ab357f4156ab9abf1b22c8ec7a56181dde2b8dd45db6175338bb540ea50d60bb645b896c577523b9a37614f932d1c568bb36d7ed58d8dcba53d8f060bfb721aa30777dad3a779dc40ed52c9a85529e67366e91dcd7561177d36ce50214afcb4bac7bca11124f5e71769375af9b67182ac78c6470fc57d1db296aca7a8b9a9560b553e1af177837a8dddb15d84b5ac8c849a7b3048ed6efb772ad27b376a8dbea8ba96b0bb6d5869edac983419d5ec0c8e2602dcd6adf52abf63c6ec2365b0c3546082dd3f68103b76a24590b49aa191d2513735dec2fa371b2d796086b9a90d887080cb82a861aea59735acb544e9ec0c8ee1cf64795510d85fdf52c86fe9dd84a206347fe685caee238bb66c0cbac1373a86f785e7d9c17a206805bb4ed7e537b23a25aa5ff7c36be6f7)
(br 180
(pk 7 16 0x3bc4c346ac79ac746b9cd7a4a28c96d3ac994469c9827457230ba1f3035cb3b9f105d2f391b99a9ec964ce4e68d0d150ee30986a558f03f03432ee68ae1bcc3b2ceaa3afb6671d2f12f3a7cb50cf72a466cb294481a28ea1)
(pk 9 35 0x2542fcc344df4b45d9444d0c8ee6722e4b2fcba19682a1a753fee73ea1d2f67070efaee27d5b1fee27e1918b9b6c7b4f30e774b1a722967ddecefa770de667517d375cd7523a2411013cef5abe5345d9875f9b63ac7c515f0a3cdafb548ee6bb59e55de1f432345399f7dc9975eef365db1eb8918ae69862e34fa4ded2c3ffb23365afb55dea24a824565d3ff715caefd9ba3d6521ae65449d150c5ce4e99d2b3fdf1bb8ce6863a962f13f24218f1d17264669f968a6cbb6d5b8c972ad25d3b91eb0e4b87663f15f96caefbed7cd9449cfb916eff61dc286377d3bd19682aa25d451363c1fe8bb25e96c8ea574c0eebd0cfa4c8fddcd779163761171a176ac6efb8ae72ef1d6091b09de6fcc96511a377b33037ea5b16f6d58bb19b047738ef9d1360b56c7f92197908843637ce95236af5a1c2e15c8545cd7744eef1d0d733bcee5d734996c8e6d8ddf5ab718e748cfec4e362ed2957d8646061c7cc6ece8a661c79c662773f2737f35))))))))))),
(br 133
(pk 8 28 0x7af73f969ffccd4f83ce9fb6027be514f20b627b4291357ef521cbd679dc0ea523b9a7783650a6e8bddb5c38864aed8f495522aa28d782522cd93bc1c9276c181c632e1165ce37dd58ec82818f4bf7c8afaf74948a948ed7dcd4edfc0b8b27c0d9b0ccf51712f5df7bb0a7c1e0662f6ff1a9d10c29098b563a493ba18dcbd21052e179d817a9efcd239ab9f0e8530b0e24f74377c5731491bd285ddeb4e0aea1f9c5b7fa48f20d09e59e6793c3b3ff6d33c8e87aa67f7c6da2ccf7732839feca47732efb3dab147dcf4aa7f10e064765350cdf595decd305bd977215d252c653ddb375ab2f5a5d52206ff7753ece6addf6aba987208de58ddb199d7fc0d1db15291dcd2456f2f48744a940dab356c48ee6bffdde4fb9e318d6b)
(br 136
(pk 8 24 0x7df7393dc6b38c60ad63304a33f583d3e076973545de76cbbe86b2bc6f7dbbcfd7f2bb3dc4ad718c851af3641eca8040e2eada45925f43664c635c2937a53c665df728adb86a311a89f5c8683de45e31bafff0872e1b0cfa07173922c3e39ca65c13f8e7dcf7ef94cc7ffba90a192f5a7de3064b63d15b762d3e922f0ae859e18c8adfd6f6ab448bc872c9badba29dd9fac1ef77d7345dfe46cef1fb)
(br 130
(pk 7 50 0x7b0319d1159d71bfd80b77ecb22f52daacc95aee9baf3996c5b5f7682b514481ca60edfe13656a458571a860a807b54ecdb2d98a2b6eee81b0bfce51d9045f95aaeab3672d7d0dd98dd317c57ecaada56f3d95e5905aa40594f52bb4872db8bbdaa3349452c9b66eb3b1e4c82b055ab7753b62c34a60ac2eadb8198be81c8b59b2eb)
(br 137
(pk 6 25 0x53f2920f9b3b71fe299e2b0bfbc15236be3aea1acf59968b99ded081c8b057cfab656903617d)
(pk 9 48 0xae3af261ce375e277b51ff05631bb6c16ac8b1ba7c7a621d2f21cee71968acf3f92cb82a70e964b463d4492a82576db767acdd782aee91d45af90e5e916a517423fceb64478b299fe2fc2ef430bfe9ff94b46af1ad5df1185b46e2ffcf56d2f4cf5a2f4b21c47b9a7752b16c2f67f77c859447e3329876e4292f66a78d1d0dde38d8f529476cf43b20b16537177908d4e876cdf5cade0dea3481cbd44af764d2b6b301f666d80b495bcb662d22529dafdcd178aedd63cfeef9dc4e439c647047638ad52c10f9b6e3492da7c993a2ba63915aab3117bfdaf916b371961ded3658b394494d0c2dbb988d72e83dfe08b5f2f5dd054e36a89daad5b7e8772ba9d7c618fb7d43423bad778ee5d6bee1d0ea34365079ddf4b5d45c8777c8b6dd1435e31aad429de72c5bc6804f6f1f74432cb278fdcdd0b8d1b2ef7ba96d766569d5997145656b91659515374150d39a512c8625de45b566e964150dc11cbd95cf7d4c46ec33c7cd0bbc6ff2115ce4c4d919962ad12e6babbaa61efba770f95ae1fb88dde3566515c49648b734dd4ec5729a182a1bda475a8ee7))))),
(br 136
(pk 7 24 0x1f75eb4efcb491367a7c9fd61ae5e6df383dcde3f67bff1eb566539fb391e9d7596515b7672d25a135b9857dbcf92d9dacbd44ca4bd61ef1869b6ea2b5f2cbba88b9a4ba2264162c0590edbb3d940e45b09c86a3119cffd95b721cb4464ce525e34fe90b4e457d11cad626460f08cce4bc6e31ce7dfeef670d775da26f6c29623a3679456c3)
(br 130
(pk 8 37 0x88e525520b5104a8acd9391291d15dded7df61359b358e96a0a8769edda8b897a2ecd9f66b050604f6b9437af560e3f7df035ae7e516b58cd636580fa905dd7692c14976a0896da4db6acb87b60b3ad4a78bcb0d3db925ad7492c1f7cefb6c722fd4ba7a7b0eb90dbf19c7437ad4a35c5c15cb33d11dff6a2ceed0891756bf37a172ec8253d1d9b6c786badbc36f666671d510d7592034b3ab871ac27738c87138b9cbd933d81b2b04b26e90e929626131a72a2ea65cf0c0d366b3a967571bbdab17610569ff35bd94f4305b3)
(br 118
(pk 7 30 0x3bbde1f752cb2955a88182be76233f3d5bbf9afd8f37515b70315cbd43ed71218518fb39972652566c273cf13039161b74ddea28651cf1a2f4b1164bf627690fb1672ea17e1495994bcd44065c0aa61a747b12fdf770513cf65e0a85edb62d3b0d496aca61d6107acf61e35)
(br 122
(pk 5 18 0x425ea94e363c8710b9132e8d932d65a26a27bbed58d705)
(br 112
(pk 9 33 0x31286f9b584fd04a3b6dc97d394f0a5e63a0160ceb2d69aa91a72eed70ce7b825d86cb8dec6758c0b37c0c15f1982674b0566f4455b58e9b767f1b55634d7b1298e5516378d6c1b3e32ec27ee64db39a458d9b2379a6ad8a785630ed645ed703d77a825adec6dda37b6cae38f2a819e358c71b3975da36c4b8282097ed8b36457cf4d766c742ac11412e315c27e14a2805b4d0ec3036dcd7304ce72c50e04474288c6d9b7f68246bf8cb19e30602c8735e0abc3d5a778d4a7a4770e9d8097b74e9af3b832d52d0c3ac643b8f6e1499c22c17115cf72d0481a2e3c1e341f65da18d94f4522b0e38e3b2096d80495f01642ad0c8cc38ded78e36f535e4b14915631ae591a0937a02c74d915f040cd374f25918ec9218ebc66736c17115d2cdb874bb0a633e7339e51bc0e154114b22c8706c5caf96413e3055cd6dc75cce63b973b888c98af4fc3c79fdb2a5b5435cb71a7daadbb1d736dcdb99dccbb6c92f6d4505525392bdaa5a2b9b0ea1c478c1e70efcca3a1e2f)
(br 100
(pk 7 36 0x6b27eddd62d84b26fb76bf77c156a8b81c8b299696369176e9baf0343236dc756ac79ec3a476a9f23ba89b96ac359e3539a17f6b54367f306b0dda5ad63a175acb0e97b566b9f0e8786e7)
(br 184
(pk 8 28 0x379fab16ac6f63c8e4ca8b9aef21ded6af1919cce81b0b3c34cf73756778c476a1ae421f3ad1ef39a9e31ca33290653c9871f1ad755111eca6765b577cfe173a1dcf2d53277d1a18686c99e27d8db8b5415734b68ecdb230d1d2d514091c99679a86a0d65862da367a7cfe4c9c7be6533f9de736a1bc12333ad6109cd4150c34e63a1a868cbae7a7efcb50f1450de32661ddf63c746d7ecf21a306ab46862d68d7d9167797055aaca3b9ca21e834f87c577785fab8b39d72919d4d4eb843799e30f057651dceef21d9ec42ea25fe7753ae533eaddec23507dac5)
(pk 8 24 0xcef67b261306035a0ac22e1ac1391d0d5199ce7987f6774e1f753887d4fc23cc2bbdb6dd61d2f0562237b61cf33f8ccec7583d6a3a465ad5bbde361436782b173c6b5721a6b2653f6d76b6ac4ebf1ae7bcfe621c4dac1874db358a13068351499af56c13138db60781d2f7271b6cc38d5ab40c011ad9f14b1a3b3f8d715050edf878c69c6abf21cdb71fbce031798723a59fde30d67002450d3f8d415020626110bc4c35820acaf055fb5661d6f07b3934d73e2d5adc69568edab3f95e96f18d57ecf271b60bccbb13ecf4b2371932c22f1b28f33db986b56e4cf6a86078f)))))))),
(br 138
(pk 7 21 0x1b2ba66246f6d202d6f7d0e51933ba46ca3926625afaef7bf70fe7594b4846f4facc15e71e0e9723656b0d2d4fbcacd037e13375a0a364dcfeef9cb56f2b307bbd3e0a916ea962ed68acdd2ce7)
(br 135
(pk 7 26 0x1dfeed94560722c428c75ebdff73434a26dacadb22cf3dc3d3eea2124a6deeb37f85e94421e477798a479922ae6bbe8db6a044e2edd1b0d75445dd402ada9dbb5de0748b5cb00c074a035b2bda78a7ee626ded4bb874953b04a23c6dc85d688445fb80eeac443acf7ef913ddb48bfc8658c54c070a8acc10f509b409d7c9ee1e1347ae4e9ad1afb65)
(br 136
(pk 8 33 0x1b4642cf2d9b62f445f5de9f7b17137323b2b5bb585cd456ddd333c6d11614ed5b4e5cd97a9822f52b93606dbbbe7f67965cd4fbb515a22ef617d13657336dacb647d5774fac2427b909b40bdbcbb568e4dbad2310fb3b8cc0c36733e39f70d9cb291bdf34f7e45bdd2dae86c288dccfeef82bbc064c5ec29f01419739a3968d1a46efbb0107a31b7b6785ecf4210fbf2412f71b13590db9775d436586c0a46bf56ed9c8091992c6caddbe97775822be0ad1107d7fed029dbce7)
(br 132
(pk 7 22 0xc25d6a4dde7f77c8c359ccfec73d59eca13fa7b233733bc97b9a7c8a14264ec35cbe8dd9f2413c2362eca35c6eef4fbeb38bc8a0c147e0194d6b9a8b2963464e31b7b0542b3)
(pk 9 40 0xe60fce730ab9acfd5b68bb11e35df7ba05648c5dcbd7fa9487513758f1b837cc28e66c0f62faeca455da6ea8bba6cb16892997610359947dc75e66322ef19d8bea4a441ea2ecb1e06f7611bd523b3c5e469672265a0316c8afcb26eb3c5e0f7f8dd00a22e6b08b9b6cee65b1388a5dfe22f098b5fbff99ce7c0daa6d2c0f7339f521cee73efa59bac5bfcb44fdcc22f51492afba6ebcb44ef2cf6dd15fe537362c6e0aea9f9d84fbc36a2ef23bd21f2d9b6371e94c5d4913f779678bc158518d3aa1651c3ffbaa581e979c43bce96c4095d41eca96ada45bb692460643cd06915b3cb61755f91637790381b1e29ffa4acd95f644677548a2236c5853b22d248c840cf4065a4f5875ce9f764dd45637ad2d8f79491b86c8deb756dd128edda0ac794d8b3191599e4bc851122c0e4b4882b4441e3731456dcdd62ca68904ae691c6ffd9ef74ed4aef2f5dd617d3917652d23f63179de41ec2a2184ba3b60bb76ed503b161f7348efa3703079fc9bbc15940f46d63979cf32bef7c46d6eca8cb18f333b2b989bbe447713392fb5))))),
(br 122
(pk 5 13 0x8c5dcd00fdf98cc4d9df5adab5f8dc158f)
(br 136
(pk 7 22 0xc1f6e23ccfcb38c52bdb5da7b1e9253c3f138f4e3259ce48f514cbb763d9e5107b3fe9edace5e67c49e2db97360d0cdcbe8b8d72eb6e268cce9675cfbf1c40fcace49438699658d7679753e6caf5f8e71e298f9b7db78c3924b6ee6466c971aec7b3dd594af5f9b4b7961134fe91c7e91a8bb6729f1340fb807bf06b8df74f83)
(br 130
(pk 8 27 0xebdc359c4dac9d945ef59e4984fa887e2b5012d2cf2c7563f6439de9bd60ab96860cb48f404bb61a8ab530e53cf6a38f273dad457ca79c66d80963c3f30eed97218e9c86b5bdf6e435a84f2c1a0cee6d9ab3568760c989a6ac8bc79ef4f21c290d9dac4d2c87656ac0b3dded6ad641134b656aede365ab1e9ee58ba0969927b0d436a9b672a276c19c76e4b02c1b4aea2e0acdc62ce38544d93bd29a9245b5f74c0e5d75e86ca7b439665d28712dac79ed0f6bc1a0dd6db4b2ef03b6c33ca480467ab29e0df72f)
(br 92
(pk 7 29 0x25a37b36dccce1bf5a788c740e6ebdb99aec21d72c11bfdd02e2754500b2b05f4db1eff46bb617e60d432ee103875ceacb1b6eead69f30e355ab3de46772089c6ea1a8617393a10e462e5eb2a195e1f60987c7b561a6d8d5459e5a7cf7fad6b50bb3b2a1b992f4b1b58d4c3bc95d90e6e96544e5dfcc6e4e3dd1b5b3b28ddeda5029f2c661fc6134bc3f05)
(br 124
(pk 8 23 0x19f9b086f56622f714b13609f46d12ce5eb9aa57520bb6e6c2612f43131ac17ed3e0aa1a05d4ba35ca6d56d7696acc4e3cc5ce94a52a1ce45df5187b239616d2afb488b1ae6164ef103b2c822f6d776e2b0ac3b4477978ef1ee9a2325fd1713b9883843ae4ec978ba4d3fab0e9879baa59b66f77a02a7496341d62e7c44cdd1b713ce6836c712913fdbb61b5b13be9cdb6266e8d38bb53f718bc43998e3c11ae57c462396eac227e30d8824b438d06b5)
(br 104
(pk 4 10 0x199ae0bcdac4d82d29f6ade3)
(br 100
(pk 7 17 0x3c6867b3a1a39750d6ab883c148d6a87cc5e218da7d69ce62434b5e27d963a779112ee66adbfb1369efa0f3b8d8bc8738d2ea4271bf190cef42e6ce5a7a59b62fd39ce66ecf)
(br 138
(pk 5 11 0x8a376b6adf46d8f051b79c71ce27ec6a1f)
(br 132
(pk 7 42 0xcaa529eefde70fd8b4486a2b36dd56a36ef2ab69239650ef6e178048615b9aebcdd63c0e45a05c59e962f611bbe8a665362f448691d0c1bd4dd2c8a7f52d45c8db0dbab93b91b9a4721d85de0ace6e96545f798e50d9dde81055ab1e2f7dd5886263bbb9dcc6dd323f6233eca61fa76bd32e12390fbc73cd3db05deeea8b3d6cc1516791db66759db8dd6a7a9f)
(pk 9 26 0x6733eb19a18dade7777ba83dec8c756ac7b3c6e1dbeac45f8b79ce61d3b039160be71a67d5b3c3efa3140b56cf30e1f60b48bdab1e4628b122e73ef518b39bc5b331458b8cd944b9a23f2d6ef7b63d959fcccfc2188d3718cb6d8cf178a2f4b0d7225fb3ada9ca186b991931c81a8fc99fab133df6c465ce6a7ad46e77b5b3ce4748d6a6b5a9cbc931b9396a3ad63735bdbb5cd40a8b891bbc5c346ed29f43392629eb569e667e1079e9ecd5c339e3c2817671340a3b19b8d0e53ddb5a8dc7e39e722d02f6728c9871bd9e477350c74340d5b67a2370502b8b075a7d89adf45986673d21eecaad026b0f7561678dd9463ed8f33da9186afada9186a193390b9d1876a9539dd45dab313af16518a8a9643f2e9b65b7d74eb51bc3dd5e913b0fd870f7ba89e771bbe8699b58cf942f38bb7)))))))))),
(br 138
(pk 6 13 0xea8c99cb91b267284c75f7bc6ef6d61a21c784ecc46d61b7e1b26cf7adf5d44c6a45e705)
(br 137
(pk 8 38 0x67fb66b5f76d15f5d9c6438db7d9894d8645ab36db70b697a889b2213ac8f162cb53c8349079082bebb327e8adf5d156eea2bb512f64dee2b37c2da77ac7a0415bb62ecb6428a6db5692ee9ed9a51568897ac5b6e27bb097af9e5b242c7b6eeeb3c1e905581fb2f5c5f4a6c591b0b2c8a8cd1323657d40289d56123af99a26ebc0742db7db8b3c1ecac253236dcbd4458b8d79d44d8b2167b0bb5948d117d402893325a81b8855d304d0b3ca6e989c1e66ad09ac84dba1693a27b3a7bef3d9e5d7883c846395ab694453b03e70d)
(br 136
(pk 7 32 0x1f96e4c7fb32d287e0a818e749ef876a9b2ea329b5376a2b6e42ee83d3efacf01f101f3517b9fe9f03054d9374e7ab6abda63b3d2ddaeec339bd930d0292d0ca60d1405b6e7f79068792e48db3d9497ee0d413fedefa8c336963c4ed5b76d7c359ef2a21f608dbba86a51294ecbd7689ad3dd0c4d9e4643ff0790bdbeb9b2e1)
(pk 9 40 0x860a90e8429509bff69764e79b570d9cc7ff9c88f62ce60ce7aa730a9cf49ffab4fa4bdfbccfec0f0713fcdef666cbe8e415dcef7da2670dffb2a63b0111ee1cd921ceea5035983dedf5450fba217f975aa43bd9dd4415940cbd3641eb37d43ed33bf87ff63936a2eeb76ed364a6c5a1e790dde8ce64c5ee2c237752d3288d0d95dd76b168adf498e532bf219b3fbbd3e9203e63708c9e175014de73506ab4847acaf6f79662739101738ce4dc5df3b397333b9fd39e0267071edce7997c994199e88dc8c92370d41ad16c34b3d89b3b996c887ace5e1fc0791ce5aa2c40fc987da80c1b5fff835e23cbd456ecbdc8763c627ba110ff84fe45e764dcb208f797c4ffea0c65a23eefe01aff796c7f683c0fd9ef8b6a828f7ea6eb548753528d59e5a714623ef07bcb17dffb0bffc2f4636d7db6b3cb564ff0d853b90e7f1ab3ddd77a5a24d92f72acccf7bb548b59887bd3b71237be67423a218a35f86fde35ff598bd4a5e96bca4407a44fe6e97544c566bf52fbe11451a980f162fe8b5f054b5bb1ab3cfea529acde4bd62d226237e98288e48d9eeffe69f39bdf3baa18d)))),
(br 124
(pk 0 0 0x0)
(br 134
(pk 6 27 0x3930e4ccfec739e367b0a1d2ebf249b90e5a4938b9f23fb996e9657f71529dd8b23bbaed1b67b4f44f1760ad8f231d735fbc96eac3573c2733f42e5a732214f261e499f)
(br 136
(pk 7 27 0x494847736cfec858f0aed0d3de79eccc1f26a2c22738da48cd246c30cbfd582af6c2dc78cdc4e31f97ea79ab6105061bcf45c23f530ef6461e1e87c1efef18b4dd9b38d13cb191c04832ed8f435e185c6be93391cb57ee223f56170d060f9f)
(br 130
(pk 6 15 0xe5ec0386ebcc34866e5acacefa3ac40decfec21aea37671b65497dd63139c301f58697)
(br 118
(pk 7 21 0x6dd4b1b08dfbc5cc7b7a7346730ae2cf1338d448b038473623d11ba4a1982c4a236de9dd7deacf0df93a97031a18fb63cbf2e7bea331b3a75230dc14189a23d289e93acd61e35)
(br 112
(pk 8 29 0x3bcf89dbf18c5e302c39751b0fb3cb180b69fc69f81d47c4d736e2f6710240b9487e02da7bb62ed048520ca321f1390e6f0d7a929fbc77e21f1e7b232d4317310658f1d3bf990fe473cf79039dc8b21c5d84b5d7918c758ee50d7066b0d7f19a69d504ce463be45a3f31e3e62c3937d52bb6ef7539233c6b4bd170521c196787d2adb5ec798a3277651d6b718cf71e6d671bf2c67181e083a3ee206ca44e1e78c0e48f6602b4cf946f1b730ab78524130563064b639131ce57332e7438068782443b6c43f6c7793652d9b6e9b54151b1d392d21c8e70e03e77791692471b2d863db646c74b47bee8bb291c4cb61b7cf704b8c2d837735)
(pk 9 37 0x5de313230d3561427ac0ae2170bcf8d962364326ef5bc8ee234d7ece3d4e47b0be33ae5358796b1ef23b9c67056df49512d504582672f5aa6cb2a27160701fd9ee948b86142be87328557e6e91c6cb6c7b3d6f71511d23208b8f5db392d351b861266a1a6afa8ef70e746a4721dd4f1e5679fdaa0a968991be86b9050e2fe58daa0a8cda46b90e61c99d6265a727b351d3cf8d8f445de3678cdc8b6ac5c35f738cbedc489e6ed2fa710dbbb4b282b6b6235cf3ab0efc4d9652c6ef751aebf1f9f476f12f5779b28974ef675cac27237001363b3cb190e77a35dfccf353d8cc29e519e46a0f9b6c29a34268cdd069185078e94758d835261777fb054871b78cd3f4ee177f3c7d42fe5aa78e7cf18d91e5a0f1d3debce43677d6a8691b0bbcce87529d7d91c86142e6a2c61e9f6be6113cdad0e7f033767c9))))))),
(br 131
(pk 8 35 0x16745191c6bfecf11b111e2b36c46aaca2b6c797a98ea529b162f56d0bf586b93052d43754b3fcc48d0c7514b84c8d0cbd2da94146d17bc073e497fa2a4a1391546bd5b5d9375ee97f48a7404dd52943b7640ef233051a82a5b1e9166dbb6ebdd31b7f98bdd008bca6c5b890c9e728945b6472da297a5d2c8d7288388f8a4b58296bea1e103c5c4c5e865ace03fa77b046bffa5b34ff036ad159b25d1aeef714952b1ef20f23a760a9fdd53eb35f82b5b3f990c5e51c2b30168a36eae63ad65aff1791)
(br 135
(pk 6 29 0xb2e2c129a7d6a4703916c580fd91bc83c47b3451b49051ab3c2ef7211b2383def9a19ce44b44395ad8422c6fdc85c5af9b2ea890b6957d4a5eb28bb5cb21ad5821f2f)
(pk 9 34 0x1ed2c66f138d940ccbee3343d45feef3f82acf311b8b823c3a28c66fd488d922cb6a65f1acce9bd91c85ee7f678b916f29129b16ef6026c82ad5514b4378c96cd269f3d90a25d3ff13513dac623d4a5455d3099bda5ab3487ecd3d8f8bd953f2c56d23fb9223a9b556a4662218aa524a5a899ab466b7466ac82a3afb911bd6239ee2b541521778ba18da491b29a922488301b11b3ec5dad48d94129ba36a51ba4965add323f32d5ee8a429f492d4988fcce7de31d6f61082ad7763731494f9ba26acc905bbcad722e196a629f4906bc54917a84955d7bb6c5909ea528d7fb18eb32855fee621261ad8851335fb530283885e33fb56072b5d1591698ea52593754ad72cb5ef897106bcd8ab56d1a7529402d2d5894a8a97a55653316b17a590ec5ea2b67d88ffe14f991dab497b81d227752962acbd51517bbf16e2866c86f6f77fb2a590598a44cd235f6bf4f731713356a42f189486f582da8e889ffde6bd5866e5962f189b89571675ff50defa88a8922508d711ec1494b3356becc56e7))),
(br 136
(pk 8 32 0xdc9fd15a3b5bcbd298e37be528b6c37dee25b6773750d28eb11b5f68e70927d9459c2a286ca29db28d7964b7f06c5736b614760a41facf33c53f6b44b1ae8c92b43ecf1b20c306bc508e8e1bdc82579b6cf69e8eda4fef6058468251d8524e753ac56e223d12551765b1ae06238dcb7b6b2584dea14ea1b9606f661c15bd06d0dc48ee1dd466af2082eacd7db8251caa4323652ef0a4d3e5e91181658ffc1b8af6e64b864326b49cf5643cf09fb40e7ca2ea72f70d612d434f9780ca98a85e3)
(br 108
(pk 6 19 0x4742e3cd256b78c6a2143cf13a173464ba810f829a6a9f8d741214d98e3d5ad40da4fe2f)
(br 138
(pk 6 25 0xf7efc4f77f38cf727176c140a0930e6d95e5b0a4df199329242372c6b37925bd814cb42b37d431bbdcf6ff9cf71f05)
(br 134
(pk 6 24 0xd977577b387dcda787b22c2c13b86b24333733ead1da1bc922ceeac1791bd4b599e585dfce6f39e7b2f69)
(br 137
(pk 6 23 0x77ff88e5a3b09de7dba82a471d6a96b28dd527710e71c6926c5c0a0c772f19d0d9814e313bc83fed66fa2f22cf01e1)
(br 133
(pk 7 26 0x5c142ee447b38e9082a376edaac2d5b4805cffe353922cee071b8e43dea5ceb95f4d8925c2f22ff44436ff423565f87055aa9d966ef3a892e0959d22a2738de482c8e0a9cbbc75ab4585f4925db3702e5867f8d2286d0e786dfe42458d40e2e476577acf88920777c351219bac99eb32f54a35467f0bb380d911d60aa466e3ea86f6ff23f7)
(pk 9 34 0x67114ba6381916c103b087c148fd8ddf45d85c96347635daf87ce360bea5bcb48dc15d525ed6a88bd6686ff044fef7489c48d250dde5a1bd128947dd14bbf5e4ffce7786eed7517d147671bfea2b60bb482b3238dd8b791b17ba81baf74c7a4581dc45d448dfc2e14a384eaf7431777c88d0db39fc0da5eeff48e53fdd46a6172ef0d0ccb9c7490e7738868ef5b2e86eaf6fff73d86fdddea243b8ca2f65b69476967721dfe4e1efec8c8796c2860751173929e3517bcbf88ecc2e53c5e5b59a1850d77bed01bbdaadd87d8b298682aff912d3a0d4353a477d0f8da1b291b4b93d9786a5944a234a28dec9977fb9ee354b272446b24f7ea0d0a1d3d9ae733bdf0417354965230efbb8c06fe671df223371ab91b3a90e91e7837ec5ca7b28f5db1766f90e7754875efdcbd679cb0acd4afa5ace06c148a1))))))),
(br 138
(pk 7 25 0x1a654b3d9d496a918986b906d1258bba90fbb59688a4cdc96ca8692425a372c69f1346f59bcdfb74db65c9fb6d094970d60a4addb876be891d2d23a1da760abaa22e2ef7ba1e710a285)
(br 137
(pk 7 30 0x752653365fe3321f965bb07b0b884ddb44dd3a9d77b28dc34b419c6b313885226766b086b768aca5a2e6c8b3e75364a2ed1796795564bbf6783cff374f9ba59316ea74966dc567ec063a5a1a2e9f9d9ab3772c345de475dea289365d59e5aff1b89a77241d8aa36a0d0359a3)
(br 123
(pk 0 0 0x0)
(br 134
(pk 7 20 0x52fcc8d0c752c2744876720b043ee206657339e739231d1c976d88dcd9d2d9f24ce9287e42372cf7121c759d0c5eba21c8c750d9d2c0cc6a43ace67ca5b36de57e2ea2068a7322450f)
(br 136
(pk 7 35 0x73241e395375ecabf3a6abe718e695eeff4568a42a2a6c9b23b0bbcdb76415ec7bcaa5ea261b2386cbbdb3dd61bb423c32bdde42f7495d7b871b7b171376a24d99f39ad8bd44a20f17bdc5c684abee797bafcd91292abf6068665a532af4a7baa6388f76a2546585c1723d12ea96edd5b2e7)
(pk 9 38 0x3bce3ec8cd93d8751ff874fe91397577e53de7c6e361dcf67171308fdd6636232f59b0531da4d92555154ed1123d17170e5b36c5e0a975e41ffe7be2c36bd3de2a1dbaf05019309f78dc46625ced7f8bc3785445e453e374b2ed7798e71b9d116be5e82a72e2ca3aed29b1646c10fbb2473f96cc4cedb77b081a7c347f0f1a67c15905c39872d9dcdb21ced8d036131713f8ba1affdcce3dea13853881d99ee3a8606372cc6b2c89eeea2ef20a26fb3de79edded5b3ba98bdc0acf94ceea1e4367439e73d840c346f81cfc5e60c5c45feebf3ddcacc150edfec21156ed9ed7cd944fb5d8cabe16d3df2a4a45d375e36a22e8626cf2c4b656ed0edaf9b2ea9f45f68646d3d245e71b3c4ef20a61234760fff599c8d97ace5317135281a4508433a36462e477782868e7a85fb2f243a314b6e2ceb31ba59d5946e26961ace46b36d8e4ed232e261306963767c907d9e5e439f338dbd81a135)))))),
(br 130
(pk 8 36 0xa3585c44e7744f01b0e35c9938c876a82afa1f5a96bdd6f26ce5d45652d435c80dd56be40345671eb1d0fc6ae5b535d12d461d4419bcb5c26b1a1adfcd939873f1ae5a86b3f5bd0e031f09fbcb12fddd3594ba717623cdf62da7ad4de9631ae4c9dc3e5319b3f2d75393d34f21ccafe077ba765e2e1639629eb17057dc6b56d9d7bc6dad52da7904f4d66b960765c112cdeee1d439c4bd886df5144cb58443855fbcb162f3f8bc935beb296b165320afcf70d2f0f898b8165f9cd9874c7fccd)
(br 122
(pk 5 24 0x14a1bfe534664c9dea279c6ce077113730160addb408f4876087c0cc56f)
(br 136
(pk 8 25 0x23965f83259b0d17e8fdcee43bc60d86812e792f76b2e1b677bb5b2afd4c1f23f20dc2050d262312efcdb17379e678a5f82914dbcf53dd69146c47252d9ef1bdcf1abc47f24bd3dd59cb61814737e8243397bafe3b035b6730823fd3dadde0a438eefc0590fca33fe510d339ba5dc447e69626bf6b9f099161975a78dafde32bd9d945def6f06b5b8b983e8c464c058d70fd6f657961679a7ffa3b672e96bdc7ab6228fd521a96ed6b7b19875291c5aedaee994c30e6d52470d4b52b58527ac28248efdc04a7de415e30f)
(br 124
(pk 7 17 0x10f99cf3bbdc4c48ce4b52c5e35cfa36e646c20df84b63b05621dcc4c5ec2a2fe5117b6ca24766ca28e5a2f6225a1cbd61289b4760c693204e34fcf389beb874b494b67c4574a92a5b881c7f476a9746c150d2d3a104bb38f44fc6b5)
(pk 9 28 0x74366a145c9fc9da84fa83df5821f310d2d428756a273fcf80b78c2985276fb6a072d0163af18b83c6f38189919e7fb686fa44f379870f7bcfac43d7f0d818d678e4d79c5208bc5a93b350d09f5677d730d5fc27db0f4b8fe1ac4edf783552ad5c8be7c52bd2ce379178fe2e3a23ad582f23fb1720ef3076b037cd881c8eef792c6ea3571171a35f9261a8d769ec138c82b7b3cfe7a1d0d6b2c66f46bb3c3fdb188d5687658871d2f0bb5b29689b76277d21ce6d6ca26ddbebfad73ad9d5146d2c89e8cb45cc38539836d8ccba19cfe86a4c35137f77b546ef121f54561d0d6d9ce95d909ad86a14069be6d57641505174306932df0e73f21b965a1a8358615ccbd055e30b9b69ee272963a5b9ccefa5af1b9cf8bccfad9f2406b091f32d4b6b1c9a99c28bd9f246bb043eb503bf222fa2e26615f868bf306e782f491a4cb3d2c4dcd19831402c27719ba58cb2cf62170e9b434538de4297e96922f29b16eaf3ace6f21ffe1f59c348f98996a5b588c29cdfcce9935979ccebc7246a35d9e5d2083cc56f77))))),
(br 138
(pk 7 19 0x42132d1d0d727b86fa236b36b7843ad778efb9ee27bf3b44c8515b270f0cfe47f63a362ee2ead79c897149030f06bef284dee06c29f07acf499c8a845d853efab33fb283cc4873b85)
(br 135
(pk 7 34 0x6ca282511ee1de52552b54157f91dd5883e62b4eec95eb5491ae911ebb6c243fb5fbb48d3ee6367f43778feb5f73dc3cee611b056bb32d1ac0cc5e4ad74c774c6dabff946a1abdb0afce377b90d6780d4cb748b6ad3dd9492d057fb5b87055de9297)
(br 137
(pk 6 25 0x1b62f60f6933f7acdfef242e981d9e371294f818bb09d33a7ecff06dd86651c8a921522ea9ef39098f54ec8d442e359466ad)
(br 136
(pk 7 20 0x1a0d86f6ff6167b299c2892b946529a46829fc3e077fb05ec19fefa3946431a422f11f97b81cf7067143ceca6cdbdcdd1ebb6d2e1c4a54a9297a69c2ca67fb0d675175769a61ad)
(pk 9 44 0xca1fddbedaa0a968bb891c6f38e7e919a99c14ee8ec0594f7d1b36dd53233c57691c8729e02dcc8dbad481085ce7202ddb1ae772d9b66aaf32a1ce2697a5b175bdf5d50480b0a4e47a439b67f19e9e7b7526704f63e37108319cd6fc5e9f31599174b5f6786be42fde22e72329e8602c3e57b5f769fc15a429791b757d21d3e37179dd9e5b24f64dfea2f748835dee4c8cf762ef1ba1b399c0cb886ef5175032bc987cfbee7b97b3cb4c567a4862ff203179121a4cf9ee8e348a6ea44b2f60751751743c2394fa44fe62076101f501ceabae1cdd48afcb2fa77b313f0d6662c2725d8e7486e4aed18d11dcddc436863d31757159a4b4e71f5c81c66e20a5e9b2caed38cb189d8080b20ba917d884dbca7d25a5666a019efa482d7c6dccb55fd2d8dc0ee29f5997aa567238d2367f33a9cf3b29ddaf82afa7246ddb55e45e2e5a1e392d7d1697338bb1678b6926e778d45d04b3c3f7ec2677f0b82bbcfea2cf0fb4f7d1bb04c6a4923506396561516a87c8cfe0a062e63e4725a2ec2fb22392d65244198e93984cd45d8595a61925c414bce73e0fb5))))),
(br 122
(pk 0 0 0x0)
(br 132
(pk 8 31 0x8475ece45b44f7db3bdbe235930a986d4f09bdda9ef3c569e8ec058a6463724c2fe96fa0ea113652d3937caf21c9c36f6b53f8697a2be96fad3d1d80b49ea5a91e9042b475d629bd47636b5063d93736745f27b515a819156bc6cfcaf7689d2df526fc7f0376919689bbc05b481c344efa96ba45656a8dbbcb40e1af202cfed2ea43b4f13a5be9ae455a89e7885045e37)
(br 136
(pk 7 26 0x4960b09694f044825787e35d9eff055489d13de45ebf034140cb9d3ca05c1513af36796835d9fa6ca2e6c20723bc868ba3248999f2dd40d857edb5cc5c5ecfec96271988f5165733042ff7e496b18de1f8f5db175f9188f0b3cc153ca64d3abb6264b462720a3b6567bc96bff49e44d7f0da3b2f594b5d47ff62e2f53f23bbf033386968dd47a42f87dde3)
(br 138
(pk 7 20 0x3da372363be2e733ad0a4364e5d18ac97f3afb88e584e5cf706009f7bf7ba6502a9608990738c3ef689e0ad9ce44e9f9eddb413dd5ef27b9c96329ed69af016f22671a2bb62742391b3705)
(br 124
(pk 7 26 0x1cc58d8f576c8cb545252c377ea886e591cd94494c0e69e6e2ea7591231a72f673ef035fcb76b4f6082b1ae1f2ea054a5e81bbcb4ec957c9ce4c5aaea739105434e982465e3d81c3a5c15655287daa465ebe9748950e9142b5)
(br 118
(pk 7 30 0x532f5fac96305635d1d80b6d7609ec5b51915f29e2737aa7e0a1fa4a27a2b764ce729664fcb23a1a07367b2671050697afcb226e6728c96233a2f2a44e3e84ea92c2260a2e6f5d389caf476f2cfd20d136b67b4c51c6d3cebccec8d056231496b67ebf217783)
(pk 9 40 0x145899da46f051987f9819cf2bb6f60d3a69b505f9ad5dc3a72b4311a7f37398ead415c3a321f3bba868dd32d63938c0c35450ec15b68bbe85f48dfbc2d17ed918ddded276dfd8594be81829a7049952465a1a312e26770f90fe628bc4e35cb6bec165e9bee9b8baf03b0beb54152d176c11878da9fc6cb5722e1a5aa333be96ae46c5d44fec24799f499cbc0c362f3a6b5a9bc9d6268cb295e0243ee65a78f46b80b60a3b6719a8ba93229fd452d3976c5ce33b8dc5e43897adf5cd9d94e4b4d8c288eb03b9b103568b95ef22fbf01be94c6e2f17923135fd730d778c7abb676cbb2b48de8c968980b5f8dc9cca6b2f3947688898b82bf9cc74b5945ce57f6b220682b10f91c5eed7326b7d170d136139751994f17a0937dd7f176cbaef1bc31e20a6c21dd457da79dc99910f8dc7aedda8d7016c12d5fcb5312ed7ecaf246f6535a415a0879e61a5fda9042aba7476e4e7f4fe26dae5a5787ed3ca789d2c5f9e2fc5d9e8a1f7931e62bf5bb62f48a1))))))),
(br 129
(pk 7 28 0x137b8bcf7bf1a8281e3496bd25d28e407a57d0fa49ba2f42213a249367b2a94ee438d4bd17bb4fe0ac2ef7d4763b6a3751c2f50989c91d4798b5cf3b9fd66a577b88d5e31d0d363ed1db5826c94ca02f27f1fe4a03bf7d72889c51c4c974a1bef0cca883b08b908280b5bc34970d9a1cdab99b885eeb47966eb)
(pk 9 33 0x1706a6deee39c3e62b50b83449b20a673356a3503511b6beddfd67fa7f1ea9422aec964bd768bd72accb7692a76db51160b6be368e71962d5b3deff7567898fac5ee2f60b2396baa581b6d7176c7a914975ee981cfa4c68b317a22fbeeed67a4aef4b055ab05b8706b348e42ff29baf74d445c4f09df0ca23117ad41ddaef05fff8bdd22745a9c72d148ece48b1037b9080706cd1a8276b0c76e7533ef8dfe039d1b2dca0e8328cb2f44782501b750271b8713ba6ebdc435159c4d92d9a925a49050fe77538a38b7b56a6926b3d6091ea5c12f5e5e9d994162b6f5e341add06e13af0e0d47244e88efb9ccfda2afb3d106f10e419648ece9f6087d66fa6acf019b3deca073387c91eaf77786967857eb54493ecff595fe3567834dc8f69c313a1a4776b2a4a7ce48f2cd9dc544e57eb5611bbe85d06fab33567b2f4c3a1ae2ff678d59d954cb559b3a7dfe0777b2851c9f5441baa457e84ef1b25d3e2ab2f5662e0eff7d310280cba7d22a6284e618e45df434fe0acf6566b5f3)),
(br 138
(pk 7 25 0x49ce1aef38e11ae02d0d94ef060396032e62bf3f86b874ba591cb4661f0561ee73da644d27dcb7bdd24193f988dc9cf70b899c66fd21b035fb39a97ece35045dec2719eee5743ffba180b16e9675fb993167e378eccfc3c2ecee281132d139c8225af016d5f2bdcca89ee6b988dc1e82f2b305)
(br 136
(pk 7 27 0x715a0fe5f67271a186e89c73c66271729eed9fc3f1ebe9143cc1d3c0f5785d0c187a0a5acf412f3a4b6422f4e59c1bd206a653b0603534590c970da3b04d3aa5ad6230a032af8f8b7d80d6d8447e4fe42cf92358f8b86bcbd963432f1c9f4687c4ded0cb65ac1f7)
(br 124
(pk 7 24 0x131c60f23a2223c1113fd23711b5f81d66cecaf6ef17037eb8a4bbc0c3e477b0791f3288dc16472d264b20d7a24dd7681ce50d9ddef6262eca472c2c84fec07e32cf6e4824b2e5b492587a1b54376617061a5a743a7b629142b5)
(br 130
(pk 7 22 0x3a4b921ad66b262938c970cd7951d84cf7ac7c87aa728ace13e24b0adfc93f4867f51ed24a8ad1c4b1a3b34e37904dc86723aed1ebb61b7e18701202c6f2e831dc419476ed8d78249266412992f358b7dd992c1b662f1d13392dd213259d736b2d599fc2874a2513bac6ca6ce86e6076123b0a77e917b1)
(pk 9 28 0x35315133eb1309a335fb16b3da8bf17725fc3673f86984d4c5af999fc85c3435f2f6e67f0714ba2f00c987e332645c5e36033a79f67bd637310d5a92c6c344d7efaf672351d5ae7388ba25948b7e35031bf35b22b98792c664c35ccf6474a4bce364e5aea84dc219ad47c38c89475955aa332725ac7d8e5ab98ebbc35adb5daa2a86b27263a1379a93f1c667db029452719970db3969187c876a73fa0dd51d0be109eb33cbcfc2641a5d499dccc3b4f6087d523afe3fb3abc7f5b09b39799cce348ce4756a2ff2736771032bc5e977e1a73767c901dec158986d9f584dde88d6a27088996f8eb9836d64b673bdb525f27e67531d928caa45f13d9554fcc39c50d2cb59475c60137e06f262350a3d8e35e91df59c157fcc03b2e71d2dd633c3016ef516171452d8e4b6e60cd45e8473670d43456264c96a59cce874bce6ff2482356782ade0f31d22279b39cfbd846a3139e236268843d13de4af1aed27f225052e93233b3))))),
(br 138
(pk 6 20 0xea1464c8cc6eed7d5f8b4746fdcf79221f6712eb31a86b583c2e21d6f77d791aa19cb8e70b9ce5258513)
(br 136
(pk 7 29 0xcace51469f7d132279b5b3cce5c890be75012191b989b58bb667c82d44055ba65016ab156556a522520a0f778bd5b5c52c968d9c2fd6f7657b3673137d078bcfe2eced76f613381bddfe6946c10fbca5a1898d1f4f26d18bddea54f8bb3a1b086b91952fdb5beb3c35113da9b091d45a59c4d3b769ca1ad)
(br 121
(pk 0 0 0x0)
(br 130
(pk 6 11 0x5aaffd9d73432d328ee760e717016377b73410bb98d0d8eb3eb00e74bc7bd6e6f7b3)
(br 124
(pk 6 24 0x8e073a17e21d9f2f5aaff4359b3a22ed2d237d6131078e1d198a5be94c6d0d9c688fbc3a36062d975f97f24c4341bf4ef4fb2bb48c3cbfc3cc713a845eb5)
(pk 9 41 0x11afc6e362e6bf66f2a56a97a23473587e848dd4ab32f5e45c6c9d9e420a2f77b0bebda5a188c5e0a6cb4acc477e061b1a03f96aa010dbde1024fcb9ed875a19d0db8b586acd6c3ac2d62e9217f2ef690567c508e8b13d91a98d7fcb43a4246889ddad6ad2353f9b2ed1b9883c5d125a97947a9f22d281d452cb95ea904a71ad43bec3ec1139883de4eee1c5e7b86367f2177b3d66e288b54b5f48a8c6e47650d7222eb6083c6e729d9697a88a18bbe8920f0b6fd1a3f84aef18e529908d52c8a413f6d5663b9cce21894348a86b3c748df52ddeff18ad48d2c1cb5e2372d4c5fcce1e5a7117361dc249219f11b5a5b38d4756b441f4b1347a4113b2a4bc83cebb314fbb2ed1bbea35e6cb5f448da2b47677444feef678b96ad48dac6bed676f10ce90fbd9eb37f8dd9ccea60334e71d512985dfcefff4fb3cd99d885c7754ff674359a390c89cff5ac44a17f9fc0d0ec4a5253ba7698e8888f5104a46cf298bb5879afb584fa34c5623701ff91d9ef2b31a4324e9031996ab6b1ab3d666271838cec72f3)))))),
(br 138
(pk 6 28 0x65456b131d6a80b23339b03914d484c30d1fc6fde13c243ea6735c7f8ec477c7dcf7d2412487924199efcc5e5669f05)
(br 134
(pk 7 31 0x1ad85b5c4c967a7725c302a5f50982fd92412583424edbfbca3b4654fccaf23aa52f4a6ed732d13779cbe9dd84f20d2644ce6a67055b1ae48e91b987678e3431764119a279872d6b737539679dda46ef227525d5fa7c5e0f)
(br 136
(pk 8 23 0x7b7b96a8b9947592d1868992e19ed0ca7bdd7e2fea7517f6997095284058666c76d7a3b2c8dbbc076439e714b67bf8bf719327292e6ef516b0164b865a0a264e73136b7b23b6b8be7c3661bd8de5fa1134bfca777b82c521b58982b29b2822428129e9f3b830bc156c4132dd457dcc82b74d7b53f62acfc0c5e02d84049870554ff9ec973e26860de64bce43a2e27fac8b5840b25a321a5b380b1396404b895f3db8c53d999fecf5b0bb7229a19fe6d3e0a5e652fe732ee516d72ca7e4f9)
(br 132
(pk 8 33 0x2f61b989e70d3b96b086d12d3c9923b08a410f7c5432d17bc5a7933048ef44261bcf2c366792e6c25e8167b3a1373fa413db3b991da79870164c9ddf5db61ca0573ea67b78f79cb23a1a46c2ca5a5b54baa98279df5cf48ce4dcc05bb61487e8c94f3b999952df5d5751da2a1fb70e463a472d75712986b99bd29e1f8afa3b69e89e02d2df4eed25b35c65b50831784f3d661ae6e6719f2ad3965aa55689769b28add3778d87ee22523a1a53c8d8629dd66fe45bf)
(pk 9 38 0x3bcc4ef256aba6b310a38eff512460a593bdfe4c8cde5a48c469f8ab33103a4c37690e8b88a6ea07babfdc4ee6cff21471df494bafacdaafa9de7e65a07b89b89a58e5a5deb376b28994ded44ba374b752d4331cf179fce63706ec7fd1db88bd9c8bde457d23bf679f5dde4cf0cfe23265a3171c2b311879f659cdf4a20f4bc27d5a698ecfafeb33e932fd8566719fd1fb8b27d26e22f7307acd2c2915ce7c0c691ff9fec5bb448db5f364a6590bd7a4128f102e90d37a7fc76d5793ff288e0ae31e86d948dc47a9f49510d2707a283485c837bceecf3ffabb4e223e78283dd5ffccf6fe39b339bd9fce524b3ead52db2bfda437dcb4e92c0dd48552531d1ae0f679efcbb68ca7c5e92773da881935992dc59e0f29acc158bb4081e93fbbd945375ce45216225a16ecd976cfe8a89796be1ac29f67b88bcb5f5940cdeb1660386ff517b8d1d0eb17d144e9dddb5f9fde51525c4346d959cc3feb3137b7dd67b113ec6d25a43f4ec15b8a8eb2c81df58594e5aa5a031a1d0df7133598e73cd9a1cb91))))),
(br 138
(pk 7 23 0x3d918e86ba87595d434bbc4f745da8ef635490d37c854a5a795e9f1bcb6b3bf1ee5d69474beb58dcf66ce23549078dd6f693fa7c8e1a1ac36a8db5a5bbdee263b9c2342392df66b36b30f819dcc41ed3e47b691ac55f96cfea277079885)
(br 137
(pk 7 18 0x7b6beed1bfb2329ff9c389f528e911ac80d68e9ed1c5162497d80ce8bba9fc960e530d913d9b11bd8dbea2b3cb22ea25acd653ca586c5e3e530565131ba7dfe88a7607ce7bb3)
(pk 9 52 0x19f3828455b6a12ecbaf03afddbed1dade149040594cb64720b237d35791339031709b3bd8bad778f3ed0ddb1ecb1b86afe792f6908fd9c9dc291796c959bfd22cf5107b8bdce25a7fa36796c5ca3f5de0a3717a190f39de8e96343935ea67360d83697ba94a228d7b5f12920b7f94c1eb30182bddfe43d48795dae27d03fff380b0c1c0f0dff82b5d8ca027f696ed95c4ad703acc82c0dedafa4aead551ef0d122edb287e1869b80dedc86ce5180c14b2bf38d80b76edb05b5f0bfb77bb5946c0ece46b3350de7f332b3cf8a2ce0f0323bdc691a9595c5ece485e5880e679cf317232d1fc5cb531c8e7246fa7765226ba769ed25787c997e6e67391ba7c0e5acf92232d691e833d9c95ee9c3e92cff27386679601f3b10990f9b29f739c85e5c88ee5a5e450fb5018dbd8379bdd0c61d09cfab483499c99f290f3c078d1339c3651b4b7d39461b29618bc35de0a050781e97d7b392e218d0fbcbd89b3e7cf725fb7d13b286b3d6b34f717ae259721aff8685e5ba82957d0dde53491b3dd18140b0c8ddea20f21b89b0bdb3ff16dcf30b86b16d4e28e2f4896b29d))),
(br 120
(pk 0 0 0x0)
(br 138
(pk 7 40 0xcbed52ed6a96bde91dc5443f5bc190a4d45d4fcb1899497777beafcba1ef6b98749437d19df9de94d424ba58c15fb924093dcde77c764535c025efa458fa9256caf19fe9c987517f209eec471f75fa278bb76c7f77512dc6566f29f0f79cbb0d552cfcde8af94f1ae58de4bb143577a11b7e3b30e824b6edafc7a14a119e285)
(br 136
(pk 7 23 0x4b67afdd787dfe53456b7d079fc45267e96b3ce496d7679ca652d1f3edfa18a7995cc7c1ffe1ea497363fe6580b239ff9e39ca4b8611fca4ea9ffac6b92d7aed52bbcfe8a4bfa2657435c9924ba331510d2513e0967e578f4192f58a83d1469d199fd27d11b3bbddae9c6e5b2968ba18b415cf80b0f9cbafb8963e088983d1dbe8b80915f30e0fc97fb485)
(br 132
(pk 8 37 0x35bb92894b265aca492e77a2eddee213721f8f5195f8526fa090efce5dd375e3a36a7e07464370dc4348e4643ed21d10bea90c7cb4f61493e629e56dccf645279e45434b7739fd20fbf70dde37d7a5322f685f6b9694d4b51491b34d37a65292b18af827150c2b113ecb52c6d4457c15bbd7d527e653b94cbd44964d34b182b2d7d2d7aa5d8e2be6fa09ec4a578458903e7514b7d2d1b731d424ee14431f44a4bb1dec6f3f20a0080b2dbb6851da7ce6ce8025799c290d142b2d0a56a396fafd3e4746482b7a3b016cf2de90ebbdb5d0487e37c982b3f4250289e5a477347602df52da5e53e72ba6721b38ba1dfb6a94c6c8c3474b25a7b72e213cf23a0967e812bc82b78afa3b016e6fa967769794f9aeb3)
(br 134
(pk 7 34 0x10482d115f0faa5091ae2e0753f30e264e5c5962a1b99fde7b6a20c81cedf7a059fa090fdd5949bd29ee258d14058afa120246f1e995de15a2793235c3e777991311dc14fe925a721f5b01cb5adc52ac5d9129ca1a5aa43e0ba59e0f)
(pk 9 44 0x2f4cbde1b77ffbda481ceaefd2e99d75487254886d0f8733f15133d9925fa6577189f59d6d22b3497f1fd9dde8ad112159b5466078910bfda5da3d549dcfef77d59df9fe4236e434adb121497fbcbdbdcf78924cf925a6186fb414faee33712e7fb381fa5ee7759b55c5951c868f99e484437e05f677cf9cfdcce0ee2b339fd1351237320acb6729176cc52dbe07d0bfd441594cc52dd50f3cb514ed131709fd7798a586cb65a1bfb453e21e96a9a6a8a9bedd85b43e4cacc0eed8f41e9f76b8bfdde279c5146710f1b49437567473ebb5de77b103ffdd5440f92b34fb3f98b2452e89eea4326e60f2d4b0a7317911a0d1718b9751883a7d25446c145d189cad90a49648e0affe67fe52d21c88c57e8af248a143051990cfef7073de49d54dcd441e47eceb3cb768223d05689eed94f07a3b444bd6a8cc14c4a641264b28a9259f144bab296a7c359e2ed2ada67bf9ec1c62b6a21895fc14c65b387c7acab303afdd6445191fa4b0fbcb3da4a787ffe25c4a95aa5ad2e24ca33b1de9da225344beffa583daab33fbc91c6cb4c5251eb)))))),
(br 127
(pk 8 49 0x1b0fc6e252c1565567708aad3bc67f4f95aec27b6d280baf71602e9acd455c3b7659495114ece412bb52dd45c391b77ba8dd6f794b35337d869efeb28a67242eab37657eef10a2f8ccd73399b7d0d2c8bc305e18385cb2e6caf2ef391aafdd566912db8a483dfe97a466ad1ccda3b549f65335f41f139b0d2dafdece5d485e32df703f58214760b56d768deb43177b932ff19b55225af6fa96c47b35264b7b32937d16c53ecf9f5cbbccb0c81d518f31bb51d)
(br 135
(pk 7 22 0x1dfafba5bfc725c392eb217461a5f8dd988d1c976a03bd9c8d4345cbc2fde2ca1a48d5ded7c35e33f89c2b3ce3aa1b43050791d66ff317be639b931430391c5e96ebbb38f696b58bf6abb4bdd4e3adbb2cbdc35ccd7de5b226b01c2e5)
(br 119
(pk 6 18 0x2333466ad65229aa4a0afa910d1706ed9ddde77e5599fdee212701c880eb277ff9fe47c3899d277b931e673b5)
(pk 9 37 0x33cee23ca6377b4c77a021154453be62de50dbdad17a45e359b8ba8c9feb2c912ca4cd7f47b5a5c8ce63421d83bdcc58ab402d7d1156d0dea3356995c84d64d65c276af60de62d4639fa7fbdc0e3a84a4c22aa2ab51b326b36eccb09e92909eb32cbd8bb991b2f176f4c02392a9f0e4c68518081ebc266ad427ee7709da7298bd66620f1ba4500a4ad09f27e1c701d622a38b48d59e0f2b5c9540e536ab2712362df60a13dd96576317390d1c3b90de6ed7d3ea3650dd6a2f2109b0b58d94ccd5a2d594f9884fdc27ecd7fecf59826b4d5f594d7dc84c28bb9919da804b44e6696d7ec55a1da2292cf6da37179641ef7237f88f6b171b731bd3ebcf7751330da85b4a6596ab7d3914f991bbc263083fbb5a453eef732d1baa35b4a256a7174fa936532b918ad5224e135916839ad9aff0b49afd82dfe16d7d04a8ad22b33f98a7d6a0739f71b77885abcc5a8c61071a4899af77f85b5b696531d0ed15bbdf5948c6dd437b51c3340c8e724aa0e8242913b3cc4b2916beb578c858412a488f132d7d9ef8a246a132d71463340c27724291494b2ea474498a4a76b4e095ec8f761b13ff77be8b86cb)))),
(br 134
(pk 6 26 0xefb5a8648cb476d501d1738eff4ce966607f5349d1d9de458733df866ba57924d43e13c2495b09e7927c99f99ad899cbc96f75248a08dc1e9f)
(br 136
(pk 7 31 0xd7c1e8a1494d2e8d719b2943755129e37d17b6d3cf325f487fe2ecf2d82a87cc3bb4aed1db4f34d12da92a92e8d767df83efe0f8fc2c77e924e4010fb4f29eed9fd7edae8201e6fb614a092091bfde749a55e3f90f496caf0ffb952bf7965422e96cbde3)
(br 138
(pk 6 28 0x6bce2e596da07298cc990f99e4bbd8545020adc48d0c424dee02bf77f3ca0829beefe351ea2e918767bf33d98867c6e7bb1)
(br 132
(pk 6 27 0x74d0b39d3233c92394c9a090a496b62ecdf86f688a762e969f200c48af94d14dd34edd3bdf5ae8ec2ec8e825646526e9f9de96d0885dc8c6e2f3f87cba35d9eb369)
(br 130
(pk 7 35 0x3db9beb5b29b6d737ad3c6f74ee9aca5d375ea25a8653cdf1761f30eced57d0d2db5cb133aaa5ee992fcd73da296cdc4bf70acd61a7f7b9783f661ff5bebab987cb44d1749a5affc86a29692b3717fa7626cafad25b779721a4a2b8bbdacb44e5b7bacc6e3f)
(pk 9 43 0x379fda1456db55b50081d257523bbdc3a94b32c7562f60f778de54453b17b55c5f5a5445d9e679ee8b294f490fdaad2476731ff611b8d7fe8ddb12f3d9a7cb46bf292ddbeba904af2ea943f59a7ca65ad5171bb094f76da48c9a187dee7b947fdaa5d77b3d7e07711aea51796b5b5f59a1898dc5d9cebe4cf7bc928bdcd8c5e4114085b4abe594956d71c2490f1ef44b20f7579494c752aec6b4eebdd377b8bfdac5d0e590c939e7c699dfc2767accee0f7910d0ffb4bbc42f2d2ea7bff09d194d95de1acf59a396671f74a7fd10964fec8d0dd45d853ecf59df9eeb32167bbd3e0f795d09d94d9ffacb41f214377bb46ccab7e7f2c6d2ed8cc99313b978ff42bf6b7bc53de49d1a515fea562ef43768d72e91cb2891d4faccf7e223a36790dffec62a5612e91c748df5667767a7dc509d729d4759c35ee07cfb3caf2381f4a5b432a509db0d624369f244fb65361e9bb5f3)))))),
(br 127
(pk 7 38 0x2f8d25db0f8bdbb05ed079dd11528d45d950b49fd159efa91dfe66bb255f48b58681dc5ccb2d5450855b5da804991982eb3bacc5e374f83c2690c4b6d7543b0d23b9bfcdb4f1ac8cdc160f48a835e8d7b99735ea9b3a9c758865b2bfcb40e1a8948b11d7991c5c852daaed7d652df7328bbdbe94c34b515add6763a32cb3a937b49737db543)
(br 138
(pk 5 16 0x66365a4710b91abdacc4dd435ac462eea1ad63796bcacd3ef77e133735fd4305)
(br 119
(pk 0 0 0x0)
(br 135
(pk 7 30 0x3dff9194d4a1a0f4f968b8d4eecf3fb0f7f4a770fab6a0149793f9082511e362f0bceded250394d9eb30d725fe514a4c971383c34c53eb523968db2fb80f59a4c4b45ef6c22eb507a7ede7b51ed30b58bcb5afbb46a770d3f851c8d80cbbdd841566ff317be66b7b056bee6f72d0d91)
(br 131
(pk 7 28 0xc44dcc6e1ba301b5ad67d120b288bfae97fa96d7665c41d8c82d66ea2f5295152ab1296b36faec6b9753bd2db46e73ff6b7133524e3ee48830dc3ce6b21ba982a244cff2ab134eceecf4451235cba7f7917acd196f0e4455b44dac8cb754e73e71963344d2cb9cddaea2e974a05236b1707355cf5f3989b546f764535)
(pk 9 42 0x3357ef719a6d5b658cda55bceed5497d3d8307bfdc497dab31782965845d22370c05fc4fed94850ed4ae20dfb656680fda3725e1678bbebfc4daa4659d64b1b5bd941ef27f67acd3b717fbddaa2ed7c0ec47b96d5b54fb98d51253451b2e7f6ab7b2ab01c48d580b059cf554a4e64a484f4fa8ab09cecc3e533d8dbfc158ab683c2feefab5456e2264207678bc6e09447a9471031b45782c1d8ca6a94763174c76138b08384f761b29a4aded57ec84f5a70dfd0bc064d25ff8ab01c2b575a5f501fea4cee42cf280a94c41e2f7d5ab0bddfe9f1aa240ed7ddacae646368e236799a1b17232c96df4c59ef69f45ca35239954add94d85aa37237d00ab4713f316a8c46cda2737b173348e42076788f04aa5ea73b317b904c6ded94e439f7d2ed669ef440c61060372cf2cb2bb63d138d9a8eb14e6d435466233645665a8191988deb07ad)))))),
(br 126
(pk 5 14 0xd7a93731d10ad2290df9ee197e4c89cfef2cd38bff497eee45b510878bd6637)
(br 136
(pk 7 28 0x86072ce46f4918b93284fbb7a5ffd44f3dcf5ecc3aa5d3822654b7d132c8bb37c8e5b2f1ee0dadf5ec4d7322f652e9def552bfc21f82fd3ca7b4ff9ffde690245761453c9c5344efeb7908fb7ef642f78af18b52c5b0c6d6f21693fbc7e49636425929b894f3a78a6bb69e58c96473aedf7d8b409259347aed85c4daf495e73062f9f)
(br 130
(pk 7 21 0x598dbbcc389c294b0fbfc963337dde4c978374837dcb35b1ded4f75a209b99ce5e42ab6b8de287e53cf2b32dbddfe8a37ea5aa09695faccdf0121f94f0fbdcb6377f9fee31708176fcb23bb5452d85)
(br 134
(pk 6 25 0x9968b8ff3e36ef27f993e2e13f7787f7e7375a93af69193e6f150ce785f49f0a18737e2f974ed3c1e2f2bc0cee1f)
(br 124
(pk 7 35 0xe9d7f4319b6b96330e4c95e5763325af2cb76d3daf82b03173907b3b559566fa46c2773881c0f46fa344cf6e2ca17060ac997fb55667fe123e6651ffa8bb0819c89f8c4b771d59dbc263af1b3baad21)
(br 118
(pk 7 32 0x3d9d176d3caf53f04a2f59b3be89bbdadafa95cca787e59831dfccd8746f5436344296261a06b37d3946733deb23035982f68b9ec72b2260adcc1fd784420f97ad866270fc53986b089a5b58b90ace2797eb34081d84c2994245eea8ba41f3292f691761e35)
(pk 9 39 0x3291c33de71752b88d86dc96be8bb1d6b218bf30d53267f19cf08848ff98a379051dade5786c1ff6cfc4e579bd7bd476411bcfa144c8c0af08356b6b8bade4cad816582193817141da12825e4f39494f0d11f9b3f353f963476379045d95e1f1ebc60c27a7853c4dac73ce286b8a9cd4d67e45f1b389a08ade2eda7a3b2bc6f2087ccc8a6e04a4e7d89926478a233f8d8deb7a3b17a7e6f44615968bb229d0d07c5f59ecb6b7a126f59ccc2ecaead5230d716b176415bc3fcd847f06374b2bd13fb6b30d40d66ee0d62bc657acde7484e436ec5ce4748daac6f11e3d76b8b0f32d7d4b0d0cff993314ddacee06f1accfed37e0cf9b5bbd2c34d63e2632f3868ecd6159cc752d4a1a991ae2850369795bc6f20acc6b3e237b4125e0bbc63dcb6bed34fa521f33e487aa2bd633c6c388f21845d5d323259b67e2de88905251342500f940b5588f2374c1973319613cf12d8f7e6a4e614a7b2913827e353f4ab29e278a2c63f1da4dcc14b6ef6528a53c3f06611d6b0335cb78efc52f39f258db8b291bd828386f476f1a7cf4ee1d01d8323d0513818f877b63c9d2f4210eb73790a5d39323378d66d29f0f))))))),
(br 138
(pk 7 21 0x165c8e869685d0f399f8927dc1f33fbb086baa1a7d66fed630fb964fe52a326466d6ea35066717754fbcacc1e07a7dd9c8dec3f7794cba58d6f2d2159b0a7de6fcd6266e3df38d40dadefe9ef94967b977559b586b105)
(br 131
(pk 6 19 0x468fbc0ac463f4a6e9a7c270c6a5a2e7b94f39eeff1a94e89ee74f79139f50d709ef2c416a2968aff74dcdac6a531bbbc159eea9f1de203f9)
(br 136
(pk 7 34 0x238183a958088f6ab4a3b0f825769fd241ee2ef7321cf90f396544a6d6462183bb4fecf1ec1c8e5b3b5ba715be8f67f137fade534507bcbb72b9b590d19ec8dfe0f3fa8a7ddaced7d925fdd7cf65c8784dd81c280bcd9fa9ee868243672371724fa1ad)
(pk 9 47 0x614b45633764b1a258ab1bc991bb4f2b68ed6f52b54a69f5f8dc5e86ca92a2fa2e031141c12d7d451d8bc5d3e3d4913bda1b93f81f43171bfb6a9691f3843150ce7a9173c46cfa413ca5a14d5220731348d5e40d22ed33fd32df99e7c5b3731329239e58d2b709225ccb0c72fa26ed8f57e3767b0c909a5a95da7f238dd1da333919788e4616d5deb37fbdcff4952dc3a2b765ee91778b92c87de2e41656da2b37239e9b54530bd1d7c8e51dd8f64ecf6ab4a0156d299fc141d127ba30fe0e723569052af85b5d344acca787ecf51e25a6a82a94fe06965ffbe5047fe2f4929b3c1c2fea217bf111bbd40447bb5a96a46de7bad57e5a0acf9f389091d23da74b50f3aa2406094b2dd9059dc0ed2d52e1f77bb57e46475990fdcefff710182bddc50d66ff3a43ca599b85c3c0752a1ad7380d666a7559a1b3a7fe90cf6746aeab35f86a8e31a522518ba459d0b3c3abf70ee9b548e86b33df504a67fd11e46e798910626890fbb2035a48c51d1380ed491623174e2b00e8b0bbd1589bb297fe03d52ca491b3eb)))),
(br 118
(pk 0 0 0x0)
(br 136
(pk 8 28 0x961bf774d476c5513cc3e70d7b87ebf4b392c6379792d7e53c83445def2d4089686662f0120c8bafcb649ef8411cb6529e2e02502997bd4a332c996edcc8ea2534762e1de4c310cce558afa12d3ce57fa4262e2f44f2d437b94f61ea6962a96f713408bdad1d8df3e031721dfb49dc66f78a512d87cee9f0fc9a1784406969f7f01a15bcf72c8cfa48e770fc34d8ba2b292329e9f06cce480793527f0f0bb1997513cc390b49df3de3)
(br 130
(pk 8 55 0x34dab296b2c27ebf763a0ecf5d9058a8afcb7574e1fbb50d2ac8946d6f65b5076f7a0884fc04f65534d2d7afdccbdfbb6b807b52d768d9ebb04482f752cfdec6312bafb8d3968b9b1db5e0950d4fc8941167ee984fd076bf732c55d3809edae77aef5a81253cd3a79bd09e3b1ffa68eaf669abff76554ab41d822cfcde8552bc29476c55d3809e2d773253da7aa5d345cef56a4d6526f8bb612c67bb0e925a9bc2eb54c834f2da47c92661ee872d85fc82072d44ba8bb06466a7e6f4b1932b7b3f1be041f6977392dacc7749371dbd41a4c6ed60885ae149b1c6ca6fe0576a7b83568dc0904e047d7e0cbf1bae92c332645d9b0387e53dee5e1d6ab9904e6efe27717b39859def592ea4d24ec9d52f661cbb1)
(br 124
(pk 7 27 0x2e9f753ae539bfacc65cec4e68ee226c242a246962f2d2d86cb4a661c465eb7bb4fe26ea062c7663b9988d856ca32d0d9c68b2138dfb4fb550c1e238ff7fd40c2e84b6212db545dd589c46899b31dd69d2ece96ca404b4f1762be53dabeec754a04197138b1695bce2af0567f612d87c4c87c6b5)
(br 122
(pk 5 18 0x255672d1358944e3e62067b2edad13c4c664c8dcbad27f)
(br 112
(pk 7 36 0x1886dec1f53cdaf3ed3caf2e83d7fcccae25b732d3d9fad245fed0dc5d45d854a8024147636b78bc405a7855209ecfd1954b57db5c69caf41d84fd4fdd339bd8f91294f4fa496d026a0b9aa33e3)
(br 100
(pk 6 22 0x132d3a4f6af1a181c1d9d9a8987c8e529784e1eef757239d2373fa7c46347ba3adda3d9abbd44fe3a37430d6be6cf)
(br 82
(pk 6 26 0x3bf2b599cbb990fca799fabb4f73e5d3f8cfad8b49dcce352d9e3a4669b51ab0d9e2be53cfee2ead646b53bb483d2c9bc68ec823773)
(pk 9 36 0x3fa768923bbcb4b1a8898de4c99f77edccc48c7434e7c4ceb667d6513323b0969a9fc8ec2a2cfdd5de58c57cddb1710f9186b910fd87d4584359f8afb9b59633f9bd75261308ee5d44d45cc8090ce1a9e998a39411adfd3b2c64cbde8cdde8491d9f8de26464d2286a4dcdb5cdeb3f134a7e7a5a3b33cbc2648e6a3a2d2677e7734765d17b3c4d7718b5e9e1d7329a8ec5db4f30ecf54898d6de6733c53dc8b974fe6f59f8afc5b516ca78bcdcb519cb91d9544de8eb9b5835003edd59f99c8f6a7577812731d8667735d39b28be79c4de28292f134ff7e2d899bf06178994d0d4594b4f679fcc4c38bb5fb9e914f0f8781a8981dadb6a1da125a58d158dfec35a22be1ae3141fa916fbc202ee45b7a59fc0c5c1e628eda482bff187fce1a537543056d20f172658a8cd9fb9898ffec0c3e3fad4344dac5c1ec542247232ba0473c6f3e15f328e94aa7e5ac2cae457dc5da623953dac8c362914e7bccf451d81fe7b50b9affb230d6b5af33dafc35cc04a8b8baa55975ef56a0ad1da64bfb7b4f338e9c86b2a1b99135cddcef16e7f19e30696549b994c67ce2821ab9a7f3da45e0f5af))))))))),
(br 138
(pk 7 31 0x132776b4b0d17693d9306cb8991cb5de31f6070554233267dc736645627511ba7c6f59df917cc94f905a2b74d0ed66bf2c825529fc0e23c8e376a868b8d5a5ee863a5d754b6b39ce1bc7a410f10a19885)
(br 125
(pk 8 43 0x19af7072160ab5a74c7495de4709fd9dd22b7cb70ef20f52bebfd1466f567b08b8dc8d3e7bb5131ab994c4b2f1745694fb3c4eea334cdf4b6357b5289a45cdc9edeeeb1213d57686e779b1aad512eb0ca525f5611376a24a6d51702839645f00896cdd648b9bdd0ded127bac91c84a626d5179c9d4f6844daa0717964e57ee66a377f83c5daf38ff07213a7948ad)
(br 136
(pk 8 27 0x10f49a79ba8df723320f0121aced626579682b090bd87cfe131b4316b58b8dfb77919cc4866ea1b721a4275d60c23d24b4e53fe4897b0f7481afd6c06031a472dfa44bdbdc840eef3974ca686c29f2f01faca28cb2729d9af3a19441e0af7d2679f35f79efcb3cd6592dfaeb2c461f29bd9644c147384b6d51786b58ef472c1f0fc1b3c41d20fff)
(pk 9 31 0x16a17e6723661daafaef09a3338507968bc7246e674917bad5cd9ddc4fe82b3adeea73363d171d2339b10791cb5222f1a1cc5cf398b835c847cd23248e437f0697ad4b59e9fbf2459cc75873cd9cee0a179167a7c1fe47367a5ec02c3e6262e5a4717bda7c9f67431bb3df45f6a364886b109b3b9b906f7ba99dec4dd758ea4d44b59ce53f6712449130dee26d5671781cb5223ad684b56b751d122756ae443661d52fb9fd0c8c917bbea1b548c5d14b2d6bf1b238d06136b0d73c223671c9d2247b895fa35e56bb0125543ba20721264667bce2eef1b6ab0ad48cb7588d65d59e86fb2c0ff323b497566c16e1c73866c6e72fa4626cf6a9cce68e26ce340ce674fa5ea21d0702b3fd86c3c73843b22967b03ba8e86b3ebff0984c7385d94560a7f1b737b0d4301f391de628e5cefc1acf430552f533cb339780ce6fe2ffa1b374f84dcfbc218d1703b093231d731b3fa58f79dccfe1ae417e61ace73a4866ecf92131b8bcfe8c8525d3bb4bc8924c7b9dcede21bb5cfd874d86d6f5b3dacbe90ddcb4a505062f42b335)))),
(br 138
(pk 6 32 0x24e14972a245262361d09548df69a148de13cf99ede51d2a7e0c95e1f3ba32d3cb6f727efc825d104ee6e2d8309fc843cf3e141e62b3)
(br 126
(pk 7 30 0x512cb99cbda36b16bb989bda3b2720ade26a279a57eb61766f96c82ea15594ff87e2ec20ac7ab54087b14a797f3e2fdcbc86a1257899043f2e8afa3b29eb7a587da53e6a2dbb904978dcc5660f)
(br 130
(pk 7 21 0x19c27077f80ad8762dae1bd5c44cb419ac4e49d4bbdc77aea37a49b974a903716b1b97406a6c5112fbad944ddcd6517745495b33f4776f33f019bc7a628a2eceffd214f59c468b8efed6f29e1fa1bdcbc37b305c0e261aff038eda5dbe4cd)
(br 136
(pk 8 20 0x1c91c0bd45ed56b3de7517d33f6818e5fe535fe93981c335930da480f98d028f62bdcf2f711eff238282549517109f5899eef3ec920cfaf71a872c82458e4bdd94b2818f43d8a410789cb83e305d107cb71057901a59325fb8f70f8ec27432e53657d0f692c60ac4ebf4ed12e985b5ee55f712e9650d2de5ca304d0efdbdc7ad28a7217fd0fd7e9d86a1ad)
(br 124
(pk 6 14 0x15b98bf1a8ce65d3e52bb65dfba8683d3e5af6745d73c27326237d73175becc5eb5)
(br 122
(pk 6 23 0x8dcce7d9131a86c68768963ff40815cdc5ec0483237424110fc0f1543ff424048af974b45c8c0043f1b94f4b0acff89e0f1347a275bcc43e77)
(br 118
(pk 8 35 0x11b981758f84fc404df53f01e283d6f032da092e8523767e921ae9c2aaa46f2bc5787e0613f2e8323720a9f96d13dbd0bb4128a37209756f0795e5b53f44f54ac6358dc759554fe13949ac3ad713d9c4c346e13f4e6b154d794857d5e13f2c6b783c0cdf2e8809bd53f2dc761a0217c925e492b1e9e029d6b105bdd26b01fd8d855674329798d6b87cd016d73bd0aafaf2340efcce89e67e66b3a1b1a079bcd32d4fd4d2a4964e0f856235)
(br 72
(pk 4 9 0x3ae6d6179318e51bcb189d7e37)
(br 100
(pk 7 18 0x1ad68b868dc0d2c1a6a23864cdf5f86e963a2e61cb535750d720f1bd5aafc6a4743717d0d6be6ed263724b12fa5a72d69f079ec1f2c965e1ab5838278ae65cd62efae7a4351a0fad788ee7)
(pk 9 41 0x6a92ba6b543f354d94c72e7842704f639856af66a83154f79cce4ea20f4d44c0fa8afa120b9e8e70afdbb030c8744d844ee6f63670d7b48e374a53f6f43d5ae97d3396afc286ae6ce345a2ecfd845d9de89b3b49bd5d2ff580d0d85ece474d7cd6a5d09daefc0a3d62a1af653c4e5cd6ce272e86f4d9f2fc4ea2fa47056942457ca59f6b89e6b4f878eb9ca786a1208a886bccb5adf57ec216856f6fad66c76d74241137a58c157e53d827830d6d4d61e3652e7e5aae8afb4b0e7313099af9225accff282b2bb07a15677a066c71a774e2e44a0a89ebf37077d84e88691dd41a2e14726ccb840c82a122ab383cb461cdc355d055d20e1c900e16da53139ab3869bd0dc36b42457cc27afaf63707bbc569e621f17874340b9ebb58e762a58c18e69a1f0bf49ac98c418de69f203bf2ea2ad5cc624e375b2bc2e068658d444c3b9cee1a1af90f4dad5ac1406360af63ad62be1a86b43d0f01fd224dda509a9)))))))))),
(br 138
(pk 6 19 0x723521fba5b2babeacc5ddea21a0f4511936b099b9ec85adf52434b45c6eec74014f8deb37951bf3bc36892df6d6b37907a5898be70cf0e285)
(br 136
(pk 8 25 0x466c1594b436e3f4e3245b7f7fb3dcdac5f5471750d36269f6567b58b8284d68e7bf871ccdbebdd944cb60a42d62e7f06ed08c186c6898bc14b59ed62f44267be53e831b0d6b7996651b6b51678b8e4661a8c73cc15db1d834b5d595a59e0a2e0d964641a52592d9ec16c0787778dbc913aca60f7d1723f62d7b97594fe2f697fb3c5c8ede7d259b3efb3b9ef3b3dd6868be73548c1569ded470945e53e36ef1bb0336ef6a91f3751376a5b0bd86b38b96c3)
(br 137
(pk 7 31 0x65aff16da9fe8cfe2eef11e536a8ea7cc59c9620bff1d76515fb34a59b06a58ea490a7d66623d1b2d65e32c6c0c6f20a3b2e96d7e810d6952b5515c5da2f28b10ea99646e4bce77a58dddab78bc2b12d15fbf2030a1bb328fd65131791)
(br 112
(pk 7 27 0x15bb29bb5d594ba2edc39be9f3b8d875c97e5d1be621f32db0a2b1d71065250ec0e593951ef0dcb17678ef653911e0948e184550edda5974c5c0e96eb4a1d232f15274e4d4230373f43635f6395a39c37d6ab0baa5acc99ec8ca6bf171317a95f5840d3fee91)
(br 130
(pk 7 21 0x7473d50cb59d945ae64dfe1d312f1709b985fc59ddeff1d51171a3d9b0d030544a1a95d4b5aacefaca262f2c26e62e6f9d9584aad12252ff51317d1b73308d399b9641bdef62f1d17dd8346deef637b3)
(br 124
(pk 6 24 0xdb49ff38eacd85240d0f9964e4eb952c37ecb48c5c4c5e69179660c4c66894943757f8e91a58d348dcf8b62f7facd3ea5394b2d7b17657de2b5)
(br 122
(pk 5 19 0x231d4b76bbd845df44c86c207768bbea7f99e6278f4c43e72f6353f9dd6f)
(pk 9 29 0x7d652d49b99cc7c1a6acf28a37900f9bbc0a6aa2b796b3dd436193e0a352c81d9ea22687844ff30f1717fcc1e2e7f510313370dce7a512a2c625940c6645d899748d9ebf13a4546ab5512d173d1ce18dcb486352d060f31177ddb4ca1bc4eacab56da81611b7131678b91a7fd9ccec54b044e4b57b2d58b3dd31d0e978c468b87aef73071339a33487a6a1a8917360f4ecb3dbe9fda46e2e1d63143a31e61a262fe4354b132d5ab48309b98b9196a58e853e875c8bd2d94b45c344e64ff8adb48d79bca7c1ecf2c8b8dcb435e64861a0707968b98c49cc6e67862ecf61ca697d0013bd6765db462377d5281d945cb78ad5853e36fa5a773fb3db6b88b91c51d40fb51056962f2095e089c898f49a5a8691bc8bdd34b431766fb88bafc741e9d5aa896918b86b90d4750cd85c3c350a77b88283df435150c5f99659f2462738639c3ec94ccfdad57149032317964628636ea741f905b7633030f8dd0eca69dba6d57165231d16d02c511d17d4b13176785936a2e9a581c750c4c5c331798a31057e0c68b3ec1e35ff)))))))),
(br 124
(pk 9 27 0x3c7d46d4584b43522771fcacc8d672ca4552b7bbd887f62912d9dfd8cee27a5d3b879004fe4c770ebf9a6fd95fec23d2e71673f8fe5c4ce4b522772d8b6c5ec9c897fd9819019591ed291d2226f62c7004fe17d2c20c2718e93f95e6fade2e3fc884f4ab334830fbfc7fbf0242e6c5dd567ccb617270fb0a443b94ebc4e4e2cacec48cb44c18ad2eea8626ce1ff1966ff752d2998a0169e3a862646361d9cd9c74ffea312739878ef221be272265a17756913432d670ff8c3b662da3247087aff753169e3a862646376d069cfab2b39c898744c8e270f01d18c56c067fb32a7fcb7542e1ac226e62748999cdccacc3d3adae7f69e62578ce7cd248f14489b3b2bdbbcb65e6939012ed132380487b0ade86337b2dafc3e9f17b343a3680244a6f80969e9f5bd525b6252bc5dbc6671d2369e5b7b615d07acc5e9142b5)
(br 130
(pk 7 23 0x7bd43e1ace71772d8bcb5bf5997e30e0ffc721ef50d1d6abfcb40762ceb317856312e59bfdd45cdf1981ad7c94fe236e9a58c15896d37c260cf302f65ad3c5d9c589affc6fd99dc297f6f3586ad594e45c5e26a279ddfc3a53dfe1a265b052d54acc6e7f2714f40bc89d74cd)
(br 96
(pk 5 17 0x73ead6c44c7ab53e9aaa41ebf4fa18bcc3bc6b303)
(br 136
(pk 8 38 0x23e28673e4a6aa4de85f94f313dec6dae956ca4ef4bb056cfc4d69e813bbfcf686794661ed2db59c595682b214f8f85de552bc363f03edeb12a55b57c0042a82244a2be6fa7d948dedae202e9d954b18bb056430498a9636251a70fd52e9dec68496bd954af135b5d02420ac5d87c520fa9e7fdf9d34f4bfcf078a6d63917b29b433ca33d8dbb9e51caf7d2db3c5c1e660fb15b78e5fe4727e889be8b9de94d07b3cee0a4ef18141e86f19ff7e8246f237967e9)
(br 108
(pk 5 20 0x33fb1ab58f434e4b4bb0f988dc1e2f67afd04852334303)
(br 80
(pk 6 31 0x18e535db9944b8b129630fcaf3b83237809078808cdfe53cba77a5343ebf109abc6d2cf598bc6eb5)
(br 56
(pk 8 43 0x31881f32844e212679030565ae5962510e9eca5d387e89e26bfcdaed3cb5e3774eca4ee62f2660e8509eb7d0301b0e5a72ef67e8c9bd1baccee62f23e30b2be8bbbffc894af17658dcc89ce46e26627718a153de307742c43e2ec0dfe7a7f878d4eb5bbc2a8bb09bd209e5352ad07602796bc5aeeb5c27e6bb6d71bc04b2901dba741233527e72002a9408f41e58ceee63578c0cc5e74b3c5eb5)
(pk 9 47 0x78cf20cc406f198a25d8e83b40b0e379de8f5949dd096bd91c77ef750d6b7d672251b652202a93d76802155b5cb18ded3d8a9a78f1294f01ae8d384263e4aec2887a70774f78c39f1833bd108574eca47a6253ceeaf00473a1f2e659494f031e98b7c53c7e10b3b10578de47c1f7974e5796bcaede3310f0c3830f8bb2bb078d394f2e82d9889e61ad6c4af1bcb6bc00411598b5dcc87d0485234ee24e37178e685049637d4643e20244a155a794f056d5f6d71a72bc6f1b8bcbaf26a26a27ad59e33695f8736737aea2bea503f16237b291766fa2789ae9c2a96319afc5e179bd1dcdde57e6b0b1205311d6bca312c684ba1c9d3d2fed4f236b5352d46a3e79f1863ccb190b5bc6351b938c25eb53173d27bcf59ad8e6039d44fbf15f40aa4159870bf9219bd67298ee934f37a8cbf0d81ce4deb3beba82bb353cb3c27929eb0154e999875994f44f58c1facc09139e5083cb35b00776659df9632d8222707ae97e6e70e06262be2eca69aedd35cc96cdf02b03b62a08811812113b491b585147da18d9ac68d615199c98ef50953e47d9e35ff)))))))),
(br 138
(pk 7 22 0x878919fddef6b323b28d43e37130d7213b7babeb48752d6f6a908741c8e26cafaebee1d4b756b0d2c65a37214f8def2b3bf431122e795aef4edf7db55ee3aead79c8af6139987d441e96cac2463662bf3b85)
(br 137
(pk 7 27 0x85c59c5e252076794c5d448962b319bf4b21a3a31476112fda25c59d0253c3f31173cd128856618a1a0791244dc3a44cb4952b3da584a787e370dff25934ecb5aacab506a8a3)
(br 134
(pk 7 28 0x19cb475aa3646c2778a450ae65f9743023f41927cdcaf69e1f3099c9968eb9b3e4924199e8a35f2134fbeb4f2bc0ceef2c2e6bf43d27505513b8b8dc8ec4ef79757b053fb2a18b9056f1b81b4f74e5787cc6a52ca2ea3a8a065acefa6577790ecb338f9f5c8149c8924ee5e0f)
(br 136
(pk 7 29 0x1cc477239ca0a27f56f2552996482f23d5f87da48eeaa574c0ee2e6ff131a7d1cf3136569052701bdd25d4b22f0d137b19c3670361b39bbef617534853987bdbfcb9e508341bfe52c34b3fb286dc980bfcf515f45d5ffb92fc90a30e5189a88b94d15d50dedf73c7be779130f8bc6c8ebf7b67cf9944cf796476ab39ca18dad)
(br 133
(pk 7 25 0x432e6dc4743e53599d7e967ec8dfe373923b09d40d08e50d452474fe1f317524e90348acc6ee3de0df5330bb76eb9d94f6363bfd173549d45a5e5948d9d666a17efa7f8ad572422ea39e0d5edcb4b54420de8086e1bdcddd9b2b88751988dd222ecf4a7d1d437791c8d84859eecac9a48e16c82a2ba7eb3afd66ff389b86c1c47a579678d)
(pk 9 48 0x4c7dd42b54b457d0253d0921bf9a6b4f710fcaf5bce48e455b3b8191b0a5be9045bdd7d84d6b0905c5f508fe5c6c43279e3b9b8ba5e67611723bf0b50cf82717cacc7532ad678a6621c521e7d2390575175fb88dd9e36069647617d926aa2ff48964c5ee0f01bdde41e92fa1b93448d59e7f052e8a28fa6039f037453b2da4a7c6a0aecca27ecb03ba9c52cb96a1b76a5219f564a6ecbcbfc7a4326071ab8e706e8c47c53e5aea36db54a8769207471883d3e0af28a920752975bb3b9650c97c70944bff7032ca18996ba8bba722347fb88fe141288f1c828d8f5dc5e061b165cb014ec86589614664ad7078be97d87f726a8ec609cffee187e536ab3dbb0d2d1edc9eca67f076796422a9686361a0f2dc202bda2a97ff2acd12717b98b0a18bd19c4b9d)))))),
(br 116
(pk 0 0 0x0)
(br 136
(pk 7 36 0x19a48f7bff525766fa12b7b996af8d3a55b2a866b182237a9fa3226c94b610d4d79bd25a32dbe8b8d3b992bb4ab425526f82261c4e143f3f9dd9e0fa13a7f20ee8713db5d0042a9be3f144292a79fe821346677495789299832e9245987a4e2ca45d8a2bed3caf16bd1419154f493fb3cf63e276b21e720cfbc653f032e80dfc4e2be53dd43e9f5bde330e33f7)
(br 138
(pk 6 24 0x259c930fbb40eef469f651d0d24a5dd4270d86d27f317d1fc4cc7dc92bdeded67b19a7cfe1aa110c37b87c7ab3ce210a4337)
(br 134
(pk 7 37 0x137167001732332764e61356f469e48a7b7d13caecdafd3904844c3895693143f2ec19c97b3d33abc2915f2da1237733dd487a3e45cf248320a44ce916248ae99fb3d22770f9059c4ed7a4738ad73e139046ad662a930fe4966ac881b08d53ed62efa5b31457f)
(br 132
(pk 7 30 0x6b58498bb54747af6461a1386ec85b72a2a7b2c509cb11fa9edfc03930a24a5d3bb923bc82f33d829cb9b540b942eb45a7a6f52cbb11fd138dd9cf63a99e77d73393f9be37920664f248ede412294beccb6830bb273b73a00a49959d44759f8501e9e035785db7ab796c823d4243753be7acc37a662ecb25a470a4aeca2df67b8acde585ccaf69e5b20e9)
(br 126
(pk 5 20 0x4713737b44f11a12c6415bc3f29e378cc4e5b317f8c749dc3b6637)
(br 124
(pk 6 22 0x1d4feef39c940d85d36aacd13d228939c32389919ca896a589c61c8e06862684822692748ba8cd66ff234b1a7b2db4a94666fb997f905453e0631ea5ad559869d)
(br 118
(pk 7 30 0x61ca94169064e649a6bb07f2969e7b372a54f0fc275d53f464deb3f424d3d88c4183e419109ede332c60dc23246f212b608e5db2da89ec4a58cb2935263e4f7661d0660e894658c6f21b7c861195676194d41d95db2da84b6b84fc2a9bd2c653c5d9bfcca9f96c4ef60662a909e3291208dde46fd9b485)
(pk 9 40 0x3d1d069525c6ecafa621ea95ff985cfe051a3a5a263f398e8689be8ba27f78c40753e4eed7148257b387f751d0d0f81b582b12c60510589fd2fc9cc983515e4293301829bcba1d33b179271bad84e77a330ef47c0c1f33139877708960937c61ea44fe46f84c180ccce6b1e9e4250e7c48ae7ed62ed2519a7d5261cf41d96fe371ac9b9aa5142c9076245dad15b7dbb2d0236fe9eaf21e2b04b2da63e461da68c525bd05fcd4bd8ce297d34d6b19de8de7909eb06b78e65de9bd53f7718a4c56523be7e05563191dd4f1dc7e22f39f0072c5daaa7fa798ad9cdad74a7fd3807cdac5d9be6bb62ae9a92d3d3e5d2bc7c1f1bde5253e89651d271ad89cb38decaa69a2ecaf69e5b4f9632e9e806e9ca787fcc3e27314949545ad2d69c82c742a112798feb63d4b1d1fd1c0614e61f715498b7c92ee5a5d01eb1390dcf38fe83a47b96f261ca6214623e289e77a3d1a73109d4d1895eee5d198dc15a6cce6d6131afaa2723a0ded6a8fe58d147ba4af0aaceca5ad3c3e77389bbd6ea03a094d14c382b3b117229b9cc0e3a1acf0c1f9d41963331c5043e53da4b18de372721bcae9e6cc976f91))))))))),
(br 138
(pk 7 23 0x173a8aeafa46f29f1aacc850d949629ad651d7b59b916e90d1749b584cdc8a5a966f594d0ed13cfef77b1a91243de409ba761f0d0d5c96b4ba9bb26fa39e22cc3ce0db91e9043c4fc521616523313b85)
(br 136
(pk 7 20 0xf7ef591b6d67a8a1913cd945ca61981b58abf9dfefa0f6536650df30cd4551a7d9d2dc88cd39def6f0dc533becec87dac2037bbc919441ef2d569ff436730c530973ecb1a7b3da3b8a8b3bdc34064d852ce50fa893f584ba30fa45e8aeccafc14c3ede59e51239b33fb4f79d86a1ad)
(br 132
(pk 8 28 0x1d5ed9ccfde1f1d16e1309b0d1cbde780d642f7e39e62d470696bab99047cc5434b7d1b8bc269eddf143eb513069baded3d7e23cfcc20c1f2f06b9f93c93ad9cde46c5dd472ce3bec7b8b9e0ab0286fa962bee9d0920ade1f1b8bccc8a73f614ce964b3606b57682a1be9199dcc984fc8dd9f24933e674edaa4347529648ab61b2c96edefa5321b921bb9bb1f398375208bd0924dd971b7686ba915691caf69ec2395b7d0bf320b3ccf7e49f29f5bc5e77d2b3)
(br 131
(pk 7 22 0x21fb91a957ecf75173fcdcb61bb16b1b3dfe84df4754ad637de7d71ce6743310781a24288deed68e0bf8a882f934e138cb3a636e27be1514b1b84e180fbc4eff455294d9c5dae446227030dff9056f6748b883dee51c2671bbfcf4a39e477959f3)
(br 123
(pk 6 20 0x24545ec8992936ab3da85d4c8efaca966ef584fcb091b3cb513b3be94d84eecf720ab343)
(pk 9 32 0x123ac6e536169437d17036507b3dfe43051d6776bfd95af98b2f7666d3b7b898b54fe5211ff9acc5ecf6b3176b0be8b9ac5c84f19835e4aa592d73a017d6a894b0bdd0e59afbcd60ce7d307945cceeec89e5b133de7298db2bfd9e5907b999e190d9e894754ce8ef70159618b3f5de06371717a5b58983d9f6a676b29bb48e365973510340bcbfc1ef7678bc5398bc0243e999d08e65d95ad2cec48ce6c75ac3bed00a8abb54a4e6a61bfa1b8d794645585e53b137791f8994f76a91339335ffa2447ed33fd67a0119755ea84e1923c5ee96a25285fad9e474b3a132ec209e027ffd5491d9d220f7ba5a76252dda011744a8b0a1f4d67d4364163d4540a27d85b46e9fd6ea2e420f2c9efddfe17a248fd5ab286f9945aa92471792a85eb2ff654b52c33aa1a94fe91255496b448e91d2ce7f7396aa26bf6e3de73cf3cbbdd40dee9f1707b8bb5ed2dcc990dac7aa571759d9cf0f64e6a296fab5598bd4a4b26476b714649037174cba629f7b792991d9c6d0cee1be6421bd984e94e6fe2396c2ef4892d66e2743acf529fc4c8d22e2b5779f73a0b2bab9)))))),
(br 138
(pk 6 36 0x7b8de0278b5dccb4f1010a4df2250122c79484fcd354fc9704a2789aa90deb6848e4f457c412722850d47c5b333b86f0f33cf86724425b7ba7d536f1b9d6fd667f22b1)
(br 134
(pk 7 34 0x1e832fa02585cd9dcca28d399dcc2a7e4a32089be6135424ce08a7e0915f249b90492b67f07a7f058a268d594a0967e3769f4fc4b0a77652d4d7a128ad681038af8bb2d8dc5c9c920ce672ce591eb122d480b15870f9c40b1258d7e9206ca3313a2969c8b6c47f1f9119f9316ba7cfe8480087d4fd04aa45d98737cbc1ecf)
(br 136
(pk 8 40 0x3a68fb3a76e61aef51a7e777d2bc197bd012379054ae644ce59fa19f51b4f171043e5a5e288fba832e2ef7d1bcdf17669a956c55ac5cdea9fb3f549745ffe07dd4b5e84b6b8097329af37d2acde8bb53f67ea92eff8f41917cb0bfb56f2d97f9e457f0bd16045d452bc827f5f8de8146504cf93e1e920e6a22e865b69e1f825076ff67e81a7f1906018f4191762f012268de5b0fa7e9f8b96aa4c3a04efee3fcdf1f4659553e38cffb94d6783c82774927)
(br 132
(pk 6 29 0x77865962a848523d1b42d56703964ba5b0c3e72149fdc46d848dcc2153061b7313232e43a2393b1436b60d81b9bf20ade3717a7d9eb3)
(pk 9 38 0x594b652eb55da9f109b32878dc5e52c9ce3e42dd8f4ee5d49582cfe3707957d808bd2d1d3b248bdd41c8943b03a76556ddb2f7bea8afd840cc3fe25d1462e5a864108d0ffc66a54b71452d03753ff58ba7dde7f079dcc4e9c57e2ed45deb789a89e9f409887cfe771eb5d99de2edb4c52554987456caec8741d45663686c2fa5aeace3d17fbb3c4c5f9b176a9744eb79dc6e7f2dbabebb4b45ecf0794d150c46262f1b1df72fd27bcf7620a9f224ff3662f723e728cb01f08d16c6cbf2e61d523d3fa4aa5436aacdd59da78dc8e5afa26ca461ae4622713447afc43953ed51ba49df127f0ef118f509d3ee2ea0e75f72fc4e1fff3a82fd3ebdc4e92e2ff1b9701cb6664504ffe6d9482eaed3fb55ee9f32b11d170b6c78913f7381e0603fa3722ff9ee8207cfbb4c469c40c59ffb30d8e86e7b5f30b187a6e413fb9869683207a762a036f8fe2974d412269f6292e48821969e89e01b0e665b0cc7cba2df7138bc11562a2edee58c478de804b23d657fbb4e45d8524e674359c5efa5a2751754b865f87deeaf34f1e96c6e41450fb10ebdedeb391))))),
(br 129
(pk 7 27 0x10ec4a48e55f3aed3b317b81d1203b881bdd44e8e32d05ba6239376b08b9a492b12c81b3d660a2f528b898d38a885e35ee262f0086dac37762cd09881d8798148ee6db32c1656bb76336240b4a7f28080f445c4d852d250d86455fa94feed178b828d40d123686e66e73b514777f41d07ca1aad39)
(br 134
(pk 7 20 0x136509ad733ee702e95fa89861a59cd2d957e515a8a2d2e7317fb2273cf33a4cf9ccdce6ca96fa03e123bdbbd3eb7bcb5b3d883910abf6b674b757d44f1989d9ef235311b87ea4d6ce5e0f39)
(br 124
(pk 7 25 0x78e5ba647517d3c79cb4ce8502c27d7f49391317a7cc5660f1465819aa4c0e471a7d2d7b13039cb29a6fc17ce6cc2baf1882ee43067d7f0799ce9d1131acd0681ddafa2ecb22ff0967f07f6eab317390d3a171b59a7cc5fe03d501e9238b7de7fb3df9de1e1a0d23b058dbbf0f3)
(pk 9 36 0x730f171294faccaaf3a592ccf0092f8b3cb2dd8beb3fdace9ccdc731f1d92ff8d5bb3ba4a44cd515494fecf2551294c72ab1b8bdd41e3afa968e6bc2ca489bb66bfd82daa92bbd845dcd441cced2ca075117f19b40a76893a6fadb53b43b2d9dd120723b9a88365babfc6c9794ca747366bfc1a4d447a36ef2e4899ae6fef19ccd4ff490f05ceb9a5afecc0773424b370674c0722b42179966b91134483c89ea8a376782a4aa53768a92a25d729c466568bfcb3b19b84668324a5ceb82c47fa6ba24481f9bc62165353aa44b4b2f1b29d127c8bc82068abf4f828dd82d257d75652d1d714ec854a0f678d5e36135ae2f00fb3399f99dd2d223a23a4759225e1df20dc216eb6ec37a6677fa25aae6965a3b4a6b35c8f79cc1cfad6c2cac16ef039b25b9bf9cdacd6421ae65b9c71d6ca748f0eb9fb3ab38799eccffcf78d88279c66ad0b9b5fb554a0778dec073a96893109b3e528bbcbff63748acdfe3ace03457fb38bb2a8850b86c1ac9883f354287c75669f3120b48a1e61b0386a3c339)))),
(br 138
(pk 6 21 0x12739a8efee0faea3257915ee0cf78107dee813d1ee491bdc983c678af737b4f208358a27208f5ee068477b780ed7a4814503f2b32dec4fe37)
(br 136
(pk 8 43 0x12ffcccd88fad1937cb447c2f2137f9763e956379e4e545aec96aed9f91296bc193fdd38526bb22515f3bd17f3237c226158ca3049848099f2a86dbb170a4d6b81d444d44f29a37b152bb064b1a097fd3f07dbd0db28b96b57c894b5e34e5762be84bbf691dbb298bbeb6bc6d44110aa8c9aec89440418ea7ecfcdeb996552d78bb4ab2bb37cb1abc863f29f9e9ccbb40e0894d1354fd13c8e36c54de95ecfd048f43f7faea040ff9cf3cdbcfe271be1fbf2103e4ebf3b8f49666f22f9208264c34253b1012bc57dd4ee660ca9f9b1c8eb78094645d9bef2cfd224e974e08a126fb990fc18e578bb3638d8f4923e69275bd85025d3bfb846661e2c924cd7e810789c8428b1b49be0f139dd09213fbc87abf1f7bc5)
(br 122
(pk 6 27 0xb4e98b5a1489af480fc9ac3c8c6dd41523a4f66603b064d76cfc360c11732f2817b87e420f13809ff24475eef6f2d6ba0fe78dc6a7f)
(br 132
(pk 8 35 0x926729b99186b5584c2b544f6745a868ed236b9e87fa90d8564ce2fdf14f61594932c26e7f6243f74d2cce4ed56d5513b92549867259617d731d2d239cc19f512272bb0a45d197bd4ec47ba6772d781c083f9f904f53de9e903a7817295e84170fe2da8724e0645810fc143eba73cf249894ba4fc8537b23a8b90fa58691beb4b9bcb282df9245ceef2d2bf5ab2a5bebf99cdc822f)
(br 124
(pk 6 20 0x67658b9ef9b096868a235cfe8360496662be0d5d7f92cecbbe71847fa86d9dec5dde15585d4a6b139931dd22845eb5)
(br 112
(pk 7 34 0x2583b7edf4ecde9890cc5ef28af91f95bdef48277ae9d8a87e310b2c1923a156caa8922525c31013bd056567e69ae991b157bd74d312718c08f41fffb3c6f879a7ae8c5abe58ddc1d7374c8dbe811bd9eff37a0a1fb151eabc1b96ff9235cb1d255ffa247c27735fa941e77496b8a65fa1335f30691)
(br 80
(pk 6 17 0x3ef2ff078ee6f248fcdf1e8bb3cdf90f485e8c924ecf04ffec4ff3137af27707abc6eb5)
(pk 9 32 0x1806e6590a4dfa43e73534965d9be44f0f09f9198bdad9f24926e620a7b172c6810d731d29a1ad4c595139cba3b9fc7f0f9cad4749c896f458cdc3415e42e727f3638b5c7a0c07243ae62eb505d211c7c1fe79e33eb63146b27051b9cc8dc158857f4b3f4646f69e1be4974e6d7e43a46ea5d4edde536b3afb0d86ba80977a894cb5ecfd9e8c8dea7e0cf4d0eac608b9909a89e3f49052f1186b9b39632e9de9887ccc6b51750aa07676a9a6831c7cba334537a58c6ecfc6f0645d9bef2921e0fd241ff8892e49d21ad65a7d05ce67960124e2279a49b92418bd94ff7e2886fa899bdff045deced5f17637172c65af052bb07c9d6acf4084fccb4f796551e9dcfe622f5fa0bfad469cb5d3c110d3df320d2be154af0fcb19bd67ee9c6f1763d37d7e5f82237831fc3504e7f406661767627b69315fb3c52e8352cdc1ad3fe3f81a2bfda78cc6e5d115fddc62277fa086fe9a649f6ff586f034969e2bb4140a32b521f316bddc577ec77a4e6f882064bcaa89efe037bbf35b9a2fd0ead0a13657d6b2c94dec5d4fcdeb6bc823d19b4bbcbabf2f91)))))))),
(br 136
(pk 8 34 0x4711dc86bdca65ab79c5a45dee893dad07885c8b776e66b1b8af19180e890df1731a0dff227ef4c231a7f4fa245c4dcdd5e311856796d1ec90a4bfdb6ba6a528047a1fb49ac1c1e876a52c88729cbc6cf2d7bbbc478e5188e8be9f78ba86cb1fed29f1a5a6f88d1dac23a32ec463e23c0bc6f682230d09fba94e53e2e592d6b78c149ce6f64b461a5b0c692ee2cad6f6faf196e7)
(br 130
(pk 7 31 0xb4e3a44aa7e34e8c87e1f3b91c6c35adee2f349309854908ffa1bcef2b37b1b88e23f5517d06e7338db58394dec36f675e4cf662fc50ce6131a36d6535135fd4ed7e62ef06721d0d77acc5e622ffe1d0d9bbf68053bd687623d4aea6bfa7d5959bbce45dee7b8d06d143964b67437339ca0d7b17208ebeb28dad)
(br 124
(pk 7 22 0x167cd9c8d452d84b46c07132d0a5d5cdd94b2ca77f48c6626ecba9fc1eb3a2dd8b5d40ee29637d343671a43a53dcfbfbd9dcdf0645d8cda497fe86929ca7c1e62365a1ab33a1d3bb2975669f61231317a95f5092c979df5a7bd95e621de23fadb0819ca1ba97e84724fc6b5)
(br 118
(pk 7 34 0x4e7658bd0485223c426c664e50d12b317255402dd918183c3b459d246eed7d67bbc4c073bced4697459c5c07c4372623471a1d536519e19c86b3dec84b33afa0fe6039cb2b76ed037d2af91a01255765decf177113c23d9d2303d635)
(br 122
(pk 6 30 0x2175e67bce7b231ab3c5cc4bb44baa123a121f8f5440ea920a32467c9de94d3bc08c52c6ae22e4e5a0fb898fd39cf80c3c42e44d44f1b9fc15a4ba33)
(br 112
(pk 8 29 0xa67d623cd66c0608d49ecb6742b3211f3026be99edbd27e29ef3f3b9edc4e53eca3ae65303bf74eca59e1f99c97ac758b3b111eec729a37b4f2e8523ae6813b9531462362d7392d88f0a404898eb995ed3c22730a05ca40a3f02f4e2ee7d3f39b5a335b39757ee9d6f1b1dc18554ab7bd69e37b2a9a69632bc5d9be9f679e9c5cd129f74d33f150a48a77a90ecb05031f0747c0c3ccf245e3aa25f4d35dae3ec0c363f29945dd9f96c829f651eade6a2e96c8279066531974ea212cdf90120c8d4a6812315f65206df228fc476f2a64a7c077e0a3df184d9d35e149dddea56787ce52c8dac75cc4fb1ca49731317653bbe94cb4b2473527)
(pk 9 27 0x9b986377160b602bf2382b08e877dbb203d643d2ed1cafd188e888c7595d91bb5a18d970dd45d46945ad95d9778daffef7bc60f71050d7a8ba661fadebf4ede5a5da75fa07218d653cda8b8ee7028e86ade1f94ddecf3fa7da588cfd45de4b5bf1d23919f73c6a11fec4319934fea91a8533e7c34460a35768dc35a419c5d435e46aa6397b7d2307e1988c46ad46f02d7ce29ac1319835a1a3abf1b7787512063313bcb8bc6373fbbdd435c86b94f6b5fa7b138504fc68a3ad6361a2e336503bead739d44efa8111eca2e1a2f3cad73e93381c5c34fed206c46ed89c9191dec0ccf3318e9019a9bbfa7d590386e35af9ad8b55a431a2d462ecb223bf1b2897068790fe9a4bdc447d6ef3e84f6a861f8b8d8dc5e070bf583cb5e21bb9ce7d432273a7cb26efbca6a51ca390c1dc48c35af99f5edac2da55f5111e3d233f81a7c1ee6c22fdacf9233eb7d0d6ec4ea2caef7b614f9fc0c8c46f18d5c594759c34b2e5a4c59e5d4323cb))))))),
(br 114
(pk 0 0 0x0)
(br 136
(pk 8 26 0x9f4ec7aff7b91c8d844d95ac662f717b78df41e060a5b349e5bbf6f72db3c8c93bbc293d937f84d654a1fa24f28df4e9f14378e59aa2f132303ffddaf19fe0a272e5fbdc8c6fa661ef434b1a44bdb8bc6d2ca7bbdcb3dc9c9636f71329aca767b86b41e87b29175be968bde379358fa19e34ffbce464ba466fda4af1387ef717bc76f1187ba57e9f7d6154b38bcb5ee1f78c1fcf167cb9)
(br 138
(pk 7 49 0xfe78a72855bad741d80edd8e2025af74d65213f4d787e89e154cedae2e969af1011334e0ffd8db5e8242962a268097bd464cfa46f40b4f5bcb669a0c9f52d04bde8090653e6c706396c1192a7e57975e48225e7452de6a1ac920b88f509ecdc3d067320620e915f424b69227f719fdb546d844d6f4129f2bcba0ca880969e37797b818de5b3310bdefccf660f)
(br 130
(pk 7 25 0x17721aff43670de49cfe9de0c93ec06f636fbac416b6a8bbd87da5e4986cfa0c2ccabb29ad3ded5281430b0d6a0c74ab448da09134af045095496da4d3247a1f7bbfde65925ff6f3559c8ef6c21aa917131487a4bdaed2ba7b8ccba5e4b69348f8cdee37b3)
(br 124
(pk 7 31 0x59390aa5d513ab78197ffed3caf3887b0be9687d3b6ab38af90496a2e22ea3424fb528634d2b61be4877993e931744c8d9df466b789ecd3e0d078d90f3bb474065d248d3ee3cc3a845eb5)
(br 112
(pk 8 38 0x3a6b4f0a4048cc88f6d7a1560c8808afa9fa25946f2c61949e7c3e353287c754ff3e52415bd525d412f29679d613847d61f1d977ec22d4fb0a18eb994ccf1366549da6736866a6d70c753f5fb0a7c4e173afa5ad7148c37c473bfcf033da240e1f9680f0c0caf35f953f2eb3d669f612373260f8786c4cb57e468969e1fa7cce6aa2860f1de98743e353d36bb58eb3d3f24352f)
(br 122
(pk 7 43 0x1474bebbcb5d34a6831ca7a78ff71236174daf4abb208dedaf03199ccaecb5c36e48278d2daec4ad5f53f16b8cc6f6d7ba6e9e065fa9ac30040bffe97dc54a3ecffce7d2658d5229aa574ff9560241a57d092042833063f03b04a76a56d7ba6904bbffcc89a89e3d13b3c0e375bd3e1f)
(br 118
(pk 7 31 0x7336024bab78bb995115f1ba12a9450d8f8eb5bd89b0953243f34a4aa482277b0fccc51bf1989cf752872c84adb3cf68646511ad637bde9635bcd34b6928c9784ed34fc962f0d6d7926a59e8a0d333df1133dad91c879c2f37b4b59044fe41f0f35898dd14b65d00174e2d7652a5779de8af87e3329a84afc183a3e0ff3456b030a35)
(pk 9 34 0x161818db081dc4b4cfccd8e44aef233bc36fcce7a27c9f32733a67d67144f1e9ce790ce59ca65914c4c29635f91c3a0c86b5a4d4ef7b03612d7d510d1d3df315f732d6cf2ea6bd9f829a4325c7783ee5f4350c16fdd342aa12659f0b4295f17e6b521ae96b67934462ef6a7ec2d29f055bdf6d41ac321fb5bc1b02675ac25d691d030d53ed61a2be07cc1f9681b5545844df457da53e5d0d726643173991e3323b292d1bc35dee9d85940c4d3fe42cc339137b197da1898de1ad2e64d43f231d1743d2ecf54828d6d4b5f24e1ea7cde2904af62a2f1e43ee62ee6429e4de15fccb4fcf0fcf60a419a8e5046e3339b3f0567a589de6fc60ab263a378d4bd6c548ebb512a094ab4d7832148ddcc0e9d8d895c45d00513d94ba70fc4d694fb3f7911758e8bb986a582b3c9c3c17ce43e6433ae25aa5235a835e65a46b5fa7317ef398333f9610de1ed66b5abd8e819186a1b0cb1e915ec8b9cb57eb5230fd2c3be5c43e1a0f72052f22b5918e8d5845eb54085b4b5ea2060fe646e5b67c9))))))))),
(br 121
(pk 8 35 0x11925235ad559a245d9ddaef7d653d9bbcf0cd46e5317a45ee7f3576accaf402556b781de4478ed8ba5123d3fa4403c8a4bb41a8baa948cba2f019aba51293ee515aff14cb8a79c2f5b1b8d28a25aa5b74c8585d52cf75a2f437b65669da42b7a2b8b2a881c34e5d5aa96d25d7b8e519f67cee7b3761f188c9d81ba6374956a9512537b6a90522cf05779fd959c930c91fa712f76da83586468ee6034b7b5a8b68b7675470dd4de376a7cedced517eb)
(br 136
(pk 8 25 0x6ca65f72319c6aa4b81e46e446cf0c331743e6491f6780deefef19ebda05e4144e3df391b8ba88fcd84b4e70c4bcaf1a483df48fd9cf64e64f977b0fbc968b59fc40c1bc0d8a8320259e9fa7ee9d13d52268cc8ff415e37bc509c6c0dbb397b431d926e9ed6cf7320f790fc5e2ffe3af1037b8bd95fea616ffa35e5ded6968caadf46d6f452382bb776037f29bc6d511b967a7cb585d45dcd9e883e9f208de58dabe53412f20f652cfc362026f552f3145e8606f1a1)
(br 130
(pk 7 22 0x31433b274ee0717391ce57d2d3e8ee77f8dce634077f9ece86b38db2be8beb028ea014946f79711b44bb2b517288d757d2d653598996d5f73cbea96cea97d657f9c91cbab7afc0e7f1d1b0d0fd0d25ee5e6b7b7940904ee271ee58fb39c8f4661fa1bfc6ef7b3)
(br 124
(pk 7 22 0x4b10f52337cb50c5ce5256717a8be85564781df59d0c6b28743a8fde51372f89d230fbdb389c7792b799ccda50d94ecf79a604e2c443aa65ebe31740d25a502ea2f209fd660fc27b9f0b83dedd4a65b5f87abfef2349617de6b5)
(pk 9 34 0x2fceb8a25d5a48dbb0794d662f1bbb52567bbc6df544402077da2ef2e96d12d54edbb528b8d077a8dd2d13c4d230d1e65d16917eb1aff969ee1b28f4ee7f0d4e2743bec2ee28c5eb32177ba91c42f1e50d720f9acd81c82d257783ca6d2ff65497650c5cdd9bb2e1e90a6387e7f1792ac494da44394360e6a4521729d8696be81489ed2d03bca95de3f9a8d8bb5a5916013ee93bdcf8c62928a07b5225f4b56a1bd217534085fbd2cfbdaca92ffe23b9dadda0f67b553e4117a294c8eeafa89426bff0fa4a18c5fe34cfd910e5027ce85240e1a6a3fc1dace92516d4b51d497f9e919ad2decc5aa77491ea7cfeea5b1b1aad59e88cfadf7c66745370875d996dbc033ad2351cad517b5ab76460a4776a5b2b5bee11ee25ded2e2170ace4f87a8b0be99cdc7de20f1bb4f2bc15a502eeea1a45692bd7efe4517353bc6a2e16d691386a7a1ef151750d67c9599159da589d59c5c1fd28923bbc2e15ec6ab35b1ce51c988ba486beb8ba9164a0ff3c3e766cc1e35ff3bded9e9f2fc9c15aa0fc307975f44fc3ce6753338d57e7a46676244bb8cf89a5226cd0b5f3))))),
(br 138
(pk 7 39 0x1933f8a9f5bc6645a9228fc425b5d09bb8f5c8980edd350ab063bb1d0769af064af34d53f7b187e13f363809412b7974291a8af912a12334faa4dc57fb9c4b6ca4a6ba77d7b5154a278f56f4fbca08eae4eea2faf69f208f46e336b0d06b327d15ac66b3792bf49ee46c2f65b654f9c898f40c8946ea97f0b9efedd9450d599128cdac6ec48a4214437e0f)
(br 136
(pk 8 35 0x4be25c04b56481afc18e2491acb583d4acfa4bf5b4d79a604330cb080ddc6f632ca5ccba737d13c93e482615d34e79fcbf268debca134dbc61bf8a2eb9a95add59d7e002c241134fe3d44f3dc50d7d392bd026906cf4907cf97ffe43650d6b2d2f34beb09c9fc5ded0cd2775aceea2edbd522ff7194ae84fdd359540050916ba5595e5b69ea7e824ee26aa4fe3bfbbaa8ade512f7fafd9e9f1ea040c1e1121b3869e483d159eff19822f2bf6b27)
(br 132
(pk 8 42 0x4fdad4df9d8da946793da6eefd35e14bb1ced490c91422849a5fc9dc1219f9464ed795b230d2d1a648cfe97e7f7da7e3bd37d049fd6a57ccf2ca22686fa6f47e0d492bb2d5fca69a68aeccc3f6937acfd0915f79a922b39c868987e965afacfcdef3222f377355da733242953f464352df4bff2a93b96dd8e4e1ce979d3c09e5c9b7b3cb59f11868e8d9dd955e5943f2d670a57904ed0fd04b1529416283f0c9bd09e7d8952487cc90fe8afb4f67ea95bc77939bd6255bdd5f4a6d5f1a76d77322bea969ec2292d2d915dc8257a1179741a6eb3)
(br 126
(pk 5 23 0x548bffcc457d0965277a815bc6e26535d3acc3f1ea7cee7f695f89c6f94d529f5fa1)
(br 124
(pk 8 33 0x777d672d20b2898b91bbcd2e25791f309e958441063555e0cb7a13d4a442c8f5b5c04832a90fdaa829da5ba8686dbd08093a4584b7e920455258bb3aa632c4c74f4b25bf809065f51239d515f0b2ef521f81c4050277a26ce4bb7ba974df48b0f322bcfbcc89bdbd8daa6d7eb5c6f56aa5d44558327aec57c4050913c93a8d80906502b7a45f59ecce63d354ea5919de98b487569bd490f177fc3a1a916959ad8356627330e83d22841ab79fc3f09879196525fe5eb5)
(br 118
(pk 6 18 0x17e66f22f6b1af686c237f99e49cf32228eecdf1bfe5d3457d244e42a9209d2fcdc911baa4b6c2f21fc5228cd4fd192148a9a79b3245ec110fc57cb684a4918bd6614b7b1)
(br 112
(pk 6 30 0x323408b5c004193b83d194ab37c82ca5d3b08f552cfd666f54fd2d2467f60627acb474d65b0fe28e60c28a9e65d4933bd974efac0efc32b7f995f3e91)
(pk 9 37 0x75adcce435fcdf37a7a1548d13c363f135f535ebf32a4a2efa849197f3e8d6b319f0367d7e292fd3e144ffb5a93052679f44f0650c1e2684e7e1bdcfccfefd827852825027f370bad4c46ea7e13e57702f7e7f1b86828af8998a1313521d736b1b89830dc1398ece379f363bb5bb7d1a76d7a6bc37bf6522beb79be06359bb2ab3bd8db5e6f80083c57c4edafabe8491297ece1901d4829996a0020ba48485ea4efe62904ba578bca259030befca7fa5025d0539b7c4d34c51999dcd9fa08dc4c2f3d34da8af1f8111b93ad8348cb40785cc89dda9f1b4b175fb2abc8e83bc52cb48c35c945f7580c3c5a93b5bc94d0c1ed21b1a6be2725a7d2e3b9c3ace2fa933aa406ee275abbc1e3b85794fb8b5f3920de29cc8d8e9689b151bbbafcbfb537d023d2092d884cd6820ca09492a46a296de57e0cba03625d26b1731134095e3141737b01f920eddc29e45ae3d01d4a2975a4b614a094099834c50c0e6f457caed09548f5d38cdde2e926f8356c825d67e1fafcbc0ddab13b8525d69064b6bf451b93c880e3379b3)))))))),
(br 136
(pk 8 36 0x5d408afb4fd2e66992e9c110fde32303e2b596d7ecf790df534854fbe908bcfe6a85c6b596955bb48efbc45bec23bcb97dca6af785eef7138a14fb0bd8f994841c3d77bb595adf5ef38d2b46c8ddece422f7d0d156d5f74ee64ff44471b2351652070511f289bdbdc85f5e30617236789de6199f9475bbc5ecae21981e004ba7acf3f835e06bd08d7460916ac88c7e07d2bcbb50ca7e46867f1987fd88c9c4c35d5f65859462ceab46bc4d845df40dec141f697782822e9ac542da55f2707baba607ff)
(br 130
(pk 8 21 0x653bacce14feb78ddcc3403e6cac21b0cca86ef2701c921fb2d01b09c968dc4e4c62ce26b61d218d2d65036ab38980e1bfdb0a4a9d86eb21bdaa417fe59ad9c0ef6f2271b0d3316b386a1970eb58687e866992ca5d39be657bb7afcd227eeff779784dacefe6f6373983869ccb8da184e2e6b3a1bfe0d72175a1397d4ff7b7519b48d9646ef7b37d)
(br 124
(pk 7 24 0x7a4bdff8b99ddfa5f59584e48d44b45e96e27fd173c2e246695b0bd4c0f3303e4986fce64e51237759a5a189be8d39bf9d4182fcc8ce4b6761b7513b283cc5de96471d997ec0636caf6ee72231a5a742eca96b3237d1789a9584a6069f427117289b674365239c7dbbd02fa72627dea652738ac8ee06ceef4b21693d3e8f88e4fc6b5)
(br 118
(pk 7 31 0xebb2230745199044766d2d511e50eeec86cb4a1d6272eaf20f177d67768dd9eef133b5c4e28dbb77b559c4d0c5e474b7d1a1d03833aa98ef1aea5303170f94b66f659211d2ce1be8c46da5de6fba63a377d49ce210fe6433b39cb22646e262d29281c5e96145f8fba82a4a2f6ed9e371376b552d25a5d9230d7d67d635)
(pk 9 43 0x37646b539f527d642e6dde06d65123ad611b8b50dd5d3601398786ae6caed23171d398d6b069ba1f4ccacf4313b596a883996fde334b1713a63a0cee0778c6f651ea19aa278afa122689c866d456a0f2d7c86a8ed2629f30b2b8b4ad48f3ce63e370e8d5fc47ef750d7232c30798ad4744ef191b8b5bbd44b7dc54b17b39cc5dad94746e3d1aa012d4b18544479d015a962d461ae64ce67363aace60d620ebf7b78c5e7b199ccdad45cc44f39cdd52dec9c3d3f8d868b8e919be16d2afbb2594567b2b081f15b0b526463a1aec88e87ccb50f180f33673f6d7148a1594c52c6e2f5bd9ea4461a8dba82a1bbf9bb21da25b1b9cd0c684c8e58356b58e36a5e392df190fd84c270c6ddaef6b73717bce43135967c97d1ccda7d5255681617b23755f975e4c4403ad0c6aef5f836ec1e377cdadde3a4794e79e1b09eb4fbab3c76586a5e7b4b13f18759ea52311e06caf19be27402928d7a455aac665d321932d6b8a436b3107517d714235e773b3))))),
(br 138
(pk 6 27 0x36fa1bdb8ba71aaa40d0a122687c7a7f177dc7ffa2beb79eeee7bb133df8dc6fd99ee7c660a0f69)
(br 136
(pk 8 44 0xbf09b594d4aca2f39018d25a311f337c077e3e03877f7e66ea98e65218ee26bb2bb2d7a12d60fa9a0feabd8dda1995f4085522537c0c5ed5f732caacfd4fcdea33fe40973fd7e5766f4b5da2efae296e9c8942a880b2ab6bb57d94b3f4640d254fd023f4ab0cd04bf5b249bc815d2109b9e198781e073eb781aba1f4fadfee03234b40b2a320f37c073e4f9327d696cd760aff67adfa40f7f)
(br 130
(pk 8 35 0xb6f6862d7012c4a44aef6d7b6ba6bd949047ac55d39beb509fa04865b0394dcdde2edaec4e657c37e90fc088f47cd3d5527336f18fb8e3aecc1fff1be1fbf06f5b9afcbfb50a43f0d9231596d26f9046626b53da1a9fa329608b995997769a6fcd3ffe4ca727b970639ee827bfb25b6392cf5d45ebf690bda8b50744868bce46ea42f923bbd8125a8fc86191bbf8576df0646f44b898b480965567ec13cfe1fa5585)
(br 124
(pk 6 15 0x3fc5ce70cb51a240dc45ee6317f4303c98d18919696c5eff3d2040cba5944bb531daab374e58c42f4a3323869c8b345de6fbd969d189067cb342b5)
(br 118
(pk 7 29 0x5139311746caed7d6713778dc3f6783a4aef4650c57d091bd9cb6371789bea58bba98b3c2fe4bf178db3babcacd1c636f33f19bcc91db459dde2637a91a6dbec2efb651377b3a9457dcc84fc5cde87ebf67e412dbcacc6f76b3c0d086dde37acc6e3a2ecf397d0d07c6f6277b3fdf33a8dca28d2d020d59651d6a9056f67947496c2f67c917d635)
(pk 9 45 0x17eface5af60c71a73405ec613f134ef5d34d8edaf044032689ebf6773770fd02c54bfa91ddc47ce6d67a3bd0e813d477232e3bd7310176babe968bf325fb7c777f04fc6dd347a89e37afdec61f3503fecdf4b0386918b8de7f0fc28404143c6e2f0debf1787e06ed4b37d8a8f4fe35b5924167acd19315bca25a3a2e1f8682b5ad48273cfe6b35b11a8ead738470f73b10fc6f5f8182898d63218eb5fbdb6b9c8e819be1f231a89d3f11b389ad40d9e2e63a47f796791bdbbc0c6a3739e6b35b3dad4df9f3151ab4acd741f2c94dde47065aa897bd29a02552bf6551a86fa7e5765b0d419046fa5919bd1bcb602413d60c17c87e1d92030a5de96f3d0eb5ae83646b3650fc1526a5e43cce2677aa507eccb5ac3f2da48f4bb027b232996db5eca41ee9c6f37a14e78146f2094d0fc6a92a94083d9e3dcfc5fb7c74167c352f420bad5d44dccf7acf2e634c556a825090d5f8ded39c0a1f24ba413167acd6f33)))))),
(br 136
(pk 8 28 0xd28976b08478bf1735113678343ce52c0e55f37c89714b6973654fb59de5de333bbb3c5b51485e5fe0a3664a67d0d11f99ce885f3a252ce296cfaccea2477944b2b9bc6b26c79962619b903965da6a8d25eb5bc5df48e8cca969f768bbebb226cf17a4a8bc90a2bfcabe0a16d736b29f4c4719a7d2c5d9e928bdd59de32d8616e327699a589bdd95ac334b239757ea2d68a9fd219b58f9a42817fc3f299fde3063ce56b4923736783c5d364b0a57e06845b14e2825b16bb9e73b0bfcb2f1fb)
(br 130
(pk 8 21 0x16a2613431a7dd60df765179cdf594d9afd9c9adedeee6867274131ab37d5a6b7fa29dd122f67599b994f7cc5ed61ace5ca9050be71eb4a32a7e1d060fe285c22579cd6c6e77179bb17d6778fb10dbdd440e1be2d55985d97385cdcd5ef2d0b8d3df975431397cdc44d941b2da4e61bd903612078020f9073f23aa5de4b31d603b4964b8ff2496513a1a862614722ed77e1d5310435e4eeea66fa6b0d437bd9e1)
(br 124
(pk 7 24 0xf4e70d9ce5f52513232d4b179ff55f58566ff7574ce6c5dac050d2c6c2de10739e71aa21b4952cff3ef667473d8d9ee58b86969d33b088f44b8bb4c544e44cfe46962efa2fef11bdb2b881a7d092d240d6f692ab5128c085d899f55c42eceb27167173d33a109d956cd23e13afccc4fc6b5)
(br 118
(pk 7 28 0x7b616959afd2c3a8d0cad744875c8460ef404ad73152da9dac89674d877ab55d976be8bb8b38dc1ecf131d32eced507be88c98ea58d069d9cee2eaf67b42595f8bacf98ca75254b09fd8bca28d9c96349713c964d01ea85f191725e9d635)
(br 112
(pk 7 24 0x39728c0dbb67acdb6adbb45daa86477537dec1b3ad52c91d0d7eb3713117e62d930b8db3c75e3135a1acb219cf6426ca145a97ac62470fa183e6a962d654edde4775f61aadea90396447bca59b3ddf83dab9c352f)
(pk 9 29 0x1d3e345a53e62fa7f77b3c350c746c8e7b5a85d6b2bc6612647433fbebbc6e1ae5d96a9efa8ca4d0c284cb758146e3e78ce26ccb6af277053ead0387cd6c55226862e778d98898d3a8b91de47ad51b2d390f9a8dc77382f9c753ecf1b82a18687df5aefc0d350fb28e8dba8dda4c53ef1f68748ee2a2d5650be71cbb99c7c0f590d59eeb7ec207fc589debf8667370d06b3fd6be7152c5e132d59eb48c477e47778ddaa7b23962f09c6e07accad7d426b50a613a1a6222fb315a8e9b6eb1b92f7678ccc3d1983b54341bf4371987c6dd95a9893e73bd45f4c4346e3303b5f3035c969d738c49c35ef0697b59156a5b9e670a0697a566b6072d5a98518b96a6e5adbc46a6f2432f7b750d65932c83de337d3e36bf691d0b85cd45eef710d72473d8dc4d3e2f07b156965a1bd291546bc8ae4c04691df4b5e23b9c27da1b01c6cb8dc35ce477d0d07b8f367c9)))))),
(br 112
(pk 0 0 0x0)
(br 134
(pk 7 24 0xc3c4264e6135456b38ad33cb1de06486b3e20498d8d3b9a7c667a372287a677e67eaf6784ecf1aa0417c84c9f8ba4826773625f8287c7a815d0321735412471b2d7b9967bdebca189bea582904af0f98a06a4620a27175fc88ee5e0f)
(br 136
(pk 7 26 0x3fc2f657d2d78661e6dedde17df83e368c46832dd482ca722686fa534ef45cee8249cb50219ae97e5d7f07d6c417b513bb9868d38090794d84268d527ff219e7bc6258f9767c5bd203f4904fe7709d4d25abd3e5af64b5d0fc3e78c4f7e01266848afaa45fee28bdbfc8d9f8fafc1e5b6913bc6140fdf8de0f19b4bcbc69f7bc5)
(br 130
(pk 8 42 0x7f8af9dc3f013c1901213c3178ee0c9c89daa8943529043f494a6bf71651717bf975f5521f6abf2e692a760723a008809a69dea9f8de08a12cfd022737a4154832d52d177d0121fa18ccbb66370cd5237c92584e75cc272efb0483ef6e63a2fde0ecb730d01d8de3317aa4bab3f724bc9fcba5acfd095987d6c2f08f74c2ab38b8222d77322f62a41392bc3f2d8dbdbfa4bcafc0e87d42f7b9be57bcb2942525d387dd44e7dff17d2736b53f40809ea91746466cec219adb109d026f85)
(br 124
(pk 7 23 0x1b860f0be7136aa7dc5feb33965612340a8a587ffac2eaec91a94fa4cfb0cec95f2d9c694556bb83c37c5669d8cdbb44a95a502d5433911fabfcbf2e5a1a74737dd2ff2d59d499cdf1e89d7ef65aea3bc9409a47cd38467e33dbe91cef56653457c53419272083c3f2bcb59d5281626113312f)
(br 118
(pk 7 27 0xef679043ea226ea86ce46074b3bd17ba8f8220ca320248cc5cc9f49c6e31a7e3787e0f9887f15025fa08b3e4697e146623314b39757325f1188d45173a2373038d38bb3cdea09779889c0483e8296c21fa282d483e3a1aba513a72f5816cc1e35)
(br 90
(pk 7 27 0x73925dad844e07e191dc83f191cf4ce687949f729dc77579cc8b9cbaa53bd1d656b5333cb39a333f8c0a464c1f0a5d35954eea9f2338f9785f027337cf467925b4b792ea05ac8e26f195e2f1ebf9cd145e3d6231730fa094a2f670f9bf7e45cf09de792f2c55d348e1f6b17afe7c9f0f)
(pk 9 36 0x3ace3e7f3d9ab0c6c348c3e1f9a8af99c3f620d78c4ee9a143507c6a1ad692be9fd0915fa7fcc494d457d097578ccc356719bc6e6ee3df3cf03f3b9ab3f1bc57cfe84989bd0d232e1bc666fbc66e1c89c7c6a333bb3cc7cc52095e2f131e9ecf66af18227f6ab1b453105e75e3131b919886b90fed7ed14c46e1a5a2e3a45f1bee70ebc682131d23a58691e78cefe2f1abc6cf1f8d76f18504cbc6af18298b7c7f1c9aba77d0d2332b10fc3e331b82f307c6a378bbc66f8cd9e6237273d9c97437851e8dc824bc4ef1dfacd6c373f87bda196b59186bccde83fccbe8d8222be84bcb3f13c505678dd02412bc8be3599fc1e622f654b131ed4835733967e270d2ffe8b8a75314d346f793b8a7f9c40415c4ef594bcafdcdfc57d9e0f022c5e35984f0974d1b904af17898f4323ebd96975d34e39e0b14b2c54048328622f378daddf94e345662f4b1a898f67c963561231d03fc6679f74d79710b689c7a78cfe534af0fb548e369616d1eb8b09ece96be918dcb61ae43646f63b4467354b752d1bc350c8c1e4c1cc535053bbbd3e1a0f1b91dc5af9814bc549799c2a28d43ef18f46edf67c9)))))))),
(br 136
(pk 8 28 0x1aa25a9f199be5373671765794578d9ed60ad51c94468b39cb5aaef6536356fc1e5b7d03c689b582a306b3f6837fc69f7659d8e4726ceea27f8bbdc4c6829fdade30603f389b9b59181c0dffec337ba291a76ff779be1bbf67b0bdba8bd9de32d8611fbb2a7cd257d0207118cc18ff7e7bb4ced0cca5e1af19445ffe69654fe79959cb6928053b6b713fa891bb7c86c8de3030a65eb2c264b5ae25373390d76be8e5fc5e7b29cfbc6432e0deaef11e51b33ce70c82f19fdfe7a1b2c87912ea15ae94968903b3dd53e3623d24264bd61afbd935e73b447d1652c9ed0d093ed2f75f93e3f14274a4375652178cfe369f064b0d65ff32b947)
(br 130
(pk 7 20 0x136b5a96b9d95da3a0dc26b6117ea6b61514723f396b085f585c6b996af7ea670d1f0bdfacce61f5bc5cdc1bfe173ae72d7bc501dcce85c743595cda7338eb586a98334bf72f33ad4b5dac2faca8a3a03172c98bea8acf9c30eba89bbcfeca3759b5b9b0fb1a5cc68ebbc8ef67b96fa73ca65d532b92d59b39b)
(br 124
(pk 7 27 0x1f37567316561778bc4ce48c8ea2965a7a594b515f81974ee275992ffcd3f53b6027d5352bab761ef3430de73e931a65449cbe96a944d448e92bbd2cff3e1b21f3038b7d4e5448e1dd3e4ee3ecb434e875ec5c5ea5136503614fbea104c47cb3951437d0bad1b3ee718a4a04ba1175019c55e87c6b5)
(br 118
(pk 8 44 0x28fa4a55f5a774e5569db4b888f41214a59be056206f2c2b311eed89512ea03970bdc5c9666617e5517d136777b3c6eed07a484783c19ae83790fb3bb5f50cc463445eea963410fb3b147517072319b4acd95f5da3749712177a959e2f54a9966ea8939177d0d6167f31440becea5898689aeca4b491b3eb294347585f45e4751650693098388738c7bc1e96d7aa35)
(br 112
(pk 9 34 0x3629e22be849dcc4625ae2eb7a31a93980138c92d8de044c552f1c539b5bc60c57a28b6c69f9e31de49896c0055257e7e4516d8bc7191899f58e89e50198e5203e9c0c738f9053e32bcbb6f1cd891c6f7799fc63ad678c98c56c62eee9d94bea09c4db41ba6a9fb1554829bd209ecfd193c71594a4b59dcc59d9604ca53f0c8de413b95e063f24878765dc1fcdacbaf19e86ff139b1652e9c0dac1f661ee784577e657acc7a6f88f490378daefc67f378cbaf665ceef139f037123a62597b2d8182b0f3496b1f3b2891cf8c8ea57b2d1c9d6b1beca628c9e96d25048521f2719e1a94aad45c585ec3e779b1bea63bf29de6d4aa97bd40134d6254247e2df19ed6c87f453773983308d970dabc06537b8116cdf20429ddbb44b12be95e6f14c5e4847ce7771612bcb6f76f0296cf84ea5413396f507cf4d4352f)
(pk 9 33 0x219367b89657eb5602d5448db086e8c0e1aad7645a1e16dad1313d9d3881a8973c7f4a21aad804354377288eeb0bf57686535f62d2636d54fbe8557f433f7e327cdcf61e076b31171dce67bab28ba896b9c0c8df4ee03861a8538b10e8d45c8c1e634a43753ae752be94d2ead415fc6384e2621f376be7152c5e3d9d136b2333ed4966e19830cc4de7c61767bb92c5c26e46e4eed1cb3d444fa4354b7f2d5888f6d1ca596ea92c28e56bf5d434f6b5451d78cb2d64b2613dd8c4cc366e78cb8db7d988e9fdacefe426838c468e754b5fb9c1aadc27d0d5c8cdda2e7703b882b28dcc4caeafb9ce2342eb2d7cd66b616931b694eca6ea7f778d4863439b50d77bea33c61e232f3deb2c9d9137794daa0d786d648ae51af2396be9f44e24f7adc7384c8f09edd92cf69459d0d6a37053e8dc490f55daa5018d0f7891b0b5f367c9)))))),
(br 138
(pk 6 24 0x16ccaee9662f712fdc4e62fe1e8f84f48c4bfb1b40137dcca9fb28ba32b7ba822148de5b693522a110a0acc921e21459f2296c5c35a419012353facc1eca9662770a0637)
(br 134
(pk 7 36 0x4569ce3a23daa36e6962e13c887e817b1bb1dbb2d9ebeade2dbb922af6d72299a186784e60c4d0f8af0bbff93c8ee630226b4a09be37b3ecf1b99cfe2e1fb9a1a58ddecc5e4283c6a2f)
(br 136
(pk 8 43 0xcc0dacb5847d6f00e3e4e2683c3f3fd6d028a49232094c894ee0c765b4404b5e5b408b95d83d2ad140d9544e140392af679167c49590389ade5b12e4a7c18289a3d13b3dfe03b452083f49b5c2a83c66df00e4f3245422d3b32c0e03b679dd1496df1340ade5b3da083ce5848486897320f29bd8d005d3a05167c925b23e2cad3e7fdadbb6a969a0220283b4ab40a6bcd8e13f6d7b2a96bcee2d7e97d1735db0bde89dcc9be0a0c707b3c1946489404a2bcade4234e1fd487b2d74e6f4b5ec55d8e775bc0935db3ce67292090b3f2df9494f83c3f1e8184486013e4bc9227f7)
(br 132
(pk 7 25 0x215b26cea94ab65574eca43e924ede45347c9c6f13414b7c92cee62ef3a4433e37179e5fc279e678fc6fb3cee370fdc84e773d1a499c81709be2ee60c7135e5195bc6e0253e1487e2f03679dccc82b3)
(br 126
(pk 6 28 0x34baa59ad76d70aa0025765af137b134df4087e3d8fb4f93134ff9cd02af16cf43a5e7faa5091977599c4867cff379046e0f)
(br 116
(pk 6 21 0x3e91716248e70fe97f87e3aa9390ffe23e8c4c3a91866733118788c3efff7348ec91af38ef93dd043a846e9f)
(br 102
(pk 8 36 0x1d9779d3d91eb0d733387c1fbfc9b1441ca41f831b915fcff57613f09c3e376f5d38de1bc75cdb5c2abfd6c8b0277ff45363bdbb1ca696c3f609e03b2d79deb9935d8320244d07dddef46e7f74e13f1bcfb94866df92134974e08b99135148a3e9568c8de77032d89c6f9f92437ffd48ee848a42c05aa9dbbd2d0d85d903918e86877fd884c86346f3b8e9040c5f499dcc379b037b37c826b7381219f0e91a1a7dccb987e9af6d7819098abc21813b8de92965c59c4d37c3e965a62ca5894d53a1a3340113809065a7c9adc43c81b3)
(br 112
(pk 6 18 0x2339d8b08db886d181fca9566076744a7e4a67ff1193a48b203fb1b3a67316fbe968cec44dffac3ad627492095e3f2dfee91)
(br 122
(pk 5 15 0x25bffb9043e0600e74187ffef24b913fcf4df1b8f726cfa043d624b77)
(br 96
(pk 7 27 0x6bb8a3bd7d40a2c92d85510102232c5cee622adabe5b0aaca5d3a05d9626808c4de33c53123b5a32410639b1c2794e91889ea4e6628cabc0c698b3e3d94d1b3a4b1ae62cf11303f732b49887fc9d37bd626a2aeb2d9c5cb61fbbd25858a9eea4a623ce59472f7670d8a413de042744f9068d852825e45ae0c37a64462926e491a70f)
(br 108
(pk 6 44 0x33f3311665251da7ed61b15d8eef1729a59aedbd398f904f594a0ec6f3405ec613f0fd6f34d412154404895abe578d3b4bde8520f134df0667beef281)
(br 86
(pk 8 23 0x25c644733c512cb143f19aa5e40f5a453b236141214922756f670455324924d0e8379e9244dc1f0f39b5b2ade3767458133f036b36389a91063bc8992269d6c3d33867ac75ce49255211249342bc1ad87ab78e7c5ad6d883f14d88638af6916d8c0984a7f41e376f45b2e1d736b045cc89a7aed4fd02f222c9915bc6192b6313d2a4dc5cde3119a6bcf5daa4895190fc915b4513651779078dc9c48b141)
(pk 9 39 0x590ff48bea4ad56ef1369271f34d19917a76103e4edd80edda461a80244a8ca9f8d3b10011bc2ae5503104c422188981f2a86a0584290640c7e1d57bdd246e0f87a596c4902594a93f01d9c89ad5f7320c74883f145cb5e002064013241b296ec4d1762ae644eec76d78ccc418e6f1a6a4a00a93f41d96bc455bb1dabedae06810886322274126d646e2471b412cee6435de2e96ec76af880b2aa5595db3f37a8131454969ff53f0df6f019c58abc92df4646b1f491bc3c62711f5bfdcd66e5b77a3991f132c88096bc004aedef4d34191bd25ee01b7a621f3348829eb737321f8ebbc00523fe2e5af045044d0dfabe316f99fabc92d66e48dbc630215e661f0f24748d315ee6292911b93d483725cc739219063bb1d4fd19074321fb586a49a5cdac7e283e4d408a51f1b621de64096d0d6253362b6495791991098eb9a44b7ee4881eaf0607bdcb691088c4de3109c8a09acddfe7a48819be37aa4061f8a67f24af312df9))))))))))))),
(br 136
(pk 8 24 0xfa262e5303b986b0b2b5bc60f6790a2965e5fe7138eb73079cf2945648e6572752d6b42ef6778cd88e591b6549485f5449242e5daef6b46967339d286918bd9de32d4b861b7d17a957ec20c809691317657fa5bb5d5e30a73432949b29039cba91c140dfb7ed6425fff8efee5b4b3fbc60c92a241ed6265360203a3a1b99f4b502f74317cef191b0a5fb)
(br 130
(pk 8 22 0x13652d511b9dbcce634eace1b7e733a44b3ba81c35f759d40e5acace92d61a5d2c2676f31777b3a19dded94e4f675252dfd6a5c346f830bad7010dea913b7a4b3fad8352c4cffe5cc06897fa5c336bc82966bb811fe49026fad49a45064114096de73f3c8de0cad527496a6fa5ae907662ee176b7d733bdf9949be967f4ab578514468ebdbdd2cbc1a86ff0f96a58ddef66779c8e87ca6ed2c9dd0c1bc4144df45d952c531bd67bb8914182bc8bad43e86cb7e0d737bd992c6fde1)
(br 124
(pk 8 24 0x1d03712159a1b55948c5e26fa96471b6111c5e51fa62077fbaa18d8ea580db6b8a01c2ce340f5fb3a5b08dbfcc5a7b43bde764a2b65d3913239befa5a367673a58b4759d2d08eed262274b3df1a7c693d4fb2bebb03a181bfd856692b55ecdf3ddf83795d36ab086bfc0fa87a065e25a4ee623a4686b303617d768057ead997f94558b9bef62dae25b7de6b5)
(br 118
(pk 7 25 0x465b754531528bafc6e36cf677d13092d2ecd146dd89b550d9de5d469451c8614a623ca5117b08db3d662e2647ec11c6f3b2beb096c750b3ce4591aea80502f7cc63da672ca281d4527bd2cf6198e83768dd4fdf5d90d677789a922769234bd635)
(br 112
(pk 8 26 0x2c48dbaacdf46a27491323968b635ef18e66c928359a4bc646cf399e86c7c377e623ae427ac51563aca472d61711b597642e351b6b078e965c50fa6779ccd98bcacceef18990fe99758e86a53294dad3955bc989bbcae4fc29146d0c8f0e8d64a5a4487e76dafb9cee1f131723b55d3234511e3d656796dd4c5adc476de1a97a597e362f76a5b6d2cbb247052d6b070ebabb2d65a2f5f8dd1)
(pk 8 33 0x748d95e4fecf015696ea1afae2936a5aeacf174f82b6d402f2350d4b14e1bc649d68d7ba66f93768355a43f185ce986d4273e39fa7d80426f18eea8b428e7a9d31a03d62d09a31d0d67b582c98a451def59867e74bacd2dd584fefa1b7e1ead4c504d54952c750cdf311b6528ab74d62a5b45ec8924c8e864159b8afc8c6d2c74b7ecb214e245a93862f3cad9648e3ac5cad5779c90fe9267c86531ab3069b96ac4faf65c45b54086f122429c5865a372d975c5662ed5779cbaf8c26dd8bc4e4563ad2c78e2988781f78f5bab6d298dd6672961a866c77396a351d2d4b6aacc35d5c41c77ba91df5850dda536a95ae50144bc64c6a031ad64696071d2dd1189659c5c75ecf66a06ca0775599cf3)))))),
(br 138
(pk 6 17 0x3d9084cb692421ae4773731258b687dd1be96545ec3e2ed6333ba4868310a8dfb49ec366afa451f494fa58cc6e864bf724bdf4e75986f0f)
(br 118
(pk 8 36 0xf7490448e1f13bcb7617eca283d845e9129a1be91a8bb4c5959c6e379debbc4d9e1b24b45bb432dbbd223352b3b552c37f44c579197450d9bc8a6e0b9be48ef58b3de469d9231b87df5240c341ab2f2b31706e79c8a6b3e283ded879874344c5da519599bd09837b988de37450e93877da4466cfa91db442e51472c0cf674a3d3288785f5489536167b3eb07c1f72faf6d62ecf2d7b152fc7e08b99425856f65537cb78d97b3f4ab37aa7e8c96c6f779740da41ecd16fa913bbd197b974b6d26257bc9a6cd259e2f813381a29a68e87cba1d2f7bd1bd66914235)
(br 136
(pk 8 36 0x6c725ec54aed954b5eca5d397433bf7b867241f2706f13fbbfade0199c09ef3e25c9034f97e066f3dc8d6c066c9219548b30933bbadfa43dfeb5cfb990445d8447b5c825d132dadef6a91781b7c770f818fc9f0f904664d2a5083793a7c873dc59e92a95bb8cb6b965022d74ab00109fb2916659558aaa50967e6f46f035bdd389af7652e93fa48c9a72ff57cbf2027f3bc506fdc6692a90f)
(br 130
(pk 8 28 0x3b95e6f74d13477f2c559496bd894de8cc3f16bd4d5481b3f13ade1bd6c31579a6b2974d2d79deb15134aedd3832b787d894a6a0089d53a427f716b2c74b54aed1b87d845ca6c907c72655f71427b525e92d9a55e3be107c9a13737b174ab74d2d789a57b99044f6ee72a2c3ee920ff9037f2de434b5a7171a7397bb495ececaff026b1b87e26815bc3e5b490d316f9746f8eec4b65d0fdedee7f74e5e7b3586cb511b9cba968b87ef7b3)
(br 124
(pk 7 32 0x376746d0940a765791d129f778751a941da2e585f43b0c3bd43aba1d620f11d9b546f1ce52d67131dc77fa26eab3432891b1671a03cfecfa5eddeea9f6ab1df2acdc7992da4bcb342b5)
(br 122
(pk 5 17 0x388fafceef2621327365a3ad529a048ee39c4d4f83c6e1f8ccba7f69)
(br 112
(pk 8 38 0x6ae6274fd4a9af7b1b98e9a918b9bea511e5769af7b19389cd52c8cb4d37a77a2ea5716562ad5f0245ae4b3786bb5c0042a88096bc1f3bd77a7636afa00a0edec6956155b5c404aecb5f0237c184d9c6dacdef321aa9f88f6ab431bc8c6d2d95cc86f065af7bd2bb34da9424a9012110ddbc825b03b2c9d75240fcbcf2bce61b13d692d52d1d37a738be411e5812e9a9d8d0762d7732dae9560021546f6571044f66acf2bde73f2a47e549e519b79de96d89e4bc06dd93bcad643ce46393a6739ecbd9741f2f77)
(pk 9 38 0x36c29d9bd67e1f77ba91b91dfc9deb55d932e70d56a8be86994adec546f74d37acfc0cb8e4ffa41e0d9bd8834dc1b3e6937a37c24cfac448d4ffcca69bd134ef4bad61a3aea639e37c8d4af6d6b7a12771bd9f9bd4f8dcfe4c2dce6b2637b49dc8df4345d6f3f8fed33e6237272fcbf2698898fe28bdef482330af96f61a79d63ab5171bb99045a57e627b171ab548efa261b5ab53175653f8dc8c35c83eb5679fdac345e3f3d8ffadf52c6e9d87cb45c7435b55f866b5d39c69348d209dd887d7ecf7b1ab28c4dc0c66f2ef229fdde1fbcb3c6e1f19988ffd4ef4a689c35cb5f35b05323351bcfe75139fc983fcca13143f208196bcbff2793bdcf1b99c349a2d0374d2d79bd2bb134d350920822f220277a3767815a83c1fb1695bc5e33a93385f9a2babb4efc20253eb791cb6a57b42acd8ee9ae658a89a73f2535525a963ad6261f3991bc227f0ced4962ed2063789b09fc8ce47406e9ab5e6ee42604ce451a3ad6862e0f9cf31354afc669f271fd521e3767c9)))))))),
(br 136
(pk 8 35 0x12c7a1f652e65f5d38221f9a67d7e72c2cf21079fcd2eb140725d358abc626aa44e0d29b2afde34907a7fdcb21317495fa5945c909abf5ad18a28ede0d397fbabc69f2ef93dcbc269f7d17b3d14857ef20aed6b6544ad3dd95c525e738e2b59d953b6791d845de3232cfb0b9c85e7d9ec29626ea1af62f672d78e19adec8dc41fe53ddbc3447fa6527171bee4cbeef19eef1bc90749a53ef1bdc3c72a28aee695fb15288f999448cd3d921922e8cca2af3ba4bc67f0fbaa7c1484180d95aded64ca1aead22ef60fff10a2d299e19b)
(br 138
(pk 7 28 0x23031b7521258d92f081cfeeacaf635598dc4c7435c91436187ddefad2217645ca571d2fa273fbdbbc4dd46fc0902af01ddeea2ec4d26fdbc9242b62e8f8cfdddd4a5a86fad6eac4a8027f492d8f4ba42579be350f8cc6e9f7638deb379bf259dd0226a4ab31986fd9ed687c6e448781c5bc48e7b267bef1d2c882e54a7f75437d7be705)
(br 124
(pk 7 20 0x2a587a908bd7e2e86d226ed514b23392d1b1c4d94dd9402a530f374d0c3ff4dda16d2afa183c9bfc2f614662ce611b2d17838d491dc0c9dbfbbd94666596ff5291968e4b92c841eeaff1f294b247b3388d3ab5)
(br 112
(pk 8 33 0x741fffa294c1f6a9db945c7482929f084f6f8536f3dcecf634c73790e045be986e942e0fc8f154c86152cee6afab30318a3078ef3a72477d67314ff3008c4f3f201fd8d96ebd65a9dba68903b54ba726f50c8e0f6523d0facc3d3a0623f31705399a8354905a91f81fb31a9c88fc8f73f2cde46f7fb290fdd38520f9ac64b3315f2e9c6a1fb29a7e799f07c2967f9eaf029363a72e66bc27fc939cf9143eeecf03bf0e85dc8d8741d2c3a1ecf2fdbef2470eeb2d4fb3d101ce46a5e91)
(br 130
(pk 8 29 0x1feb35eda537d177b239c96a190c97e45c7a62d21f61031305b5359cbdbb5c4b50ce8260d0ca6d62e34622ecafa376b0de63ef123b28da1bd8b8c5dc2f6a77f92db496868ee1f8522df898dc9ce709d2bf21851ebdb38b96d1486eabf2725828fcca2eaf27627691489a1f16c3e0627f245373b837062692e189c1604e2f6e784e2741ae4d25e5a8bded26de3aeda72d5139dc4d17a0bf8872d7e1fbb44ef6ea7bf27b14b88cdfe37b31ce196868dbb5fe2f7d1d6734bfdef5835f5cd1)
(pk 9 29 0x5a8ea1fb2dab581bc93610d7d3dcf8d9883eea07170d778dde41e5afab5ce352e4777b2a041efa84a7d859e1a1b1f8dd9487dd3989475829341a67dae933dd40da5d9051b528b8dd3ea2b79896b55857efb0c72e2a2cf6b617d466965035ab09cb3cebec89860d0a449aae4b912e2d2fe46528bbab39ab5f38a4b7509e51b9c8e59e8cc434275a8a6c4346d2dac6e2f9cc2622f713a130d4b0a7b44b3c8ea52fc8a6a2e373bd29a2772750adb5de072c86b5f359ad837d6a2361b33f14b4edaad69fb53389dfc965c2e269d8ddf4d41ec2173a7b1d1b83df5aea43a87a4a20c722f462d6b74daa36895f8e8508f037782adece7b7d35716be6cf92311767acc8ddaa2071b4b1788cc50dde8a732cf9189b87e432f0d87882a9061b170199bb36635ece784149280c691b4a494daa96cacfacec94c1f17fb4339716923598b88c680ec41f360d03d280eeccb3a35ff)))))),
(br 110
(pk 0 0 0x0)
(br 138
(pk 7 24 0xe206613522e77d13099bfec06192340f9363ba76521fade77a3d69a2690ce59d02b794df5e47c036fa084c0e127b7710df9886f5fbd8eec4190ffb84d9cddbe8af70362ac13d3b1a0ed0ab36387e5b4257e69a26aa406ee0243f248b3eb3174df599254d311bafc9c84b6d216b0d2ea05457e96771385)
(br 132
(pk 8 40 0x1bb4986d56dacfd4548dda5314c1c74340fe513892399e5b0bc99ede13e2457722f509fe926125b16d685af260d9e7de64089cb8b6e6af1949579c148f14b6df014b7c6f2e9fceea2eace1a478ab5425c90c8c5d6a0677135cd6f6752bea5b3cfe413cdeb3f1f9cdd56ab796c4d859e7737a57969644d3d0de6e5acf90c56641c08529f1692ae0531dd9363964a694bb681dd34193bd204521f464eecf141f6f46fabc778499fdbc7a5b1bdf50885045eb3)
(br 136
(pk 7 34 0x6cb260a592593baa882ab95bc0046fe5507dbd2d7a12378d396fcafc84ffa925c93fa04caee1f9fe771bc525798a9be5e76952f23f9f82659613fade5b7f9bd53fca45e57b3f46552bf5d1be178698e1f9f1e919063b8de722d740a559bd67e024af06482eab787c5e9f4903f7)
(br 126
(pk 6 20 0xbf225652379bd67e1f9fd6f3b89d3e17e3e770669f87b527f13bdad44d8a5b1b8eae2369f8be41f62411785ef3fe73b3)
(br 118
(pk 7 33 0x8417bf13f9208281ca68185500fc9744f5277a84a373359d0ee2565652e9d07641138d39be5783644275d5bc292fd4d030289fc855106a4a965542371f03f53b5cf2b6206a46f13be8dcb6c4f2a9051bc6f24bf1be4e92268fc46faf607652e6f2a940a6bc150962a412174e27b3359be0a5b48acc4d0fc4e372ec646f4af21495482978806498904ba1ff7)
(br 104
(pk 7 27 0x2aa4e64c7a623bb94ab65520a9a1495e37b2919ddd365226074b0fcdf2d4549054217a7e457b8c9fc409345d61dbf5a8144c276fed75282f7a0240043f2ca122d71bcdf5fbab89ae28fe29099b883e4b62db10fc8814ff3e2bd528c9fc3f7bd4091c04a7c19f7)
(br 83
(pk 7 35 0xa2e77658af21f2388bcc1e1bca8a9dd958ab727e9d95e14974b6d523b8afce5ed2273379cfa4ef7599cce51a4a266f887f45c68bcb53e96211727fdd2c5e7291653a7b1bf2c966d665a2f7d170d4ec8f585d22ea7f134b67134b6f65afadae1f4092cf4af22df88dc814dd3e492fb5)
(br 84
(pk 7 27 0xebab54f7adfd44b646bf1e90515f4e5cd6a5fa44dc079f1bb91752dbdeadef2c43b9b7bbe91b3bc988d2fc4ef2150cb56b402ce96e6dd931cbabda4ab786a49c49bdd7e9f051baa52d0f559cdd56a913f91a58eb5e51adc56f62bf1b4fbdc152284424b912251a7408f5b5ef72e9fd7e62275482906cc731d438a913fbcaccdf491bbdd5309)
(pk 9 31 0x14d4503b39a33222703b3f98962b10bdbe0be46de48850aa812d4534526fc922b7a24a440ed08076490a6e21459f0c6444d37c155e248bc52912bd3e37bf0dc4e7f4f95e6fae9ecc5094ff91a021f8c4bde4af1b8283f8a48da8e574433e3fdbcb5924945131b9fc149f1510a45d44c3524babf17a7d6bee7b98b15408522cc8289d7f662d24517a8b898bc3ae4156631424649138386bdc323973039be9f39da898bc35ee0483fc5622f610bc6917a6b7975e48b3e46451bbea445e7f2ebcdf8289f318adf1cc09ce4acc529b422107131889975664291f73786f426461a37278af73b8bd6642736b3f9ae762f7576acd89ec8604f78aa4fa911c8efee2eb5488d919d0df696f6edec4d23a481c5d847a1b1398b0acc6e2f22d5235aeb0df91492d039bd7521230a86517b8d13964f81d6a675b2154be885f53e87da05377b9dc6ce4b584272267962e6721d62f233dcee5)))))))))),
(br 136
(br 101
(pk 4 12 0x28a59653e72a51cc31792f58dbc6077b)
(br 118
(pk 7 26 0x1452d0c0a968d9e7bc2df1a774d74ef7abf0a482110ce04dea9f86c14bcf26f0bc66af3cbdad90c8e121b757134d6b7bd679bd53f4096d2c7e19e7e1b24b2c146f679386f5d15f1930dbc2be1e91d333062e0f)
(pk 9 46 0x1a52fa692c5d257b7d0129560c828301d94fefc1b33694ab2d7bbd1cd5da55b7c4641a4add9a6bb1def47ad8e410638af84836662907d6c979492c9a2bc14008af378af5d3f87ea95bcbf2712d1ba96da50dedd34deb15135539e5fa13d9a4190c083ea90fc7aee3d71216567be8d39129740e9fa05076daf1014ec6d5f6556526f4827ba680962a0c89a95637819337682919773f90c9c5c0ce98a25853fade2cc80ecb642063d1bc3fe9c3373549187ee9c04a1242b7a283241652149fc4e1e13816fc22358f92c2822275bc84820f69cfde311869a43c6c5d0cd24c87eca651723ff578cb45b2dc20301e978c66270fdd56f8128d481f090ffb8d3cc679db8812131a01f98311cd8b44e3e71cf33967b4361e96bf3deb78e7c5d6533f4c159eec9c94c84b4872c8a47c47b59456b1990bb1cee6f59f905525b379fda5e3f22bc7714bdc1e7b938afbf5487de5e30dbeb3a5bc9680fac07ede3330bbdded47085df4841e2ccbd8567c92190e496c7714bebdb5bdcd6db5ee1f868f995086fbf7535851ca992e7d6f612f)))
(br 138
(pk 7 20 0x8cc50cb484f2658a923a4226b30d72d6fad21334ad23a5b548427215b3d99fb88a4cdc921fed445df46657b5a94b6925a42374f8deb379bf0b90ba9b0da25aaed6b10d98ddd4f7f4f6fe867245e2769307e733beb58b9083d3b5f9fddec253233b9885)
(br 124
(pk 7 30 0xeb9d80a18cded660707a4a7673699f33ea93e0731470f54c07c2ca73ef715139132117a59196afc46d56e9afdd4669117a5a1be9224c26b59c68a25c8c0e72928db2b9a44fff65ab30d3ab5)
(br 112
(pk 8 26 0xd59d2c239a8509dbc355311f286a0aca2e37a2e7eea410d55e32b7e7c4736ff67974c5667b436723989b695e6c36b25b7d355b3d2acc8ce41487d759fcc779b67b76facad5172d59879da269f035bdd4a6e2ef7d92655144a4a966fa183c6d9e7777a7c6a3d9a9747a62ff67f34959ba9c969d25acce7c994e6fc7b1f6733b103491b5989eb03ffe466f94c6a5e91)
(br 130
(br 80
(pk 5 15 0x10dfed45efa5b2d74d62a9243651e8bc4f7e5a9320b4acc6eff)
(pk 9 28 0xe21a0fe75140a4975e4d518eb1d21e7732986bdbb8c6292c1c377b39401ef3c933caa4b8c4344d9d440ee21489a8af2812ef51ac359dd96da336540bbc2ae2c3923a5a2eed0443f3a96decf54a456f9882a9d6d5146edaf0129af064187a06a680c7a8b02492a418525b3332b5f92e9bc1a6ba9ff35beb2b09c8b89aa436004aedd396c3e7506bcf5ffa40a5e4dec243e06372bc3f408ccba6ba96949c4a310f9754a7231ea5b3b8f4863437263bd4969c4ba09feea86ca7196a4fdd31b277ed1907f1435de777918ad96898dc9cf6cad6920df14b83e8cf97dbf1c86bbd2d3b03b8b3ba899447c27f25b2d50d5e456121f32d8987d4aea0cb88fc9d90ea43f138eb15652d95e2939bb829268d995c46fd834dc27034375812d5c45c4d139dd05fcff74c86f20c6f232c418e36b5134048320890d74796fdf9bd20ecded49039f9afd97f148ab59231773c8bad8c49c62066b5db6b0ba9a689cba0c72d130645d0250c1bf2afbd25d48e20760c818de821bffc62af1f89561fda81a295e26bf851d3d64efdbbd7e5d1b3f94c3f430d2f25984dbdba8de8487e411e8cdfe37b3))
(pk 9 29 0x16ab48d4434f70c757e6676d44787d0d9ef6b4e775151b91df5c42eb44daaca461ae4778d232d0a3ddaf51b2d594d26a0a1f2390c6ade05556590a40e371b1731078ee71d46d1292e70f4cc0d4a772391b0bd8e8dd9e23b9329257247350b850d389d58b4b3c6ffa0d9786691af7f38a2d233bb55afdde0662896aa88e866ef2d1a91c3efae22f6a9186a4c4ef2e46c27d426146e7f0d3deb0e86b8b58dcb2d43e35794b6b03868b8ee70ffa59c0c3e5d1ab5bbc3503727137199a5d4fe476b77bd8d59e724e0bcd66b67116eb1d03693d9a875fd7e776a8685c75d5c4350daf983c863aecb557e0717a596b59b09b5a95d40e37731ccd9705f9fd0db5a1f642ee4b4d61e1a3b9c432e435a9321f3226284e1e5ffd32a9799ea6decf921d510e974b4367657d23710789bbd9e51171317a95aaface34a62cb3bbc11711341e1f753167868359f1798740d7eb36ecaf496917b552ce5941e371b77b3dc45c4d9c1ca2039d4b29bda95d5d967134969d635ff)))))),
(br 138
(pk 6 29 0x1fca69bc37bb84dbf37aa906489500469cbf2737d090fc7f5b2bc3e81198998fbade3759a7de469a13149dea125b514d7b6bd6f37deccfe5d3a05948f44e35420a0f)
(br 134
(pk 6 24 0x9c7e6a3d0393677302cf9fc4d7d8a14995887a6e770f81bc9e4146f3ba2ade6f8111bcb67a5d1998c8914e4153e774b037931d25bcfe370331790fb4d4b3c1e2f)
(br 136
(pk 8 32 0x1edd47cf672fa8615594cd954df4ab2d916fda437b2cdf3b8096b1bd158419050637ab5e5d2a55d80c522e064c20c9e85219adbaba734d2bd7e1ff703e0e043f2fdee4e0308866d39eb7847a7fc1e99a88520f852bb5f96dde379743f5bdfe5e0fafd091dec9a183f2d954debb1c2a82a8ba8bcb5ef630bc9a1356dfe0f8659f92e55819379dc4e815bc84bad28be44ec7d440e44afa472d7852366bb65537a1f89adae5d1eafc52ad43138a57bdc47d281174bcf7073e0dfb91b545ce6d62e461adda156202fa667bbb9af088e29bd74e1f9ee4e750a42cfc29790f)
(br 132
(pk 7 32 0x7b0cbaa91bd9596d52ba904f62540135ae0c8092d795d9fd021413678667f6c054ac25a461a2da2363a7be67714b0dedcc51c90b129fc5221849ed5eb7875cdf44c3486ba7f0f8b8322b9e78bc6eb3118bc14af5bc5d67a4061a26812e9dc5cde85226b3d095bc3eb3051bb48bccccac246e6cf0d77b4bea58b8dd667f5bc5f7e9f)
(br 124
(pk 7 25 0xcfcc2f0ce7d5f4478cdc584e7669f3bc5f49c99f289a8a59896918de2970be84f4ba89dda96a207a30f580b106fd292ad0f4b2628696a2fa6c69440e724b5f91fb0bd4a18275dea17812fccca5b32ce7c5d1b0f38a446d888c6969d080aa4c566914203ff2fc3e91212bce2071b512bc3dde590fd52ff2f)
(br 108
(pk 5 16 0x67bfe61a73e26b5a28eb379cdac147f14e6740ccff2d27f17acd6f31)
(br 112
(pk 7 29 0x19fad14f2c50c8cf27274d627067987428b78fb57c2917652d795d855424b60cb6b8f5e44eee731d172d13f427c975c5d4b646ff3bd6b74d9eca4de87e1f5783ff43996cf0aaca5d387e3d317fb89b39b5b2974e3d21bbb3c3f7e5f8ea55b152310165574d37a5d1e87ea92bc293787a751f0fd1594b3c3ce677aa979408f44e620fb30b7fe5e91)
(pk 9 35 0x3d9d59cce6e3a7163ccb48ce66269ce34269cea47e38f30a1d2718b2a04ba3a1a06c25afbac8616f5d6e64cd2260fb15fe790c34b41e063789d523a6277f21d06f36b2eb49dd9e6714af178cec4df030bc98cc290f86c6919c85e742f379e4cec429e4cfac4c3e3a5d578fe0bcc3fb3f2cbb8f4150ab37d14ce3e69a37974220fb9a12f205d23f9e974ea5e330bddc2f3793404588fc0af22fbf0227f690fd7e4eb35b3c8a59ed65eeb5dd34d8eca42a8de26ade465359f9deb6b9bd425663311acc2917e9409744e1f83f6b7335d80ed955d34b6d2f2b30a0cc2c534ade5b62735bd029af34d6550aadae77a84acc3f1796c4e0a5d0883c0fd65e502eaca59f989bd0455202f919f65de26d68aa277a5341ee9c18dffc3709dc47d126fba75982966722f7e5f9bd947a337f8661f791e9fc5b7efacae60c060503e63aea2eff654b862f07d6ce261d6ce2e0a2f627954b15311bc6eca5d3acc956f215d45e337fabc7720095e3d3ba76313bfafd66337f8bcb76f91)))))))),
(br 136
(pk 8 24 0x988e5a8be90bc9cbab39688f72e61aced6ea2e14a2969fff484d8f2df672d1e95f0ccaa6f66ed441857a301c1b76e6c26bb01d87a1e5a14a2b3c4ef3a4d21ec644666cf018f82bc909fdef881ddc0cfeef5bdc5d952b08b9c89a184d696f30d2b39cbe8da3bdba87fdde333c8cfd6909ffc82269fd9c72d3ee7d336b28ad32d49a428f73fe57576b8b3bbcb5ad0c143658b50d0bc6f77e7b834cda4b50c8e7139363a6bcb5e57df89c1b1a4647752d6ba22343812178de42e06b7b4a587d4af2f190ac92c6c2b3dee49a4cfee3613fa03379ccb4361b3c261aa2728712457b935e33ea059e827313f2d6f73e3ce76521e1497f8685f584278fa95d4290e7d6f7b2f)
(br 130
(br 122
(pk 4 10 0x96d2e98cc4e370fdc5ec96f63ef7)
(br 116
(pk 6 20 0x31c207db5bb402fa89657f9b14e762e8619c90cdbe3b96c7a0777a4bfc676f34aeb29218fdd3afdec7ff7)
(pk 9 32 0x19989adaaeeb7975fe8a13f27b310c725a28dd96156044d61ac2374edde121b6bef0232ac08e553bd2de73857a25146e53655bdeeef3b181c93d45da445849be81490b9e8dc661fbdcd2b65d3586bdbbbfd9c962e5df26f062df8a579bd2dade81790aa1f8ccbad293894130d06ff31696b2e9dd02b7d481f30d4c506502332e94d2bd6f7b9156da5e526008d6b44b0bab9bd8093546c33a90fc93139e924e2524971342940ade5d2d85cc7dc033d377f9d55314b7e73fc22f39f80e1bea1a333b96cb4c4f39c1b520df73fd74532eb7bda08964d95f453815bcbad2c2a2492e802c4a7b9de29090d3730ff85fc884eb177d65137b9697505ef888975d6e61aca5a3686fa75f707f52754139bb89bc9e56dec6e4e730d616b7d3b9c85ed4ceb5eefce267b5733dfbddab4e771b21e12987cf7438a1b370deb35e52589822bf651b79065a8ba1b08dea524e5edfc366203e143165c5fe5c8a6f91c0cee7f089ac5d6dcc06e61a8671b5261b5ae9288b9bed236af25b38dfd2596c3f5d308bbedfbd85)))
(br 124
(pk 7 26 0xcfcc5cfe9d8cfa67cb606ea6762d5617b1323395117a581dc4b4e61bfa465ae253119788e94e7d44d0ce26a83c21b963484e296cae66272512e311aeaf65a7446ced52385ce96a187df4e4724decefc21387cdf5bcdeb3f045ecb7024b17625f98f50de0687c6b5)
(br 118
(pk 7 22 0x294e52dd46cc531df57eceed1b83d9eef13033068d2df5d41f2fc9e283e2e1e8613237d5296c2a9128d394d9251620ff3c46865e347385eca60dc30d7d0f94daad2ed59b0bd8dcc475d45c7962869dbe8689ae9e71087f31bba289031d651711e537513677bd635)
(pk 9 32 0xd431e9a9ddf56f3f9bd67ed2ea0f21cf93e6e4feb35968ddf4110387f521f7978c74faa1a7d4a0f7d1bb6d278a9626994b5f46e96462e16dae12d755e37786acd6c5e430d2d678dc3596f1b5c92496a4d9e362ec2773f92fc61b35435288a6b948ab53a1def750d59b93e91ad414c5c56677411c8b85d1235364553231cda917a80c29d7286fbca26e1d59276d52394d1396bcb20aa23acaeafa370d5b0bc308ee46c750dde1bea0f018d67c9164358acdaf981ff2f318eb21f79cfc93fa5e3548d42eb4662613b53b81b0dd32ab715a723afceeecaa4b7e8345d95cc51d40e71c85a0d4aef75354b16eb055fb3a48ebc66f56f67e8c89c09cd7382bc9c83ce7120696ed33eb2d7d360df3cf39be96bca289afd6681659f328eb5b132994c4adb739aa4acd2cc4ca75e32d86391373399d657d6b461a978d56b78a17b))))),
(br 138
(pk 6 25 0x1a8de44a83b4ab09f8808556d79a5fcaf6d7493b818840d74d23e13cfade37dec0cee35652e9c3fe43db309d883c663705)
(br 136
(pk 7 25 0x75737b29469ed0f09ed0492f7790fade0754a30687c9c2f430be5909eb7a2baa4b0ea835ed24ee068a5d138bc292c35fc96879e6786a58ff76b78bb0a761f8f54ad22729a2b540e7be98191a8964ee41d66b9f27cb787e4eff210517bdfd27c5ded0f38457647fdb3d3b0d51215487e3d0444ed2924efdd3e2f30c36aad)
(br 130
(pk 7 23 0x7d431d393bf0bfdb5c35092d7b8ba5c1f01d04af013ce20c116229a4c62f769961bcdc3783ec515a5192e8aa4257f24379056f0df25a57eee09d6a1f437bba6a32c5a4ba0fe1491bbfcf492bf17404f5a8fd19209dc4d1dc9caf0aea35ad4ab7a8a28b92f295ec2766fcf73d1de4bbda415ef40c3f1bbf8eed3664337c66d24362f72f)
(br 124
(pk 7 23 0x4ff30b83317b497151396513615f91b6b95e422f4b2d6296fa089bd4243d0f232964e1f826bfdf97f6f1bb272cafc5e3e1399aa463fe3fabcbf921bc1acd9c69cc6f0444e3d5f90a58bcc5be238e7d88f7ea50d7f84e96a5ea422eb32d3ab5)
(br 90
(pk 6 20 0x14ab5929f1ef322a4934628e578ccdf4952d7e5ad60a22a49cba82c30fad5ac741f9c8aba33c57d2ead4af135e5adcc98bc82b3)
(br 80
(pk 6 21 0x4e5a2c95483dfe1551922bfefc238aba45497d5a83c823e20bcaa4cc178acf3d3fcbc498aa979237f3cabcf6089dc6f679044eb517b1189ba7c6ab3)
(br 118
(pk 8 45 0x212075f91c04f4ab769ac29bb96ce3e3bd03b2fd2f29055e9a1366bc41e9dabe0c72bb07dbe20b6ba122907e28dcca55e379129bd36bad7b3f1a710102b104485521bc93543cba1c51934a642dae2026f5525f9bc1e92d5f7bd67e5ecf0bc75d974ec55250dcd9f9bd2145358edf869041467e4578ccbb19067ad2c405d3594bd8cba089bd1d2120bbc5cdf678de0fb17954a3237271a92cba07751ab08ba6bdec6daf62ae9a002cfd1916b9bd135091bd520f20bcd99deca26e6cf2eb58b8dc6a3f)
(br 122
(pk 5 19 0x208196b5beb380dbee9d9483c1106a29045d5ec606f23e2103629f1346e1f9fc665d)
(br 72
(pk 5 27 0x1ca113ba868ded626802a69741e6f880912b3de45e354f89ad5f1a71b8cc156abf)
(pk 9 32 0x180efcc048d2c76d4a9c2ed1704c1134d62a57a12e9d94968bafd52de8509dfc4d37cb57325939fc74af0aa6f92c2214818f827cee62e7226b5350289dabedae2021540c3ce73e0deaf5a90efd520f527eeb5ca96ff91b80fdded4be4a32cf2e82eca3543792661a53df7b883c757e2d030b9d6523717b0ef7ba91dc924dc273e134fbaeb3dbf8684ebffa0d1f1edd40e6bc9f8b9cafdd6186a3ecfdd34de9dc6f792949bebb5aa374f96b88b6d5ac1e3b9c650f8bb086bc9ab5918e934ed7b5abab285e181564728e43cee2490f612a524ddf42f3e1ad7ccf6a2e6fabf0f9d31d5123beb94f84f5e7c50b84776c5339ea8a48d3a12770f9a90c22431fb084c180c3cd77e3795e6b5d1af38228be59e2f231d1e41a191b5f31cc74b47b0e7d09cce6ca1a3a9f8a10f30d8c99cca423a9dbec5d66b0a3b831bad45e57b10bfe6ce1a0d5ab53b47584f5acce1a874a677714d6a4c6f01e7e1a938b53d6f4bf37b941ad626a50011bc4ff41fc242d1a17b51d6b5fcf80d3e6e0f2fc861aed139aa7fcc52bcc43e2f33)))))))))),
(br 136
(br 116
(pk 6 18 0xd6f61a37bdc5dd9962e1adb544cc7714b087aba655307c7e861b7b61ff0cc6fa90dc5eef74a6b765d428872e7d6f)
(br 108
(pk 6 15 0x1ee59674084df49fdd69c5c4df6324b06835d1a41abc9606f7473dc3de367bc9c4d8af4125eb)
(pk 9 39 0xd29d8d02d5f0603b763829a689ac54297bd652e9c4ee5d50cdeb09965a32ed779941b5b39684df62d9d9be7b5b1f029709aa6349017fa322e0a81752980edd8ef7a69ac542965226ba713cab1a519066f0cded0413063d770f5756f32880912818d3b57cbacaae9d2ac6f0aadaeca467146526ba9128d39be6f5b5def56f1e855208325d2d819dc7e69cf3f83ea2d27f0fcba72c2b79dc4ecf7d05a93fc222cb3c7aa219fd0d97546322303e2ea8a7d5a45f61bf0995a428150436a2c23d24b2cb5a4149a397f2582d4df9adf46cb50dec5d8514bacf54bfd6f139043fcfc6996cfcd319617176ade361b8681209dc365c192d3ed10d8dfd24e3bd48b5c95e6933751dfd87fdc2d67912bd8dd8e77a5354aed4b2bcbb7e84a97ba6bc6f232c9be42ca5d3904deb3f0fdda273ddaf488cb8e7eade149ef159c15ecfe1ef19ec1e725d3de13fe183f9ed530eb0987c4d52cb39bd853b2a226cf5b21a132a990c3eb7f683f141f7f4eceed2f1f93499f83652e9dd8e089a6bd8c3f7bd62a149fd6f54b6ba04190789cd37e1f07fcbc638974b6b670bfb7d0fba7218bb4c94f6d6b4d2961fed06f491a992fcbc666690f90ba8567c9)))
(br 138
(pk 8 28 0x9a13d9172b548242ea26370d7213b3697f1386f416526f88d1d524b5a08a121f8f56f09e04a90c95ef652898ba1bb8ef2481215b349987fdcef2a6589cba5b491a8696908dd3e37acefcf6352d167bc5c35927703bab58986ae4fa2ed2ebc56675374fa5e704fee2ec471ce336113656abaa7da52c6a3662b303f20f8f4ee7f599be410f06b0cb65ac2b365174b19a883daa4636bf3b9885)
(br 124
(pk 7 21 0x1deb34307b3995c67f9bd9d7e89919ca88bd2cb4fed2032d3e901f08d8cd660f3eb1099eb9a25fe5161469634d9c8b65cefa53db1245750dfe1739ec86d053e7b06710f6a9d9ea1b4b752dbfc823e5ab30d3a175991be8bc4d4a530381b091d3e9142b5)
(br 130
(pk 9 33 0xcc9b583cfc192bcee4b1f25a18d1df887ab6cec4a3bc52e8a91664190344ac4aa51e9b8a2c5159c2254970ef2fc87a1983ea4538847fcffd206a5b4bbcec6450dc19a6bde96d6a0c95e812eb4a4bcc0138a58320886aa4378a6f91748295b22b12e9bb6b4b54b01258d5143060331491f9140cd7603b0fe0484ff92c74bad7e4de06b5a04111e8329ad5e4e474b4154b89a5d312d912eece823c9773037f8eb0bdbedf83f75209dcb6d2bf7f92d9dfeea075496f5868dc4c9c8a1f4919aa50284819273b8dc836f12c1c37ec979daa6ab95f827965b390d1f21f5359cbd832d57e1487c0c4fe44bf6137586b3ba84486b54101906b56a931de49ee880d14ee6efe2da2ad4a99234d5760fc32e9d9489a411b1d2dfc41956064b7a406ff0658aa2aa482d237b7c29c317f2063c647f771ee18b9ddff7e37d5e4b310fc6f033f8bc080cde87e866f96de4fe269ddcdf4af0890dcdc4b4b6ba2d9fc3f69270a31173fbdade5d0d430ce486f88dfbf35a991c3f03979ac97ece5bb170fdd5f50c2ffeb7b54b46637b3)
(br 118
(pk 7 22 0x1d1b448b91a891df5da17e56edd46eceef03b3c4c1e2376bbc5c4c370c41752e87daaec899883119790c0fe88d451c752c69de45721ad5647052c8e816186d6684e9e706b3cb324cfd50d87f325babbcca3a0ce9f91340ade27098efb07d74077b790f1c47c9a33e8bce9118bd9ef3242f5bd635)
(br 112
(pk 8 22 0x73c48939294dbab3b28e53f9fcc3b2cce97ac0e4b73260dfac15147648592c302d286c1cd5a94b4248a849debb95e7d7b7375491b066f53e2a799b1caf1f5bc7a5b209a8979c72741f711b6da62cacf6be635cfceb5b5502620896c37abcb78fc7a11e5a047a3e461bc281c3ae6e2ee457b3507bcc8c0ed66cf237a041f9a8291b3d66623da92fd8a8de863d5d8c86a5e37605892df636b36798a58b51b6d16b99333839ccc40edb5248d2cf479cfacfbd4058662e9b552c75acb48f2938a567e6d6e2922ecaf22f0f)
(br 88
(pk 7 19 0x7b3dda972d5abbc0df44d95c96a9207a4cac427d4b57f1b9ed440f58688a265bec2711f5b1358396bf46e2e1a5d1dce6b5abdbc8e818506de5cb398babbc626e67998c4e46e4e076b0de6b3)
(pk 9 28 0x10c8cb45de41e8937dd31b5f8e83df617a34f8dcb435c837a90d447dac2686357b392d1b8b81c1ed63b9c26e235c25a964286eb51b7b1723436be6cf925d1ed69186be87e3dd1352c83d9eca9f09c30f988dafc74f4748d2511e783c0e770f819fc4c6e1def766595d5f435cbb223434716d291272b56576ba8b47c0e474fbe85c68dcc429078ee733bdad5da7404055a4ac206624614171ab943037151752a43c2e0733617d1ca4ad561511dcf01d9f3e03f38bb0b76cf1ad28698f38a2d64925ca2414b2ca392d16970523ba8bc1ed79c928cf674c4357d7543673167b5f31e79ade37c6f852ebeade77353c8f99f59e6fc3db524979883c222f9c0e5d77b28f48e267f6b0fa897e153efac23649463a393bb391b5f36798934236572ea5d6787de5458472ead7ccc48614cba4b59c5f025aa1a2be919ccdbd99d68b59dae248689071ce567988dc9d66a641)))))))),
(br 108
(pk 0 0 0x0)
(br 138
(pk 7 18 0xa226e41f2514c48204426fe63ee7b9881964894b63d45078d5acdedf464b684bda6bcdae6f5bd44d347a034140a159885ee627f27099b8b4f712354b6b130d4b9f46acc3d0f1ee2f11dcdf38e2848d6285)
(br 134
(pk 7 25 0xdc4e2d9aba765214a0518994c2901f3a1b08e7990fe8de486f0a41db7d1909c14b63e411d62e79259cb60462bf8ee35062fd9c74b43eed391bb5ba9be5b044fec55d3648f55e056209cf574cee752053997671377bb46f3ee51fe585205064519e10fa04e40ac4bb226713134df0015482262148b5cfe5e0f)
(br 136
(pk 8 41 0x39069725ec8cb5bb6529b080cbb2a80ec18e6bb225363a558665ba46f0647b33230f5bcd2af0b5452acccaf0fdf87a0f8c904061433ca414afc9cd2230f54adef6ca4b60a8487dbe16aa43ea5064a647652366626b79be41464af8607c19255eb795dc083fd3847ca20244acaacfc27e83b2da1237a58f466d24d07c1efe5f89cb79e2332a964d95efad6ef03678bb09bd67eb7a320f0569ff1be57ae81477f65b1e86a8b095da4ade5d4250cbc5acecfcde852e9d948d95e5b080bf89abf2fccd090d87aa56f0f89c5fee2bceebf07a1)
(br 132
(pk 8 33 0xbc32d050301648b8526f9dcb509265b23b08d8e99fabe8759c144fcc8a45cee6c39443ce46e7a492a20c8ccba5b0d2367e84b0be9dc4e264d19fd91b12b08003179898b60ecb669a77654259f9e9ee58930c7a14b91dcdccee76f09e7acc826797915164a6da74df17ba8f9ebb16b904f6afb3f7b1b6bbb1c4042a914dea9625064d340cb5e8025768496cfaeeb78f482848606149744ecf598bc7a3381)
(br 126
(pk 5 10 0x1190874bdfe135881f424e7b7fc507c98dc1eb3)
(br 116
(pk 7 31 0xcef6488d1998a89236f74ee22d70b5da4e475195b6521f0db8babdbbca6c26f55269af7a8c8dffe237b67038bb89bd1bcaf209fcee623351391d0f11a889fb83ba64877fcba08a76534d7d664ffdb419137681d44b5e92578bb2dae9c6f1ebde9a68dc82f72d8cdbe1d490a233fe6fa1)
(br 92
(pk 8 23 0x26ffbdcee41750ed10ef69dfa4ff0ac27b9177f74659174895e3d1bd520ab3037f1bbe96b3a48521f38ab3275dade7f74c15d52df4f7a2ce9133a44b8065d4c466e5a178634777fe522b89fc14df7b925ff0d9fdeeb321a53ff49c5a68914fe193fc685cfff4fa3303bbc15223e462172717b96d220af784ff37244fb526f9bc39db72f33fc061f915101def39d42e0e96370fbe86eda48cec1a07a5bb06a32470eb)
(br 100
(pk 7 29 0xfe352c1a74e63bd427ac57971bd14867526f90c5c4d4505cdf529af0a4af09bb9fe447f6b0eb7b02670d37a3ae6a9488b85244dca922bf878146f07a13fea2ec8809aecd35955096f51474827b156b65234ee9cf5db57c894df1bbde9fd2ac6f228507844731f3d76336b1b93866770444f6f)
(br 124
(pk 7 35 0x4b396ab40120bbc0dfdc7d94d441903a952537cb552337d652307bfd66c22eced22651693e930389dc48e46ff671a175227f3b8319b483c8dc798417652234e576ee84b4b107689fd66b61d0fade5d48a1)
(pk 9 45 0x200bf8b9ebb2eb0c534d75ae6b9a2ac7fc4adae6f59f8557bd3b904af2d89a7a45288d432bc4dcc1e53209cd6c27424621c23a217221679621775bc7c21278109c3ea94b74e149750237904cc3d19880bdea32ca5971208008b5d025b3b9cb57d2ad94ba72bc180e0fe71d736b2bd2ce40d03a433370699aa418e82b4eca556ec8d3b57cd7606a0a2507f2da7aedec60c80ec04f6554ab0281758b955a7630d09fb57d5234e44aca49a5765af08e3f0283b0a41fe9c361e19832ea290880ade088dcde8decfd19ff24aa9399ebfd4a86817b44b2b4bbcdb564424e733316c1c77fa472d231b9159dfe34152ca2477fbbc5cff0aea1a5a74670a8bad89a52ad09101464bacb6b12a0096d156f1b818ccf6ff19b128b95e0c8dcf46f21316f8d3fe578de4abcfd027f850a5092e822268f5446e6205541420f3b89cff663b852c4a6f5daa9138db994d84ce8286ea8a1a262e5d15e146e409895d8dcdafd41519065a4a98a1e8e96a942a98832d6d28133104111f0a54418f64e658a136b0603d2430a5789a2e4014ab0314bf8ee62a8afe3d19b4bfede05b391))))))))))),
(br 136
(pk 8 20 0x2646f7211b7d46260771961b44b5ac8bb990428a59b46f1b0b55ee2f23b91c4da8a638996c145ed606ee2c9081ae85c6dee9f37cba597d5282c53a8ddbc36139f38ff8bc37eed2a511a3bab0bc6136022f2e7bcb778d35b9b559644c0e8bec73f615fccd9191c4de34b29868be19145ef1b761a07769c86cb9ad65eefaca0fbc7ec9f7d9d9efd4d30c9f81ce3c65367fb7bb4b59e3c27b74d0b2a1ad)
(br 138
(pk 7 22 0x28908848a8d95deeab31bb544c35c84edefad2317791cb65d38bfba80d09ec98ef24d23e6933f71ddec5dacaf7d2d8ccba425a374f8deb379bf891f357791cf72475aa2e36d2bf3f913ee37598867cd6272c3d0f0d8390e76229ef1ce7d19b4acc6c1e1f654b3b919885)
(br 130
(pk 9 35 0x1c434a6ca269bd4656f2db6d29a1a7265d1dcdd4a71ef450ee374544bac77a97f81c5d8949603a918b0a18986bb8c7fdee2bfc84408a5e7692a4923754bfd156a71060def2a75b7a7f96a0e322760cb6d64d35e44a32268cca6975147cffcef39f9cd2dac3515523bd135a9a7dce4256ca92d97388196ccc5bf71be3babfc97484ff9ac35e52ca6b3aa45f49bcd292695789a3374dee1bd6c8e370fcbab7f50e8f67759da84b5f53b436a4ba315b3fcf56a5a2d975bd9d04e6caa94b7b4648efad2ff224898aea37acb43495641f72d6de31771309f93cad8dc9c1ab545039efc5947a437b067b3a6b1dff09a8a8cad7c87435dcd61bff7d1dce175b7e21f3670deb2985d852c98f26c4c5fd8ef25de3b9b9d4e60e411a743036b1bc08976ac286f6dd89a0cab32e6d6ef44e5397f047eb171367018d1b14fe88207020d5ae6f614eab4e366b1a333a619189767ea9209adfcba9286316f8350edee9c3f5fbd84fdcbcce1a5ffb0fcf70c82eaed172d3d857f8cc6ef7b3)
(br 124
(pk 7 30 0x673f87b0dd44d84e48d448e2f4b2d147e8bdd30394d1e989053b1a78e17339d2ba94b6603a394518fa5a1e92772705f46fcc296ea667d261bce34673def39b889a24e4b52cfe2e373e735b2fdc5124b364bb32ea1bfce5de392e5a0f750d3becb5aa84a187ecabf0a46f065526f95eeaceb79741eb32989918bdf40d4ac29f42b5)
(br 118
(pk 7 31 0x2107f68057e23c5edd8d9187688778a76890eb943750e971bbb5f43b959ddecf13456906d18bbe8bdbb131451988b8377a18efa28ea5671a06b9236176b49bd67e8d7a455aadc5d30448227675999d0964745d9fcc299d74c359e2e962f13913ec1a8c4d694967d635)
(pk 9 30 0x5aea2e9d8ded50f8b4191868dd3e0f653f86b0d9e36a577afc2667a3650f86b90cdec8d6a26aa46d4aef5f850996eb311ae2595dad255f1aa19c86bea766036a31072d3897ce768dc3ea969790f67cce6633f7d286e140c37a2771abd9193eef038628f4f3c371a0fafda53e07f5af9c5329c8276ab5e45eef4b172d5145d3b61047598814d6c515de2f692d6765a8396beafc6e2f9ca2968cf662cf2e9d015fd9d4a355a767b291bdb08f3bb0f91b97785cdcbf3303b5f31ec7cc44d07d4d199d3f9679c4e59c22848c748fe6f1a946fc6e4eb35b258d5f5144c5d44268c346ed6451a92c99641e1a5afd712765cd61387a4f6d67fa903a0477387435ad6b840a06351d0d5c86a7a431ae952bb48c363584359f1b82e7bc5af9b3e49cd3ea54c77b75495f59e0a0723a596a49bb6576b550296c257be9699c28b4199cb952413def59fbabec91ea7d6f2096c7bce4e6a22c3bf02a31ed255ff305393a67312dd61a97a1)))))),
(br 138
(pk 7 31 0x2044245ad26adf8a5d7b9efef4f6923e1337ce921ad51713013cd6bb15425ec69f065ad2d456f0f8dda4cc8ace361aa2ead22e96269740cfe40fb8d4de490f3dc7b19175044b7f5b04e2a7c47a252c3f4d7adec55ec63d20bde818de8c8321496d09ee42af09d8917c886cc218ad25d2bcfe1f904c44e330f85)
(br 136
(pk 7 33 0x289cbab3bda1bea04192e8ded56b1367a95845c1e2f1e9690a4a7cfef7450519d1c3f435a7057d393f99eb4342e5df706a18b898da30bd0c4823b92d6a9b678b70b3bdc474794ca3946a25a86f721494fcec367f0d1ffdc1e764f4de8197b9785e3f43529473c275f9745e1f87e7c2f810bd4abf13852187ce4b67f0d0791a883f4be4cfd48658de83)
(br 132
(pk 9 45 0xdaf6550114221274929ba96bde832331f10ad788095d84ede90a1ba608c64a59d9c81caec0045ae44aeaf7a8025af4910129b57daec8b020f64e198a72a2ef4b4ab6af8f4d7642caadf03628aa2137cde3d86653655450a5981778db57c420a004333d37a0ced707c1427e83b6af8556d740b4d10c6c5ce5edb5f24847a9afcfc29a25452c5dd952be87c8c99c8f47e0def7143f0fbdea59a6bf867e4436f1082a327f5be7c1fa05cc3ef20c428c9cb9b3ade378164abc299302e70d77a32c2e673461757ba835fd3ef2b7e900cfb230d130445db5e2d7394016afc51bc2ab6b95e20206d2f29f199fc521733f34fa5bedf8270ac2810fadef2bf173f8195e1fa7da6d45e3913cf00e4de48db5e2734d0a4115a95eb78f45e491f3f81b3c86124109dc640a3f032d33c7c1f2774e29041119ba95eb7b3f69794b7d4f8bd74926eb3)
(br 122
(pk 7 22 0x21697f91bebd988d96a588ee636a5392d3a31697f8327a6725c89beef20b55a40d3ec2fbac7c7aa4fc6f29a9f37c82c20729bcb55ee91697fc08bf1383ffcdf2bc3f1356f0f83f22626640851ef2dfc439e37)
(br 126
(pk 5 12 0x271f427f0a68e938ce28afcfdcc7caf6d73f96dffa46e0f228ccbb3e7f97912d227bf)
(br 112
(pk 6 19 0x1f8c9e8321f828de2279b582989384ed71413a2c64a68a43d5b18a0818c477fcff0f195ffcc7b27d6063dbf2bcff5fc90293a0f2f2dfee91)
(br 116
(pk 6 33 0x1d93a9294cbfd6861347eed6d76af88085537acfcd35ef4df46465137794dac0e6f59ffff904df2b67937904fe136483e1e088ccff3d7b92dac75e588c52644156a9f)
(br 96
(pk 7 29 0xd236f70fb29951ce6ea1f391dce579cd6c14e606574988fc877dbd9d1723602c255f65436d70443f2bc0c3ea2ead5136707bc8286cb24da84e8aca2eacceb0e9a7986b08dbd95ef6334d09fb287c0d3e088deb57905bf39b48bbda588e746d6a27056b6237)
(br 102
(pk 7 31 0x425ac8c756a9568c88d6a3e6c735d99d5e676f95d96bc82bf792d647492475aca687c8e0411737b01c356a19c52d29a0d1f33cf93e4e69caa4384bbe24d6b8a6a0487cd955092e95e1f4f8b93f14192234a32989c479316e703b99f7dad8ceb5d2e66b5c0c110fde4de6773432d231d176bca6748b1007f25b44bd91cb227910fc4d9565811034937)
(br 76
(pk 7 36 0x6708c3f8a192256b34aea0edef4b69669a2dfba440c33b5328d96f3f013c190aadae96ea6bb425ec6dead4ba8ca5594d00116b95d87eb781a4a04dc4d06e291a95bb174b0fd191340cbaf75f9bc91670d73515bdee37b1044139262911b818fbfc1bfdc666aae8781e0648fdd257e3331488c5175926d46f7f938f7310f5f94d1b37acfc3e0603915a96c6eff41)
(br 92
(pk 8 26 0x12749981c192d79aec6b5c9c110f984298a5b3b2bbfed6db52534d7bd0a434deb3f691bc19269ee94ff91255f78363248830ccdccf3e48fb904cad217ff4bf201c92dda9a45257b3f92eaef039bd4640dd2ce8cd1053146e9f209740c8a4606d2ef1f39f939bfc8fd9feaecff0d5b175e42269f728daed701cb22695e5d37a9151044b67fc522c6491038334c91bd6a3713a7d4d)
(pk 9 37 0x34f37b8cde4deb5349d4ab01184bdc1e3379488d27cff138498a452ac18fac6b92f71d390fad40f549f3134e1bd0ded69c8e460c81bc8ddcd15d358a9a5ae7dee34eb55bcb61fa3262910fa55ed70986693140c1eff0650044d1b87cb5eb5317bade91cfcba6d7ff510a4dea04b47dabecfc6f4ab07a93f779be03f72bb2d7866af528221fb381ed2ba48da9feb66914d5b627bbfc1e3a26b56bd5349883cb8c41f6f189b8c40723e46fad72aa7d047fb5b39bd75ae20244a0f528bbbc6f44b2a93f35d822d5f6920c241b22464ba338a6f96c5d465edcce67c3f32fb9099211e94565489896bcb689175bdee7ba450466b51bd3ea6909230d1d39732dbdd6a93aa255e96b77b9ad4b6ca929126657f9099291f24e09dfe37b4eb0d225432346462d274d2df2ebdc192bd6a372120c5992121e1383dfe0608a8a04ba57e7e34e1fa7c2ab6bcb)))))))))))),
(br 136
(pk 8 25 0x8e24ca0eddbbdf4b2362f4fb8a76c22ee6533e85911536a578d3eca2396471717bddcba67174d44b67ffd3ee13e855f8bd2c6985f4df6ab29fd9ed6472178ede7bbec50b87acbeee9e7751f78898bd9eeabf21790545402ed6b655a19afc6c365cdf7f94dda26cf78d2d85250d17b396bac300e5fe5402e2a52d965377b0bea25e3174332e733cec8cf19b338790f9bafb)
(br 138
(pk 7 22 0x8e1b665a469f23b28d46e261ae44744426d0df5d5a4a2592db55f48e8672f6264236ebee1d7b211ab2acc35add46ea24e7b90b896acc6aea1a377d6b7be992c192bc821f613f9746c84b46a1aea374f8deb379bf0fb13edee7f0b9eacdac355a728086b48f499dc929b86ae5d4ddc34bce348d6285)
(br 130
(pk 8 20 0x5a96a4cfeff1b8d82a1b890f99fe744326e62e343a1d6236f6f226922efbadd477db2a040ce4b59c14e3450c344cf72e436bfa3deb71515a8bf9759606eb4b717b06e134c90cdbe7b5d35fd7528a18008f46eff7d754937edee9c3f5f84fdc3a8e5e3565b892c28f5d38cdfed2ea377bd9875ade5feca6b966726a2e2b3733381a58d359775ef)
(br 124
(pk 7 30 0xbc4b8a5b016a91c8946acc9405bb03bd8d94dda0efbca1d0f4361397d2d6717ba8980f23a259137d602495303529f4d927a6233a8696ceea3401f3b8a4a5d239e818758a24df764b2337fbdafc8724cff4623467363aed710f236175e61d6a832579743a1e26faa529acdd5dac29f0342b5)
(br 118
(pk 7 30 0xe83a18db76b3f692892352b5509c7b20f511775397d671bbb5decf1306dde2e8cba0f528bdf5bb6713752946c1a586e18d2983e62b7b48cd668692918ddf40d84df7b71408e94559dfd9756786a49cba7cc061f28a32eb6d674025b137b01dd5083f14f646372728f640a3707bcb09345367c9d635)
(br 112
(pk 8 39 0x6286ce7305ca57bb5844cb52c0e5b4532b6df6ef43ce965976585f52522b90a5446c3e7be65a7b1b432e76387cf4b62991c14a696d4aee24b15cc18e5040b3e6a224f40c3c9f2d4b3bb6b855044af37a8caa5143eba03f21041d99668c479e37636d5039648e9657b2daa2c26f5f4e47acfcd5022734d7bd0a53ecf079dcb5e648ddcb2d765f58759cce6df0f96a581a2df8ef3673896ab657d762e96d6925b2d0386dc9d0c5cc6df73a18cedf0aa411bd3e92a2804b2c21f136d76af95ea5733576436757e5bb7ba86a5e4b3e9a8b96b5583c5ec2804b2a2ea86463bd3)
(pk 9 34 0x1a235a8694c1efa2e9f2afb2ad31765aa361ac31d5f9ec0f5aca461d2e1f7d1b86b91449a191b2ad428350daa3ae2fab580427ac39356a81c3e5a854f8ddacc5f42634f65c1e3b9dd4c2a28c0e84b541ba70447a377d3bb287e36bf198b8e84ed43acf2d5ab76476533d197ea64bf237721d2303515ae90985313f96a0a0895e3d79d61a65317d6940968dc3f0d14cc60101567405b69e499a4bd2c967a2e3a1b07ceeab35b2d5d52d00b8b0957c747a17450d4b5e64fcaec20ab6db9cb5aaeae5f48c35ad45d92cb3e482e7a6705cd513ed946daaed050fa7cc41e65d6fa4714d66286b56da2d99082ac4d231d482aca2ad00965c5ed57c17d25d1abbc748dacb52c4d2cb88d2d434741e5352cb43fcf409ad957e35170d437d76462d991d6ab40993f134b2cf2d4b7107752096dd9511bacc9c651779679d010157152df40dd50c748d84c9fbdbb2597151e98d325f5da46c28952b88d5de3a1a0f23b3b3d6677acc5c3405594d13b90eb3a1b3ce41eb30890d9ce46ecf59b7cc5adedd92ebab2f3))))))),
(br 138
(pk 7 20 0x4948dedc869032cc44526ee9249361aad59b5be915756f1889c87dc9642ef756b0d1a8de374fbcacefc7687a37c5792bfdbabea5a7c8286451aa107efc97eeb3ce214331710a0f)
(br 136
(pk 8 41 0x1ac8d5efa92b2a945e660c721c244b330365340418e956202a69a696cca2f62a1a293a6c085e5c3337857c96257334d6d7a04d017bd1bc0d35f95584d8e07cce32716b36391d19616513249767d2433b91a25bb61171bc18e34e44a8165426a4923f74eb7974d3fe0fa0833e9c3fe4330f0bd6b3c2f791bd0866922ccb12bde9a6a55aa4d01527e0c701d94d75ae6c74d79096de4463e06ff2e8516bcb9be9ca18b95d8de412eb3c3f7f8bc841e14b4934862ed5f2eb2b8bbc1585ec1ee9c4d215bc0da5e6281fc55fe1f975a49c378f43e1fa4880b57c5ae849045e0f2251a72be7ce9a4fbc8f47d955fe0f030881e771033fa42974e535090f87a5e3bad81822462dae9270926a56ff7)
(br 132
(pk 7 36 0x6786463a1aea362e91509fd92e6728caa57e149ed6c26815aabcf60cb59f24ad57e44a1a34e8cba741d84fd025b3d3cbb88cdc822f0fdb5e3eb796ca69f0010454a0ca48f5d5d8e5af1a70fcaedb5dec64162a80244a5785542ac1fcb68808dea9408bd09ef3cbab3)
(br 124
(pk 7 21 0x1feb3654f83da5da734fb761f07bdacf39dce5444c8d2cb496e62de11ebb2332389919a5237e530da1d29f41e474329ad671a5fb28efec8c5d4a5ff79c4d9d7545db32d0d3a1e87a4e37b48afb788956d6691627b7103f291be94c4d4a2e9f6148a1071348bbd9ce5ed44116550fcaf548deff078b89a42925eb5)
(br 122
(pk 6 19 0x2fdedf59cba810441e5ad60ab787c7d6f07b0b57c69c6f34d40912880a32535081ff20ad3220a4a6bb9cd8b3d3e37)
(br 100
(pk 7 20 0xee134de3b864111de2945176b8ee0c8bcc13da9e8c3b5ffc335a9786702065164419bcafc1bfdacaec77270ccbea403e6331d6b2d338a484c8bfc463a5e01c2432038a27d21ea18d9b1c1140ad44f3e26393671d737d09d6d6a911f05fb26b5a937335b4c5549d45672ab516a80ec69c112dbd8c8957ee9ac5419ff4885258ebfc5e9142cf)
(br 130
(pk 7 33 0x311e95da084c7d9c5dadde6b5c04f09fa156c4a8482abbc37261a5b29a0c7449bd6a0c8228c89a031bfc8525d7fa280c5a4c6f52677106595fe1a8a265a5b1b9384e3dd23903bfd0c356ad25ace2e467cdf837616d734d65541d8d38557bd4ab44a3237aa46d0d89aa0896c1975ff2ca91bcba2696d7e8a27408518979157f6f)
(pk 9 32 0x33e6202d6624f9bd6a13a388eba5a7ab4e4fe789de7390444c19ca1eeec8c3d3735b9ad42ab6b8cc6eee3bb3fc89a4ed9c740e1aef4950cd794cf1213ae89ab783de46e771f1099f4085562a956e9a378995d858a412bc3f0cc1ad6e6c544ba26311b93814efe48b9e37ad81a740324d8a337d1bf999f5ad43f791962854b0f4194b0a59546fcfbf0512e37678984f586bbc4e0a0f424c6262d498a8c5041918bbb7696cf74ea919d89691dad2adef4d35954895d3974f5f40c8f6c4f5d347c3f113cdac2974e4e0f852d914de2dfd355e2a432a4fd95c5d38f4af678537e231731716503a59944f5b3caf1bcd34298c83e1e8405f2956caa0025d29a1f1bd021f8b67aa90edfad41e4106212f07d9c756ab7b98de439f2bc0c1e05f245cf0f504eebf17e91cdd350231e4fdd357809e5374edae155092da5b394d2084d0a33cc4cc29d231270ae61ad6855a764625b418ef7a002f6354822579040d2522509f8dee9c4d0a47e5d359b9a4bc1a9da1a010396c11172893bcb38bc4d2eb9b6d5294dbf0d98afc4e1f8bcba845d5281c15b5e37031367aa5a5098a0fff)))))))),
(br 138
(pk 7 22 0x4d0cb1ab8965deca3a23261afb59ba8dc35cbe84ede135d691694a852cb27f23be898c44c87d88d6cd23e693301fbfdc3a72465d4323bbcb2ca1a376b9d9449796fc2eed1d2d2ea5b5886cc8a6e59437577898d30deff4d6f7b7914a7c4921e07ce329087f14ee0c9057e7f230f9885)
(br 136
(pk 8 23 0xd7d13751ff28b90bfd9ee60a0d05198ba89fc1b58152d7e720f7d6b461311cb3911bfba94df59e42039f07a4c949f7bc528bb9ee729f5a0bcfa29dc8e532d716b4905ce7b8b9783ed7e4ca4b5ae2ea0f6b22a3a76a56733977323f623b3bb4345ec2ff4b28ad6ab3c8e19952df45bac2abd7ecf6ef0701f39bb4b4603d11cb3973581bfc8ce69446cea68600d5f0c8e9f5bcb60aeae2d6f6fbcc46862f3fbdd2df469b)
(br 137
(pk 7 27 0x231a0698eb4ed531a28a42515eafa963a472d4481ea25055a0116f6bca6388f280a24abed57b4b269d8c4f3139c968a5126470d6ab67dd9fecf4a33cb36457f3d9728e1225ec6d840c3f6daddb55fe37136718f50d3d9725fd9133e5)
(br 131
(pk 7 24 0x313674ec8c478bc3e623118f31ba946a460526cf2d59ad8a037e2f0796dde9da951b38bbeba99f8af37a12c4a39e35289d346359217f3fe034718e109c301e2f31c2ff2d230183d75244eea26fa86ce2c8bdff7e3bee06584ef368637b98dd1275430a923a5aff17914b)
(br 130
(pk 7 20 0x5f99dd84b81c7aeac30df44d95daa56a9ca596b39ed2d25857ee2ea06ef3f8290f98b59ca68672f64ed47b96c2e6e2ff19969cb54e9cc6dc56aea753a5b3ab97d2d02b138b28f46f396a3eff1ba090ecc77612f)
(br 135
(pk 7 27 0x7fbdd24f76ee7621368ad2067239e2a2ef2778466d522b29a94d9e52d9a24362f4607ffd4af7ea7bb50bcb8383fb1791cb292aa422a7b36a56eca6c2e28975598b95e9f1a9dcfeef0a210559bfd4a47496783ceff73110b918f517e61083fd8cc6a4767acc8d945c145eb5ed0bad)
(pk 9 29 0x929b6545215981fabbc15453e19be8dafd66ff0da14ecbfef4940a8cb2621737864f9fe15668e1ba57114cca1484e3d4b2894edf43647b4a491c2ed2ca86fb3e693b3ffdf9c4ee290e7f36176b552cb41cd1dc8981a9584a2b4199b1f918e7b275ce67ef8ab79cc3e26f22f7b7d39832896905aa476717c099fb4f64e17e91b91acd6c239b39fb39837687df48c6ecf927b2374eb33fa1cb0278b9c8cb53b3fb9acdf45b85e4284f3e4b1729bbd45c4291b3914d6486b4af398f9efe9143eeec2137306670f9e8e44f244efddbc0a599f752084eb62f426a1b9773657b16a39cf3ccfda77231b898b70bebbe29fcca46ce9af1aa05cc2974e865b1b9395e1f05e28d44e1f0a0696392d227a9fc146a9603b9e767c92125fc51a829fd0c8b9fe45a465d2f27c8d9f8b5c004b44c6f611a9fdf4820ae9c3e77434b03795f8bcafd23fb3b12762e36cfceed2cf794082b2a1bea58dc82b78195e2f310f823520fb5))))))),
(br 136
(pk 8 40 0x10943922ee9c1115fee19a58a5ef4d340767bd49be034b8c867d4a5c20c85f38980c6c8d8a8b3203b425aac2e9d89411064dffa1f84da57437ad6f3f8664e1e99cdb59558bb0bb4ee6d7924957ba70a5f43f67eb789cfe1e7d139dcba6f87e9dade8cad03fd8febf26a046933ff09cef9e7b87e7f135f44e8141178472411032d7b17852fc66d20c83dd39fc15ef142f42f1896df2080ec18e0028c8290bd8dd8ec544d107a713a048d6f3ba12cfd9ed27f2ebc6928be427453989b3cb61a04af00efd83c6bbe9c816929a89fc5ae03b0453b5f834909fb915bb76ba74ec4df2064bde39f)
(br 138
(pk 7 23 0x777ba4ade7bbf86b596f4109ad9ec4dd482b78dd3e7f465026a13f206482a97503792949bebda7d6f6b1aa4a106863a961ad6fa2eb78dcc41e8179512dbddeccc19b93b94d548f5093f988dc9c27661dfddec677e3ea7cef358a96920f599048497ee452df13fe72285)
(br 132
(pk 8 35 0xfe732ef6a543655a8da89fdc93bce461a0a52ad45dedccd8e0c7610016726671373ef0f46f9993945cfc83f5b8a206325b710d67e3305ea06fd8c362e7a12035788bbb065ed9f81869195e7f05bf4b7d17a7c43ce6726b561233cf339fd3f80d6cdf4fb3e4866ce361a5d5a91a32ea5b7d3ef367bc95ebf4f8bf49256a5b0fc348c5e7f465a4ba81b79ed5257a043f67ef7a83b65b5d585c5192d9020d0885046eb3)
(br 126
(pk 6 22 0x7ae5d5ecb5f52c5ae26dae154af15e6f855047fcc4821f9acbc5d9f1b9e4665b045acaf764b46eea2f4fa5b4dfacc1e4b2eafdfe2f2da1)
(br 122
(pk 7 26 0x466de8459976394d424af4088432e9c3f7b9047a2ecf9af499d23fe1083a6ffdd3ba69d969756f464114f8a5221fdf93ebf2d6b21310a5a419cceed7f44d3dc856f0f08142df314893922ff247a7063896d609efaea366c707a25955b5c2a822775fb3f030a44b8afdac144efe37)
(br 118
(pk 8 44 0x7b402c2d552b57def435d3979a6bd8dd6bb2da802b7a18df26f962562a79330aa0676b8dae679fba69e64457ba748b6b85544a7908a32135b0fd0235915669a8167e579659c4b6b04f2362540106380ecd766c76d70aa8ca45d358abdc3f5bc6752849022bfcb6bd35ee6ef7ba120c5b372fda5222f465091a7534535740ab7eed5bc5d848cd76c13c27e25b469c07683b7bd1665d385226bdd5281044ba9179410997ec4a6f8aaf7aa91156ec77b197f9f84fc59929a5d063b57c4b6912b04f35d80ec11488599f295640a0ba696481caa5b1b89ac550969178517e2f54905195bfc9752284bf07e197d7b4954aef6afb152dadec13c2974d12da6bb22529a03b74e8cbc831c69c6e84b4bde2874356f2da441945620f)
(br 104
(pk 7 19 0x1cc742eee07779cc92fb9be811a0224e44c45b6a5113d617234ec73cc1baae9d3e089236a13d63d44a7b8f44daa1b2c9272e6623d48a7cfe8a1f9be5d2444ccf88343bee91bf39b5a450b583b28b965ec9126e6535a4ba775f95e8ac4a331b9085)
(br 90
(pk 8 26 0x736d7afcb66c70015bd528cbca44ee5d3f92217cec4a5951299ca327774e6bbf1cf31497e4d2085f6a17c0866493a1a57904fee9ac556a81867348afd2d192093922df4f87f3a48f7b98682efff41a4cc2ef4b5bcb5f44d9f9be5b5342e1ae6821ed487f1ac25e9f5afb8822f0f23234e7f5a70d2d212e5b5c8dd3a496a4e1a7fa5a9354bde284ed6915a91904b60f17a285)
(br 56
(pk 7 38 0x9129b3bbb137d6f42ac5aec4a8029d8d9552ac5991dd5e69ae9def56a089a02374916cbc921e07fb89a33f9127796d790b6b8550a4fea9122c53b7687ea94f8110fd3f1525ee5bcbcf70f232275a9e93fd8e0bfc9dc2aad4fe5992055e49376bb05)
(br 76
(pk 7 20 0x5dee91ce0df3458939b3e539df8ede636fe33baf3719d90cdce7848cb4b621c8b998bdc6822489197a5914e34a5af691492c8bcdf2445e667bcf916fc929173273a033152275929f4b312d8dc822fb50bb39fc6e5d4fa283d45253b235aeb)
(br 92
(pk 6 27 0x1cdac0ce74b34d7bd1de4b6bb2aa559149e5f96d72e88f1de2822b78ee4d29a2934d497bd4ab74ed7639b3bb52c84339f886199f1795e064dc82651664d76caa6fbc80ec296d227f1dc4df7)
(br 48
(pk 6 31 0x4941d88ab0638009aec894076155b5ca682214c9b538c54644d33f0f2bd22ca6f8dc5e3ba2f924515fc7748b13c8976b245e9119aa6de13cf9222f1b83de53e821dd8b9a4508667ff7)
(br 244
(pk 9 26 0x558a429129a929f1b828bc62b57fe2e9deea922988ff225b29a1544d07989487dcf36a92374f8bc16241384e858a05e4ba375aa44153e2f96311fe450227457b83c6e9f0517e5122920fc9ca6828bc921e20f918c641f8bc9a5a98bf9ed5e6ff17baa41fba71ffdc1e8af2920a6f924c6d40a112d4292098bd9bef28c939276b9167ca90567e5f121383c145e914267132dbdd02428c9be911bba74f8bc6f8502abe596646615e913f99fc92d4bcba19853c8bc09e5a8441e318a6fa7cf2629143c5d3bdd5227e770a44d46469c6692cfcb52f6253c8446e3fd49536f3cae9ee1e2da4429be053119bcc5245dee6842f9f890c7586ba77b83d6a9149244bc6e3b98ad81b244d212c96c2a7e592237d227f047c96cee81135d3bdc1e18a19f198dd145e2d85ca3ba48cd3e0a0fd6dd390595ecdf01ff36fa124bf99d88dc9f15)
(pk 8 22 0x7909c8588ef141f878c5fd3e534145e1d02c8bc94d1783d3fda0fd226e9d86a4f17baa404552e9c1e5d7d7f465e4df2dad53e3b83cb6dd9be814ec3191d51358953e821bfcd09225b49371e4525e40a48bc2c48df052ee5d1390763f29aa9057b83c6e92861de4bcdaa7e58961109e45ee4ecbc2762734fbdca6bb22fed0ff235248fd1b82e53dd04b620fbb137c779116c9a811890a455e247cdaba71dc7e246d486a41fc51985b9f95ea9923b9b9ee921e33f3337dc4ba373f96c4d5a822ca8a148a67e0aef4b07aa64bd9be42e9c5b62ca372722875cd0cf8156a917bd34d045190a4827f4f9096cc4bf15)))))))))))))),
(br 136
(pk 8 37 0x1843632e9c0e265b170f9dc142e66ff76a596b3c85d358aa483cfe26bc62f5489c8200ab721a929f7d76459cea25acf2125b381cb59e2eddeb1cb294dc435448e5977f332a5be908bc4f4af19b33be99cb8991c34b4b62f2fc7c0f397706c978cca5b8472ba308d061389b3bffb81efaed61170f90b3de32d17bfede037ba5b0ade7f74e0887e1f7f90aa41a4e7b9980e480c2b3dacb5e317c09f5959ed6e62e59132d45517f908288f0378dd6767fb581f97c8332ca8b90d8d06930d973c684f186853552e762d9bfe4f7b7b591dda8c5a6ee2595ee7b87a2b88bce39c8a37df965fe4778fd8cfbf032ab23a5b08987d14a69f01d4bcc5c35ec5ef19ed6bab3c3)
(br 138
(pk 7 19 0x2484d0a34b598d5d5944c35cbebb5aad27b21136abea1877a96a580d256c5b33f701d0d4474b435ae764b75214f8b86b58dc6ab3b7884cb17c9de719627763ba974b6925a42374f8deb379bf0592e6c43d2f7fad626f672e23b9c45336aab320c9885)
(br 137
(pk 8 31 0x144ea4a461a5565a96e99e45f027bec9fe0e7fa5879c4dcff5f934ff5933e48f54a2d6aa8a5931b3ff2a7c92e2caff4ef38270c8cd9e1ac403cb6a9187e9f7d65179dc5d8a5acf2bc6eb531b783726fe7144b763a1af68e25fb2e38e7b33fc0f84ed614956f529dd959c4e3728fd1b178e9d161624b92b31325fb18973ea8869747ab3178bb0c09246c0c662fe4faea262f4b17d50dc0c4d459c5e36fe0d1b7b5391)
(br 131
(pk 8 30 0x5efa356796a288c8f33d4dc415e45126ff056a8303c0de46acf1be988dfe3567cecf76251ef3a73e48ac30bdee74fa072d2e5131232d2ab74d0cba9f373ed2944a3f45de50c6e9f52dbc805de260a352af81ca6e39c46ff4728b8bb384a22637448e96bfd6f17916ec69a2cea2a1f81dde9f07bc8ccba7d7b8348acc1512370df891d9e3bfb3fe7d7bcec0689a5e6179606f457a6ddf5)
(br 130
(pk 7 28 0x1dad3d4b87d12371b2c94dfe477d136154a9594897503c3394b2d673bafc7dce5a5fd48b67a067f050c7af31cfaa25ecb45dc5f4e49da9cdec665a7274b5177b0f9cceec46df544e4b4e675fe37410eb09786f85b3)
(br 133
(pk 8 29 0x929253a1deaca5d0ccda7d8492a36a8ddda171b622e354ec750c351fcea2af646c2b3037f9c50b546e7a45b51ca3914851246471b874db085f886f3b56948938e7138d566ea14a975922d7aa250c0d24f69f0a67367247233a8b9a96a82c231b31c7dcc41e4e5b070ebb43a8d69d44c56a673765037b3fda59d961b0f7925019a9c8dc6fe86a4572897786fa9a419d7885fd8dcead227548195e4637621b76bdbe9181967dc63e48e7b91d9df6cdfc657298e412c94d69d127a0275d94eddaef7117038ddfea2d5cf)
(pk 8 30 0x46f7511c97178ff842e46c24331cddcecf7530bd291c97ed9e71ea74ff0e972391b540ea53b9fd14283a5c8e55f614549280b548d22a0acf2c81dffda2d8bf78dcb5959df44c46925a8a42cadd8db8ba8e8b42e5acaea478acf178dd3e1d36651d2d909e80cb46dd48e417d4b1ba7c5e66b30dacf4a4b90bdfc9db28a5ddf5778e9de5ccaee43ed2d249b8e6fcebd36a924cc5e961736279ccaf65db791552464705611981a7d2d27c9a9a9053e0ae292a25bb52b546dde513aea961f4ec0ecf7d2fc97259e8cfeca2d24a1f3b9fe48eb5594153e2f038de733c33d915cf933b13eb2a7c66863a46a91b98b014245d9e07b79456f7929bea94feef1782afd00b55b8a4addb546d2c74df43c20fb5))))))),
(br 138
(pk 7 30 0x7bbba887ee9ac541137c4eceea72811a8ee1bce723d9237e325fa0829691f09d7440c9267b81a0509c56f1380f4afcde19f4e219f339be26e9c4e771aafc661ff2b309d8925fc1e3705)
(br 136
(pk 8 48 0x9286cb6afbb1dd350769af6d7a3234ebf67299cbe95d8289c29064cca977130f72a126f87e06918fa55b2a82a321fff925acde07ccdfeb6b786ded6b08661540e5b29a6bb01d9b1c18e23d950937d6f7f8f4b86693021982a084e921101ae94466472cade0c716b800bda1a125e49421e90e78464e1f7f3151bc7abf7fb3cfe77212685d0642ff1780c2b3f3f3d8de27298bd076873e1e8780c938cc36ba7767e26905521f09e7d856f408bfdc136717cb39516111852121cf85ffeb7a04fe5d7107f9)
(br 130
(pk 8 29 0x4b939fba720aa4826f9bc66d61bc5af7e0caedfe5ae9134190f57ea69a6de8c8dc4e13b132a8f4df42ac27ec13d1912da336d70aab51baded30209d8844b55d0de6f81f91e618dbda6bdb5ea91bd827b3f0fcc4238fc836a67e1920ed4d694913850a4620a3779771dc144e148efe46eb6310a43dd2bf2d97fee370fcbc298369132db2a89de4cea2e6f65b711bb5391717ade17a558a5244b2708832031c1ad4285a9eb63c6427268dcd2eefe5f8dc3fb3)
(br 124
(pk 7 26 0x74ba7c1e622723baa15fa488e073623c1e76f5436ec5fd8754daa213ec84a6ff07a4aea2f94e584cbdeb3376b33946fa215ace262f0cc461e625b4b031b189c43d6785d4a65131fa7d26dda1b38d0199fbdd5fec27d1ad559995a67c8cd277621ef1e6b5)
(br 108
(pk 6 28 0x3a75943b2c680abb7520ba70fc9db5c8ecfd020fe7a10aa13b1599fc5e8c8dd7e1483d6a0ad233)
(br 118
(pk 7 25 0xa6757e0e466f875cb76d516cb877abb595f59c6e5344ddecf38bb40dde1fbcb76ea86d54b17137d671b86ec59e5b1a75311d529c868679efa920d67acf30ebb2466fbb50cabea22eface5352db689bbdbb3b3cc280e03a5d1118d1752bb223d25b4928a9ba8990b3c1101c65e44dd60ef969210787e0a5e35)
(br 114
(pk 5 18 0x1cc6d9c8c3f23968ea321bd6655549a7425bca687e06aec4d5a8dc660a2f)
(pk 9 34 0x19976b1d61237b1e8186a3d3ba95ec3e470d13bbc35fa467f616be65a731a81c5c3433d25acee406d6e6464ccfc2a9023e13bf92cd86ace66d613f52bb09c7e29a1107d686be4290cefed4cea937927913afdbe8c9759e2f3c86a8d6a0603772e8fe1117018fc66bf1dcdc727a1d232f1f6d45c6f9c460a7cb494d6f3ba04bb9e611b8d4ba06e2415f9c96a7a2f1767fb2fde46ed273cd6c534df0f59806d6ed4b171d5bc827880b57c18e813b9e80ecdd396c828c852ee36f6077694c7a8021f96c8237aa502e2eac2d5f1a76d71012250aa13f03350d4a6964cf2d5213f409cadec206771bf66e20f1f0440f13c9174eedaedaf465ec6811bc1e2d70010452566e9f3f1dcbc1fcf04d254b77a123788f4ec4eb79dc52a540106383201b54d7603b6c71bc4056c827b57d96d67e44a8cacc69d525d17f943ed4d920c880b2da0fdab6bd35edae154df09c404d4926f2e9043638f844d307613f34c65526d73321b389a325d4d7b1296cd3096d78220cb2e7e13f2064b3fbda6bcd7603b06447b2a32802c4a5d2094d37d0903692ebf6552d43e330640c6a3f1091aa5899fc1992f2caabf7b576199b84e1e956b31785)))))))),
(br 136
(pk 8 36 0x11d11e96cbad26f83dee26b7b9b292fd945ee7f1b7f8325e792d0a7c5d85e3298ccd57b23a7c3f4ede34b7bf53c61f69198a63745c9adfe47612f0e68bb9ececbfd44d9183c84d52f0bfa72e8e54c1f7f694fb0bc7e496ec89ac9efb4e98d91c8c0c2884cbec8e5937cbaf1bddf6288c7345daf1b08b96cb226d60af682030dfd34ff81ca6e2a576ba6470d97980919778cfb3eef3de5b08d3fd44e5c9fa8a81c3f67a58988f08f23a95188d645dedda2f0d7578d8619c5ee74fda5a01395113765da86c2b4f76907bc63374c3ee292f20aec9acda1bde7)
(br 138
(pk 7 19 0xf6421346509fd196bd8eb086b91086c330c025909dbdf5a48e4cb5f46c1ff56131169710fb38b4938ef2407ef1fc4eb6491f19fb85bf74b1997484af7646a5ad6374f8deb379bf0ffedf525d5d92252dd5de4ceb0de566729f102356f94d1bc6de5aa5d4b7ba107b8e71085)
(br 137
(pk 7 38 0x2155f10ac99fda49dc3dd24b656911eb3f2804b6334edc40e7f67b6d170d1381a29bdd974d25208cc0d7e5b695bd4aed45402597165671b8bc340eea7b2e814ec143f33a76c644062456581c77dbb2cffeb5247ea7c897681db68cd4a9db481ad5f59e5a4ce9d128a5a361)
(br 131
(pk 8 23 0x8d2528a4a4d3efa536a86cc52419687f46fa37ee233a7b94e1900cb22a88dd3b2ab76a25d53e960a5bc4465c26a3de51e993054025d5981c478bc1e62fa43ff2da76d57bbc8db8e701baba68aef7f8e8da8a5b88bc88b2e2d52ea95de2f1ba63bc8d82acd0d3eeadb5da916747348d2b6c5fe896a81a940614ba9f717967acdee913fdd9ce1bef23f361)
(br 130
(pk 7 22 0x21c481bcb4bfd94c5c46ce6ed1b4352f57781ce4b59d2c1767ca477b394549037d750521f33545cb43e777d490339276a25fb3a033113828dea2371edff9bfc75042f662f61)
(br 135
(pk 7 25 0x7f9091b8a2515d4a69f078ba8ba6350bb9678f4feef613ff2837ec8e5b3951312143757f8cc5c2f66b5f70bb2f68b27ffb08a8d87e80545129f71211759ba6ed611abbcfe145786f3c8dd329a7d4a1b72f686067f497bbfcc4cf3375029710a96cc42dda3b0f32d)
(pk 9 35 0x757274cb8cc6efa9f6aaccff471fe8bb48c144485019b2df5233599197fa5f437251b9fd24c4891e978674f88a68643891be42627f3b9b177174d273f30e7e8bb76ed29a246cc41e55f2165512e8f5d50f3c4cb2c22f03a596886652603e6135ae2462d7b2e39ec9efbe2917c8ddf45e96ce03f9fd8185e8c6abaa76fa535cf30bc8f48df271fcdd66b6137359badbc0af63696067f13a2be91b9b3e4b083e04628bdef41f02c0ba94fa7363831dec6ec723a4b2ac8943e556c5418e6c774d6f83e736f9395da127b213c324ab426a487f4db6de679da58194246f2d7032848de004af2a4e47e2259213ad8d8e8aee13730665052ab7b0aaa96d76175178de81cfc773d20a10b61b3cba1481cf9a8ce0f757f81a19ecb9cccdaa5d37cf524b655f717d1789909640e4672a296c25bee0b4ffd45ddaa5231c9b69718afa1ab4852bc0a3e1e9ba05de5f8339cf817399cb5d46ee6facf9213227996b2b49cc36106b1527c924bccee6cafaf637638dd09769dc158589d9960fb5))))))),
(br 138
(pk 8 31 0x66775bc3f2bd1954852c4a802088de366e3537c3f5bc110388fbd0c35f5090d6a435e2eb148a1487ec4a0ca323d2bd08195d0228c852cac25d75131f1dc7a5d06671bdf904c4578f4420dde92331a74250263ee21491aafe7c5f9dc89469c7a57a157ee7bb1497f04c5c294303f71aa7c8193a4bf1ed9814a109c5616974e62061f19acceebf1af919cde1fa12c4ad2332bb29ab346419792e9dd7e57904fe62810a0f)
(br 136
(pk 9 34 0xba1fba6373e83b1a71783e361f8de8cb6bdd37fc1f0a463d38afc6c8edd8b5caed6f1012252e84cf45c69d941419426298af4e7f8c54297123a94b25768abb3edf33f57d244c7c5ae4b0d0cbaa95cd448941509763a55aa5954840046f5bc432659178dea2ec76d7a122d70ff4e925768107f3ccb17c9cc345d8944d4507607064111bc3e460a8a0cf2b60fa08df579fc2a51b7d3e79e9c3c1b5d3f91b3bd8b96d7eea14968bd253e1f4083241f708cf40fa9034329a027b6bc063d1f22524abb409f7dc07aae9cdf01df9ee19209743790527c819792f2186f923d5fad06efa754ba6805f59545d0766fe2a2f032bd2afa6a495da04297e07148a1f2ebcb54148c82d614f307c7ab60384b3c4b435151f75425f46f65390337d9552acaec1ecf2bffccc4914867ee812eb3b5a124737cb58419131ea2ba80cb2c226e6bf23b5cf837ee474f8782feeb641212c13c2ade51cf7fbce9)
(br 130
(pk 8 37 0x2a5cc5d858a9be1f9e8dd895004a93301c54241904437776d7866af311dd6c37a131924a9a19abb4090262066f87e8ac4a08a123ef72e819457d731731512bb2ebdd02578cd848ec4a8021f549df48ebcdac6e2e5d654138a5b12a008bb492cdfe45b6551e87e62b0241032bc1397eed2fe2ea0515e50916d8f4e67e61411bffc5d107c92acdecfcb68c83f0ca480dfc6fabcd7fe3c83d2f65a770a0fa28dcbae9c66cfd247b6f0cd0c75adedfe75625e0f95d9047aff050fc6ef7b3)
(br 124
(pk 7 22 0xe636eaced54f9c931df588e66c3d85c44c5e46a2965a0cd15f8bc77ec96d0cc4b2848deb3753396d667a29ab35fae86f5fc93e9d3e60cce49e6e2eaa2462f7f0bc8c99454517177d2533117ad1ae6e2b4e7f2e0728b9434243eff59b553e1b62ea4b0f118d7b2d3a234b171016af8daccc50917bea944ca69f610342b5)
(br 118
(pk 7 23 0x152634ad2460a33106cc1ec272a2374939b397130385c0d1b98b9b23be87d9cb6eaddbbdaa37464c46a58bc2ca58bc841ce4b3e20fc50191d1752cc17986c460c680cb814854515d589250f98b4b12a24e46cc9be36db45d31dd54ce8ea75ed2c8c4634846e19c645ca2962e0f17e901f0eb0bc3331d39e35)
(br 122
(pk 6 26 0x3d1b045e469c6f67a12416f8d81d52d5f35d80095d8b5d7e3db7b3b3f46443d38dc1e5f8f47c1f629f0fcc55dda414665d)
(br 112
(pk 8 48 0x37692b7c2929baa7672cac28129ac54d48c74d8ec13db5e1f904f065d3b2dae9a37a12206296965c46f1b7b2bb4248c752cd8e6f81852081d9fb5bdeb12ade7bd74e6bb0a469d156f0fd3ec47a7713b9f5d2d847064b0c76250648278d39cc2adecfcba8165b4c7c814a979363a7dbf240a6a5c4d8e5374e5d1b794f81df93f9e7138eb188335cb399d1f0320a5b40b3cbaf2065dc4d090fd52cfc6f358ea4a36e227147b19118e92759051974e350fd7e3d67a7d5e01b58eb3d8596a5e43c352f)
(pk 9 36 0x35f2cf4684bab29ece87e17c0876324119874bba70f75ad4b57f0d4dc3e1d621a030a6b35b11a8eafc636a311af643d332e85f4e707e20b15f8d594b23739e6791187eca37bb2ef6aba8ba19a86beb48d8dd3e3abf2af9aa12b54fa8a88f1b494e385191b91de40e5a0326fa17ef6a9dd0d948dd435c83588746afe07e6ad2139f0a231f09a7f58c49fb56b602073287f0c636f2d5690cdc1ab92e07e1e91dce0b8b60dd4d5094fad40e595bd196123b882b2a19973875dc3ef23338f9fc2eeac47ffa1c9a87c293fa32ee31031a0f6a4ddaf9c50350d6a51465a979fc6e0d9f0d6a52c986be57e3a1a8b8dc8e98efad55f8984d69186b93deb1e658d4a6431a7f1bb540e362e22522abf11e071b87a4265e5ab97137653d63b9c17393686059f4087de47d361f430a4cc374a46c239f6457f5abbdc5ac6fcd9f2405324cc0d49fbad72bb3bad4c43e1fbc9be5d465a48959f8d3b3cfe410f)))))))),
(br 138
(pk 7 26 0x1d2d314b6abca28b5091c1e9f7d77a1acc6aeaca6a92d19fddef686356559ba91dc8688dec9b59ec4cdc422eb37914f2df9ee426c694b227d8b96cee6deeef764f66e1a3a455a473975431d748696fd3012629a2f1ce0f99e185)
(br 136
(pk 8 34 0x1c8ba25d59c6603d651965b0448a14331377ba61f9bece8a723e037701ff80666d32485d341e4162acf2d3f8bc4d13aa471ce67d6965afa17a2476528f3364b288d1775199c898bcb477e79f3a834d87a4fb8f71ad6cf2d17bfede2d0d0fbfda5c44ce5d52dda93e47b8d2d2987d15bb6b17b3c14eef2ffc22c97594a6ed7177a941584848e891b348d17137d039ca310a2bbc97ac4ca6ea0f173ee73acecd689ecb08191b981fd9cc5c066ceed50fb49448e8ca6ef76b0afd2dec4c5e1a17ce7fe7ba9ed6c3)
(br 137
(pk 8 31 0x44bafb109e746efa0ad50fcbf3fc7de46e960dd93554c4d1ea7da5256a9d964b48e2d3dcb108457a9d3473a6a69f6a93599bb0f9efa94da5aa9dbb207ce10e738c562452103768e96b2be84559edd8b9b1c62bfb08684ea2ea8afaed1d051b86866fa6d84365eca44ad3ba8dbdb118970d868bb081d4c36f76f3ca881bb5deea2f67402ca410561038bbf9446f5644961ae28903a3)
(br 131
(pk 8 28 0xb3444df4fe9f436abaa58f4a69d89cfa86f2417576b6d179149d2429688c5e5a1bfa27ee1982a185e4fa648aa8f784c8cdce2ba5174d25c4a77e1d4b756ed3b29973fdde4326fa9dbdf380a4d0c6e2f2208ffe882afd66369f754313909ed56db522ce8e6ab3dd22b22368662ef7d4fb778448f4e94e2ff7d512c847aab51577aec6b35a7765aaed753eb8babf9d46f6f793ff3ccfbb22e021ba533d1d3b614ff3)
(br 130
(pk 7 18 0x5c281bac3517d697f89b29ca596b38fb9cb545d58525ec0c143bc3e66105733917276a73757b61697fa5969c9d2d48986733a777d130f84d6b09cb284d945c6f3bfc6e820efb1b8d964a6d5675fbe8b9fdde26ca5e43b3)
(pk 9 39 0x3e2f07a7c66d2eca2b8b7647491b10d10359a94eccb1ebb45d3b679fceeef3d9ee5bbc5d66e41998bfcba92fb5283c7a6f8db55948ddeb311a3fb9d092afc1d0dbb52bbceacdd5252d44a60f176da773fa28548a8856b38dcb2fa2616a1c5598dc5ebf3fa7d248595d474ba03210bad657d3fa7c5e45cf690ec932a3a58dd66e4235be442f28aef1d2d1b87ed277053aa26181cb21de2d523e73bc74ce5d848d94d9a8e515d5d34948eef1a9ecea58bc6e369f20b3c15f417c9678dbebbc151b28f725140f9c930cf62373e47b928a46cf178bbf84cb50f083dcec41f6a74c0e039ef7faaca6aa39ab12dd91bb472ef6f8078af77facc4614c59edd91dde74ebf4b4eb567bea95ecb8e274d86d1344ef2394daa62ddb2baacdf474156a9fce448db28d40dfeed2352b0ac99c84065dec535012ca880b13aa92bbc8e9155a739018397eff21313d175180e893931231bd99136f24bf61f3)))))),
(br 104
(pk 0 0 0x0)
(br 138
(pk 7 27 0x1f8a7249330fc4d1399d6dc48c4c5bf6496f86aba0c84f3e8c95e27c6adf2e8dea95bd150bdcf6eaa21acaa9409947dac6afe0d50bdd3e821ffdc4e8ac49f20e919dbe26817b693dadba733938cc6f0f98f924878df693f9887c67660d629085)
(br 134
(pk 8 29 0x19cd5cb0a32e60896df4fe8696f61489a13672d7d1c49e17316f692c7a77330d44e777d369560fc273d7f921bcdc8b9e1fcf57467c96f896faf66fc941d84fc19451b9740762e6bb4ab6553f96c292d5e1a9dcfe57f903f27a90f4e74904413b89da5ac1588549a7457f209dc866f31693c9fd9f851bb7f313bc0c885d25acc5a67c612643ce35464e596d62516b8b80085241312eb49fcdf134153e5e450f)
(br 136
(pk 8 31 0x1f2df6536dacf7173171786b39ca893e85527bff5bc1e7f491387e3d45a28a42202caa72c4a34e44a089be5d1e8df9f678ef524fa08550bd3e3d57952fe450f27c9c4b6fa2f91acf5cd14cce6fa2e0f1786ff91913dbc1f23b55b5e08a7cfeb787e680957c296789c14ef24d9446cff1eb9768689952856f45461be8e1487e1f4eca6ed4089c96ba92f62f672d8637d9ca936922bd19ddfe415bf4829338d80ec2ae9493b904a6866af169bd021f09dfdd3ade1bd8575522ff7)
(br 132
(pk 7 32 0x3fa18e4ba8b3c4c8c4713f308714b47d9c2bd8ffe41f96fa57ade3711bd9fc144736b79ec148d4c33c217ea0573fa5796c6ecf9233c96f904138dc53da190cdba94c7d895004df1e8117707fde90d521f1f8b7e919578dfb7900504aed08bc8259420278b5d31d9fba72bb044b50769dbe8f43549fa487e44a34e154af238bc27e26b3d190a4bb3eb3)
(br 124
(pk 7 22 0x3673d289495984f3ea27277e56171134b2d2329a13be9f7491c6cb524ee462686ce331dd75660894f49d66148de92578799d6641ff1afe9646ca86729f1b495148b4bbc40cb5954b5462345b2e5ab33a0781f448ded1226ca5a8c92266ce2eef2ca496cbc621d0f5994c4d848df45e9f48a1)
(br 94
(pk 7 23 0xd66ceac5025b67b0a45fefa2ea2465a2686d22333e91ea4545c48785d4c427ff67a7c69ac9a48f939244fe3f934c41fa97f837a93d246321fe33a4739e429f06f96be66788e6dde1a2ed65a913a13ed39f975f46f36cf2d79051d6b489dc4c1933)
(br 114
(pk 6 25 0x6e41465e4e59f809e6b5c4e59e6ce534e6ee96b35b1e9cd082968e4b4ff73f6ef05750d3f9d1bb43ac0025e1785e820c90214b6cfc6e1fc883c819f)
(br 112
(pk 7 27 0x23e5be6558115e82af06447ba695636ba68081dfef6329a7fd48e7e632378f46b7f8fbd8dd8e1ea9a59a08de576f24e11ceb5e78413c9c7e6b1d4645d95e5c59e1e6781e3a1934052ad07613f7bd527e2ccb57dfe37a042a822412bfa738b541e8154905ec3eef2394d7fbc9743f1e89dd3dbc1f13bb83e14098fbeb296b0fb176791a183eb3e65373f1c79cf9fe5e91)
(br 108
(pk 4 6 0x2483f2aacd9e2f09d9eb33d)
(br 84
(pk 8 36 0x1ad4d1d734ab9214904599395497484fa94ec3f397d0d1b09fbd8d35e6b5c1e1bce02791d954ba5796c956330a96176a42293fe67e33594951674b515ff1373225714335dbb1c07620f4eb796c3f37c110a4ba0f1551908f58eb99fe347f85076102ae9cbdb8bbdd39d56d1935ae027b3f690fd249a09ffa4f924bf87275444daded1907905c4665b2f09b996cf4534d63a662686975193faa4117917bb8e6d6c29247115613f41d80edef43f5bcd76ef35aece6fa04665d1ed48bcee6e3fc350524777f1e8dda59fbec89a4ff9e4b3971b3)
(pk 8 35 0x672f34d4b54b6b7a15681139dd0c110646e6fc9331b6775176aa1bdbb1d35ef632bb75aee9c27edaf1b912a008d3a3226974b6d22717ff84e822de7836df130647ace26a5b896b5bd822daf1bade77b334b3ceeb3f26b4b2eb98dc5e5b7b20867e5827a187e7740c89fc0ff22cfc82eeb367bffd87e3c9fe445c2abfc9192e67fa48443f3ff3cd9fe3aea2e5aca2f4b1bb3cbb0cb3491b939243c48f159969be2e1550ce486b7ffb996c4e0ca4e914896df199032404f119bcba410cffc6f934ffa924432534ee5124b9a376596d2ea1b1294d135e566916d7e7e1bf456c6e7f97a55b2a89c11609e490f3f85)))))))))))),
(br 138
(pk 7 22 0x1ec8508d566071377a7dd48eca3a370d72faa519b494a26422d9607083a43f1bd6f21032bc3203137725968d9775477924081ad9d47c07ef19fb887c957def58b86969c8ea7659495ee6bef3dc36ababb4f64cf77bfa7b45e39ca2d57d717562540137c66272da49690bb1c6e9f1bd66f37e06c5216561079885)
(br 136
(pk 8 26 0x1d33a6929d336729d8bfa96997dc5b522df61b74e248c5ac0513f5da1b17ae96436142d93611782fd336eaef01fd2d1a449c96bdd95148cb2448d76bd88a9948c4ce981a246837fc1bcf54d65a5d7f9cb99cc68351bb51c1a23360aea9f1767b9b596d1398b965d53b01cfbd94ddeed67b08e51bdc4c5e890d2d86177d71654327fde7cb3f9da57ed66946864fbdc18d20d5ea2031e99822138fc86f703408ccde19d4995ac8d521f9fc3c275f8f88c466daffc65332f07c15467a45e261fbfd456c72a226f65b7fe79ed0e9423ccff68646a3e46fbcb289babbd45c4e48e815f8187d09ecdd908f95ed2bf35938183c286cb)
(br 132
(pk 8 33 0xeb3a25e466a571157cbb29dce60ccf0dda461a431f218fdde650a4369602e27744852f2b511fb678bb99a47c7ac2724cca8f14af2d7d1b8bd2d6f16a96131f2981c5f9cb41f063de53716a35f99c69ecbb1b9e617ad48df7499d9e4eb673177d23030be11cb3d48e44fec73090d1c83827eb53d2ffc9641492817ead59c5d8499edf694ce6ecf9249739f733686f62eca89625490b4f12969d82b7fd8caed090521f0c814de154ca363f2182d486d0dd8e576db4190fd25005090027bfa22c913a9887197716832d83eaf3a715585064405ef5895242aa00b57cb644a578d3aa5d8e1f95dbd8c6fcfc37cd9e9c50c4e149c95e77032d2db3f1ec09ec6378d3b08228495ecfd243f9f07fa8bc3a276f14d4142b3)
(br 131
(pk 8 24 0x3e99c46b40615d46ef25b26671f1357ee667230f1197b3d665d314be9bb2b31311d14b67172d85fe8b6466e28a3b79473dd406cf62172fd1ae8331f1300ee983b36789aa6874aacbc46e9acde43c37980df912a76891a72da12a56a8323767c933f31465e52ac3e84b3e2ff86f09ace24d668a377fadeef751d4b73512d179101e0dc48d66817f98a1a59cfe81f24e6477e89019309be91a4a88bd85fcc22f5f8d97566775191389df7)
(br 129
(pk 6 30 0x6891b712cb09fd3b65678bcc5fef72133f9acddeed198291c730d2cb51b7f8bdd33a71274361be6ddbdd1226ca73d90778ad5cc6c6f6f06f9f909ad7d6b)
(br 126
(pk 5 9 0x8b6abf238db49c8ebfc697f8cde5462908e4ef3)
(pk 9 33 0x3a6065c9fef11e4277599d3fa372c86ce40f0cb321c26ec866e9421362747295aa42b3778de0f613f857680e4fe93bda4da4aea759db54e9f6bee73a6470f908dc157632af9dc47b3bda18dd1e6651be2891796814ebe80bfcb273ef71449d9ca779b3bdc83c03b2b111e57a49657e5d769be8a72f777a7c6d22847b0ae666655a528296973d9ef2bbdda2e5e19829d48f44b88d9c96d99d131cdf4cb3e722e3b14af399b8180e76b8f35bcb4ee2ec2c5e4ef673d85437917655f97ee43e0661432671693d3a8bbfc883d3bad5f8db98dd3e0af23a872491050365692bc6ef2621fa91fca2b50c5c75a4bc1f6a22e744a4a0569c53ddbcbb2917686fa6ff4948e420777a76cabf0306f391cfff6071376a27ab08ba8945fec2ca2e0f4facce9d7e885256eb3fdee741d2255f01f2aec65013aed2511edd874d8b2916da1f909ea2ad2928d91d95cbb512ef171b96c3ee9a889b386fc49ed3b77eec0dc475d9b610df4dda7b48a113038ccceb67b03b3edabf01c5d2574da4153b07bbd8484f0fdda5011bbb3fe9fd674fe877a8c56875dbeb0819cc88b968e8cdaddabfb56aa1cb))))))),
(br 138
(pk 7 25 0x13267f0eae8d53e964772ea23c30d09971b30ad6b7d20b4988277f310321f714d3710d9afc793b627d8d975aa3a1ad28bb4a5bab586bf7124c1bf4fd0e62f12097e6eb324cfe70cc3e44a10a030f)
(br 134
(pk 7 28 0x6a5a72bf33f929a1be8bb0b99be81424198642aa04ce4efa84bca4c52fd742d8af352062e86f920af2811983f272bc7b226ed9c3794dd932ea281be8bbf8273d8c8e5c594df1e968d50473a43dcf249b924bd3e620f)
(br 136
(pk 8 53 0x19f9493f3357a8abd96a194ccfddd0913f01fd9222acf5d99fb404078abb1c93ec6c4a2bcde4266bcd8e0c831c06362ccbd8c18e855bb1d8aa9a154d302495b37cd7603b465d3975846f8d9a0213f35dbb1d005895ec68c8b5caecee81001425a59f96fc8aeefc82269088deca6770f03ca6ea92a1bd8b831d9f9b1db5e84a6bd02776979a9679fca9435fb4bdbe8b855409089af284c52fc7e0fcfebf494649c795285dddfb1b0fc7a0f6fa490efcfe061559f89acf9f11c6c865d9ce5f5d5ed9f9699c1f3e19df97f52c21e834096cbf7ff7036badf340459940afc7a579dd9e060f08857a30cda6480ed84115f9683dd5ed1428af5f87e26aa7fc420a772f)
(br 132
(pk 8 34 0x922e1f87d19549be3d2d3943ce476da8174dcce6dd91d3b72e2467bef133d9ce11fded6c86b406330aa5c47431f869bb2d832a974e36ef67f21b17931426e6cf443623c34ec34af2361752d790fe90b6e47a06ee19cb219dfef6a768021a7f238220c96c338cbdeb3f54a0585a5092bc3f2d7d754b1bceef39e792f1b88a2ef26c0c3427e83b234b7d2d8dc5e7f0fb4df9ed2502e99652d44759fb014253b0d711b91be91434b49b0b9bc8521b9cf9da1f548e96b091c190fc86cef6db54474b5242831c5eea00223d9fa12f7a8029f1e8196d083e82b3)
(br 126
(pk 5 11 0x45a23a42d6f6260f89c85fe1f8cf98536fd98dc1e9f)
(br 120
(pk 6 18 0x315a3fe066fc0ca9334244caf0ce49be7f9bc1fae8023ce2b17f16c62ee332e87e1f17045529254bfbac89fe1e1357eff8c8bd669f)
(br 116
(pk 7 49 0x1384b547dbe22acd011729831c5997796a0ecd8e202daf6afa6bd005d335dafdef549fbad70aa8489be4076e9c1fd24254d67e8c8321fb151e82207f4ad904fe379dcc4632237c29e43d249113671749f7029be5b429f)
(br 96
(pk 7 31 0x389c5cfb1705656723032dbe898d30c8d2cfaa28c89fdcd3524728b3b11a7edf975e4e2963e13061723e9a7c6b494c83f552e4fc7ae98d91bb54ace2e3a1b864777b29c9ef7e71c2357dc9cbaf291057be61b2352b496dd3a2818b6c45d95f53fac0fb59e8b5dd387e2626880879d39043ef20a1fafcbad23d03b3)
(br 86
(pk 7 15 0x7274b9c6891acd9df5225d4513767e919f49a450d9c5db696c4e35ec17dd250c1e2721df91b8b38ebd80dd976a8a2b8974bb282f31d3a2ce26532d65037d0d61078beb)
(pk 9 27 0xdda18f42ee4c42fd47385f4cf45c512210a21850f9b0df697e8cbf7ba7691599e629887c196151693aeaa24360dc4868d27bf9a59c4912ea529a8a272d77918ff47450cf7fa7bc921850f58924e2fa14c41eef7b87c7b9c7ba37552b545db6b3d99eed29184922367bb1529759c628bfe7ff6bc923665782a2799ce7c6a279966e47a7fe12ce1bb53e620f119b4939a385c73cfbc7219dfc53985112145c1eb34273ea77d139c888d25a500a760a5376baa7d2dde622ec2911a5a391bf6ca741af67ba242068ca48d8ccc489750d1b7d029881cb0a6a0fbd09cccbff2cb2251d27bb34f9141f214b602c5da3abf6ab481e6ccbe53eff4ef3eb1afd8b41a5b49ad4c7bd73e72155ded57ba18b9185c8a141e9db8b5545deeafa9f1acac2e64c2ea228ff8d19be82875f739de2efacb2221f67fbaa63a8b2a1be94ac4666fa327fe73cdf89ded3b6a90918e84ebf0d0a913d81a4aa2eafaed4897e6692373263b4745fd969187e6736d24105315f84f22488299eba9)))))))))),
(br 138
(pk 7 24 0x8e1d65233fbbdd56626e434f65dac6e6536ed7d717f03437b778f4e9bbade476ababe9d49c190f89a052467ee2d3dc1d0d1748ee2e337b1bb1cba92375bd3e37acde6fc376ebb1abac53fa05eed52c8b917e9178acc3d0f1ccf8d517db58f5de2e36b7968ab0012bb2bd665d40be9ca10bc94b1dce6ec6cb43475d52dadc4feb3652317079dcc5d3038551)
(br 103
(pk 0 0 0x0)
(br 136
(pk 8 21 0x3dcfa35d44c8cff72659db9eabd8cab4e5ee2e267bd6b4efae2461303b996babe8d929cdadee1a5a26ff794fa77a5dbcca60aed61756b717b657d13217b91917137b8d3f831bed68367675a50394daac045bac5b22a0d75d9cd808bd22a071bdd8f75ae6d5c27bfd0ba306f6b2f4c0de6dd8b709cd57ce73b01aab76b281dd33dc9b591bda39ecb5ee2f2c9757e4feb7f9fc264e13cf0787e714623726efe86cb294662c94daaef5bd126d9eed4b1775610d137b1796c30db89cbbc8e7f2d4b769eff5ad121f653283d0c5d2fde7)
(br 137
(pk 7 30 0x1d92175079fd4a8a376a968bb3dd37d4ec0e212d4b3f83c5b260c07a4063f109b22cf99ecc070213b5109bbdb474b46dde06d2facf1719a76e9b116512ca963a5a2f035ab4ba62ecf03bfcf584347f7f9e4986d4d6637178286a2a76622ec21d4b1b07019858c0bec892275b5927f86a3)
(br 131
(pk 7 29 0x2317b3da5aac2807b223591abc9fd662e26eafa8662490a3137389b1186e5df629267c2eed7177b76891323e708f88d94d2d9fd66ef171ab3d3eea0637457fa49e9c5688e269259055996ade377f8e8bbbc6e4462e981daaed7177a7cefb31d337d4d5d564707beeff0f2d3e12df124fe780fcf34b)
(br 130
(pk 7 22 0x3aea53051b9687ed5677d65131777c37d2d8b96afdd45a4d021f3909830df09611dc14223d1ed9f28ea2afdfcce96eafa34e470aac2a93b82b1b5112070dc44794dbb1b617b82abf87c6e777791d95f79806ebcc277f23bd9c9dc4c3e055a3fe5328be71bbfd0486d3663d9d2f)
(pk 9 38 0x3fc8c0ec2eaca0f17679dcfeef2fc97ec5b2ecf216ed66e5da8046ed1babbda5945ce7dce81d2daacdf2afa4ad2f223c4eed2cbdb2ffb76532808dbaacddedb45c1e773fa2854485d6b559c6efa26230b94cb2b50d9ebf3facc6dd4747a8a1d297289c5d0932a16abe89b3c5e9f1b9edfd2566e4925be443c4451fdd76365d3932eda3a2e331bfb2d329ee29558dcb2922e270cf25e219637c67039c1792ed679fde5de474f9ddf5c566e98bd8749a8cf1ac5132264a7cfee2397b4fbe8de70b918da7c1ce25e4923961a8f41925f6188b9d27c8b7099d883ed4751f0319bc9be815a974146acf657d5998bdbb20bf56ab2a246ead9974d0de40c0e5fa4851990e948cea748e43679f6104d0bdecf276bf7572295c819a8720cbcbb512c04d5d59e622fecce69e29f39033b87c5119bb3655f40a48dd69cc40d257d7b74d845cb23a45721beacf1aff93e1b2e06d5231d1987bc47fbf16649de1ec27d5ff5218efb5afb874f2879c8e461779314f8d5f4db3ccf664fae875d78994ba3503316f91474ff86c23d37efc3a86ebed0f3))))))),
(br 138
(pk 7 26 0x4259c944b46333107a1bda7c748ecaef598986bab909aeb5be88684197d779889c4d6f40a48cfdd17b53e1a3ab7b54f70c6c0e13d65d0dbbbbc5d2cb6ea0f3f9f7dd679cb796fc88a6614f66e49bf)
(br 134
(pk 7 31 0x3085cd4332696ce677740bce7eed92e9c37832c542a97866517729a862eb7abdcc4d1dcdc2f6f86aba791f0a50924bfa7c49cfc3e6f8dc5c5ef259730a5fad8fe3f9a82852e9c6f1b9dca69be1f17bcc6482620620b1281d4a8487ebf2fcde2bcf466621e9fd6c3e40832e8ff1429910199dedf4816fc5314b5bc6e1f6b7517d486ae9caf0f9887f9e0f)
(br 136
(pk 8 36 0x1740cc500116b94d4ab3fa12ff2bc718a7f2bd9457ff8f85ae6bb0fdc4aed955ef52acbcf6465373176af904f65b4405076caa57613f37cba8a95614a9b78de4100ffef7ab795db57c82202caa379be8a3d3faa4bb7e17853d39955abecb688094d40a28322d7001063a6bdef4d8e14904147abf46552841e92450fe7e46514d384d5b1167c18193ffb87f0dffdf8de8cbdd14921e0fad20974d67bf19f27e04f7a14aec9cca37b150de5e493d6b0bc3276f3032a6230f139040ff707b2569ac8cb6e9d944635bb2089c1f9f92c5e0c89c28145f0207c50f73cba6795c44c18e03b363b54405abe34eea848bd4a071bc0045aeed2c88c9c0cabb40aa41e5d1667d156f490deb64b2de7924670ca9ff4ab3ff9)
(br 132
(pk 8 39 0x49265977851347af21f84c691a8b08eb8b99c9fd94b45cee6ecce2794348e4636e2811d732d613d8d86b906c55409689ca697798a1d170529b08d88f4ec5565b4004aac27edaf779de26db4b4d3a320729a2740c5064ee8495eb7a12287c352d3b62554880a05d6ba93f40141da32b784fc0046f064ee7f424af79198a48a26ed732050977a8aa32e6e21fa4a592e7f2bc42ee361f06ea7303fa09e5197de71bc8c34b4663af206e6775bcaf754b7d5d3387c295bcfe065344d37cba6e1c9b277ecb40c07bb3d9391bb43e1aa29657ba8dc14fefb7e398bc543754b2d7d0fcaf5bc4cff9e211bd9fb157d2380ecd762021fb57c2a8d395e8ca1283b09f9fd9ef25d0319cf9cd045eb3)
(br 126
(pk 5 12 0x1c54474a6b32d216b7b13231eb09d39495ad95ec6effe60f)
(br 110
(pk 6 26 0x5a7cec246d567eb34b2d5a46077d1bd4aea96e657ade7f3de4bfc5cc59c69cfd88d0bc8bc1f79137b3fb3eb3dc4e8b3e0d3bd0acd952c5ce45e5ad67433210a37)
(br 102
(pk 8 40 0x591303809e6b5c9a9d8d190647dabec55eccaa8c9385565b48279896d1485259fa45e5d38cceeb32bcfe7367495ad3b7577919cd9fe9645c63023162a8cad9699dcfd9adcd23fe7fd98ffe691f22f2107cec48199f3fc859ccfadd45e5a4603bd9d10abc4f2874ff6fba74f9fc8434666f1ffec6fc887e48e73d9311e37cb85e66db5d48d0c3659fe1fa4566771796de524667fbf0e88f9a2bd968b39c777b271359916459788df1387c1919a086f97a4bda596d22773fbdeb2831c69d7e84a55bfde566aec92ff37)
(br 122
(pk 7 30 0x24715231d23171b4b03dfbdb1574e8c89a37aa5e44ffe0ca12410e91c83ee7fc083fac6640bbade5a625bdc57e84832317761209ac1bdd2284f70aa433e736af8d3974aec196b5f95e06fe37)
(br 118
(pk 7 25 0x840c2706a5bae554d781b151f228642a8af8c96d24d54b131740a00b596dda060c8dfe45564d793a2025b717794dda1bf5bdeaded5f3543715464b7a14883f52cfc6fc92f06be23e6fade0c81c405abe9174ecfd19212f408de5b8485fee496b07efd22817bb3f53481138defac4bf37)
(br 130
(pk 7 24 0x40b6bc3f2bc6f1e90cdd0ab62a576155d39be207dcdf1989d04f72bb7789a84a1aa4af7b29a625ecfc378cc5e373fc92e9027719b3f4ab17f26b3cbf9ddee271f212c5629e9eb16257bd0fd455d38bbab3f2d9be416d78cc4d1bc5e3bc907fc9742d78a69c8a1f1befc40a121543f416a84fc6f7bd779acdaa52cd66e8c902f77f792d909148ff14eac426b4410fdf83)
(pk 9 47 0xd84f5e72339069d19d004b61543f7f2e0d19a7c187715019bf62a4d359af39a0246535954e5523a2f9f87a330d6b654ff38a410e91daa861f94d95894e44c5c7f7be6461aa52d2daa467ee0324e5b5bc0d8abdc7a8154bde9053e843d9d5158cb12a245aeb7800b996ca6d6ed4ec69c66a90fd7e426f1bbdb3957d80831c8c5dcd144c9c04f3d76680a1569d8c29209ecb6a122687e8175aea4fd0769af6d784fc405abef7a3a73d331bdf57e1555237217bc92bc5e7ba485d459c8e3ac235ec5e0eaa7dd4a534913a281975082f12277138fbb0b28687a0c6fcc1be2aca0c81a2bdc4e66671b2d1d0d613f8beb112e3245eaf770e79819178f8cc776254b65567f8a8fe1f274ab055654ab711742628ee0cbfa94ff927c6dc48e96bf109d0d173923013c666b5c3e717b23616ab35c493eb50c9fca1eae908bc507d4d09d2ac52062247ea44282848552dbdd24af1b8bdbe44a886b3b281febcd0ab108309c365bc83d534f767225ddd3c640c8b3e2688e2a87a3e7bfd796c7109dc373f07c3afe77790ab521d735150fd4a2d7001794f818d389cde731d331b9ee5e671dd087c5ef2a21ac22e9d818dfac67d6e6855a76357b1))))))))))),
(br 138
(pk 7 23 0x92f613422125a377b28d44dd5661ae5da7f437d695351bfbbc84110fd091e9be1357bebda044e77a58bb1349bf6f09e490242b6491f07ccfdcf73b9be1f29b0a58ccba42374f8deb379bf3e9e46ff63935174b1b2989847eb2c9ed1467c739148a850c3ecae2f7a9d832d20f233b9885)
(br 136
(pk 8 29 0x35a89b46ef7b3de5051334a883a9497129f7317614094de4e6f6d51703614f94c14f64d3b3597a5bdfa9dc21ca512103794673537ba7ddec2fa2f7203f686c3795645f8bf513bca7cdf2e9654afa1fbde294407f415d53ec22f0dbe898bfdc0506c04b9ef2dbb1a3ac50fb094dda1f91bea49bef7b79fe9f11971789afdccb6cf656b7d217b412fce4a6ed51611752a7c6c47e6f62f0d758635cb7b8bb2bda1e73156791c4787e271994c6dee5b5bc4d148a7d67fb7bb5d9654a6790bdc32a2c2611bd27b9ee5e9f217929b3cee6f3087fb42f1a719da1ad)
(br 132
(pk 8 32 0x39b7c3f033bb8b96a91c4d443e0a13171d2cb2b760a805d43eb42ef61fce1a09b2fb27098b8ebdbb48dcd943415d44d8116868e8dbab3bbd941173f2677f185edcba86e7c5434b7d1b8bd6f0a79d9474bab53f919be2e8f9f7984d9de53b3b87e532e9fd9e063a46e6ed8a23370dc9d6c36e6fab517afd0f499df5cdc4e65c47670d8a5adbc974a73f27b230d7d73265f85c9ad4186cdd9f24e73e02e71b7371612ab0d955c528aaa5ccb60c8669c8744279f1d1bf94ce07f66a96fa80c14ee37ea4ddabd85d5b696d9f8f604592396c6c6f40ba8808556afa94af0fdbc5e4142b3)
(br 131
(pk 8 20 0x1c44c0dccce1e072311e1f31751f41b998b39c4db3e28bc752c6f88d65f50d9dd5141f62d6370fc3a46620c73513606877e74ef251cfdf419676b1b8d3b4b3e4ff8c44d9d6667865a2f1d5305e8c260c4d1b732d1b9fd2d3e0af27729a1ae86e93842f0de129a180c990c4c284fab99ff14b45e44ec91c0ece8951199465a950cb5c417e9489309b48bcc4fec28c26e7d3289df7)
(br 129
(pk 6 23 0x73217f909e8a332da945ee2f76a8d88415de7f6783d0d4a03979d17134b3945cf03ade2f4b0f9dd4aed20a76c27f057791c75ced44bb55afa7feb65)
(br 126
(pk 5 10 0x228eb5bfc363715c916d46eb37b7fa8f343)
(br 122
(pk 7 17 0x19cc512ea590343517f9fe073a7226f6f7245fe427bb118f902ae8751c98eeb85de759f0ef6b5f3308dfff03efa6d09fe5dee7bcf88569fe14e6c41e1119f9afc15ac4efe37)
(br 137
(pk 7 24 0x96402c05457dbca94a6a2bd475dfb03a4bb2b4e805c93f449ff4d2509eaa76ed611b71653011b03a294d95fee29de701c0d2229f5178d98a7c1eddb28bbbce84c6e6292ef4b5a774d2248eed9d95851df47b96f2423d0780ef7fe2e9155d8c5eb51329a7dc5d323b3d13881ad)
(pk 9 33 0x197fd95d3360c9d489ce73bb0dda70d99f2a3a899cbfef373fe63beb081c470633e544bfded45454a67fa1727e0698ec2373d18a1cec36670a4780d964a779881f486dd789d36ab0ef0cdf079cc49477643593483a769288f677f925e25cdd99580f79ccf814c485a40c1ef6a22fdbcdaaa517a58960e5fa1a8ff9fe62422f4bea23cb2368901b96ec0bcce6a60f4df79fef73fefc6692bbc15cc852c5e5c75d8beab29d2d1304d3e7f69750ececb4eefa13844d215de26aa6287caf1b8eeceef4f8f4290fa1b49fefc4c7088ddda85594d3b82b122f9033bcce15945ceb0ce43e2bfc85efc0a0ce64c3ace06a236ead2ff2233e5171d43768cc6e9f5fcb3892275cd7e1ffe899694ce7384f55e648cf3b3fb08b98568e9783ed4b53d9d29b488f6a8d87ab52e370ee13b99fe96a91691bca1dff13912ea3a7f655aa457e1bff7d3ebba199cdc9101f51983c85fe23d9dc47ffaed1d2e7bcfb080307915f8dc1e334f85e61d7f8b87738dcee471b02e50ef7a7c4e434a436773265a9dc4d444eb4b52f41))))))))),
(br 102
(pk 0 0 0x0)
(br 138
(pk 7 23 0x650d7399fdafc4cbf9f33c30643687a4af09a3208df1bc1920a11c9dc1accfe62472dc496b4e585ec4d959fba8223796d0213b12bcbf3f8321f73de89cb66f8524262b3e9c1e01f1739e8673d8a0677311b37)
(br 134
(pk 7 29 0x19c7b3d7526721a8fd859e67f330a37d1346f144c9c6f2d4b408554f8cc27e1f95e370de290d44e4d09d147a265b9f9f47c33c2cf92228f46f9fb3c27e1f044fe5bbf24b98b9c95ecff20d4b46d9e26ea273f822fb16a4821eb10f56f1b1c7afe1bd2e4b09048aa9bf7d0fbcc88c4825abf671a899fdac1b919687a41fa046a08b58ba7d7e0c1e2f)
(br 136
(pk 8 38 0xa923bbdcdb5e9af0a5942fd924a3037d5f832492afc33903da68927d9ac7a4c92b6495445d853b0389bb1c0769af6d7a126c735d83c1967ea91bffd6f2de463e16f4c083eb4fa2d83e7a6cb59c0766bb6b54bb9fe93d38a93d0fa12817d71655bdde06c2e9da41f143f32b9a0111e9d89b3b591bebd8325a2e37a04eec2d20fe2934330f7496cee820fbff3c1f0899eca9684bf7f4f80c06659dcb48227a4c21e1f4f9ffdc379523e5e2096cff37c7c2aaa5246fe783e5b2f213a78a7b730fb3f1a76b23a1226ec7135033e7fcab3fb4f9)
(br 132
(pk 8 30 0x1d41993922d8fb57c8206579f5dce423d0884f469c3f3fa7d9ee54a7b2e8021a86472d069b080a3769dc926f3760c273889b9a5597534a942e9c8108803999b0d5103211f97e46ea0899c2a9703408a4ce2692daf650fcf5d88ab0647c09908aaebb0fad8e44c4d75044b79e5f9edebb67a046f1b2d9a72881bd9004d3bfc510832723367a04348c217b3ad5657b2b391b891f98e68ba667211f22ad904ce7ac55f52c398a4ef7a9f6f99cbc43267236c2467de6caf2bf07cbcefa4466eb3)
(br 120
(pk 5 18 0xa56f39833f86f8a2ecfc4d9129aff2d869e48a69defc1e48979ae7d9eb3)
(br 130
(pk 8 27 0x52330643e3d7f89c862a80e58baa46b7767e334ab0aaa98a3bfbda73ba1bb1c82c5502a9450b8ecab1eafd95ac4d0f9cbdebc87e06fe1bcfe925e79b33dbddf5d43f5bd66d6a91bc5e92337fabc7b91e5766f8cdd38321f452bd0949750de0de5fe963d59e90eb8bbc35cdf4e2faf7acff43450739b5f535d9969cb39b0bd2dad0059f8325761e93aa42a8cc5dd391def43f209af39ad9c7cf78a0aa33045a41b1)
(br 137
(pk 7 38 0x3da5a12e989cb4aad954a23daa9d87ed246c2db5d5c4b60d5120a95d475e5aacf652d17eca0128ac9fe847a0d9281239fcee368a492103c7c8e3ad27f45654edff9c47f53e4b44baa7d9ee2a52d6a96da499fe0c8a67f2378bd45defa08b3c345d853b03696267b3)
(pk 9 30 0x6fe58a6789494fe06c2e2779ffdc86f7d20dd2bbddab4e9d81ffbe9d6cc367bf7bb8ee3676f54ece585def6fac4b3394643219e8feb6b301fb37c877ea52d38de733eecd5721ea89089d66d56ed7ea2aa5039c73832534b672eeed2e652159b88f4b2a39fccaec5e7b8d8f347fc4cb5bb49118d96c954a797fea9eec41b460e7d13ea11d116934575311be988f3c270c623686e9a96585f3e5f8d832773fbcbaa7d0dbb198bdf514b4b97fde3f9a48f171b6ede5feed717789e72881968f4ee8aa53fa4bbd4546de5660f43754fb3a38e3a4c4b6d56ed4a069f793b89a3d03a49670820d1fa7b83764d39c66a523afc7a9f7159a25e459ff67f31a07ff4945eed034f8cc1e773fbbdeedda2476788d6a8f5cce65d9e2172a27b9ef440cff905e595cdde3d612db3d3e437b7bb3d0df90c0d941e62f73f86bdc5295cdee395b2162a474f89acf79430697feee61f20b3ccc724323a5271c90fb109c97ac85c8d00bb41e8672c3667b18a171436ec0d661a5146cf76bbcef67b8bfc0f988f54f794d9ec87a969d))))))))),
(br 138
(pk 7 23 0x1ec84215a9f6544bbc75ed663775130d727bdd8eb1436184edefad22d691b7d6a8b3de964775133ea11de484e42b6491f09ccfdc5fdd2dc585f43e6f852332e96d24b485d8e374f8deb379bf09ff69290624893686596ab3013552b4baa58b91297ee52b93d879ec9f8bc474d7e739f50c8eea074b2db59fd66f22ebf514ed95841e53233b9885)
(br 136
(pk 8 32 0x37fa89641e774effdc9b4352ade0f174669f28a5d679cfbcfef72113657b7532e1032062e72f7139f7645e1ffdeb1ec9ad9aa46a3f417930a51ed147e899191ca247ff3f8ba18d0d8682bb42fc5f595ac9ff79c3665ec9ef58f59e39466b23a2239309f532b59788c0d088fc995ec8dd4288fea186cb1d3f6db5ee1fa24e99b3aed7634c76ab6026afd4ec8e298d76b3a8bca5a1ad)
(br 137
(pk 7 33 0xccdf2ca015bd9e0f45465529156dae997419a8ff833b96de475f2115abda04ff4b9219978f4478e9f534ad59e8908aa4ab40e964cfe139f1edff399d2c84d99dbb44ba9405c474b48d45defa0653678b86b0b4b10c73d99121a3196370d8388f2cbbdd5959c8482ff80fc80c9afd25663ffb2598977d91)
(br 131
(pk 7 25 0x2323a3fe26513728ad05327e5d5280546377d67d103ba96c9422a36dd8f73b7fe8a48455bb2dbc828dbaa381544e88fde9f43172198bb46dc449865c4c8ef7ce11937d174fbaa1cecdb5c709c50dd5de3a4767517f8bc88649fd11b52bbd9d12b31b9efc54559ef29f2399ffdd4ef71b4e9df34b)
(br 130
(pk 7 29 0x15da9db7692ead25c0ddee21f611b1bbebfd944d6f394b2d673b9959c272db15fa4a2bab08ffeda40c145187cc757f0503717b172d39276a753dcb737794c479d7b5e525fe72332d3a3b4e80fccb5ca5a6213652d1bceff1ba090def66277ec8e41448dbdc0ea52c94d9df5944dc45d7ed52f)
(br 133
(pk 8 27 0x6efb46c3d89ce061ed99feb3370bf656a1743f65abaa80a765b494ce374a43463a751ba9889ceeb94eb841bed6ed6af6a25014ed25431d236ab8a3924b636372172155acc1618e9cb55b28196dd9073b4c4873b3dc1b763a4647053defd84866ef27267b37f194d9c884eb0988ddc5d56a5f81e2bb2597686c361eb51dce4359b3ba81e910a4b8babb33fde67fa224e86c0dc82b55f5448e2ed2f2596723599a87237148ee2cab31707bebd8ddfea259cf)
(pk 9 41 0x1b6ff8323379454edc5a40d25d96edaa46890dd9ba88f298f45d9e7f3bbbcf64296ef298bacdc82ff79401ffc6fdacdd5de8eed13b7695d8f411316024223d440c66ff07b8bafb6916cb94c8ccbdeb3f73a3fd0a4a189a09cef640eff83b76b4e4711ed289714950d2e8a7c1eb375176da8a773f850bad671ba95f4b2260983514b5a777b760722a34309e521975fb8a48cc6dd4744286f65d19876289bab2b3c06fe9f178dd2566e41d77154a7f71395a71bfb1376b5474b52c8e362f03924b917ce705f39fd9e5a138ac2eafa5b598bf49a944ee351b8cd80afc6c5d3e0a3a492f4b7781d9efa4b131784e2be905daef05174613dd84dfd950c437b923d457dce454f87d9c0caf5f9fd0d2c5fa4ce93e4cec426455b84070fb5))))))),
(br 138
(pk 7 30 0x2ac9331bc3f1b95d9bee46ddef6cec2962e7a54e2a0d62f4e1487aa937c6e811f4648a96e9ce4aec1140ade3d0fbdea323784974af1be08aa5094b464d8e57a48f5083c5783c66770d1a830cefc81219f01a0925fcc48606bf12f8afddcbfef23898f4979df56f7b49198d387d03eeb30966ded088419dc6be49227a41f71695107bc974af20afcee7f4085)
(br 134
(pk 8 39 0xf5cc4efaed35db088089ad5f6d7a6bc1136bddc6a01d8f8d38eeaf3b3e4277f92671adf9be499f1ba128c9748c8119f1989a37a12bf09938273d4273f1ca37d249bbc9de283572f657634e08a04fef21f657d4b2bc6f52454f851d76c547aec737d7e37b3f6da333b99e4a2be8986f0a5a721f911fc534d5952c5d7e9f1ba128c97417a70ff220a827787b221f54afcee0ad63513ba720a1e9022d2f2810011ebbcbad56b3b8ba7c6a0c3d2f07ec41ecf)
(br 136
(pk 8 40 0xf5187977d2cbde9a48d5d81f521486e1b290fa94d34c243d6f8986ff66673bf61055696139177b7d6d79b1d35e03b2bb06b79740f8c9260433e9c1100d022aff8667b925e7b435a1f8dfcf0dee9d9e0684c545e14bf411047a1fb3c849a078cc9c25bd85523769a0203b67c544ee28026c76256d795d957cb20f21063b57d35e0022ccaa59ed272ff6f8bfc99c5d36f68cb3f178f5f44d67a041e23be83499f27dfcdaf0fd9fbb4850ab74e3783ced23ba75f8687e06fa8489b3ecf3b9fc15e628ee9686eaf62ec21fbb1c292eb3f0ce4afc777f1749d6f2d40aa45e9ff7)
(br 132
(pk 8 38 0x270e04df5a723e7236dad5712313273d2d1b0d7310c909a199a880a4dcfe9de74cfd48ae48a5c438aa9237d0d497bd67e2a91914915cd945c8efafe05849cc4fc83eaf6111525c8996b3bc82e933cb01daa595287c004df11ee2268f46dcc6f779fc66a96123174b7d1f9ed0d0764767e00284b57c2a8d3a325788f3f8f46692d33e1cc0faaa51a740ba77682c57d198db3f425e43e0c72279e2f112eaef675294c8cf691c3f233983198b5cc2c54fb4bc89a962f2bd741f1da5c8e0a5a6c0c359e46fa967f4f8befc42823709b986b396afd45190fc8c6e2f3f9ad7013c110a43e6fb4b3edeb3)
(br 124
(pk 7 20 0xc6fddc897f031361395149711983c8d2cb4a25196e2bf409ce444107831841a5b6d31b31a388191c1140f359cf9d41f31f696b32fd18cd94ea5d2e231a5a741f1bd194d79883d67fe1bd6646a57d35d880b154f9880ec0d22841f312f)
(br 130
(pk 8 40 0x811fc3f8a05628c8cde44e371786d0760a9281793fa2bb8866f6d789a9af0fc2f62438a3705790885edf04ec5026f9fd04c54fe3e75ac340eeac2a2ef45548b80ed076c55abe202ec7013cd7613f7bd790a519408cc2a8de0a6f8bcafff02bff3f0bc6f3b89cfe4140bfcf467f143f431ea4bfdef5e4df46482579fc3e2fbf0b58944358a9be1f3672ff5fbc89cfe8ace0a2e27a43317afca6a1241138dd19044c4fe0aaec37afc5a3f1bf191eb08dc72826b0fd35f02778fa19cc99ac4dcd846817c834ea7aa92d69717933061b86f143e3367e3d6962a41b79ad9c4e72f6eadaf434d79a483e5fe3705b3)
(br 72
(pk 7 33 0x35989cb128e86b9829ad5e15df962adaf62540129abae9c3f5bc0b3ef39d0ab437b39625731d425f4a687cee1a9f5987eb783c22cfc6b429f59a186c0994c4004110f88f71273f89acf6af8808d38dc66d2bf)
(br 133
(pk 8 27 0x1c59411549dc5c34c45dc5469c159f81b48e53e815bda4de0f1b99d3e46373b869e8c4fba5fc1acf1b9999ececae2061be62b099ce54a1f87d3e3ac20f7b7577a24348c8ee23767c909c34ba5346f5f8bacded848c926e3b39c2814362b3c1ffe7d3d9d298d87e57b3cc55e6283eba460a7d9f3fc3f9f8cadf27294ee9f79627959afc0decc7bc3d0f42d60bb486b28182c56788c14af6ab0d1d3fb3d3f7e2771616b07)
(pk 8 31 0x10fb13b88eeda1dca462f1b08a83a24233a42c2f7bb02f50ea9acc1e052e19a191d1ff67bbc7a7f38874bb0b3d0c85aaeab323b291b97d1b8e47e1d772d6762a26348dc6f399d8975e4a3de679f3ec099d4c31cfda45269645e21b778bb3cee7f311bbca32d11a198b152f0379d52595fa325a7f1b98c533934288b9dfe92967a7fafdf4ee9f31691bc14184dc5dbd4bf17b3d25bb59b55d50c6d9d1d84687c1ba72bd0223c004055b8a8b3f3cff94d62a3302bcacefd6f0fcfe268bd3e2749672246ee9bfc8e9f514b10f9179ff9e457f03cb9641f753ab3767db499d2c8566ea1151d2d65678b86b76fa066c59c206d152be9bb962f3bacc6e7f7976b54b46c8e8c8a42db58eb))))))))),
(br 138
(pk 8 30 0x11937b16cfe3559a95ec8ecad575131d1b86b976a1beb4a3654011a7511b691751506487f472b4d32c416fa1275271755ef68115e7f626937ede3bc916b889909e9a47c42815b3d99fb80e5d2bc6692f6356b0d2d1bc6e9f59bcdfbbe01697455b76d53bb6d528b8694d254ecfe26a043e5af77d7b1b8ef0c428a9f4c70156d21a804a63ad5239fc0e377653b4b893e8d499c83ddee39c3506b9e19dddec2ca597123312d85)
(br 136
(pk 8 28 0x1319eb09fb210dfbbbcff7be66f965f48cba0dc43ecaf776bbc43ecb20786f01217791d95c519ee7c233782ad9e892249bacb25f952904079672a253b399751711e594df36fa8d3ec22f7528fbbbdc9d43ef7b7846e5f5cd4aef76a76c04b62f057b136b530dbd918ba9552faf29f7bc534947fc4ca62f054f815fef7061791f4ce22f2e9d9f65bbc682ee43947252ca2bcbb531d3b77b090a95cdaa071791cb6f626d60aee0cc5d25d951536472c94a8c055a76d576b3d2ddec226f62f0d75863dd2d6514fe89654322b2fb1654dde0de20b9cf6758a679b13927dcf72f3ebda1769c54c2129fb0a9d86a8a1ad)
(br 132
(pk 8 31 0x5d45ed0cf79cfecaea6707023e42fc48e591d16e11b679979c577a5be8dc5e7271678e80fc974df0fad42714feea6539e679270d329bad8349613862edb5256a85cd8691f381cfe805c40d848c75d43de61372673777b3e49c5ce7cce26e6723a96148f545dee2c21373065bceed464aad2d31c296da8047a06a25b77beb0b2b98e81fdba90d1c27430fe7c7223e777819b1780d5d88e82670d8a53b6da59764a65b67ec2410fba8de816af8555295e2f101b7a101739249beb99c974fec2cf208e56dde49f29f5bc5e77d2b3)
(br 131
(pk 8 25 0x1fa3a227fe23b31668cdf2bc3f310f3ad62e6296ec96b4833f8ff5967c91ebc9ac5c4d9e7f718a53388981d6c2f13fa11d107b8a76d5037534937d1b4bf74f8e28c28f292934917c33b44359fab3131790ffdd911ef723e72888f8a188fc2131252686150091d840ece2f4b515bdfe371d6b389b44968bc89a515eeec91d4ace9f6b19a45666ab5148830530f1791ba259effe6ef)
(br 101
(pk 0 0 0x0)
(pk 9 41 0x48909703c52ab07923d447b289cca3e4377247dc86df19852755b7fb4afce4c476619b02a984e693dc1bffd769d7088436c64a433f9c9b8851c06897fafce46e476176bad9b8863150deeea3623df5128132a104e87fc6e2981d1429a64e7e62f4b2d24553b201d56c2d508484f02fffb6118c89233b492d071effe8bb217f4ca3667b10cb727facd4dc5bb3aacdfe724236e3cc72e65b3ba8a49082bfd2cb45e5ce898388fc9bd9680f3e26afc5d52d23b140a3e57a1914dcc436e5e40c2d2eb7b4be8dbdba9c499c87c5a0c7a65131d717f9133ade3d2458818e9cbb46e9f5fcb3e9cbaa5b09fc4c73379dc184dcc0c778bcc909beb08b968e9783ed4e98e9dd6603cb1ba76597d3fb0b2b4b8b54ea4ba23a0fc1c073724729d5fc5ca9421d17f2b3062883a984d691d240669eac22ef23a074bb507fb262793f9b4f8c44032dc474b26dd96da603ecf7bb7fa779f580b0d44077f8430c291cfec2622f3a1d965a722e261796dced5ad18276a71e65a9bee9c112bc291387c2742e4231eb0a2a1a91b83c233b662f1cb111a289ded2fc91566bfd2866bffcf)))))),
(br 138
(pk 7 45 0x61727e36e9a76caa26bb409ebb01dba76af8d385b14550fb3f751711566a089dc297bd5bd7e0ca3257975ee3bfdc199f48df410d56c6fbdf91ba7c7b9351962aca1a355fba76b1b87c0d52fe195a45510162a027b8bea8aa4cc41f72e82206f25b1a75f9bc8a62a356f852965b3cabc195f914dec2417b81a11eefec437879036621c5212ebde832cabf3b9885)
(br 136
(pk 8 43 0xaa23cb94dd4d015480e5b596b08da558b33243a7459d092c945596bad7432d99e93639aec1901db152e8de15e661e417f9a632e9c110fcbf2737c27cf09dfc57b150374e2bbbf7f96d9f8528964693393e4f2472d1a740974ee0a5b3f8180085519b4ba7265fa10cc9a263a37377b286dc8992e4ace798cb090d69ef4553fc14009be7fad822813b84f24479f834141926a57e42548cf3c5b7f1f07c6f11f90fcfe27174354b4c53da1822c24bdb40766bb625492cb5590d274be8325307b3c8c834520cf80d3e4fb7cee7f27c9a410457e1f95e0caa5246fa32bf4939270dfd388e770f233d4bf1f427dc378cc330a55234e154df4abc54004aec110dbcff866f2ba7b0c994b95ebf328503eee84973e92f72f)
(br 132
(pk 8 36 0x136133fb3dbbdfde43e24fb86bf09b3cb019f7d47b8a395be65f953248c4d4641949509044af5bd6a812e2d99c376b2552224b8e8691b9a93f2dbad7bf0fa324e2fe2a5ba87d9d68892e49ed77a896a1246b4e1a475bc3e96df24fd0cc8dc5841f93734b7d424af37c29cc4d6a0c39438aeaf27f4096bea5855614243f2bd6fcf33e7c821f67e1447bb1dedd34ecd8e027831c8134e57605e9c6f0aa14aa5894194014240053eb79123686bb1828df8a0cbea943ec4a8025a4e37e4902b607e183284b8ade5b772bc578320a110c6dc8991ad5842fcd7e450acf794fade77d239212f09a6eb3)
(br 116
(pk 8 35 0x1181d459c6f877fcaf36261d8674e956cfcaf2317137d87504c5588c4197d910ea196bdeb3f208d95e148de3f244c6de6b4898bf834fe11246fcd3526706c8999a5ff2419eb0fb4988e878c5d9232cbbded944d9c5d27dc1b9e18e7391d19b487ddc9137d63a596706384fc455a0ed7ea2771a72095e0cb4a326f880b2dad5f54904f045d38ccc43582783cfec54281fff48a10336a9f)
(br 126
(pk 6 18 0xf9be659f213119b12a008d3a2a5f9ff208802157ff488a3e62424e0f22bc8cda6fc3b660fbb916d46e045fc3f)
(br 122
(pk 7 33 0x551488ab1bf3ebf4ab7bd609e13f41da12002cfc19549043e0f2fc18857ee9c0d5d884221f99ddc4010f03f73dc0d74429607e41f91109b68379ff01bb4eebf48998df1bf2214f2f76262a6f9dcaf1bcbaf72382a45fe3381315098440caedac0057e0afe37)
(br 112
(pk 7 27 0x338dbebd9dd9fa3273bf7f96c4e6c73bfa707f09feaf0aa0a39e59f132d03a5a49fe7b149bec546f74e8aef16c7c1f9f3fd5e7f852286524b4e96f37d02b4efa0caa469cee5b4643e272a629520c1f0ae9ccec4cf7fac9206f21e1d1bc3a1fee91)
(br 96
(pk 8 29 0x45d60667d24756a232b5134b6e2c555314de49e64656ba4c55a589cc591a9609cd91ce83b2d85d3ae92fa83b2fd9cc35ef89f480274b2ed7371620d9d7d2af8996c555afb9cfc8c4dcf72e89efc5b1893850325ae92d6a4f713f763bdbde9c8d2004521f80c93f696ad208f90d38538a8dc0c8f818edb419697bc52285499100303eeca02785272f62efa9db5b88326b5caec6f3b91908aa46ebf2eba70fc3e9f2442bc9883)
(br 86
(pk 7 20 0x1147e37e613f2d6b4b1d19ad419bf2bda4672ff9972d01da8e99c4e596a1933eb38b5e109a6f241e410539b380d6469d89de1ad69645a20f030e801134c4820a3e5f8180da6a43e27492bcb60f0e86b48765b115e4d0d3935afb9a40cb63705795d)
(br 66
(pk 7 17 0x15ed2bf48923242aa325d1b8826fa12375f8512e444f6a2093c54191bc75cd0937d6a91694918a8f9bbde29a48237bd95e69f72eafc3e920c9291331be36ce26bbdaccf2d02d2ca6241f20f)
(br 56
(pk 8 40 0x277161013dd6b9ebb1156ca20263fe48f4eef35d80084fd021480edef469decdf5bdd8e578de0296f87c4f2241f28cad41f52bbd9502e9c3f7b1761001763ad5e4110a629a4b57bd0a44fca287e8c8aa489223e00234ed2578640fc5045ff9f8c7dcca8cbdde4c5a52e7cd66b3a1ae613f1fe4d065a467141f1d6af9aed0761a03b09fa2b3f08a046f4f8b9cf2811b53fc7469c0762e13f5ab9880b57c6f654ab40a7da5046b8bd39d962f657853fdee1e37e481a3e335bd243f371884ffc114641ef6f2d29f7ba483)
(pk 9 39 0x3fdd4677f8f8b8cd22b50a5a65596caf3fda5e588c5ff9f9a600914c4de20b4fb914756ae6ef09fdd0067cff62a37bdda4c53e5b34e69060c91522ff1bd0056a0c95ef72e96c0c224527d9f9bd6af26b0cb481819f72d86f3bcebdc0da5f43ed62adf9ee0bf4cda88e9451bbd9d84b50c8b3e0aac46827f7967b4317735aa00a048de44d48bdc19614b2d81bfc6f26430eb9a008d3b156bb0fcd6b8cc04f067fcdf5141d8fbd9076c563222ac4ab1f8a7d22938b9aec076413cdf65b427e83b08917a73fd8ad462275b1bc1f6b31170d038dee9d04b52089e442d409e3f62a680831cb66f9b1c4d00ec9dd3abb1accd8a87decd7625b4076c13def4b665b58ba75a8de6f8222a90213f609e1f7f8cdecba0c7f8e8f902862aa28cc6f37c0caed6a0ce91032226a76e6060895d9be8c975a4b61f19abc695b13bfc6f5a98e7e32a18bc65f5a40cdf2da58cefc8a1bda73a05cc0dde973e145f813d02ff373150640c4d48bfc6bbfd2f32401b4b58cc550010cffc5d9fa7cc5e44c4d410f)))))))))))),
(br 138
(pk 7 24 0x109fd1a953e3aef7b4491d95663775130d72ed1d6286c306f46defa0ca67f511eade2d7775765defaf634e39272387c4d029233f728b881f480ef642350d6b2d1ba7c6f59bcdf86b422e6df4b53e77c3791b9c83c6a8a261bf67b39e39c6b8a46bf209fc8a3eca0f3b9885)
(br 136
(pk 8 28 0x6b0fca2e3d7f847f64d47a9ecbdee6f9653b77975f442f66bdb4dd9087e3e7f6783dc44ef72cbea8cb35ea9ee8cd6a6732351779954c365cdf11acbc947ddd5848e9f17b91ca95f48ef751494b62f6b057b4133dcede11f994deea2ed4c7494b633057b136b772fc6dede53e5937cbad57bc50b8984fdc8de4a3fe9f0791c5e1736178a5196346ef9a245972ed29925aa6d9ec22e5d4b137b1786bac3117db3ccf361fb762713613e89d3fee1bd271ed348d4ed44f70d686d2c5cedf77d650ba5f1166486fc85c296a188bc7de7)
(br 137
(pk 8 38 0x3bca7fe7f837b5a9ec3ca69fedf34e78862be8225a3722a8c64b621f2556811ff4514b4b6424d3fd2e49ecbc42b23d3b91c0774d4406f202ad256933fc7729fcc53e21038a712f79ceb84425c0f7b210308ab3c8c345cb47595bb617d3667b328ea80745846d9d4a299375765da8a373ca894fd92e76030f8dc7e4b2e44ba8d9659d89eecc3696cbaa25b17fb2bab389acc5ed58128fd91)
(br 131
(pk 8 27 0x23a22ab8606038a17bbd3e534be25b31289f5896ad3845580b540eb37fbaa188cea5fb9eeff0367a7dd522a6287d309a4a5c77b1078bc6ab36794cba7f054f9dc7a92866e713629be89bbf388ddece8ff48cb692963a8aea2ea2a9f035a743778dc6c8e0a772eb554a3dc2168361711bbbdfe3a962e471b911808161b6d07bfc8d31c996c6ef72d5f8bc8e36c3bb16c63eeb36aa457e7137050de2406ecfd0dff8ff374a31ef67bcf3)
(br 130
(pk 7 22 0x39753fa250c6e5ae9b540ecefaca262e7b1ff28b969dd248615f4fb9cce2d920a724ed7a77632eec94c47aa48ea51b4301856a9dd7ee2f637657de6312d1ee5c666f87d257131392d6723c48e81b2bfc6e820cce98a1bbd94bc86f7b3)
(br 133
(pk 8 27 0xc4f39cdda723b2afc67360f0a3567accdb50ad47f603f5250377a8bd91b0b767974cb6173530d9a7c157eb5211ff38d39fb4cef7de670733e5ea2382908d59ee23fb3ddab4e537b9b029702f79d19cd9b877541736450aa2bb1845569dfeec91d66403bb317b27d085d3b5a7fa280eda1ff76b3ef3bd180b13ab0ce98d86cea186d1db690584b5d51bbbdd4f6ef794f89dfeea7fbf59909d7eb9)
(pk 9 42 0x3fd31d3b3fcbfd8cc8d242fa2d20651b329a183d3e1bc27b29afd3edd88f036954acd2fa8f45d9e7f779dcc29659778bb7653711b59b97685cb2ea429f310794cfeb37648ed501c8518d86f28e48fdfee74f646d56b4ebb1e52ab2af95e6fb496d254422a0e23dda9631dda246dd50d3eb361778b83db69dcfe8a142eb5d3671bbe898b5156f2bc3f6ab402e2890391c5a853ecf598b8bc6e5916918dd66d568045ef297bb5fbb5de7f6a8f5f4a686436aba6f29f1791d80a4a7f5f8ddda2efac253235a72c96e549691b1d168746deca68923a189b29bf15f52d448b9e2f22e94f8dcfe92b37221ea413d915c85cd8dc5ea93bb6d0fcfe45355fb2c8d8b89c30be903e735169d38a465323b2bbc27d46ed51b1d7d434f93e5a46262d9237032bdd5dee4353ba128ca7dde3e1ae788efc27960fbf9942904ca7535449c96a58e9053e071bce1343674fbdb765317424293f87c004df2f24915cf919e284e3d7267392d7bd1bc076e21556f4ec4d19936123431b82be9ddd38195e1f17ae86ace7f75051b20adeca86fa9637032bc5e1fa93e9cafde40d850d2c5fa43ff1616962450fb5)))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c q hlo hhi h1 h2 h3 h4 hs ha
  have h5 : 22 ≤ q := hlo
  have h6 : q ≤ 116 := hhi
  clear hlo hhi
  interval_cases q
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1.result

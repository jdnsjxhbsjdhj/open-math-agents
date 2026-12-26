import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2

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

private def cellTable : Nat := 0x4000e6001be719c5800711c470e00178709c1800581c06fe001250003b37ade400330ddb7500038800284000b20003d000ef36ada1b66ce001c70002f362d81b26bcdbb5c6e1ad372d61be6ae000e700084352d440012a0007f000e5800699a468cd2b44699a18005a1a067cd3b3c6a99d8003640031a0019d000e6332cc19a65ccdb2d0007f8002699464ccab25000ad8005799063e000fd000b131ac618e62cc8b146718980067c00386000070001730ac24003e4c1b05000028000a9805fcc0afd001142fabe400032001e65e9792f6bc1865de001ba5d97530eba400174b9ae500051800649705bcb8add000448003116c5ae0016e5a9698005cc00158b3acc5a1652dab240016e001525896180020c003a6002105795d8007a95c56cafab50010680012c003fe00220559552aeaa15854e00062549512b2a84000f4a7a9d0006929aa616052e000bf0004e80066c0010ca3a8c52145292a240027a001ab0005e282a01424fca1a7c5293d2c69e1884ee001c9000de800121384dc9ca6d0005926a9a400206001964c9312669840036e001db0010225a9612e4ae000744a9298005112849e001a3000128000712448e0004e48921800104002148fa3c4811d24a8e12646e00131000348000e4003ac8ba2c461158004391444c8ca244691125e8840018e000964390d8006540011485a15000bf2128410c41e001470007b20a824001bc81a044190121e804000ba0005b000f1800118fc3ee000283e8f91fa7c4003e87b9ec3f8f58006e40006e000143c8f1800248f03bc799dc3d0ed800370ec3ae000cc3a8e98002640034a001ac398e51ce7240014e00186388e11c6700e837e0017d0001a1ba6e4003e200050368d98001a8d835c6d9ad0005a1aa6a4001c4699a5000ab8006240038200080338cd800238cc32c67994340c91a2640de31c7f98c4e8c580035c002ea0017a308c1186604001de000ab0010080008c0003c5d975000fd1725c4004045b96d000fe8000c8b42cc5a9642f0b1800638b02bc5e95d0005715a560be2ac5f955000d7800180a829e0013a298a5800598a428e0008d00029800130a027e001e82789d8007b09c26c509350009b1324c400172001d9000fc8007909424c4a9242589112e480a223c5491d000c18003c08c22e001422288980062c003004390d0006710a4208820e00185000681024040024c3f8fd000e88001bc000120022d0010d0f23c40041e001221d8750ee3a07a1ce002061c87180010c0002e000101b86d8000986c1ae0000f000010d23406a19c378cc1c0658008506418c3d8c41f061800114000ce0003b0010e8008585c16e0020b000090b22c05a15c2e8ac178558000f85414c2f8a4180518005505013e001321384d0fa2608212c46895000588004b84811e0014a11845800304000fa0003100016082204003b81f87c1083d8005203c0ec21874110398005dc000f2001a80d83506e1a4002da0005500036062184002241785c0c82d066160380ae0009f0002b8007dc000001384d000f704a1202808e001ce088218008240001a002240781d03e0e4003640d834080190520c4003600b82d0007902a0a4001860015d000d00220801203c0981d000658005a80c02e000db000958002900801c0480c0280501a0202a00c2480431001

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
    ClosedState (140 - 5) 279 (0x10000000040004100000010000000000000000000000000, 0x400010411000410010000000000000000000000000000) :=
(br 145
(br 146
(br 157
(br 179
(pk 7 31 0x2b15497dd1e6b98cbf204ca174993902ab24fed91e757757ef88175410ee186a26f9fbe54de6feaca2ff80d2a6bc55ce5cb1d7ea0da4757f5963998283c47afcd21f748f6fa299f764f)
(pk 9 33 0x288510653e5b9c7a2b7c429a88d9fee97eccbba4694129cd4567f15baf8b0b9c8e9f48ef90995cca499388d7c3fecd658d6f123f70f5228c266a5707d782a53c03491e9aa471a70f33afc9cdf8a335c2b26339fb4c3b7b59e3d3540f394ec2650d4ac12ac3ad30c1f10b74bf1ee5aded540909fcd59e2b099944e865773c781ecf29df1615113a1b1edc159d51e7fc073b5ab493897e3dd6f1b9a939141d137fc8d635b7bc7e78a8d78427cf9855dce009584e2b61b7fba4a4c01b509d051abe19f27abac73fef9beee15cfb95c9c54031575ed5613ef1e0be19b92226579ea077d96408e86eca13b0c1593319f275909c222baf6a8bec6274af66134165a30f4c77414dd1de1a0ecf95f49061e32e0c567f7ca47694320a2850d55c27006ead31d9bf2acd7860a0f21e59066714f45f774789d3ef052e815933b702e3fa975ea1eedf91155bd1ef932b3c4e8109a0dd9745d3fb34f01d6e5385eef8815c5654523b497ebb2094f0cbb6313c9c875e43df2ef1d6f1efd))
(br 161
(pk 9 30 0xf72fdf11c836677591b8f507f362bea8ad84bdba6f8e9d64f158de8995ea1eef50761938cc27baea7594c01b73ac2ebab42bcd998ccf748cde475a6ce25acced6132a09dd0dbe16c3cb49dd9be43d75c13aa4c2394f97b0b9c792ab79944e576fb126c7786277ab08a93cf28297328f6345a298f19f3c8f2ee1794df21dad4919cf70ecf23c8deb71efd62bb29d7045727467d22f4f79e91c57c282377ff41e189bcdd537b4df9e4efea14c76dea28d62f73eaee68f751c0229a0a326c2760846477ccc6667922cfdf37d8ef43d299d7471db3dd64eb00ba9063dea3732adc3b4bc7a171d08e19588ac4f25b963132d5d0d6f2d611b89d3d7c212702e4ef90bea38788ae4741f7d843a6f9ba482dc3006c9076709ca617d223d5487f7d0cd63b40ab97a01cf4536633ba233dda4574309f4982da887453694f11a195023be5073b7a7496aa5c8422b793c53245750df2eb87c7a8157eb08c27d5c763e62747bbc548ed2c4571bad3cd796e1b)
(br 163
(br 132
(pk 7 28 0x1264fd5f5adc7b8759f05ed7a8acf22343053ad3cf402c11ef35d4ebe73ec1ccf1580ef5337b4f26727ea8ccf2ae078cfd9ed5810be3c3d972d07a3a8f335b9cd0a2fc710273a7b3d1953ee74d7078489e8d66fcedabf42f970ec9e261703d94c7df3ae04359da5cdcab244aceb452055c41c92f1159e5aa53b4804ae147ca79142f66cf31a362359eb221b)
(pk 9 39 0x28ab67a5d178f6eb1d660a5dea2b2296af4bf0a17fdc0aa39d3eae97e922b2d33a0fa433ba822f2deb409d60fcf079279785d0773badf2134b8ac920fba8166fbea80a5d62cfed9f40a34857c5d64cb3a454166cf40c88e533fd41c3deb9bf1585d2efb6816796acb18ba170904a9940a75c88f5ce2ac73cb3ccef546230790fba5f9d4b34c63c9884dcf0748b1cb5f28167bee6ad18accecd84caab07d45660f2dd23349e636068399c56f8b1d02c2651523372441eae7d19d05f7675f5aaeb0ba5cb59ecd8454b2668e6c236afada41ec276b1c24a34ba05a4bf9f9db0492ea67329079a37e672f7c4565a7d7918952b81474c7e735dac496b067b2a7eebad7a712297ecf2d0bb3198782bba5fbb4922f91014adab371ad8c0f577c8ae83e97dd84ca16c7d6635d25d52e5740b1cc6913396b0a8acdb81acce5e0b65585f9e811eb9a8cd719e6da6e763c95ebd56ec21d6907c31d67a71549dabd1b84d0c790e91fddf1f5d58e0a0f8d2e9acae2a75316fc79be1b))
(pk 9 40 0x4f08b1d6f0998ee9dcb4fb63b19d3c2b22a48ed5b6759a44c553af4d9e965255e16ceb82dad0e86616c26cea45238bc7b7663bbadcaf274228f4c50714d535eade132fcab0f91dd27bc8c7ac792dc217cdc1f3c9bf5bcee27615eaed8ece499120facb4bf48e2747a1709c10a2fbfc3322a443b4f460b6bb75a04b508675e6211dd61f48ade132d971d68d94babb2a153b9749c561148a0fbe0d985be914dea2014699a4cb45b74c2ee0df764de3af46389d7491c4fd7a8a0fdf28d05b5db096a2874c36e5d5eb175836653ca055c19dd51158a6a7cfb769e5a79751f5f1bb41c0315be584be132b8449eaf4105d226f570be8d243a2996b4852fcc5779e27846be4f615d99416d8ece20fdcaa9b33c97e2f0eb1ee86ea2dd3b95063db7edbdd6f3289d079211fd3cc124a13ee7a45d69706cb5a5fc332f42b7dfb85d36e6a0e9367b08519f3e41d3c33b367bda2a930bb9b05be8c338533770eedc3a41c724ad0add475791e6a649eb35c7ad20d82dc316536ce96dd0280cae412a49e99094e6abd89f84ab19dd8171ded4697d5eb73b99502860d8782bba79433297d04b7d413dd8f))))
(br 170
(br 121
(pk 9 38 0x389e8287f2d7a550164b48653c928c6386492ac89fc912ac390b332b4d1f95621eeb1b3a733db367d640714c4eb14ab699fe65215ba4773427f943e720c997596e449faba29e39a878e4a472a13ef9dd1e6f9f727393e89e19bef19bf893e9ca1853b8e6ec2a7fbe5220a658217927f6876fae8089e69bb13b7cf732d75bf8eda02a459b2d24ee7249867d82c7593f9aa3dce55b4d2624e4a321153fc4e6558adfeb0cf7dd0683f15b551f89d09f7ab2cbf29ee9f608515613b8cdcdbe03f1d677928cfcd56d2e69aa3da693329fef248ab809f0a63217d758da7a72cc33437dcedce376e9c551fbd4ab2b7847375224e6ad23a1d5c8721e474839fa4ed5804e6973db1c4fbaff19d0a8c05baf236bb8564da75e3e9f74f20eed27cab3689d0af69ecc782d5086db5efa3d7b5aa57959dd18cf3dbed23e95b4b7c02e473ea2373aba5cf56fb519e15bfd61ba198c29b4b5a4486ccae1bddbacf9f15a67aef9ce1efd75a48fbc14bc3357d5761ebe77e0ceb2bb508caded2accd9e9fb900a2f29e7ef42f0df1e3cc747badbecb96be09)
(br 113
(br 96
(br 74
(pk 8 26 0x3908b1c836d399fe5714ccebd6a93cd5d782c31ba44aefbaf5ea87157789a9cb1dcd73a1356aa66453055f7f221a235419fe190521eb356256682bece5aa0abdcb357743fd2b9ad51d9a93dceeb3ba8a0c632551557e6f156290bc8ff2fbe682bf83fd2dbb34a7159e34afa572fb153d6a87c938612dbfebc0aced590ed4af42023f84e4f0afb95c0b0c5ebd6bda962e392d895c98e3ccaf41393b954ae6d0f325018d7bbacbd369c99c5f96be09)
(pk 9 37 0xc60ab327239298dd98a7b49807faf200b38d38e79a29cac2d34ff245b78ae772db8aa691c223b4bbc9860c726e3918f552e01f3c7d79739acaefb0016355a0d5372db3cd8d8fb2252e86f193cd557638f5fe064ff797ec530f8f4ae67389ad1fbaec6df9847638ded5a500eda66009f77d0faf3089fe573b8a6e6b9de428ae636a7c99e4425b4bde2721c017f9b4228363603522a9bf896f4661cb1fd4200a184a6a0a02f53c65ae69c99f2d8ebd211cfd73af8062809759ee585287c140c54bf5aa4266f26b08e6d21c9e673c80d2148968295c3c5aafebd12b51d6d756ef39abe75f39de8824250101c37b54533386472fe6a1fe029341aa6190defa774ba199caa1f21791cabb1c5f5d3c8bc28dab57a2ffab9c22ef13d7841ca92759e971d8acae371ff0d6d38f3de24f419690c643e0233d238edd6275ce110fbc81a6d33ad5286f0521488549c270e222d51ea448415d6e445b7951658f484147b968c8e5b4911ba1b59204fc938cf936fa9278eef1c8ec2572e27d29b540ab414f1dfc42ce6a39f53e7ac5a5596be252fb2c0731b326717a89aa47d59e2de826c5))
(pk 8 28 0x3d45f0afef94390e4e05bd33f4f17587db50eeeb78fc517d54eb3513fe6179697cb171c1f632aeacfba0e4904af31be57caa573bef51fb9a039f25535b568fcd5d1dcd2714cfe641b1ce603a898e495e51fbc47c20117b5b41804d5287c3793d0d2ee57aaa486ff77f5962b28e508030a372bafb3fabc32a4f3eabc82414ff5c29c97ea2eb2cd3bb3324834acf8f1b195bbd2492fd5f6097912bf89c4ad406d536b56912fb3))
(br 137
(pk 0 0 0x0)
(br 119
(pk 9 34 0x11e25a23d0f38f09fad87c39ad8f7acae47e94996ef98e5675809bedf88f5eef9db94eb390e96b1c0251bd714b8c7418f758f5ea8fcb43b2453b0969b7e82b697ebcd9129fefa5472b6b3e57252730d78ff1cbad0e022fde5fc7f8dfbc2884eaaf152b54c0db6b68fdde92d47249f12bc801a571a256f55f4da923b63b3126ec7a8f2ac767f579acaec736a1d9fe70e24eeb5d926cb1c3566ff223320b68f29736fd19c67b305b55489cbd47a8d5169874bcfb767387725f6c3ad33689d13a3c57aa1e97efe3c89f1ec4ec70ea3f1b82d8bc27c9ee7af3e93d8ef51e9c9788ec4e878a4f58ccdb961f767c3af509f372fd223d67bac4edf6d36596af5851fde570a0277034a6744fbda258333894ac9ed28200eda4e8d739cecd5e0b6fb0e47a465cff0c8638f6980505de7f87f0aec8214975a5df2856761ba0e38cc4e38d04a7ab)
(br 96
(pk 5 19 0x47fd655b566752e17e3afadc195a056d2dd98bf86bd05cd0ecb73494544e01)
(br 115
(pk 9 23 0x958d26af272ac5e2adb48747acfb2d0e0ccac735a1f09a8bff14aebd1955487f427a2351d10ed7573f008afe700874daee21dae997a6af18bf008fb43b4dfc65bee4a56613b3944f8db9e3f94c2f82675e86e13acbb73b8afce5bd787db9fe44a07e2511c4a83845741dc95eda5e95b5395cff57c29d6e5f4e715f28d32a8e9403fff05b3bf3a48473941156a55b1fac72555e95d0e1d1b87c32cb21f7bad68a2950eadbbceee53fccf2572c73f9ab063b4339cacb585f46ef21fd2dd86d3f9bf5f3395c356d53715aa6bed4aa1b79569286aed8f5533b9ccab73bee65a508ee52d212ade8dad27fb54e26fcaaa2cf659692b9128e61c9248ede4cb32cdcb5ce65b56ae17c3469f7038b59c4af2423bc7128cf4aedadd8d89daac7211ecda5fb0b196a4c578d878f)
(pk 8 35 0xce928f41df73595de49e656ad961e5ceec3e47aaa34da2a47e15ed56c56573b57aa395603875f282e65ac71567b49cb2cda934699619d6021cd5d071b8ad06970f8ae7a339127a1a34da6535b2da91f848f77318d59b441b6c3218c90fe833e76aebd261d354f49e7b6796b08507433a4ee72e657d8a6365f798ebd7d75bbdaf9bc5278a6539fea28395d9e5785697c99cb4af72e699596be4a27)))))))
(br 98
(br 210
(pk 9 26 0x1742af2323cefa52b9ddfe010be3c9e135b97634ee7f0f2137ceacf3b9fe491eca2748a8e931ebb24d10b8f3a625a91dc2d97e25ef0e977f56e65722eee90850bf8f77b985f94cc7865de277d82124fef50cbbd2e5a8d7fa51d7ea44ca0a7341865db3c4ebd0cb11227fa882b3e7314fbd76a3adc2754b118bba0e6c0f0d8fb2ebd20c2e55a5e6d225740b09acee4227779ccfecf2d2506d7c2f8f21480e9bef7346b93585dbe61864df380494ee05ba0dd78e4b4f269d1efdf2ac9bba7101d245300a34550424ef9de889ddf1eb72bc2d83cd17f2d2ac9e0b6913ba1addea2aea6fb2988b777d7af8e50836d404dcc793c439e1d3fd22733b962f7b9a47938b5a8fff58eb732ce42691bb1df744e1491cfb76492ff7ca3c15b9d4eec4b723dc989f60b1d966acf99f750384277ad139fecf84f0417c4ef84ff413cb1ac8b9d8e0a4a758647af8ef72014335af6d)
(br 226
(pk 9 29 0x3bcbd8ec6df5ffc3a37f7507363189d47627f5b8c6ef47ea39ada75ea210f798f39be439b4a6131770afa9ef51dcc1b0c5c864f185dcebabd7537cc4bd9b3ac5b0171b77836f26fae98836af0107dbaadc4e814b8cfc20aaf5bb9ef6341477c4ebb5d313ab94b895093d07250c535eaa4bf0ebbe3cca07962522f56dea5728e01179fcc66b3bd7b934ddb738ed021728fde55995052ecf478a92836be1bf367747f79568b62ac26f9384ff2713c8138f8d5b9d5042937e4925c4bf2de4e916aa6dde975bd11c85b0a56e2ad309cb66ebc37e4a6d6eafa2026fb2924ea774782da3f2ad6e84a2e66239a192a8a0af836d4e5210bb49fc8fa26acf0e98d220349e650523d042e4e31fa6ff797cba810c513af893df43af567dd90cab9c11ebcba41b12fe391e1378ae69ad2277303ef73b1cca2a977d3a8297d5e6fa1b1a91c8ff84bab5287583b76d)
(pk 9 26 0x23e1adc9e5da087deae6b13191f1a4693908283647a36e9fba20063d9c6daf16a3d7c0efbf7ccb633632e891e1e5f5798bc8628f86ee1c5df1e39db8e69e2b3fb3dce625d8dcfff55e5f298e27697d05473c6d35b8be7db1c9e51dcd760b63fdd13c63750ea4a9cb137afbc8beee6105bef18eba4277013289c5377902cf51493b5fb63bbf7cbe860b6631ee4df5d1bea21e2a559963c84fb0c7f626ffa8022e395f7528ba89dde6356cfb489095b46bc665afa7e5b9ae98b4da76a2e5797e043539253fbee9140abc3eed8bee7847d5f620345ff14298e6be1435910f6dde530a6bf36235db636428fd6ee712ed385cfe03414c5e28bad66f3cd30991ac65f8662536429bc9b299dcea320e75efbaf9a796670c9acaf7d17de42fde8d2eee9df47250265f9375039968135129fc3fa565a05c948075f058fbd)))
(br 90
(br 226
(br 115
(br 165
(pk 8 30 0xb45f30be64da4b3d7dca810477f54e10be727cc0c2726cbe6d416cda718d44c7df0b5ae8beee006272f9b12edd8cf2f2d408dbcb1e910bd5f7d679682daea045f8f48e7892aa74c1473c64c798f582f5297cd18ac3ad51eefac2b7099dd1aaf1fd7d1ee5790a7bc0a423b5230ca04b5366938ef57d88db708f22ef1db79245545fe68b7959ea95bc5d2badf10e82daf59efb6f513a17215bcaeba47b684f5efad2359b12d48fdbed6d1f0c3508aa45e44275f801bc95cb4daba775bbf80b90cdb53cf782e8d75a4addf5874c5b76623533c76e18b9fd7d90f943714c78d4a657a1b3cc2fe4724c415bf9eb257ac0d1e6a274aa23e7fca371db3dcaef24967fd5f3a7)
(pk 8 30 0x169296e13fbff9ac027769a88747a862deb5d87955e75490c5dde77cd8cabcca611f6be431312fa9ea2d2fc36d1b644ada1c79882ed50a649f3bf8bf9e811e51a6f0e9e486e133dc7f7395527d44aca491bd6c1b17abe525ee915d697b36250375b548c9365e9297edc33ab169e4fe5fb3c2e3df78fe262d38c4dfff25a928a316bb4320da10be67a51e9dd5bbd32a6f00fab0a552add7a3dd6812356b4a4c32f5f21b8bc89d63039b3ad282e7f5fbd21f79884b7a5748db8b5dc3b44294fb3bbae8132a451e4e253bfc8b4fef20d88e4787544aa43b724bfa447bb4b6b5))
(br 126
(pk 4 10 0x256aa20a651ab95e82d836865f)
(br 104
(pk 4 12 0x796a8da45416d760d8751a11d6e6d)
(br 81
(pk 2 1 0x15e19)
(br 157
(pk 5 13 0x3933d99ff4dd252b86b7568c508b4e6bc67f734c30ce0da642776169f51695)
(br 171
(pk 7 24 0x64eb9b071b3f241bc9dc9bef14b9d28fa299aff95f39a2e5792eac0bbcb339ce32ca6cbe547ddcb14633391cd7be20b6ef272fc18a85d5b14b56f4ea3bbcb4262d67490ebe23dc7182db4ce5a95efa2395fa41b)
(br 164
(pk 7 31 0xcf4ae2ad94428f4d68c24a53cb3152d6cd6f51e9253d7a8dce4229664550b65a6176ac718471f709384a8ca88c855b05b6a08e3a3cb13e9a9e41416d4749ab772f496edde216ada6770508ebb691588ef66c1b)
(pk 9 40 0x1f4cfba7f2e9ff08f2a71506c95ed12be8cd895b49166b60b638c75dbe4a3691fc4c1542b33b5fbe5791fe440adeaba03d94b24537c471a372a341440725aaf2cd225fb4b0371179bfa4cde5156cfe8dbd1b9f1312918bb8fe46be35a9c022fe039ad1bee55679dd6f1ba5c22ec9bb2bd6975a4ae5a4a2d3fdea34be664e3f849bfbeb3cbf99513ce1ef146ecd8ce05c9ab3140836ef2fbd537a612aeadee52d691febdc82daed028d4d9889c55ab17249fd7a0b6f92bb49dc4e0d92abd22f69c5ab2ff385f791bd2e7387401b3caa9bd6f2d3920fad293c16dab1c9e43b5e257709757844e622eb5667251db328d7b096be4efa4eb8951cd9ce626712aa84fa5d85dedee3e52b915c2d816d3cee3de446915c2d84c5329ccecd24022a394a38df225468a968dc16cae1d617905c4f447681179dd375b1998895cade38c23b4875d6cf3c93d7cefd306da8eb0e6489ca7fa38c18a2ebd2be44ae8cbf2bd6a052ed3614184fde3cbbd1aa2772d09b513c537aaf502973bbe26a795f1a88e1e4280e5582d8e308eeb27bff99f3b3c55760d92a1))))))))
(br 202
(br 121
(pk 8 35 0x3dbd6d52a9f4f4fa534f13787c88374fc2578ea3d7661573b89d0a741991c2657959747cff03d7595cbfd2cf3c668c84693e93a7aeaed1e7f855ba052407a1c3203a49e367b367c565719b59567d0ab75d8cef5a67788ba05648d851f9667bbc524264653b51a72e18237dc8195d7ae70ee5a059b0b3cbd2748e0abe7b524fa4e814990ea708e91cd4ae775b918cebdf721436d1f49e6bd2573d956b73b9184e3a0165f34af065980524becb2a6519ebe2449db46e7fa052432bbdf)
(br 81
(pk 6 24 0x57294ad50ed52aa48dc3efa0f0bf09cf5e5e958af2243b4c1f87e6794c155a97ef536ce09f087527ee2d21a51905e57bdcb16bb836bb32c945fcf33ede2f1ab389ce5921f8f)
(br 102
(pk 6 22 0x17453c327a514df1eb0e95438f4857e70b6278472d4333d783c14ee5d270951829dd440b63bde4313b9cad248417432abb7d)
(pk 9 27 0x1bf2287d6773b643ef6a671de2e11c9c84d3b84c29e5dcf3e201aeb3a38d262b27b099dde27e72449e193733ebe339285b26e042513b567ab6777590d5c4ace5f12dd2790a0518bf1e08e1e47dd9be05b08e36fa78643d341ad50eaf73dbe2b00a3401c22713a2a1570ebda66988e67baeea5de9c3a430b6d46a429e0afbeda4b1e437f9be1e0ad484706d764235211c6bb010788e88cad0856a185df2bb54566748acbbc551ad36912dd1b8e30e8283d1e5a08f842523cf85b37d5b5125692f8beecdf6506f2cdf2ce91ea4d2f744e894a42f130573da45314abb50d73ddc6d372fc56dac18d59e832b128ac27d025fa352e65658f63c144de7896f4525f8acbc506d2374b84d69063216fdf152f11b84fc78796440c787b38a246912dba0abd739ac5e5def6a9df36012532a781bd023b7a73554e14b968acf19ada633e7c4f1d0983cee0b5e20e4491df05008869451a565a073d1a4b66f87abcbf0c93fac6a07c79185b04cef73bacf14cee57b427c4e84d577c16c4ab4ef4f594783c32861c4612b2f3f641b5d8a62dc217dd0c0ee8acbfc30e5d96e990f5e43b6fd))))
(br 238
(pk 0 0 0x0)
(br 194
(pk 9 36 0xfe0018524b9bacc1c64a4d9d35abdcfd00616c3a5724dd9261bc9dc5536435f0bd11ee80416c85f286af3c9df0b9a57b9aa706c7f6797d3633c329c3799939a4e537a673b289bbbde118abc9fd0d365f2bfbc4e651709df5742ed35db6adc606e59ef6876d6a498416dc9de679b7cbae190ef4b7cb02f726d32b3d97843a8681ce778c1cafb6878bc55d5bc06afb7caf4077f05fbd3fe1298675d8a6ed80e551bc020e73cf691c4e9dd5b15954856f09a0df64a199cff0b8ddcd2bee91bda5a0d8ede77c9b213ba0c16c8da6130095ecdd6e73099a7b2e1ca207984ff2d0108b4da4ab56c0fcb40be286793a717dec2e3c9781f743a7e68b42252e50e49f6ef9963ae7157a70de97116c22be1d4390f5b10dd807cb0abbee22df684c37bd3a5c9eda37ea4be9f89d2ee701d76f9eb23428832985b2886ccb1e19ff67e5591af4d3293f89eba862af93b8a5b44faf1c45ed3924913f3c150eaae70b9f2731e56c1484fe7f919dd06928643e997de690e395781c9c14fd01ccd0eaf3ec7f1fd98ff9e41d794c6787abc7c3c89dc91a052e0167afb1)
(br 94
(pk 7 22 0x8de4b336167ee8c71aa9aafecb11b516703293af121297e983c231793e12bedc42eb2511cd3738e8aacce7bb2c9646711c719e6b6ef5d9a59b1257f387413fa0f15eaa7c406270ad3029a9e5fee9f4cccebcb4d765390b10f6ee573cb2c239c9db21436a78c2f1fdf5db3c6fd6998a8c7ea6d02be02fdf3cc5b5f8f)
(br 242
(pk 0 0 0x0)
(br 214
(pk 8 32 0xf5551bc6b9e4f2f1aad47116b908aabe8e73d0d7dcf519463b2be049fbf8322997f408339fe2846bfde39fea0c32ba7907b48ec282ddf5f40e585f37eebbac32f51d82db56a9ca049e5aef0b2bec2d4328c4706fa0f3f8fe14a4178a43e0f2d40ef8abebaeeb8d0a5e286f1d84cf28d1ce79093cce2f99cb4df7f17f447fb789c84aa0b6d5020b1e408d51b541eeb9fd9e196204a8cf6daaf505b2fd765f5794e0f77bcadcc4fecc2961a628f741a0ef527aded50de3b3fb482db578a2afaef75c270a8119ace5aeb3c32419968cd56f05b5d83ca7616fbaeb2f2606207035f621cc5b353157a05819997d54bb47129fc4e0af159ebb0782da04c63ec5)
(pk 8 28 0x8730ef918949c1e0bf2d81bd0e1955690a05e709e44e5b8d778a4436eb7da95b619b234839b6907c31aa6d7c13e3ca377beb7c5b894697c153629af17d36236a25ba2f98e536bbc27b6bc79cf137c3c8643f38af4623a629082db3cd76c3f366beb3611ab9f125d2ec39b358907b7de55362906874ebcce3bf1a7ccda7779b4ebe295ddba9e205cbe4aeb72873ce98d594e8a4548c38a27665fc1f2a865b8ccd6eebbf69b089f26715bbd7617dab37d0799ee4146b74df23192be0435cf07a18643efdcd9bf471df365fb73e61f3d30e29fcf6c33c56be1bc56be797caa43e5f9c56ebdb41a5c686a6f17c6f0e89e21e242d503be67879544b760b687058f))))))))
(br 82
(br 210
(br 161
(pk 8 24 0xaafdd6d96449acef4475d1df61066dcbb6466550c122a7ac4b65184aeba2093337e1ab63b7ab88b594d5b115c2bbfa57a824c4550dd40ed2bf96e9b5a57416926e1b2ccb1595d6f6d32d750d3cc44aca0913071fdd12319756190498e79449e8311d792a10a447be6d41cdf5a3759332ca539b081d3daf15c83a6cf4779e612f5fa8b47f4b6f0b51e59d675c14f10568b72ce4f24a972ac9f1e57969cb3edd7c1b)
(br 165
(pk 9 36 0x12fdb2712fc5225af7f2d2bbe2cb462ca53db1ca757b4a478625771d68cab0b9dd23a10ffeb278c95d0cfedd384d18f7728a5a41e424fede91ecbaee57c58e03f1baa4cc56af7a8e3926b0668e49771ebc8c474ef4e6d2d1a751d8e7757850af1253fa61d0951afadc4662e62fe113cf37625e68c584e617410eaed9451126f291d284ced28b3467b4cd094609643fec9c4dbed625477c4d67b7d6628dc85bf26ddc15cd2f94ed361469958eb740aecbc62798f04882b45b766b24d156d5e794d8b4f79eeb944bccf170c874ca0c9e9287a927db5aaf7f11ec498aa73c07eaf0990b1fac2531eb46fa2d810ac2fd1ec73a736908ddf52c32dcee23d6b1e092abcf21969e1df00732c159b7da6bb7d790e8173cd378661426c4b56f12519888dfc7fdf02b32d46f5836c1920f052aa345bd71e594de790e9fc970dd)
(pk 9 30 0xb4460f29295eaaf09a39321b1210bcc5ff193f70dfe5569065095d76b74083609311d43e0c19cf1263305a6731d481835d837be3ade6e8b59e43815ba5d76ba098f0bbadb561349b7cbf49614a3741abc56d20d95c83428fa20b7ac4d9e334241b7129b99f799078324c306d1e5fbf6573fdfc2de48c8b6ea3c2e179e43caec2bb06da428f2babb2a8364a812b9bef5cf690643c6f83637149cd25e7ee5fa3c12299e82579048a464cc79825707875855ed35dae9a6937dd88b28c130c46234a0f40b082576ba5767aaceb733eb08506c4b1e9e0b64dbe2d7fb328c1ecf5d927f4e62b698fdfd62af5d2aa8cd83a4a464f5daf994733e8f51ec447bca0dd1e77cbb5f1f76292da5d937bce7926cc83022e9e8dd197436078dd24287faa489053b4ea79629bc9545f7491933c14ac67a3d0305a4564af55b999e57e36ab8ccfbfd0f72f3c8c5d479d3398f3bec249c785967a369bfd1eb70e9d4cd285eca0dc30eba21e2a2bb68da5647b98075f5ba04dfc22fd94d9993c1b32be91adcb)))
(br 202
(pk 9 32 0x411bed56743f2681616787d87ec23a11c545eebbb962be390c7976c857cb4f0da5d925f5bc7b3c292be8c7cb0d80d235789f36cf85f6d2ce59d4147a759d47a7769adc942e5e730d6dac70e9edd6772533997031e25af06e18929740b3c2f91c4b963d49c369515dadce6bacc06f2c5bbe8167995f48d5e4a9b3329887f544eec2af2506d76d35b9877ce6ba298c85f9672caa420a0bfa3be6d412ccde2bcf8f3b9bece1932be9199c3924157de1c1a3daa2b2b8be3d8102dd4d908813ac2fc12afb9665b3055d5bc0b0ed255830abadf50e139b4f14f5e2fa5c7c43a05243e0f837dd7ccd23203d2f05d6d2fb9361574cd02339f92f1e6aab996567d8714f5e425334815b73c3feec8e43efb1199d68cbe1d88c5daa94f62f6113e1da68f3af7cdf758a8e9d68f773ad088d5ee617d9b13ad941af7db51a9b5127956b2460b98f59d6ccd3ba6582759057cee2a4a5599ac9d686dc1b6a09)
(pk 8 25 0x39fac49262f21e428af2cb467a2e6925dc3ab73fccad36104953be24bcdd8e4c4db5e0d8e6be39752487d2fcfdcb10f8cb960eb2c5c62e62fe9b9a24e5ba8f2ce0905ebc1b2ef0a7944eb2f2a87504ca13617361c67b916f67be98851da7fe1c51cce4b91cddabde4733799e797f952663a3c80a3f962b3a95e0c3f6cde5fc4185396d6106ee8ae7f09f3c8ad02e437ab6f52f3421f41ef8db0c9e00c3fc3d686f1b6b68fce66fbc99e5e874b873bf02c7cb2ec8b6e68aca34772872eeb69fa3552417f9ad1f9470dd146e8a5fb3fc239fcd672cf43b4aa51ab73ba18507cdf6d759e4fea93fcea863a21621aced67b69516eaef8a18bc5bf73c9b5c9ec6d77df37ca9be3a2d370aeb71c72524f33a052eeb055f32c36098f)))
(br 104
(pk 0 0 0x0)
(br 74
(br 186
(br 94
(pk 8 25 0x2cefbaebd0c9b772cfd2a93659af2ab99db47e17a52bf9c7955a87e2bf7c3e553ecdf820f24b9945b05bb28c6ff5d1cdf3bebc9c276209468e526866a3cdd3177b9d056ecc2796bee26d2426af7d1aef13a09882442aa6ac121eea65efb547a15b913a790de0956b21f077bf96660f15a422d736a4f3bf1c48e723d3d90957bece83c9e62c7333bd782763f41db173a75927be25b9e1a9d38dc52f886f3f971ac9986e7b25c496ba906042dcd6d4f2558e30a6b7be1bcb8daa351f3bcac575a08bf999dce6fa728159675f1f5541ed23cb3a1aa6cb188c9a66da6ef2cb9975fcfabe3c85b4685)
(br 214
(pk 8 24 0xc96f2d1289bcadda51ad58acae6ad5b3999839b28c4e75214a82d4120f1aaca78e604726b9e396f8666c11d16ad1fb3a8d6ae7178ed8e0f77dd0d5086589367931164f52bee0f77e5965fc5d9b63918655e2bc6508f2ce5a338a5fc2efa5675bbd50427c265bd5cc46a9efbbbc7f2b0f88d083cb483fd0cefe790a253b1be5e2d46d509f77bee589473973611a798e38843e5787cee273ab5815f)
(pk 9 29 0x107d6727708cd4a42fde4a44b1b2ecd9658937d1c4aea0919e956f1ad78298be822fe41bc8d66c273cf78f28382be3cc685507c2b3015a59a6d5efa260bc895f0cc6d12d324417bc464e6d3ba80fb567a8a6d05f4f27cd7c05cbf06b9c128d0adc3aca4c0c520f7dd0df4b4ce72be138a46b37de1f691b70f6ddfa6a3a0cf982fea99e95deda769699f3752aef85f3ed798648cdf17e5b02f060a42a95bb4c4f13ab03369d7c714e67f76cda71edb4d629dd6406a45e286a17eca5636a905d99f304a3051e554089f39b1fb2a97e27da70780d78a9b69b12a933366ecfd530642d4605af48b4d05a51a6fcd9979e67afc36a8250e3aebc834f659f77d8e464daf825895e5f8112306cb48edf6a84ee8ffe4eef006af57eb17cf50c3e35f7a046e5534fffef8b787dde3ddfa210dbcdfc4d1cb7d902fbf047ff78dcc57a3559be272a7c4efaf6615ebee8ef9b6ff5c27231abceaf2ad9d5deb0bf4cbb64fb63e73a14a4d90ebc2d8eb2bb3c5793138be74ee72d1d9df0e2ab79cf7d43f127bf472ad64cedc27251651afa082d8066662ee096bab)))
(br 202
(pk 9 26 0x3efbb3d36ef0eab4322d9333b485f27df4d9ccafb748c3033642d8af2bcea844eb495ddee68f56f64fbce0b6eb0a4182de59be250b7a627c3836ba6748c19ab7dd65d94ddd05ebc2681677ac4abe3d9194c818cf4a5e1da11285d1a6d212a27aeabc4fce75e9877a5877ff3587d266d2f9d6260b938cd1bef82e27598609a185b10eeb40a1a6d1a27df7724cbe2defb72bcab2bfac9ecb17a45cc1b6a437d1cf9c5a94e7df3ef963385b06d0ebb8e178af6e8115c9c2effe773a80fc6a5f0551f89bff717dcc1e664f157d06c6a8d7608ea3da4c56467d6d2a95c5f0566814f21ee9972211afb539cbb0e9b17a044e29da9b5f769d79dc276997edc75998be1f96af369df1c0b9e43a44ff4b87d9e275d69bc65c3b3d06ebb35a659af19e397c276a733be907a48abc39ab9a1f0cc8e17df77389cae422b57c19a95edb0c27df6209)
(br 94
(pk 8 20 0x12e6a5f368d58955d70c9643fc3c195af2c4824aa5f2bc16dab1b3359e1c9198d90492b7d9e6d0e2a11b5fe8b657ba0d2fdfbbec326ad3ab7636c499cfd1a10b56799e72da092a916ec9deb2322e36aebadf55ed25795ef24a2b63beaf8be9ebcc12fd9fe0f09c94da5f6ff049be6fb52d2789f5ebecf720992824645fb7bf84b64846683d6ed28262df0b895d58da34d412a38fece18da3fb90c85)
(pk 9 21 0x5543f75d3c63ecc5961cca4f47fcfdd607cd8beeb6a0d828eb0c912f864fb3612b34259292bd5491ba098328a6c295f04812eba63ee32fa9ed28113af53c8ff5acf7231cb18b3c3c7941cadb5eb2bd3654426a941b1a6c998360978a470cef14dd9bc35af0c8f57c8d74ea945fcf12ef719c35bc1b051e43c055d66da016e4d9957c86abeb4792dd2097f0d53c1edc6035819de06c12669bb21c51901362954f6d1a33665c9067d8b484e41b0493da746699672811eed3aef9b7f8c4e4d437836df0ec3c72857cad83cd4aa669bcf2bce5be1bc4acc1eba35796783aa57934d9ad8361918a104bf84fcb2a8529cdb3c325a7f36a35444246e46d4aef0499616c0b6ee256a4d894adbcb52d17c7f6a9bd020b64498b90f5ac4a323cfdf7c6a9b7d0f519f58a341254e4320f04a10baddd9a914995c72d4ef4a6faac6b44172a0a4e0d4dbbe773cf78298814326a4aea3ea6f3275b23ac682618efcb5928b52ccdb9c14c6e8d437cd))))
(br 202
(pk 9 35 0x9e8f6395ececf358650e4a2719f0e294a351d73bae038ed1a1348b1c56812d499d60fbb6bcc7ef20ed3658d60908f7158ec1e5abe611905322371d85eee72d0f908658efba1d07363feeb47b9deef8b6ec1b20fd049982d6175cbc43d263b0989d40a36f4122b53e4f338a813f4ff4883284ccbeea12c896b3c564f0c80e427697d8ec2e54933abc2587270a62b54acdf4c2ea8c8f0a616d3bc6705ebeaf254195646d5a4b782fa00ed596821d23c37a65e395e5ada2f77d26fae72711b31a85b3ad5e172d0a12fdb1906c5f3306529b5f5d45f058f04c305b847abb7780e8fbd2f74c8f4f61f8bc0b90f1e03a3537bbd0dbdcf4b9a6c23b01cbc576ef19067d68f2d5d8bef64c0a61daa515a7177bf603dea355e6697418643c1b19c28df8bfe8d66d24bd13abdf4cd24ac17479d6d4ea75b306d279cff36dd)
(br 194
(pk 8 35 0x15edf7f37c6fa0f9c6ec727a4b682db2c54ed06dd66673fd02bac341391bebe837393c3a27230f8bfdecb638a83665dd88e6c1708672ad5e0f17f0ea4d02822a832709b4d45ce0b63ae5b1dd6bb04a6ccc9e3695e5ae476c705b513ab9d96eb465785172881e6a9579c2a6df7759ff74c242df8719aea8ee690912b1649fced6a9d585a6e50d419fe87105cbe828ce1c85843cae34e1d24fe2a7f9c596d6078e792fac21484aed346956ce1f0668c2c301fd604eeb956caa87432b828ef49d6556939bb19b9946dc610b6018e883422a38ec6efdc92aa5cb50d4387cff0ed7892237aee87b9c3e554fc76afdf0483628f2492e6eb6062af95e9985c76835f79)
(br 226
(pk 8 24 0xeb2527a6d5417294309a451a066bd9e5a9b5d4104be937dea3b94fcaf4d95412e67dbb0281bf3de598e5aa9b5f199cdfc837548eaa6c6e3b7ecbf4fc1766337356da64dabe345fb4fbc2a99c2381b4dea7f27968ed0c07291288547bdaabccaac27905b130894a2ad1c9e7905b338315608dfeb57bd47687a40a5c485289769dd4126b611c938ba895637337394c546224f4df23eb02fded2f9214188fae6c25434189d211db3f037399db93cdf67bc8f304df77806af27b49da7913a0cfcfed32bdcd7da9be48afdfb5b908286f1c0ceb0e0be52556a81594b54aaa3bee59e2a5c6736a8693d8e8143968ab75760a098f)
(br 110
(pk 4 9 0x2aabd3653048f99997d22d3)
(br 34
(pk 8 29 0xcd9e93e6fb8d5c5bdc71b1c53366d101c14fd0a00c3d76625fd86ea18293f97e953f7d07ef8a9bebac24eef01fbeefd31a7be0f051380f1e2a99c895e3529a18f9bbd08f91a5a8d47af2f90f8abc22e35671d8e4ac171d8acabcb14dce3967addf1554be8299af8241af7ef9770825f244aed5267363559be50629bacc2f912c3548a736da705c29d46744fe15ba294a761225520aa3b55def24df39cff475b3617d548a67f5f04a3)
(pk 9 33 0x333e6ef3a82914c6b32750c80e86fba0bee067cd8e2982e3b557786acf4a275bbbc1e097d57a1b1d99442702d319ecc290443f6363b9f9fcf6c8d91144d516cb5a775f47bb0a050c12af3fed387cf120f98bc18cf3030dd0c796767a4485abe4297201f9cf6c38a73e25a69fa0f7ccc15f5767f2d40af8007867240ca62bf82f96fb8ac5369af99e1ef9df6384c15020785b5d3db04c787ce1c0885f48b505b3db7ecaa03a87e44aef7ccd8941cd87b6eb48828789adaaef13a6cbec24d8be9b02da6c52cb0a59cfe6070c9b9f9d7f73db3e62f8f126c0e2e091d6174dcfd225f4de1c522581aa86fafa8beebdb7789e21e2fa55c0dd4172fc18ebb335aa4ed61517ca3f4197ca68c6a2373cd9c4aa03a191b067dbb10d4db0348c1b3045d48341255c49fd1ed3a39be0f23c2b9c548dde35af3fa18a3a5137d0486a8dbf361d5d6df137d04a6dde5d8d0391e3c9da51e0d03a1825f4eb46ef4221a9b4fdde7694d0c1794e82e32873f93c446230e9f3df700faa930e83cab05e6c94eb905cacb4ffbe06fdf6750453ef1e6edf46aeabe359126e6fe5b)))))))))))))
(br 133
(br 146
(br 111
(br 161
(br 152
(pk 8 22 0xacb0ea799d1b4713a97822b5bae9475a57591eea215814db0f8cf6f4de6e574883e3e6c4ade54974e1f62429b77a0baf7e30d385ecd781114a6f2375c9b32cbae675ba7e40d1f95e4997e7ced8260a372d0795fed7e752836794c0efe3af4fd1fbf6b14ed85ca90ba8ad07e5ccfd1b36dae26f303f8d9fbd418e33b99899632bc9e27c13f6ccae9151b67bfe47e460f1ed8067716ffdcbc9)
(br 103
(pk 8 25 0x9320b6c93433b07a082eaea7cebf5844d385ff11b79d7381ec68fcd28accfd95d9e7732b9d6f1ee3a16b6d7e36fd46da196d91988a9f24871e3da41c9a2bf608c95bd076795c8f0f1157e27d933aee46ad166b2be379105b6e71595cf4ec6ceb6f14199a4a4478818ac6eb1e9e3502c6c2e37f9e6468fd99f9be33b62f47e3e1a7b25901d780fbd35c2682436d88af236ede6ac45ea2b0464b3cb51f6edf)
(br 75
(pk 8 28 0x8229436abda431d5d2baa5963b617418475637bd19ac0cbf41c831f75d2e8fcd733e53318e5b1f67cd73189d2b8a7fb23676bc4341e951b2ac76cebe32fe341de92785d522959517db076af6dfb4ae11ba427521e57e58db7fcbf7923c0349aa50c6dd15a28968f95e86db8107be93cc928e783e0f83e1e1785f0d5d14c2fce9e43cf4968dbcc5053bed31c9998a14e90322816098c6ea2ce83e8ebc455f8372b8ee1afd9b6635796c313d961135f329abe04712357e677fcf6b12a73ccf92cc431f33c43dbed541f84c22a2cb49b7)
(pk 9 32 0x12627a1926b47cb22f709f6444838d053179a75973875443cfaec6d3f2068fc079eafaea240d1f96bd507a642e593b1f605326f6bd56290371675f9bb4567db5d8f8e2ffbad9e92c9b67fc4eb7c56a2cb7aa1fec3f334eadb2c6934eb2adbdae27e683fd9640fcff9159d666e01e86e77c7d385c763759eb83eab07d1a0b3a2f7c676cd76fd786764d26fdea93e11716060e28a1114b6c9e0f5bc7cca8f7908a3ef8c225732a0e176259622b314a450d7e1067bbd4b5c4bf48a0eb783dfb419216acd79472935d8d83e4be9579d7cb48893d7375af73ae59ba468d78c8185c2fc498cff83ebf2c81fb319aca35be79f541a903ceba18ddfb230fb3a490f66839e0bec80bf5d9fb4eb91506c6c911f9324f32698d075ced075abcdbe11148ac5ed52ba18f71f8139a2f8232d23be62b1691acd0d7a8201e91f75e5f82ddf33cd93b917d45487e7e7ca2667c60f3cb3ae6a447c26dfb7))))
(br 163
(br 152
(pk 8 22 0x59cfbf33b61735d8951c49aca9c8cce236b6752e133b16d7a482fbac2978259c731edcb2164d2e05539034919e64ed817f33568d825d4ba0d3e33eb126db33c701edbc48db6f7b735c16d1c156587ec4bafa6481b32592984c9db14cfb35e0d34e636e3678878ab6e71ee2b6f9f58dc2f70e9c67748dc717b0be853540a5efbacc116dba5c97af19898a72d573e36349a924e78a983524e582c7df)
(pk 9 29 0x39c5e8fd1adf674caeb079e4fb8ae4c8d2f98067d63b091a5df7491b9263c0f198d39f56c9a4a45c5d669e4c3d7a76d1f85d1e633c99ff623cd38e8fab525f73c98dda25d9be8dcceab7c463ded8fdb3934ba9e233bf7246746db61b6b5524f0ec088d02c30dac0f69a205d69b666977dd0d7e35ae8adf74339b26fb9f0cd026700ced2297ea967d2ed75e56c35b314df76e32be92f5f1fd9253cf22236caf7d5a2f63a18758da48a76f70985f0d24a7c143c974953e81839a6f31595e6d888bce7e92cecc2e3cf80c57a1876b7562b07b3e69675140a445c548b8dba3a3f5ef2893cfb4abd9d0ea4a3f72a9902fcce7d8c3763fc60a734f8ea293cd25c29b33ee06eb08a89b6f3644893c1ebd3cb4d92fcd38ec294664bc5283d242e3dc971ee37865e97b0c2987a32f6047ddeff74799403611f43d697a9edfcf03daa4098f250cbf4b4ea96b29dbeafb72496502eb48914cd17b7b681d5aa4bf3570ce6ad338ced59af5e57acc1c173a9d2d4999d98cedc0fcf21c6c1))
(br 173
(pk 2 1 0xfad)
(br 174
(pk 5 17 0x288b3098dd7a9bd06ce63759c4bf5b88a3e57fab9a2a5981)
(br 171
(pk 7 29 0x34e94b350d7ec3a334ff3b6575ebaefcc71adecf86ef2b72fd1a1db0434ecc57bd3c92feab7956d9cabab8a3b15bda93ab2dfac666dfd1d67dc296f28ddea1579250f0472ec26edf54bac575e1ba2857483b671f)
(br 162
(br 151
(pk 8 20 0x39a07f9aeedee668d737f354d14d2533e87c62b32d61135c2f1e16f34cd2b697627f23c5314aa6b7af6d25a59d4f11414b4fe920fa79fe2954d6f14c990a4664ca991c5ff2f56918fb7183c9e7f4914c359db4f29caae1d949ff3fddb0224c9db5c61a52f1a8f7ff5d7d335784d6815157e16e77d7354456f3fdf52897450f93d26374783cc2ee54372bbd44a57155a0a73ce5ce68f83efaaf73971a4dd61414f3cc3c77ced9)
(pk 9 32 0x595a67984f33b5afacc13b72fc338dd8528bc3ed5875ca132a1af02ff0a8b6ca8de9ed1b9fef4e4e8bd5ba41f38c5e8b74fa8e36adca461d7d1ae762771d6f09604445ad513a2f0e8ab1c22d6592d3fe62a98a58e7f853035aaeb5710269d55afe3595b0ee374add021aeb476e6b7ba5c7cc7771535b24d2a73493a72c78bc5a815733b842272bf853d46b5e2f144ca4a5c26a989d3bc0a4c8166298dca701a2aaf39afead953fab7ad21ba51e1e13bee0535a91ced6f3fd282324fdc1a2744b53098147d5e0f0eef45aae63bbcd8946bc2fa4663cba298e973f9bf33b7bdd0b64d36ba5c62f28c08a9abb28f3f91427042a9b2bef89b0ef56e689737b2b79abbd0a02cbc682323918537d2df055eeb25099cb7b5b3943ded016ce93f7aa1d8f76175c1eb7af5be136967ded2322a5daace106ead5314c2853e55bc66ed09a476aad04ccdb9a7ed6876ffdf735652f69195c22d51f154f))
(pk 7 29 0x4c2e75268f8ecf94e27087fed235dcd2ca66b46e5bf495a45b6f3284c1ef6b553c0ec166d694cfdcb8cd18c26aa7806779b2f13cac7c6b6f45c6c304fa0dd9e7fb41a71661f29c56bd6add2eabb7c6b076b66ebc931e2d6163b7edc5a2dd3ea5784fe50f15b1e048a2a79)))))))
(br 121
(pk 9 31 0x3cee92274d8f3d9ad5b3ff4843e7f9142e052f2ef1ce5ba776124cdaddea3defa5c54df6a3ca36d813b59ec55b6fe26c889b9e8126c4d7cfd13b3813c1e57a39efeb1b664e52f31c75acfac64791bafffd22b7613aeca76aeb7f2c1579678d5fc934ed2fc52c751cee937631c3bf749051e83cd677b7659bf7536462767db426c292536466ff2c3d5703d37ed15801c29eea967c7a0f6d21229da5f8f23e366bd83b9e4d0c6f94d51c766fcfe1d05bbfaeb8fccd5a36659f0881edfa5da484bfcb488851436fe93c152ef26a6af3d0263a6b0328e3e658ba3feb0acf61fb70741e546d65f3bd4ee33829fe91daa4d15bad2e3d09974ebd4d85319d4e869aa8d84c769e3fe6d911b6f20db53a78f937ea7a878da33cd8a67f3b40e14d47450ed790572b56677dc7af592351e5b645318f2223d13a54cd5f77fc835f731b68671f03a4e908aae5ed8526c3c0b247a69769e52267cb1fc75eec3e5d80ef2eb35d269fa36958f524797ab563b4899c3c91cb711150701d2451ff3916ac3ebfba7d4d8a63d2bb3e97739097eeba0454ee0f2287d1f93b3)
(br 119
(br 129
(pk 7 23 0x18cdaf614d8df525caeb3c8fe3ec66935ab6d82906bf69e15c2d93ad64d38d4e76d8f86e83f29cd4533fcdb5ecd9643c538a71f4566d308a3bbe36c669a91c26c74b94709a5cee6d0a3bd9079fc669e1eed2d48ad3674d6df5ac219c98db1f99e671b1dbe45613bb3ae69ada6543bad3fb4c8fb3668d3a483c9ed3615919c8d1)
(br 90
(pk 6 23 0x291e7c6b7915489dc55f10bf38076b53ecc57edca558dc14039b366d3f1f67687c1e7b66007eb8a7ced22bea14c75cd)
(br 103
(pk 6 22 0x17b56b8d87ea7d8db1df13b51f8efd71dccffc486c7e931a7b236ca64317fe6179da818776df387603903693ec436ddf31acee41adb1f2e29b37ee432b93527d6498786d3c83ced1f8bb3)
(br 115
(pk 2 1 0x6a1d)
(br 101
(pk 0 0 0x0)
(br 102
(br 61
(pk 8 26 0x8a7aeb2e32f6441d34e2281d2475a68fbd4ee1eb6968aefe75b2de46d673fbd39eeebb7b8a4bf3d9dd714ff228ac7a971bfcb5ebd4b46b791ed34c0d0722abd246d675e97e796591de6075fd563df58f56a3f0cb215932352b7640696ead524511ff294cb3248fff31ff21af7565a29f5ce543971b58e3de5969bf37196f682c73bbad3cc3713db40e6afd388667e52d33efe913522b59cbaa43114dd34d5a3f27edb0c53b84cea8746ec70ecd3b034880e3e3c66736bd4676d9695c6d8fb549a33d69c1f6fc2f91075acd85)
(br 75
(pk 7 18 0x747fc3e03853487cae9a34f5da897d26701c3ef601e6c0afe01f1c7731d0d9c34e778657233b0df0321878f522dabd15a76d7900e531187bbba5da8665ceb8cffbaec707874eed9aef11a7637524317a3f5c52d3575d2236932c73fd36c9bf21a569d5291278dd65b5d60ea68eb3dd7adf952f236e93517)
(pk 9 24 0x55a927f65f387636dde6cffeb8d0cf64194c1f3d9718dd1f8a6df35f9da3ec1b7365ffe62adec3bf5f561f6f9936530745c7dd48f74f814d3869f3cc2a1b9dde2766aa27b57369d77a7f88e333cc751f81d34e2e2be6df3b14b8c34f8d8ebbb971b1bb8a1dccead3ae28d3e7c3a171f67698ecf87c2f1f869d71b1b174f47a7c1794c3a771de1b1b0dd5325b0987d9669cc3f91cc98e4d332d5b68eed4fe7c53c93e9c2f0f9fc9a3a3690ea6bd0f99c8fdaa6d4c8f25314f87598a573dcf1be2675e9e4b59fcb6cd0628b5b6a7d0dce7f19669e0e43923d3c856ee17e0632ec5911ab1ba1b030a1efa9225646766ac7c774d2b64d6aab1628e8da18aeee70d3ae333f714cfb668f4df33c89e315227fc9a0ffa9b34d50d247c4ddb5ca14f89997777883e26429ce915733e96ccfae31ea798ab1763753640f72cab050f9fd221dd6b943a2f69d01afbbd4536db033c90d966b714cc567b21e0a69b28a6c6285f9c86ee7f278d3a3f0bd3692fcc3ea7c3a932ac9e7f3b8a68fdec0707f59ab45)))
(pk 5 12 0x3febc8d6149a6a22aba458932e6c3ac72d)))))))
(br 115
(pk 9 27 0xcf9ae96a9fd22e567936a457d4935061f9bbd2349122d2f8c56f3da4f7f3962a1f05cfedb17915280e269b638ccfc69384d65b0a53557b498e8e46b6856d34db4a03f2299ea3b9536daa1f96fffe7f18fe471fa89af9fa51cdb7ff0f36640740934c636994fe9b36df50238c9c53358e95e1d26a04cf5389cce8d3dbe8de08db414dbe55e913f9b4ceb761770d4d6e5a91539e6bf203b567f33e48a63d0f9b6423531b381d63d2734c7990dbbd489ad1436a9e8e13a6dc11aa78dbf6ec67b576e67179fc9e91228ab326d9ac4d41bd20bba05a482d5f596ed05389d05ce36d1d35852400db7022bb528fa5f12eddc264095337d6451b6184f5f1a67ca90553f596b40ea7ab6926b96bd4da373f86e1f911b6ee452dd9c0751c571c151f2816d1501c872645356b14da6348113a7f2294e6a5e36bd8b8fd41bad153baf43ab73972ca3a535c2e3434bca72d76db63b7c52a45efbb3c811597e9648a4f9cc977f435205eceeb7228e90cbded2d33b3e08b5f47ccbc78f)
(br 155
(pk 0 0 0x0)
(br 93
(pk 2 1 0xc751)
(br 105
(pk 7 29 0x4a006950d02bb37ef88f772801c33668cd2a9f19db9b655f4f64335929a76d329085495146d9b465bb3e0f09f36b0ade5737efae700df16a9d93ce73dc561b7db0d1886cdda1f19c0a359c27b564db3ade3d6ab9c4f45217284f83db697b9da5f8aca6eb1fd9e45bd2d05)
(br 104
(pk 4 7 0xfa1d51bb4346bac63cb)
(br 153
(pk 5 16 0xfff4f6b2171789d29d2f25961d3c9ec96ca76134cb8d7471c79455ba04d2d42f860f)
(br 179
(pk 2 1 0xa2bb)
(br 129
(pk 6 19 0x15796da5d9e670db790bb9ac2e703edb2f51d64d69167a053667fba4a5cfecf2ddb41e36c6795117ff73fa8bdaaef113a36d3c5627bc8cf7a1ba2a54605dae9)
(br 113
(br 99
(pk 7 19 0x21c09a8f763a0a4f83c22457281766a92484dab94ed8534aa380e21fa251f7905f3d369119ffa033c9377a07e7b9d0c8a6f77cbda5d2b94e567b7e3c978df8039301c2f04b38e18e4c8817d58f23d7dc4ebe39e01e6d99659e13729cacd225663a6cf6a959b7cb)
(pk 9 32 0xc700d4fadcc72473fdaa3b436d8c5079962e3864f7932ca3bce3665cd8a36dbbd4887c4f15079deb398ecb07a6f1daf5aa7b15a6d221f33ab8cbbd0f8aece97734b8cd38c7846aa4a6d9d61fe5b1cf25e9a76cd00633de81c56f2f3c34e038f5220f431b6aecf6e3366fa9ce2a3d4333a6f48a490c1103fab3ccfeac6ba27a9e5b35f4afc71a76d0a90f1ee5a9f679e46baf3720fd15af43c5ea297dc073efb41e792990f3054bd567da7caff88ffde67b5fcaf1f67c321b2d9e2b3f84e0448be30c56fa4501ef2a7c22815787d714ce45511eee341c98b7cbc716f966d9e527aa3587bf93f93cc4f3b7863f81cc63d7ac90549eaf7c6188b6ae436cd3c83eddb47de190cf6816a87f2997ed5b54ff7ab2d98a3badb6d220f3d52ece24ec8f64f14e679bca8e177f496d90d9c1fed19c53b71671db35062dc0e7b3c9adab15a1b6854dac0d450608e5a28da6bcf3563e94b719fe8ce54630f489628f90be26d3563cdb3))
(pk 5 10 0x12f645f85ffe99f0dac377690d9c5f8f83af62a8121b5)))))))))))))
(br 162
(br 202
(br 126
(pk 9 36 0x94e6be8a83c4f0e35e390a198ff2612d1712d112e95ec3ffe4b604a91f1d6c90e2787d648b965aef13a1be544968e14732d2dfdc7409c455be9fbe50c5ee60582b58c7165e969d7ea05f76367faf5d65aa305714b8d9d316b5ba7e0ee6409d1c7b0f96168edaa72cbbaded6fb5a78b43cb763b3909ec638b4a2d3177a083c850ea24a2e0eb325493b2058edc7a3b98d3061bc609be4758738adc15b4170e32adf29cda868fd6e0bc6be564e62f6a37189d7a17076199c5c65e7b05c083a3e205acd688bf2b0420e5829b51a0fe527be8a9fff731d29f4d22c52b8a862a658f8d5b49569f58e2dbd2143665be6a8b641fcc54ff4fcdaa973c490d65b7199c5e57149fedf7b495020f0c782f6b7d6f96816aaf5f71f0aaf42ef97dcff43a10ac31bf02f67cb69be2bc37c90829b50ed44987fead0552a0414da5aea06a3e7b82d6fa931789c176ef685df26d253a83c868bb609)
(br 186
(br 42
(pk 7 21 0xae86d2110e86f81208ea1e9077bcb4d31a75bd9dee66ad16a39fd16e58378add250482e274d0d4733b45bbc3a63868162f5b3b95b2f13876f6c7af0e6d59f048fa65d78245b7c434cd04b50589c97c55a3bc5cc6f689c12379fb3e677eacd9bec2af1f2193c9ac45a0918a69099d070ee190d28c90c6a968b85e93175)
(br 78
(pk 0 0 0x0)
(br 56
(pk 8 30 0x7ec4f17e275f12a747cd27ded02ced747c85be5704dcdced4ced505e58de39cda18058f73af7d2435b3b9cd6ee709b7c8c7386d585f4874a57c082f2daa67d9c124b62ddeda71c6770549a0596273fe31d79648cbf38954ee84f8b98fb3b4b35257c312e118ddb06b9f59afb704878ec998ba4e6cb40a18e68598d4126b25499dd996131e990fbeb476cc69a05252c8bdcb63ee6d52ef2bd367c70a3049ec028b4f0de1333abcaedf54b55edba864d17868ceef253b4cf9344e0905cca0e3dc390f74eb43a333f43f19)
(pk 9 37 0x39c10494935755b21c2c5978c6eb78bda415cb665dd17269cc130d13cae87a4e23d0f1211a88aa5aa0f238699c0ec5b561a87961aa1c5b18b528d75ec22769be4b30486f782d7e350b13bbda64238d04cc8881f0e541219e650f0254b99a5360d1d72e91b2d05e326b3398fb59089c47c204cd1657268d6eb3c4946ed2f68658b5a636933b3c494cc4ef8a1694ea90a181e225d711657438a8d416a0197e43b18fb57aa4dfbbcba2e57e5857596a8c5bce2307bee171b95d96844e2bd96577356da604af17b4c30481e377541f4340a586e7cd256c38a9e4d40b2d0cad9382536c435af4398934124a467b618c87b859160f834c68d51138770ecb61312533827da551b8172a91c346eef2539825035b20d12d48c86a9ecb5f897543f3b39f1f4d8de6975))))
(br 137
(pk 0 0 0x0)
(br 161
(pk 8 31 0x164ff8b4f29cf62a8395dde0dccd173574eb5f33fe4229a1a450f97e2ce30427c3dc4dce0284c1e2a5766e6627719ac87d5e57078a964ae534d8648b74a390d228645229d7a34f69b67d64efa65795d6f21699d68cebdc7673a9058f73f7a642299ccefbe0a6af6e0de0b4c305dd8c5ce862a932169addbe41734d15e8fe4b259af21698aeaf9b1c749f6cdd260b2a69b38a2badee61195ebedc19772899dd2bceed38386e9e1ce8b4b314324214170c17bb0eda60bcda5c1f298d2ed349334c687ce6d315df19b6ad13f0ad9666677dcd6981e86954834b46e55936fa055efd97e7fc970b4798a66e771d835c9c343ded6fae84caa17d27ec2e296726d08aa8a07abc2642453fe41acca8b87)
(br 171
(pk 8 26 0xcd05f5b483a545d64e704174675d7be966e98c819f92fed5bcb2663dd348113918788a52ef69d881cb2ace646af7d5d434764d1c5013fb8a47b93ded5d2131abf959c31a6b6964ccc6d3a6273f90a52eff985140b1db34092e458240b98aac9356f713ee325d0ab7e35a646af39975cff47316195a19fddd6064b4f68fd856e4546545e15421d0ad7a4f885d45b260bd316fec7fefb4a5)
(pk 9 28 0x31c9b17ecd7796f689df27f95c7f9689e67d8e275a4d9bf9307edc458263898b3a92ea99fe5fa08f5768c55be5742691919887ef93fd36274affb0ddaa973d8645275692baebf6ff8054529829857b5aa111d95c7cba1d5da78f41faf6f96a692e1e1cd0a534fd052e192d6710968851865a4ae0f7ec9aba2e698298b3fec9c45a8aaf2685cf6df4a2d0dcfb8e66f6c3427d2efd97e0f24cbf398b6bcae2f3db7cc5fe4df285a7f83d05cb968c97195d3da7fa6fdc456d0141ef69cb969bb22adf579aac574156f4f7b59e2972fc0fd2453fe771519b6b9c321305ad18a689a1927579b8131ee582b39f476961c16312dcb729acf62adf5d0ad7b495c428a215f8a4320b1f1452b88c721eca098be47a8576633589c3a674f31df2e6fd82cf718879aa0b5a3b0995da4d67373874f6ba14db841df36b4e6e52fd5e1116899ec3e845e24e9b47a576921c0bcda12dcb04c3c34dcc5508fff97ec53439c4d67b1e95da4423e0fc24d81))))))
(br 70
(br 111
(br 137
(pk 0 0 0x0)
(br 103
(pk 7 21 0xf5078bcffcab7395c6e4262c6dffc791ba7864ce1f13b46c13f5078f5830cf5570636ff48e32b8a5e28789032990cf51d3cc999fdf0dd0c1f25a87185cae7fb1b2e2fe68f56df75a1780cdf0be1c08d68c9721e04eef14b2b44e14c788ef714818d16e97ff1e7099c3a94811abc80627479ac8ccedf2190a5312db7)
(br 58
(pk 8 26 0x1977de594e3d44ae3e2db77abaecf85c148f8107f949fa1393fd24818605e09145292ce3eb1dffd9900dce1775d026a38dad6ecfe99025afa6b4b99cd59e227396e317e8a69d3a17157948f0a4fe890c38e51e556bb517d6b5e67151c96c5235afc4ca4b3efe0ff0e71becce8900eb5a3f33a7bec389d7d9c9695c8745515e6ef2a9c5250dff05e34790f88b1e2939433fe7fa5)
(br 96
(pk 8 28 0x24bd44e7f35b986c39fcffcff3e214f8a240351d8e3e23ca5b874956f4cab1a7fa0796b314274f7a9ac7cfa4b63a3cab80f42263e3f496cb469c4e13062dd157ea5336283a55f3869c2fd36a029f5e6eb3e7f9566a132113bd4eec4795d3935d210c943e5884175b022124a072cd59ccfc3204c75ad2630453c3ecb338f19121731bfe0bfe621921799ffa9772392061fe24b9698d1fb487cce1d43fa881cfc31ffc3cd9e6c72ac761dfac22108a791bc83cd8db0bd496c9d286b1d690f99d476105cbd1fa1c1)
(br 22
(pk 4 8 0x3e07e3a2f14b9cc78fcc6e523)
(br 175
(pk 7 26 0x298fe3efd7876fbfebf2ab944e92a999f820ffbc9bbe9ffa9c87728ff495c09bc99a14d9c57860cdfa1d396345255c798e2f4943e58870df4b595c2686461499a35b93567d886a82728ff4a88cd14956462263968f87feba521)
(pk 9 31 0x56c7f1d056e3a724246ba6aa2172d1d5fcebc6a19265afb84caea36f6864e48d6e49879874cdc693697f34d9c5abf0edcb1f11d113866c907d443b023cb3e8719a265f1318d3a05056eba1707c7525a81d3cf2b3e264ffe1b588f133f99c6bc331126d6ffc1feb9ab3e3b4ff69a88b7ae627fd2779579912d92f8e8134e0902ff5d435b8e9081f869c34f95bf2a91a9365c7aed75f131dde69d9f6b0f90fd2c51887d8aa1f71a8a133a9da578f5ba7e47b397e58a3ea362d27396183f021d81a6a46d62ffae40b2e89fd534944869ada9d7b6726749098d3909fea985c5afe8694358c534a5d96ba6abdb411f396945079c8d568647963639d4fa841f8f33f46c794b69713bd47907dac45975394c3c828bd05eac71fbec65bd56e3ec486a3409fe290ed8e38d057d99e490c5c8fa985efe2371cc7eb98c94fe38d9fd31843143e34eb4130fa4e598fea639e65c96c7938c81823cdb8b51e1e510f1426387d881e5bbe2dba54dfc813c8ed2f0c3c71e65c30f16700f6b699ffc6a1e9e5711d46a2f28875e30288c3a495cceef16c7876a1eeb131b7d0d0495ff)))))))
(br 153
(pk 7 26 0x164ff7abf99d0e41793897ea26374fa83846b6fcfb2627459ba26cb2d46b48a709f2fc82217b07acbd5e451824b63b6f65ab26a7fd3c128d73c79a5341e4bd25f165934f6b2626d46b5baeea778f9066c4d27)
(br 181
(pk 7 20 0x21936dc4e724109d8fd659e5026af8d9659342eb7739d7bc791f0ab7541773af8e65dd8ab13b0bbd284bba958d04813a3b336139762e40b14d9ab2d477785502731e4791f991fdf)
(br 195
(pk 8 30 0x1e48615756a35e724edcae13cd6f2925773a3c75d547227091ee42a15c3de35e3a04973ae581d8364b42a9a152d6f9031e9447bdfd31c4d352a7263fd627d1525460ed979e33da1d642eea5522aa4e5f25a5fb1c8fae3dbe8f8d66c0abc9a70dd42ed32e7659a7d72a934794a5f87d4763bea6e342ab21d3db2df43e674db09a98dd0488f2d2bbd4fefa928182ba469b049dc9a027eb1a2076e9dc54537d252aadc8ad36fa1df2713163)
(pk 9 33 0xb75d311ade4ff83cae4f69bbdea9281829f85d6e4aeb98c4764ee2ca53c85c1e812fd6e930e9dd76d213efe395d91f96c45a71313dba879b3ce252717e274d2cdda29b18956fa18b3f4f209313b85fbe93491e50c4e6d394926baa3434e436328a19dd0d6ab08ddb43af8a51e50df4c663a40760bca358e4adfd30e5561da184fb4b2c9a5ac28364b3f4c526a28dba5104a35a6d2df449de8a431eacbd4e4ee272d77b9ceadf6139604128d1d52c78ea82c2fab2c711e5f9bbda112adca7f4961319dde443fac44b9634dd5357412f67390cc6ab617e61769b941e775ba343a8211bc875021e5e37cbd3e134ec8ff74b29a5992fcdd44e61df05ef2f56277a28832e62df56cb63c125536ff09aea5743315db9c55be8f77b5)))))
(br 58
(br 152
(pk 7 29 0x2aae8e57792a36f43e2c5a2d5e0aba5286b3ea398d6e8d33bc532d87dfb625a8d5ded71b82e339fa100b0d5551d520f69d678bbc321f2cd78bb4e03799cfdff7d412258951d0ecfaa5fb0fae8f98a4d7bcd7d821a3eebbbdaa2df2828d2aabc7dde8d6eb7d84b16a4cb6a394cff07fd9f14d07ef5da8ebce0d0ce2d76d705cff4d247fc99)
(br 103
(pk 8 27 0x7d233313bbcaeaf169e52b7c6d35ee9a69a43813e70b32236304bfcf4ed417bd1abfe1f1ae351a8ec792b1c93c25a4d46824effaaf331ffba1feccb34675b9f3e331f6ef631334c09ad930c99d024f26abcfebadf299bef935738068fd856e5bb5c3ebb0ba344e460957be9ed0bb31c4ebca7dc2ec68475c6b3a93219782fde4f10d6cb9ff697ff132eb8286b3ae72d0bdae7922a346b94c3e7fd25a82e79cc94fe1318c64507a1bffa04aa277a72adbe34e3a3ad8ceb0e1e9cd71d20abb52d8f1df7affecfbd457af4909b9c6af25aeb43a3dbf6e132174640968b6f442f25ec1a2d9267d143ee5b6916c39ff05d3c5b1e5bb3a5146c15e8daa8fb1f32fcffc533390377fb5fb3fd0f068dc3e7f3ae435fc9972b3048b)
(br 89
(pk 7 22 0x69996c33ba00edc9576e7048746ae743efb08cfeb4c29b7f3f3f37c855e79c48f2e57d739fd857648979f9dfbe3e21820e934943ec2f9639e51aaf5bb5c4ba1c897fffa2f1cd121c743e7121d2aed4f956f92137eddd71e0be3c451d792b99d8e55b4add96af19f9cc66ee575909343e0eaef78537d1ec20ae727)
(br 222
(pk 8 24 0x4785e3fa18b0e9035e4b8f92934124785fd6b75c72c74143dd0a2877f33aee926a35d416751afbc878f1ea48d7264baa9d05db8d69487cc9ff4687de49fa31e46fc87d24a6716175b87d520fa37c9f3be5c6276334898d62c12277d25103df8f1aefef93aa342e07dafca57a3d990b7f82e1ae9a7ae4625b0f91bac81aea8bae097ccfc0fc16171ff539f1d5f50c8716e521f7c711f2344816e24d7db2bb7dde8691282cfa1)
(br 75
(br 113
(pk 5 18 0x7c664f6589cae8fd7a2cc621fa0e8fdf297e59f92b0812818604b2d82eff4905dfcff899)
(br 187
(pk 8 32 0xa67adb54df89ce5963edb8cbd19ced14bd5fb1caee5165ed11768a4c80a2dff2f74c9f8ed5b5105133de356f8ba48ce937c9c9689c3222d105498f02ec78f839fe5799859add25d844e8f40859ac32bc7fdd7f0c740c7c1cdace874d59f0ba1b4cce4d7399abcc6baa9d0582a0ea2ea1ad1b3c9ff331b9d42782d6c5ee7759ca04aafa5a3fe8a6d1385fbf1e17f46c37dd0bdbe13132fe2f45ae9b48acc84c7cc1bc142629a87e8f2fef33f8fb1327fda67699fa2279f87fe0a2f961cef09a5)
(pk 8 26 0x24de55b2692b3ac73894ee757a7e633accc719f8fffd8c6533f87d6ea265be520e124daed35d8e75bf28a647b5c3a4aa3de270dcd77c9fe633fb4d3ffa0b4bf4ba3f6363f3f0de3ce50cae6b9fe7f10cb5be27334bf1f5450ea36b4e50cd6f4298f048d5972d052bb951435ff6fe7ccaa1a8fb5426720fb32a2272fd29d5a7fb4cfe8779887bd2d099fd0cd73ffda1aecb5a3ed1e65c08bdcb1e20996b7ce6dd755e38a3c9fa2b71ab6094393de4834d55c6a77da4ff4cd37f2989e1af7a17417ff69be9158fca97352063c12ce2c6bba9042f163f62d34e57c114a8f2af3335a74163f62e669d4d7bd19e62fe96f522ddf35049ca168a94e9271e47aff12354b49e2c931323e0e8775d9f33579458c14990ce7ce49ff)))
(pk 9 49 0x18c12d8ea9e249deb4e96853ae7df313b092dbd3b3a01a9f5bb1998a2e5b85c0fc1fe5b06fa1f90347ecc8fa7de4c7c2f9f9f8539159e2e2ffe59ac766481a359d5bfe621d1acdff1480f8efae659a4d25fb35e61767d98a55f5d9901fb96e7e369e7eab7a0b90f3f7fc0ff5e87e264973505711e3298344b6b765b021f8e3a7aebae5b01f9279f206cca3f1a8bcfc7d1f65b0873f66ff89f8ffe607dc687e293725efa64b9f63ac99a39fc597ab763956fcd1aa3bb5520662d9f0ba0e7f25ebe90c8a7bcc3f2add6575bb1ca38ec78e20ec7adc4e4d7d46c10cd44aecb19cbbbced43cfd847d996c8a33cca3f51d18bd38a1d8e5516f5d9f129d3ff06de67f1d746b4eb897e40cc6fb9ff51264122c8ccfd7a240eb1bea35f9bbc10f7ac6a1f83ee2437f33c65ef7a1a34b345aa4714629eb8fb69a8e827f22794264cc566ea3ae7238d53a5744f1615b8cd7d41132a387916c7891684cc7b5c3f9e45c902cb72f7cff))))))
(br 98
(pk 7 25 0x793954e194b8f815038f3aaea79989088f6ba1f952543a8fd3f07912ad6e30cb1c583a818a552ef415d314f378c6bcfb4e8cd02c54529e6febd043a7be2a2723e35753f3c6f60a87d3cdf28fd4754af4f6bb5ea29b)
(br 214
(br 34
(br 126
(pk 6 14 0x774a0f47178a82d2a50e9e4aea97789c7c797b2b4e84167513a7f44120bc5a8e39be2bf2658bd8e1f13d9)
(br 28
(pk 7 27 0x5977f5e8cfccb6a1f9da1793fcf8c75f9d2ccd9bf1627e5fce2ccfcfb11939de54791d1e70a1c1231fc9de5947f99663f106dee643b908fb5e9f32799e373bbcc66fc3ef3ea95d08da6f4ee1d75b314ffacaa4ed72a3f1aa3fba2a59fccd3967e5993f67c16094b9e4e6cbe7e8c62bbe31871a5eca87e3edf9b322a667bf4c4afe6999b7ea675)
(br 56
(pk 9 36 0xbd4b9a96abc0313aa47cffb4cfe25c5abc9e725a4ba53f9e403b209128ccd58fc6a5e193fb3a2c13e7f9df107366880c1fe5079b104886c1fbe35e2bb7e33a2dd6f99b466aa6cfe452b8ecdfb9cb4c6b671079ff84fbed99c818ec2697779a82502573baecdf9b96795f13ac123ed30565c1c67da82d8d96e52a74fe4a83bbd03a49a2dc218d070581e68e4d28b55eccc53764f6f288d366257779349c0de2ce2d9d6998ab4ea73b4df99617a4633cfecbffa498799e375d3603f512d00c8c128fdf9be496c49918648a77048fe7d07062879fd268315077d3cd799f7f1349c094ac25e9e52633e8ae2bb6743a777e6273fb098b7e31a9698f2ed2f42f1f18ec9da8392934ee40d528fda67961ef018a2f3e49b177b4f32d620e8cce67d2aeced6988d658df13bb08744eaf2682bd8f2620c52cbbce23ead39de3cd1fa6f3e75d76ef7267d9caf11432578556dca971f19a59724d339a99ab4e1d19fb2c58c35871f5cf6c6197e60194e7ab1768662ce2c2629b6fc2d868649a236a166fd368fdf9b32ff859cf853b42dfee83e7b72875de72a1f92b09fd3676b32779fea77c6387)
(pk 9 32 0x4528b056937ed32fdaa426cb231c5997e0b0492e99a6675e59badf065d467ff68348ae519a7d9da1a52a04df9c414c4bf5d7fa3d4c521f434c632d87e8e1a7d26b19a9b24f3e2c12f947e40ca3d4c636fca9d3ec3a0e54ced2a0a8bbb1fea4d31e6c82cab4878935889465b1f47ecfb1df28741c7ffa40d522b5e34a6d1fa045b9c9a7b0add94d8b19a0aaf3b71c5a3e63e104aa507ef19f164e2b6253c97896899f38c121c7f44f64af2a5e65f84d87e76d4d368c0fd1d9fba7517e3887d98a38c528fd2e435fd7999f2affefaba636461fb3e2e30f879b4c8fb29ced86d937f474dbe413a920663664c875bbc71a394e275db2ccfbda335a6da43ea905698cf92a9f3a9d3c60951569cedb24551c0becd1dde335446b1f99f2a091f69d4d85412c73b4dfa6f4cd68716f93abeae90375c99fcc3c6d3154d9fcbfa9bfebd))))
(br 90
(pk 8 28 0x1068a8799bf469167eaf27e32668d07e049fcb9da2a3edca451627e5e81729bf3b4f6ebf78ef0b9f9719ec549a45bec170eb732d857ad26c349e4527f2e335a749913f0fe7d6e45178ffd5eadb2d2e87228abc946dc50266a28c461bad22864b3ca76adcfa3c87d18e33eef6974395f024d3972c370fa525c191f713346a7988caa10594c93f47844fcaf6716f954b0aeca73d95e551a279b311c3996c07c5d93bb4e8cd46aeccc996a05f3f155b8b3fea95d934cf9399af545880f8b25138a94c89946a79a0604a67b3f5845896f49a6a9f93f6b27fca0b2a67e34f7a610bbd3cc43a053cd1a2c62f63c7877c25006baf2df16e13dbe4c446d49a0f8ff8cbbcc65c1f811185f761e7eeb82d99d72a2928a991f799071b2dbaf47)
(br 30
(pk 6 23 0x2a662cda4eedf411385a1c526b778428d75be0de2d46cd65d3a1dfd362a4d98e9bf3cf8cd32d9da34bf9a80d4386f14865cb657b84d44843e9b69d5ed1cea8f)
(br 74
(br 46
(pk 8 30 0x66c86e525aefb27b49f7ed5e6a424501adc6d321f33446234245351eb54ef38b48ad1b1e5882d5e6a6e57939d61a5938e9d3f85e933a9fc7f15467b4a359b0480de3143eef43f409169c2934dfda64937104beb4e974efd8e23e7b62c8df7a3cbbd5e4a2571693b97eba4b9ca04d4b51f869ebc123bc6f4a78c8a4349e4b0e25334dfadcbf16d37ed373f01617919fd0729e1a9b24f3c483b110d16320921ace43576bcffe94f9c3f1efbd16ecb4e7e97b8fb1537e297eceb9908fd647c5bbc7b64d57a6e8e8d)
(br 78
(pk 3 2 0x1fd7a41b99)
(br 22
(pk 8 26 0xef264cc09904c9c7262c4a7900d196979fd65a3f5c6ffeef57946c95a6efa934edd21aefc3fb228d9bd30fcced54ba3f67880d69d14b7cb8d449aef9b20625cc817de1aa5d0f74b5964a2f0f3e7fbc39c6cb9324c316e8879353eebf788ab6f9dc50274c90d8fc7927fc4583785f7adec8f7fb19afc4387c952eaf779ed76c9f6778b4e0d39035c54aceadc1e6f240e58f2bf37e17fc403269a6bc3f8b26a5dfb2fcdf914fb47ee27a9fcc502af43adc96a4388f8fe04d7ad5350debf32b78689e7f7d4b928df64eb25a90ad84c76d5cc9aadc3e3dbb2257165a047fef111c7f67a9c552af19462e8245a0579976f66da635df9f87dba96442b2795bdfb08ab6d25e74574b22cdfbf84d3753)
(pk 8 22 0x234fd2f74d85b96d6e1914b4c86f1f6fa6227bd07c815d4dc342f5d232d02c6284cd61bd2a5c6b6a9b04831486be7e1e459cbea0eb765929193d5e03c45b8a1059dee93251b2b646641caf372b8a9280c5fb9ae1a5763be2bcc557a715d16b714d97f17a7f338b165a477cc8e31787e5941cfe1454f1b1c9fbdadc2d38fbef01e70d4382fa3706a5d9977865fb2fcdfadd1a2d3fd32a4c4d64a16fa8d13ef9ce1e26fcc3f71751fcdf0a84459ba0e0bef6941afd9a56e147d9a6bf09a353753))))
(pk 8 30 0x2d1ad55e65541232ca6ea6768a51eef00c818156efa40c32c78f1719f64a093fee775cd2fe2c8f426607d068bb254ebc76aa775de0fb957a8d3747079a99189ed99d559068a7e235f4c484eeb2f8adc8b651b30462f62a4a9f8263dd7126f88a4558e389325398a8adc5b3a82a3915367f54a34f6cc24c9957a7ebb29dcece8ab33d72a634c40361baef09367d70b0424ab78684cd52ed32ceca6cb346d182d030eda3b0fc8182494f62a8d57ae91a6cbf062f5d46d3f2f9fe611a2dda538a407e3ed04d6ccaa5f982a6d474c6983b1eef255bb1c5956429f9fcf69b15df)))))
(br 46
(br 226
(pk 9 29 0xa2339da2e552fdde4493faf4d8c7eaa58e41a7c484c4fa0b3e7267b357241ddef275d482ddc177616e999c22f52a97ea2798f20f1f9346a42bb0b2a1deefe5cc9f8551f993fa6d282486b5414b35fb6e35499c819ed294d8ce22089c6493cfe557c899663125048bc8d649a37f74bf75ccea92e99919c4b22240c3fb3ef20fd72fd52f97d9fb4d1e75bd0d71e9fbe5527747eeba6ced2fe1c478b249a45fd049355e8719c44849295dea2ba461747f471d716b89343b7941dd6395fbe412e6461123fd323ec4e2a9c68e755d45057ae3bd208b33fa0eb725579d4c48c84ef231905a9caa2a1302cc6c9fc0a22a9469dd4481b4dde8275291645a26482e1a5f8162ae24662b7674aa495d235bd965b0ba6c1500c89699ac325fc1aba2533753b80bb3225ffd6297f06aebed4852e2769fc17439fd02baffe76825a6fac244bbeca4d1b055c1d6f667e02374928d9bbce79fa08cd89263481912d37b34d44ef3336584b716572ad79dd765b9534e09357a7905b104998ab8d8ce8cd30b19a673ccfcb2eb3d954e26693235d9dea4b346dcde3)
(br 18
(pk 0 0 0x0)
(br 238
(br 74
(pk 8 30 0x620de06f196592a1a34b45b882e9e20a8b461ac2c3e27713f89f8de8786832e41f4a06fb7f8b64351bff602e2dbe5c5fb4687f4ab78255a7b2ff10e2ee854948d08e25d420f6f25dfd6f126c290825451a40cc9c50facd079448245ee746aeabc2a498f8256e22634595f3f71456363da1c7546950fa6c71b2b73ec59868245957fb46e7365b8806f52904b656f105914d5024d1a77ecd6fba0968b78c1c12af46aeaddc537470afb2b71fd2825891bcb34ebde2c3e37392d139669b4b78dae22740c3536157f95ee41f4e85f744afe0fb127eb7f38f2523edfb2fc713fd1c0304914ef0bc4a1ceb62844952d04956af0a888a56f1f6a23ff957dd9678d0e0951b20b6fcb3f4b31fadd3f2fc17de2bc5adcafef73164eeeaef7b0fb629bd30bccd)
(pk 9 29 0x16fd7d7234791f76ef11fc7bebbcc587e7deb9192a6e8e7516e54451f28f1e9b0492a1c58210b05e27ae9fbffa09d51ee24a0954a798e22f05816d747c4be825529b3da1c28738ff9016f2e2831a7f90d3e53cc12725a57bb4e9478f19a7f8ad91ea1f6aa05fb1eecb26b9d526240dc5367fbe5a74aa5fa7e0927a4b31cdde315daee24944ef9592ed3ccb214ea6263cff337f1acc4e4668e62f19b1e9b089dc94451551c58250e05b8a3cfeb714abf128275d31c47fb2bb473ca1947163bc68c5120b0190adca7175c484a91ba747115334ba62f6c6c59675238cfe48e30d1fd033fce60cd17efe49b8a1afdb9844ee49f16d23cc6824950e825d953ae99478f12f47316e34347d36f1925de8fda6bb3b89c122a1a7098f1a14d9fe6d0522455fb2a9dd8913d785e09161e5ae343159734d1260e177483cfc94eb6f))
(br 34
(pk 9 29 0x5e799db4d44c46676b1201a3f69b09a73b83b4cf3f048b86b76e24320de95c4092a9b03c84443ef327f27e1127e55b8a56e34d80d72be22a8fd99fcce1969966d913ff9a9071173f1f0733f353c8a8bbaeb27f69b12092551ef0a81a708deb945dd7206d304c1a01aa4a49ffd1c49b2d409a8ba38c4a575033732a93a8063b6e3297ecff24d5408066ac25a864494e21cf2c7e8f2818f2da9f92f5259d32505953dbe5de093ac784af62a2d16921f47be88fbd7e0871eebd1df5a692af048cd28e945a3f0c97e7b549d455f27f8e2165f87c4e87269fe093d8ab1234505ea24a1795638ba48e3f2fa0bb100cee0954a1ceb6f3d4af052b5fb07b71865e60e2edc5de297f858dfa04c4d5655c7f8e34278c5747b397e7582ebc136f1d717891681a0531fa619b66481e2259cb3129a69bacb4cc12f92a779dd1eb2fe578af41ddbfb08b4cbe412193fcbf4573)
(br 26
(pk 9 28 0x35b88b8d253b4bf0fa0824af359ed366a8611048be242ad36387d1b6e1168e1f3891376359487116ee7f5923086d9935b90d1645636ef4db3058a87ceeb266c4d30b7305caf2500cd67f14a89efbd7646771aec999143f9905d5e46bb3b91564cc16e21f08ae9fe8d334ea0b91912b7b71a6ca3fb69a1cd4327f2fce62fd89284452453ab2d8cce62bc65f4cca855fe335de56e32dec6dda19b8b388d28cccd05e6c170e658c794ce3b7d2697a769dc7616d35a57bec325291d4ce34fe5d3ae558b3a824ef890f8874dae8797e7f864fe670fbe928cecc44b233b9cfc8772ae91b719fcb3466b12449d5e2a2d1b00b31663b65a199a52e52256f51c853f2fc5794bfa364886358bfac72fd52b76365bc68c5ed3f2066d19a237f65fc9157782494ea738f)
(pk 8 27 0x8fdae0b4c34e76c6a19a76b3babc94b8e8e3cc7adc6a544bb0a04e63f3219a4bde09160485e558816d6824e4989cc412c75baa505de2a17538a305747c5fbbc221f47a111ec2d38d315bddee76382505529ffd1df1ef615fde2ea90487cef367d19c6acb1dc68e3d71c5dd8d91bffc81a2514a117d048096b4529c59fc46cbdda71e19188faa4f6893ad1f91f8ed6751048b17f7659a23f76e6462fe0bb78775df5d1e81812a3de57d4b9882178b778b909124515751ca2ce611313f92abd74ea42b780d9246ae9da9f92aec3bd305f3215273f95fde3cba989dc124520692ff))))))
(br 92
(pk 0 0 0x0)
(br 194
(pk 0 0 0x0)
(br 126
(pk 7 26 0x1f4142fa97ec7993a39dc2f8b667733e8b1da78d02bd3abbe89448116fb8f8f23a5499a2f3a397e29659d61c1d5120ef2818796660ea933d939c4cb7fe41266528142c5c73213938896b64bc33ed10504be4f21f7b02dff05e1cf9c26d2d63999fab2092a7f8a2e61d25049ec5481aa71362a3f)
(br 226
(br 18
(pk 6 19 0x12f979599f93f873b481b0fd8daa42a8ef5cb3533e5cceba2d8a7c8967e6b229ce8a3f10859c4e617a3996d6e1c5)
(br 90
(pk 7 27 0xa3bfe90dba75a8b12be6cb2669bf7281269f2134ad334a6f7c75aece43b3662d2d442bd312a4fcab25d7288c86f1d82a1909da3349a97b21d11e12ca9cd64fdbf11b13baec55e4476e18a7e6b5b962e75e455a62c1c65ea21d17179cda1a83a19e4797b27e952419e7f62bc62646b6258aed27990375d995b8ab3)
(pk 9 33 0x397ec1a7de57bbecd49033ba2da3f3b5cc4f072a4a82f8e25ba2150342b7a0baec4e16ce153117fc80a7279313f7768b677178c77fa2175905fe60e17bb4fdb4e489d7a7ec5d1c2a3a2b60de76453ff792f3132f7eb4ca721434178e712fdfb0e9dd765975139ec165536ef10a7fbea94a090d6bf154db3265b213baa4eb0e04f1169188a95b4a5223216734978fb5ea3fcc9340687cc6f27f362696c35f1b227969a9c8dcf69732d98d84478c176416a6d504934a42f4a8b9b01217994a4318a1c367e0b04c7e87338b84b99044e25f9f333e1f8e69b4397ff22a6211549f4b815ada45f67326259afdbbcbf078ca242fa973364bf439a7049dd87ef9132fe0f9852f18bbb497b85590b9cef99638745e62ba664799b4ae7d0a5e77af88ff0db3524da4aa68fd030fb1991486f7c52e76d4eca798a985a4895e3052ad91ff4ae8f1b16997ecdf87df797e21a92a55e86e240c869e376878e4b38836c8ba1d7b47662bd99d304b1cf276d8aebb3a49675d9dcd362e62253cc3a272cc10cecc98ebb999d1adcb157b44eaba698b086bcd5cedf26ae85b4c9549e6b77ee6c0b78d032a76bdc7d8cf1f9293f4dbf60a75132456643292dff943a99)))
(br 158
(pk 4 14 0x13050b212bdda747db4c9da75225361f2a8cd)
(br 176
(pk 8 25 0x49e243118a43532a3af52df964fb6246e15ef04819aff7904bd4228a3bc93b3073372199541c7973773bf7c57957a8295f6f0aa2855c4bf4fc03162a655d73e5d8242d123aed304b9ba9d2c99fc8e220f9f75b49031f3a95d08b7c3abb0b75cebb3fde3ec2aea0b448cfe437cd198e7c893aae85d9ad388976952c3f2fdfb04811167fd4cf621ebb1b18dd4c767f9b7bccffc9de8a65b206b79dac499f756f91294792ca26481bd2825023edea925faa5fb3891486dbc83ad37ed33111b9a1826b374ba15bf47)
(pk 9 24 0x1e6bc2a2c03739ada64c73e15637c83374eeca9d1138c55e31ebf4c6b3657951e6eb09199f2710dafef839d4839f4632ba6ed12e54743ce3a4cd6769ec89617d3aa519fdf231385a6cbb2a753ec0b790a3761375aea1a8383de58dbe277a865f71f1dee6a26a9b252ed89dc3a38d16c2e8e090cd662a42d634ae25d3837e995422c6c871faa62e919d526a24f089a9798b41ea79feb492a9da72371395ee116368fcea176f1d783d1d3621b8b9bbc3ae4a38d6f079a98e7ea6d2731924cfc11a50de094bb1c1ee2a39da1916f12a8907bb8954261da1048f89f8de5bc2d3983cfd379f75d4769d32d9da0903d9934ff31c3789c8975c12540692a061a319c46998a49cd5a70e3a20ac6ca4dc85de9f99f9b0229b3163673a9bfc42323fc12556e339a0f27c66ed4343e66d9)))))))))))))
(br 170
(br 137
(pk 0 0 0x0)
(br 147
(pk 9 26 0x36a0c54033ad7b9e75f3856ec2afe8cd6f22aa8a4e1779474a7e3bde74c553b71e1bc304cff7798d44cc53d598644c28463624bf46854c6720751dd773579b29cff48687268653f392719d79992342fb77caecce377d638663c8cca7fa45de8672397f67f7c79478edde8f876f1cc749add0cf214efb19eac06b5432b14aa41ad3e96b38f98e5b8925dc926396e1d628fb328904f1b84207068c48ef20bc799b9561e23e26f5b5e88f7345ef34444baff9945478fc2f4946b3a3b28aac06439390e56cbdf13c663b7199870ddbf0ce1339457a40d685e72873fe91d1fb3acc5a2d55bac0fccca3cf1c8e7aea99f9c18c6670ebeda6e68a7d5829f5ce59c1f678c99e38df68d3943e64390357daa69fa4d068919af51e7cfe1e51a5bcd3185f9f5e8066777877248191add227f33624a8b)
(br 127
(pk 9 28 0x1e73fde912acb4ed5d624cee563af50e8d2e9799f9b9a0da639bb6cf8519fbbd607fbcbc86b5f2058763f38eb5de72a3aea5a655999ef7f0bc87a6c63b6866772b565a2a1f1e98d7a03015d8a55b94fe861e26d5f7a6cfb9b91e6090d19aa1f48afb2a9198e83eb6ac7d95c6ba63d1ee18e6547e68e087973bd3bdfc836319e368db7198e9ce369af7efb099f498aa3f3926a34858e7b6141771ec9c46b566af12d65f9a7bdca3ea95422e51aba3955067f66457ae78aed5bbbd24156a8fcf2b749b94b7cb2d0aa343b30edb580374e7ddebed25123351c8d6b49adc8d854e4985248a8e4adaa65eac0a51732e02c9b38d5cfa36117b96b46b0c92c0de5cc673c9bf6a8732e56c2299691b5639e5153faf40b0eefb14498fffee93ea245e3ec419e7e8bc03469abcfb9c55a6b76b61231db69de94cb1802fd17b0a0af4b47cdc4324f37e6448e2f1a1e7e55132c0cd5c18f3628f8b)
(br 157
(pk 8 36 0x46c1b7c22cf693b56d22633c6971eefcdca7f49b1caa3d1d4f23ad598965057c8e69526b2c5edfbb194c6b50e72a25da1a30d6f2fcde2b568d2a84c7af963a1c3a72dffa2e8defb1db95ab492a8f7357a9dc8975ccaf95ba1d44e67e10ee969547a5d4d08b2da4872213511efe9af390f3c03cfc9fb1863678af9cb49e4d49b4a89dce47a7f3556c262aff857aed591b30aa8cfbdee66f91aea0aa2724e0507966f1552c6cf1a7e44b32bec3a7cce46607737123d7cadc7fccac6312feea00766f29105639d47af983029ff3e27eac3d870e3f51f99585be2a3d3f8d6e52e4e0eb56b15274d88733941f9ab496a1cbf5baecee630983acaf2cf61151e89dab0b7ec31e5d5ce8d218ac9e7fdf04fbc39b17d3946a1ceac2df6acbc38b9cb8f)
(br 176
(pk 2 2 0x436a67)
(br 155
(pk 6 22 0x637d3289d04e6df6ac7e7893ae58a4ecf759995dca1c79c4a0d57e8ab7d8ae33fa0a7332b7c54bcbd17e7c4393baceebb352b98e53d58e2eac4bae777e98d474671a42b743)
(br 107
(br 187
(pk 8 27 0xcb1cc35e8e4975e6c67fe5a45987b9ec40b67064998a1b98e406653ac3766575ee399e15c38f1d717ce33f9059cad152ebacae7fee714c543e556ac3749ad1910693a93eeb48e977db098f4bdba55739ec559f0e2ab2d0c0de2d5b01d74dc54f665bfdf6c97876781797d60b571992eba6ee41e6727b5175b2bc8313941ef778a57cb35b9ad30ca3d8e0b5b762f459ec22877795c9cf905bc9547a5d8713e101e6a7cb0fa3526628301dcec22a571e82cc506e72dbb0b50e9709954ffbdae72b8b3d8ac789d9c8f20eeb728f576ed9ff8a9cca9a4e1a1c266533a45859f33821fed69e31a1ce574b44ee77cb3e4f6143df)
(pk 8 34 0xe616731397e335ca0e6ed5b1c767fed51e8f256274263c926915dbbdab01dcee79639b2d983888b3c6e8f620ae713b0bbdec5ffc98e7b01e0918e77c1bbca0dd09901cff8ffbda7979b38222c57908a0baced9fe03b5683b7d764f77b999d963d237c8c85d0af24246f963bac4ebb0b41a912fded41c566765c18c70a05cb28f762732daccdf205e74341866a3de472c663c1616e332b7d748d68cf231584f8bd678b337101c79bae422627b1d9055cca1bcffc1626e76ad22c23d278bd8f75cf203ae9898939b54e456975d3b666e723574582c9c66f7ca31394b9985b565ae715b1850358b610a46e70cde8ad1ecf3da5d22ce2e858316efaa9ab67a0e1c0a388b1595c7c92559f))
(pk 9 41 0x5e7c3338dc56874193c0bddb0761f9332e1b5b3c07e40d1a72d9c712822a722deaa980e53a3f1c5cc4fdde97167378ccba2d4b476ccb93c733c3b63b63ecf1508a3f2b8b39b1253aa6d4565a3b78e41fbc8d7203bc9ecb145e05971daca3b2d31b3c07735cec28d33ab5aa9fb085eeeb390a917b426f53fdb8d2ecf3036a358d08827c269e831cb3f4994762c4e5b94e01994b58ec2734182c10e5e48339d23a056724ca9b4b58605bca4dcea9a3cc6c2274141aeb1e93c64ef199ca4c5683638b2d1f2a9a447a66d5d1730716686722fae399d8c2c59466e583177d1057380eb7735e476c2274346bd8ed959249b1d0dea6d3bc9ecb405e5aa653b53d96b1dc5de3d2b9c81653bd3b8a89c07cf8cda68f05d8a7b67c5ee515433cba82c18da9c47a1f47e03e93db1d99ccb4c498ef584cf8f1e6c51e61c326705853aaa8e60b1076ecddb31afb0883c4aa3106179a9dcce03f4898e2c7b7220ee23b1e87dab41b587a27ed6a36f5630fc38977249b57fc872ba4159806c2d3badf))))))))
(br 98
(br 210
(pk 9 30 0x16052ffc88eaff2aa3da6da73073795e9adff73479ed843a3d32bbec54082f3c4e57488d61e4a36baaed139a5dbe42d9f7789f1bfa1ac5d7818c9791dd8da4dce53bc5435f6495322c3a637f472aa63775ff07b94283c762a3cffc6c64f96985f2c7ecff01aef0535b4f9ab144f36acb07f72fbbd502dacb0c9a968da4b44b16bc75cf855718e6a38744ed3fa6b2931bf14991a9c8e4d5a675e6c685fbf9c5a6ef679cc890be247d8f415d67c6d755b9dc4e3d877bccf42390ca523ceaca7324ebc0e02b1c055bc59cdf4c466b9409b596e68c49c9586c51e9dc0ac5b97dc767700ce6baf525b7398f52a2cfb08777a827ff7adc44a999b029756f90efb3ecef152d3c9ad16cea2e0b93a09df742aa2cf8a72f5bdf70535358b17f1a1e58ef9a2df37c2d28ff1c50c9be5236950ffcb3690994151fa887c786dcf7caa87681659fc237a45b1131ef918db97f050ca0af7e8f616f8da48b46874267fbe9b4ad78549fe449668b51138b9895579864ee78e6fe309eaf2f74caa1bcff73507362f3d3735a743a83cb38afb3b4678b54c689c83753c9e2b03353ed4844f673057ca3f206bec378663cfe53)
(br 186
(pk 9 28 0x1455ee5178973d7456e3c97e98832af0673de48f8d01c19421bc16267d6504d5e9e05a5f14d32229c0f5a1d2368abcc4f6039cc33967c6636e5fccb3f98d8ca4618d63594c0863fae53fe298ac3e621d5d5794e410b8745e3b39aa94ca3441af813d85176c5de7543254d0545a3ceabada70deb159e731dbbc2e18c15d22e8373be240d9f698b430a8e9bdcf99a4a6f15be8d0f9ed76bc7b532039fccad46fb92d72a0432cb579560aa242c75b92be881f8c7752cf1c6833b60e8b89f0240e58ed97b19022bc7102c74f117cd1a0c9ae9b941f1bcb70e45c81a8b3ed35d7dadbe2b159ed24afb82c882f43f3e32bc2bbd9e2f46be2830f954a62c1c78ef9392995ba0d893bb100ba9d36176d4f117cd8922522550f989ddccbb33e5a4acb7c48187d061bc58be8e1ee72624e6981c1d51cc6ef4d9b)
(br 194
(pk 9 26 0xfaaf548adce811521eaf433d98e595ff23e77d75de173badd5e27316d05a37d447a78d62f1c0a8f550abd5f58e3a970f2d691ae499574e6039d4f66d7ecaeb71d42d5e1f3139852a93d76773fbc8da3eedac53416cf7cbd4fefd9ccffd10057fcaf17698cd670f8b269b5eb36359b451dcc071549e2c53c17cfd3fc92841e750e9f589f406969adfd7482df0b3f8ac3aba277c989dddecf3aade199e9a437b39c79569f80603adc9f8e9b403c15d8ad267f268db7484faca0ebd9dceaf2269ac5c358baf1f194c93f3fda5db1736e66cf2771573b09cdbea913bbcea1ff9b42623ff3f2992a96e7251dac3af57ca0a89ccf71e0cd9b41e3994479fe4262793daeb910a6c7c8f65b19d62d89bcb39b9ddf5e02fbe6cea632bb4a3d9f0245b4d874f2cb07953a614554fd34fe53)
(pk 8 21 0x249fc16e416147b05b9d10c71ff47d1562d85dce790cef410b24fd0babc95cbc8f25416d79cca6458ffee6b7ef679dc556d7caeca2ead467254d24be4641d1c92bf85826f18734fb7f47ea3d11b4d38fff20a5a23db60c8f551f22aa3bfa3fe8a92a9fec547e9129901dccb73c859a763ddf379fb9f8326f89c15b5f22f6ebece637697dc7a13269b4f272a20aa3929eddf5f8d86b16448bd5e4a2a0bdf0a93aa4e6ba8df6d112e4147b53203c78791682a96fadde38d15c73de7795e2fdeb45d9e8d7215fec5bf72dc4b8e80fd8db99f8b13ccf8e77a69a654153a6562cab35875fbfa63fabe43bda864b459cb1c6a549a8d7d820b7ec9c699638309e4eb731c5b11629c8b35a8a7efda0d7655416385e81989ddf2e63163dd9b))))
(br 90
(br 202
(br 158
(pk 9 28 0x7591e77df3dac814ef58db7465fd3b8dcda1e28a682bad7a0f40a5ee7729ccc9c6775a0432cf15350e8da1e7b1eaa9f4bccb35c79f5941d7ddf62354627b2dbf84facb4235059b0563c8f7d4b9689c8ff90b8659fcc8ddce2b51334a1d60b75ab4d062b21729ddf48ebceba50b8ac3a12a0df6de988b5aa0da62a8df0d1a89a5c5e9a846bc1ece75dda41ad6e50ceccb7490d16b39a8530b3c8da642670ebe9ac646993ba1294e38e1a137283cd46e975102cd9a7220b9f61135966b4ea6f41a7807c1a2e374de832965996349369f5ed574af538ab409b5052d4bb3075e324d3696ccb2d5389b6e383fa75c2e944f05270953ca8ad8ed857dd27caa3707142ece910dda8acd8277d9998c08d42b7a1e2a4ae99a507ca20496f4ce915bcd44efba5cc73ff60954f9e6b54816363c46cb07906b56f10694799ed2b3db2e25b13bf601e78942f76f75388b65ea291d324def989e4dc994e14dee83c261498e837cb2dba6f9b3838f7bb0b3d16ccef895506ade5abad6c866fa8315139556bdd7d94e86b3f4a051a8f5f8b)
(br 179
(pk 8 32 0x578f8b5105f595cce0b9b2b7ded213d1a6ca7358e3513baed2f6f6782bfb4521e0381f5e9bba5be4995a8819b2b0af2a2d9efb8dd0865f2fa3bbd6aafb0bb3c327fb9414d9b3c32d5f5f1bdaf95b95f8456572bc9e8d24bb9b07df5de6f127eca1b91956eb6aa0d5bbe32fd0e589c3ad9a356f6af9861ff19f4937965fa056e77164df78d689fe9220458782bfa3226caf94b74227a9c166ff082c4f6466260b86147d7dc8c9e6b05cb85df2a21bf178417de2315c18c90add025bd7994cd290c6acb7d664a2709b4c152e4f6d176d45bebc8db7160be534f39ea773d0cc254d6fa57fc9b433be33a97157595677665a6860b6a6b511382c6c79be770ca4df70982929944efa0cc34d)
(br 126
(pk 2 2 0xb2bd0b)
(br 96
(pk 7 27 0x646eb7a4506ad99c263dc7ad2552b83d45cabb6111a14dbe21d4b8a828332f68b27fd12e789f3e2ac24d8cffd1946ba4db50e80b479f13aed788d0c4f6e11e7c968dde975f29a6d)
(br 101
(pk 5 15 0x5bb2dbed227bd35be829b4ca62ba7b29cbdbb)
(br 152
(pk 6 22 0x1061915b7ebc3e553b935d6d2b781ddf0b77e783a838c83f06d4b74a40abd3c4e65fd1add33fe6f4da67)
(pk 9 32 0xfaaf05ca8ac5929decc8c86a29d8d2bda604ee57bbdf4977c0f3ec4f9f3d81f46cf2b9dcd51a7b0e829cfd789e19ce2a6ba64307dd01f9f409c605c71b569aa456eb89d02538533e9a55bd04a2c64cf6acb269dddebbb70d432675d87b7cca7fa5d024d549dc4e1d29dca7b152ab102c9368972bd26afebe92bca6e76593f1f489de3493e7e3e2a9c665a0ee2691327eaed6d4eb1af48aa06190fe8d4ac87ca1dbfc65cfe4927ee2c1f4a05da4aad469f3cda27268ebc333db41e298a9dd7a550e321aec26838a9ee559187187937b69ddaa4dd01dd2eb86f62bc8d769109b2d24925efae51a89fa455cafa533fc58d4536981366aa4f6cf15855b495f726896f4fb15241c772e922b0b8f187d7ba4d9a7bcb2a9dc544e4d2bdaa9c03dd71638cebdd0df72cd1ee5fe5a48a9fe4d3da115c13cb36b94cb7b1192c37dc4e4db71f60c6b0f0a79e249ee1715b51a5a956b721488dc26e71787c7d9acf66715beb03bd138bad55ccfa4953ee6b0ccb4d24c087dde30bdd7d1a73b8d68db5882f1eed4ce690f7920f14d89a644da134c5ae19f72b211aabda6f41697539ec2b3)))))))
(br 226
(br 121
(pk 8 30 0x1e4f6d259691359d1e42910de46d31d8ce9ed216f2ba7fe3b4195d52e76999c84149a324891eafd152a365a68f0e949a7d433d1ee5f2ab7a26b0313a4275d2ea2275ebad3cae39cf3c9da1d15879918ab30b99427fd339d7665e5da4a3f7c3da9721fae57a2f248c97e2af526c319e049f86b15661739d2d347b50bcf24d15a3c3ae6806c22a7773bee15245cab60ad359ba656f89db49279b7)
(br 115
(pk 7 29 0x2f72359c9de84ceeb419de6d997c9951aae4f1c8b2dcaa49f3a4536a25fb8739f0d741784731e489ca1b68a97219fa5788317365be12a6ebe48cca39fa36c3150cad19df28d138f5a68f488e3430e8bc960424dc873765b6ed55ee51545b25b697c9944e0ba57d4d)
(br 152
(pk 8 31 0x2a4cc96df70cbe8d53c5683139070e7e85f88ac2e27b142daf496a3533fd8e66f169569698a91f6e4b5257db96cadcde159a9bf9fbb60dee51ce062a8d13de88c84bd76c4f16cfaaf17a444e29d126d5a639bdba396757a333959f8cdfa35378ab4da4eda5b1699ccd5c2b2c91fd1ade99a6f5326062d2b099ffa5c5e14b5235bdf712d828bee8a95ce333a0e34f05d69f60e6772322fb0a574de135ec18aaa91d86f1533a4524873c58d708e7d42d72e7152343a0a3b48b9a03bd45e13e775db56786566dc0f766294de83f75828dd06d309f7dc586fc036bd9d68b79d644ecf697ac089ff2168b57a4a44b34cebcc524bf78e4ac2bfd88e6f27ecc09dbc1bd5f294669a6d)
(br 119
(pk 8 28 0xe69f479a9cc80dfa1d45b2a4032b23b234ee4761c6b4ef253785f3f35a342e83269a8f20a86916d20ef43eb9b26b4191b9ceebd2695d2267279ab95851b5e1ec9f95c76cf6715a89dc3cf480efa1ac89e55b6d1b429d605e74d1ae061f725997ae53b655806f3f4ae35b34de1bcbd1313e0c663a7b1ca346a4416d475de414f66a47527de73ae2e5e9a9ec15659c674d07b6acebc38bcb6816f38554792ed995)
(pk 9 39 0x28b9dd65386442f6bb6aa0d7a594af8a04112b671a3eaf8dcab7a6f0cc9056138aaacf3eb2067d97725a830b6b66e7d5724c309897bdaa53867a5b2daf88979c2fbb793586d4a5473a5150c908b9776e253684576f8b3d6e2ace24d2e12196f5b33a457a4227613d8aa06bcaf6a3949350c948f20bc367badf598921cdb2a920675cfd0d2927031ce5f9937e49eb89587485c5a66bc8aace9094e110e853da5267249a7698cb94cc19516990cd3806cf6b488f2248bfe2eb89cce17dd9bf3b6ce84ea72bb3227e7fd24b30b82e13fd17a2629adb8cae79d22333c8cbcb44ea233367e96749bf334a10efb4a5914ce67e99dd219db3264c4a69cedb4c38dac2e8909d3f0bdf52aeda4668accd9e62264c69d4475c875c79cffa661772a96a92e9586344239864a1700c563b6abd4668ca95a835eb0d7a042f598ac893ca88ce34036132adee6e91473d067992d441c923c76d2e7db83ecce8bb09dd6e928f6af8806d334865259e57431384d6999e695164d)))))
(br 238
(pk 0 0 0x0)
(br 194
(br 121
(pk 7 26 0xa2f2f91b452154f3fb43497290a534bef3c37f93fdc91f5247f43e25b97b946dccc5f55e83a798705a1df2f52f7dbd7ecda927fa043af4ec3f6747dadc845ecf13996dcb6712358a17e2481b308f719217434ae490f1c94a043b4d02e7b6752870ffc64de0f0f82a0c213c93dc8287d79aab4d0253)
(br 126
(pk 6 28 0x5229dcd0f41af14aa970a6cef6bd45a6b7229408b07edcab437c71a2724c2a2d8b4aada2a3caecae86d229057abe50255368e90ef60b159239532a2492d213fd020759)
(pk 9 32 0xe72dc5b5f0c790f439551aa2019a5c83daa5505418a603a043e922ac3b3224a721eb10ef2467bfa6513ca873d6cb1c667d321bb9a4ca2b769b2ee1138e77c3b79e2f99957a40d3f3c613f2f7d8b6cb1db8d0bf5c46c999d02a25bd7b599e8b6890ac87833fda7363cc9196ed8fd9683ddb3b61deaa23b7f42d9bc48cf2476de4427ecb66d25c8ed90e79f307cf30c7945b2aa49e334e0d4c89b5eb3cf1b4d62a19f36d3bea7e9253d481f96b5ed138f77ddea573c9c9977a75cac65e9173fc850235adcb7bd41be35e3487e7e5554b03874901f3833bcb60641a7a49545a84e5a766c72cb86549573c9bde3299663ca6da59e5407a5d9e9bcb0f2cd1b0e924d85f8c58cb1600edee5519a43259e0f3b4ff690e8a64592689530705b3b924fc87c3db215e87e6c14fe938a8e7bccbb743d9165c8bc3aef237cadc2ee7155d1ccda1926867fb55cec2374dbe4843e8726fbf2c127ed9624d62c96d6eef7ca6c280fb67c6828ed2d91b25522c070ee19dc16d349c4994a28de79a27a1be59e2b5b9944e42fa3cd94d09ae59e11acc55fe92d3099cbe5a6190f9a01b0995beb2276d)))
(br 190
(br 258
(pk 6 30 0x4d85340aa8bdc7a115bc26cb78adf4a4d3526c569e653eb38aacc86b8a1ae8e21f3f26fbc871ee1a9baf15634f163c873c5cc8aa37f633e6c7caf47b54cdf4229b252928db1)
(br 126
(pk 4 6 0xf9c9a994f649fd59)
(br 56
(pk 8 29 0x1debac26064a2c2e271deae2b192d37d34f172c5b0e43adeba7246047dcda2d8e5bc0c06be8473210e2d549ad55792b314c4b79895da2ab890efbfb2fc2bf7da99bd8cf4af28609bfa87c0c569be1a299c579adcce72d82716cf19b4a659a99ebcbce2d90d110d61a87fdd915e5b36356b4e949accaebe95f96da73c937f733a190c9b4a3c516d89328f89bcaafbadf0e331f38a455e43b52bb544df0eb44bf41596ef3d382c4f0ffb1577d0c86e7889e6b0278ace2d650f)
(pk 8 36 0x1f1e3148bcca1eef19f1621ce4163ecb94ea6f5af7059f39b13c406855160b1faf5d89dde28bc6f29105fde476e09c321c7d8bddf8478c037eb114ec31af17031df369bcffc4e9099c6e0f5daded50d5e6f14e38181736e4ca43938aa150c32cb2d2699ef2d52bdecd32a36b15198183e8866f60fba336230ade878196f36714a2e01f6e7336a2664d81e9b17160466f3cdf77a69071903e183b1715269c8447d87d282d849cca73fd05bc8cd8e2421ce5b48fd551e3109ab66cd82d1251b3b4891d017fd554de6489a2569fbc00d4fadbf69111e7a6f2073c4ae6a67430f0cf535e0654c90d9b65a1bf6f17e40b232ec366cf3629376e1a9495e0f43918b13912a23edf2d32a36ebbc5cf82ac3fd6381a2dd9))))
(br 94
(pk 7 29 0x2b70e019dc3a576ab3d6e7d72192d2b6d50d023ca365977bc7dba5a46265d9b3e865c58472192d65a193508c49c2f5d99d02873bbacb44e86c3be2a8a5368351b693102dde5b11b7c47650d86bc27652dcf2863cb290a51bee5b558f)
(br 242
(pk 0 0 0x0)
(br 214
(pk 8 25 0x198ed99abd184c1419fa5a3b4099433dac56c0c867f62b315455f72061faf33fe92944646a5583698b0e56a07bc554d0221f148bcb1e32c59fb03df03da502c4cf0e5a83d849a6252f90de654099e641630346aa83435b4e2319699949e22d65935a45281578a9299867c50faf633bb6727b71a2a9c853962727ac99daa2a2b1ee5a58aca6a818f0e75322c79278a484d48b75eba4d408a99422aa40938ab1e329344efaebc68b4321175cf62a4def1296f1fbe1e7eb1e5b)
(pk 9 30 0x664b66a878cced9e8d148b38be934326702d7e839105d29a9341bee86403037d6e6ce483fa05cfcb4e6bec546bc513f66cb0ca35e2b882d365329d39fe44b523311bc9f605e6c7ddb807b5e5b54be52272196e32fde28a5997ddf1a59efa8d2539170ccb2d3305dd26a355e76bc577be9e50d799363ea91f67b0a4fcf99bc20799b7c4f3377cdae87c89b5ee489e42c14cd10656e6ff60f433948b3c32f157993c4163543416ba35837cd8aa99b389069365afa1f3cc1937b8bbdea8113e903e3eec5af03b0b8b661900df279da703eb79bf7cd3798e5ce2abf05c16cca43b32ca6182ca9b143cc4eef17adcf2f9c238e640f154df8a33c5a6d7634f982a6b169be3c38d37a678a1495f0d662a4fd344d9b0cbf6a91c6349fef82c7d4f11be135d6a67433ec351c5e46f5526f4c798f3db)))))))))
(br 104
(pk 0 0 0x0)
(br 74
(br 186
(br 137
(pk 0 0 0x0)
(br 152
(pk 9 24 0x6fc3e43d9668d17806d590b4c698d7ab13c9d5b6291fa7589caabc6ffbd056e1d8a5cc638e21152d73b3cee662743c085c17e9a0d0e1965a348417e99885df6a5ce1f2ad2627df250b6c8566656b927ec0c0bab46bec382e4e46967da3dc4e439e6ab33064385ebc0ab3023b675e79caa6c499912b70a4a7fb2c50852e647c5bd6b3c762a1f6ac17bc1dc992614e42e0ce395c264207ea91accad3e2dc79e7daf31254d4d0658a3ef8ca3641739cfc6bb71889c0e58adeaddecf1395c95f1c88299edd5b1b54c5243bc752ef3b852aef8fef4d5d3cb50690d79ab7efda3575e7b80b5e322e44a0c0aafb23e314d3cb56eef59667c487b26fc031eecebd39dddf991abafb784f2f6a96b489fed1f1ab035ccf6dd0d5c38f72bbf7ed5ba8eefa20bc68b7a90dc71a7e5e69b9a344f2d1721bf990df8cef425133148bc7ccb833bc5f6605a8b)
(br 147
(pk 8 28 0x606f2a9d6de295d1b9da59e835fb3397e1f41b2d89138530d1ad36ac877521d09ab193b88ccca04525e837ece2a39235ec77d512fd963889fd6d22763a45027f67be267b2df321c4fc652397ea22737e296aa07563e05d5e1ef53395fe29fe198d906cb636a232da701a76df19f175eb9997267b3258aa7e1d6e1757a472d3ee5476dfccecccf288ce2465e7b49cc699940a1d122c67c34d)
(br 120
(pk 4 11 0x6b966a63a59b0313b4c2ce50e19)
(br 115
(pk 6 22 0x1ab9d4b56812fc56eb5b85d8dbe3438b39088fb05f79dc9a2722475c545e65e7ae99d021bc4e870f09b4dce4d8d7d31)
(br 92
(pk 6 27 0xcd52f54305f49483d7194786a9e21578cd3d721e0669371e31f6a5dd532fe9978e692b32f3c65e90fee303c6f664758787e046787bc8af7175c1edc65f8ddca1c58ccfb1dbd3)
(br 127
(pk 8 28 0x1d6542adfa1adca9c6de2b7cc0f98b956ad89ef513da8df16a5396f65b4c719ce6456eb4305517c77cc55df64590e46f973a1b13f49ac71893bf4b4d44b2150d2272d5f49ac7299820395322dacead8e39c156507ab7e6ce8b2fcc7b76994bdc17d4e24c4f7b96c0358900c0e76d8db99df74814377065ecb289052e6b2f8c16172dfbd4fac8dca829696afe3fbdb1df46aa7d19f7697d412fe1c070ecb216e9a4d9abafac76062b20d5af277119fce6e4734d2ec3662327)
(br 110
(pk 6 16 0x19d58fab46a29793bd9e79352dcb150f3718b4093f0fd58a9e4fe592789dd0ce599f796c66ed93407)
(pk 9 31 0xb30e437f07c65026accdaadcb272eec6c29cffc4ebae7f7b64d9d1963e41ad3fbda72cc2256cd53c4f6fc4fa257162a6837a80e524214c3a1bcb127d3340865893ff7996cbfa2d66677b5ea2c56ad96644ae4f18a69fd534082a43c5b9c6e574094e67589359b5126d4330c3b62ce2e465838e4cb50ff42ef4e6ae38c4acae2c875fa889366d5ea812694e144d03e2b16eb1ee018edead5027f058c9c81a21d986502864d770cc5e33c716d3664eea2b3de3edd03e90870f8ac9e5733b2cb59b4ea564bc5995b81e674469c65b32fd464485f1cf0cf66f68b2e9b8d533514c59c9dd131748bb131644668403dcd921fe965c4bfa2591c6714375bda8df1f14d21175be20b07b90296a1a7887556e39177399f02ef26939f4ce890cd223934f747644976a5ce0190fa6770513bd85d26863d0f81eb45681597c5ce7f14d7158e7b5b8855603b30d43df2e77c4035b9ec9e81cf1ac886b6a5a42b7670d45a33b8d6e89c914d69864a87205f4aeb55924c2966043e0b4093f3df17d66498d3e64d9a05ddd57c80e7720d0b1c43b28c031576e4d0d35203b35b806420358dbbceef2d302ecc8e8912337b0a93c1)))))))))
(br 202
(br 137
(pk 0 0 0x0)
(br 121
(pk 7 19 0x9c1427c88171e6c279369bf40b93cb2ffee63ab9f3d653bdb962f338ab7cae1e43c082da84dfada13bb98e51e8db85f890d458d3a895667db9a59c07368d4295c4e65c09a5dc1eeee0a29add3485980acc85d466cf694bc3)
(br 111
(pk 9 29 0x1470502a7d98746a055316f4a2633a162443dbe0d2cb4ae9d379c4ea57f78ce1e7f90e3ee94dc1e42325783c95990304d2bf11a1483fa710780d0de29234bb7d52e6998647c254267cf057f48139b4d783c2b56c6e46974138a0d41b54bf3987d08f72ce7aa60364483ba26d6ab89454cce70c4d88eca0caf666eeb3589b838731d5c37710650e13d269913a97e16a1cf06429cb968f86e7fa1caed52d28f7422cf38a44265f999ac5edf2de9824b86545aa93e671483af088dd9e870f3ea04679f0f2c0799e6b2ffe1e6ce93c8dab2657219ee278f7f689e859937c088d07dd70215869366287b7c3242b410c9a059c38b2156f098f76faebbcae0fad6241f8d9b19daa6604f2e4c550edccf435f8dfbae01b7d96837db3adad070a99d98445b3654a6f7b8530a51dcc4693b21e9d68ba880d5923398b59fbc29a11686ece66193dc1f76f0507c385ad2734f5f93687910ab4c31ac18ad3a902c3857bdd7593997d7b5)
(pk 8 30 0xbab7b51ac31ea44b3d649ad15e6cef5e4bfdd9e4f5166498b8574d2e56e459e7f88d09965e59fb83e14ee670f2448f9cd31efad22430a018a8ec2e2f4de915e3ebdebcf6d3d61f098bd0ceed605f2658bf1c671a2cae96b4e1fd1a8d5199c143e37694d8c86a86cd369a27865289c0a4233214aea21adee26f3dda88d5c7a2b3bb3156ff69be494464ea20ac76d2a49bef3ab32771af3956272690db495f58fbe11f5908f414ea4adf87))))
(br 157
(pk 8 30 0x1364d9de4a9bccbe9891f355e090ba2b655627253c67323778fb6654923de273a84d37e3619a57789c13441de5eee4a27637cd4f30f4446ea2d2af157d5f64ca6dce0900cc4624ec6cee731f36fadeb769912ccc99cd57adc125a334ddd0a3bc6964fb6ee753d9239e3b048226be7fb69d0bdc12dee3d7db2cd33381df67ecb37c56e33bdfb034f166f26f5f9ea2d4895291571a599b165189975f42fc63c91bd52ead9a9c9889c123551f7cfa14ef69b98f39e07)
(pk 9 31 0x779987b3dab4b9a274081a6bfac5bde554456f56a332f1275e54d2533ba88239969bd4896adf9f1dbade7c71abedf731b4ae68339e07fd162bda45b3d05e2b32d3469ed09fc6578cbec324c0e3c56a5f8dd02cf43334233f32ff0580733730a08c88d3a48838b6537fc60f6a35335f716fecff69a0c191a99a53139239e35e68b52cd8f259044b253974a5a6200ef1c1c03b500fb8c29928c8cc294a6243e714b229db803e96fc3785629e064081a245f7d25a03a8912b219606b708afb172c9652b1be683e614e959b144f19bc7b2ca575d6e449d4e7a639b67c53e85c681c5bede2a34b5a4bf4df9e137a5667c4a443c0c32cfbec078bc697d88fc60cd63bc66fd81a09fe8d5b98a6f2c5fbbac469fe53831889814f46aae4ae6cde58b15f7317f25cb7c1c561fe07292bded5f6bcc530afee03b31997878d904e57a47315e2401da61ed26a9bc4e3edf1b7e7ef1b053af3b89d96a26216dfb73ef34c0de28af3cd31a5d7b24c6e5905c334e44bacd67b366b3cc7ce7b3af8a8e6fc063fdbb120bc6c00ec9382fbc162ed2339bda67705ef9be84171a94eb3aceb6a27b1b259821593b7ca215be31627ef7edcd9b7209))))
(br 120
(pk 7 26 0x1e48cce05ba4d6f8ba89540a56038a81f37b9c72fed3212344bd734a883cf150a4598cc954f7a0c997ca3726b3f5600e9708e58d513afa54fbbc145e7fc584a429177de8968b1b1e522cf1392a88d3adc8599caff996c4cd1c16a395672ef5b9fcd7cd1a6563c79213fa18aa24126d)
(br 194
(br 111
(pk 9 32 0x497f4bb563957b9dab3ff2b7a95e76131cab9a77a1d6a8fdb99b3fcbd8d0e4b6bc5c571542dd2f44e95c26970f168ce6e0caf05cfeb604fa4dad16de8f8850614c7e1c13ee61756d8e928d410a01b55845e1d517aa5d5e399b3fd0e27c1b564dab97b77482e399b4187d24fea3ef9247fd3cd10e2b172a7aa1c579e3f305e36a484cf3af419fe5a41dfccf3b790d638e7a5d6e8fc8c2e869cdc83cb502399fcec7379210f8ab7e18a3906560f3cfec85520ae6ef4c4a067691220e6efb1fb93159e301fbbc81a05ab66224835ec0c690696c81711445e3f0eb8147e8b640c895eaf377aa51a6715b8d5edf9b38996c7d0c824dc1b4add52c73932db12c3f20e3f5e6df5392669710de131bc45e1d26d4e874b97b02a21da1d78e70321ef80657a24ef423894c971feb886cc85448781e795e9b7d17a340fcf2de2ebaa49befd30cdacf22b1f34db7c859f244dfd73bd6e2f3b60cefd36faa5cce70efebb334e40db9c9e50e4b6869729c859e397320e496e794db3ab150e3e4357a068fdbe76853d300e7e359083e875e0bcda4fc6497d28bc8cd6f908847f9b9609)
(pk 8 38 0x7a0a6d8ecebae8fc554710ecb672607954cea387c0bb321b6c99d7450e9b04a310d99b429d60706d33b2d024d53e01adc859e09151787de495d2cd3b426d59feaf75df267f43b4915bdaf56acb5f55e01a5e1b559775477584d7a4d694d8250e1f21512aadd9fce43e68fcd5ecc3386eb04b2d459fce5551dcc2372677d41398e797760fed5a5c1ed2cf1775c349a6d8e875d8e9967f67a1d0c848f090d5e72bd3ca341287414de986d3bc5e1a35877c8d51617d27))
(br 34
(pk 8 30 0x9e8ec73b427af0a58fdebb7d549e41200fe8ebb139ae88bacb01f8dd4f8e32a8ba4481909718d75e49f382e0955a8be46b36392739feb33085ccc29ab0a52c78b8c1f766b58574d40315e95121d0640aab51db7ba459e876643e598de3bef3663a53b45c177919bf844fd1592c78798f5399f0c398f4b663b3d9c121acdb0fea444a3d0305cd59fd0c2ed647e7abcf2092274c1f34dabd0ec2d587e55806449da4a40cce4b6a947824a87fd374452d5a0d993bc77ae2ca38d71e7962481878e8f369f88d9825d71f)
(br 226
(pk 8 34 0xef19916eadde43b39ec55f5ce861f3714086f2686645bc60b99d6b3da8fe6028bc14fc730eef6a7fd25d1a95432075e1ba30adbb3698f1b9d06fdbea1c6b07233d8ad8ed5903468a9d70efba7bd5aa4214ad409d70635c2cf26bf62e199b10c9fe91769bebb41e59a19da2d36a93e6bdcc694fd9e710521206b73c6cd84a713b4df5ab4da34fb02f367b358749a0b72195d9fc4e86058a99c9a7f667689d74efa3d4a779ceb70abb611381cd306a2fd68705e2eaf1c968bef7dd1b364d3034a7f23708d40e697695e4e837ddf21d362bc5cf2118bcdaabebbd12059aa1807a5be0b35c0c4d1d2e9c896364a8d1573e8e017e80ef91d9e5543a874321c667e9cc2e86b45e5243ead026b1e09)
(br 18
(pk 8 33 0x10f1ff4b8c1e9135206e71e31701c0b8f01f3c3516cf489e4a95ef628e2d22f14d67f498645246cca51063e881edbc781adc3f6c4eac5a88fb4fd378160a4286eafbd995d9226f76a73beae0a3d09b9cf6a24abb639348438a5d3a1a46379f18c8ba0d4186a9fb32722e91da71e3ba40c83f914cba079b15ef8c32872351cda79b551513bbdf481b1b44843be358b22454f646af5d99940d3f4d8f8160ba2038ba7e862714ae94cb327f63605fa2feb82467a070325433c825a481c4a1cab57865eac58f6db4e0a0957a099f36678de2e272a4fb664bf28f74f61f3b4b703bec68e4324d353cbc565bbdce03abca6552c4b1b13c522094dbe4ed73)
(pk 9 38 0x14763a1e3516c9b147560a2f3957934ce7113a18261ada729c668b984fb181cddd26c6486a35e62461c174d7795640d79864a8efdf7b3f90d0c954ed19a7f5e6715d9fbe4090b8f1d60a5575eeb73c8e3515d16ef4129d02093db53aee58e7f0aa30a66df20baf05e59ed20d26c9f818b1f6e709aec1279303cb43486b9339819b8d7489b86cfc4a86f660639666b9e67826f319c9cfe32c858e9e7915a1b3ccebccfed23fb90503b6a52eb9eca763bda7f679e50d5e6420b735b0489fbc6a34e7a1a37660a7fba2e434291b955de724781a7e272067f699a6af7b769de66070076a9a118bbbc647133f030c906b03af04a24cf154104c7865d1b6ac58a93432559533626f57227f0f9e9a7e1a6d4e4ab25b233db9d8e38c9a42199bef0ef171acda87e556182f9ccbe8e63f7c3561b8f569117d322c8352be874836ec32039366d0ce205905af331e4daa8d59999c3f45b26e34410bcfdf05bf3339342e73b5ba1f344d1cf6cbf0a63347cdde14dde7167066068f00982c7338663c2c8193546d3f0a7162726b69dab7d638ac69eda1c3db4651c4f19b0f6eece7eb947663e28e818f73)))))))))))))
(br 151
(br 146
(br 161
(br 173
(pk 8 24 0xb146d29dc6e2532d1df5975e8dbadffcab6756eeb9dc32a57ff3bd11ecdc160fceb18d4e1e759ee1bf5fd2662a0f97e085f309d8f44eefbae3dc9ace9ec4ac2a715053307b4a097863aaf144e82b48dd641e66070ef07e371d39566fcb42380691c9aceb9df15961153369f5194544bbf2418c052b2cebdeece806772282395116495c9e2ba8ef8cc2b9c81be28c2dc03b3a531ab6319b9ed530ecae2b1bb544af60df5b10fc7b9957d277c2bbd8e83c4eacb9cb4ab7c505b41b)
(br 180
(br 162
(pk 8 28 0xcf8b4e7e67b99995fb111a9d0ec285a734d787704b344622e28a6ac34bf14876451a9d7e6d6227cc5746170ee5cbb5f803741db3c10056687645af2ec1b1bfb45fa10223b04fb8809db1bc42e42266a9e8c4ac08c1c263b4b9321db08b3de6315d32e92c53b77a2e80836bb6246bbb682112930a0e0d82b7b8ddf6c3b712cd11b410372eaf41a389bc4d557132592b044cba4113dda71bc5e9c41b0ebaddb3ed8ec05b4e1d9326de2ae478899a05f767684dd6f567d475793240c45ba17116f41bd7e7e65206827c1be0e1e11e02370a409ffdea8dc1b33937db28bedde6420377b67b81b76cbdb3b0dc77ed5e8de0dfb8d23b9a9e01a5fad)
(pk 8 23 0xdc9e132b948aa0874569712a0af7540d9325dd226fdf413b92baeb297a23b98aedfb00f07052bb30ec83aa7b1e95d07e62bab2038375e059452e9506bccc5cd09b3a3047d4bf1762fd1a5153284bab068f315ea08ccbb15ebc584fb1b479974b326d39fb838d41c33d37483c0d79a2820623bb5d4a9bcc6c48e332a09aad68f315106d9fe31ab764999c597e0dabdf1aea5c16948c56de695a05813176f932dff1bf653828744debeca0d88d28ce8b61af2bc0e499520ebab4468d3282cbc53045bd7d07efd8a9184d9909f14a34e2838288db69c079726f6a84fb48dc268203b30f))
(br 187
(pk 8 28 0x2262527b3193c6e8f4de97236d515d15d62b951e904ec3b1b779876b2752bc9a6f4ba0c521318b32f8f41e0b7636c14ac2b114efda3190d6ddbc372eca7b7af314bed994ae9338979a284c7a57858d0a987af5ed08a6f158ec8db9a2ad5468f46e57cb015cd0f15914ae3b5d9b51ab2077a89e315f3b9c47af565c91991a1e0a9217d2e37593b75ccd2486b2a4f85db6a261cb15bd568ca3287915286e0f0b53ecb1e9dcc203a55796f5a457add06bbdb1d3bd54495b691d74eabf)
(br 201
(pk 9 29 0x2f3da67bb37e91c263b491c64a48ecedee33eaade7db0f4a4185dd9ec0f1304c2f2cae2bfc519763a4f06701cbf099793eef7c05ece91c950629dd98d37a5d9666020f3d9ab5ebe14ef6b70051526a7dea92af6d37c9e0397e53b2c8a7abdc782795f7c2eece25d85aa5f129d9c2b5f88e5c1ecb47a8b29b6af4def8dbdd07e764f479beda5391875441e972fc510141a5d1e8a00b7c8f2cf613825d95c76a7dd7674ccca933d02ebd1e1433efbb99d124060bffa881f5eb4ce849efa0ceece6fa7bae5a0f1b68cdf098ac523d2d07a54bdd8280344df018588d7ef57533a0016d25099da5cb76575232fc5256c945c29831147767df11b3bb2ec1e5733bd48c58265ecb2a4984f84c5bc05297ccd5e25a25bdbef607c1209e88fd42caf9491bb8f6dbd378f4bf14a0998440f13f2e25cb23d79a295e1433775d92a3c2edf6582a09d9abeaf5b741b)
(pk 9 25 0xadb614c83457c6baad84f898dbeb1b7531b6bf1b46b8db0109ddbacb35f1a3ede1189a5e08c4a43e579978ddb6d055375a79084f7adbc2675d6c90a614c1c3c6796255bbd4eeb7bad24bab40f97212ed2e928a2eade0f0b8ecab597c4744bb1e5e67370998a9868aecee2c5db697ccd3c8f5d8256c8a3b09e5d906c827a14ecd94515cadb8d6e09c8edb54cbf179dd5eb71887e654a04d3d047b874a97a4a5f06cc4ec475e970f7aabcc9d0557e6fa52fa14def8c1331f51b76f1884c9e97210ad4e294def8c1d572eedef557b684f215e6165f14805aaf56dacade0dc915ccd64b226bdcb1e826669714826ea31f5178db6e36c58274f8963c1b7744ca751159b51e836457af05a0af853f1a6f25cdb2fdbc29b0347adea232d6d3780d2f8adf1de8b2944fd1b332a08a78f7db7b1ed77246f9955ebe8f15fbe7fe13e3b2baed29d4f41b6711)))))
(br 163
(br 135
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 179
(pk 5 18 0x79bbac9907b95b6af6173baed2657b43a6b2b8ab7d9e92b7)
(br 121
(pk 8 27 0x1caf8d2ecf1b77a0763c5c62c92165f9e7533a0eafad92fed499ec410bad96f8f0633b9e17cb9edae7b5561ee9a4946728e3067525e3d5ef6b7bea8791ebf05b543a924d130ce6e76c21b84402a2dfcf4791b3abd4bf14b3ccb8d84db57a4d8eeba0cce653d03daaae47a5d25143ae799ff5268375ccc262a2b269195c8a47cb9efac354bf37162ad21ba2aa6c3748f3323c3d063b57bac7d6b925f1eb4b085)
(pk 8 35 0x2e8457af6beefb655801674ba4f845bdeebeeb7228b2ad062a8dce8d35ccacf330a867b2236757386e660fcf2fcdb2ce10dd9e2c36d4707e1136381e9bc52830981f848a6704c44bf970dc222f76f73d4763713a675919aad8f0d19868a50db4b5b3dacef88964f89d158db3b72af4bf54c4b06c71ee8c470ccfe741cd70addfa0b57d3e28abd7a83893ba1efbadc5a7ee6a34d77cbe918ab3cbace08230885df21bd37af5259d2fc02defaa374acf32a8bd894479fbe00f376d8b5f20b588d5c3a07efda8d37ea8e34687b122f53ee722bee6b0b6f9b62b2b84d0683b3a1172abfacb2378f33cf4d50166e8f3abebc5baa9bee8a3dc9249eb095d0c1e19d07bac0d8ee6b9d1ea995c86ea656115a35f7959d3eb58530aee9)))))
(br 162
(br 121
(pk 9 25 0x9cbaf6e9f43d238563c264fef63bea977fb1b5ff81f24fb83fd45fc34130dfbfc97d21e9323ccbf43392dadf231b4adea6e2e87b59dce253b55cd47c1d6e1d7aaec83cba48af9447846cdc0454d75e65fb7c0ff554c8ad22c2e80be853a9879ffb79a4bb074f76568a227d5d5ba0e13eeb7a84cba6fd6f132236b754c3cd71b914281c7755ef688db71a5c3c5622e935c06af4bf5e611397d47c6d6aab8057f17afff748febe83454e0f798f737e57496fadc668bf2b1487cff1ba5cf42b49071803bfaac7368aded3b8da7b74baa70dacfae571aad67b2b9ae2b49ad8f6575e8a6bcc27d14e5c21b95c1e5411b3d479948fe52bb1ded1f0f657f6c168c3d970012b6fc2d87eb396f7aa69a454da3d41cba169282f68ab1d23b0dd811f68a61613e51d4cf2663b08e9071b453611eaa6267da00c900525a9d6d3b9a009487811bf6af317b1c7b91b71c1c7ce6849fd09ffd9d40507e56f48563e14111be224d4b9db76f608d9364c8d5c1595c743e45497b523a0e4d1eee87bd5eb0a61e462bf28d67d1d5ddbcd5166a8adf59c2b5d498500183e97347a13e2b2ea74f)
(br 129
(br 119
(pk 8 24 0xf4daa923052d1d8a7f8b1d989fb32dd50a74f2283fac75ce8f38b5a72377199d2770f9699d893ab3a76c8a8fdcd51f9c93e7839bf624d71f69f9da4a92450799dcd1b9ec3ec68f3585e11c0231d13dbacc7771ed145f3db7bbd4d77f14eeb3b8fef817b5917542d24a7ea92613ece08ff133a6bdcfbd69cd5478456f558083397b59177cc53ff992db1e88d202ccf899c14938f93e2f9c6538b0452f19d6b0114c58c66b6fd447a83aa5ce4a753b9ef08ce751f66b9fc6b8ee6d0bd38a0f2ae3cbe610083cce9375cdac60b9dd982fd6614bf395)
(pk 9 33 0x66e69b45518ed8e40d4494b79fee7973eeae0a749eb7358ee747ca639b84f9ac9a5a63e954db57a5fade3708bdad52149f0fbee66ebb0a7e2b1795cfe6aa5269edcf2615dffd4515a1f6b9ce0ba551c6e6515a4d4427cd65ace3d04f7b34d6efe560117f2b251bbd87c5de9c6d3719eade7fbd5ca9a279789e764787d688d9c51e89ddd692dbc71cd32d27a3dd6f4e0e8b9195168a99c4e84495ce3d278bdaf7c27a30f39453a3492355693c8d2398cddf113d14d322227ab89e1e03fb002d76743a5472a4b59fe455135cfb248aa4c93376615e700a5a7f914edc49fa44bad079346aa6a7b7dce49c75f0164afc27e12697e9713d69144c8f846c9c70d6b64c91ca93e3c47854b984a99d4c58edb9ae5515bc4e8adeacc8dc2e017591e1729c0215c32661d524c0304cc499ae3c95ce4f29f7cc25e0aa5eb895f70bb95189ee5199ba4dea9a25d3cc2fe0f3d75))
(br 135
(pk 0 0 0x0)
(br 181
(pk 3 3 0x2fd64be8f)
(br 187
(pk 6 34 0x43199bddfcb4552ef56616fa7771df54d73a85d6f4ae76749e3dc31ec1e97823ae112b19063c3b878f5eabeda1ae94ec2a2636fd0fdd0575874ae051665)
(br 177
(pk 8 30 0x1050f956f75d5e637a8160ea2ce9b8dddd774d7015f4a63c72dd03f29c3fd0773609dd535b99544d76b02967baf620f04aa47166e130fb4753fb949e3bc7a5c9a91c26b7b091995b4ba24a3dea5283446d23f295cebb79ae0357a1bc533aff64f6117b801611524dd51e777abac6716e6dd12f752586a65789914d5349479dfda655f026af5ed9b57895c27dcd1326b9fed52688da472bc8fda72a7c343320998866f1ed555907fb64605eb7a8028f7589df69859ee80a022a2c0bbad732c9f1e866330a77ba7126968f446d1a0357a8f1f)
(br 120
(pk 7 20 0x28b1c1e9ce15b4d64d11c30990cdc86938209fe52cad11f586e2cb237675ce2984c9e16eb414372cbdd028160fd005043ab76123df2de375e65a0b04a296da65ea93eeb9185e239cf84c3ed2506f65b4825437ce88a6d773da7a4167740bd9252299526b79aa8d7a03437b126b8be5615fd611dbe51167)
(pk 9 37 0x1db38ba8e182e0b8456d6f75bcfe8d0cab09dd08cf6da7f0b2a0550cbf1bfb51adf2e2eb1cf67746975eb4ebc1aa8c4cd6f55bb1d23b3a5cbd2845253f7ec55075499b955b5b8ac2e97673f9ac9aafce803595a06e226751a4f9563dcb2ee274bf11b7dbbaaf09f5b934d6d36ab96890c66da6b1d96fd11802bace97a17eaa4a5dfb5bd2aa59c16d6fa7bc20b1c52b9a1141c7c6a9ec56ce7f8f73f93433a30b2afdaa92fcd65ac2231f05f2f39ae07b4ace4919f56c9fc16543e3ddca2b7ff4ba3309d82dad3c36a8a527ab83fb34346e29b9a4d6749e970fd93d25d941fdf05427742c3ece8f66ea2fa655f2ea18aff5f2b732c78740f319a3c46cca7fd7ac767229fd238f5acffd6f3fdbe5ed8b19d695b93ea27b16bb82d5b11058bf540135ccd071e8aaf4eda3c7c9a07dde5cdfb72ea30ec119c7710689b5aab45c663b68ab4f932c899db16c78da2386e67f55339564eee6b9c6d8f2fcb4163efa6315b5423aded654d2e099e9dc6704c6fb6e6bd92616c72ad05f6d44f6a99ddce8c3ddea9749f07d688d9df0836d95135c1f777d7ec2f9382a9905edcec21731afdd11ab994295e63ad32b3a91cae823deb))))))))
(br 157
(br 173
(pk 7 28 0x5b979e32e33d85d53b7887e86e6a6f1ee436510d29defb94d7041a43f4bbe657ff35b4bc56745777434bc7828571d3978a5d7ea993c762a5bf09ae20e94ce9732a9d9d053bbd50dd44f822f878c47b8dcab3297ea2974307c92483d980b95517d3ba505461533d97c47523e7)
(br 194
(pk 8 23 0x5da7cdcbb8e8d158a52e4d2efdcbb66478dca9ed84bab787876cae723d844cf141e8d6a84506adea20592296ffd00aceeb7ebc3b09b9d068c370a0f26bda7fb035bda58193d24bc01b79fd799dda6098c35b3269dded593fdeeb67b1ae3c9f97a2db1dce173b633f50f331af8fdc9a9965ea592a522b6151dd329ea77df618616c94347beb9d53b70e822fb8a4b44656d569079fd5357)
(br 169
(pk 8 28 0x7b92e214844bec0d0d1d84a7691eea4a5fe36a998aff60981a7fef5f6828557406dd9ea1e5749f41a830be4a5ac73aa5caa88beba2f0bdc2ec76fc17d2302fc480b031d5aea383bbb9217c7fecfbaec8f93060a844036fc1a62169cff0d46bc5b78d759045be96bc4a219d9ff38bd456174ba8fb43b869ffa0e0a8357999a0d27cae7cc8f3f764c4f68a4799a7b43db2ed55f0ec0db7af3468f99982615071ea0fde2a183db4e76c072df0657148770d1bc153ff6f19aa941c7a57339bc2a7aa4c034fc26f89acd71541914cc1e9a861156f010798fe9ec492f3bc7892160ac8bf5e4a0ccea5398bda8ffdbae762adf3b8df0cc05888dbc575ff66aa5bb078f4d51dc34b78ba6f26fbcc7eeecac4b0c5dc9290ed7c86bb0799bea6dd37)
(pk 8 27 0xa82b26dda0e4ac2fa3da308ded1589d925e3c312b0af50c59d797665d215868a25f8cdf3d2be6f2bede57078cc1dbeb30ac2df7b5e2bd48c5497631997af34def52692965d40abe773724f5c662e3e3371e89d7ac1c5fb791fb8cb7e10dc6f0bd140f1bb7ba0fdea56dec6a74f7d27a82f5b02979297d27cec2a8e19a49e2b777437592691a083c9e8407c17aab6654b93d76d2b43589d48e3b5bab67fe2ff4abe1bd415beb795d7662117f))))
(br 147
(pk 0 0 0x0)
(br 187
(pk 4 10 0x3d6ec3b1f63a28a994be920f7d)
(br 103
(pk 4 8 0x1887859159e571db7c1b)
(pk 9 35 0x416a9c4deebd4bf5e968cd79c35d8749344ae151a425f19bfa1a231f479d5bec262f1411b939e3d7b5ca290789373d78c47a2b6a9caea7ffa22377047eb8023d7a7928f0ec5dd017dd0bd9665397404c51e756742d06ecca28dd3284d1e7531c70adb3ba13ea21e497dc635e93667de3cc6757a77c4238798cddc2c161e1e9587dce3beadd5ba8aed9d32b5a3472a4ab6b259babf841bb56e9081f05684100af4ab62ceb1d26b7667573a183e630bc83e549f5ed99e61e4fbb7b5050c1db1af228beee2dec54e46f5c515f6741e86bd22b37390c3e522c4f00a1b1cee3d4146b2800afaecd7aaebb1dce83f1e9dc44bb17cee2dcea7d0d26c72ed7d94d3ff8be8f7668acb5ac520f0f30fbd3b55f6cea63211d70893845994ab63add9d11efba48f48a2b374983dd23b5f3319b8f50d14a0ea90fb5404922ce50f41fb08beeac4b7a69255e8caf2fab80fca7fa25b065fd9bb9523af33392464b4e23a0e3d2e35eb09d4ee57159275427d07eeb94e1f3ee9b9e1f4a7e08d71ee729cba749f23ba72a4d967437770f84b626fa1e6ceea974f45615f6cab19b167add84ca577b06c0bcdcc477ba4f35c050df59e7bdf67))))))))
(br 162
(br 82
(br 126
(br 111
(pk 9 29 0x3564ccedd7a976ceb8a5f19776574307a4979ccc7422ecddab4883766a41937595cab7aa4e28325b238d6a7dde2d2cb0bf3b1a01fcb75ea8d2b879b49ab915bbab8a11d1a91c977239d516b99ab3a2dd2142f08e42c7339c831429ffcd07fe55d3e75fadd0f32bb2cc76b07da5db699a73a056a434455950cf2e427f852d497d273154b2e99c26570fbd4ab079a90698aeb5c56a90c38cefb95d960a4b6538aa0a1c1ece9cdb9a4ce5f75b327317b1cb4ae0a11c55dc5da172bacd5c729d0e72559df7c2d0bf40cd92f5bb6f9cca74397726860f2f9d4eefa3a51146ee94a0d8732e673532cff2fc96f696fea538bc3e2a2fe1c1f9334b54303f0dcab5b0dccb977d353dc0f0a01fae9bf771ac8e4bbd5aab70ca1c9e1f21c3d23aecce2a56daaac1f01fabb1)
(br 115
(pk 7 22 0x6adda4720b96e31d95c9e1bc7a1feb5097576320de86b3976423e1485da944d5b429411316a09caf8261ee3ae9fe5f1bf73625d8dad4a96e517251bb1da0875cac77b041dda52df8dbca7267434903dfe2ffc9267f9d85fa64969c5b24f1c5a85dc4b2587)
(pk 9 38 0xb2eb468e9cffe4bb349ee43a57430fb1d6e1f65c3acea470dcf77ff247757669f4a5aaff159bf2367356dea976925874f6d3a8b686f99207a1ab644bad74171c72fd932b8dfa781e3ec425d8aefd6728bb807e7f9eeecc728a5a12ee3f144dddb3e814fed77e8bca75b9dcf615077a8967657028786f3aa1a1a425faedb407b110b9950a38e6b735d2ba4736a1ad1764ce6260992e62a2c3f736a395da50f6e625eb090e50abaf694ff41e1f7596bff9a929dc12ad84e1c5a2e5d5f06cad85286b1c27da476870cefad3253c4e85758674b6a33e58cfaa1cb38c90e190772724dac70e9eceeb733898732ebe43ab9fe422bb718f8e439b2a3c90f10e2a3d2175a5d3d7e1bb7bad24d8efa5f8a8f71d9686e770f33b4c84af0c2fb55beb94db261ab1c2ab62f922ac397e72a9c6fd7c63afcb855b1c3dfe36b1cb3523be507e752ee64f65749c32dcff03f6236a48bdaa0f3387c31e4d6a49dcab5bbae88a908e64fbee41c3f2e4b607da5aa9d9649fa7bb31dd9a2deb4372989ccd3338a9087e2d8d6e539bb4fff0e1dbb84c1)))
(br 176
(br 187
(pk 8 30 0xc575f47a714b43838d65e0f1dabe573d8d78e5d6a311d19b7e3131bb8fda595d53728bc1e8677c200ccd84d426fa5433ba836449b32e9501f994e9c6509a4dea86b20a773fc5372afb35c6d1d7502a0acf91b2ec1d2cff37e0f69d3d8e9caeed85fb3870bc6ebeb4d65a74be653982a08bfaca7d74ff179ae5f6119c1ebc620bdac135c6254ca77163aa1abbcd12c9762562be8b0a50d6da6a4ab41b)
(br 194
(pk 8 22 0x4931ba4265224b3463521daa5ae4356e6506cc6166b9786f05e1f86bfef4c2e2b6093923657b8a84c84222b4f0ee8d84f5da395ee5dfcc739f9f9d1b5f1f99cdd0c6e91b5b845fe27e9e5e229be4ee3b0779fdd2bdd6e2a33504b359836165fb206f9a73446ff368e9d2390857d45683836572f9defb02ba8ba7088e4b50c1b3334d529e1dafa5ee17891bba0d7a3a47236838ec8ce412924e94711007e5ad75daffd9fb751c55eeb353)
(br 110
(pk 6 20 0x31c93431ccb87ad77da1a963b45b7dae0b36b50d57d27d45ddd654cff54b33eb54ee665e090599bad68dfaa478d9a3127db43a469277049d82cbe669e25896d7a38bf11)
(br 98
(pk 5 19 0x197eb1c2e42c2df2b9ad9d5d3dad4b42c434b8254eeaf06d47)
(br 103
(pk 8 23 0x2497d9d17bd4f643776f8acb4aec24b2521929752c4bdf236d03c5895082c244604b9a97be65fb5bc0dfa9658cfde2574b30e1ffcdfcccc09b515aeb0918eada7f824e23aa1264622b5f02ceb260d8243c31b683df98a48648884dd65fbed8ad24c6ba772a6cd8b7cb462f617a329f5d4b16efab78f5be4b6d3a9ed28ca2b2d1d978bedbee4686e6c8e3fc2665c249ae969770af8362b727d2e75a31643ed)
(pk 9 36 0x9e132f11e831cfd9d3bade4ca499d177413a98ecae42435b44f0906ca9bad90dfdd56daa094bdc33ba757a9095cac520d85966ae9c54cbb2546d0d4fd5ee41e0d858ec85c43a977ad53b2fb67fca73aebd248388d84dc47613e0db51caf966dc4498ff6232a6cc3ad3355ba7ebf0e53cf50b3d95e8cb43ceeadc7db324765d0b772f92509d6af5d0b6a0dfb43ae89589d0993c76572d43636f53acb365ca253b253adc7fbd45953170c9aa31e8da3dbea539b51b3afa28e23443cee90884241192fd97e9411b33a164296c83cedb4e926da1d14aa5fb2fcbe6b7d05048f41b31c2224a7d9874ae4bdd29dd6e9635853b3365bf12dc3adcb324a7facb289332ea4b49bf65fc105d942677c2265ee5fc482386d905bfc7a317696a1a4c05beea99ff14fdaf563a4d0cae8c7a5a426d4a0b0961f984c6a5246a11197ec3fecaf9941b6f97fcd))))))
(br 96
(br 119
(br 59
(pk 8 30 0x25414b473a1110fc9ad217638f7728a4098acdcade53e1e6b1570c97148ed0e4d0cb0fca74909f5c57a8a28c262ade861f18a3aa7be80ca327b3ae4d7ac5588e2aca8ee3397690787cce6a4f6744fa2c4098a1184c53b547065d6c411a7dca09061ca376f7c43bc1cf31d8e53c4a6711c92539563b6b164949928ffa27a076238bc210c0f6b66ff49ade517512e64526727b68168c718ab3a51eb630e5cdfcc5f36361751c56e515613b44cb0fd99187f2f534fd7c5c633451d84f99c3e4f078e33b9ea77569df11d99d04a71c65e336b7d171a1a0f2787c7194fe714167289b2d8afb5bc4ba37aabc1e6b18fdeb0b8e8dba88c2c473ef3411f0876da1daf85)
(pk 9 43 0x8fc5bf32d00ca77a77354724d56ffe4f46f38a5327e7d6861f3f30f8782c17f99ad0d882c95fe674724b8d8b8468fc8a2f4e8ab17bd394effeeb11cc6cdd3a36a75a89885029c612b9cf8c59da91888f3af4ea91c62355b9a01be316c7fd250e08ff339287dcdc722dba8e697a7e728baf904b8c949f8993592d6c52e682c387f9d7441e8cea7135734c4d611c14bf07118bc2f67078e52a19f1838067f9ac5c5462f9329d0e626378ecc7531b667a19d105313a97db4235c69305351eb9acf9b5dcc6fa114dc17c91fe971fe528c4b8e254bd31419839d56f2785dc8e61a1c378879689e0f159dc950c765a41e1e1a279e92625d2bffa18472683d9a1d8ea62b32633127ade296d3317e8ee86078b827d32cfaf7f5163e354c459563382a249bb92e7a0bfa4982324260f57bd50e3deb24deaea144327cb8f4762b36829dcb57c628ee6b665cd20afbac94a85bd1bbc4a733a63723b2ac588da8f47685430476b19c1e296761d040f51da4950e55a8be8f4629888db45abe771a951c631d4e1))
(br 135
(pk 0 0 0x0)
(br 132
(pk 5 16 0x625e356a274ce522ae69dd8e2af55845855fe2b72a7e5a3b)
(pk 9 36 0xe596670b85249dc575b5519cb0be688be62a38cd6d4b4231194b59713f67bed0c877fc6aeb7b57d8750d263213eb720ed5159694e1936fd2b76f728438790f2e93e6b3568be2c72d16839b4622607f58c5c97b6976ac249956153c10d4f35932c596a2ccb1c5f345b0bb94b432ea56c190653d8b96a6050bc587585f609ea69059aa30a64c890e927d6e50a71daab715beb0b13d5e361fa3f25e7f24a9b2c2cec844a7db08adc21b929928c5611b92bb085d6e0f1b8a43b0ad2b79ac71b514f884645d4c4ada51eb0bc293546b741cda2b6162394d118768fc8cbe0b1c17f6bc4f10d2e9e2c03638756e0b2a4b879ddea0b65c9613e4eca2daf8a0816c5a95ba93d4290f34165a3b04416b8a93434a724e884456cbf684ed7bac9769d41c7ccb34ef530de334fbf6dea431904749be8acdaf50c8fa43f0e2b3a1378a39a2f57db13a942b93e1bc392515a53e14ae510f25cec84972a38d19cd23c7123a9f674dacb26455eaa2cc95cb437aa6ea151724e972bfca9a5cc713513190a7e924d61759e96f1adf12f7c8a81f2d1617b39fe2b2129c2ec727a4df2950d6e21fa823d09))))
(br 76
(br 216
(pk 8 30 0x1bf26b5d8e652b65edf2298f2f71d8e34682efb3d8172ed57a953a83a34541e3bd23db1ddc3a2bea7acda0906c425b762296afc0f2d5f17e2206d8c6d4499f157e6bb3192f3f35c5e20e57128d0dce31884689bf5254b98546e6d1c6827b41d45eaaf39bb4df7706cd232b9a5b53122f1bba82c12d26536aed5232b7dd4f61da5a50accb7d2a60a65fd9083d3f6f875d7245e5a2dbb22497224bc57d9fec4da0926914ea63e5)
(pk 9 33 0x278523d279d41227a699a21f6b48562227dbc3b5aeb41bd531e9d99314299269e3b33413ca9f8438365c765a161d75824ba73abfc76a34b455a82d7e27c38d4be89127ca8a3f65ec61951c0bb7aa484af71599426a368342d4fd2549e86a7683a1d96865dad1f35f98933424cab3735658b06d5e2ff7d52a3994a7d2ca63293f737b3fc2fbb049ccdd5ec2fa822b2bdcf6a931a8ec7624eeeb19a834ff49f694518c38d0e6517b52a1785e29b12d4ff22ba8a7c4f9f8c65eb7882e75a36af1d50e3d65864ec1bcd4ca87318f6c7cc523b14c5f2f7398cd110bdb76fecc55e1732a18f4af725a0d67c1b089ddae0253d5e27c1a7513e1f28754d43826fb8690e17329762bdf37dddf4170954cbb3343769a925d2c6af6194a3fc0b43becda0f1ba5ee25d3e0b770e98dbe0dfecca4a1175c9))
(br 86
(br 226
(pk 8 21 0x4dfb2eafd0d16af5498e90c95c16d30c1614e4ce425d8b50ebf1e90c4d318682d29f32e0b879f82fbb25191adb8aa521484c856edc6bb6990df533f7526e5db4909c99dbe14aa66ebe7ecbab4be67bec43a799c4476aa651b05a91497de319c3aa9afb1a5074f5f6721dc31c521056ed75f2d2b416322fe1c2278f9a6933bf35f638af6a0d6f8c90994befd9525256cbe0af192ca9a516912bedaa4a97357ec52b7885d2935211e3192d3708fcd0a444edba8224d6961154132b7c9ff5966a0d2ac37297356ea9392f8bf0ca9197b)
(pk 9 28 0x35a5f346b1ac5dd2a82cec76a79fb2fee9c9b5048552ed04badbe8355e3d1cb62d1b4c92ede5f76e1be477484ca2bbedcafdbf31d92cc4e54f750882fe7e4d150cb9589b7b3eda7448da5bd1a1c1294117ed980fb4eaa697ecb0561231099cb7dd97e760c959f988976fb13c23ca03eebfc1204e7cb7a57ec6f05e25374d4890eaddfb0f6de660c889d40887afb3aade4b25c5e243de697e35424a25209b8a454d5686e6a3aad0492a53a426611a98ff435c90d26a1f94a9ade5482d7cdcea0de565a2d868ae3214f29534227e37aa6e5111097d7e10dbe1c7eea63dbe6a7e9d1da54ba85f64ab458bce4c4379a8b57ff669d1f34e87d2c7ffc952aa110874ef2b5c4997c9e3b352a5d1d8bed49e3fc5e6a4a5fa98ce2d3e54cd7862fabdc3a2f13525fd8b4d4f6424a3fd18fffd92704470c56a4fdee30461a6e1baa8a98baf12e33b5278d7748c3de68ca560de5f1652112d1f13cf53aaf11053d342275d4ca9b5c54ee97da9c9e67165c6bd782794a98d553089fe75293b5fb25663b61ccd))
(br 194
(pk 8 40 0xb08d5d91e58eca3bff7ab9a627316127dc99af53ff0cd0f2d0a110ed1c559a059cd3ffce8ade78d536d38da0d8a48c2659ac3f052d83459a168fc760a7fe76bd5e28e28a96698f1a5afac3ffdabdb9c56f89e2a9b69d122351fe5a747edd77d61f9e369d76d99ae02a5d4c9329098cc4af9345aff3f70d2287c1491a5a23641677a916c824911e348dd7a38e514450799cdeeb64c7ff9d4fc6fced667347d0c5945b4547ee499b091589895f1e346a4ea7f30cd2d33954b350d0743474e7f9143e4d2f80cc6a9dd1c85df675)
(br 98
(pk 5 15 0x196b6cfcb91b2efe24bb12bcc5cc58e354926fb05a516f5ff417be47e6276d2c1b)
(br 216
(br 46
(pk 9 24 0xfac21f351660d6c4dd76f5028f966976b41f5e22d0f18b3852d276cff0895784584c82947ac965f610189fb37b0376213159326fc033b9d496eb54b08ed19d66233384035f499523576672d2fb4caa4ea93e4b41aeb3d9788b709aa415d8a98879b748140611b79a446963bb48b5bc3b5882d2fcd39a765a2b3daa4035b9b98ecc2cd33548a589394337334623116e623af06c47d63ddaa49dd9b4dc5b27d89152586ef6cb18e763dc4463a5d62580d520d86e317fd981bcba363836edd3e330dcce73617c55e8d160d8afd1885a3147214cebdb1155b6258aec8dd518e74da6e2ac06006cded84962acaaa6ec91a7ac462ac7377ae4d4bb311fff1bf6b2112edc62824642ee4b9d8bc0a477614e106cba46ea49951bf4911b15148379229b928a295e69dbc4ec84af25b39268ce612d76bf02d7a35cd49ae8a5ea3e2de31584223b235d9ccc3a4545eaff88b06eb7348b1bce6bed4510b65a5dd611c968c91ca88db4d677624843e230f848e6bc726ab336dd5d91f9dd44f66d3592f08ccb59d3d8ab09b57644e92eadea4a2b7044845baa5)
(pk 9 23 0xba5e237495b8b97348deaf3d8da2291b15a49ed84cec4bb314673574bba4ec37735120b02cdd07159ecff75dd67c37df61b846c5b2984ca96132460def82b15553ac4c929f448cc650d08d8786f249d88b070dd9c4405edfbb4993fef95f667733e99d6e463b499cea4eb612f1188d5631ee314cd9d163e097fb0af15521bdd08908646d4a756ecc892ad4c38c3e5f96803eb0e8378b05a288e4837a4989b5947bc491fe9118bc0357a885b9815a4c6a41b07c8a0575b9a4d9826970e3467fd535bc760da49ec64d22f3998b7c1b1cd98e752d60b18d18b7af746fddae918e37c40306cda6ed4461e6a21b8e9aceedf03a6eed88facf6232132dd82c138904ea44616af3ba8b315f2fa40f84aefe22e8b2333ce81fbeccd2cd2da94179943a5bbe338b5f))
(pk 8 28 0x114c6e9b96a5d0e2dfd92be20d874d62dfa5deb19a59086eca1bbad122592db88a424b75bda875ddf03784632445331da9e67490366615cc00662c6b76e326b96c2622449459466762261cd6970df06866fa6ac476465a924a876f908e76eeba92ed74c5535f1cafb3f67ec6b22c34b7556e26b90f7926e5d99dd6ccaf8712e6e5d2d45432bafb08a4f90d0dec692ee259aa111a524e117f0697c58bb279aadc7a6aa50e9abf57d845bea98060dab6426e3205fd185a9b5763b5982829d6506eb619114daaa196ed682e1985c8bf278987ec2b7e650995ee835cc75b12d3edda905afe9)))))))))
(br 70
(br 103
(pk 9 25 0x5e2c2f7524af9ce777fb959f07f9791dd0758c756223160d9082f160b4f09b20b2faed7e0b2fc98e50484c84239138ac4598da4ff18ee984c504f6961358af8b91a2f2fb285edf2acf6538b04bc4caa93181376e4e2a34bb7506df41d4b05e2c97ef1eb1d0ebb224c665259d74e80f22dd837a40958a0dd90db057c3597318bc2cbedf5d9149a0b0963a609b20357d965b50cf66b8751a3b65e596225b295bd21263b04b25e09da71ff6645ff9915244c9657cab67c53c6c6d02b5f1d0743c265f896dddea09c95d622fc770cd4fa944a8c0f3541165de518c239943dbbef9ea2cea6fa52372dd976848277ef06c464f13d884bf8f6c74baec62ca8d06c5a35622cedbbc7fd26bb7cbff90b1e0ae8f68d738ec325ab2ef0e92b7d741bfa1a58cb9a6c57f8266506dce6d08ef559210ebbc24626d5f8f)
(br 89
(pk 8 28 0x12ff457b71dcbc26a7cd5463cfa5f1d1958c15327974c03126d6871e05633fe25b873b3748c5ddd70b77fe29fa772fb1b69654b17c65fa9286633fd8eda3141210553e55a3f5bfe6e71cfd43739564b53e6a670f83c2384d45a643151fc7dd03ccbef5492ab17390829dcd59fb203b2e019357159932ade0909b5cec7595d318bc5c7732bf86531fea18bd6f1e77093e8c5074d74c6171d39b4feb384933fb1eecf95d4a0d896cc98c7fd92cd17d3eb14669895098c7109d118d9482ff22dbfa341ae9afb7f63b9cca369d9ff5d0b9fe37479350d1abe47874ee228997d9199d297c7c5f2131a49ffe8ca8f28a1433b9fe13e509fca494ae71c68d2fb4d2c1bdf)
(br 75
(br 187
(pk 8 32 0x47e39af761f43995f17c85c264d8213e0a3c143cc71cb85dc176ccad36a8d4348e413d11b84473902b1d85b5645d82bb6634325b49099fe01ac99584314bc74efa7d5d87d0e0185c96cdf826713fd24a9d0b87c748f2b7b5659f3187d826e932e0b7d08f74ea36af934576ac2c45f17e3ded00c563b3a9ae5a4d5d7e69fac8628476117a8bb82fbbe723d24033baec766a32c115a5cea175d658643e16966130dd25e0f7871c2941b)
(pk 9 31 0x27897252e25fb44b7773a3c5e3d079a8dc120d8ff76bdb026197cbbba264ff89328e3c79358452298993fe7d923d21849257dbe6a43bac45d06ecb1b664238dfd12ad1ef8b9c2e7e72669c1188e83a7d92891ae8f49bb1a67f1799649db6e47a0c39771a2ccb8ec1f0c448497c59249724e3c438f092696b7c1be523dff1e92b9cfb752d984c6c7a3268637892e3d24fe478158825a645ac82d8cbcd1e297123cbc4b048a4035485ddb12cfed7025ffca493131e3d08df6df0122dbe6ba4be4d56929ca0bb1ba19795bfce315f06cfac71d8122c22927f98cbe6737ecf89eed8f4d735026ec7d622f6573b7c1b255d2ed74de26ea72fcbedf4bcc1d97b8b2d073b92dd8f41e0905c15d07d956570b04c7aeb102daae8f4ce4a0f0489811ee905a851dcc6c278c951eb1506c8bb264ada729c5cba8f5f1f37c2df415044c8eceebecbb8f73876d0577cb747a31bdb09ac5ff352525ba8714b1c7eaf6c65f68dcfe7f8257493be86264ff9289312d0d1507e969aae9ff6f9db8f2eba97cbf6d00ada8293766879ddef))
(br 115
(pk 4 7 0x51715dc785c713ec2c8f5f41)
(pk 9 35 0x25d147ec753ee55d132a9c80fcedb9c143ee547ea7cce4b168d3492d763a25fe65da53ff21eb97c1b04adc7db4e8cd231124b04988239892dd9a9945251310ee17cfc7d239e34692c63a67f165d8e82d2a0e5da118b927eda2ed1211d92fd048bed8cc4ed9128fae5f012766a8d3edc4e511b2aa67fc122e11a57e60a1d51c1b7dc22128e904f7865178211aac0ad8c50bd11b889fa868c3cd8e4f697295f173945f43e144521c46c28b74fb4719f05452f1b9192a287c9a863b6129cce5ac6029cdd4f02f395b1e62eb1b9d4c9873cc1e2c6fcab7d91cef3d0637c6eb9c476a23096ed1778ed99338f4d414eaee4208c9ecf91345a46e55a57c58e7a857290b6944dabe2f98da998231db875a60eb1d0d6e2f1e92ebe0beebb83ad4756d0b82691daac6c3cc9e6a6d4165add8e8c05659ffa288b24d423a9f07a19b56e1d1e956c6c2a9620bc2e7ff3be7c1e608e78e5d562cf8bf98ff23fbe2c21f72935f289414314cfd1e988483764621ab2858c57c5fbec17749426423eef3d428367d0910ddb4cea76c5f178993b60936a19ff54dca7fc121a13ef50e2a197e29b3c4ff54cea7fdca3b60bf58932e98f)))))
(br 58
(br 103
(pk 7 19 0x6b1afa5f33a5e1308e9fe5d369feeacf998cb133fc851bac4a61671624af9fe933abad990e918bccc2f042f10bd97e3c5598426d61e0d88a422ac4f54b5af8bfbe17d8da6da0bb706ba4c8e2cffb3aebb9c758e0bb302daf0463614a35cbeea24c5b7e3c4a8eeca364669979271eb77d09)
(br 89
(pk 9 26 0x57cd5e5bdd83ed51a345e00c5fd675f79ac3ad30742447f5cec497c1b0571e089dee5ffc23a7ef6b52357b3e8d00675d4c546769c5268d416608df60bf7857c836557ff5bb12928d499c5a65f47f3817e88528ceed2c4b19c9e53e836e546a0e108d8cb77208e12068f06d05261c7a610e9dd85c776be04c7fd762e06cbc9e4a69c793f93115717dfb922fa3cc2e48c5e4d417b6fb0bffb6d0bedacb77a8aec1b37023a6823f8bbfc36aed063fe4d336b0c685f9fe7c93cbbe0bb9dd617cafbc5e4ac27f98c1e6d5d8060de91ad9d6301bf3664a70079f7d3b504efc28fc9f8b8c7bea912e24675f37eec4f7d4bb3abec948a3350c1ee5eb1ad7637739548a4acf932006feeb610f6f42f0e18c06cc9da6761924397d463cfce36e872089087d2b2ce28d72934ff28dd8777c146b8277dd02e1f4b5f12ebc05af739b4238745ec75da3496dcaf9718f4836d7)
(br 119
(pk 6 23 0x3945b7dd66373aecdfb4d3ec71c633c141cdacf979be3cc0bfffef3098fe8e5c2163b11cfa5617c39a82b9214974aaf05dcacc6d8f1ffe89762d9d7d2adde0bd723)
(br 120
(pk 5 15 0x5a3a736a1c568d739afa4cdde4a8646fadf)
(br 226
(pk 6 23 0x6b0bc1476df95c59fd3f2fdd8f5249a01b08da9657b37391e670e0bb1fbc4bfa7795a341b25)
(pk 9 27 0x59cbe806c7178364a6d058166640dc4a1fdeb5145a82576959912e7c9f8a69e4999a17b2db12a91e8174263de8a376e27585f768cae123cfde9d9d638fb22b0fd1a5d984c92d1ebe47df66fa539ceb6320c7a8e319f65c65dab97c9e8d1771e718a57d8b39c639ff2a9c27eaf25deb33ae94eb8aa4bea398f1e2fc120b5c4cbc633e2575c5b7e7e04a8c79be2e4fc4c8181f8538b04aedca75c5ecd84162e29ebff302c8ef5a7412823d14b7c669ae04c7afb252f899ef1c412c24b1eb122651e47c12f9ae4f6ffd23cbb048f9b4e97ec2132f82abcd54f98cbbdf0f9a333e7d8de6b82dbe87089d6eb9491ff4be27891de91f7d8a7e5448f977244d24cd71601b7c5d8e896be0f6a2fcbe4c98fceeb096d63c4b6d0e7149d8b47978d46adf2f3fd5b6658e8f517c9b4dc1b3944cbac2427cfcbc41e37397597e2f1328f04b7fe8770c09676e5823ed33f9c9b58e72fdaf04cf4944bb7ff6bcdf9c90255efaccdf12ef46b1fde0263c7a09a5bec2cb596193f9ff7666ef391bf5d96a5d5b65b1cff451164aa4bbe720aa747a018bb6a5a86925f77c783c1d7295c8a113fdd700dce2f336396b68a7e08a7e0d7c398f072a51ff4564a0de96b))))))
(br 214
(br 34
(br 126
(pk 6 23 0x1def677e92108823be1f695d06cb545ac3235b56fb9c16ee310f213937eec1207dac12fa5e49e38d609ef2ed937cca16adb71b1fd68e595dbbc12ba1f2a3bacaed75f175)
(br 78
(pk 8 25 0x698ca1d516769f3fe3d2bfbce562fa54cbc4b4a18e93533bd494cd5e1351051ba0d0fdd232bebd75f10f33b82f9c858596c333c6cb6d375df167e882d2e3b57b9d2d975fc7f5f7587f65bef06ce713212333d10d4675c26af3bb4c843b049a9552e2d96cae94ccbaed30bd8fd1decb64a1d848f4be2931f520e39ba6257bbd45f2b25a981794864e21f6e375e64ed2e928945b71bbc992fb3fa741112d4c8684828f4be292a6c5a5ffb2bd)
(br 210
(pk 6 21 0x2411317d2646edf312bfbd52a1f9d73e325d399f5f80abf229ce927e7cc2ff3fed0660d0f45613e973b47cf4e9a57cffb95fb)
(br 102
(pk 8 29 0x48a7ba250c56a5a720f2add12957c49e1e63d11908a932c6d46c1364166e2decfd46c84126b1509f019753cc1d0f3a910d46f19752c4617f46fc13ce5def2eba9a53f623103151ae98be27d389718f6c99b24d3a8332e2bb71be3a758e2906297199a049895031518ec120b4d0c88f3a232aef7d14989d58f7b9f0ccd7825747a295e67531b2ef2fd523ee7d742f48ab95fc129ac5cfc6bba32ded88f6ed2e294ee7a91afe8aa8db186b5d313dcfd03)
(br 62
(pk 5 19 0x77dd47e9e7f66284cfce2a1f896a5a41b1eebcee6b675a627b127fbe049527ebe75)
(pk 9 28 0x625f527d34bee98726a0f2b865182b4874c41bb211d911188c7e951774d112d7646baed39c2fb21d08a89acfb65b128faf402ddb218a652694e6a001a3b296e882febe25d675ecd641d44ab3f9ff49862dd9877cdf1d19d713f9ff7b52c1f59178f50e7f62d3059a8ad077dc74e7773b2d44dfbacf6b25ddd391e92bbc97a67e045dfa57c23ce90b4c144a2cce75b111b51c91ef86a3e975e29c358b5d69877be697f9fa1cbe2a819649fa300c7ac2c3f32857e8caeb548aabdf47a720de911abcd43cd4414bf747d9674cd3dfa367e634c37233118ac60bef9fa7e7f0cb1cb52e311f658ec66908b778f419d19aab4e03f099edffc867e944aba0f1d8f52e5ae7057790fd188596a5dce6b5e0d8a4a3a7642f67e3e3777ef9265425b2f8a3f73b3abd3fb4c1654c47a7b0934af8d4af160d9883e94621ad78d5882ade277dbcafebbea8d837646254b211b3b353a7f3109024f4ef38b9c2c3fbe593eb125d48fe31b2be3e93f1764aa97b93fa93db7c7d8b25fde77d792c94525f15ba4c9d73e4994e127fb869c57986716c36435fb57c17ead2022569ef73f2ec8ca965ea3e20620776bce787e5))))))
(br 46
(pk 8 31 0x8c2393bb651a53a8d862a8abcce6b2594ee708f749e0daec856e8d19b9ceeb22d9d2e951e977bc9ffd31eb8730d5151d2e27e5f9daa3b351b5d0f85a746aa5f514528728efe51d0a52062f997da612d90f8a836093f8b22ded29d1fa35ce0194494ee675d08f5ed320d92c2917a5d0eeb928363e2ace8268d811c59752ebd3f8f494d432552fcbe1f35b4cd10492d6e69ceb4e7e07d3fbd153fd0fc04cfdec37096cae9a966de4b8695ee3349fbfb4c895c42f062bbd2bd4524b110dd54bf50fd18fe3571a392605d99fb1d9d2cd1c7d9ac96d201a09ec123d7d15622575cf893675f11069677ccd7d75db0fd6eceb9c55c4bafed32ef047675da698d766b1d4767cb600d1af892dbd53f54a4c2be6e701f862aedea1747ecd6367d6fc4364a3f7974a90e62f6c78f)
(br 18
(pk 8 24 0x2ec3aebf5e6717f2f8dc3e279979bbcbf533a8a66e8435798de1fa3653a315ea642d929e2d72caa7473ef66b5d9d42c3a55a88be6655c53b58da3481b328fccc5687e65b06f108f26f8b9ec975ecba223be934e363d8b4e77ae8b25b259eb9982c22fe05d259092f57ea645d08eb7b2c423330a6a6267514b2e8315291b8974ee5916be2f8be3fbf9f02496bafd97e4543c7e76995cb3f3fe51c4a81b1b3b58e9fa3f3d8ac79e3)
(br 10
(br 90
(pk 8 18 0xd6f4cb746dd75f67fccf8ebdebc635e988fbc78d34cb0d0f1b2db89640d0a66c8c8c3661da574c3f115e6ef6134850aa1597f1fd7cd3a3e02dd25388f1e13b976ec66c61a4c8ca1e369bb552cb74708eeabce26a2a0daedbed262a78e64818be029ade996c3a3e38e643de659f7c43a5fb2237ddf169dc47698cba4ba4fe512cd63d17b4dca35dd393de113dca1f05d905e975b11ac2c711f37ee97794176e4a17a3047ebddcfcef33a96bb06c655b87c58f6c40b3ee167de35d2ad7)
(pk 9 27 0x451ff1345b0e879badde8364e2231706ab647cba1cb284bef887afebd206d30193eb7e37e81bda87639995fb5c791bae7fcfe064bed6b7a9abc6bd305a519dcc97dd647b08a48c3143cdca5f54dda57c169d912dbef14fed354d04b22d0d1c46bb46d3f0de2a3643461fe986f06fef548f4993a98d93bc1267d9a38de81b51b18837651a4ba49377b7dac5923a367fba2cde9c4febe231bf53ea917ef4159d01bc4f90c1aef151c6a9636e7934bbae01bb345f71a363e21a94e262f65bcefd3cc86f3bbe2e77d0f31dc2409a7882dc6ca87eb715e8ea59d025ac49dd7b691265e0962054b05f669dfa677ef82c7f62ef5f9f80de3364113bc297de2bf856f341a06c94ee4512da9c98e93497df75bdea37590de2fe78e9d17fdb53cf9474131188241b2589705536b50fdbe467fd46cfe7b1569bae694ae76523c51ca3d4ae95305ac86c6815c48182cbf5fca69e1fb1b02cfceaef08b3e14716fa3fa5b581776efd367c955e0de9287e8df51a743f6220988a740d3f5d9ee3c7c35e9aa49575f4ea650eb1b2067f2ad7))
(pk 9 30 0x373ae3ea34b85fa8c7a2f83406a89c88c64c4ed11b5b2235d4a75b8c069ff3ecd732b19d745206660f617a494a908df5ca94bed2cdbb191481bf8eb91998fb3dc1ac7149fc81de84b641b5d97c9675416f85994ced7bb1b3be7e8fd531fc6625b891cfcea3fb188cdc930e4bc6a7295199e67a48eee715b96e16c596420d8f6cfdbe6f4e38c7a3709171baa0d902392a8a09decb1b7c56ee71b9df9daf0c42dfd7c0d81b049c5f4994161f90302cfdbfa60abf392b83d7d8f4aa132156db8caf722bd56e2b41af68fe323ec62be3769da98962366b2d319b112fbcefdf1aaf8b2ccaa4a7267ba637b3bd05af9f1df9f316932a0ae9ff6147ed30e859da7501228a55bd198d7d92dbaf0d4b82c6416c4626a73a46e3fd4c7f5f2ebe8f88cba32ff833908c87d7dbc5cfaf3f51488dd506c88e8de6462826bc7964cb640ce2f56368fd533fa3ccd3fe5)))))
(br 98
(pk 0 0 0x0)
(br 226
(br 222
(pk 5 20 0xfe4765de62652fbf7247a4b11f3b7c25b216456fbf774df40c1c55fb18a5cb6a9a7e8f)
(br 34
(br 187
(pk 8 25 0x14773bb3195dd62ac2c2d5512b845ea6feec59752ac976ea25f7976f6faaf114aef5615bcd588363985836af592bbbcc5dc4f1531255783693e9283898874b39976c4ea13592de9447a5f79f5695db4d51957a36afdfd1eaf2b93432927a2eb6a5c2c961846ccd070884c9e570b8961ae4614b759dcae3a76a9ab9c62ccb461fdc912dec32755912f07af354589e264329f8bcee372b9698c3925c83614739cea6b2fcc7f4392bd2253f3286f1e7b153bd8df254c5c1b395f)
(br 201
(pk 8 32 0xaf434569f9f9e65531ebbc13641b5d8fb5d3329e6a96f994818df310b06c122ba3bf35d8f3f35d836af2f91fc9742d8c63b3afcdf1a3be5ce51ba54b18c68ccbf451df51a53a9645fa24ca1d41c56d3201aa4c6097d06cb3de7da99df99189e8dbceba7e7473af5c54cf9862fd9685515d9095649a93cea269cd253cd9838cc58d1e14d4c5c9fa49279c9fe36a3614d4da74ba4acebb358e5f31d48e68929dd7329030b97efd9abc613ee9c96a8d9d4adb12f93496f40919d78ce8fee85c469446c64bb117ddf6f11f5c2b39a3f7dec470e099bf1e166fa17e67ca3f9223ff3730bfae3326574be0bb195)
(br 215
(pk 9 33 0x1ea495553119dce4b51d17598d2e51c58f427d85de6afd0ba52ea786d673b0aa712376f19d7c841b3e225661218d1aa6cca7ea6422b397d88c6624360d2cd2a998a5530a65ca2323baf90c1c83853de56c8a5538836091ea488bd471192f93484ac66ebba8afb217158ceefcd6fb23bba5d4be655373b0912614b12c5cc4ef5f11b29f77dec01294e254e9b50721a3a48f5ce0bba33a25f47e9faa6c8da0b7794eeb2692dca897df26b3b99bf66abb4b98b18fd9c437a5d8cb3432292b3a9326f9942df4b275cc98c79243586a4b3bf665212498b88c46492ed022ce8a1327ccfd660e27ed4ace72910a7e5f3522d4c22d1048df97af3194445c662cefcc63f31e38aeddeb23b5abe4cd477f0ad069e8722df71ea0e2b2b68a5f2154d3ca3aa5e373438b34c52104bf6d323304f782d5442ed10e36a902e128911fc8f41627c0bfed940932b6867175f332ea667ebae2f99b18165e5f0499d25f6de7d33264fcd26ef3f3e747b995)
(pk 9 23 0x10e5c9e0901a7d56d696f86976629a05cfda84364646a0df1e9fa191e52e23897d6466abc5b5392434ce29661f33e526c9a9997c09a3bf91e493506cda7cc9e592f16fd0eaa4ccf68fdda0649d5e6fdb54bf158ed3b2b994ce8a10fe67e6fe5f2a73bc6591fb922fe3c44b5328f5cc5f8b954f95f1f9d97f2a69fa3c818f497bc6523496991d955747d9fd3c478b89f0e72b27f22de9d4922138824819cde9ab64fecc7e60b44bbcfdc7b9a1d7a7cbf99454ccea5f1f69e65d2f8546b4af4eef259aaeb1ce6ccca873a91240de304b68b73f5e99ccb7648b7be06d126fa0605e7e44a5855b8acc19f904fbae54bdc3f058abe97ec3f25865beef32d99d1b630ace2d52a93c7a20d4774bb464bbc5d257242732649a2309b23304d297cbf7edf9825764b6fb69957a172ec131e590b5e85c5e67eb8126aba724aeb86f0cd4d0f4711))))
(pk 8 42 0x72afad8efda6a1d51052173b4adcbe77312b836bb2249496df0b05c5b027d616d2aa1daaa86adcfe0699bf61fd765e68e4964edbe6ae23c6bf1ec45b921bd6e622b26bbd0d0cd91103eeee90b5bade11aeb48ad2ee4220d97c84aa4485d92647b40cb37ac68fdcb60ba8e6b2585f38c1ae5b0be7defd966a1ac6d993a9da25264491edb2d571bccb34eaef7eca7310bb30be195143599b26e33a917e8d806bd21d7f74bb1a40c579fd5b01f9692cd6ef7d2be7458504a2da0bbb1b589257c1b05d251c051328b8b35bb0987bc2a9642495f7d0aa33af391a21a2659a4b080774c481bd9652513f98b72cdd4b964592cc4b2d623cefe644995be4f39f86bfcd52e6666a68f)))
(br 46
(br 18
(pk 0 0 0x0)
(br 250
(br 34
(pk 9 30 0x1aa3b26d0bb33b41201aa46bf240dd7225a61ad78ab4c315debb128aa3bd11b11c5d5f48fc8fc560d5e8cf33b173a97ced5490333cfaf7400e0d2104dbc1f548130b291bcbe713d903699fe93e8666836c1acdd7e50819547eeb9b5f23de99c552fa460bba976cf38169575defa7545b739b4c4991646fa384a8df5fc8b6596a8a17ee98912373d858a90347e0eca579e653f69adf2451eb9adf4ee2f953104aa5993da49d71243403029d836095d8d51965b435c90defe3697d2c92769cb0d9f8be5416596ac40483686aececc4774b758818b0edfc1be87e2901a0b4497c9fbb40925909fcbfcae209957b545145d67b6ae7c4b98e50a5f30fcbc94124fe8903739ddde45b31b2312a048f9def67508493a2f896aef4dceeb06dde6991424a2be77731cd4599f98f)
(br 110
(pk 6 21 0x165d9ac7af333b8a85b4cf38a2c2f1b7e03437876b7eb95f1f8f1836098f34c137a3b794174f966d7b918125ef9)
(pk 9 33 0x1ddacc5459921548120de2c563c8f25a9d8eb79fc53f28728b6b08e259557a8dd076579c16941705ca82547bcef349473b22928beb97991b1eea5d259fcc494120fc7932059d76ba392a7e2bf447c146836bb615b897def647e358bb0beade7f4fceaeb8a929ed122ec541b413163c7aa496c23dfd3fa7e7fadeef92ceadcee6d5d8251a29e0a5c225fb1e3dd73577ade73e991e94416364d2fe7b231519a65b12a3432a261150a459d54712623fd1852d4fe0900c5c7291f65668dde29feebaded33f91ebf1cabb0799cda7775dacd56e4aef69b0829fffb12a319a2a7b922f40b757646165588d0824fe2ee53bac915268d82c31f963cd409b7b59fc6bd769ac8cd3d9d4548ccb6a364ae25d047ca768d35834b8d7a023b3d7bd2f74c1ae5a364347cead3223525777504eb5262175c5cedf3313ab4c87cf70680ce7cebbd6e14b9484bf089a9668b9daa3b308d799db0a5d0e7f78a5fbbcc475ced3fd99b48acebe374be44b4d6f499f8cc08a2a55d0cb71a1c5292417f28e03048a3a4d9624fe093b21b1a69d48164b475380be7b2a3669e25528275315d6e34397e29370f8cd0e2dfc79ec553f265e3)))
(br 102
(pk 6 26 0xffb21774ebc9b4cb9cd67b2582f7cc473f674ebdd9d7b72ed4974288fea35c5de82627378caf79286a3f)
(br 246
(pk 6 21 0xcfaa649b9fe3ec974ac76599f3b451db8933e3e59ba47f1ee238aaa1db8c78ca4cfbf844be8d)
(br 110
(pk 7 24 0x53e892b6a228f9da7faf314adebdf5ce0daec123e209b2eb2f1da51758bdae24b3f2312f9930559a92c9af78d58e8262bb3b9da290491bc6592ecc43e2c129e2bec92cf40935989f52c4bbb7f18be5658d9a6378ec3eb7738471492d1f83669849e354c787a4f3b9ca3d522264aec1b5f)
(pk 9 35 0xb0f42f0477da38912db59dd2625f588c59d513b87cfba629b148fc1bc7da68d8205b5e11a928a50438a518fb259ef312fe29f4529d2eb7bd3bae2b738a518236e2235d17cec841364196a17dc634422207764d5dde2bf856dc0492d7422e27f4a7798acbd88c7fba0d98a34772a25d35b8efce3b8b1092be858c8dd9605dd86235d056925988df7b8eef64fc55458e4675213d80cf6848841276553da2516d20dbac84032f97e110370d02588c74c969e3780aa95f574461a975ba09d4af7b2f143259a04be8eb74756a12744df97b9ca74aa7c84b50d19d4ffd6e83af6d79a09f6e865a46ac46daf12e5d905710093516974c21ecb4cff6245cfc46f6255d4101adc6cf12bdcd57995527da5a67656cb2c5895d3a90a192cfe9e8a0c476e28a0f412146add472cf583793c5504241b1298a5b1238af813de5f8fe7c3708856ef0bba5f06c84160b1d9b5c444bb4a9d06d76ef25e91f7131a08b4a55bc9))))))
(br 126
(pk 7 25 0x73096167313df75da1bb45e179df0fc94768bc7c768497e8ef9187f470fe37fb1a6178b7d052fd1c5a29c6c0b17d1d8d9fe6e7d1cc5864d4127f84c85714be07e55c5b1da44971bbd0c22ff2fd1c32dc6869fb2919a4a048f8bfa65fe9d06fb16b1a6c5cc940a125fa3b13523e4ed0fa2daa5133f3e9ddec7cd1ec9f254ea87)
(br 78
(pk 8 27 0x6d06cc6cb3a6539de37ec5fd3a598694ecf95fd7548be890cb764ba5f328dea62f9a5fd89d7af3ae9632c35bf0705e17b7e04f3d954b99718c712639fcca41e5df4bb04997ae5c653f8969d54e98222248ae23e01a660ccda0f2cd7122ade7fb201abedf2a8520a5569d54ea1b74e65fb1217fed527ffd30fbb409b4ed4d14cc7677045a85e124264c5bccaf71f73f0d1ff2493f365fb54954bf259a6d6b79943ebb6fa50663fa51b8a51908feeec25f12fd06c12620de3e5533e298699d57cec8661f2fdd18fd2fdad893292da628dd2efd6987f4b7c73e9abd897d732b)
(br 110
(pk 8 24 0xcf9cadde5f5e676b7197e2920f0d0de54c3d0c6a76a1b4cbc1899fceb89697ed47cb276bac12fa1d638bc2d892f9ff6f0cc2b7e199ce7cf42b0d354aed12e23e6ebd3e5faf31c6dee77d17857892fc919b4c8a3d624cd33e5415624565f41cee891e9d7a9778c73e54f38be09b227fd7698f5dedf889f902eca48ab31265f390bcf9bf7c806d32f7f19b120bef69929f7697df28fc621764d316f3ffed79a0e8b6d333f592fbe512166b4d527f3b6a6c4bf68699a75da6c4c933e3e9e389a6162a5f9f6a5fff9dfb0f9a7de1d636653b46554a2525e3)
(br 182
(pk 6 23 0x4b2f1daec8585a74d655160bf38a3dc560c67e2f5d928afed942bbe6fd48fe8c54feee854cd1287fa5469706cc6c93f66c61fd182b63627b636335bff2290a63f)
(br 246
(pk 7 21 0xe25d393c23648a1bc9f0dd2b718235e0498e99be39c451bd8220f49f2a829c4525a6376a6228458d953768d8961b9f3b4bcc2ed913d885b7f3e6561fb1ba9a3f434ed32db4dac7cc711f0955e0afdb7cc5764f376318c22dc6191f3434ed6368fd5efd9ac3f8943)
(br 102
(pk 7 19 0x7f772321118539a99d4d52824c6c92c932e2d1d2ef33cc294ac3f438b0fe8cda0931692c8b389f61a54711fcf9da3d8af6a2a4a6d04d97797e7cc9f9ec3e351e9546ec4558c9ffc99f434af72a87f1b)
(pk 9 23 0x1fcfd90dd37d7f328f4140f4d06c7637e91ac55a86e7f15359542cc6c8eef6692b04d0cbb7f9a6de372aa514f14fc5607e9b2ce45532a7fec7642dc67fac888d26988bf82ba64db787f1bec81a03c46dc47cfdb4d2e252a8fba94fd5ee0bf6f7f18d91fee2351f014e21f1bc9a7f88822cba74df096c9888d2dbe37fc88cc574841e3769d0f9542a2e1c869077f329fb7f9da3fea476972e83177c6ef9225d723315919d0c53292ea4d6a2bb6f997d74ad307776c246ba622c4a55c477ac88b4ea7a283e626984b1b579e31f6a2450d65eaf77be8ecda0a467fa1c94558cea5f54c0934ea50134a8dc4320a2304f582e3450507909a8968a3112f83636864156f41cb4847a0f35af69699d6d2772fb1128f8157476293d5a83c129754ce204e98e387e21b785e1f256397dffdd77707d96c4586b0929f46ef1f7afffd74c654faeb644f355d27e8c7139fea52cf797c9f8fa1dec7b0b3ee92e9a5efbc6a722f2135ade94541b02edfbe09348ab11ddd42a278da9413b5372b795e4a2c6ff7cc11fa09311521a1dcb8f3b27546ff9f))))))))))))))
(br 170
(br 137
(pk 8 30 0x3eee72a84d45f6cb4f62af5b4cb384b3cd11ddbe8532aa83bc5759d65e2a6676c59f5cad3613bbac5686b75d9ec54db890f82fbc6d7310a69d61fd2821b4bd8815536172aed8d8049a0b54d84f6bbfb8e222ef217d3b3609fcdb3f20d0705132010fea86785171a05bec82737387dded22f313fc838e7cdf620aaf2a363c517dcb5ce8d8f3a93d9cf14aa75bed99d9e5726b49b57d979f428b160f9dde630e7b40f348e2d8ed3eb56c5641d6add264f2b8bf5bba90e5bf4977f83ea705b399f3323ef1181cfe1549a147a1a5)
(br 147
(br 113
(br 96
(br 90
(pk 8 27 0xcc5fa45bfbffe8a9f2ac9ec2b77384c7f9c971aeb3abcc9e8b687039f65ee56fac7fc99993f95356bce68f8cfa1cff93f338190e3789f7a026fff35260c7fab6131ed9fba44b9c443b4bd714fe673573b08b28fe28019780e13046bc2c76d13ad12e69fe336c519f3fcab152b8c51fe072987d3ffd38066d0f8fe5512ffea38d9ab8d7600faca73ed4ae962b9a5e15c21bf8b64492dbb4073d39daf1953260893b407e937d606ffee42f4b62af5b09b3418bf23fcac92a4089ff262dbe47f2b7d8ab03822b8c37916cfbd494c56cff54b919a1bc53cf12e28f8fb7f7734378b8efb2240786e6451cbd6e2a3751b3b599c3f0dc3e67098ec32927fb2c53438301)
(pk 8 26 0x24c098594d9956551325f7cd05c5b4bdc55fccfce88d4d514eaa8389d56c3ffcea47639b95b13613f8b00c9e29fcf871a9d27f595c83855ad9d6e2939f44298dc44d151b67426af3ee56c5c5b17806c767d0d4984754896c18b444e8079957a8db8d3e1b84571871ceef728e58179dfdb4faa6c70ca4abd26cb7680ee45d13afa56faca32e37e2639cb61674a7ebcce81fee4b8ffd65e5799a2a4f2bbfc1d52ee45b0ae9dd5e1f1d94e838648eebb70107eec498e2aa4f353396a5d238edaa5c58361f808020700e267df3c54a2cf8aa2598abb3c6bcd6eef6d0646e925d5105154ea0ff7639265c069f31e8d9f7e69d67f5e99c4e84c6edc7263ec93039261b95d9d6d441b4fa4b686a02eb20e1f8a6a8fbbec5))
(pk 8 33 0x1d60bcca7fbe5238acb596977133b6e6e0200ddb9d84eeeb02f75bfebcd573c1d59f166601b565aeca7613be67f32b8ff8605d3e0b834ff099f1481a3f431139f6645333ea4ee0b4b113d6288471687cd007085366e5de1bb18fb06613fcdc4cf7faed9d04ddc01a900595de637b0d5663fe2270355cf1589d2fd26c6cca1c541907130abf73733f533ee237a33c5527f9b686e93e24fb54e4038fbb9012ff3dc4263fc6b9e5f99fbdcce3b5db9cdc6d8621bfccdfcd4731bbe49063e368b4aa1caefe12dca195efb))
(pk 9 33 0xb20dd1f956750e808abb24b4787dcdc5d21f8ba28613ed2eb1592628e9c3cf3c17dee56f2e6592cecbec06af5f47c5780b1d9897d714fdd1bccf6505951a6cf671bbbdd68fdf1ca0cae91cbf13a7f8adaa5acf1ba10d6c32ef975c5e1e642cb0fd15949b57e8e77c3795cffc76c72ef7a3f73998aabdec05d13ddd1c9ffb1d9c54ca1bcff217702df6e9accadf7792dfd0e56c2c8b1597a36420b3b29cdf3ff47ee7c24bbd802fe31b7d1e07146ec984b8d3d80603ac99f5c16934780f6e1b9784b1d9fd7564f786bc7fe55b28e739694bd13307ebc0732957d62370998cc96028f751751e2f46a0cf61332cbb7e486e5167de29c0775a499909eceaa39d6a017efd6ddf1e06fbe4f2d22484571e1da39e93693bca8059d25df73fd26bad2df4b21f09bee4ee7f0dc7b7f9ddbdd6f0c2a25889d59d0de8a4da44c3739638059d5b9084ceafaa2cc7baf24d44ef630f35b9dc54842764c23773b49d5a6868f656d19401d5d073fcda2bbe1b77f69c3715830efee0ee5bad442b261da3ee85ea737f9c32baad5904c851fa89edaa2f3bcb965987bdf4b18ccb84757fbb))
(br 127
(br 119
(pk 8 25 0x553f9d9acda47639d502cb9669f2cc3469f58c3fb37b438c5a8566bce395cb9c76867b49018e74c5597bbd9d6f8a2e596f89eceef6bd4aa39974387cb4d45ece8cc03aa00a9dce8c666b0faca5d0e5ad3696a815ac10d67b66462aaca5cc5be92ee6ad3e3d91b7eb6a2d36706fc02fa14fb6eecc677db9c374317af354d7d98ec83bb3390afaa7dbe5b26437f1fc8364e547674c633777388b4ded6d61)
(pk 9 29 0x1188300b2cae860ae53035ea47417a9b846ea6113c5732f01a26c68b02df67239398223dff31bfb214f19a6ed8145ee69df657cc321bfb4fb890ee7e82c258a58ae50d6e6728809e325f129fa0dccfcf2c59f5acfbd65a75b0f3896e71b98cee2f7b63c902d1b2fa4e76d2c80b25a43ea9a0b3f3f627bc3e9ec29ac3a86ccbac07592acefce08e4b3696a5d7d8450ce68da4467facb131802971f69facb3e8fd1a1f43b957a7f14cb505f45b30dce60b827f2dcf68214df73a30dce65ec2354dc553f88b9037164655d50f9fd5b572b605ea853df58e7c50adbe09f717b437468325fac0bea3de5c907cae01a8d05be0fc1af688ef51af15ffd53394205491ca36131846aa1c65cec3b3726b2dce298bb24924bffde53e4b00d23ab663612097baeb25e2e775846d5c2fef7ff25f7bb3a7b23f62730adce936b5))
(br 157
(br 129
(pk 7 19 0x9b06925ac70acb49ae2b2750bd19cb8918cebce6392c8dbe832115a7cfccad84e7ed2733a91b9cffc8565a9261d8ab12c7749f995063df29cfa463b241c6b7b9f601a09b55d6d3827f739aa6f157db9a7df33a67f18a09ccca7f5bb91941d6a695a15b13a95bba7276c65f537d04be3c932d73989d5a67fa0c265f8dc62ca73358751e49c12585)
(br 123
(pk 8 25 0xd24b92f77f3352ec38d5940b0d3f3eb815185447f9f38ad957f0838775a4d6219feea8fe6552256e7213e537c7e7240a6e2a1d54b9553636bef9ac4372aa182b948c55ba1167a7830b5651dbee9300d064f5d11f5cccd65d2a157ffcc3ae573d3e1979dccdfdf2782aa6cf909fe879e0093d87e9f60cdf869f748abcae730dd6361deeb3004ce092439fa4d00cdc376a35c4a0c65d238d4baecfa1ae5449d7ef0030dfc610ae73f0556528fca41fdaddaf9a76d525fb1b398161d0c84e7e9dd1f8cad5beef1cd9efbbffb94ee8fc2667aabbd072eba319506ba3898d8f31218c03b88076513ad647bb5f7211c61a7f97e879e49fff23e34ea5d7273b341831b5a1fd1ad95857748cd19fcfb)
(br 165
(pk 6 28 0x607cacc50a5f879adcbc4fff4e57f899496e369211ee3db290dd41ed86d2ff6659afd97eb769908f7a991f2e133d5347fa0fbec22eb34663a5df4ffde58ae61d)
(pk 9 32 0x666997fdb306a99fcea5f9f71c4e8ad3f20693efba3f099dd842ac529f4623a26501d0b62bee11d2ed2775f613194ac78b3f64c2a8f6a23003e24fb8ed018089383d91fded98cf322afda8d152a7a692d30c51bb28367d5401a20ed250cb37f6833f9cb5b2fda45585ff06215be6a7c9a53b9cff8ed2f163a5dd9a31c4956019ff93579bbb4b339feed30d6cc0186c76251a933db4b4e08ccab3aa26e7d8f0b262c27f72b3e01fa16c5ba7d47813b0f3c6e7747ef57b5a4f7745485265e6ca1d49264130e86a26fa41430997e8d4185c490aa7cd0bfe7007739cecdcaa38547ed6751980b1c7b460ffca376726d3516758407e431d518dd87eceb0b4d4ed22aed8aa4372a34ced6e737effe713b8370ac48ef3f4923081b5b10eb30f6862acc8feeeba5c476ece8ce8909f59426c2c672887a663134695526a21d6799484ffbe248f74bc7b3ed3329febec070280b983d979d9683b2f2d3facb091f387f66ada8ed233776119c90f323861565e9773584ea2ad2839fc6b5ffd33c47ef))))
(br 115
(pk 5 16 0x15c7feaae7111c9abee6efaef18e785f95466d165231dc923f94543e7f24dd)
(br 107
(pk 9 31 0xde8b90f34394e44a087c0778a532c6c55a74e6a98f75df251e359f0080b04f617cd3f32abadf23ece6cfedc72e5467f330449bf3712e0a8b5527cab158509241fe793f35b129e2b66a293e27e9fcd076ce2c3e14c4deaa95c4f4d43b2c0b0c2aeaa0994ff41c3efbcb92e465916e4e526f5906ea22da258951b4987fec5e53c503846e4927322a1f398e685b2a92c5d33fd7d8071962d84778a975f67361d52d3664a658cc4e9d8f620287fecf6fce7252f087282d332a345596ef0fbae5c73249a87107165e76cae27e7b096e9166499c9e75330fbad265e0100c8dd32cb3cbf7580588008cd881d55e9d2e55be26346badbf25df7759886fbec559bf2b25e19685e5997a22474bb4cbf54e53de10a339446b3b0a865a0ff66b945b2cff007624b059be905a6893d63ac974403a4850df4ec78fdc7e995b93778aa49fdc150c5b48dfe58f662cc3749ab6c20a55bfdc8bd339068f590ad24b615569c39fee82472fffe83a8ecf98c3e75610b3f85e7)
(br 102
(pk 9 33 0x27e6a3eed58325d75ea7fe7e7e77a51b8dbb163ecd65e317b0e80e02cbeecd54e3ac3e2b54cb5239d6d6edcee6864b12e6b3ddd77016aac5ce0395d0cffcf05a4ca9d5de33a35311f2ec9baceb4f77a18b05bfc078218d2c065e872af1ba9310fc2367ba1b88ac7fd4dc8837fc658ff17a7e160d52023db2ee647ff9c7e62d1aa789eca9d10fc7b8ffa377aea53a24c58bc327fdaa42726ab74fd459e26e5fbda213928b3aea5c4455a441bfb5be796ea7dfe350567e5fe64f30154d7d86a46335be6a9bae028d5f6735bbc63f3691517b1dff5dafb1efce28e227db8893312d9fb1805ba6a4b0343dd3f5b96b1db8d2e2da74f1981d4c637d8f98f69375a0b98cbfdddbbc2f6381dce3ef132482028171d05f728f4437b949a0573740ad50e42576f9874679978c59da7d8e9318c919c668530fd3ccf18d73e2cd2932a1da47e2f67fe67fdd638aa3249a6e98e1618aa3b42a78c5d56e02e7b20990e96c77dcb35799feba83437f)
(pk 7 32 0xa38326213f65c84cb404edb1244a4c933dd6e3edd72fc4fc04ed98c7daeb9d2d1a0e2979acf68369b4855ba5dcb4184d1a5f974dcd67dd4f9ad1ae75d5b98d069675a374968b0024b224597e7b5b98e10ed8b8f05b4e381bd1c3ae75b9ad2ca3c79dda5a63ed946fd1ec4adcbf00b9865b12d76a3c62aad225ec5b2614b2cb4dd059f639e5d8eec76dcdef))))))))
(br 186
(br 58
(br 132
(pk 8 29 0x3e9c82e966a83cbf7f1c9e8a44f735bbac84bbbe5dbb0f5d4ba2dce0df1e61af19e1b487cbab5062acb1d8ced51d852e5729a3d422fe370f8a8a4765a946b1b84dea8d48e3e632ab545605ded76ecd159126fd9cae4f21392d1845f3f7ccca243de67b2ccc94ec141f0a5a696ad96b541ebb825bbbcf9eb3598cd74999e2c7603a0c79d425aec5f48f505678bdd33ccf3e600c3e7be22fe69b3e8f3fe4b60603b9b5)
(br 192
(pk 7 27 0xec4f3959eea0c5267c3fd6383c75c2ad05a0a680f4135d1e2fd2d40fdf099ca8467a5a9f5b9096864a7c22a3503d04e2adb54565ae53390add9dd9446061ecd188cebeb97e8cdfbac499d9d7d395ba8e1d35c545f9c8b01f3c449c70a0c625873dd42a19bb05909b90e71fb8d4378a58ebb498a85b3b1e0bd294eb0ca3cce12268c6d417a4765a19af)
(pk 9 24 0x755dc68784c85de3b196670ca1b095ce5b4e0fccb94d75d3dd7873f63c4d4b0df0f9d635a8ec37b1df4cf72bb6d3864fe94af4666432468349a12169cdd1ec2a0fd0e947683659a9c8e3d7056aa31ab98537509600eee92ac8daab78241a0a1369729cea40bf46954b50aa5678b03e320a7f20f96827539b94e6ec1ee7e539aeb6b72babc543e16bb0f12a10641946126a997ca8346a7669190aad20d8701f75e31d7031ed31b4be92d0eba552895a73c3ac1849f9b98d9afe3997e00c8decd73ff15980980e0aed9dd209d6f625bb6677cbb3b19b66897841f5bb9d18cc6bbbd70d6cea47b07c784ad6eaef23d45ccaf2bc3fe81eaf3fa34cdf50e6a51ba827528a312f5d5607c6424df5789b5278c1f4a6070e579d9f63ce63935dfc122c8d234cf499d0c9e831cc3c01f296aed894782428d60477d2bbcd375f181e14260884abce7a619dbb05e148e5a872bbac9e95049a35c9e6726a1d1e1e2784a1be9529)))
(br 98
(pk 8 25 0x420f0e8ed0d04c45608d7b1dde1f19885b505d79498dc1a3e57a69fc0efe30de29a543413105779ff3c0a72cb2d2563a1abd1a7ffa1f74d052d0ba3f4351aaa67878a4cfc6c3e867fe500b9e6282af554687cf7a432fd1eebc858d8c54eba75078d51b76ef0389452164d5da34a9fc2bb9fd2c5e3b63908a4d567b51a87974c63b6385cab62149fd8ee5d200ed47d0c25c1cb269f4fe4d3fe6b3b51ec6cd43a03b282eea29ccfb58b05b0a51c9ded4f8c7ebc29be341bb394d4fe4d6592abd697625a6a1955f15f6ecf8bc897c9030ea3f6f9dd890fec6d7d892067747e1d03a7e8f3173)
(br 90
(br 190
(pk 8 26 0x1195b4aab9e71c0d37997e28acb5f5de5fabcbe05d3790fcb47ccb3b33c86e25aa9a1be1e624776cf7d25b287fcad8b95bccaf6d2b4db4e035de322a929d1f333c6e13e3b27865798aa940dc0d6f128fa34bf8701f8943829abf84ad49a873030f699fc444689b891f15fb8192f817ba515865ce2a8775b1bdd0eaec2abf99778d6bccc88e068b61f3fd921a37ce6b6cb3ba51544c84146b76098c97e0ef3d7cbb1d1c986efd199651d7842cc7c05ba5d0fef328946b33cf2fd76c487d5e2e7e3283dbe0b3b7d8f)
(pk 9 34 0x832ae4c55975a0fca65f70efbd76cc85918b246aabb7d1578a9467af2d3f65fbf883f3eaabee5f94eb30cda995d77d72e93ef0c2316cc8c975d78d3ed1ccf28ac83d1aeb56fbe974e5f9718a99a6f08aa96b48abca314d1d994ccc698195e354a394d5323b78ca37a6399f89a7285f14bb3119b56796b4bc54fd6599cb077be94eb7199bbdf5741f1bda564b4e41959f262f28aaf89fafb4b3ccdfc2533be90334a6abde28dfe59c99653a1a93f1662cced19cabe28d503059d9966f09bca6abe2fd9397ae3935d317da5fd47b14ce828a341d97b57695a4cd54554f10f99e461f0eb96d64ff84751206a3b32ebbc623f1485a67f19299f42afd72eb7dc321d43659a8d52a35a5cebb07975699958a5435fd255da894c8b43c7b1212c06af2bc0beb640d89181eaf0ad5baa7cfe5de729d6ecc1ed9e035ba7ece94ee72cd795d47206cb0fa378a943fbbe24af7d1552e798aa2aa3c213d1a1027a496ecfa3a3ad5497be1ecc7ec784b47652dd84df6237e40da94e3c662c3f6973b95946bfa31358f2ead136c839fde25fc6fca814ffdebe07))
(br 94
(pk 7 23 0x5f1a4d2dfafab6eb85cdf2f6a5590508a9be946a7242730fa30ac6887e9be5a7f0f104febf9e2bccda826e5f720fe183d6e332f20ce58e19438dd9ead8a9ccf48246ea7ff01f8bc1e9e2faadf5476231093e92cb25f552d63b3b2ce43e6a7f08ea3807741bfbc775d0f07d19081e7faf2bdcc7b8d0485)
(pk 9 25 0x15e57dd3bc4cc716579d9667e3b978475fce46a59042960774b49acf0b9d42c5e35259d86b62c1877f4e63bf3af8b2fbd78d57d082c5d164ba246751da539c194a1204b9ee20358dabc38a50e2d554ce2b7dd0e230d04ade350f49ecc9ffdbcc196640aab5332cd55357afc6ac49643c2220f534ad539048c6b60a521fc110f15cce988c31c4948f8d30fb3c77893139957c691a391752b577bea1966bd7995e322b05e529b99157ae23076d4466252dfcca18aa9a2b77af30c92c621926d7baf6285d8e23090f98a61f03f8ccdc828acbabe8d2a8a87d9e5d4b691ce39759ec55333ccf9fa0d606294a268de33678c8f6988cc18ec0c852a8aa95a79cef78a5554c7a4f0907ce6d23984ad18b3c8c46b4760ac6d1a2b25abc9432e7cb07c078b147af230f8fb0981f47acafb7e64110452b3c8387aa92ceb928e41518c43cba47d62ca56939908f50414bcd52b8cd149282bf95f6ecc0f0bd55d4b22ba659162dd3f8eca441c98bd8974dd6e0de29df2096efef6078ddccd296be3033db8d6a53)))))
(br 194
(br 58
(br 175
(pk 8 33 0x1cc10b19d9ff59d24bd9f443925515b9c16cc2e152c5492e6394620dfe0fccf1d0cd2920ad022c7aa573fc9284cfd2973dc3494bb74e33cf6748c227fec205612fa58aa85a633c2e2b157fc854714a6f418cd49370ddcc8953e738e8fbbfb919bfc5f5709b68975f0f1cb3d2e46d52a83dd46d25a682c2417d25b49a96867bdf1b524e4137f2b8dda41e094b8ffd34ffbb0459fd60d89a3e0a626757d6941badaadf211b4dcae1f87)
(br 119
(pk 9 28 0x26a4b49073c6601e5b7d84668d5e496d2d04cec542f999adc8dc76466d0ba59be7ee4a1a838a8edfc6d871ead2bc52397daa132ad9edeefb9acfe5549abd2461df37e4a1a4fc965597c05a416aa6f80c3ecdd5e2ad982d1846f62ee4cb3b2be1c4b2f8ddb58c39fbb4dd46791aedca1cabd6fcf034b330b357acff721cc9cf41c53434aa3a71ff4bcfc83f1719dff926374b9ffbad788e49d17c4f8c0ccee44c6600b9af1259cea1e679ad680f178702abff9eda83f7aabd258ed37dc267f3fcec03e34ce13e27456d54fdd77141c378e9c535e6c0cff2d0b8dd0d1de5850eccb5a2b3fc0f973f927ee839ea7fa0a6a1da5d706008e4c297f45436b3b03679bf1c981b68b855bdcfc01b18d7f46d1e6c712ca8be7f154b84da79d99ce053982c2699671569978d673be25a4b0b9c26558aabd1926463b07ba892e4b41e2c7512e2eccc61686abcf4e036fe582a82fac773b33951c26750b4d11f5c3)
(pk 8 28 0x17d9e6b206831b5fc2edf136edaea2058344d5e2056629694ba5bac1b049f47f4b336906ebce746048787dd9d340795d34d77d4b9fed27f83161348dcf760b4bb5d9efa0d92f2ce49f896258ac0100697a63ec1776258451b9ae2002ffb197e7e0b23bcdc8e2762582aef48e22f89f057df3c4b0b725c6e77aafb468531923abdeac7d33ff1daec1b679b84674efac7098a77c39bcd083f75f84f6465e696cf5499b97f2d026e5beeb06c3c1f773043bc214fe2a1bbff07897728cb4fde7836df8627e6bb4c1b8edc4668fba7cce7f4b1cdd896260f1cc36d1f4541e16df6706e0c8231d85c96b3c0306d761ed879b357daf32edce8c9fef8fb219db89770607a13ea36a72e48be3f853904ba9a68387)))
(br 98
(br 163
(pk 7 17 0x2091b9f1e5d166b0f0525807a1c18ed7441979f8a5c6bcb416676e9d5f7bb0c6f95da3e88acca1d6f9684cc576020380d71419061f2457bee2d9e1d319948414d64b16dd95c7c1b)
(br 165
(pk 9 27 0x6a4bcc7c62fe952da4936b18da1e429bc3ff9e7f868f8eebfd8dcfc4f1b4eda22e4939be93574c66baf14a346a755234856d7dc6da20f05d7984175e6d8665209b43cd1fa87ec717a8b9906dc4bdf2dd89258cf627dde98aaaf2692d526d7719e4f436ffed059e05bac7316fab6117a9cc822ccbfb922f04fdd852bb27b3f49f74c8daba2601ef31561a1487909ff1e08f6bfa960387986b4b827ed0d1484c84fe7b0b0be16360f20dd99f520b30fd7ff4131806c0ca64892ab8adc3a412f2482b105d79f6674fa6b3ed13bbd7e317a4d8e53201188971e8635fdba25fc8c3ed7c6dc6862f2ec9bea48979e00c68d34b69286a65f2b7826750526c76509600cb8aec5f746c112c29718fb6361d5b9942e0712c5203ea6d5515ba3c6e5727845aca66396e35a5c17b03d2749258576bc82698b00dd85292e6437caeb69357c2afd679fc7f5d5f75)
(pk 9 42 0x3bb1001a59badf9ead94ef541c7629418e7f16a84fa4c3e157667b285cea2fbfa5cb4f6e724e38aa1f0b8a4ea833b96e11cc4c0b0cae1358a4878ea8f1bb3a6374768358569d01fbe347e96f6aeb7eecd638bc2e7f4b8a4b42647878ba15dc0b76576ac13e9cc9a972d615d2b9debc0f2ace5defb4897249840f9e514d7aa0e7dfb667b9926a67d4262679cddc03aba59fe1d981a0e8d5167546f3c17c2833194e7b5bb4b1cff1591e173fda65c559334b1213bbd4ae143ba6898ff98a3c746531c4eec5f678787dbaceb4492a57d2dcefaf502aeb39daf8c830f5dbf8be372b9ec15f4e75e3098f3dffcf60f3baef7c4914a34ca376994b268fb05d74ec72d5d33cb5757cf62bb1896af770dfe85f82d70c3b5becf433d8767e1724b18fb699531a7d3fc16eb1b3ff35b41b1888667b7ec74ba0e293ba3f3fb141157099e77211d3af36aa4707c912ca76b20dcdbe0d81ad7d3754e691d072161bb1f72aa6d7b38ab48b)))
(br 90
(br 119
(pk 9 30 0x86cc9ecf65a346769a8acbaebc67925a7f258493ec4b64f55a217434ff34ebc7fb5b09a68393ffa3727b3aef11473c9eef1559852d267a767bb82af7c07d57c1c74586c8a21ec20dff7245b93dafa1349abe1c3f725fc3e0bd7a1a8d19c1877865a1e87698c5241e2e9dfcbe861f41b9fe9aa9396967b6aa4c4ebed84f8ec26f54341cffcff1f1a5fee79dc1e5a1743b2dcf1e2a855e9c92fb9c2e77c23b4fa2cbe870dcbea90117ebec8519c96cea35f7494395066bece4f15b0a4d24fe0a49bd9681e720ac39605b22b76079c9dcfe4f43591543b9ac2e7d22bc046607d12f20655b9af8b3a5113f725a1f0f36607c3b2d9d78dcec23301cfb03c5c16c2cf2ac150ec8e4e31503eec968cdf6113ccc7617c7baee6b59da5525b3aa221955ec96dee006f79ea2b225cbb9cb58428976633cf462fb3c3b864b7356f6169a3c3b2adf771277cfe0b762797d93f5ffda5d6f3885d06acaedf1bfc2582b9a777ab7caab2a93392bb434be839fe4d720502b3876d)
(br 115
(pk 7 22 0x17dec5f3fd3d261d3e124c524e9d1352c7607c1a185ff4ffc1b232d13525f213c057caa25b59ec26a5e798917673b9084d0c5ebcd06f937ed5499c92e3df446b5b46d678bc4b26b98d23c96170e0eb017326bc0f30b14303d45c91e3e17313523b237dcb32cfb9e87e7)
(pk 9 39 0x2585e3392cdf80e6d00b58ce85727b2ad0da49e2f1c8090db435e1fb392fa64bd4b11edbf13f4ba21f1561e3c27b10f935960a7f41abfd2d12cab0cf3f3d804da1f65a1cb56ff70946340f80e2791ece96cb43698cb720b250631572d6912db4fff79a27e9e714de59abccff0f8ec2e834661478da96d34193fa34f8d2e4b74791e9e47acd3fc953e23650f8ed06572f937e225b1b50e7f433953e968d0f83cbe5a4d511d11e3ffd6d24e58d69a8d2a005b467b92685da5544fce28d47875a4adb95132bda133ffedeacb925c51f1553eed055c9269fe46cffa2aa7dcd43804dbffc834797c55dc1ca4d263d06cb05fa5727934fe870bb08abaea9226c87fa9f47b907a1a0e1f3b9ffa0ca30e4d2d15468bfac01875cbcaa5f052adf2a9faeb53e176240c5598da8d65a896a0d1e4d1533bb12f9c1ccfc5ee7475e0d9f71553c2aadf799c80451cb5bcaa7f2784cee7595f4f93dcd3130b5aedc99677862d391d1f1853907e794fc6fec40d767f662b2467a4664f4d18a35f496558724b2d5e7f8a87d064d433eb3e70ffe88659240d8b9da5765a0d8ac78b)))
(br 119
(br 153
(pk 9 30 0x3f8e47badb3249db9a8d1c959fb37027fbd519e799eaa7dcdef24e49306418e9d47e8a7439710bc1a19d561a7efed8071f23e1c3992d52a83c56a38e60d7d69a350d0f8bd0f5e39eb219fd241eab1664988ad450718e7b8e9ddc2e1f279565f6a948bc482beff4192f8d0748e1e6777a94e9f8e9cab21af866d4cff2cd785c862daa830f93c1f2e579983cce492b6aa0e1f1b85e599641b2d98a22e340f83a1a411f15989cf8fc77298b05f6dd6fa559eb0eb43992773fc3e5ad5bb14496ca7162d5f16d1cab43aecef8451c03721f3fcb477510993ca7677353f312a6fe3f6e7ac38a4b611cb2cff163396aa9273c0b0f87156ea4f34614e4103a790e4da64a2be4134cfd6717818aae7969fdf707a4dace9c93b8a3391c35a7999563e6a25a51fa7fff4e91d2d99f2e69935e383b66868f7709d7db1d3b1d0ceee4937d4bbd94c500d64568708eb8a33551fee52e5ab7a31ac4b5fc239bb6d)
(pk 9 29 0x83afa5b3ff5dbeb39a42ac6ebee48ccc6b0f2b62ccf9e7d3933dbcdff503fac8f3fc8cda7feeb08bd523aa7ed1da0c468cd4ebed20f0da22a27ffed3fc071d876b7a1a6d69099ff76fa82f541a6b08ce8f5a3d43c076109e58da75935cd78df72eb7d2585bd50d2d1db4a0dfc07e58677583ccc5ee0e2d7a4fbd5de27fde9c224f372551b80ba22b747ad76e4b4ce66596d1b416fa5515b7dc9ad2f754c7945fc2f172c22b3fe3715332d3f89fed07245f511cb6a4a791edf09aec2cb4ffc37be9a75e7f925d6fe099fdbe7513ad25a33cb1cdd878ff0d32e0c4b3eee57ceb4f932c99e6d7049a55afbbc5ea8d6fbe8cf722c66ea2fa58da3cc7fbb8eefa6326699cbeaf117cdb1e337d17a5ebc5f77893c0333b4d1e91c264b7b03d5f8473d636a32bf2c36c15a39930c0b5a17edecf1d92df4ab27a68bf0d1e3e14f87b305aaabceec26d87))
(br 126
(pk 8 37 0x33c639eced569178c64fa8a0d2e141243f5ffcae36878daf67702b0a0f432b9df3c7452c700662098725d0e2636af9f50ce25f63bffaa6553bc9812b409eb06c8737e5592cee934317bac85058e5a0defaec3106ded3985d1ace86bb2fa4c58c7a283b3c5e1f19b7eadceffb7c51fa4f85d76973db1c28572667ef8f6cf7d0bd6c6d1325c3c7fe1a25ded7c85c8123e25b48521ebb7f99edf43b1c1b2d2ad1abb0fa4a1be859095188057325450e83908dcae2f10ffa7d933b40fdf0f968b6ec1bcb2edf40f49b975)
(br 158
(pk 4 10 0x65330f0521098675276b6a7b2c12af)
(br 175
(pk 8 25 0xd73f39856d26919d4bed204db56f4d03e19984c8c6614ae75671b4befe36bfd887ed12dbaa7d4232a4dd8ac6741aa6379719c9a126fad05e2cda0bdf099fe82460a427f02d9e48acb69f0744fd5b6d2cd269097d4fa5814588ec9fe2f3a8273ccf7343ff9e143fa5c9196ecff12e18bdc905aa91d848c56cf09908247c493fcfec772736f9d4543e2f5d97fac1b)
(pk 9 31 0xc41e1e6772b93f5f03e8b4a5cf62ac77d6fb08ceda29f5ba6b7dfe434607f59d484141b0481c57105dbce6bf672d2062f365d1a0f0a7ed98cf9e5a3f60f0a670cb2ffcaf132c828aa5eebb4683638849f3db71fda08a837cd0b4e0b735daa9336f896f1944be7965b8227f321d1ced71154b6fac90cbdb4fabb02b8a79823896c58e1d3b8cb39622c54e6eb28f5e0db7f124218996161836bb1b52e0f517a9b996b60c37b856703f2ccb132a9673c3ad1d97242758e295e2dba75d8758ed5088adca3485065a168bcb12f3d52678c51b69053cc1b05a7ecdc442543354b965a0dcc0b44efd3e1ca7ffb4bdc5e6b3ef5874fa9f8b65921792496a906d9d450d67825a44b6d3fcba73a97dfccf209895ce6df615d97cda0b7f0a6eaa99cb3d525e4b04e988cbb4d24d88ab7cfe7517))))))))
(br 180
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 210
(br 98
(br 157
(pk 8 25 0x47cba5924ec847bef3ba88fdcb8c30cf6a2e6bed5b62df6389e566fa524dd3bc447faf954975dd27795c1eb792b7c0f1303dcd6e414277d7b51aad0970d2e550790953bdd45f17e3cb782cb9544ba2bcd379fe0f2b882157ede114915b4b9df70ebe8fb2baf307bf9846ffeba8adfd433bbb3529045c3fbff7c415f3a85caa7b426741e5a86571592b9cff3ab9ab7213bb7d0545f7bc3afd18c797e78895b829fe10a7c79fcea355fbb)
(br 161
(pk 8 26 0x5bc59fcc4ab5e0b39d21321734565be112ddca277ba755d944741b01b57d1ef41d9e2a5129ccf92009b8a59d01c371305e90039eab0962ca99e8442c32669af10dda5005a456830de62172a9fc2b3f90836555daf3ab3c2817a5294906c2d940d8035e190de0350695fa647641ea5cc820dd1edf8092d84bce2d85c03f79972482f60b8ec44845de97f059784b82ca5d9ed897492960de799e0f2d5d33dfdd457878ac1b49735f)
(pk 9 35 0x176af5d1d8bc852426c27b1ebee2b0bec5a47ac2df4935e78be374b06c7bef2b8c5742807d780b3c7347a5ff77589292ee3912df615b846d8844af5d835f27d9f9774c809ec639e0b6517c92e9f649034164795f2e25c05be2cca2f9224cbb4a6f5e617cf2dcfb2a574e437d99e4b1d0a4af16faf8cab5e6bacf7f23c2c23806df159943a7367b09ed8e2f771a64dd9fb24e36c485d74f7de35a08fb7c68f0dee8bc2e35e132987e8ca0ac2fb9dce66bcf185cc595667a3cc2e6650125cc2e6115e67d42cf24b29cd9f85d2c973ddd9cd25cac74e0f5d8fb0095c2ecf41f4afb9348c6bded0e62c737c63efea3dc896d341f3caf0f3ef783600ba985acfe773d96c30368f7780129636825a7706d1ee6175d9d59e3212f3c1b19a29690663d5e5a0bde6835517c03d7cf93d69498642657cb625a160daec9e7f2a9525d9e0ebf8e5ac17a4ca4f0b8c07eadc3bd2dce74df770967b0784c85cb485dce1bc524f1d8bdbf844be79fddea90a708c996ea5d863f952d57a5)))
(br 74
(br 161
(pk 8 22 0x6e05d92c879497e038290906aa2a888ac3f95c8d9c80e0f3a84d5b25e934b9896540fcf734971c4e744260f778c518bd755eb2756d04c16ef49f23648f063d3903cffa42af638b68dbf112d5c16f8e7945ba7178f7be751d8ad6c1bcfe754296892b9cb5ea3182e6814b193d2723d779ea82113fdd07b745eeb77b318853bcba14ee57251d8bc7a6eb706c15e94b037be37c447662f54babda44acc1b5b92c7f822597e03a6f422b7b00476770501ce2d3a1e9897836737bd040397e558bc1b7fcf01f2e3bb3db41b735f)
(br 163
(pk 7 23 0x9c975d4f50d8abcdeee65c39979bc726f11ce7987bee0b4a01b7c9742570049bd7e1e98af9a74be29df631d211b0587c15e60f487ff721cf0e70cec3997334184cea1bc525731579581eb4861409a8a0b8a0cb4520a4232e7)
(br 187
(pk 6 26 0x46dbdc732eeb198b73454577426571ca78dcbb5e5dc71fe520d9a6cf1556e18ec86fe67851e99fce8339c24b453)
(pk 9 32 0x5e9e0244dde7f3d86e2b737a7e7f9c4ff9eb8a1301c3793469422df4157852c43fd78b222678bfd06aeb69de29c4b2b359e28c46c239e2e35f2b7beef6799ebf1214a0659e274d7ce8b4df115aeb3a95beef3d8f4be113b9b99e87044a13afe523fbe3098dcfbcde3347b8ac4a52d305efa78027b12af9ad052c33d7dfcf614b7fe97e7162e40a52a1d9636c4bd485470259a0ade3d41fbc525b7c1784bdaf158941310ba9f7510b89ed5f0667b7d5e6604a3e71ed9e5a86149bc0b0deada4c26122b1e92cfa841b3db7c4a092ddf121f5461ec133d5cc44b3172027da9e32af0501971b25f8889e9bd7ccf3ed5472e704b98f6929c55b4def541ee9773c6edeefa44adeb72ef78ffbe20db23353795f52423725dc4aa828c4a524f39879ed2fbad89677593319a311f79d4c4574f4341188517c17ef12d951de2b9c5f7f332a95ee12d3e0a4bcf10bf6f77c1a4de7fbccef5f8bfea2ac66cc8500c3bb9eaf39c247b5fcf47fc18418ecbf5be099eeaf4e5515bed8297c9f7412514ab47749812af4b8515a897dcc66230acffd077aade4f7d2addb22904e0a185ee69bdbe4b1bb96d))))
(br 161
(br 173
(pk 7 25 0x17eda6517cc536a3f216138acbaccd9d3baea515cec4bd71b4a894bf1ebf8289648925fade03507e1bf74e7f36aca3c2e57fd857484a7b1bab6275b5a5251fb0ac999cc6fc59c956f8bad0414bc2f214628d8b190bcc47a5596a3f0e9cccd8504548c15743c1b)
(pk 9 33 0xfb61e4b89d098be7fc85a65f1b0383f3a9fb36ded8bee40f59a22038abd46d5f8acf8cfe9e047f6275ea2a3d09c9257ec3d6d0a9eef53edc973574d333f08d8b9253ce6228345657bb032cd1fce7a746687155b0342772c4f9bcb42f87c18bf13af5418af8a2fd54b22549710e2a6f4185d893da3d06bc53b4eaa9190260d9b43c2fb7be32e9eb03045ece46d169c13f760795278ac09fed681e846d278ed7e3f83c966f3033680d158ec9e5a9bd54b306f504f2c31af151917183344192365fb2c1e11b4a09b69945fd6e4fb428dbc3c2f71592c26f51d95d1e5bc5c8f4f24b28977b8aeb4514a323d06cfd99852fc0f675072cad8641b1e82c19b95e72926506cf657052ce59761e2591b7c2dd69e1ee481b0f5dc79eaaa1b951fc9eda523a81e055d9d64dd665823fa5a482ecba231667a7016083d9dbb3292d856f7a8b05bacca0a8f512f169cd78ca16945a7736b0a0a8bd6ee9))
(br 163
(pk 8 31 0x1e85e47ba99ae98e2c822f139b1c3a172e653335b923c07bb18efb09856879f518622dbb0b3591cbb0bd4bf39098e67adf29258362d0a0b0f63d26f509999bac2720b0c5f06c06b4a6f5da4c14524686fbf717cec723d1ce1d79f71e9595c84320442bd26572df237a85add763d1f5cb99650864b411d1b2fa2742d379da0da3c3cb3cd34dec2b661c537b71e06425f8ef3c331f31d8899a432b24ad926b6fff52fd37e7853aaf05e129d188f3a2e3932b7a62334f5d10984e8265c5fe7ac30f33e4fa0e28cb9e9fb3b33c5441e837718263b1b97e46c5c71e41da73cc371930dd976be39f897706572bd0a5)
(br 165
(br 129
(pk 4 9 0x23d05be7b32919259ae8e6325f)
(br 119
(pk 8 30 0xfe591287fb5ea1b8c92c560a017ea0b7c266e437fb1dd7179188d286fea3fd89112a66f3eeccff243fd250e9f7edea83ade2b6982d795486bf044fef62c88887e3dd378a5071bbd585f6dbe4b5f21954378f4f03238d238ad5bb2d3389acaa294de49479ac52bedfb7f97e86a97d625be667f3babc17ac4bc95bc524f0988d97c1e4383e93ae4a34a7169a5eefa11f3251f3a7b11bb97e2e3a924b112af112c8e3d0e9f7cd66e9d2c4abe47c17c50d8492fa140a1955693d50c07054917ecb311ff414e3cf)
(pk 8 29 0x1f4da66465f3090cb8cd14829499b5bf8f0b8becf7f1069fefaf92fe4954cfd2338a56734742e33d3d7cda05727e85954be3d2b85d0c9e3e3fa5f0bcf8f1b4aa0f2f86f1e6682cf197df42ecd88fe7592d1e42adb1e8be859b77c9f85a5ebcc705a33d90bee556167be8269e8f0b8c9d6059fd2617fb889372fcd9add3a335b12a38ab3d8ad47ce9d7a615d78740185a5be256dba73587485f1c27737db40ad5b3ff1fe3db15e79fcad89957ee7df7b89d02f3e19d666832d9a8ceef88f6c9b68f56ed321b21473f7d7cfa198f694a7b427df6c9e274b35b3f97e05acf5b3a0385f3d28166fd2898ff4f3217c51b49ccf6c725d5e6b39a8b0fd32b4d891eb7cbe0a828f2f)))
(pk 9 29 0x3eb14192abc930556d258496f5ba091d77c07fb51866c784c84219edade92fe259d8bd6e6f75f9541d698ff7f7734f7cba5d0a25d17a7665cd31751fe2e153b2ec0cba5e172abeedf4de2b1e106ef92c6f5f692553ae2e97674cd0c54ee3b231feade14a3a912b74791ec6c88f37d2afcea844783b44ff7a97efb8f6fedee83bed20963c3ee93cccba1482965be15fcf0ecbb9efb6df0e95c9ea20ad242135b8255ebb5a0de4805cf56c27cae931509aaa19fd8b0b7dea0daede9cff56c873786f7b667bef7da4f844e2833fa305c8e51df01d9969bda929312f5b679aea1be28f41b4d2683bda11492bfa9ea263d4a01a0d99a106e9414c4b50c627a25dd63c373f9686fe2c11f7f690a789e5238a3cff988f9b12221208d78c831cf06da4a25ec78f5d824548bc4ebd456970996966a6f49adc7a836d6651ebc47c9a7c8fd325d878dfaf97ee665))))))
(br 90
(br 173
(br 157
(pk 8 31 0x2491a188f7cee83bee7fe94c4aa33c579c90a27f7598159484be08b696ea0e56d18bf6efae759210edbcee5bc296f86988e2cd79bf85fbafa46a286908280e05d281a378be37ceebe0346ea266974a76be918ab0d9bcba5f6157e2115437ac9fcd65fbbdfb35df1337c6be46ae12d80bd7f67d7f7398dbc6e4bc7984a88f7c5559a1bced3b8ab7992508df56df1739561d3bfed945583bbdf723ddebe862fab9757e518d3f665234a75b8c06a480414bf3f6aa372bfc66619fc62e350dfb5c29710a343739988eea3cc5266f4b)
(pk 9 37 0x3fdd30375a3c27df10535d2e4b12fbdc8fe2c7c774e4bcc23a0b6fc683de49542ed462ae279aafc922b19b9d217e8be3b78eeef17ddf4485642d346a5462ca317c5f733b7cd5ffc818a8ecb4b35ce2f1cdd4de7f28f79fb37461d9f188f6719d896f7f6063146970a317132908aa3648071bc01fd3bda421be1a9bc674d2fc0bd2f24297eb788f979bc97a24de5fadefe17a69086f32af8a2e77c0ba7e8fb774bf3ee15a5ce3d478ee184fd9e92980ecc52ddd339bf2eb961259766f217caa9740d5f6df233f8c8361d75b2b62d1903003277cd60c5ba6fdb789242cb5071e95c6e775dbdb738e5ffbbccc71676e32f83d5f044be39379d6df741cadeaaf6d75bedc621fb74e777c7f68680d24c51c598e9cad9c5ff97c3db7722b2b6ce577f21b818f8eb6467fefb8b8a9ad8d57d0d33cde17f7cec0b9f97c073f8de08c6e036b7fb37e171f746fb611bed81886d6e0d5ed88351971acd2b6fb8dd819719ac2f798ada3ef7c4bf6473a31da6f6756e6b9dd85f57406f46aa37e2f665c9877c56c05c400a3b788d4e00b57c4582c5c96ef1912e0cdda21bc771e03cfeda32c8cc311b29aab79550a5))
(br 187
(pk 7 19 0x7286171d8a929fcd5ceef21b689e7239862f0c986b70cfe6d41c555b337ab88fe263bba1aaec9af2e82dadd96f430ded50b9fc2857161939298360c9fc156924bebed07158a64a0d9682b286a2d5e0d84cee3d394d)
(br 103
(pk 7 22 0x127f6099b400b6dbd9cbf19f78daca33f1446aa255d918f4ca9e12db5088c6447ef8e842db1a1098529aee75bac96a35748ccc1b67fa30be8cfdc6accbffa34ae1d5d988b0bbbb6f5f07a763d32be70badeafe5a0d92c6e8d23331ed85f2625f3392130b3b90a5e186d62fa971e995ce16425ab219354d)
(br 201
(pk 9 30 0x67192115837f59e259a666a5a86fd9f5be8646626a6a8f738c19441b478c86b87f5e65922de193541aac3447b197b89662af332cd46aeea44fe8b7c76bb41ae968e2179d2ac7a862be7ece80ebb5d2f3290a52bd7e2ab38964bd4553b13edeb7098e61a335be2e71e828ab24a51c68774ae255a058f2106c3a3ed9252966a18747a0a6286b9af10a6aeec8231ee8d3598b3aec4685555b4ba1b3c4b34af5f9966f13cdfbae729d9d214977be9950c146ab39cb15f056c5ff4e324bf0997c04068763789b3790925c994932e3bb577b6847b68da155ea2669bcfdc198896bf24863b4d2b83285762792b53287a3dcd4264d0ee1a4272a241803ef46623ec935528c9aa4d3319a83f11a51bcadaea8cde2314d37b2b3bd9be9773bbd0d41a3c2c157646c0cd417b54a1ed34d53d1a5a1917)
(pk 9 43 0xe2bccfa13b789d158f51e86aecfa32e741c760d96f5db6894a67ec08e7ea36ef5dade9414d7192cc78f4a63b678b0341a6f88d7400fee7e8f1ee4b853f7aae4ee274763ae7edf611d836baaa04744dac2bbfb7316c8f651f5c8ec2cdae706d767582d2a33f7f2778beddef6be25dad9fd76f5fdb906cef6d47d1b2779ec92e9d716df5cbe4324f7dc4e8f7738a66de3d1daeec8364b3b988abbe2cb6aecc5accf316654786f09de600d3fdbe1a5f85c44514a56ede3d052a84d1e6519ca6172fda87f7102e4adcf6094464af312ef73f77d954b34beca686bea3738ec7a0b6364bf4185ebc1714c406b7bcd764a1a5fb3469de2abbcfbbe6abb2593c931ee706ccc67650b9b44402be2afc64b9b432672acde3f6ceb79fddefbafb7d37caae45519330b572c864dfba16573532a685eb20d91825b9110c9ae2f73be375b3216460dfd02366bc5f9cb305d65e2ade6a665fa7a347f1d99acbea5cca0a0106c9ebe08a68bbdf77be99abdce4d25be36d4233ad1c988592c3)))))
(br 132
(pk 8 32 0x47bd8e4f9921472fec23db105dd9f6dee4ae0184d45ce1d25329d5dea3ae90a19db46b9abb3115b1c977b6d02c19527d9248f0abb2a95c37a0c76655bcfe29e90dc7aef3891b6f0dd9c225bcfb1fdec66af326f65178027cb3c79dee47301dcd3da35f324a38e60285a84b6d310b2ab55f4228b6d22f32a6862ef72311677258cf172fda1ee9c9262c0c950df594849a734e6da054de62fe39b37de615db49bcdc22fd9fce276339b436bfbbd2efba58ff0c7f16bcc169a36a5b784b971dbb62f06f3c0118e78f401ba8667b3b3abb29c073d829b46d3db29db1733c2e0ce2e7cbb90b17b1c026501a6abf84bcf6d06f2618c39fed1ca6a6f14fc60d79e4d614b2506c2e16837c8a6921d5d95)
(pk 9 32 0xd297191f62f6f99411e332eaaad86f6a8325edf2132e7969fdde0d852054bb3b4968a3f5bf8f973987576359345b20d63fb2cd216fa6f5e62f72358312d27c2f75d3b1dee5f2a90e8fbc72a59438b91cfec1b7f0580d19922a9ca68c4d60dbd85c21161526e2f6a720ace54bf816fe3a00d1c83464fd954451a3ec9f9ff482ed2b45aee29e28fdcfbc1baf064308c89d7c65ae68dc5be7e837fa62151a3fe784cca77269ee184f376130b7caa6a41a55174691a779e7d6fb5a1944bccfb716fd35e46e7416378d5a44cd326359452d2e86b73bbd8d585094594bb769405b3909952934c4a867d4c7934526a972ed94bb9254cdea200a1003069567e54d1cd3aee5bdfd06250d61b76a3896bb3f9543fe79da1846497d9ed8bcced0751089fddc317c6df09a1c96506e1346c9089cca7f6224ed2dea3be356c2229fd9cc0d0a2979eba01ae66bef11f44ca17694305756d)))))))))))
(br 127
(br 157
(br 115
(pk 9 28 0xc22734d0e466dca5f9c42f0bbfc564d9abd81de521dedfc612702e4f6e9b26daaa5a684c2260edfabd85d9967c7fe6ca77cf7e40a1896d74708da8d73e4536ce27f40f784eee4367d85f2c73f874d661489b64501d0293213fa5a8fce613bf9ce74fedd9930aac1e1d393d8bdcc96766b8a50203aa45e1775c23b3e2b4363b32130e8fff548bbf739c9dd4777a1d28b4ba5a725b8092c3078e53596911ef3e03486db7b45b9280bf8e5ac7fa984b4a72f5665962767d142baa6cf9b6fe4d1128ec2e62d15a6d22cf9eddc4b822180955224d15bda111e914969b0bc75de63209ec7aa398caef5cf803f27af38c62e0acdd6f7b5f6dcea9954224f2ba9f51f0896947b25aa663271ab9b5ad4c70e83b049e9b08a44ae41e56649bcf98f848cffe824ea7c1d0dd2fc8fbe115d1b183b47187d40fc31a33569a8eba1d6b2e8776ee725489addc13abad29fbf5f)
(br 169
(br 121
(pk 8 25 0x117ee3d00a0aa8f46ec75b8cf9cee3959a461c2ade2687887d5ab99f2688d9ac3395c87f056b3bb9c7d8ff0d471784f6ef939610b8e6cb1936d72b6276da4c3b154fa6e059b4ba79ae6a354d13a44db20934a863a780bb4d59aab855c52c49a9c6aca767caff4dc6bf2e9876076d601919aa4eb76605c74985537f635bb47a5bbd8cdf526911e9ed6f04d333605a93bf7e4319a78ccdcee2b39178984e971ae7fd2cae31c98acfe23662bb936d027b3e5a8f6a7cfbc335cdb2aa4c9a77ba17acb089d74f61aefed5c3409a9dc6aaf040a46ba13269ed157c0a33e75b922d7149b6722f73)
(br 146
(pk 8 28 0x9d044d67cae4aeba4f8e33194f0dce15bd3a4cee22bd9a81db1b830c3b4d250187727c3b41111efe21ed9df9ca766593d853149dacedce7b84e4d67cbc49864ab486592734f3e5a53b9e6c0bb56cea4838453b082e3827415d53e9729dd73b40715fec00cec2ebdb4195d2e9366c209ced26e7f682798a3eed605661348db8cd29056ed55bc7a132bfa9ea69c13253ee82f53d49df101acf9f7f93b0054e22099b63d4554964030d15d0d045f914366c09f380e9227159294e6b43771dcc286971d19749f0c46c6ed3e57db7c6d541934567695613dba4426575bc7a6335dcec22f6396fd)
(pk 9 29 0x7a778bee4eeb7b22a5d2739f083c961797dcc77e16b81eb42f11bb183d6f35d28f5b26b92e441eefe11a79ca4b0afb693ec27623926ad6b3ed326873f2b3139c98f659f35683568f6e9644c7a89c16ea0e137d5bac81649b82ed70bfca9bc7a4d4935dcc3b913bc63464ddb87614fa6e7f51c5611cd9693934e539ba6392fae396b3d952e6259ae022fb4673662f99912d31bbe9cddf65ff0e7de5f6dc31fe196a5ceeb71eafae2b32ef13b12cf8ed8ba44d72ace6fa2fa580d13d147fd32684d266dc1118b7a3d584b9bef115ccfe13d912f4c17011192db613b88c774f525a5103de2d733341c5eb27bad8c648fac321923dbd5b3fb552ef68e6b2829e5bbda37f91e934562365d6d977d5221ba2929ab5abe1372248af9cc0700a5b3e4af92d6bb5)))
(br 205
(br 61
(pk 8 24 0x39d1b0f78be3ae62a259388dac46947cb9aacef152fe990c282ecc1ba582934973a2377179ee1a4a0df1a446e0f4b9ec5ad48a0135c9a4a2fb703cd494470c15222f77d91a8a9a795507088f51958b494148b7422852526adc1e4b721392dab31fd1ab46ba9b7d7282c381b9cd2cb273673f19dd0ae764e3935861efe300b5c5ec4079e9e1b9cee7141caeccbf228446e4336cc56f41cd717fd1ea4497bf)
(pk 9 29 0x3e4b70fed673e73d5ed1b12ce9566b8a8bce4039cec6624e2f80e4b312acc66b8b854c47486942a73728c6c4f1b3e3980b124acc3979d196bb8f633e7ba12fe4d6312717aefd698c61d3edb8e7ffcab31178d4d7273b9ec549577088d0eb7225d72513be31fdac86d42fde1f61926ccee55877e4636ef51345774275a4331e107bea66d466e608a509ce7bec90cf509c76d5335b9227f1eef8c14b2664e22a9356be77045037c4b77b17c4cd5f29cbf989f367a73387f28da622c18fcd99b96e0a9b3b9ed89684ee7624d717a6d22bbf7bf05c540037b87df8050e72ce803452d6677ff4725e67df429352e6b0b9a8abaecdf2872d17a8e27e725224d709fbd026d9473ee019395486139a84fdfae9ee3d7d7a84cdf34acc27e777894cd69cf0e4313b9460b8e89b469651ca3b3e4e4a3df38ed039544bef3bfb22501624d72ad236e25bbf10f9dcc67f43dc9d2213b909dae7d2301245a8be5e0eb9df47b89d26efee9cb0ec71b))
(br 196
(br 61
(pk 7 20 0x1a8782a372c7e768e189f26d321fd051aa11e92d3e585d2c05259ee772513b3efbf990ce61eefe0f59ef21e3ae8ff31b9526d52f9ed7f2790d1596b4f69ce44913951b4dce23c2fa5ab790bbcff0e45b1aa44c7fb0b83c7a0ab767ceeef7caeb5c4f5d2305253ba45363d5bfbf)
(pk 9 31 0x2bb4cf2afb5bcd71150dda4b489a85c6aaa25d992c7bbd4d482efeebee173712e6c7b02916ea6d0c9b6b9686202964da32a77d88c664563cabe2f81453e3596f46030eafc126975562dcf7fa9303f324af52ee388d680a444f64bc8cae910eb1cf60fe03caccd5ed1519a990bccec5738c7e9dce50bee59fbe80a5929628a6589389497ea5916609dd89fc7f4bcf9536b9048c942a8a7f3ba4401f5efc91bec4b0c65ffd9f6c8f56f5f7ab7a9ae43a9997df9dcab3604e561b2cd4d712cd60bbf5a25ac8be8a4a3951b9d98efd368c9cf6e64559b8b79ffda8655828dddfe7ff3f91afde636011fcbe966b9cfde0f6169addcc860a771abba024a27778b58c276b86b9f49be58ee709bebbd9d3b96adc9514416a9612db9e10e70c037d83ab73b8289df22ec3824be52c896d5844e8486c26a8c6a7ff1bded4b84c413b6b54c569242c2772acd86ef52d72f7ff102b94bf48afb5bc26d30bb5672b18d7e2c29b87))
(br 223
(pk 8 21 0x77e4a5b4f95cb5ca0a8736c9c8eea6cd712b55b909dfc33bf4cef5941c243fd1de462e960ab50444e0ab577e957da184ea396cd9ea5bca4b4677ff42b9acfa9a6a1b69a549c82f6c42ca5394325a34d8dcc4ab050e9ddca2a024092c37e9763f4ee77e4e49d912f3e63188eb09db3bf1725a7c5f13b5fe4b721af9daa383dde3bdaf84f1bf31a9e99b1b31590573)
(pk 9 33 0xcfbe26e1fc9edb733e58c25d4dae451cdff6999f25fe2f8c072513a1aebbc29d3fe76c8ad42afafdf7e1f296336acb27a6f699aee605ca9ff827b1fc3cc67defcee4a0dcb496826351fe585f49d7413eff69f231efd470e9aeba4b2280e3fb99da77effbbf1b35646f89e32d2286db103b860f46427b54ceeb7bd7bf2d35d757c1776b4dde7cbf84e117e5ad2cf9730a89f08eda6f3fec6d579477ff24a86fa3d3b8dcd5b10c4a9f1734b1aa1f790e5f7b21b95d3fea70c70df98bff2fd82ec487df9f2cb5390f4c135a3be180efccc5dfbb8c5ccd8cf92a782a0423b1cf68cd44f5af50de316af546fd8ef895689548a9eadf1a9f2ac0349bee64464a6a2e1d3bf7d3ed8ab7a6d8e5af5c267c94a926fbf90a9b66e3b9185e08e536d225bab7e6451bafb47ef8d9f66312531a9cfcc890b87cd8addea5aa947ecca09e37c78d9ff01dde1ff7af7e6d92b4daa3fcb8c60ae437cb21c89a947cf8b79c868b7405f898b9d9))))))
(br 163
(br 161
(br 146
(pk 8 36 0xb293e3b5f4f46ab6630f115a04ae2fa111ea97e1507493e4f467220f7b47ec3edc0bea671f2675f8641d22a0ab30160b54bf7aa48ac54afa4cec41567d62110d1875aa674931a0e571e8ab5cd87b2dd9ac92e7adee6af3a921d3c883d18aa6d4fa1a0e42d21d75a5613aceb27e7c021d410dd36a9bff95c950786eba05877cb46302f713562e6e025c64186b2438682f0137e9fdeeeb1994608cd606b715bad0734de8533ab7eb984878d95186ca08dc02d2675b8881ec4d26fbe2b2d569bd2b8a62b33a4a5c836e5ace98baf366a823cda3055659d9d4ba897edf758293d24b323022c1b)
(br 170
(pk 8 30 0xbc626b976fb550d2bc17781f9707cbc2f7435aa571669bd123056e632aba1e83f4522fb657057318fb40b2fc20f927dcd190462913b678de9c7b63edf00d9f7b4ae170756868c68df2f55e92878b0a4b54fb2f4c2d23f0e5e92e92d5488a9cdea469622208b6f905cc0320d99182cdfe120c788970ef5356f47e6eb85f062cae3dd2ba05e1514a5eb08bdd701a03f78779780f0574e669f54390e7301a03decfcdc2f0b0bf7c832eeba1d8575de439521d2e99d6339780acd0d1929f5ef7a1bfcb086fea0bd2b71281c03f79059f6add25c5ee617ef45ff9b1524f9633d453ebd9)
(br 186
(br 58
(pk 7 19 0x35c17e65e33c09567e7845945852c574230fdda5f254899a9c168ba37146b027174e74338b7c95058bf45bef917a35d09e25f33730d62e4b19c123f468d00ce6f61b8a70f77c7c15022f1c251436b28b5c6bfc8a7670bf05eccc546bb96dcc4dcfcc6637de2fb36742d1db8c4a8b4864964a87367b5c55d4385b3644a1edc54e7a62597c4a8414ccd607)
(pk 9 23 0x2b6608b216f705db92a1923d6594f67433c16a8f59d435c5626925fb4eb038c49683a192bd82cf7bf9f37cf8c43ab3570c58be6cc92874961bc7a83407239b3e31f0a2b22da5be3d051b82edcd737dec606f6e78a31718df9f37cc4ed256743a17636f89981c3ebe81a9eb43167b7c874965388c5c7bdf6999fc480e1ebac0766232a34bac5b10fb0d8a19fdf27a892cd3f9cd9998d951365eeb258f41ed5335e7f18be3ec2b247de3315234143bbd843b74df3da1a4414dee039f29e5a91212dfbd0c968c17eb3acbf1a2de04ffc5aa39d21a333b7da6c4b48628b08d9ca82a2c3ec46751dd2899dd6f921e0d1ab76918bd946c3a8d6937e535d01d989654ef8f4ab7ca44f6b211cc574d3de6fb3906073e38dc2c6230b357de86eb0bedccfaa702e5b181e7de36360b2b92c7a86fcc6e7fe1bc8e6cfcf127781c5ba43e769715895b8f5223e6861f078ad664cfb573659038cfaad2be0f73))
(br 202
(br 96
(pk 8 32 0x209bf010fa190b4c3a7b1d99d7dd616d20b004d67b8a90b0bae5c27e7c0d288ccf7173ac2d688d8c1e83e15d60d98cf7432bdc53ac2fbc45bf11681c826bef00f6e3588d9fc9f2e61e95d0c3efdb4b55de2f8be5d6ef28e77ae4a3bd192e2ded4917c7c3a03407399097814e020393d9908cf3a733199cd5373ddde0dbacf631e125432b8bdf3628be0d3bda374603b311b98c475f133f6ea7c83f20b6707d682d8c27b32b99cb4c7745bd60d87aa2946fd2fd9a23758022cbc66730beb94c1191)
(br 90
(pk 8 29 0x5b8c56e17674531883e0d999f8714f8b8a8e291f096c4d3a311e167ca281d211c1b7588568a240ad25cfd1acf85c583da267210b2ac7137e17c211cc74c4b3393ca93f31f9178c6e8fde9d418dda61c7c57dbe5a2ad2a22fef0df4b1f05ff66f9ee1799cddf1118f7be67613153896d63325addf16e308e16cf12fdfb013acb4c5fb831063ec59883e8d27c15b8d745e5312e4be4cd09f8fb7daa964f67c7b90a1d066fef775be4150c7abad39b)
(pk 9 30 0x1ac1f41a5f9daa2fd95b833f3d26200cab5f26f78c227e74720c28b16e5f0d1182cddf6caebac4ad09e141e41918c688a8582cdc83a40b0223f899c42ae3e05ba29e1b30cd07bb12f82e147c8284ae2a926743616f9e8c42cb45ec2420bcf30549f1bc547236462f21119c63e838c4f4541fba14b0301a92a3aa5378a62a9f8e8be2f8d3383de08ce2d0786348b17fc40c517bee20bd6e2f4c6273156f96b0fc902621126e09262c17f10bf4b4c542fdf20fcf588d28e233ef7398a8e2842d25532fc418b01af8ce6465f4d88dbef8844ce835120b30591aad84fce8e23fb7379f98be69ca47c571b97d68bfd61ea5c84829a2b49398505829dc20b0d2c2bf5c38360333f418c74b320ff319b480eef1769b7c6629c2aa513146e6b6f857bdde2f88fdabb380f16b77b422a9829ec85f12fdc428b30f759e8df3991828bcce7b8c8ce460862d3058bbac55230618361ebbce618b3b88f69e488525f485464019bf2341cf70d2c35a8e97f238902824f1642eb5b9f)))
(pk 7 21 0x1e29b102bead8b4bbbd9d0f2b8d74f3715cae34c5d60043f3a575e62f15b0e9078b4afc945a0e22cd6a304ae467b41cdc5b852d2483420d9b92df1a05dec0d6e73691d9c50721491586e8d15a4b30a7c63219af87bc19e840af90adf50281b8b0107a49982f48027b94c9ce0b08fb006c803a63d0f6c501e19ea67fe391)))))
(br 135
(pk 0 0 0x0)
(br 147
(pk 8 32 0x17cdcae13ece8628476103d3f552523df912616d87c326ab0a286ec32e8725922568d07390e97a462a53a8b4c27d37bd3ab69710f0306d52ca79fea992fdfa48641f77f2245079457a2f6a83cce455ba5dc92fa45815a1c5837a1cff496d9eb2e4f07e44bef98125dc8575330a283d8eefd09028351615e9b6c71e8dc564f0c915f988c3c3ed2ad8ecf5971541d0ed30e92c85ec0ac7d7a2af69bf63bd3b49eddfc0f590e177a775cdf8062f2fdf1a6f67ccded7a8f5aad58edd68315124593c43366b1b63f020f0ad1b4b1dbfde2f51b7ddeeb33159df9edd06f2e7dd9dea0f5ec3)
(br 119
(pk 7 27 0x41c11ffc0337089183fbf7c4567c6f48386175f41dca636a9fffe852cb3a44592a67a53538570692279eebedca93e4ba0bd3c1dd61591754292f0c83f13ffb380fc593d4972a1cb522fa936f9bac3e677c7ae6a8dc3140346a1c3e050f317b1569661aa8a86514d66fa93318c74da4a3d6f8b7dc88c22f7e67498211d0721cb8bf53489ca1da455be5e4d917bd9d61)
(br 115
(pk 6 25 0x6121c02efd23064f54dd70584a291538ce961dfc0b5d68dbf51afa524c2e6eb8b3aded6e5701e37a4f77c085dd618a3d5b90b91ae1e5f2343)
(br 149
(pk 9 30 0x20c7d6522bd77e720a63ee53977ea72889953840acfa5ded05b16320daa6377e6fd85ed571195daafb84ce4569701d842e83ef3d8b1689ed65cc72f7ff231004a66378abd01cf673617ca5c74062b1936f9b561d77e6fdf2f4e634b9efac3ae6ded334f4b9cc3e7b0eb09c4c6b769339a5c89709f4f39acb54f6d2b7339c8518f7e07c584fbe5657a09f7e5a7141d6e72636133f2802574bb4874a84f17df4f8dca7c4f0fb11b9ffb4bbf3d18a0f949e6cf9cb7ad50a7562a5d8920d8ca205e50f84756319b8c76e3e6f52f55343c88b28b96482fbf7788631f3dfc5a5f20582dca6e6cd3db080eb306910dd36d2bed22b257133b6cf89783421e2f963815cd7ace723d2f395534b19c165edb0c6dd532d27a4ce46291730ba8897de6b0b73b0f14893cc4cfd1bd1517a8e010e629edc6d8094cf8e8869f974ce554d3f3ff510fa6cfb19d7a00d4c5ca980d72a8e29af4a362962f7fc429d2e76f4e627fe2659f2242672f8a8a48edb5a4562be354dc4e5494d81fe50183162f4b49e835c5299313958acfa6d45522d8c5ea096a88e34967c9ea3aa45f7ed7)
(pk 9 32 0x6239d500ca76751fa34f659730841588158c794221f26b375b4c29cc3a268f74b18c1e7e1ee0a75182d672ab6236cfa35ecfd4456231126a4fa0e5114dcc3ecc2874ae39f5b1cb6c9f7d50adca784d0071daafb6d2731357b47499ed22efd89fff9454ae6b0eb5c0292e7f04035b95d4fa199c51f33ff7c4ce932f8acb58ed2eb15391717a66872d411563b12f899da6b735c9685a7bc4214f050e3714e21a7d2ec48344d5ea9064f8838253b5d344dd241f8968214d1e2e4fa83a98e59c677ec9231617e09f203f05a50ecf98c5a6c546365350c3e7eebe5982970ca45ca8ce6a9c182dc8b702ef52214d6a398c54db0f16753417f5f27286d725c74cf88e0c8383de105885c721bd81411f8b8377ea2925f08854ba1aa60ed19b8ea77e42683be9ce085f0b8e876a9ece53c7b33ab90692b74685facbc62eb1da5c2e4d17c5e8c73c77a99cfaae2115b90e8469e9600163f4a735874f6970b856b89bde2a4b934f92f5e8ecffda4ce4bc935c96ef6ac1433d61)))))))
(br 175
(br 161
(br 115
(pk 8 31 0x17cd85d6f51c3a0f1de0bb9ef66c9ca3aa7ca31b63ea909c472594568eb059d38be736e4d57f3ac422c0451721f812f496017305c172725a4c1b7b1362b98f3e01693552cd60f05296f63192d3716c724b37a23b08ea906f4c258bd8c11c047fdc9364b6baa60fb6c8a7ff0bd20f9c608e03b9c8e18c0c58bc0739a7cffe408b731cc3c4bf91365ea3938c6f60de11364291d470f9da165b7a3de1548aff229bae0169059d7b9b875aa8106fbf1893576f0fb037c629f3b0093618b01c010f8edeac7f6d90a450d2c0f692d34e9f7c64b22f592dd61d43079c8b8e353e5741a1d6f5d00d9f498d3807e76f482e4c94c82ff1927448a03f7876c5847468eda9cfe0180e5f2734804111f09f698316a4a748867162786eb1c681efc866b77ef625a339c1)
(br 169
(pk 8 24 0x312bb4b5502c213fc84726a1c769321d3e0dd238ccbe7bc3318a6e75149a1d1905686fd0352b8a9777e6de15a110dfed953ce6b316a9ce1bc397881613b5716b5748172d5bcff8daca5a71569b08bdbd23b22b0be340aba5ca30f043b41c47268b7c8ed25731b9dab612f60f0c8134c3f788b047178e329d84ae039ed02f948a0b9891c8ce72726d885619ece6ab08cc455bd1556cffaacd783855a348bbcbc4d722b7bb48aa19c6058ba5c071d9ecd2bdd59ccbd7f3100423af518ab273bd149187037aaab6dbc2332f90f442a37548ec596f9756c87c2910ee1b548b04c26d8a5f1a45378073dc73bd3bf56bdb3bd155d2c1b)
(br 187
(pk 9 25 0x21cae8d54fbd2e8ade553300d2e6f7008bb3a2f4083c5b67565162632093882cee8c65a373b199d65782b78ed9d0ddcc73817c876b57c3fc11799c318a34967336c56e43985c74e8fd9d9337e6649d90ed24fe6b9cc522b5162414d1cc06399ffd3840e079c4b7b1798c0ac071f8a5ce4e1462816125950ecbd0a111ee2f6ab0bff98d646e572d43efc21eb6fb66f721cdd6a4d25dfe167d8d8d6f4e36d6f25d122b7bbbd9d0a80c9a932dfdfc1168571b91df98065be4ddfb7cc9a37e1f8d9be6962b20c8effe43e16ac27615ae73b03befe0a476adbe64b7398d45890e5bc37f26ef24ced84ddab825e4396f0fc1d52090404edaf31791523b54c68d73bbf6ac565aa3d6415bd2f0c1fc456f6acc6f4ee7fdaa6efc3ff7b6b7aca47bd165445e112fdab5bd0f05e9dce5331b77e6b3c666ebbd3b9d263456e0bbf6add7738f91fa5ac5158521fbc40a4788dc568215c8b)
(br 205
(br 61
(pk 8 23 0x22846db35c4bbd2d01a5fda70edc12d5e84caf98fbf0f7623acad4c1ba1ade45b15228398ec8db72235d31bbf02c15ecd82651472db1535d221f5eb984e236476fb64f36733b4bf2f771937bdc8ad5114db371ac9673b78dbada1c36c3c965462232ac6399ae13e3e8d29876db6b21c51ed87d0574d72cfe600ef4d54543f78962588a17ed8740b04139cc7cec1382a36243c148fd6d021da0e731392cf6816207c2dd0a5df8de18970e4139fbc6e86efc864b2a8ddce464e7b4080697ee9cc275d41ec8db138e896c61bad9b109b3454c6398796a1faf56312307dcc473641b2627ff8966e14e0e25ad0dede4187075ae2f09acdd7746fdab0f8ad6f41d8619ca34041b)
(br 52
(pk 8 22 0xe7028b0114ea6874689d5b0be4b23b1581a350e019b7e63d9981c0a8a02f7a156f399da873322bad880222b3415ed921bbc025459112583629a1a45426f99148900bbfda050b2c5171ed9ae860d804feed8a3d935ccced8718088decb27bad3bbc118241139b84cb98c565da05450dd642e542b75cff5b3be1db63b6139db6d80e011bb036a95506b7a6f1f10e4c9aebd910993daa6b7bae29bf6cf804bd0505d7e6c112a0fbb4826e14d043f74bd1bd4827daabd21548593526e700e238dec8fb6cd1a76c025ff917c3f221dad06fbf)
(pk 8 30 0x966e9b0968c633167dbf569d0e73bb68d156540b023125e1356629fc111a1d365e6bfc9530386266b2c2a39564546b78abac1b624d72f8086fde244fff25f77bac0166e61acc50fe41b2defc4b051600bbf2a8f97a371806156f2112e0fab1db7cb98e68a6ac8b0e54c1fd58db3dbab8225b5d0712e1c4b453561f41cd77377e4c896b43ed932db25a4537953b7b0346a1d0d5eb91c6932db2733b61d6ac966b7b46e1f3b4bd13d1cd73da08969bdc667c2fbf0e33faf5dfb55ed1bb346ab649f0ac45150e0d99f3db194c2687c582edeeb1cb982e0e5bd698c825eefc4b41391c65a8c1646734512e1c1b01a203fd614b4728d264d09e09ac01f78aa1dd)))
(br 196
(pk 9 28 0x155aa0f104f72d43bae6ad660e7fcfe9244b124b3990482141b010c6038417bea8ef14d6f497fdae6e81155084b294bade4227456fb683f09f759696f0f2aa6f0cd4c25b3e2d4385e53ab16fbd6b9b90c3413ed5858a865e2a0fc850d24efd575a285266f92a68476ada45e2a0fc537ec290a99b1de9ae371afde31ea9d724eb109cc174b5953bbc42c6e3ad5e889633ab2b6d5ad0dd1415d58a5df0fed0b50d06d075e83d534895cc5abfb41aeb18c159f7e4de4de02ef14895496299379aa4cab62f40896aeb787db46c6efc624b827330dd0ec7b63c48bd02a713d6c3a86fb6dc6b25f77bad74856f1bc45308e737b42c977a0095ddff78eac566ad69dfb5d0e3e1b92c4bc177e0b9ba495393e5767485628512e1bff8897fc6bc1cad95d748ce63b6364b4335cefc0e7fef4540a4b43ef1208c555642f7616f71b9195ca9c311809cc57e435eac23b196863d59ff879b)
(pk 9 27 0x437a9b2d3fe13ef93e30097eadb55cae918b4dc764b77edef073da359b93696517216db46922372a3341e183600704a24b6748574e602c0c071f3048527ddb41c296600b92a6f8dfc7fc48cc37f9efc37393fa6e1a05a589dae0dcece603af314de9142944b4a2e41b7589cf66afec6b395e9cd2c171a2b6f19fa2bccb35bddf6c1efd9ec76d514ade45152fe1c6b4b07aca1adeeb7a1d9935caef69c907ad8b09b789506cc6319724d98063df380ad638d0e8d56d3727c5966e611b3178456f56d7aeb1cdd19c9934b50e0d87336962175bd8b6040fb5c125f4c1d2dee70814462fb28d612291ae50423b2026b86ec6258f8bf0fc388d98b1199801169640c93ba6b9ec9a62ed3545605d58036f02b5c6ad98fac86e8a0db9d10965f829b3ae051a51e71e3662f19e758425b98f83a031ac8ab7bad2ea2c4d36d984a8d673b2efc411c6456acab00cf693661f5e66d90ade2de717a31b60a18e7e6c3e76cb5d67b1af9d1ac26b9386e275941cbf0fade874b9ec9ae7759d7aaceb08a91dd09d021d1ac3dd672e76306d4e53))))))
(br 135
(pk 0 0 0x0)
(br 147
(pk 7 29 0x9615926b4ebdd27c4ebacceeb8b6754f8f43e971516c1b9c1e57083a2ce8043f4fa4c55645e8b672bc0a1b1c5a81efcf62b6fee6c86f48ade2b0c66dbf809fe5737e1cf62ad587d064387d062ab27f95d5333c09abd519f9c727f9e8fe320f0cee61836e49fcaeceb79fe86bd15a07bf14e370b08cb893dfa2a30e56a0d0c8ac74b87c54968415814d)
(br 149
(pk 9 25 0x17a163b078adbe5a9bc2a8e5a2a38ac4f8500bb63fb96a629d8c583ca99cb3f31af588c7f21dbe56f719852ba6f6703d877ca9969fe2b31e7cbd18b9e9725eeac310b06422107face514c156367c5641de953edd580d0899b7c6a907ef97aff8cd520215bb4225f8c6f8cb5070f133148f6c0683dbe3e2cbd7f8705614b44627e025ec1e8b03159cb23bbcf96333e637783d4e3195d36f6b3b925f48a85a2c1e63067ddcc6300be58e973da3f312f21b21ee5e23362728b48a1a93ed21f5163f7e779cddfb08a96bac30fe1d18bf2ad1336f7314ba0e91d892d77e2dbea98f79cef0a31fa082ec5520f1ffe3721f1d968a937062d8e42e777ef96b87dc116fd06874b856e9cefd5213e91dbf3356c5615664c3bf697b9f0edccb458173a728e909ec35b3a8a4565f2d2970eb1cf61e43ef8a9fe3d4d)
(br 101
(pk 0 0 0x0)
(br 115
(pk 3 3 0x1ce4e77f2633d1)
(br 153
(br 121
(pk 9 26 0x2df65f60bac454b67437427bfd017589dd73985d2286234283a6fe4833d107f93fb6c2acf48506561db3a637043e430e7389c7196289f9c663fadf3674e57ca4ddfa288df72f26cfe921f15bef0c41cfe1dced63735e470ec5693ef126d4e28dc2ee4a6291b9c6bdd064223f8dd638e8944ce461d17e3896673343a0a6c66e6cc50e84e8b3935dd62717b8872b17a188c5eb2bdb5ea1cc676a217152c27d235b438ed8966598aa3bff9566339c9874cfb3a662dd66b89ce54e0fff59f1fdb646274335dcab62f396f46724d4f043372b3bafbf21b067f9d682a92b67a8a34c916098cd70ea4df748b9c4586ebbbc5d6c741cec72b38719c531f33e1d9391b129154a1c3aeb9bba25a099d8e2f77894e3d47e73a41b7cacd069b13a4b430b8bd8e2709ce56684a714e2cbd123d1f947b8a6c73b4e70436e471120c8b221d8f87ee0f7e5f5931a1b3e7320a59fbbd229ca223715b1d9c5fb943f0e48e72b398cbec7738dcff15e94d)
(br 111
(pk 8 18 0x28a16fd9d25b13a4507684561f05edf92d84ef3c8e1d8acd3a45071365313b0e4bab7068c669722f58a78656dd6e4399584ea23bfad36ad06efc8a53a1d9d0422a14325b438d3c3338447191bca17b6c8919cdb272343a660e93a1d4e5e90d13fc6b45396cf1be367c0234f64e514e5e6d8cfa4ff6e9c9f9c629fb348b2704272b34e7417e7476ac97e914180d49f5499be324d9c36ef56f047953f48be3419fe5ec3e366ad1608ddde35b4d)
(pk 9 33 0x209ab5ea2875d60bb9159ec4519e6c9c45730fb48027b2e8a782637d1385f5ecfd9f318074513a324792053ba91db62bf298c8a8345f224a383b25ee97f0337ca0ec8ad8e6b8dbbafe6ed5b95532aa45361169971cce453f660e992c6d8aca37476e50be8e471cd2c0f4aca6ba3b2364be9419f47ace271acbcae1792c8e1f3882ef1713b4d8e377d7cac9cd34467b36ceb3e4cd8ebd46a2512b2478765a66ac5c739ee9a552f6446aecc19ca10edf22b494d9edf5470fbee09d9c8ee707c6e929b3dbc57d2f8bc27ff6a20dd98a7b2e75d512f9dab6ffefa55a6df257cd8919d3e6b8bc699864ea27b823d09dca3b2b67198bdceb58cded450c23b18673f29df21b9784f90aeb3a1bd1739f1c31395b33a8fdcff1195fdb0de5c27433db9df4c67f9b63d4d0cff7530ec6dc8eae3eecf2233849a9d0d2455f7886ff76641fb747b8dbbd2117b3ab143dd2f45ce232778a00c1811fb8f5528201f9450db29acac51787d2241a23a1b6671ddd4135d0df5e290be71c336df5b4f7e3387)))
(pk 7 27 0x20c0792dbf638bd2291daab237edb3bf970c83f0ef98213dd1b9ccf6e7159043ee2ccdf24b8283f4398cb7de8ac6ece1ef9d39e470aa0b6c48ece5e0f8c86e8ac4efc7536cfbe4beef31a44ab9d27c3a7b4b8471ee1ee4e236fb904e3638dd4f92dba786317f80f82c73302d8c3489150e311f09d4e01d8c933322a1e8bbcff2d42213d))))))))
(br 135
(pk 0 0 0x0)
(br 147
(br 113
(pk 9 29 0xaaaf46cb5f6c554b8533b1f17937a5b57dcefc4c3b164df6f1f9b501834112abe301c8ad592cb648fbc9371ebd4ee817a72b84d2e4514d0d6d9124b2d0debd7fc837542e7f059f51b77bed2586eb5a8d57a4b77888b4db3bf3b1f3bfad8d5225f56df9bd3ab86b6ac203a1adf7a70989d5b4b96a6f5ebfe7f9f83fde8f7dafba0d1b97ab48ae40ffdb393ba457b0c6377e3dabd1b9ea76d4019bc9be1a73a584df72f5fc2f873f2290daa8192777b0221bc4aa91f5044a6ef5bd378021af766761bc8e972f7563d8dd2daab6130ed146b25f71ac3c0c5a134ded5a19ff5e8c8ef20f6f7a8f4f6bfe25a283fdf9640e5e952f6185402ae196b060d5f680426f8c2e1611d8e66812d152bbff64f61f73b3e034328316eac6e45bec7fcf8c5efb8058cee86ef2259947ea3877ec65a6abe448ffa59dfe5378abb26f8045c4492cbeef11c258b5bddfb6cb254db8dba394c632fb1b259b351fa87e31e648936c5377ac8be165a8359fcd62b9d4c840a58b06618bddf9a70036e0701f3f53ffdf84714c2d7d072ba6f612472ad2ca72d3d619ebdeed9dfe3937b99b)
(pk 9 38 0x214de1151b9b6efdaa1bc09e5d6dba4d9f163d3580655bae498dfb083c964511205da90adc260f7df08f96e13373579f75da46a55b549c58f4ec9b04c2a4ddab556956cf85c5bae6db49ae0e3082affc0b501cab7dc26222052dfcc25bd3e7f8649a3f22a059f25f4ec8d47fc2839ad642755f386d9092e5c22d567c0375c9b218177096d21120e421bc8a01bda8108b5167f7dd65dfd10b544589d0766107f6a187daaded37a136831d87c83c3f590de29693ff3fe15e914222c7acf998c2964e3215592f12e5a1941d0db625ca26e297db037b6c7d7abdb435921c1c01d56916d47a9bf506a2c5e85eaefdaa0883ebecabeabd0ed4e6b698107ddf6507e5be1896efddc7a9af90930899a3f3bb3f64b2db25e6c3786035d769163fa2b91e9da89d5d8e2f437939ae196a84efeef498f5a66ac23bc7084efeef4988e00708d447179c99d49871ee896c5ec2f6138c67f0b51c7f0122876847a61a21936d2d9f3bf138a40354a8b3e55865ba722debaef5027f68f50c07fea011d914db690c85a8eeb956a953efb978d52f6900ab4edd3a1a9f1e9092d34c2ee14b91b66a25cda8c083e737436daf79871c17b56bdf))
(br 149
(pk 9 36 0x61002a2c748bae146bcd9ad0ed5b3ebd2bacb130b6c3b1e21cdab62969d077ed22637796c930bbb7c0a1b825dff9b3b3bb7d84ac3c5e9c3ed7411790a6f7a862a77ff7c522bec96c55bf7a7548bd44eed76a8a43c4e541c120efb9d34378385625c182aca6f14d5c6303350cdb5d074deb41bc125eacd59470bd8e0ced96c38220a82ef7dc0241bbe1f3e3960c1e3aa5a2bbd04417026d72bbf7a676fcd7ab2f54398b6cdf1a67fd2c6edf2d2b41d05654fa0d378be48b107e6e1367dbe5abd7f0d70018382f575ceea7c559f2d4d6f9b0a0e2cae460b927b11af6c99fdf69efc0ed9db98a92c0af6c0c3c4c6efc9ff7f385d379fd0e8277235eb30efc6e1e25a7777a695d8ec21357a2cae8525ae7b7cb49fcb7614973439199ac878259b6565a8705167b6f5a48d6e25b133592695dc9de6b07bdc5356bd38a1d69ff877ea9348e114b4e5e21bbd4aa92d516eac2f717c1c8735705ad2e2c57620a77a871c45241fd6c575f333d98ef76abd45642911d9ac012b856db2362b8ab5b2f15eaf6cd61e2d57a91a44e26da47b8a2a9b72e9616b5692d54b8befcf4e42610fa6c58bdde1175d448cf66bdf3566dbbf4b5)
(br 155
(br 121
(pk 9 34 0xd23362402df97cd56ba5cc6b27a9da24b1596f155ffb74e117b52284260a979b906182fce91c2f35c3b6084e9ba3bae2aa7d5a7597390962c380b0489cfc199906961bc309d0d23b5402ab318b1070d2d3a0fd0d5270a866b84dba7374e84ffc83ea2a3588c1f82c5ee6438d306f8c22295bd8e73078dd238512dbf247869715956a70bc9611434b804f6826bb1ddc0bdedc5908473584d269110ee9d5b0144edf97c114a4f84faa17aac2f91c279759433d4dcc61789d7cee09e085eee2093b7e1383f084df9cf620a5b9b1c77e37f9f2739a9f430098cf6ccec0033b09a6f83f7a9d37ef6b4beecc1e8691026cd7a177dd50eecd0cf6fa2a115bded37ed297538bc055ebba45f77a8ccf7e9782864e1c69bca714c1ebd08ed538845f56f48bee6fd0e974191ee822d96270349b1d040272bd59823a496169b09dae73726ad4f9061af5ed1597baa4577e636921fab5)
(pk 9 27 0x51ce4be772f181f28abe5a4f6156ad0cbe7bcf80eef1ef7c05c3eedb48b3fe03bbce4cfef8f11ad9f1a74523f17a5ec939cc3b2fbd4e4ff85c0bcb7447e2d262af92d078dce54f99b1dbe44be9cc962b3d8082c5e11c54ab7d6a82f7c8abd36680e78d7523b4c277709ecb18e733e6976ccc2e4eb213b7cd399fd300fc0459ce88df272f6e82a89e9be12ce54e4ba0dbe01a89779acd3b0e09f71ed7287369bdea5a058335b4b55ff164b9c95b9ce6417b05ee8f427bd0bddd8ed75ba0ca759150a7170c6b87c149a4fa9f1e8e30882a175d4bc12f6c066cd1a71e803038a711c039c6f92705e1382ab318165393af854c67a9698c0e2f54be423b4d6eee417a8f77cf53b90c2b5456b77b0d32374d852d08a5d6f31dd2097b7e4721247211eb7c5507e944f6277c96a5dbe862bcec7efc1ee91c548a6ac965af586912f4460923d915bdaeb85e6e93ed25bc5e8211d50226b33827a48a9f2f98d64544ef612edef92f9998da5ab2e2452ce31f6d0e44cd4e3ed98d7a96ebbbd65ed4d8bdbe5a844b730deeb5))
(br 161
(br 171
(pk 8 31 0x2e976911b13b7ca73dac97c1fbd5d3986efe5ea37ce11ee38c572f18d56696b25d7ad5bf61f9109d88bd76c8d2e8348ed580f04fd98cb4ec41ef598fd91af8aaebed9ae35c635af8c5a69173587b97b7f561791b1623f912d882ec90598097a5a37055dbc7a37d5c1230765abcc46c8c7a3de0aba44d77c79f1376f7c6378a47d41bc411775d2ee715bd4ff9cc8cf541c22c7a838b7c2c6f907b9db5923a595bd209eded2ae2b8594923c90dd995bbd6d829f533f36914915be36ad0d0dee2a7b9d82e5c073da45be662364887fd565a74a7826f856deeb9c529d7c686a6f5ad31699de8c200fa8b6994e6b3393e416f9aed341a93e86af52e7a7a8f6e904d7a7bf)
(br 183
(pk 9 35 0x635e8e318e4c16e51e1c5f36f51ff015e8ac9fc2cf9aca7dbf26ad96a0cdc851f8d7b85a6e526ffd7bae28bd4de8377adf27be641c6887a7e89be6f91bb759348e9ca82e29c3041f549040469c848a2f55b9c1ee298a5ff0f76d87bd92dda9d41a6f48a4f98d0e41d59d97adee1f3fe2b071be5fd71641ddec2e61f6cbc87dab8adf2f8e9df23b43a0a31180fcfe0b7b86dc1a7dbf4b4e83f41ce663738b68b30f73d5d1e9dbf4b4e3b22a1dab31a4429a2e749f127bdcf50720ef4eb796f82ef0a5b6910f82e7abd22b9f7c165415dee84bd4623eb9cee69637e0bda83bffa9f6956c2e5f2ad44f96911b399565fc2b22f5d7b0ec17be9b23693d9ad747bdf9bdc8c2c4b83b10ffd6f6956dde96a2172fac988c7ae1d978828a1bf3dd073b16efc63ce3d8f69b2f0acf43e3e22d6f04effae1c7cfbe0f8566da587af8d06b79d88abe73d91783e5fdf4d8efd5c3a127)
(pk 9 31 0x21dda1bfa64cc6b73f89b5a76a2667feb21396e148e0ba5d6f5e9fe0e4b88ee714fe142eb8b545ccf4e91c2399adc8476b8ae71395313eda33fc1dab49694b8f714c7ff51399844839dbae872351229b64262e76a8bfda2c0b6ffa8a998ecac696242df3d21ce722312666ac5a9b3708e7c5ae636dff1075a025e91b0efbf20fce45126f536ce6b5845e466211fedae28b318f556209ffa4dbe67b1eae94ef6be4dce6621ea30f6475ba0e636b288a863139baf333157b35b7cc915398bbcdee3b7a98a479b0f5b63565e88a3732465c3d6f738c82931af554417359fff0ef9042fd9a0def5fc17356ed3d0f7ae05c114a6f6ac762b97d283800c8e10391c5eac77de89dea923b76caa7fc731c5ff6b82755adc55a545b60ffc67db36e5cb7856f4023b398162e1f3341db6eba1f7b9ab36d7a1f696f9955de273b5d729c8d7b63dd8d68977308a14b)))
(br 119
(pk 8 28 0xfaccf631df308ea25e26fc3f8bcdf94dced1fb1d073f95f32f123f11c32a293621dc19dff5cd32f617dff0c9e89863b2efc9c19f7e8713907f658864dfab883f4fe6fdd72c95e628cd044ec704d8e3d0efd514531ee191f057674c77396f1c037c50ee56f748e27179ed076aa09db698475388d050e2f138b8771d7777dde9cc6fecc674423871b117a1c8f9cb245ef09d066c8fc6600f07956fefd5286a4fafb09c6e579b489db35cc617e7c53deb4dcec719af5c85c3964a0dce293fecdfcb29bef066ee86f2ade6b8bd06c720d90b88daf4c522ef1f0cc3)
(pk 8 36 0x1d70a962aa9b09a44db08863cb24a9d5e8788f4e31bbb3437a62b5455f7e012b4b4e57779ea745a0e1ee9fa1271cc79d3f392ac2dcc278609d3e04fe9d8d78209fa71aac58e5747eef20b985a1c2e538aeb639b1da5de725777e630b8e4582c02ad84e1dea433dcf8d660979dc3362581b495d3f437d53e82e61756d0627319dddf8bdec3998f657a559dcc7e5392473ee8469daa593d63a8fd4898f2608898dd06562f06fdcacc0709d91b8af041362df373859cd8e4b3b155070701e37639d86446df75f672bd8677e191f18c5709f7e16873136ce66c3b3eff2a93ba1c7a02139070c6383a4c26f4ee75e8f4e4974f89b831384e49e541bee4b09b1c2b72198657ada3))))))))))
(br 157
(br 121
(br 137
(pk 6 14 0x39e1a3c7f698736cfffa9713f3e370068a56d186db295002e5a99b4b15cace77d25add3439c32f)
(br 123
(br 162
(pk 8 28 0x1ff0cc6df4914b5053fc04069a4f72dee287075158efb918d57d2e2b8a89c9fca4bb1b3a9fe8211c4e463ff7dcafcc698396295416f919bf5baf8ff73057f1fe6ae54d1d4af967340bba3b2ed3aa6cf9ae270531bfe949ffa3190f49feccd57231b4c4d398572cd481ef91ff42e9775de299a1102d6570ba3ce49e41c7a8f0eb0ea9a65c4f464beac174d25cfdbf9983bcecf9952f72ab988188ba52e93ed7e4d27147874d48c26453926b2e887353e86018a4cdabee5767)
(br 170
(pk 8 27 0xff93fd255a3f17e8e4633ff3a7c41a5f4838c9d2cb2893ffa9e69756f89f9e6e4d230109e6e2225d0603ca7d666927e9f9f00658b3f3b80e664e3fe92464d27ecfe79f667d3fe7005aa43279063a49c73c64fcfbfa7d1399709244492841ba7a69f73f12437d32b987a7334c36a187f301639dc23a3f27874cd225f7389ca93f0059422664ff95be35a6a1b9c4e0dfebb350ecfa1b9e4fd4fa13e950ca9e2ad48d8cd27d4bbe59f416373f6f9d54701dd74f3363adc0b4e03545f74fa7cdc53e3d41cff4f2a1dc319b53989fe289cd37d91bf87341552d7f5446be754cfe42b77c8d6d47d01d6ee77c806d6275a4873cc232affff47e69411e80687933ffc328bb8fdd1ce2769dcfe6508e40df9a3f73398f)
(br 98
(pk 8 25 0x3baaf284701aa7ceac6c8155a0adc5595053298c4ef14814baa64d112a993b1d961eb55f32d44c6c20a5f1d003ca97fa26b912f7d84da67edda8378a5520d080d7305e441cea62b0cce91392785d2e433b6a87ad406949fb4b9cb1cfe91624aae5418fb3b4ea54ca80d926984f9e82936399fbe67b1bfa7da219522879ed4a644348a245649c952e663a04fefb90dcc2e11b1d1524f28d6ec7f771fb679720d08ca5f05cf2059e0567b715dc80800a79bafb7b4bf4b844ae42914de722780dcf0f121efbf66a7341a6bfe2a6a61bc8a49522e43e50ab505dc93f7750fca9aa71241a38a3d4adf4c6a13cde452467e5390344497fe39b)
(br 82
(br 155
(pk 5 13 0x3eb197d9d06426fc394fb9b0c634490daa7b2ce272b7)
(br 202
(pk 8 23 0x2055e3c56c77a50daa88d66c87fa467fb540b9ce3cbbdfcf19e5cd5c725cd372a6ce30c136a01b3c2b1e9fc915c5f863dd0ea2734db95aa37149fec74ba0c27ed21b7b8d77cae7f8df9ea0daa460aa2019ad2ec7cb1a79a8f1ee716aa1d2ea24e8d3863dd0e9713a83424992e662d3ff4850c736a5f1ae8c9956d556ce6cf8f50d4fef9f7ae75d8cc2fa6a428655a8eca33d8d06a3a326f4191ee66a42d33193f65b8a3a9d197ff951bf4b8293f46a7d968696c6b7672a094ffd39b312ed6a28fc8ccdf720e1399f42a1994c25487f31ac8c82cd4c51711b4dd47de9f3f70e9223b7926189d5d815e3c74f)
(pk 8 26 0xcf1dce4c6731bdf7d9c8f73e50997e3fc3393b53c0325f2cae21870b87358d3d9709cb4f984f46719b3d3cdfa6ccf0a274ff3920f2ccb133961c728454a7bf9d44f5f8f47263861ff955fe84f7f33c552ba4b389d09b2c5f428315e19c794eeb700c7a8c65b8a6f1c619fd52b70e9dcccf197c2e2fc1e388c5517d5f947acb810d6ca661d4349f51408e28da9fb30afa1ce2bb33392319e8637337289d6309a0d2e9b18e4925fd0e47b97fc72e7fdc2b9cb181a38e59d58e7cc427f30beab9fe131fd1e0a6b0c5746679857c260321c1b1c7f029cdc39e46b7b031fbb79530ef723e4d8e20d83864fda4858197d8e2a53a8b330846f3fee9e491da04cb9bcfe67b50346a868141a5df73d349ed3d7353)))
(pk 8 29 0x1361dc31aede9e33ab85f2773a4c7bf71f53d4fb30b7576fe79dd44f984e030d57ca3fd40953274cc15a7a413dd487567f40bff9dccc8f1c17699509d4fb9c6654030511ce6a6d1209d5c850c269765935a68f735f2926b01fb0a88553ceb9a7cf1ea0ccec23b5b908aa4b3e55a450c8f7353fecd1394e47f42711c8123df0764c8f35a6f650658fcf35419350ccc33cf432767d2646be20e3cfedf3eb8955ce27232993b9f5987d8e31e429bc2ff19f6a4d2866790fd6e8399e66720373a048d26be2aa1d2ecf1de50d61dcb8cb9e4d3ffd24c9c2e67a36f8891fc89238b61da27d5389e4683a0dbee6b9c4617a2b7194abee27426bb13d342a4e158672930eaf8037d233bb9d459bfec6112d49ec77d73)))))
(br 155
(pk 9 30 0x16e636795651d6e712287adebec3c4aa7fc8a918367f7c839b0fb319398e654480fc731b588b64c77331cae13fe93b311427712a1027657fb9582a6bdb96e5727825d83c562adb17e412722b3d26c76fa8a1198ca1ed47524f7ce2cc57ff664ab73a897ceb93a6ce713b5ac96ee63a97f3e3e9395ce6cc0a6edbe9e42db23f1d6dca8d753e63389b62731d6f36ca738807f227950f371ce7a767636a251559767d97e539f7079b1a3f272edb6cd06e8ca3ef06cc07c19ac136c44a28980097feea7c8598549cfaea5398e66ce13ef8ae7dd15d7b8ab23691c277d3abff004cdff09cea2b6f15c4edb1d454e6d36b98c6f93e7c32ebb84e0797cff0dd1523747fab8ff3ff3784ea13ec98adc9ce6d964844233cfbe66c879806e70bb19f73ecfb2645bb72eb30efd7df176cf28fb6514a7dac67b1d8a332bab115127fc5f82eb29edb2c565272c57519bc60110b987)
(br 149
(pk 7 29 0xb7159a90b94db13c32a36b2ab8a57cc69c23a7e422f49809a89cfbb5c6555854013335ff6db24d8cf4e6b99e64e7331a8e3b0c1d0346d9e83a7b87536c9cc6a9b2c1d69159fcf77c3a97d271c7a261398ccd6f0e2789d0e3c6f8f5226a78d8908e92a9a4cd736f2cff76e7)
(br 109
(pk 9 34 0xc713a6bb2c833ea1b389d2259f35c33a1bf91403b33285dac032a807670b8bd26cb01a2779404ff32e6c668c1dc21bb985e7de689d47e6b85f3c01f92cb3cf96b7532d64b2eb8e9e42002c70d61597cd1519ede2743777ff241ea925b66ba453c96ff611c85266b7620cce1163909cc29cabb63aea3fe9fc559ef69a8788ffa938739aee9719e72c9a19b66b971853a11d0f749c7a1ff845833ff49f0a594649f21f976bc44efd3d99654d40541fd673efb5aa9713010e49b6141e873fd3c269124e59146dea978b3d9f35ff621fbda3dc4efd1e9dc4e97355dd21f4cf039cd26f93fd8e9ec490a444e159f154336c26f6b54d596ae5c5114913f9159d37a0fcff1f6dcdbbca730dc453cbb8e1b9f33d89f8427453ad7cc23b3cae2ed6c52656e9c7bb7bbd39ed8ec27f91bff6909be596f6b552ff739)
(br 103
(pk 5 21 0x1f77df1da655a4ceecb7d08f74badb2256f31be51e2729dcd5b9aedf)
(br 81
(pk 5 19 0x3e846c29cfd29daa7ba4cf60380fd7141e46335743196ea7732d991e3a1d2e27)
(br 153
(pk 9 33 0xe9dca1caddfb3c8506a92fd0c7a35d6ced49f4883b11570e53e6c96c41b3431d5d99f439c9aee6a8e3b54e756f2df71c82b72fb9b6d53fc4ef2b3ecf38923ab8fa9f4424a7b3f7e3eb9d22c4aa6cd9f14a1ad335dab7344e91cd876238e3967d338ecbf38b9afbbff1fd8dade2747a0f3948a4cff914db247113949e7749b3a6e1c43a6ddfaa69e453fa4fafb4348b2e0c0ece7676b3961b3662874ffc23a4d9677395173576c38f74279224199cffc8ce2a9ade5faeced1e7b9c9dd0cd761ba93539ce1dbeda8dacaa47d3dc46df6cd75485c5f8da4dcd20e3c297201feec25fa7a0fce75f1c899f4e427440393a5389bfb89d48ecf49499ae7fee69dd1ec30c007bfbb966e035c7a7b1cac4f6683079fcae713fddfab6d543facfd20554db3d27c4edb48887e91c6e7fe4509a4f92db7e7b927c747ad2ccae44b1d9f39fa6bb54ee5f47aec4ebeff2196658ddca4fb3e4fd13a1ca701d0c4ebeeea3490e9e867fe577c9f6f3c4f27fafbbbf6507fd64db6691639ff95c7aa2d2cf9aecb47fd73)
(pk 8 31 0x1997ddf874ff489edba75bcae57ccd63377ff749253ee994d5733b9d793098e649214f15dffbead9a4ec660ea889c07489ecd693d22b8077c27f71f53ddffc863b33b87989c9e4494e1bcfe6b3db574bae653984c7ba28732423b9a73478f4d7329ad26ffefb86726e95f2c33fdd6f225f21319cadab3989c866c32cbf7c63bb9e13b50ebdd356798d9be407ee689dbe6b4d9ae65e7)))))))))
(br 115
(br 147
(br 173
(pk 9 30 0x6ac07e48100d9f51c02463b696a8e69bb4fa95c2141da51ff7b79ed539ed6a214fefc7aa44afdf89ca73bf5f0b955de6ac63bffbf39dfbd50d31be32b3ee6515a074c47b18ae1c247dabec2ed20f5bcabea7ab2cd602e72115ae95c9e43fde6f001f9d5bbf139ada4ee2b18e6f353dabb6f53ed322589c24089cae4f6abd4bff973b4fdc8c56d3319a9edf8c91921bc5fc38ff9bd798f6ddeed8ff08349fd38d2ad97d7997ee746adfdf995d4893e645de63fb9dfcde3ff1d1ef4d2619767b4de7f95544ee8110fc37bbdae492fa450d85f7357399ff15debedfc0dd22b797feaef51b710fc8656ba4f2b91eaa5bfdd9935b09aed5bfe1bb08cbaa675d9dd448cff67da5ce868472aa44ffb4cd5de8a438a89efef52b806a9be21d5d8c6a9a444ebb3ba8be21db706f536ad029143997d393457467c584eef4e617b55b018028d44bb1d6a5146f382e7f23cf93f454b)
(pk 9 28 0xc7352de447ff9228ed0e22ade3cb72b9a98dde9bd9c3bd5fd574ef2b63bb83c9e13fbfcb23d44be11ccf848777effc538a2eb53faedde8f09fab9d9c750d7757784d7db9a8f3db24ffbdb6d536ac6a961da286a7f6736c4f84457aa1354f6ef5113a9c541c564d4f23cd69f12f2c1e6e03aa715ab3d7bbaab6425583abcc37af91475cb32d8cbaf5236c28f7b53f0cc223cac2ef6e40be2227fba1912a398fe5f5843abaef3b8771e31c3a0c8f6aa7c7f515d9ca5b58ca2b8ec034b1b70e7faeb2c1e61912e92d14573fab67f83c8a6e4f1aa1dab1bc08ad0cc23b65aed7402f5fb9447f22c38f62e6b92c354b7cbe3855237ebebb5d8f268a7e1e38f6bb2fbe4a9771f63dc7a9f3e58d84d7df90ee74db9b68d54c026b9155b328f6ea5bb38dcb7f92dd180213b53b4ff0991596424f53ed21defcab3bf27c08756a81861a98d5bf53fe6b805ab4922bbee8ef2ec38051af96aee7add8b775c71dfdb9155277215f1dffa9ea26426b97cab7dd771e1dfd204efd0cfe35e05f4d7e400fdf1d24ef841ba6f1dab68740845a5edf521b3915343ffa7409fe5f319563b2100607e00bd3bb34ab47926ddffcbe2ad0e119f1c4e4d27a595))
(br 149
(pk 8 21 0x96131eb2c1e77c218d5282c71584f0a7b3e011471720ba84ec61f2ea63fb9784e3ac7233b8d7cf0c17c125f78f69ccd5b6dea133be6d68bb91cb32caf4d85471c66b67c5601233a9ec5ef965b4bbe19de9e6135c5a9e39b6e0b50eacf01158b5ae09c1da41d4f3f80239ad6a1080d108bd4511367208b6ef2c778719f762f13a19aaee039ed52f51bb19263f8ea59f772bda38959fcf67dd09f7370897796db8f0549a4e6791e3dbaa8ff2d24f23004274f3ff8e9183a277b075dc7b8d821ddd4a98e190f1ccfa223cd52b73bae53ad3f8446e9127dd8bc427ea65bd4d62b0453cf7bf)
(br 123
(br 126
(pk 7 19 0xcf3fb577956d37ff7390adc37f26c6ce077c9ccab49adf0bd5ce18f0adfb357c833f912d335c85eaf4e33c9f771ebdfe2728e81d824200af9c98d6e2e3b34cf20d6a787794fe710045e882293f49470b5419c9fc856e678704722b9acf5b8d6b735d8c0309eb722e16af8875a654a2930bed6db3199ed727)
(pk 9 29 0x9b462fe79bdbe89dcaa9139389b611cffd0635e91eadc26cb432893d5d37849bf8bae1957c4f7f495bb9846e6ebe39369a13aeca8cae71ea4914d731b4ccf13a6dcf849ebb5149927d77c4eec76a9ae346db9a1733b3cd0cea775d8af6e0b957c58e4d53e021d32cc641867f0462e021d11e7c82ca4dc98c7a4e61373ed2935d9daeba1cca4e23773ffe9fc447ce3fbb605e6daec207ad68d34c1eacffc371339d099fde5a1db7eca72180937e7eadea7ff3667d1356631d35c5f35c872c9b9134ccae600adefe20ddd766546945ac030e93f6ac04b7b5c9bdff84c2fe7d4c863d9133d69a5fc6535dcc76e1dff571e9cf4e3a01fb4df91b09fd1423630d6c7443a00dd977f131304172716f5f00b7b9ff3e0bf791a47ce33f7bbbc027f43bb61fc0d32a448d636b98463d5baf36731a705861803e139a2a78ae2b8f709dce26993e73fc46b4649938d7de35d12df4f8ca453f8cd18e1d1a771d309c5d4d33fdb9856e277780db6248d6c611c077cadc024385d70026b8b9d594a700474d37730995fdde3b49cab5))
(pk 9 30 0x3d849abbf6f8809fc9e03c04b7ab8ac634f3f8d3da76d8d36db9ad16b4dae36f9c7ad46a8a7219c8a6de3ca6d85657a2ad945fc135173738d50ad1f56e7be27d099ca090be42e9e27a4bd8848a83149fdbdd5b6a84d046ef4e8b60f3393ca39ff733cbe3c2d6d84cff490799d3691679c918bc9bea2d7388f1d91ad3bb31404d75bc7a13e3d8cadfa9ce96c00b5832b6d5fdcff1ba46eb1c1b87bea46ce8f0e8a802469e36c4729c7f42fa0edd4907bea8a6b2695ceea398d36014fd98ab75484e4f23f6906af8afe5a4e2bdb29cff80e5fa4e789e266a351a95f3c8f73b3c9eb7f29275221fb8a9cf5f8176a9a1e9c2e2be56ddd2df1c5384763bae5f85602cf07bfa76a67fdf49799fe5bff66b363563898db5bb4a2811d6effe77738547545b6d533baec72bbfad29c53d7ae3dbae7f35678a55c07e132798e54d653c88179bfec7bbee93638f48deab713d353707bf09ee58227e79ffcaeb5f715c5ee45a918336c37e575a177d679a9591e36fff80d32a290534cfe723cb))))
(br 146
(pk 7 31 0x331d397159e184493663c0e1747e91336398dbd8f59d2efb601f2d26005cdfdc1b087b59f14f16499cfffe29e0099bea44cefb9dd6403a235a1ad1ac974f270066fc13d9cecff13a1d49979f1facb41a8b4c86b5858f367c4eb761bfb437cf09965343df485908ae29788f9b5f36f73ff41dd61211e89d5165b3a774bb1d6e136785463b34dca88d6ff281)
(br 137
(pk 4 7 0x47fd22b1d44d44e4d)
(br 123
(br 126
(pk 8 25 0x16e1e6cebe22908e83694fdf9955f5cde524f567fc1ba1b39ffd31af1f87422b9af8b495d52f9636d300dae8e1728ee65110f8437cf432117dfce5150257150b8fea242b73b4ae2ad3faed8ee0e95dac55f5ffcaaa26b8af7d9ebca723f36b3baddf5f1729cdfc6ba16d86ba2fa1747ea38748a15e6a0c072abe6a628e113d96725a9be2d8062a9b7263b55cd3244ff886ba4ae8736dfd0c8b684492fcaa9e87063ffc90fa6439c52ece0545b33d48ce972d1307706a242be24f29cc527f3b975c95c5b0c33e14b8cee6769313cced4e549b6ce58717ca8cba20b9edf94f99c96d0c03f5739a4d2e1d1aeeed3811f16b174d5ad9e11de9dffd9e74c569a1806a2b7211701)
(pk 9 24 0x64f019b69f34c2d72e344e2853b0d8da880fc3e5af85a73c42db13fe20d75c5876e5f0f474ee6654b7cf8024d199569ba03a54e537b3d2601e69a6d733e8be41d9fc928e6b9140733dab01ceba66da7ea34f8516be17cb1b36ccc8a3351d22452f83ce880fcef74a34f8039f7f033cfd069e02875ba8e038f4031d8a8d7d2175d36d4f95dac9b27029d677316e02132896e02aef146f701671942eff8029e00b3ccba54f88777c9a48031a650b853a7fd4701c4f67d3218bed39b2455c67cf7c8d6bb13a34eeb78f74b5c19edcb7170105c033643b8a00d3effc273576e2faddace2ed94f97c033f9d5de8d7a8d6ee669713a4a19c5b66ac976dbe46ddba3474bb21e7a296e7554aa6273bb3e914dbbcd23a66452a1e8a94f80a6cd5b6c8b744527a18feed217797cdb0890136c8d2ba435e97ab2cb4856e2a868d6b85bc05af3df215911ac55d4a33784c6c6bb13f1337cb9b5))
(pk 8 38 0x7f45ef9b5bc33d97f6250e5a9eb8ad7cc46ce44e728890f4d9e735db4b9cbe28b4fe2e61a99b6005ea83b2452bbff3ef46e8d726d214d74deb73990884cea219d0ce6bfe922f3b9ae49f888d9ab8754dea72023e9b9ca5c1e717ab6c76cdb452193a00667f895c7b847389cd837b15dcd43914db08c99e29ff8a74012b8f5ea11df713a7ba21ae6736f950d6dd0ddcc65132ed6e4561431b85ccad54bb3cd687cb126e6fd2a04f32b944ebda5767fece4b7edde97cc786105fb375ac0596f9517c4862e935b90ddb210a8c53fa48a5eda36a0cf0dde5d76d9f0066d2e6d806d27335df4842e388a9a81))))))
(br 121
(br 169
(br 137
(pk 6 17 0x39bcd168f3b99b9c4f9369410ca9e54071b70c0339f36f567bf4864fbd12c654f6cd1b65e8fca2278b45)
(br 149
(pk 9 29 0x5fca2ce67b8f09beeb705a8b7d6e72bc4c6b266db156a8d5a52cd252c0c42cb355b6f533fbb7bbd51e7fe42712b6783db67a5ab35c2fefc01a716db3cc6e7a235e443aa59b8efdb687bf242a354b3b0770c9c19a582f2c52db571cb1c6e6597b4beeb759318a5aa2a65ab8ffd2c4f0d31da5bef6a182b3d22d510d9ab8f8356d84d0d5e6cf2b178eda554436fc94f41854412f3527a1caa354b3fe448b395912d062adf65953a83f6a87c7dd3d0dfb1c6d55ba4a0f56d32a5089656131b9c8ffb4d961f6b80873a3e928e839912c9cf505a23c67fd9826550f8ddb7361393d34658edffce618e572bd21a6bbf6ab2d06398f044b3076a7dc6e4d659d996bd3935df332db62c4d659b6550888d8f7678a6133983f19657484dfb8ab3e9141ccc26b2ffea25e22b2257a8f4da491edb3531953a83f69f509ee4d5b520cd72cd9a7b516101da476cf5709c284e4d87c9b5efdd0dae05c97231e7980fdab2f507960b154d17b060b11f3e26cadcebdbffe13ab9ea9b0f8045348e83af50dab0995dcadb26c3b1f1b7a57142da856375eb4b9476933da0fc07d54b5f)
(br 153
(br 119
(br 152
(pk 7 25 0x9ddfa442601431dfbfe0f7d6a9cb122c8313cd3276f57ddaa7fc27df9cb3d24aabed0ef8d222b436600efae749a0f7ec2739609f7c60f5bc26776a83b728ad62eac82e680ff733d32917a9049ce6c89e7df955b09b54d3325b632db665f7e7a0fb168748b3e48eaf4fbf3fee6a9f569c26df3591c6d335a4df5073b865847a92cf6acd71584739bb)
(pk 9 26 0x5aaa2771dd3407134d5efd96a71527c26e72b8ac4fdb622becfe7fd98ba769943844db73b2c2fe8db8f1cba6619266e05b582f2ceed5538669e41c15bdeac2721d958f44e77002ce1c905767f48c00b6d252704563d3eb9027f95dc3d3bf5ccb162715c7c6691c2c329a1b937540bcb26a1a9d2d92644cb1cbef243f767d4139149185ceec7513749afbb22735c32f54395d27c92668229a1d522949f5e9c42fca0887856db20c9e3e53aa843b18ad6284f9f6980507e9c4fed535ca709fcf00e9377e177396298d0c8ca7666b8fb64767f51c2ee7cf8a7a24982ecc2398c9c26b33ff1d84cd749a4919fc56df377199cb5456294941b4d8922bbf3f9ae35a5b2ce7c8d718776a85dadcd49a0ecb7d2359431f13c27cf493d2880e869365808b24e5977f513c8f084f77e92d63fc308efacb49c1007b2c2775482ea7bb5f))
(br 123
(pk 9 29 0x4edee828ff4906aaa7cbc506297c6fbaf7947a3711b23dcc938a6100f49f1a3fcf26c3714af94fa6bd7b827d9e83464da8f38fa9b01a3f230072599584180c7a564d133e806194dbd49b9600608ff49b3d2b690ac4c843edb4300192eb9ad0fe9f66d1f9968c736633e726e39a4c239435ea1c52911ea6fe9068c6e13e929fc730af13e90367bffa6dcc53effc4e1741c795838a1b9e49598e8d04bc72c274d4b67dc8cfa9b7140e3b1469dffd22277cbd39268956cefd24b9d368cd326861274fd6ea5061728b1da4d39eada19f49ca7da9d12629ea472b18527f48ca72acc305f267b097cc6dfdf22743fba473b3eea29a2f80747ee756f3d253686722a9e8aa3f714c767936f6c159ee8384d23ade13e455ed87d71552fbb6c1ca37ff48e3d2695a5b4f354d2fa66b8a4fc748e13efb806e70fb7cc4fcf3eea28cd57d3b19fa8e61f739b7967d270db01930ad08e619069a67d24d70b8d7cf36e6c11e08b)
(br 101
(pk 6 23 0x2ba7d7147327e9541e5f3ed6ddf801feacb595e09dfe79ae1f003fb363189eff0ca70ed25bfab8a027d7332e884fce47b2918cae7d5)
(br 162
(pk 5 10 0x6a90b9c2613ed2575dbd44e5e8a48fcb32e1a32af9aba4ae192b)
(br 155
(pk 8 24 0x6557d1643065f14ec6773ab3cfa56653d4e9f7299eb0614f48ec166780f9d0cfb07e4e0a6e71643f0cc762f1273001af847e87ce65e28a1384ff5ae26d9d359dd268621f8adcd7c6fa2c04160b6fcca7dfea0fc02bb3554e737ad13e9f45a18ddaa73659cfa42397c274d95805ff80f7ddaaf5166b5149887e7fe73b8a35c0f4b4e6aaf1213b9f7830665399171c0b48e53a3f66173ef0d261794e452ac0749b3b04cfa2751caaa0f4db4a0c564e6526fe4838e41874f)
(pk 9 30 0x231ce13f366b85fa57a72cb7abd3a4c394f461d87aec9b866957165f1271c212bcb0c907bf1263c064794d7a870bccb2b675990f9c2b0bce5838e7fc83bf86527c8523a1d7b062f9e87193b3cb2dc63fe46d1e1593a0d22469343165997dffd22335914dad1e272458d2600fe4d72c5079ff3f5b198cdf20f27435941a3d237a00762b91fbcf2b62360713fc6318041f0e20f0ea4cf8efdab3dd99df91b10eef12f48bef4fa4d5237ff2079544eb784f94d74319f7350ed37cb59561f4d9cd650ca7c04d782763bf82cf8a6bd39b1e9b6750e2b1e9ce3a786bb1286298455b63bbf098dd1e8314a4f83c7b07e7219159dfe5ab99d3967c7fbd33569d0e93e5748e42cf218adbf16008ed8e637c92d89ed75eadce5263dcd24f2b13c5ddfd0f5062b35724be47aa7c82e717e9da0d1fbc548ec0d79a0fc5724e61f7636cfea3c2f83007e55483e39f74399b1c46e8906264185fd6386f6ac562995cedb789fd7a8685ee13e54e9cdcaa24b65384d19f227738ad0e7363ac55193549272c937d803aa1f45))))))
(br 155
(br 132
(pk 8 22 0x33e08f74f6e73eb29f27ccd9ef7d23a8e2f40367fe82f7476d615bb9cefb6e1305ebd7767950aa0bdedb9a93c5349f48e22b9a4f7e6a9354499f4f8b0459e84ba0b1ae7d3e3edf2039dfbb99f7a0bcb05e7c55f3b7b84eba54a2e715630bceb6e07bd5ec275d908adba7153ff0983c5267cbfd67aaa7d9638ca767484239982e8b3cc67b1d82380d07edf33fe8d6bd145ffcf6748a6a9715a0c91cedbdd3c35c9c9e552c4b2117af41df2fac330313b9)
(pk 9 41 0xbb7749f3d8bbbac62b674e6103399066f76019bf161bea976fba4544a7c71f627c11c5c8a82c4c275e8ffe1d96cf35edb950653bd4072ec72dd2edeb329df26515630f6d201af446c85f74154b33a87776cbefc1683e68c62a41ba9e14fb7e2ede93007678e0fbcfef8782f0b3185d6f836a8e33db9a936385fbf6e0b4488929cf6d7258c6a7d3cab43998a43ef8d64870ffba45ed155bd8e91daa16d7cd2edf08af9154053d8e93bb37b87daa74e1321d9ece84f9c1d703e78ceec27c55bdc260f5bd5523b3a83749f856f5ae19f749c558ee20bb709cac849bd0f0649f7e3ff07bbf0b3ef262b155f617ba4fb5474e71354ddbdc27a47dc3f2cbae7e923c30040449d9ff7099ddcef56fb1c540f4f2e9d77bf209caeffee395a50629c05cd01c533b0ef5613a1513dc82ee130cfbfbb2ee784e9620d66fa8f8b70153ecf08aa84f3664282270892cf1bfe06f66f52de0d902f16a98229b9dea4bb79c8cc770c51fbf04d2cee2b212ee0d74e50c4ed702df1a7b9a13211393f510093cdff44cd816b799fdb6f741fac97a137ae92f6e1b5))
(pk 8 22 0x1cf84dfa5a099a4c2d3636ca82c47157ed06de101478827a49e534a29b636e3c4b1615bff739077bf44b15496a39feb31987e587c725ca445283098dcaded73af47bf5ea6125af56f7159e6744df0ef2df2c2932f1982ebe2f67a6f1a959bfdf8db1917cedcafba8bebd4e41eae26f0bc47a02cc72db1561cb1988e335777e3e88e453336cd7bd2f5fd6f1dbee4fbac7)))))
(br 149
(br 132
(pk 8 26 0xca32a59536b803371786e7b0fa4a457ab73af3f8e5599e83df8f7642f6927acaf5dfbaca9ab20a78f4d4d5a5ac517a4bd522bd77e3a0ff383ebd2f618bcd701a92efc9ec64787dce3fe0a4b5576a9b6c0eb5cc63d6a8a6924f727598df7f44410166198f807f0cdb39246a6cf07dab4db3d3ddf82395464187c9e9a1789f8ee685ee1125a4f80d5f6377c6c736df71f51088fb212cd665f1b124f8f54dea72912a66b645401cf33e83bd0b306f5549b79f5e998a89fcde728c92a614c7c02cf6b923df8b)
(pk 9 37 0x1d56e7352e2f371632c32ac8296eb3985686ccefc79f76f92d6fa647fc96ec72bd102d90dd0d0e7f9e8ffc5227c174666db39a8f758742df980ef8dc9cd634de21a3c3a47e925a72fc26d345b666625c42ad728cde32b193781a0b23c06bf32cd7cbf6e427d6794165ed5c9249d82929b56665754c9a874de3bbd67c163735c5931a1c96bb08e667fe510a716d9aec0d0d378ec7f9c37ceae76132a09ce3c7a7f99a4b6df203476a983743b6feebd4234d1288b21cf1474b5419ab1afecfdde9126ae0c8765caa202f0653875ca0bb5c59ca891af5b126ac03fb59691f33eccbd6d8db759e8143fcd02c7c7a83597c9cd7b7635dc801b2d354d37b9aa2df5dbd496d5965cc99b395659e21cccf982c701a4257cd8951c69cd46bd58a80b9ae7179cc28dee7d06cc95366e531b8200c39cae43a2c3edaf36598f23d0d045506d5b3dd4a29bd06d582dd826c6574f09e3ff8f7343c5ed72c0c7a3b67cd7739a8bd06376acae4272cdea9449fdf817df9a4e6b2f8d99ae1f91))
(br 129
(br 162
(pk 7 20 0xc6552647f3608e45256494f739981ff273fa7cef8bc73744539e5c1e3dd23ec7ae8f86bb9452370f17e6562ae72b87d749e3d7b10cd83d970793cff47a4dbe2e1b93ce58f8689e6bde8564f4d)
(pk 9 29 0x71e514c6ed257269a8642f1ea4a7ec20be6ae9125d727d422fb50f7a8d5a7a597d8dc32d24214fb6e24f2b3cbe3d3960e6c6516513cd3324d3ed34d896d44f1abdaf9be5e3317a6edc9214eb05bb531057c5e2582da84e6ce56625d11a9ab4f0f02dd7ab7c7c0860cb97d90706495febe42394fdb8645e172dfd4d63c3d0bda638cf94f0478f0be79565dcea5c5f32a599d34e7f2908cc96d48f590b355d3dbae973c69fbd4e54b923ee012bfd25e1249359d47b952297b72f35e8a4bf3fc9a5f1eb9631c47a4b87bee0a193512e6c172fdea2d9267b651d80f1df91794f97a2c3f047201e6c3f6e1d7e648e59e0a4f3889ba43eb700d93ca7c629636b897a22f4113ae6c1b9c5522fb84e9eb0bc5678acd4afa4e74b208c61780b3258a9e318e4c55f66af80183a6009047c97bed4715698f584e6668d2cc4bb35f5bb9cc764d27fee4a30d092cca7dcfd49935a66bd700adff9e9574f8fb713e8b738bcd4ae4f7ab2873f63c2980eb16f4bde545))
(br 153
(br 152
(pk 8 29 0x1743e09cdf735df5ce36cbc53db833829e2b7dc1e6bbe8e8a9afd1b3ac1e195b88354e7a6bb9c1ffa96c0115383eb933ea4c93839d07c41904ecff07adef6c3c5f48cd4a6fb8ac5a4f86a3ee515b9f489e826395beb49ac1c6641a0ddf518e4d5b874d54e2b330c8070f67467ea73e934b6ccfc9d924c7d83d7f277e6d97da5ab923c647aac21ab7acc2d25081d4f41617d0b91addf2d521726a8f4d5f50b87a8c9ace9ae73248dc27c2e46b77242c2fa75c9d1127e9ae77f74db1b68f9a7aaf6d05f5aa9296209784f8374bd6a5d4672d22b005535349f007090c3)
(pk 9 28 0xd3dfa4d44221f3990a3d0dea161ee70582c3d26e76a07b94e75441b4c11ee41ce2f8c3f94b8cbf29dd7efc2273318f48442d3aa336a35f51aa59cc91a8ea370f867eb5c826aa59c9d58f8443e511df68f41b49a8abc2cf8f5aa375ebbf0f9588f43b2efd22cf9aebd0c8dcd43f74417d09f350f39afb08a4f8dc16d23e42214135739aeb7329cdcd29c0e4b392fd34727338bbf41953a8a0ffa27fe2f236a9c4d5afc2b010f9340159337398deb75e2a291e4f49a10783cdd603484bf388e28a0f49f78b2447a2deb48560f2e9351ec263974de4cd7010ae4926857af5692ffbf6d845460747acc663b3fe0dd2eb93a88d12e71ab59aadb1152c1ffa0f8b8b3f534351f6507a72291db3abd47b9cd67f874dc6a2223becb3f453c1a195b48e48b246db5cba2f23a982b233fc7ccca576a909b93422eb5eb9d25f7bf5f))
(pk 8 29 0x22a7af9c46ee507febeee75d77e6b88b6e2f355eacf0d5afc7c52a7daa6e25a5d4e6ac9bee2cfabac64be908bd64f259ccd7728dc3efbadd5c132bc11ae5712c1f5faca4cd62f24cdca77dd3db677fca1f088cd8d475ea89ab4f97cca3717a7ac866d4a8d6ae7517f9af53ef6e179971c7d1e2d70d5efd2e1f08ac8dc5427d3d7adb28b9855f5ef99dba1ae6da0e097c5ba08fb7364d9d5598c83fa1bc3a895b27b314e67d641fa8788e37453e797ad4587825f284fb3d22fba6f1e24500f7a48c38e3819ac267ac75b715b9)))))
(br 135
(pk 3 2 0x49cf12b5)
(br 147
(pk 9 27 0x53852031a8b80544ab2ba5be2391607da85a0daa4f29c2ef6aeb41b7b8dcbed501d24bcbd30a1f3c8d4501d24e5ab1e5bbe618a7678ac8aa9995aa2a558dd08a7679091f850d243c8ffa8abd1483dab6f70fbae17738bc3a5f75bbd0dec515f8a454f68603f7e3943dd02e1c54ec1732fdcc38e616d83a98d22a2656afc8dfa59dfe39362c3d57c2fabacf985cb386b9e1f33fda0f33d9c878f6398e5255ae9b7ea2a7d63bf3d41de9749ead9fe922b7dc541e5e8073d7c5f6433bf18bf7cf36c9e0f33ef7e467a283cdb33ea8d59ec38d7bd8e1e95d2c354bc22f73dca31f1152b89d09b4dd733c8d2c84d7665f23b328bdabd5072acdb5d7deec868d53e1ec37bd33e8a0cceebdfa7e0bbe58df110a8f394fe3855ba98d5201538a211678a6634d95603f59ad4700e997a3a0ffa8f7847b2f0db86e473de0e87c9ecf2101a4b6c7009b70e39d873dea721f07db6371acc7526967f7ea9c798e5ee7cd58f83edb28d6ddf99cd552639b8a8b0526b21c2ef13a16c7479ffaa6cf91eab36d8dbe21d232379d2c21cf488a8dc06aa6d3348f9b6f5bb81)
(br 113
(pk 5 21 0x2f5f25a816793c5506ec2f1707b3e01b55a9b6c275d177eef7d5d)
(br 119
(pk 3 5 0x178f285c5e5153b9)
(br 149
(pk 8 30 0x31dc9cce516cf73b569121842fb8dd6858b7d38b77ba0e1e62f6aa1c378213258822d84d6f969671c4cee40f38267871e0ac7ce6370af4bbc425e47de91eea0f9cc6e3a14d4c82cec43cd0061b5c39006ec2656e699dcf24c255b60dc3cc5b3ef941d458e55b3b7b8ac3c426f531b6ded088ab9c85d6eba459fdf81f6da450cf4e509a78ea3ae16787d229bdaa4f77bac5e75f7ebb7b41877bd9858d070dd6a242bb20d5241d3c760bfec5e826ae485fde17a4c71b3ec74333f38b9b0b4f6ada0aa6c20f12d1f638dd62dbb6a9861c590906e982f3e3ae090f781f17444b5dbbc076bcd97e71479da7548bbf1eb5)
(pk 8 31 0x5f5385bdaf54121329ae456ab501ce4cf1aef4823a49db8b8718a5a47bd716f05bf00fc1bd17edddb2f17c0d1376e0121632dd7e690e8a90addffce6eba58a71db173280f3f208bdb70f31c69175ce65e5fb3c962da907ca7210f2a35ae03c3a07ad758025e194052daaf6a67c87abe4da1e71065ebd32a28ebb52d920a458dfaf9359e5667d17d2482dfae6a5046b8b61922bd4fb447aadb3c38c6bfa5e07fc8e6dc766fdf4e078e99e2e6b1e35c6fd6e5f83efa92011bc9bac3a357f5571e4d32b9c5e3d6d83d5f4941dffc01422f07bddda1bbf61))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal hs ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2.result

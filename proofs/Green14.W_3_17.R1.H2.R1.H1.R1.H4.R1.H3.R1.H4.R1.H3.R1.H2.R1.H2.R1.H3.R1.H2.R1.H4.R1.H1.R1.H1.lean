import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1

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

private def cellTable : Nat := 0x4002ee00098759d580055c000ba001ba749d18007340036ce7b9c741cd3a6e61d472e001c900030392e440006200200719c580076c0041600038709c1386e04003d0dfb7c711bd800291bc6ece3b75000618005b9b86dcdcb6c729b580028400358d9b65000bd8004c1b06bcd8b5d00041800151ac6ae000586a9a98004e9a869e00142699a535ad240024e000ee689a180028c001f8cfb3c6819d346ce1b466e0018d00053332cc400422000050001f8008099464ccab250001b322c819663e001e46398d8001dc00080c5b14631898006298861ccbb0d000b48003f98460cc2b05000c78006d4000b6000210010a2fabe400078bdaf45f9792febc1805de000d25d9758006040016cb9ae45d171302b84002ba00069000d22dab616e5ae000f30009f2d2b416a59e00155000df8007e16458e001cf000392c2b04003d8afabc5895d2caae400166001d8569592b6ac4002c200195000ea80079c004320004c549512a6a8400384a7a9c5514d2aaa615652caba94599492dea419a51e0014f000c18005d14450ca2a85000d08000940034c9fa7d000d927a9e1404ee001624e93980021c0012c9ba6d0002880014c000ce000264c93180002400436001704b92d80004c0000c95a544b12925e9413049e002284992526692400442001fa4892180074c000220000c4791d23e8e12046c91a344d1198005411845c9aa2c4e1152828a4002be000ce449118003940013487a1d000d18000d4003c600213000492128410a41e001dc419052168210c40c86a04441018003340018a000443f8fd800674003a2001bc3e8f91f67c0fc3dc7f9ec400f52267a40018e00103000641e2780f23be000b900024800700ec3ae000743a8e91da744002b6000ac398e51ce720ee38e001c50006e1c2704002a46f9bd00044800660dc36c6e9b5000e5800778d835e00090358d58006a8d434e0010a348d180035c002946799c340cd1b2660e232c79994518c98002ec001386398d0006d18a624002120010e308c1186604003620016c2f8bd800524002785d9742f0b980061c003205b96d000b316a5a0b82cc5f9650003f8008240044e002222b8ad80085c0041c559542b0a98007bc000445394d0000f800070a428c529442a0a18007ac000544f93c2809d15e4e4003ee001ae268991364c0b025e0007c25895800344000f049924250918005fc000ae00225000fe11a4608e22e001f0228898000b4003ac4390d0000c8000a08420c429042208111e400901fe000eb000730fa3e07e1ee000bf000b9800210781dc3c8ed000c98001b4000d4398e5000470e2380741be001461b86d0ea3607a1ac588d50005480065c000e20007a198650ce3206818e000d9000990c23006217e001c7001038001785c16c2e8b5000258001085815e00033000000aa2a05614c2c8a5001060a2284002f82789d000dc09a2640015c25895000468002ac001002388c12045092224003120019a108418006a0400fe000bd000fa07a1e40045a001fe0e839800050380de002040d835800780340ce0012a0c8310761803e0bc2185c1782d8005ac001c60019e0a829056144001f6000b00982504e1240011600124088218006102007e000ca0781d8003a4000ca000630002780000c004540b82d0002302a0a4003e409824060118008740005c0781c0400d032064000dc05814068098004480801c0d80c070050460202c00c3480432001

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
    ClosedState (140 - 5) 279 (0x42004100010000000000000000000000000000, 0x10491000410000000000000000000000000000000) :=
(br 184
(br 146
(br 168
(br 92
(pk 7 19 0x1ea16ef9b5e96c77553a52a0c094983d0c83570f80aaaa54b9a5fb9688f5ac2ff2894774bb34ae1f31738f38e543bbfeec4d97683253715c2b1e5e131cce67194f98d9a1d3b8dcc9ef867e488e1771d78e2da5c743f063df61028650f14aacd3377e5e178f97e17cefe8d0dc1f1aef)
(br 220
(pk 6 20 0x315fa9385b8e7eb699f83c6bbe7798b07fcd8a0f5dbfbfcef00ac5f7f3a8fffa71f925d75662ce9fe2f37230eb2e5701df3f78e8c8b2198cda146e9335b172cfb8992d5dd3f89)
(br 228
(pk 7 22 0x10c75ef17fae14c6136c59197b6992e4bb418ec28fc2be31865c1f32adbbc61131b7121d17afc146dcd2d8daf5c97bce4b08b626c4e6c448b6ef19c436d5fcb0ce23369fcdce4b35d64fc347464ddc436d62492c584cf42f7f3b81aef3083d7e4916dfa3717bf9bb9b6ec2edc93bb284dda325b19c92f185e7)
(br 236
(pk 7 23 0x5c9dc921d524ab5d572c59ebaebf0535cb2f28e5c0d3262131de0927e4cb1e392b0faae4ef47e3724bef940d0566a3f02792b675b08652e310c70fa3c921d14f9b62a8e14ee3f9785e6e7dd6d1a871fc68fc281595c6eed3773ffeefd3c6646118e7265c3a2f7785e615ffbaeb9025fa97193095dc5265b35bad7f2d3f)
(br 244
(pk 7 25 0x1a28627a22b7f339d43e9662d2f9c6efb6c6ded71c1b2e8fc8ffb83117fc7c90eac2551a46e72d87c6233aa41e3a57055d5ab68a78d84376ee137258905fe4cb2ee27e33812a52979d262f416e3a5dda8fdf728c6702b0ea5f0f8626e97231fd85b6d8928e5a353fc9e119bb9d26e39843ab68c21e1f28d6c1f57bb03cba9d5ef2b86b129767)
(br 252
(pk 8 41 0x73192bbacd6697e96c5462bfa39bb8522af8bb9c97a9c258122c531d5a98cd552ba984ebda289426c49470b466bd059e9cd94ca65fc1f7e8d3294649654f8c5d6e7053926eb390afe5aea570788f1afea902e8a725e83ebf5bd2fc709712fb9842686259de1a777dcaeaafd13f9cc4cb875196258b3f9b814752e8fd0b7dc092b87f2837451fd841f18ade6c0d17bc6b949b8e3b8c48fc287e3922347e18efe576ac15368f11e49758eec4b8e18e8fe8e5c23e70646bfcff0a05ca19eb35afe591ebf2482b7d40ac8966b9cf40d567416632dbfdf7f7702b9f453c682d853f)
(br 193
(pk 7 21 0x194d5dd44c54920fc671fefe1e11dd5470b931c2b16c491e0be15fdacffbf0c869b8643705aa0f5d4557e051f62736328befe2db5bd01f1e6ee4a1b9b7f4c9deaa37501c9282dd70f9921c90caa5e9ae2af9ac1b677bb9857f2c1f57)
(br 221
(pk 9 30 0x25025f19e5bc6311dd2e49e48770d3692c638c48c7f54bde0a1498dfeddd058371dc27c90a418eda0ea62fe727fc236ee0bfc97797725854d46e97178ee1dc8cda4b725249631cff7596c163f06c1617cfeff6efa8107205965d4ea82cb61331bfcabe195fe502ed0ee46657fb7716dd64d63f36863f704665fe2af925de1d97cfc191a3f85157c1a05967b91b35d60f1d506577e9c90c73aa28730bbc72d2ec4d19fdaf046aa158a33bae2f08db46e18e571fefd2e05cd28cea82d071e7243ba5c92233227bfa0c753acdccd1b9783dfabf1d2b8ed73919c98fc67417f0902396ab46fd2bafcfe82c92838fcd82fbfa7def62c2633b12a93bdda977a12cee7f4325f2bee4b6d25cf81596d059e98dffeee51a0b47ec22488db6d2e77a5d01c0d0729abfd52e38cd4331eca31a33fb9c14da3f8648cce25d357d20d4b7682b33f0e9d5e832fe31c18f4072503059dac31585d5e9b525da78f926119c5dc753df0584678cddd25da972f8b71fb17a286eec584c7717a495dc730863a3f35efba5dda778683507fe4e7e1a6bc5dc750dd2e4d46747e18e4612bbd8b0be2b32e247fa039875328d7507a0b47e977bd893bcae976712d0b7bd89099bba3dce42e5d95f7294c68d265b3ddf5)
(br 268
(pk 2 1 0x2b7f)
(br 235
(pk 7 21 0x6eee3837af466d59c31d059e86218bd73052d87dfaa3bf9c96147e28c699c0ee6f461aeb1d77834bc6928f92577bdeee34ae2f551ba3f478ee7a8fef46d0f0be4ac591875df514c33890685f0fc92d595d3e7a11dd51e1f739ce26c4e7e725466ee5714d893bece278da145e3bb16eb5f8abeb39ecb136c39b)
(pk 9 25 0xc306d50689875a96db624eb778753a1d2f06b8ee677994ea6c249d43c371dfd065ebbf5476268c8647bea2ea47ab0eab8d21b91f97f24c6d59add6bf3d9647e2f6252ef77050d549ad0598daf28cefb3886494b610ea125fc743edf53774be501efe461751dccef0efe8375611abb1205650ef37ff0fa0b7bbb7d4a234c21afed6308d25d6bf358abe7b2c3ff252ecf9f99432f84d21d68f1431c6e97aa3a1f28f9cd5928fe1e099c906bfd541b16a3b56c4a6c6ee3aefa83b990d0f96dab377359865bf4aea28755524ead5bf4170ea14768c2ff695cbf2f6db72505984261912b534a41197cea136ad752b9770ebbea2989b0fa5c6e3a1bfe95ce4fbf3f195258b7dd2e570c719cddcefb3b1251828dc6209eac31cc66b0c5b40a92052af985d6bf37759cf659c714da9bdf1fe6c1b5543e33989c95b0a05bf4b846ef06978774b924a83496466e78d863c7fd503fbf1b7987cef39cdc5e36eadfa3f9d2b9af39c677e8a87cef8f0ccb8152677985da18e1f47e3afd6faad830853116cce1d5b51ee77e95d2e6acdd89cd9c91ce62339bb85b39c91896ce38d759b4d6615fb167b2ca81)))))))))))
(br 157
(br 107
(pk 5 22 0x1a2aca8775bee46aefa7c9eed9869716c2b8ee7628cade49269de33)
(br 114
(pk 7 21 0x39dc716c6a8e74afc92ba82b7622aa4d9befe932aa113f46e3afd8b2177e88abe028df93670b8461a5b75def653a815bf05c868f76ca1bf5cda2fdfe2811a02be38364c42e4ade98542f1aef0ea97eb037e4e7e5590916c6a690bcb0ea51cb4f2abd)
(br 127
(pk 8 19 0xbb15df2db36589719989bb2ece5f8e45fb8f753497fa258977f75c764a5da70599ad27399276f8f542f71c69fe90dca1895c260fddf30df76687cca7ed5bf17f979d8b2a2ba58bfac6928f1ecafd073c70a97b9dd6752597cbbf758cdd71cba86a5f650ce2c96d239de902b82cbfc49af698420997b9c7758ab9765a5c29b49e1b38bec492977f42567efd7f147967f35e23abbb29a4ea443936a51b16e88fc76258b24947d338fdb77cc34bbeecd0f96ccbd6ef)
(pk 9 29 0x4d8bd26a2250d07e9719dd72dad59ab789a09528856c4fc68ea148f2f7dd0e64831ca26c69979c8fd307f7e97aa71c5f5cb14856a9f320d0f06a1ccb7ee4b9cb6323e71c49955ddf83fa8106cfb92ebb3f571979205aa35dd1d439349095e5821974419c2396bb07eb7854396a2a34ca4517d54b9947c660fff0579cd6b54bbee2f7ea0f66b88ea5749a1d7e64d882a2dff98a2f02486a83f77c3e6555e725b8e757842a5b4b6263c2e930a0f2bd38ae052ea82c259aea3a6ec5892160389b9c86b16c5bf042bfa38ce547cbfebabbbae048687cf751c15a058962de10bdfd1192ddd13615e6ba8e574c1297e55f76926c65472dbaf9ada79477c7e5c1295079d4ca0a325ba728e59138e498fbbc29d6ea9c9234988b9c842ecd4f8cc455158ade962e935ec4677f911911cdf1d492235519df95d1e77bd09f0a5f87dd785a6966fa5c75198d7c97f9de1bd616dcf556a1f43853f244ab5628ea14c99274a5c3af1c9b259880bc9eb153bc9a0d2f0ea77c34945e64a7dfc05ff490144755ebee9e24c1a57bf725cee39524ec54e5b4b3dfd))))
(br 161
(br 135
(pk 5 13 0x4ff4dd615ba5de3975348489257eaa83a94da33)
(br 127
(pk 8 25 0x4b8bfd31157554ef4bb897fc759cd2431a4cdc90d3b7dc4db9d5d895d8ae3e2fb89d237dc48f4ce7e4baf8ccef518b925e397234c5519eeed9cd34356fba71e5e3c2a268ec431fe6bb0bf7442ef07c35ef5bc9fa8ec65d999d40ac78f86834c3aaa28ae09b16a3bf119ee52bbcd25fa18efe60ff24b5aa5caec6cb1a5cce77ffe086c5ae84cecd39b0ba3effe6e70d2bb165f586dae4774bbfdccd64306ddf8ec9b5bc6f1dd2ec32ffac971aed92ee386b9afc86378f98b7f0dee6131d4374c88aa1fe4887a65df7c61ae798c7f71c95596d635a3dfce3b929bab)
(pk 9 29 0x3b0ef8e1df3a4d722fd348f23caefd26ced761df1d5d1ebb0798dc95d5bc8a5d331f3689ffd07f9ffb14e388bab2fc3e736ad7e4966f9d072fcde5fc9bfc2fc7e3d62d37fa8a0e4db1676d2541558afd46335de610c7c3c8fd5b154ea2bb7e95cfe92de0f1a6fcbf11577e86f7fa9cabe61df898dee4f83aa3c7cbbd58ccaa88b80a54bfbbaa47876ae34dfa0e5d4d877fa3fa40f37877d58d210216a9b4d5ffda89a1de4dde2e9b5cc1f51a6d445bf6687cbb7255fe3477d35cdfafb9de57724615df8d02a8a7bcecbfd339244ebb4d77da5fe28e4b4c34a90c7c66d60fd6d62a199258e22edbf07eb78d7c920f671acde73331dce73a875175d7f95de8d30d75c7c55e6dfebb769d2497ddc930d55c75bd9b2e1a6f57e6fb14350d754e77befd61cec5ef0a359985d4ea231d559c755d4bcb1543b1fa359ccda691e7539fb42f998c6f576fb80b8a1f1a31dbc97c74f)))
(br 163
(br 132
(pk 8 24 0x589c917ede86a44fee768bcc73e771c7c11e62e07f7e94177e5b162e74a1f3dc774a56a9b5196ae78f49868228edceb787f93444d8d2e6a2a31e9930987d2919d8b2bf50d4796dac34b9e8ab145706189ce77ed8fbad0736a95c71dd261a5b3f8cd7562d893d41936e73e730c6dec55aafcbf321f26aec342e9fff39aed8a129130c9b0e707e464efcb51f1a5e173ca47d10d2a094ff33bd131e7c55953a2c41f7e1a3b5bcb63a836327c3a03ebbb9fd0b17c092db4785f29adcc7f9f0fef73bb88917cb7c93d2346159ee3bac5c97fdaa3dccf409e716dfeda5d42fe5e3975725fe338eb8b0aa9442b5c9563b51588e9ade166dcddf47df835620fc0962b1d5)
(br 100
(pk 6 19 0x263fac3eef96f2994cb360a87812691a0fa12599432861ecd31bd034ca5e29cf9c8f151707d2c64f5be0cb12131ddfee643969e4b07df9ad064b1bec4bf035363be29d)
(br 102
(pk 7 20 0x25aaed7388a6313e4955ad3e12367bb31f92a39af59e3d7e2ada41a34918b9ebd5798cb1e690f5656818fe6134305f127354f84cc76218a229b4ab77f287d763b098be4fe485d26eba7399110d454e75a3)
(br 92
(pk 9 29 0x2a809295086a3c2e82d67034502556a6311255166d47025140e50ba8ecda6baa4c6220d2a9b09b3b22826e7d75f8ee048ea735ff6256a171519d35d9b25137453e22c3532a957204a0e3b90a3cb78aeb0f4b64acd1d9d7a0e3788d4445ac6547a0b6285eaa6387c1143e627bbddc9fbac1f692fd89025452951ca2809227b83f753af5484fbe9f095ead58a0f77f93634da5fa440956e6b7a96aa0e12ad8347f2a184d90ad473d575263c1843ef867739cde919c9bb0f888cadabb157e89777e5bc343e77eec55f5fa0e5436897be58e23affaf84a1a93214196f5fa1866884af40ff3f74eac51e48f4346735956130b7c911a46c845bf7731d54d751d062a8d4310f3608131158f1db7c4d8ab94cbc7140a4dd663115d9a4cac49947cebf32a26d089b1713677cce696b07532c35eb9295714e735c654de6c52e5263ad83ee673cd24fbe4fc31b7bc273d5afc64f70eda40c4972b9afea854343eb55534a63a191e12afc762a26fff28862a3bbffddc4de6cefeadbe1e19c6256fbeaa5feac46551b7a3a9beeb89aeddcf7147fbdcd9d)
(br 75
(pk 8 21 0x734d0f9af6ada989a5a8d71dfd8b07b8e670674d491dcda27f2626f38347c358d3ac4919c93f96c49f77099d86d5c9ccee1f5bd261a3a46c519cc46d2218807bf8fa0dce46eb3583a87b4862b55bcede75298c77663d50eab63ab1ca9b3865ce86bf24ac455261fe61d4de3f83e46770ea5f03ea426538a8696da4d4ece10d5fc2eb3fbdab1fc4c755d53e1d95aa6a63a9d627beef88c3e958ee7a92b159c652f84c6771d62e7e48ecaa7547393ab218aa0ddabab12df75f)
(pk 9 26 0x28eacd63a7a83211d7535faea2f9bec4f7ce975f7f9ef0abfc9efd4751fd0f56c59cfc9314e9be3f97d892316cca755bce91d0be33b1246ebeb1c7248c759a339d22af9e8ec920f5ff68caf7b56febaa8ce49d3938b1d84c21d4c886be48ef6b124a279b472756771d16cce1196c7ce48aafc926ff08ba878ead7834b64d47e6130ce490b235fac47c7a4ce23cbf1f725ff161e97f3b1fde8f5e3e443921f92f6804ac792c5925e33d4f4b57ce0dc4baff303f8efab078ce379b42e83eff26ce3d1df7fe48342be33d237adeff0efc71fefd07233167637c4c7a5f624bf393df10cc583f7f625c717c8c10c9552d5afd75625d719e8ddfed3fc670bf466a36c4adbaf823309e90fc0936b8e4c70ea675d5896f9cf3e83e5068f5fa94794923fdfa7de1231ffbe219bccac63ff38772ad398f07510fbe92e75d87d53ec4ad8237f218ab5f8a1fe477e23ae46f41c7708c698b5b31b8e6bce4b9c26c58129ff7baf98b6f9df2fb139b0269f5f9d2ca255d7bef7771d89b3d5))))))
(br 76
(pk 6 25 0x68372ae88ade8f41b996bc4672d9747dfe9f16ac6741f9324facffe7196ab8f7e6287dfbc924b18eabaa7cf475fe24fbbb9d5dc8fbf0b9a5cce928c8d26bbd58de0f)
(pk 9 32 0x19b920f85729a7541f61bad067a96554f2689eaab60ffdc67df0c776c8ac211572e7462a2b1324465f624c56d2ed1b5623a3d2d54a310e9474cbd6325c56f963b19694768920e433247c4714aa32d6db99b83a5f22447830447d72770ef6c5d1d4dc6d2faa4f5cc1e9f0d332592d0e3a8c5f72accc33ff47b349a830bcb098ecda317fabb8856c496c662d563449fd1cab3370626d5c838fba7243bab9d0ebd0393a3437218ef583ca3ab0b7953e5587cf73d0d0ecf4e90a8e985ba3558cd59da1ecadda0e5560fb5eb566a3c4a42768bb1863338715f11d6796319d43ab4875e6971d11a7991362d6592b572adfaa5656988e37b56ff34869b86e96a507a1aa9076b731d1abd32a17d3432f4a5230c6eefc2b96a3342c42b1ef4426e48ee59974c747e9d7a2baec190947725a6252ad8a1f5ca0e3ced28cea9e64d3d59a75524318f5a6973a643e232dafd768f4b358ac98e4862e2e3826666eebbad4a652e5f9193f73359c7ed9cdeaed262a4d5de7))))))
(br 114
(br 126
(pk 9 31 0xab3197520ed68642570bacdc934e7d4700a8877c1fd52daecd659deacb142a562d7301e50f42acc02358d1f0348806113c60fa27bfa6f4b022522c03a902db9e34d14cef3d41aa2aeeca5f0442f247f05328884c539f2d1a7459a018356d24b7b506b4ffc6996f6b28061445849e3f089f932d6dbf1adcaeb798cb614b149a6169aa40609e514cefb22d4daca5b1bd1fcf9359a6708f1c2f0583837e5bf006bfcd41c3595e13a951652e2d725c707d5e590da4c57b586f2312e3e5e16db95e208a15077bcf492b28fcd2177151caeb3eb05c0d17268be7c86e64f951fd54c66121aced62bd25ef2134c6ff5a4cb65a28eb593057598ec954e2549b030168892b6ed41c06baa8f94039e2abae6d6280f4cc8ca1477319ad9a190dafdc4ae2f4b9d)
(br 161
(br 133
(pk 7 22 0x34a6b6dfad43bdd98a7a14a3961dd09de2d01885754a52b05114697e1f4b01927ac2d5d8680d3c5d9dc4c8f97008fe14c345ab28395279de96ebff25d072ffb4473bf8e47afe881fe775869cf7e83b4cdc73374b86f5407c48f053f84c9b9f)
(br 199
(pk 9 34 0x5567cf9acf567e4d4b26d35d07009ebac149f4f5d9f7a256df8fd6bb25137130add5cc3ba88467da6204a37e4fd69660ebac79e3478dc06ad0df9992eb1de2592eaeface8a09d9d8133f0be26eb4911ce77aaa4132bb993c6ffe0decaa8e88bac45e223f4c02033588117c45d6974631746724bad11e26ad1d4b9f6ee76aff8e00ab41bc7b884f4dc734fb4f4940add477102c5aa4d3b2013d3f688069e83834167e3dfe4610ac6e7a6b26d2923c8a96f7a0e2faa4f51eb460bf1ec59eaa495856ff3a83ed21f1dd2655a9572b57685bc49f93575f1b8e1f567ebf398814987c88d251c7d6abf6295615aae3dd87a48b35ef06d7eb215d616b353ccf4fac92689fa01d51a34aeaaf2ec8fd5a49aa73a6b8ed61dc6b278fc79df26b6854e4f12576403c59926d27e14d34cf1a34d17f9b9ce6787c6c1c74023fc2bd7f)
(pk 9 29 0x1517fcec5a59baea9f7125dc9cfd65159afd0a851fd64b7c780d3c62f9c92fd5cb8a8aea751d3886f45fa222f8812c9450a3c02fd62c44f5fcb2fd7a981593d44aa92117cab3bc02033d4b7e82e5a752b51fcb83ea01a78ecfaea13c4def1117c131b93e8d72597a8df0dc8faa3afd27d91771136805fcc5888ab7f3a9c576cdad1cfc9e3967ba81f0552b36ecaeb2e74fbacb9371d4b278048cf701e724b0b79868bab5835fd1f557227d3ffc0ae6215a4d72aeeba95623d624d3c0cf5ffa3597656fcbf573d00976278d31b8eb95f92c2d17116fa251c5b9a93683b4caeeb01b99acdc753f07c1f2ab24da0e47b486f7e4fc15fe2c8fe681f2fcdc45ffcf4d6aeb09abd7ee24d77d72494ad9a739bc1ff0a5c372d37c239eeb41dac2d06e5bcd3c1bf377935ceffd0c6158fd40872839b426a53bd7e847fa7a4c3eeb36a3d7ec5863a165581be2e3818099ad6a2ee299564dadd4655a65a6d67e233e2782b34ab710bafe58698fafd2e3c375f80e8c131756ac90ab846b70ee57a0e4d9b49f8b4ef058f0881dd4f40347)))
(pk 9 31 0x8ba6cf71dda54af34c8118f2bee69f246995aa15e6b34b01be498d06e7512daccb4e6cbd60d4342eb82ef3cb5cc44c6177f6b10cc883427f09d6ace2a8d62da6e61775d943ead784ab47a88ad90a98edcca746fc5460a2bc57c996f4a6d04da6e77dd6a935d810af2d1b22537868b26ea541b8e7f36b9a4c1b0d3229429acaf2ee597dc4566894ab499fc9adf19f9f84d52c5bde250d2dcbbd69551ee771caf1159e932ad9a573d21b99ac6f2c022224d449357869ce6f4e52c5127e6f3d463e766db888bb8ea33a82e05d5e3372961a0d8b217286f49057c2a5bf5cf4a7278e0583a8c8c1356b8ebb2bc14ebb20d8a82634fe7a3a8888e5609a589fe536a56838af7a632d6ecc504f9cc218e7a591a85047448a2ec5cdf5a98d2f34a2323403da1845f55d3194b5b80546435486d0ac6e3a0e49ba8023239ecac711818578d3ee57d17389745861f05e4ce7835d40b913259b31bf8af0d822e486b9d2991d1ad0c0205d4402a53f9b58d341303e2528af1fd8d5a73f356b0ba887cabfe832b8c6f4391ac150c0a7bcc6b0bf94c5135d4a8fe65a2adcf20c35261f56556ac8cbacd27a063a01288a216b65a1bf)))
(br 170
(br 126
(br 135
(pk 5 18 0x8b1a81683bddc7661ba17be9c6b77bc25d3624bf15ff0ad93fc36e26d)
(br 147
(pk 8 22 0x3f544882a3f624767bb025896dbb51fb36309dcf8b13b2f08c3a947f30bb6d362466b759a890eea4fa88ceba43ca6260e1858a9bc43b17b183375c6374b1caba90dc5540cba43a68ce175c98422621de541dc5ef1358cc921acc7cb95990d9544f70f8dc0bddf55261269d24d5e335e970cec96688d67514563bf8b1b23ea607b49f8ac330d6280b7bc9f97839527d14d2eebc54dbdd44443d32d)
(pk 9 35 0x1753af8a175bacb4dc41b0d51c6719b363b6521a0e3f97e02eeb369f0d41c5a3b5b98ce3698cd6418645dd6a6abf51998c699fc50b83695b025adbcab6262688ecbf3de222506ea94c5dabe13fec975c794fa8f16dafc629f111da567f99c22b75beef32ead3624c6bb19c7601644c807f9467aabb624663b1695e7d478cb7cc4aeb69a6baa776c5a55a56b159498182d6b2becc3155732c74ac43e49a606b265b13160e41faccac5ba176ae5173af44ee1483fea5c432257e3369ac80d6e1dcec5e0d877e6bb39ff98d2e4d169923e0a615897f87d2b07c35622ee4fa8f740c1a14c2d100ea44f852a9b2e4aa93eaf5ba5cb49f51c1b2c96b9b13941a57f10fb9bbf2e8d601816429f0d57707f9935db7f8e70d5c486e447438b594bbc92988b718abe6bd674bb12443b16e98229ee0a559fd1eca3eb8ee8dba6c49296a0ae22f588bbbb57446b76258abf8395)))
(br 121
(pk 9 32 0x549369759c9b376d760d8ee9775dfe5ad539cbd6e59968775a96724eb5d3f88e3be6225df1b02c507b75ef3ef8c947d056718e644bec4833cab7baa89ccf7b99ea0eb9199f544e72f92c4991ff740ce63985d1e4a7195ec491831d775eab9d16a394eb7b905fc34ad295ba5f558ab4f41b7bc662be8ef09f44721626a45c9845b06a55aaea93b3196a8c5bb6f7ea9ae34d98bc46bdf806e305d664508bcce75d3b15e5a54280373bae2b343a5c5e2d5b8cbac7ce4b9adc3e7b92dde3d1dff8a96f455243818563d3cf86e7fd0cbad767aba8ee2d784065fabc3e2bcbdef4b5715eb78edcecd9a4f7555d85cda8ecf53ebd7957c92b8eef09c67b96d992c497eb95bcf70b8cd89b13ae0c77d5279915dce1b0ccb43bc8be4f10ee2de65f8ecbc438c9ba23967f073ccaee2eb178363e20d6264620e6eb9c0c7240d8e5f4ef169c6c48be0382c186eb28655c945d96832faab98aef77027840cb5ad3c2a3baee6eb3a52e871d953513ef6ced2d221d94444bc5a03ff37)
(br 101
(br 161
(pk 8 23 0x55fe3bf30ec9a154fadc7c965a0fc7ace791e0602dad505e88cec50e01ddb2dc7f3c1b28eaef1e43c7e15774b9bfc503696e72d2e7fce4d2876c576fb44bcf7783e2d838d243df87e89059c4ecdf1d45f91bb7fa94b19673969ce1baa43818e741cb4530190da687b26e738ecba77f35ff58daf47f9a7c92d35e7879934a27625096c44085afe597a0fc39de4b9f0a81a7876bb349b52eeb2adfbf4e351c3e7ad64b9d)
(br 181
(pk 8 25 0xbf37ca97606b716a59ce2e55f7ec52dcb47f0d90cdaed9b806b75de61b8b4861bd6986a94ff59525780ec8bf5798b77f457928aadc763aa3eabf552cd836334f90d47318b565ac5ffead49b0705556e5d63b5aa4cc35b8e4d51980c3dcdeca8a58896a0ced432ddc91147f435d42dca8355188889447cca96b24c7fb9ba63cf0863ae7ab6cc0d841cef2d37b2b75f8f974c8da41fe9d)
(pk 9 30 0x2814c999ac0ae356876cfcdf569af1d4c6ff02b3bea847f4ed186061f1911ba552cf3eea568cfde195db9d44ef08e25aba62aae5fd762d7fbac3e5999a928db85b93e46fa6bd959e37589d9ee05ad5d7125d0197c32baae51195d05960291b4c1b5baea56dde608eaacc3b053bc454a2f9906cb8b4d62a58e79a76e377e946b4ae96b508eaf06d779256994c9d0c87caf057fbea52314f3d47fca7bbacdf4fbf5ccd63a3728e78e4c38a433ef0533be715f74ff0b95eaa7ba7cebc61cf5d0a715b28de593ee7d3b26d41c07eaf28e28af36d9b36a94510a726e816ea458928985750faeff81475e9ce2be8d4962065c888c5ce55bfc8f937341a95627a6187d9227e471cfc91d8399445fe1f52bb99a47562a55d739e986930f8e41b872a967b2a0c6633abd751152b9dda6187dff0e1f5fc37e647b9dd11f756391f9b23dbeb77e95c6654e48742f586d88b92a276062afa2648a86c51963b3772ad72a9150189446b40abaaca1873aaa2a54190d6fc97e95d0e1f1dae99bf)))
(br 91
(br 161
(pk 8 23 0x1ce2aced7e7187678e93d4a1ef0e77bded35ba69ceb24d5b8eb625a913da0547afc753f0878f597d15c96e91e1de7bac9e3aa59f33e899e3bc481d25588ea6b5176b991626ea5bc1d76ed88aa222e726836e48ed8928c94e77b84dc38fb026e0fa794614aaab5d65845c469a2732afd75b3c69ba976c49e3a5f13ce7aa5dbf5d4aefd7a050dc9e63155a88b4c6629f396b6e5bffc3e78cecb30e5967bf8fa0dac9a49eff75cfaea5567d12d)
(pk 9 34 0xc48ab4c223a0e515a984dddfa1f02c9ff9cf7646a5d4d0e465bae75d907b719c444662f69854a46bc93923423c4a551768c5a6ba8ccf4fa2aa387d06b293731b9753a1afd7f2cead0d9747babe3aaea9c8c5310ded25857f8cda6513daa2ed57f418c3e715e4ce486d897e9756364151aa293416056c4f11fc8eaf15ea2ed3b64ca21b1623aabc15b122bc8e7a8387dc59215c89f4d2a29352a0e0a38eaaca3c2d4de8cb04a9a39072f435ccc8c90ee6e2a99b527e61aeca37f7496d2bab127d33dc9d4c66fd2b86f6433b1599960c2fa79e8ef9f05bdde3930e59f4fe333ded0fbc91aaf18967d92ccb2d0af1c8ba39590d5d9bb3cb25ae70a6fe75019cea2fabc37d4d3e7a7d4193435fa3ae64644cf16b14edbf0b79c665432e70c8d30c7572eb1edd630c88fd75de394fb0ac675d5ce22eb3599fc454757e3e72575726311758687ffe1c2a84a6212e798429f45dff7199227e6e51c4dfab41132b1e27798d3e2d0474f5cb3cee973b))
(pk 9 26 0x4b2cdc156a0375ce3251da0e631b95388ef12054319a8ea23dff4e72ad2e6d7bc9b41d75055d3490f982bcc2aae3e7a28c6e4a0ef3f8b590e9e9f592eb3f1b856723b1cf7fccbb874b9753e064f0ee44b88db3598cef41c7c2d268ec5437d34faabde4f21cea6facae80f3ca52dc2a5c7b9bb3d72ba4a53399c916e79e8cf7b9b99f44e4dd33dace7bf3ae2d8727d3ccf970071f8f8b9cf5f8a93f62a899f0e975d3b0864a6261c0b1e96f724b49b0775e128e26f0eeb5282b15750cea4bb6b0fb0ea562e798bfa399ac959ea56288ead19aa53fef3c251df6c846ed0d8d65d48ae8cca9b2ed578447745073981b2554bd2d554d2393ccdc75759ad44be1933ecd95e0dbde6b699e9eaa917d074f0370d95e7abaa89849bb87d8afa838ea4fd48cc063b69bb6358dc457569f69be15fd2d7f1d)))))
(br 98
(br 186
(pk 9 29 0x14ec8c77433e3150f8f72586dd3285cca4c2b4dd06cf171505a37e3fd0b8772454455c984bb263bf697ead7a51f8ca6ea222cac375d0305f9cad159f2e8326e3a8fc459ec6ef0ffba66e057e11321c97e8624b18759f3e24956434f98e560a4b2ff0e4388d1ad1575984833a87b98dfeba6eb327a4c7bacc567c873206499c6ed8de55badc9e70ea21bfd46e4f48898cad558c6c2669512ee7b51f92e4c4504555cfb9c28c64f51358cd66c4b3cadba2aeb4f8c89a118d7e5b1bcbf9375c743eeb73a3f679841a07c4e775b15c462492d83f7ec4a1c936495a6e1d52b19ab4fa649a4de2e984280ea807fa56cb08d5bc913c56929bbbe9c2bc51ee498df75badeb934bacdc34f4b74f35afc8913c23f537f23deeb7889ef30184ce2df4b37964fffe66bbc2a37c4837bfa21bccd4f5ff8443cb739a454e7aeefb8cd8909e789f3e439f73a947409c6eb13c8af08454b9f3bca3720dffd562df3564aee756981a9bc873b9d63bf1388149e97f2a22f3d51c481156d222fe842aae73f4afdd720b559a463eb115c94fa9d8d41b929d21f514fb988bbdfa1df89cc29edd2eb89d2f)
(br 210
(pk 9 29 0x7fbb5ae715f9e1a0dc759e44ba7f8709b7f101da2964526f87c273e1b93d5e59e71a0352ad40907cdb2bdce18ebb18b3d92738f6b5766d11a938acd0c55fe6789e371521db59e04aec0d72ff232cab5744f031d930ea1d5fc36844201b9aabf95e4312eb4c8ff72ba92eceff4903703739e9ad6f875dace9f7f90c5401c3ab6cd1e3aca6601e995a0df2467d969a9572ebad57492ff72477b41437093728f724c306d76377adaa47d9288508f6954343ead49a1de16781806110abb52f38095156e539947ca1a64e68673557a0a8dce9b259ef9ad5a222678c262251e7a4442f5b2d750a94a6e663b7e3f86f7434ff8daaa442a4cfaf085d22140a09528cb8a1f9976b4030deb5922b7adde1bab506e486c0aba6920f9275d6aec3f66599f4ade6027295006a5ba933d479de648abc2bf569990e3ab29e95e334f3fdc92695e5b06c85267aa500e3ff40511ba57b920d9cceb2e9c0a01b9eab9a58f18280654f4e74e59e77f235d2c97c9bf2cb3c5f3d29626726b53e6f)
(br 194
(pk 8 29 0x7187b2ba2e8d6680dfe437699a09bf00db401813769c5f96d9eeb3bd64869586f761f0d034915ee3a6a50ec9893a7ba83adfb29e88bfd06cf7593d662e2bc365397effcd650d1147e96141555433e76d9ea549ae7b5fe4da56eb42fbbc285a7c4ab51d18b4c3e490e96a6eab7e5dba836c64b0fe09d93d36abc13ff0c9ba2e67912d50cb2c62bc377e3fe99778a9d66fda206e1b74621f0dec9ebf506652a4f59abd4e9f76bacc67797e1be488631addb8f181801f8d2f3445c93dbf3c74e5ff7d3e6f)
(pk 9 26 0x171ec9bb59a3d231de35c90f87a2fcf0e0d8e705ecc3a3d958a9f21b99ae5886d40fa14d34571223796659a7b99563727cab140969bfc0c1436d5105bfd5376b46d43a9544dfe495b06024a9344d579f426e55281364cbfa76b35cee233cc36e50d854b2eb8cc657567abc6822049ac2872e62bcde580b5506f456fdcde36b9d45c50cca1a42933d418e6559574f41206213b7e66c0a7a5ef0f8ddb6dd7dc92ff5368a1cf306cbafa725de195dad17488dcef558f398ea7d2a155d51269dfe10a52f80ee934472bc05bbc924dde0d9c9052315691dee49b566663bd94669e73724ef7154b343e578367a42a50731e93fd2723702f265d3806736d2e54a13e21b9dc1473818e354cde6fe578ee540aaaf46695018da9eb787ea4e7cf2cb497e0a4d71f08af21d13befbb9f921e91e9aa3bb9dda872309b6694dda9cbdfa9f32af84858fd2c4929e1d15d7cd2ad1fe89118b44cf42ec889a7cffc153a88bfc224085db6c26a2a73ebacf5a29be69ba99e1569fd33ccf229ac86eb27889ecf806e8b7d0e8fd75768ccd33abbc27d947b3d7573a7cd72c1f0efcf5a83aaaefd5a6e4fd26ff0dc0dd6550aa94f9edd2e9d2f))))
(br 168
(pk 7 25 0xa766a4828ca16fee6ad32a57bf402098726436fc57a978a5aa433bbcd3cfcbf632f97e1fc55fe14cd57a48e9de1e334cd2f9f4994ce573bd240297810694d64d3591b68fd67441b6e35e64d688fce32c0d4920484cbfa330adcbe7f77c02cfc7707a8f242f96a7dce2f)
(br 186
(br 58
(br 161
(br 132
(pk 8 27 0x4226ccdab8ae55b1434887ade51b73f8ea0d1a736661166c5cc4b8c1a14a3e149aec14334dbb6f5e63133d42a1e3a889c67f3124a3fa487249021542178f1a59b2bb8956b958abb8527aa7c1f0f0b8eb6407913fb93cc1109b1254063ba5ea813b19624bb6b72250717e3362c788aab886950c9bf6317f2ffcd147ce7e66280c42b4b3248562e6177f85364137f2a9fd1ee337398c7557e9feb3d08909d)
(pk 9 26 0x542bce4a12a3f7f1eefa3edb9bc0b3eed511f49e9d14df2ddcdabea36d3e6f9d210c4def49198799b4785799cec5d61be88e737bdb2136144349a88fbaffc2a26eae293eff738186f39bfcc6153f2c01cfb9d565c4f9effaa8fa97ce778ea69a8e5c978905c26058f0fa1dee1d3546fa201a4ede9e24dfead595bbb4841f033dd7e5fd52aeb784f55c592a55a0eb52aa1a7ce911c1e4faac44142a40a7f98f64d2de13bce6f70a878f840aba5d5a7311699e803bae06b907ffcc6b73b801d55c95935ad7d59ab907ee71dd5ab75bf88041d415133eac5ef31d1b269f37582383f11f486fe0b986eb9e958bc277add5a635c9ddfe9739f14b7bdc218f8d34c88b496971d4e3212ac4ad3735773f97f1e1a2d71aa715f868181f8eee75c924972aad5bbfd5cdc319e958f3bfcef0968c7a9508f8ab46bb71c4acf8279a011f56e37a273a7cf74b5880547ae717f23ce7154ff34f39c3bbc347e71bb1024fa490751b927893db0a851d4e496d51247527cd2661f9e55210b9d))
(br 101
(pk 9 32 0x16e0f479a4d6f793d9a3aaae69f598d39e22254b1bc59b88d1135e1ddcc96e74ff6351c3dea9b85a9324edf3c3715678ead832268f33ad1f5c909bde2233441bea70e2b5cdf462e23a718946f197f76861cf33fb50738cb9ea32612c53afc60d712aec75474c49db8cc40925e1439fce312a59d4461a06584eb497c4023a83da6ebb20dc712b729335ebb1941b9d6ac9fc753d33c892d644573b12695667c39a4c233758edd11e66169ee1f535b9201630d1b8de3a96235d591f0efbe8ccb4cfed4b8c9af1d4e34b11acaef38cf2d7be135925e812183f00d69622b2615b9768c7c464977631912b792616987dcf7e1ffce3790f74b66e9f0d4999a3e1bf58fee739fff983ebc41f7f986ca54cffe775a4dc4037e76d264f169255ae6ab9e4fae93e78d6376d5943eaeb5935e3ab8bdee61e0cd3d5a3b8de7bb983dc4b6d75febf32062175af788d4eae64d46bdd228a2609f84ad49111183a459f7247b936665573668fb9e6f8ea7cf4bf9441e9fb20d5688d6e7f1dc52fd3e5dd1d327cfe2a0676d44ebb2cd31afc7c7f1dc7494e607add64faa296aee1369acd891a832797277756990af385)
(pk 9 35 0x5bcdeb419629b8683f358b5558c27e7f5d872513ecced2a16f38eb87931f4e9279e235bb4dc90f8b8c5072d8de0a037115d2cab1ddd9a7fbaf1aca5604ce93d3751e3bba6c932511d06ca85b924b5c99ad02622f86e4a8e335a1a56ada0dfe7f478def711bb419b12b6a9fd1eeb34aed9526e683d5f05595fe63219fc44e942dc91288f5a1f823b0c6576b9a205e58072c4b141ea88a259bc77759a2ed1d732c6e8e49bd9ec2832e8964c281455267500972bb0d49934c2237685de319e22e85e720e323e1243e54e31bd2c6e1aca7f669ee32aae20a7ae68303bf4b9624ae4d54f4aecaf79af724d65b1d4ebe2ed02b3e9333588192764cdbf511105a935159116257e559ec6232a9ac65aa7f9583972b5077aa34b744337d1fd6b9e19c981f9fe639f26c41a0fd1b216e6850696bdf0187d625b199919f261b6ebbfc0c773dd727ae6c50b96203495119ba0103e5db5588040c2e6935b2bacc6bf7f8ea23511119871d0f)))
(br 66
(br 132
(pk 8 24 0x1317e0522c567ba4a77799f2e338fe39ad109ad950b3f957246e45feb7555186f8971499ce54778d7e87dd60a3a7f3d2f2dde3758b92f1a3b8ce5b02639ad18b9c642f0a0e4569cc4bff3f04f9a8eae49fd2413116553a5b88eee73fa8c64a335e13735113fd695a77ce46717061bac743e5e7a0305126ff12a335a5a725b11589fd8c1a1f6123c84069482e5e7f73b92e31de7c30b84d8de32b7fc930f950ae1afd2a421f75ac4f474bc97ce7f87)
(pk 9 29 0x30b9b7724ff9a6f189b73bcb7cf7f86f7f0d2f76f8efe238db9fdd21bdf48765c24bd46f3495cfa0b9fe8c5dcab37dd726a16efe998918ddee251b89fc7526bf2bcd738d0bed3889a1cbc6797b920d49adcde82c627f5f919c9003979974c03ce1bc47e497f03098683788fe3fd1f5914e5d739c8a6bc926f8ea4319fc943956fa7252f8a0068c47c224b360b089511afface5a9350e5c9bcb3a49f4c53b8abfdee551338cbce2937485f891ce3a9d2958023b8dfdf13f231ee9a117b4bd890bf88863f38e53889946ca8fdff6a610decf1ddce14e721c9e981aeb23650fa9a6926177d6a95a1ddfe32fc745ff10f7632f439f7421eec73f48c7cd497e485fff9a06f26dc97be69117fc69ce226109df1845feb45fda8721358a5cb64f4acef0dd6e1dff2d93eb49a3b8ffce5b8ec98174cefa5d6ee74ac9bc92b4ad221cf125afd0cbf6315486ed3f9a72abb95df9a525fc7826f5665cc1bf4ae653aa310a5ec43bc43fa1718d0963384d7e2e497ebafbace37396fbeed1d5e32101c399))
(br 94
(pk 8 28 0x175bafdef117688c015fbf4866958d1cb05f9acd2b2dc377f82cb7e888ad383a9732ae0e4f74e5be2b898647b97afd2b510a85e6e0a2764b79f19f9ebf2af9af112b805c455f7456977313ccd680c1bdbfebb47d06a5b9d76cc2b3119c684b27a178995cb2a28c8172a5c027303119af0f05c3905c177fb29de0305c071921e59c4c51bb259a217f5c510f0b8b54e42547d09b7c920099c0f5b2c8dc9ee62290a18883b667d2e3e3dcab34a4d95458567ae6831d0078a548317d38c615058cb6e1321fb683498e86ff915b5e3d488450631a300626ca423ab341cf842318d2ab341b082971dd)
(br 190
(pk 8 24 0x3f41e374bace62a5632e295b207f586e640f0095d0e74bad673d9f3b6320a2a1f416bf2bdd2789d91b8bd7e0ae64f93dccb7637a93e2ef189ac16596f89f2e7499fb5eed1927511996e9457e01a353cb00f2aad2b97e42648cdd2b6dcc5b2eb1b8ae59bf678c82accef87b189e8a29d9e0e4de5ace06a2aef1d6267a4f419259529217bb88a974f8c9eeb30a5cc1e3a88d6e86358dc2eca1a7ba7c650e2d76c145e7a3781aace7f4b5191)
(br 202
(pk 8 28 0x17e0a41bcb45775b6c9e33dfaa73d2195eb4471976c549e0a17f2435cd02fd784df75e7ebf92d67b30294bcb7a8982e750bf98a705cbe5bf566ba3aa5201a31abe18d9e246cc82d6935276e975abb475109796fc92a673a310cf8148e5bb6173ffbcb32bb99bcb3055f422f963abde51d38deed9685e0a7e82632fdf79fdc73f1bc5471009ea6b93c4dcd062a5a19149debf51a7ec8972b00bf5c9768ee932b6e49a56bdfbe971ddda8302ab4f58a83b23dedceb8b415fb62b398c0256c993c8eb57bbbb671a8cbf3787510d9218af62a366afc147b95009e93ce2fefd1d2f029fe9c27e42f71dc37c99fcf48c4234a79567a1338cfe2a8310d959d133c54fe310bc4dc5064b423a3fd9cf8752cdf906c62d4fa5dfae2b3118e997d)
(pk 9 26 0x149febb8de17f0e5c97e95c17965d9c814c8b43a97647f4329c8f6828b40d484237f39366fd01924f51f69c266bce4d9ca33a3eab9fe3f8c8c4f505eb714fd9146466b1b8e95c5a13224b17dd1f47fcf1bd6a577e9ac7595743c4928e5b8f3f0b3473f194b8dee271b453495cdf5dad27c4f97a9c2ed02aee423afd4f77ebc2e32a167290c03371a4a967f49eb3345cf1a67ce35a5f8aab89804e32e237335e2aceaa30bc2f33cb44f32852e4fab9077e4181967fa27d39643c2f3a1083f5375f01ace2eef7a5c327527cffeb19498642d95399f7fcc02fa0145ec57f23569eaca6b1bbf474c29776c6f5195c8858ace7d05936b2bf2b90ffee489962447551dd2c893d61d50d44462eea711444ed986ea7e5a2c0cd68cd9bf5a841ef7776c7ab7278ea89798439978b9bc7ba0c9e231bd9e22acc5e5759dfaa30300e9c02fa14b281bfbdc6b5d6f7731956ed9846f18cab17192cc394467efdf79bd389e19714f88fde0627a9e8cd72cf7a9cb6328721590dd9f5a013d1472c0cdfc6a08f5a231d4892dc6ef))))))
(br 174
(pk 0 0 0x0)
(br 158
(pk 8 25 0x1d6e6315abb508a8fe9f77c9b1896cd326057f8a1030878bac5d2d449e0a758a9c58c6e4f0cc2874f14296a35380243d8c15552dfe5ecf7e80b7dd6aed07854750a63714b7ba4e0e1be7f0c617b54676cb1bf4f073b5ebc920e7b9c90f1e979265ccf03dee0b6e319fc7f3d0f03ede8966971bfc6b4e219d38bcd2b33fdd407b7cfefd59b9a1602c2ed3325da970d3189f26e264be8759)
(br 176
(pk 9 32 0x35d00c8c72e6ad1492ad548a888ad3bccea9118a93d9e3aaaed3e88f5f2fb925d14df77695d891988992a03a0b19c473a5df6108d3a0dfaaf2488c3732adbf06711b3d2b031925dd515d4453a857b9285b1223dfbbe7acae29f11549f5064f3facc75cc75d4c2a373d1d27a0dcd95c53f64cf1503ec230fdcba2aab72bb41dfa7caefd7105f55b534b2bad3ee614e0c298ae799a9e22061f4a8e9e805c4ef4b19b9222d16b43a6508b90bf9f74e919a0c9eeb24ab51fb899f64ba65756053eb7b34462e09f673c356aeb557dcb37ec617f7467dd0338f58c3fe2392544bee6235d53ee498c446475a9aceb21e17f1e4bb15559887143eca7a33c4ccf0f0fa0c340c1aef7fdd278ef727acab9afb88e7487f30aa9db0f7dc0d2dfe5d324305f437e22e4827465f8b99c3e942eb5ab1817bb5a4a2f)
(br 97
(pk 4 8 0x7c378a4c92b7725df05)
(br 194
(br 157
(pk 9 31 0xcd0ba66487d2ea31137406ca831b8c495e2e485df707dda0acd4acc37dc0de4aedc95671048097a8319f75e3b1009c9379892ba59b4677ea0cf64efc9377b0adda6f88eefbae3ab3575519fc66d61c8338126d1ac3efd2eb32a4919488f8188f986ca552d54775d402bb0ab68181ee2a33f8ea95b34f74b58acd558aca0352e7bacd37781b77fc0defbb52b30c6f009eaecaad66de49a63581374f52ebaacd2dc917418541e14beb2153dc2e0acf2c475c681374d26d7598b9a2aeca5655ca013d01976599a649b9660c2a1464e7bfefca62da4cd2034be873c4b5b49b1222a3d35cfaa3b2a8561706387ca93f416ff2c850a8be091af1429ac9bcaada7699c6b5d0eb5576a385cfac487a0c7fd0ac6775d05924ebf255506ca0fcfbf24ece8833cd41a5c6e1f0cf8a4d44bfbb4e4f)
(br 181
(pk 6 22 0xbf0186aec31d6e3737b92831d73552f80477368fbdbad83fd603c066fc08272e3c36e3bbc6975dbb6eb255d54e1bdd7688e93)
(br 58
(pk 7 25 0x15d64920486b4c0cfebb21b92b90b9ad5594a9e8044c49992061f5dae56e5b21a16e4a141c472a89b10cb678a9ed1219441233348bb37bdc47013da516d1efcc4206931d0b7e97)
(br 108
(pk 0 0 0x0)
(br 196
(pk 6 24 0x146fca3dad347b143d47288b9c67d4180fa2cf47a120e9a2fdecaced223fb48ff4ee63ab3a58b3112fd18cc2b535d)
(br 83
(pk 7 25 0xbf6d1b93da60a778d30aba4f75bc6a31a019fe648d5d9e9de22eb00d8d2cbe77cde1298edc7f3dbf1dcc96796c6f2785d1eed87dd64309a49de17f4c0f1a1bd8ca7b702cbcd0fba663a23180c0fe6fd1d4b5d33)
(pk 9 27 0xfcd334f4d25d43d76fd518145c029613bf17e151669e243e1afb80f0ab678e9d26973bca75d75b3d2b009bac4804c4dd4a7624810121a8d7313d7c2bf0b2e8dcdaeb67baf8ce84cfde33d09b7ccd5d3a926b13c626a77bd2f57c6d416495d8287dd64319df7317bee93348e3f86f77c25d3f888de6244e562e84f31de1369f48633d1aa6fcb50d0811f47ecfdd60a0ded1746bdeb1098046f47e04a57942b9aa90f278185d67b99acc726d3668040aa20916e947f019bc743ccdeb51aea33434c9813746e830332f5f5492c88271e33ee974abaf93eac95498c0a31c2a1e8493056fa880bdafd2ebcf4ca22e0c30f98dfd24de024148e2a850baed18ba5d2a06cd0b84d44af866a1e6018250a9572fbac52b5d86a7354958dc0b544c61fe8e8f406cf115d0f06f77af9a62e96079bc030137593dfbf066ffcd5d5d5d67788d38cf0f4193c6f2e5f09ad307c68551804a2fa335d40adf15f4b4baec1c5b01e2a01630d1baed6aba97c0fa916e4c661cbac5b4313f64aea9cefb7)))))))
(br 82
(br 202
(pk 9 27 0x12e7258ddacf2b4568dba7f2b72935a61f2e98d3941954a88798501b5b54668317749b4c3e3a9e82b7c26a13a3d37df8540cd36f4c65b1d737843e8f152ee5aa1496d1e3316dacba3e3a0f8f775ed2e63406a6f28eb9977314f466cc2855de154d0dffa1d5cc75f4a2bf9318f3c3cb575d6e12377eb53af9e342b2635ae5d70515b17581a47d5cf26cdc02ede07eeb5fe29d76180f518f21588f82e024fb955c87c6fe8d6fd0e545e9cd453c74bc7f3f40fca8f5d59ee2df1bf6637c81055beab2b41f5f8d59bf47f633489aade21899ba17b77130545be5ff5d56bade13eacc2a0dcd2efd7dc3e649de2f0e49e3749d3862a71866eaabaacc7bac5fe2ff9372fd594625f8c73d59a89447d1e3ded5d5260b84d1eb30d3d0ac618eb4f5fe6b4987f9a80ab7724ab269e90dfbac3e7786a4cc9facf2b50b2a8a4d665b617b5f10bc7bb1a797e2a85dccdca29ebf5fe5e569021bfea71b575cd2ca5da7084dcf4ab59bdc75cdc663eba911b329305f269e399601)
(pk 9 26 0x711b8ebeeb79fd9eefad42ac8bbe5544d27a1e4fd5aa338d893e4c9249d2875b485ff8121cd54750bee1fe218eef8ea0f24a8da67f7f88fac4b5deb11d38e23b5a4926b9abfcca175b0ac0f54b5ac56a04a4c027a6699803facf568af9682c2326f24ad32ff418eb9df856d1bf155993c6eeb7337aea5d498121f08db4b79be1165ba1a4899668781e6658b7708cb0f409aa3366bc27d0cf366c238f1379276a8dc9227265867d7c76fca75d079452c5b44b28c9340f6d2fe3ce3225d66bf8c519acffdccb61f1a7524c6418d5393cca2559e0f34faf8edf8b976b4137240949ab40fbab50d3ff58510ac506016500fbf0d2a0947e09c9835668fc9fa56b1419916307d64b55cf055261e1f53bdd649e78137404ae9b8649bd6831b55dbee010fb3c47c4cd4f03))
(pk 0 0 0x0)))))))))))))
(br 196
(br 146
(br 168
(br 153
(pk 9 30 0x2ec07365e48fd5bdeaa2f85f134f07a5dfa571a47aefdb889fd65bcdca509eb3c7a7fd94721eb336df336e7ab318cd37b794b44a52dea54f0a27aeec99bc460384a177780b0e4a3379cf34a32f8158b70e1321c5f972dea3e323fda78d3ad5c67e6e2fca4f68b9647e98e954b69fab5907b9df724a56b175a9dc739fdbf4ae22414c4f70e27cb836de75c1b88e81fade2331baee66e7312e1775cc68f0d5702a365f256f7ab3d9b694f93f452796facaa964cdf975ce8743d8b779df0571438cee7294b7469728cdc16ead1bf7d8958536ca3e64a6c9172ca52da1dc4eb9d4dca2a83c5f0a370dd07440fa706834cfec4a4ddec63761ba8ace68395bceff9ec256acae69fe98da813a136cc753bf46da5f2d50ed91fe761c923dd356f0ebbc85989ff76055b21677b14de9662d9a85a58de9712a79ccabead5c1bd23cef314397ea7c85c42e1a8f33fe6c6a47fbc3bb1a9e59e95d0675d48e7e55242173a1bf2cca3763aa2784a4275fc558ae7484f578c05b4082bdb8e8f5519be67b85d47628ced025b47b8eaaf74ceb3af4d1e0ac551d3eb13f9e87896577b1dd3e1751c53733d5124b23b1b5571da2a2b78c67549be0f45c1)
(br 152
(pk 8 31 0x1340f0a77bd99a3be94e673370e5abe5141fb8fb099e7ee00e733130916246ece3443c504da69f27b9b8b16a83e0f852e69443c57b2afe8378bee459df9473cbfe5283715e83fd613c341728ff54abfa27bd2ec3ede7913eecf66285aad5f3eea70f39c1ad91e7947d49eab8311f28adaa98ce94ac7feb996de65e2cd3f7fc57eb10d9a7f1feaade17759ab372b8d3f534f29e698beff75b56577b9f89e7094780b5ae33bde7a82b3f2bcba21727f3f06b8c59b51da99d79bef25cb84916d145317c1ad2e25155d5bf42f9ba52a93f84c132a478bfa647878346eae1fad61f8f4b3f83f75dd929515507ac40ade35aefb8ce77bf4ae3bc3ebbf673a53d9b92c1e57055cbdf59ef89eca8864f73078ab881af546e5a3)
(br 161
(pk 7 26 0x7f9ac93f3fb161317c1f4d554a400e144fbb25de98df75c99b75c26ff1b678604ae469578e256179c17dfda6e3b9bfd04318f7966c1fb9cc353ac43fec97e212fdf549497c4a7fdbc8b07f366aea47f55c59b8858fa9c26a3a5acac4f5055c4d7aaa7fd208689e027de680383f15cdd8a51ede24a6b16ff2a35b8909d)
(br 167
(br 67
(pk 7 19 0x16cae9f319f4def0619e0984eb9c13698e8f8d63bef07c76ce731da30aac46e3a8368a298beebc7a2a1d0f549adbe05bb13c6ef7c781f3b8b23c5f65f21527ac4f477e2ec9e4b1a91c4abacf74d5c690bbfdccfdca9f7141aa46218950c55c74f756398e46bf2b38b73e459eaccb)
(pk 9 26 0x3928e59c25ce4d84cf50486a37077a5c35ff412db18bbe1adfc6e46ad341650e46a9ccd8f3098a82a7479ed292c39e354ca54a70ffae3f9dffa3a591f1e8ed486e1acc37ebd4ba8c61bbc7a62e3546192ef5ab3a7e95eecc50d6b27b8ee77844ad583f418ffcc75e8fe62e21bdd95d2f0587c04c6f7cce54bf609665a2ce7e43a82a531788ef5cd52acb1b60af131173c6ec25d530e9475f701de6a49a577bef0552bb188ae694b1e54aec7c1f1d6107f9c3d28eacb1541b167f872a9ea9ce6fe6923526d522a830f8eaede7fe6b8e677def54301c6f7c5f4a56737180e6ef0ce6b9a79a92aaac1e4384cab57167fbae5df246c22e6383c39bb399b63593e7c1a62650a3a1b8378f548d8313dcdce7f13eee9c4f316b2d3b383d3e550a1cb98db419dfa77a28f99a49e619567cae36d2953ace71b2313d22e583bb9cb14d0618f969834e8c2fe07f0398a3a1e097afee69cf8a7a933c15b))
(pk 8 23 0x1a7fd96aa3cc58278685a0ca74af8e1bfe62a18db0ee46a39ce0a3c0906d2dbc4577cd666c84673a2162f58a54fca5829273555c8773aef98d0b0893b918aa35851e1f5758126273adea50783f24a8eebbb11e55cccde7e33bc62f83bfeb2cd6ca3ecd2580f1a07e1fe655bfce67753bdc556b1853eec42623cbdc75ab5900742d2d344499c0d4fd1f98c1fb57dfecd418b1f292f02eb80b2482b0ed28a93aa73d26d8aaa26e5c11946a9c407e75b)))))
(br 170
(br 107
(pk 9 30 0xc49d6f05348ca88150d470be05434f84765d59efe46d3dc461c9d0be0d4230e8b1c621a4a43f2e719c3bfa796a7ab7f0be3a10c69348b6ac94f575e6acf396a4449cfdae45dc29c56a26b479566322cec5b0efd9ee1ccaaf09469532e558fdca22579b5a99a6346255a254702523a5f4f567906aae9c99fabe57e835d2ef19d7a0e7a9ee6914d1e6b51de5813f4be17d566547d4ac5be1efa60ae726caf0354e455ea66ac8de9ab37c2388914c351eaea97c24745dfc8b627628cee71da5cfe793a0b159ed9c103e4e61908c1ff3cfc76459cca612e282a24674bb0275ec6ba72b39fcdf82c6ceb512c4ef3255815a1cebe27b2aff1b868b7d4853ac232736bfcd26afab867da72ed44811c8929d0bf499139350e5586829e63cf5a99be7f4564da8ef50971b7ddcee8359414573233bee47f3738ed04cc4bb530353d56775f223bdb06d9)
(br 85
(br 108
(pk 4 10 0x62872f38173b4d393f83cf489)
(br 132
(pk 8 24 0x4bef553de16392a1df759f3f23ae477a2c2937cfe0f1770abfe23793685dddb9fa7258ee7254489623e7ec6a0d737de594f40ac1efbae48b3fe041464b67fbbe5b9d6a6d19d6b916c6a877dd4ab93f83dea25a26ec239efca23522a69cf737d81259a57744b7d8a72417f1baab99ea8f3d637158f4cc7f349e8ef604f5fa9a6a82bc208f2dd9369709c27ca6b25ce8532c4ff9bee65109d0a44aa93d7ca3cbe3b4aee6b7788b3ab792a3c3b8dbe12e66f8cde5814560f3b)
(pk 9 35 0xffb5fa971db4e1ab364fcd03764b9d4236557f6ac29ca6bcae0d1ac749f559b0b909a5fa4db56f78529cb1b737a8f250eff7e041ae1a8e9fde36368fd30f59cf5268aee51eade11d3490d767f41c1ae148c57ed7727852a397c762ab579fcb85f8f06ded1d9fd2f9f87880ec0e535eb395dbe63533815df9934c7da573b4e9eb570d415814e4fa5f0911d8dace7f25221169d482b93fde33f03f6b1bc3526d392ba2b5193dceaa5d67548df7f6364a5499ce78139a5c8907bad1ec6d520a4609552f2c1bb7c9b413d35a3cb1c8b3d476fb85c9e33b9b6d83ccce60f2cf2c439f83f28e447f9d4d3ae347651d8834760fdac3a231dac4d657a24f6b1c533f54a8e08f94d68f96a317d769f7ed10172934d3ab3150ce66b1cff5ca3b4ba0a7f90aa37f560df2e6893d7bc6681f3f3d5e33cd4a5cf32d8d9379c07377a2c4704a28eb50296e767e7ff78ce435cd905e90c958d9345dcd79f4b6db568f0a5673d41ef1825f983c1608eb9fb5b6d8d9af6ad6778d813d488cd53db)))
(br 217
(br 41
(pk 9 26 0x36c79d4abb7dd6f4783c86aab516b721f835ecce35e29e1349ad6f55604ab045392ac799e4be41f5679430a13bd9ea8aaff94e08c951e732ba3e0ad51275ef1a0ea903f2f84bec4d43cc53d212b8cf7467da06ead1e652faabb5db4f32b981e4e5755172edfe17f98ed6a0d707b565786a0e1717cb857251da1e4e65aa75e552f84b74d373eac6654225d0d2bbd95e825ce532997f9285f75e3bd08ccdc359b6ebc9e508ce9f0ba8ce8ef14ec8d6b52d54a6b5dac455cf281fb18d33e1df14aa5e139b96f5a8c55e7fb9ad8a71b9a736e63b85cc8cddd333d2c55cd5d91e728be332baecd2373fbde229e90d4634d58af44ad58dbb6b22f9eaaa78f4ea6388297aa5b04abae719d53958da8c9c0a86a71995c5e53fb3cd8817c9c5e57bb47047cbab0aa10be34d5212bb562f193709b553c2fb36741df9b2df0dd6f62862653e172151cab79336a2b7aec772b9a5ec346eb151c55f3271be0d66cb64222a3cca2f93f94112bb69e3364eedaec6e172186ff95427e65e21114c34fd2a551bfc5e275531a7cecb)
(br 63
(pk 8 31 0x3af4c8c4c3411dc1dc6a7ad5cc3aaea721a8aa9ac545c847ce645f0ef8a27fb1b4ead428f1851d73dbc33627b870eee6aa6d7ddfa5ba518636e2ade5bff16d83f2d9b84f1aa50b9eac454c343ae4d65b7ddfa5762837d8dd5e2bc5b3ae747e87358c56255a08eddb52b36e6ff971eb070ba8e14bc9872d2810cac73f5919b4c9722824583c6991a9069dca37ddde04777a3f052acce4a41dfc82532692e764b11ed9125772de54cb452cc32bc147758e2972e6d31535b2b01d7497fb8bb8ee619de4d2585199fcbe554ac9e3bac4625595ea2c50d050fcf18c46d1b46855a9864de727)
(pk 9 33 0x139e4ec12dd3cab84b2e05a9238651ed4c669733fcda0e821491fef12cb0ab239d25b4ea8452e5cad8dd766d52a07d580e48fe5527f6fbee1d9e61af392ee737c7466978d896f7cb8a6a969b2a1a829fc666bf4641c8914de3b21ded8f234d6371d0efb1daa5fe139aded3ea7737af1d0b82ef7e4860e5774461d1c3b39a31d7fc895724db3862bff28ee554ba377bd79095617456d307c112e8deca377b9c4a838d91e5595097464e25548eb9cbc3bda63bfde341e2ac6d5e03f23605042836ad711e8d8d83f19da68fcf453268356e0e82e74391625f8481779f60f4fa5b98360e9c8527a8bbb0242636ab51d0ea55cdd3ca0895ab26b4dfcfd7bc7639fd45b9c40717767ea2204294e4cfdaf11ccb466959c42fe1701c9ff2fbc2e3f4851f391c7834d26d1de29a7a99db524a7f98d526b2ac153e1707a8ee6e7ba07b7c27f335a8ad43486c523c3cffd5bf54657329df213fde3ddd3af4f251bde350ee73f8ef3b7a80b46a70b93d47214e41fbde7bece82bac6b2d1220b36435a928e9b4d7ace12bf9d7839d584686b2cd4ea50e12f38ceebe97ed9472585211fca72518bc1cae2274dfe0f22cfe87738a76435c5f)))
(br 192
(pk 0 0 0x0)
(br 68
(pk 8 26 0x1642e37628ec741e86a8767eca82a912873d547fb7121a8b532bc2e052a028db78edfb571378aeb1eeab9d6f189beb937791b4e86707e15dfa4494cff9de36046fbd42e34f53a91bf04fe54998454fe46292bc9d99b359fda646af2ca3b1777078c48b36aa48ccda597c9ce632e28ed9b4f85c0ad6b54e6abf4ae5baaca8f66c66b543bfdfa07e4d4656c371ad3fe733f733b27c2e7739d88f79c864886f4fec0ae63bd6c77d62a852af2369d44816c3f0e7b4943be4786838f0c3f78e58057daa978f9cf6e70519ceca3b995c542e7f19b573958e21b027a8720fb3fa81e5517bb)
(br 208
(pk 6 17 0x8c4475fa557386a0f2c73fa3c95abe33aa60854cc237a8f0e58475654f5f09a65d5bc373a5d9)
(pk 9 31 0x7911c14f23b0f16395c3f1de670290ede5bcf4eaa8671da72299fec826f96acf51de6723a80e28d81f650d4fe29be1282256f8effb827b975bd85c55ab0795dcdf09314eac85f58eb5c0d2fa0919ecc33b09c35ecc46713f31a947614b971d8e4306a7e0a9590d72278b7ecd2356ab13195e6b11109b8355c54745d7b2e56c6a8eeb8ee55ac41a0a46a81c0ad96940d31224e3bc470e27ea52356187e03f5beb09fadff9b4435838be529dc7b1ab6f21e327425076d1e36d15023105579534382b546e2227199a486963a87ff3576714ff1353fc63ed4721a8a7e0deb84601cc5630cabc327709e3f3158655884f5a1d62056652ac84ad91c2085ed30dfa41634c2986c53b8ddfa6d232c709416e81e64d4ccc1d62a8e9b7d64f7cb289b5fe3b85d64d2e6784a2364330cef314cbf7c9da2432d50aeb2b8e8dc76e25b5888267348bbbac772ac76d8eb1275298ede7faa8475b19cda17c8847d8477a3b41fbfea2083ff554888944b2fbee0f54bde17cdc5bf84b57c4d9d5562dd6ac7bd9c6c3cc5689592c73c86505cfcab47d5511bbf74d744074e4d790def44ace7d273f233929ea67f5219458659715f8d64edd5fea4d6c7e7)))))))
(br 174
(br 159
(br 70
(pk 8 22 0x38dd59cb60acd5aa2b7900e65118da9a54cc466c6da61fe3c1b6ef8c3b82b7f8c98934675893eeccb462b8d28d94df51419091f8b225e75618bca0cf284df1fc4c66d3610a7c5c793613316441aeebe75e1f1919b4ddb30a8e07137f430ac75d8dc9b4a5fa5715c69be42c5a0c9a33ed026eb861f7e6cb65de9a2b3b78bca09d1b3468b94c2871a7b65dc5b352b51b4dac368d269b8fe542568ad34251abd5)
(br 58
(pk 8 25 0x211326decdaa73dd120579b336f2b1573fbc6d585e35a79ee26ffa45baa59f6049faa1438868a9e3c7fd52a8b8a8d1fcabff53b375475da6b3d5f788931cd5c7bc24d947cbc6a395d4606abc3bf62afeaf7fe558af4d58a1c1af6729ec4ad59343734a230e9ac8727b95da2bb66adfd0e2ee3b53ac60cca4d109166d06a7793362a0908f8c3430f4eaac567991e958c956b1539982654d0e4936a0dcc05934fa48ff2f504b5476c6c9b2134b4c55a28762af2b4ecb34431e15657f9b4f735bc7442a4244e7061563c26a38cdef784ebde31d88bfd3e2c0e6a91f45646621cff1e330f952ec3e9c9350e6126cb6b23379418d08f358dd)
(br 200
(pk 4 11 0xca6d384bf914b6352dad435da6f80b79)
(br 98
(pk 3 3 0xe13647633)
(br 62
(pk 6 18 0x1dbebed4c466fbcad4622246bb7d4da870a988898d58988ad5e4fd68d8dcb1472c092117746263423a2f8c67635419a99280b)
(br 54
(pk 7 21 0x8b155d2ac7b77734b53793face145ba67e8726cb3fab3e7f951e26a71bb9a0ce7e42522571544a2b3af3be3f6ca2b4e4d7aebc936cd2ac6e0c626891551cd7a11128d5f3f419f4b9b84b1a83e618caedfa9ae225b79653b5cc6e2a6b11baf5506a395359d3)
(pk 9 33 0xdf02689966bc51c2f667259fd769e31a09ab9952def25d9cd795eab1b518ffab25bb4d79173101c76340a88f0d2c859a9e6514bc95c44b2976231984dc76f532a6fb9b8492e52384a5a72d37bf7770f1d1b84be93376728a6d291990bf4ab0a56257259bbb44cdf4e4bb550b3a7d996b10ccdc1f1a5745964a9e48b9826ba6f85dccfecd43c7b4d1251877bb31b9986eb0f954c85c0ff34eded8a9d9c7959c4ecb4ce6afd4617f86b01ece591f4e4559976dcd1276c45ff562ceaf1b329ab1afd5a9b98a85489af13c464294ac544e12aa7beccb186eacfb6cf78fe2889ac477459af337de2fb27bd5c296988b99de7e0397bd44d7e31110ac296eeed5a52335d59c8b9622c445dcdf44b4cfe3bc6a51017cfccfc72215939b3d1a532c295d156984f699eef6b1cfc1485cf710acd2fd2bac4551eaaa7735dca874e5124599b7f1dc5608f90e60c4351d89b9a1c34da81c35cff08d75df5dcb33fd1b016f21a8375e518bb732c4888e8c5b1a328366c2b993cb0c15764acc355fa2ec3ec2df5d5929f799b65ed9a76744b1bcfc18912c7c8c754923380b34dd196a898a346ca134a4d7acef7cb25)))))))
(br 157
(pk 8 21 0x13e5cffb78c34d8d2149a36bff3497055b162a2d237668f8a201c5500e097b8f17428dc454b5126c22bacc743c789ef53c6ef5e4db35542e7ac584da67fd589f65d6f6340d590732d3c9b1ba9c441b0e53d52b89fedfe8f323d832ed9fc7a0cbb226e5758bf5590666f2c3761976f4a94d3d232a717bfff4cd41bacfd1aaab24fdffc4b22f0fa8dc0a34c306ab9ab2c999aba3994c44d574d72e911f089b49a31cd3da7e19ea95)
(br 181
(pk 4 13 0x967bb991a934bb2a4fc76ca7a59a0561aff)
(pk 9 27 0x1c3eb527e3b9cccd4b8b6cd6d308c4fd7a56a4bff8b71e3354cd15ea9b86ecd4b8d398f8aee74e69bf60c55f1b14b67a833d29e1cccd8ce7a6ce30f34c488502330e5faeb83e325a36eb93f8f1a7ee506d541951dbfa7e87c927a4f73f188c916963b8aa88da596dda893d1dd8b758cd46724b0c0c92a3fef9ea94bf59a972e77eceb2de2a049243b0af38f23eec7ce60f95f61db40d9095524fd76eb768c4454bcd854e7eea82b9a7b1f1a23dcfda5caeb78d3552ff473edbd2f044547c639580e4930ac46681cdf35664435cfe59cc8db41bda3682b3d2734ac0927eb50dff13f5d9e815935ff9a19c503454eeb5309e95d8d242756336f198e9fa88eeb612fc81251d592403855cfbe95ad5fe4900eb7801fb44667fe434253233a308a2d8b316fe7a480e01f3b8078f5775a96bfe0d1dc5cc242b10ee0b8aff9ac4c2a0966ec8692a5b36d49e10241f33f60251e58f3669ad291adeaca0cb665a374738f4d96706ff90cff12826d69f35e423fe2d769ae546b7a84d89d18672da46dab3fde9fe9ec6b821807d03cc1a8f153bb80b8dca3b2db5dad491b62cd6c6b8eee7ba61a2dd4d75398547a0491b635c77726c9e7ba7c8539a94b66ea85))))
(br 182
(br 163
(pk 9 30 0x7589f1a764344984b3e7eeba7d395b302057ef113c90c2eebe5f3afc63be668b96298b7a284e1b665eb16c6a7d628294f93d2187851cb4f8d61eb1f22dfea837a85f28a532c77da08b2a59eeff016ed1dc9c9e5b479e9864341b19df4b538ec6b5b41dd3cd4b16650853e22d141d4669650fe9eab7321bb56dd60f3dd58421de5b2ad8bc2e6492cecf4e8214a48b9ad393cf434866b6981a5b47a093878642729dd05bef988039864f1926b167a3b6342ce6b1056a9005f91930eac7942ca742fb7c4a504dfcfc5f964b308efb4949610d06ebad72ae87d53e5785c6d8ee00e6913a8c9e65ab1d324092310a3c9e174fb1669733c39b41758cc1dd6e9c276b053730f62d0c63114621aeb984868f0c8df81c01c624324e7f2c049cc9ee8a2048efdf00721a8e9f1993d5236ec44f01a5358a0731a0fdf0f2893f560d970b1950c8c312d886358b7588cbe3e3ae1e3a1dcc63e5458f33dd6a173593ca996c4e13dd9d7d44fde1275e08e9d692139da94090f80b4785f4d7688f349653bd7930c1e57ae8120d1f07cc92a15d59e4efb0c634f2a36e6a7007123686b60f6ac5354a7c09efb57d9a173ed363b0073c248c547eb464ebac5d5)
(br 204
(pk 8 31 0x969afa6c58bbb88a3acd34c64b929e29abf9b1a757f44795dcca66612bd40f310cd472cf7ce4557cc930c4e61257be0b3bf0725cf9fac5ff04ba65512553f469a674bb04550720e62d5d4bee77c553be649575393dfdb2a6a96a677fae891d262336367be586346d582b31623f99901cbfbd75ee44e27b0c2a62335199b2cbe0c60fe427e890d07a0dda81c8d71d09c158c59a26fee7c383bcbc241a61bb681c36cc5047c7ebd175e9951a08c41be4f091d0f985e93b6332fed0b)
(br 169
(pk 9 26 0x9e961a0561bc46c059e7ee2a4b4a5fa3b3d3ee8d49aeb9d353aa3f60c345b64eb613dc86d86d8660731078e88bee02dfa89d04349a3e0163c253cde4b30da6fd4775aae462270eadf681e377faa8ae743175bde94889ee5b6ff07fb2a89ca81353d5862ed966ad55fc32fba52341a2baaf6978743e2730a681e82c829254c05874bcff9ae40e9be42a61bfdf73b32f6b11d07aaa7dfa7bace839127af784d27016f0c66249d9ec686dcb0e979565259cadd25a52eb1b9bf145c8fbeefd1d85998efb83e2f317687a7de2836d419fbf5e0dfb64d3783eca33c59f7831dc235268ee356c18fb30da6edbf5ab0071bde837f7d655057db0df73b3d9e96ce89aeb246df710c7cb9c52d60c83ba0f8b9f72dab9f77bfd3f4e8fd831d41cec1e644132309749e897e92e8cd302c01dda1356c05bdee44d5731507621887862b6c7bd51fc31ba0f557696df6c094fe628495085095515171347c5b6764b529d3b7f713dfa9eeff4bf417b115550f8ea0cbe4fdf)
(br 167
(br 228
(pk 8 23 0x1236f1bdcd209d43b36b52956de387212c072b9e1bfd2ed4fce6b6ddb1ebb6d5fdccd7dd8b76310be4ae0aec530f0b6d9a3352128395ae4b64fd05b16761da3c623a2eff586aa4f2a136b6fb87d5ab3c362b345f4b18bb6552bd73cbeebb4b16d9d9e3f865b4a04a9cb8c5bb2ed1e82f34763a5ca125b65dda99afb98a0acc2448ee0882c582fae5ac388d4c35b1a754c49c26fae44bd20cf34ae4257491b732d8df12b16f2335d2bfdc622356ad3e17734e4459b19a595d1e647f27aebafb5666f3194b19bd1da9f93e0c7deabc305c3cd5bd22db615b56c53a7c35507d55e54690396cbb32a7278e867f730986311f2e41cd51b695986317935776332ad883cae18bb74e337f4a8347c7b8a09)
(pk 8 24 0x54ff43e76ed9e954bc6270761f36dc41e31139e1a9c7467e45b0f86fa246d9d86dbf51d2341edf546a1d92c7c5cf0c1f4a7fd26a65509074ae9f6afc90918a0b1b76da99363bfb852fdca99841ae27d5f192b6313d3db2f57c887c4e82dfa28d9bed33c8d19b16458f0dffda68b04f47612bf512a915cd20e79a93d2a376c897dece2a7cb4c5f1d76b16d5c187ecae0dd72e87ca8097ba52965b6ff0ca0c321f1f51b69408d16de73427012c90d416940a721f5bb25a0b0ad0661295e8091aed992313d3da3e904b9fa0e07bd2db188ea0b146d5512f2778a06282f49530244e1a6191aaeccd59f9a2894f9e6d4c748369ab85756ed9a70574eb86878cd1b2cebc387fc63b97))
(pk 8 33 0xb9190166162ddb5577ce9146c9a9afa80e6159ac39dff19f4a69e3016f093c602c7c8d72ec0e795d7eb6d835c4ad5f6524b5752016b39d3d7d2e44a0e4e43f17dd766f8c4f50476424341092b8c31dc09298cfbe794f3d50740efb9c4772f8225f97699394f522ba0dff8a3ff2ddb160949c5f37c457657cd869975613aa5ab30c5768a2522503b14649b1d9106b7c95c1653709cc2bb6ac7ce68628c457e51219a35d281248cd4a39727538caa75d9093cb64e4497c356ad59df838424ee297235ced0b3f5211181c94b590e5864833107a160cdc85eb9193d25b6eb988120fef84f761532706e474543e68824e3e13cb95c3476fbdd03fccde196687d4e410f6ad5e3a7bd6ed)))))
(br 206
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 169
(pk 8 37 0xf2747a48d71a46a7787d51e3bf73bf9a36cb95b06f91dee91ef6cfb92b8ad7d8b6cdff48f52477c7e1d02c3cfdc77dbb6490166e057d8e8d220e908d3b81a3a665bfc7fdc8e8b7f776d1fb34fbdaa9405c0e197fa3cf0d4acd77d8630c397dc770167a51ecdb78758ab54d177fc02ecaa48947e8f165df03a945bb5669386193ae56f611e7d9f498602c8947eb7a59eac78741c621f)
(br 107
(pk 7 31 0x194746722c849b254e4661df8b7ba9095a4f7fa7a952271a3ce55a8ea8ec0b1b19aa53976dde68a9a02e1cbbfa7a9909d5e12adec23ee34c2fe792f85777cb8765bea4758b3fbb52e443af48c4fd7a21fc9e4c5fb22333d3d2ba54d07e61be9ac8c215ab)
(br 176
(br 190
(pk 5 14 0xd62d9d7fdc54d2e236d8b6b1a778aafbded834d72e3a5932b5)
(br 167
(pk 9 26 0x184b60f8249e95aeb5a7d0395c6647f919c3e3219f303cc565ba542afd5cc65294f95f363a7917d3c6874a61382ff95d8eb89763ff762c27a907e7933f8c4f4ac559ac305faa57146cb1cb677f4575f3f4c597d6255bc6bbbaf4f1edb3995cc358bf41be446a74f4882f91a8d549f49869f14d1f9ecb829bd7dca314c6d920706f8d1f8c347a7f2c0562dfdcbbf1da8f73caee53c33d461bb0d79577d7c7554097f5cabb0f3d05dd35961ef038a4f2d7832339739258ed91632c678dbb60be15f2c563be5b6cf0d76b220736dff2c4a45b1b1facb9c89a96e5c6629d18cbe47454f56244ed903d9c58a333353211b254e429bac5317650388a24187bf6a1ab976c33ffb8aec3aaa1751cb8191a5b7292ede1ae56a3c3ff2ed123cca728db230be46bf703d2eb2f746c75f320f3d146d8dbb616fcaecf4ab76c6774890971614aa9dfb2229731ba37deceef)
(br 195
(pk 4 13 0xba8ff1a5c1ed14969202d659f8a6b352245f)
(br 179
(pk 8 26 0x19f95ec52ad4acd4fa5b1c44846a746d85dd60b9dcc3df6c773359e18a8dcce51298af2a9183dfad8e5f5bc4bfd4ae150f5d1f1d6f3e3b216ee4298f8d7c8d6580e32448158165108ee7fd2e191d3595eb7bac77732b85d1e37150ea78d2455540e5b4d473df5b2fb5325ce4ef99cf513f458a888a66a7039fa86baa45b0f198b63eb3d19e4ca3a4f97642899f259ceaabac7744b16317456442b21114547409731b9fab59731f743beb633a5c770bb988fca727b8f7a33bed65dc5973b1d1e23a3666c66ba2293f6c711730dd6716fd15552b8126dbbc2f86667e2fb236b66545f7c7f4835d2e7a8bbbbfd2073e5652b7122cb2d623948ae4457953c657896cff7)
(pk 8 25 0x5d3cf8c5fcb75fd2810b87d038a6edb5378c78602c6d9ea7d2671563614952f1d9d34f18bfd7c77cfa4b69b64b90b77233b15363ce62c719c2f817e546ebe81c88f3e30db1c91912971e417791c8945b60fcb90b9effa877986dffd19dfb388d779232c148bf8b04a460bcbacace2a02c676357a8668b0780aca6a92242cf2fc852359d112deae4b40e1759cae359d19d1805bfd72324975878ebf2ec9fe23db0cf167977d523395e81c467996490a58b76d2e2ba3612a5ea823bad2c430d40d429f2d4dcc5466b3772bbc1d4b258b9a9d53025b552248bb22a7cca497b39af1353333f9cb1b25f6c293d58b26bbcb1c54bbe0708ad8bca96ef02cfe130d70eaaacaeacff7)))))
(pk 7 25 0x4c6b3f8343ca62dcb3fc454f2a8ba0e58a9c62cd27adfd62a3f853f2cd605a28cd8b4be6144377bf45de519df74fb156d9a7dc4ea9bef21f58bacfda73d278558d716332aa3c453e229eac5295395337dfa23bccbf61e435d6c53c99d290ad30f15178348c9ef48e7ed1e6e39aabb52c4679374f8afb195720ec506fefcf1))))))))))
(br 114
(br 126
(br 158
(pk 7 20 0xa3cc896287c262f9848b417ec424e0d6b7178cf6e6b2eb3d65359ec4def7854721a886c34276b8be6162bcadea5115d66b0f89ded8c0f950d025d6fe6699ccb9e7f88ade1a0dadcae75eed3de99edeaeb129a359bb7c565efe399f99)
(br 137
(pk 0 0 0x0)
(br 168
(pk 7 20 0x27f4c261bdfcafd4d73ef9a546b4fcef87cff446bfd46b2bd9fb197590def167ece95e51136a27bc5ca1d0fcab762a67d46cdc728fbd9a2d990a0985594842ea39ad539f8ed90fee7ec85453e3277b2acbd18545767af1b8ebf4d)
(pk 9 31 0x3be337ef4cda732fbde4fd128a116e9f2a4ff97bc4e0c64e14ef2ced2349bddba247f32ab594457c24fabb3cf677287317f2fb0559f5807f9f8dbf16e1bf37ef346d7be234d0727109d5f9903f0eb4c83dba89deb5c86a520751276378d9e33a68b73dbacbe69f8de5b4f6c237aa426cfd7e329b42d1593beec8f7f0de0a9f51269de32b2f48f5787f7b51f195e7a4d0d07c94b66317c2fb9f6afcf61aca2f918a3a7ca7e47f459132aedd68fd2b713d54477cdff634b6cfd0b013073d678cf2e34c94bffd51cdf19d2ef796f520878a3379f87ecf34bdfa6971119c6857cfecc3144acda52aeb3679b74d2ef7907a919cc4ed6986bde6fa0efe51b2a27775bf5ebcaf2a789fcd2177bda625193d564a33e65429490c7566c0f909c3bfb0e9927c8ca042fc3f0e4651fa5ca3577af3faeddb2897feedf3f60565ef0563c9fdef2c77b7dd12b7604f5596dbc6a0461aeda34b9145965e90702b06db985378e769857e32d18540bda26c1ae57c64df329dd35bbc817de06c0eed51d7f15814dfb5c7690dc53ea26f989fd47215b94cefe047f7ada4d2bc673bde9))))
(br 161
(br 133
(pk 7 25 0x973536d08aabff8c3e9ae73bf28a7a5fa9779215bf3ac87bf98a9279ce76d76afd556bb4c3f9afae690bf451f3cbc791e2da20fb1544df597ebbebb68a7791276f3adf160991f46a32cbf02b17cef71e388fa30383e962fb4c2bc42b45d652a788a2ac4c94d68dae6360e0139ce76d51008ee977a73057af9f)
(br 199
(pk 8 25 0x711b88a2227052d04ea25bc762c4a575f82d1dd9e36dfe1b7dc7ce391e23c4c42deb1e43e45b4f66d514f86fa67ee2dc4ae345aee65b2eff0f86d4a8fc1a478f888eef483742cb7881b46a06bd267e1b054fc374586e62eb5f8f4a680b548be37b162618a3d1f99fbd6b4089bbf7c6cd0548a249f88cdabf7bd8b2b8684c14e7541a9e47d126f3840a8a7cd24fffb8ea3956e64ad3c76580368b71c6f0a0431d6f47ab5ad729f07e07e152d2f55cef48f23c7d35c35c7feb8ec507ecf793bc6d96a3c0e01)
(br 89
(pk 8 36 0xffcda2a3d7e695493667e1ebeecf58f5b8816b4e46b16898d6f496fa90e4bf228be16e8db4c9b0371e2723ca7cead057fadcda7a56bafc445f6688a7382798fef2591f1157e1326c5ce7e395136738f5faa45f099a4457931055ff1666bbc06e16e733f3534e2df139e68f5f84fc21683e8fe74f2d71ccaab5d6a531aa409cd7846dafdc74a5096445e4d2049b485e1549373e26c9f4f0bcb25c0e0af3b8bad9e9597e6efbbfd3f07045df26f39d2ed41c5f9173f0a5beeff2a6566f8465242ae7a01)
(br 221
(pk 8 27 0x27a8a58985b6e5b9d7e845af28c72e38692b956a3960ab17aa44e2740d7fd68b393dbd2b45fe6098a3e7ad28b5e4a7108e73129e934956445f09844ab3489ff4d7ce79fd508cf9354454a25a734f1d7f017132d5104ca8d15fc52838a6571fdedac42b1adce8c6b4f4faa58bb20131657733d3d9b9cf89cc55ab9509e567ce7858e95bc2c7bcb4c8bdbdecfcef759363128a1357773491e40aca523d55c73f66e6f82f453e1bcb3882f2dc7cf259d2893e8f215a7840a8bace696e26e30d3c0dbf828b7f6542763147e3e734d3eaa55f1cb4aee22bd00cd7)
(pk 8 26 0x2512d568911d72226b58b52a5c5f10b1af49cefe5d9bc44fdc3782dae1d63913388ba7d1ee609d9c453df2c5f35e1b8abfa5cb47f6d0bfc7258b5de4f9fc97ad0dbe39100955e8f48051e96ed5bc1b036bb13ab69466d68d19b35d294b26f11fc35d6e33e1e86d1e9cab402221b6733f1c7c6465c2796a16227a42e5c02568d458f57f03a3cb52b318c4d23a4f1382a8b35039eafc0593402ebd31e906fc82d006b49f35c35f7378229776ed5f86924df40e7a2300b6817e5ce4cffca7c3447591bda6f64d77c03071fc786260165a8fc1bec920d917ce34c8e4e4be6988bf8ffe44d77f458961ae84977ae726f1e0b)))))
(br 171
(pk 9 24 0x7b44de5b993f977c773b99e9024f237b453d20d82664fee6341b061b1af0c6d956cd62cd65288fa26f171a41219e3985632c589f89441a643971d9f64e3bf99e0482f399aa273997a197a53404b88ded5f39c9cf3fa5bf690d5eb15b4ca65b50cbc27f668d1ec195632f951e8b9d687b76417ceb5c8f613d2b771dfa82a3b9b12b36f2875eb8e3437b3c62b57130956ffeb99fcc1b07ec558ab550499bc46468de53704c568e3a0d4318bcda27b56a8914cfc748632a26bde99544346bef48b4e461c5d9f6d87eb955a12d526956262335e65028b98d4636c57ff9af7b2ada36cd35f9317cc6b7a7b3a43967352ecaa942a342e0d4b75e799ed2e62db59b41a7ee52b659b6a83464db01ad6e7552cd22b9a13ab99f8ab3c14da863a218ebd25857951a3a73a5e68db3d33f33b6c8f0c5ec19c40af0c4e669923e0c336419d37a138c215fc379b67a427e72e4178e9a840134719d2c5f604e75d88ee3bf87a37a7235722bebb098bf5a2e19c27da79ebe1886a075ae338dee3e9851db5a7a98c3ce9a0d76d181a2ef27f4ad72a540eb5dda4d30ac72201)
(pk 8 39 0x2b46215e77facaa9ad9a5a9736935071fe5ac37dc9c2a2d635b85a3e0d858de32578c604ab4450d843275a8ca8dd9a6a233e50e76698594e7832d6db268af85b4fc623329bc2db52b8d74a63cf3372915a32347f5698cb6cca22acf5b068c8eea513ac812b5ddb4bad57637b296d0730addde33d0d2e5b19731bcaf5541c6b3bd6e83274a5526d5db2f58356694bfcd5f59e7f1c273ce5963fe592e16750f13d11057b))))
(br 170
(br 129
(br 126
(pk 9 33 0x4271ae4b1d84295ba5d467b082577bb4c62f28ff655a8e429f7dcfc2b909a4296042ea33fa8eebc9c4486abd8d47f2ac62aee6b2ae6ae6a7552b9cd67dd6f5fecd2a382afde7e1751c9c84f6d7c6dbe61751c84360d27caff631348536d9771561b81298f78cc69af15f0694d470ebccd478215f2d30a6fe7bfb48381a90ae27fcccfdcc6a9d55a817af20a8a23fbb8f23515cc4e78d7d9a752949a4f6d61721251ace3604fa9fa2679051e4e9a14c1be53f1a7d8dadcc26b31b71bf429a25a7ecf867b449842951b4cc7da51cae424e8acec331d32679d6ed9cc36b554ade9713fe4848e79c0b6d85ca6c6cf3fa1ed448457cdff1beb09b6e0e1bf05d785305dcfcdb8476bc3c6fa1b5bc62b74b815a8ecf75a0ef3460aa0beab883e49c605ee67a16b39e990714e2b2d0cc13ef7718cfd8c798fe9b784d2a52ad2927d5ea95395c2eeb1f50a8e41c9c6471d11f4e9ad1629cf73de359cd86f72ac3b7f850a44ab74fd856c5f6a57590a5217195154bd)
(br 121
(pk 8 29 0x1a4f733790a59b10ade139afaff655909e48a7fab84539c1f598a5f2bdf419eb17064ccaeb7a949b7f934df56bdef242578e47afe6eb23566dd73afde4dbfcae17250ced4738b9387bbe95e5b5689d6ee6172a3dfed1ea52acd2b50be57f4423e93d1c3d330f5060c1b66c9afeaa14a8c5f7bd29792b894f7fae30c8670454c352836ad17c830aa3aecae4d39c9def4a5fb5239c18abde5589ce747214b886a56e15fd2d28ee6f72cf6785a5470b82f0619734b51def0c97ccc2fb24321ca11f45a3ee6cdf073eca2a2c83a94f)
(br 116
(br 66
(pk 7 22 0x3f541881759168f3fbc2baad057af38d547b9edfdebc5462eb56f339fbce69e13fe6275aaa87264eda91cfdbd156eb3dc4efd2dbfd9e13dd4273963dc849ef09be635d5a88afd69aa44f29)
(br 110
(pk 7 27 0x7baebde33518ebe5f3784ae6fb36737be7df7f6948ab0af5e577a38c4f74a4251d5e3daceb795e2eeaee42315aa72faa3866a3b7e0c3fb7cf629be951f547eb25233273de2a2920ee6b7f9)
(pk 9 24 0x3ca3ca39ee84ab23c9dec2a83d306b8ce2bedb7bcf29e459ea52aa7bc4090efeb3aa429398afe2157a6e7eca667e0357bace3f4907556f8ab738f107213edd7bee1ec1798b5e36f6137c4ef08cefbf961419e95d297af2ace654e69e11656f0a8e17210d9063ff339e9bdef241baf03657d1cf5f59488bfd3c8b994b92f069ff3150a71e204e6aef20d3affdf6b53aede363fb5b3dff8c36c7197ff13d8293bee71107199706d3906436fe556f8d7dcab3c676b52d239cc7af7f7b85c40a5259fde13a5c459fc85ee8f59c5dc542e5325dd78523c63233880e2efcdf7f220ccd4f6c334a4ab45b17d867063151caf193c3d68f791d78b88b0a2b938af522b46fa7326caf5bd6a17552ac144ef793c737bc9a6fb8ad44ea97d321926d0bc27a0bab9edc652c6d6f810eb7b871881b9598cbf49b4b6b71b60e7ebffe5b6cab115a6ab3e478c88911799cea9e8f7cdfa17830f70622aecc6b7be9505c295ec6d6e573ccfdd0a33375bdfcc4551cc0867cd3dfa449ef2044faa7b01507e6a3bddd78f7a7a12dc525b89febc5cf6ae2bae939e194cb)))
(pk 8 29 0xa393cef961a530c86cf196866dc7bb5e4b14934604332e3ff220f9c9412c78cccfcb58d4ab7f01b2d458fa974497fe34cf25a530a5ef0b440bee63a27d2c6a45a728710f3e532df4b69cbdeed66cc614b1b22f023eda8536bc4fd24e36991fe1c393de8b5a8364a0eccbbcf20ace63231479acc65b7ff12592fde1923bb6b5606b466c96dc5597e97dc8b33421f7ac760e184a6a55c9dee275e96f283836b522d0ee30e9d65a5f19e5aa588464693aee1c77743243c790e5b521b46d0a84f73e95102b3bd75522d1dcb68395e2fbd7b))))
(br 107
(br 135
(pk 4 5 0x33ff6f5c55a850765)
(br 82
(pk 4 10 0x19426d75f7ebc929e271b4d1e33)
(br 132
(pk 8 33 0x329cfad4a158f47eff758ef8a697eadee6b5f535f28c0e08f4e6483f72702e5f50b0a5cda4ee2b552b2ec7135ea759d861c1cf061424e3473272b9b80bb92b36c09dfe4394fa8e4595d67456838a66f84fce0984f5b11a4e643d6f461ac54e44b530d5aeb97af3ebee7a99ef5fcfd837827a3ed8b19cc23b3e08ab2aa27a86850454e7d3491dfb52109954bdac4148fa7c6c0a3b6519330a3bea893b1562229a54ed027a1ea9df7d94e14f51db2dbac834fd052bb99ebd91705c61ea229f31b1b4e5472acf4c89c3d8cbebcd12ad3e1c97e54c611274a5963c19bfe25fe79ec455cf28f3af7f1fd1679fd09d080a71ae4abee0d71175f63632b395e08fa6647d917)
(pk 9 27 0x20887c8d1b7d29dce42239121b2b4c6e651e2a562a7f2f728e8b38c42f245a8d52f510eb13025a158258fb4a4274210b8881aeeb7d3869a7459ce6efa2e19110ac166d629490c2fa04f33e1ecb87253fb1889c160956fa51bd57e4c71ef9e79e253c7b9c82e73d102cf26c8b42479ebc660a7841cce29cb4c3e767e0fc342d3cc14f479c6fa4c723f3cab7f0b59eb756b1b4e4ad22869f1d7e9f314b5a05a729deadd46634389aaf29d62a3272d45790a534e4f589e9928dcd29f642646e1a0a5798c393d398813d2bc67d8f725266c4558b049495c34f76ad2135c89639bf258d68b9a9d4879e657d385cab478a90f288b21b8cd609c655cef3d1ed5e0a8f4c0de739a3c9ebff79ea24a213996f739769afc2fab882fce7f20ca41fd3cda4829e1942c5053a721f266d31c5716e78f78f7d38d3e66519cec5a05a69cb3d473409521cf707c947ce73229ea1ba14f81b05fce7942bbea19e9063ce354a8fe81b8653c76a32d7d14dfad339dfa722790c790fe45dd96c883e46457fb0cd89a43379a71879c197d478dda67a8b68e21b8d3eb22a55f293cfedf))))
(br 85
(br 66
(br 217
(pk 8 25 0x68bc457f9a46f559e1738cf5ec0aa579278be9c0a53fb3da7b28367b32411bcc35c1115e4df27b3c5f521917b4d0552843bac46d0a1e079d1cd7de6be59cd4ecf69a597cff4b2bb8b889f417f202e5552bda4a98f09dc66b0899bca177f8c96cc65595efd0f25a6cae3a2f0ea12c41f9e1d7b74aa8f1b82bfc6b22cf22c3d9b5a9de873e9363738dfa2f8ec9c0f420d9647979942fcb47bf45c694b47b4cd671fb3d27d1)
(br 239
(pk 8 26 0x208f40a37029126d8b06abc90c2f58d3ae85e1baea2c5c2f0d37dceb15395de6a55dde1aae6d8e3b06caf20d8a1cc67a6b2186b4c6f9439abbc1f6cdab56207e5ea73172f11e609ee7aca9e23c22912fcf29c5f44ba1bd2807ed7545be638c9d9fedce7bd3c83a623cf4bc1b57016a8d7915c2e7b623da213eaaddcc2e0b94879f8e84eeb916c52da8b63a565777b98c0aeb36b58d634741b69bf4aee2e61e0ba9d0567961d016ee57167b4dcc352cc65f)
(br 261
(pk 8 22 0x7aba193a3727b4d45094647c3ac486958fe87225da52e97cf4bc22d0ae884e95efd55ca1d5130ab415a6a3588cb285ed43b52550aaee05b12c7ce52193613b584ef713434866bcf06c6b3afd0eab8455e65557ae61e33e941b0e0799e22c46b3d58b4ea8f6e97658e97fb03cf6311dc449a2ff7ac49b78451fbd9799ec36658f38cf6ae3bd8d45f171ef1465624da5df72da3dfa572151179def4c6a35e5f9673a7d384562f611652705340abb8299b3f99bf0e53e9ecf6d7ccf7b995ec505335422fda3ce632ba4e4d82ac69cc6d3937cd7a9c29a92c435cfc8f5e7bb8d5784ab26cb60d9def22fd339a1052f7b1acb162a769fb570f705f6f18bc40bee0f21589def4d37318a7c1)
(br 250
(pk 9 34 0xaeca8f0826fcc3dda6d69eaeea9315ec11151e7bedc5f3e84ee320ab9a4ff1bfe834396511e635b99eb28c7aa55b118b969ca71882b9add1e57ac43547ce27a9c37ec2c72350d5caefd8370e3f8dd624fcf13c87e4e6f2847ae6ad519fccffcb28b835e6f9f9ebc6cf2185d4ec6a2fcb1d07827aa71986632bc2e7a110ae74d7439367d0afff48ecb1c62f09b5ce5b26dfad6f23d9643ab9963c5e22c6e8465aa2213b58790e42d5f3a0790e7dd0ee3a37d46aee635488b4cae7bece66af9bd39cc29fc539df39946f4a1b90c39fae7173365b791d1a738465da80b963c0a3a1e0774bb55d577824d96d9ef9bc95e1bab909e8285bca1e3a1f831ca619a4af079b5723ba1c849b0be29ccf21e86640ffe429785ce6bd0e4277939e1d35d568365785cf77b1baec76fdca71996582e5e3c93aaaeb9c15ec2ed643a79ed1)
(pk 9 36 0xce1a1bb2869ad623eac4af62839fd38cd6529137ea9a4ab5a6bcff7e9a4ae7dba11871afc9574c86a27aef0b582ef34bca78e63758c15d35978363cbae684d35d3a3df9cbafe53a08517509fdfb9e0c70f3fcb5ca58b9989e829760a7a1e792ee08bf8d19bca0e799adcd4ed7f868473722f2734f824788755ef4c5bf3110527d381ba2f295dfaf78c3e66b6790de5c60ac7d59c7d82a719c872c57918c5bf4957159b3376a413390c82fa8f5481f447f58fdb08b16e875097398de79ef9c97659af3afd68e705feef37d672086ccf731df2794137d741b3bd2e2b6981deaf8bd9fec959381f4433f0a7664d5fe267c791f6a434391c0a21e63a43511fc3d2c43cf52b9dda34a2ba0f714b4390da6c23af94d6377333ff2ed90dc7e30d63aeb7a67efe27569af6786872f2d333f8f1f47d77b2aebf4573bfce6c7f33939c6a962e1e8676bc761c1cd3b3c1b05569fe5ee6fb99bf222c6b4c7afe7f8697739b9a9894f520b9579ab4e3c865f)))))
(br 50
(br 217
(pk 8 30 0x19f90f327abbb3dfafa4d92d9fab5677bc726bc3be4864122732120f2c9ef6cd9f4bf595c24838a4f5e7bf793d9e0a1490fc267e451f497e68875efb6411d27abbb9cf904aeee12df314e136423addea3e867deb2149eaa22e5d0f03c2ef6a756a093cef2ca0d9cfa5076578483ef35e6f88a9c8528b03d044535a7d94468c7d1ebb685fcba2ea89b42fe32b93c74653e21aacb6b776fcac88a724bf0852a33fe351fa1e9f1d79279e69c0f32d92ef9a241f752792106729e9364b37050b93e9c5a3a5f)
(pk 9 27 0x961f469546fce0842fb74f72585068a4411a452e8ed48158496443a5f0b73cf282b17b3d4f4c22219876bd671090dfa3aaaa97f16efaf7967f27a9fc5c1f50e7fc119dde3df1a87d83390a4463f3b7da6f905167aae9fc35cca227d0b872c537c7dff3dcf51f52c84ae6ea927d398d4d7bcae8527a98d69dfecf37c2e459fcec0c56a3b7d42f67d205614b1a8f6a59b7bd623fe5177b2068c6c1bf196be9eb285be42dc6a821e7903c5a1e516c8bbb6d9566bea5ecef41d0e2f32d386375cccfc88a7f22f2f9e4ecf42e820b88a9c4f217afd37ca9f2a309d9e1e2acbb974b3d95188e6ca91bac5548b37c37ba4c73d825d16bcab4a28e97df4427b8e93cd67ab3a7d45ecdf35eb2ca7f5d6353e90d72090798525a8ef93d1a68b8877c17d3d8295cd26b7353dcf5459e2721c1c632f2ce1c88ac526ce7fe14d39ecf751791705af0d39ac1475558d73d31adc862f2f905e67c7d53bc919755f03d7594a7fd1179178f7bf4aea90d7d5883d3ecb040f29df5be07997c91441f2d60b4fa1f646bc7af32dde9ad64b2f70a4fea2f2ca2e7af5394f950e2f713df3ecf3c8ba89ee633d4b38a444872c96f2baa92fbc3))
(pk 9 31 0x1d93bdc128a435894e17c12ad5cf4d2a25ba78e814f43df417ad51c7382ad229f35a722290837827193627114d23ee793d390a4a285c8474d67abde046dfc7f131e0d49af1de1d3fa0931c7ffd0a5f4d26b1aea430919f2a55c0febe3bba26dfacf17759c7acf0f2a5fcd7a7364a933fbb947d41596f9da0f2110274bee9775f5baa95dcd0e2285d4eb3a0b3fe67ba8e3df3c86a2b15a9e89d2ef7a0ea975f0a41e0a6927b1b37c7f9f20a10f73502854766cab14a8d54f5cdefb251c9eaa07e7e82b73d539df677d3af9135e5a1b85fcc3547590ca1029b362229a4d621414f218faf5759432a7410f3301796392e8dc1b7dc639e0a1aca6b7ea7ae6794f3f58c96bb54e63732155f17795893f26aecb63239e206c3bd8bceaa4149eaa325dd3dd548adbe8f2785c14f69c1cb9a8b46fe54351d3d7f0f7e6cf279fd62a2046d5a86a6bc4526baf909c6caba6b3d1d4585e865f)))
(br 217
(br 63
(br 126
(pk 9 32 0x5d1151d453eb73e9217eaca09af3c66659c0b2845a4a38a5a68f20bf9bef222f1abde6290cfd7b0896da39f94509d713f7ee7e872da6b9919c22a09f5163df8c655c329a03f3cbf88a55a8f2a9d54a29b479095c9a6919def6bc82f6292c798e7ede928a2fe8f7bc667a9ebc9f504f73e75e339341b6351db8c0d57cb9448b8ac27654f82e65463efb0b688e37f06b9be51feb4cdb6cfc9a2d7a9fadaf30704f458a2be5d6a8262cf976dcae0d7eadcd3ecabfe7b5b28ccafc0a6293d38293a7b523b5048832f657a1cb6a3b99e39f23f906c73f1fbcf182dd1af605be37cec8e7a8a367923128523c7e45afe58e0d8ffef5281fabc23dd23fb543be903f2fced6a9f51de127b3dcfa8e78854758ad73d26a1ea4324fe7f6cedb687d23c1c238b4624d18e19971ebc2431535b1484239f5136a5edc41f315974f7cc233e6b51f1b336f7a89fc9a7a18ea92bc1cc7d92e8d69ff6f795d052ee333d94866653)
(pk 9 28 0x250c46e3e9a46ef794496abf4aaaf21d6dcc1aae3a840fc9c1a16a1b500ada1c8eb0221c695e2df25719ad50990f18148c621493484836f24a7a0299e66fad5645a85fc1b9952df8c2195f9624e2efb82dd028cc1c9687055faebae5fda89c875fe793e3c9615a2a38eb4cbe3d11515aa5a6ba723327e2d1896276d31df67ddecf67631514ad3e210dad41c9a5f853d86dc62ab9e1d6e7a3176a0e3a5b0519a9e6bacfd67112de453af3994d1e17698455dc2f54df785ebce6aafa34f2bf994cd470ca134dec98eb539bd8e4e6147f6fbc2f5eb792f671991622a3d9eff35a8e9e65699bef352733ce52ac45199fc2ed31147aebf5567cf6a941dcd758a6fa3cab51da622ff4fab97ef47bbae32eb2869be33699fdfa8395c9e75ea92b0413f326ffe8dcfaf2579cf9d4738ced8dcfdb97fb9889ecb17395cc6eae19618646f6f16fb552850da14ee19b41c9c44fe7a2fe55587752a11624e5412fc9385f29f4d22a42139b9c67b4431192ad6257213d34ade3b528a877cdfe3bcb877511bac5fe7f3d1521c50cab385322da8ea5198be7f277f8d20bec7d458aaa53c9725856288a65e72acf5e11bd5a7))
(br 41
(br 126
(pk 9 29 0x3d8cf8d448475f4d67a225f485278ccc7d417f65478f5f7b4c43e41ae6f8d36b21909568f3ebde32192ee89360da3caeb10a04879475cc07e7d791143ba1b98af8d163bb7fca36df19a4cae6a5636673d2e8bb9504af06fc63257212ad164a3d67e3df8d4751213d1d7d06b907c8471a9bf66a657bd1eba678ba8e3375e08be9b5951e7af25741169f4b1acf81751a3de5a6fb1599e7d37de49a32f921a9d623a7ae6a26919cae7d251da2b718e662fbc7d42d31a8f653d3dc11d7b8cdaf30733c765caa5582605a4faa3b4c5c9a49c723333d09abeb613dda3c275710b286aecab2c49cf3651e5751c6322aa5422aa1abb21bf1efca97a720e64257a7b3b52629e1479557766ccdd96afbfcf4225158bfc276953931c5a0a95f95bd57290bdea39e45c5b9f3e90735bde7f1efc8533e7bc86e885f4f26665b22be3c9faa43cf3155c558af62a3909ea0ecb7e2ed8839f6a72106f99d71384e1f90cfa7a575919990ca4c723a2bf27188aaa1495c4a79cd9f5be67cb96f3a53)
(br 121
(pk 7 21 0x1bbd7cb324452d956578ae4fecca5bdfae47721b504fcefe0dde3b59732b7c733242b791abc27ff25a997db9debd3c27ff0ee5fa10a19a910b28eea92a12ee42eb7afdfe2b95ebc451dc5f5473b916cc8cc762bc28af4fd9b28abb32aadfe73f6057b3b995cca9a05cea92d5c37427b7413b532bdee58abee2165320a719ed1)
(br 116
(pk 8 27 0x7842bc9da6332c7d828884e64ade42ae643335dfe05bf163e16b3d9566e12a5bcc78e64a8b39b2e78677b7f08b52213e9fc6edf51c27cb9f15e4abf4d73af3e8c5ebc9b629934d3c40bc2ff4b0ba0e6b1146ecf47d515dc612bd06fab92afc409fc84a84a588eea557722c0bd8bcab2c4a614a8e57679f437e6172ab8cdf039f785cd629cb089523d47588cb9ade55f94f83509edd)
(pk 9 28 0xfa2de75166dcc5f790ec88a881426b10cf88a11f67aca552dc8719b2e6ad42eb88af66b28def370dc9e580a84872d653d06b931dfcad05d561cdae316c65be19057dcef17d6af2b70cf3251472cda0a7a9f21c16aac811b8f41c9673d5108d5cbd8d6f4cd95219ed56a39cc8aa5bf0e35f8cd886e85071151e2510cb1c794ab359e8aa7d5c695f9d0a65f8ccb17f76ff2694531a12e48a3ea2c2fa1dfc42aaf6a263117364b2165156795dde5f8d7ce7798d2ef4173ddf9acaeeb8671a9f319eaa9764e6d8f2a90ade7b0732852a8cbfcda7ab36633ee04f696761978c96e8b3457e5b76a0e633d568e95c66a48f1e63c86964a8ad47278cd629f2c5545c969f678dd6214eab8c8fb212d480bcf073dbd12ca614e3cf6893e25734b0a745627a37ba4b2d047dbedb839c63b2c44a43512afa87246abb4fa0ed3449ede8897f2c96aa5d7866c5f99ea5ae895538104d93c5c4bcd4739b5845c60bd941c78c9ea3d92d1aea4668b2eca255cb2189ef49754f65a5f1d2f))))
(br 82
(pk 0 0 0x0)
(br 30
(br 202
(pk 7 22 0x5b90d449e53afe8f2c212197dba9d6a4e68e5e04f7baf303bbb94e6709acb36f96989bce3eb8c1d7b595bd4e9cbd458daa57f0d7e9cef17d48c08cdea69ccba73d22d9fb4ccfdfd9eb628f6d9e8ce45879ec159e0fc6232c55bcae3ee365a3f9ebefc85a6f25f99c432cef278d)
(br 214
(pk 8 27 0x38c64f515aa33b3d0ea39f42f0d0efed97990cf42517b58d6d25d0bf9548e8cb055cc08e9afcf9be12e9ac81d3ebc8ba56fd348886fef3ce35c098106a7a8536f8fb7467963cbf4952c86ab1e2784eab3d3584ae322d4754b4dfab3444b32d3591b89454aee62bccf2fba1d9d420f78ab5101d9b737919ee881456c09be60659c794ca54272f51cb5424b11a2194fa7)
(br 70
(pk 7 22 0x5755821291caa3a89e93d0e2f3e8679f2ac79073c82df2dd4509da33e9884e8ff2fb21551215384a33e5699a68922b3214ec9e844e8786759a847ba575193c77c833f6d46b73afe7046cd5e50482677e83cfe8ad6607)
(pk 9 30 0x1ef085fa6e4316a7cf49ea39ad94ae6f8d64f7f1d45a3de5a61788935f982e349eca1d95d46238a197b0bc7a1c3a15bbe4a37d177077db8c06cdf4c17e99c6ca408ca7eddaa2f679fbece654ae7af24f823ca143d1251fc7dfdad70aad5e4863f192ee896b8d1d219e92a8e9f59a8ec5a1e177968acbaf6a29c98a1d11ba1d07e64ab1e0bbe98ba65da27b5dcf1fd04dbcc94df590ca087777c8fa8366a1d2ed93522c57c94f7dacfc98e54d4706cdf11131d9e6fdaee3209c73e07e5a966052c974727ab4893af217928f4e824f3d1da5c291d289790cb1295ddc1e822ff241f78876065a7206fdef58fc25c7fe56ba3c45ef06a7b4121a8b3c269d836a321a8e4486388ad70f5559a9eafe51212db64d3a4a9add2e7ab680fcc93c1b1d6a619f0b3d44e698e75ea3a7cf54592dbe17afc849af27f3ce06c8ab7bcae0bba26e47af5097db02b2419687ba628469741b5d474adcc1fa7d9e96877184ff63a33a6fa413bb457de7b618e8fc8fcc4f4df0afed9eb57d0d268b4f30e12dd5f88954d679c1d7fb6b715fc09be0d9c65907bcd19fdced3117d30394c67))))
(br 126
(pk 8 28 0x36daa515916fb876892a42d44db9fda67bd5222ebe7d0ed12fbb4d092a6c8fa48b0d8394f8fadad3a21d9732b7c54d847d199fc8655b0916327a6b4ad125d226fa3c44e988b9f1bea97d27a8df718d67b4515a5f3f0445a8ac35ebd76f794c652521281d2b5b9c25f75f95e8ad66a9f1d8b513e447e5a1aba6be573d53e2ee7d413d730bb1a8948b5967f813c99c5dcf0c73696387dba2d6db4d8ce34f1bb282dd7c29b7c15330c8e0fc31caf5dad54acf3694fc81aaf36a0b3c646725097fc1d65f6d37f86c1b2fe3163bee6d1f6ddd7c7b4fbeb4c8671a2b4247d7a97744674b874c86be9b653d732a6cf414b94cfef307)
(pk 9 25 0x1c61b91794ef51cf53d1908d893c559d5921c226fec423472c969e93c75f4d31c7e62b1a6884a7aaea8e51dc72c67ef799feeee2d44a599495a6ebcb165349564f38e7cf63aaa4bcb070e71e558a3109d0c2354ab624f1686e4f5d9638e89e92c275fad79c43c537c8b67b59626b0518b9cf82a4dafc665363545645bd7963466b1bbc9fec8e978173d278b47677a5c55c3a56a2faca43cb5dc08663aab527b3df84df51c33fc0cb0b9d7a5e7c9f2a459edfce30ae4a8f28ec0cb2acdf053b1554b1b9d78948b7d15ea6e962f42537d3e0945f792df45d83a6d1e8ac674b98d4892dd79bee704729ed12ac9cd1cfe3e9d79de25732afc92ccc58f35bcaf0b93ca3999cefe27d17bcab0f747c8a82b15475f95e972ac45ef19e53d298b7f32e8ba89e4ccf6f58d4332a372adea136cdbe8cd1639fb3dc17bc555c252695ea4b795dc63faed5a7))))))
(br 192
(pk 0 0 0x0)
(br 63
(br 250
(br 121
(pk 8 25 0x1cd4cac49c7709e94e622577737f608cb14ece259bd1259ea0e9589d47785cc3bdd510a7b2f86e3dada949d7eb5348e40795f16a4c52ee5ff1e1265c5f20a72d4552ff12a78a24e42e6bab527bfaabae7a9c67f17de5393eac54485fa174395e6d2dbaf157ee6377b97e54967be627bd95ffe73bf09d5c25371f4a833f62a45ac50eb530dea13b8c2aca6aa79255bbd850a61b2dcb42d1872e0e22ff47d790563da918657dde7)
(br 126
(pk 8 26 0x17f948b6b47d1758ee32ff1a4295dd5c2db5bd7bcf75885cfa33129dc5a619eea56284e2e35ad83613afc297ef47bab84e3b96ea84eaaaf02ff9567c57aaf585b06e8a7da418f2d7738ccaf562b2f78ccfa3dc53ec3f0caa25345614b4def273e8d6f24a18ebf4301ab64e051d9ddfe3ee4f8a6d3183612a0b155e5ac1c5a5403f6b06caeb121bdef27848d2355f8ece37f8638c9ecb7f40abf38cda5b128aa27e4a1f85c5b3111461dffb7913f319b3b3a1ef5485f7052bcf1cfb28cd8d050e6884e312a51314a6b72d0b50c0a4f9ac67ec29938772a432c77fa0b2d98d66a8acec73f611d4ddb58828b5d7d6e6f816e946af0b6c8fa668bcf)
(br 101
(pk 8 26 0xcfd2d8562ca7a6306cdf051956880e6bd65ef169c6735d35e7f4b56acc1c82667a8fe7641d3635089ea3c4ff996737b85cd2f78cd94d6552a4b571d04efabfb21d6f89e27169ad9688544b82e7271e127663ba4bb51fd055ae31f45a57acc396506a4a641136b127a0e9f513bd8a514747faaba0a73f3d417d2cb7dfa8b063e7aa0fcb796fd1b96ca39e575d1d39fac1d32ef0298836415d628368b9d2c3b0d2ad179224e55a90d375ce58990567df876edadd1fa9505f706d73fe5773d517fb9c9eaf3cac6d473f235f74f54e444e38725)
(pk 8 26 0x3230fd8c60dcf2be1d8a1dedcb75fff835b4191a0a619b477ce838c477b9ed4b25a518102f7e658abbe8fa1495c45ccc9cdfc66d3cd6cf3e93debf4d98ebf114f7e63da7afc452ad1e7d578363dc1b37588f7964a04083f7af1be992b7c5bf21cdf7dbcab57e32571b8fe8b838d311aa7d58a8e3379a90faa90bd8bfd7e5b112b9ac1445abc25aafbdd0d3cae64d9cc88364a22a3cd68399531c25baa38cc2ebf58bd329164d85c29358f5fa79fad4f7d8bc8cc19ca44ae557a83fe8cafd1d7cb2bace6bf6ba3351c45e5c66527a3d8afd2b0467e7a4aa3977c9b507169f5a696312f92cf2cf299167aa91988acb4cf50cbe8379c4f54aa9692cee7ccf1db9d8a3b93f3d319de2d4fad5a6697e8cd1))))
(br 126
(pk 8 25 0x45a6a2b2c536ac4f423ec66e29f51cd2ff04b545c273dd5d7262df9e123158130d6e6d275f86398dc4a9ed45817bd62a39c67bae595febffd1eefc625b13a2b02b65153af38de58167e29f315e653b98dd6337f90cf5fa13abb8a7dec61f328ad8e7ede12db888bfd2bd8a633dbdaa1f8e8b11d968a9db96d90d6a0fa8ec87f72affa94f6aaa24e5b3d86a948cf6c65114be33b0a19abce2d40b5981512a15dd3ff60a272d9ecee79b12bd4715ffb043b7bbfcf)
(pk 8 33 0x2abdc2237f66faa6ab151eb53582f2c573bbd78cc23faf304d215e0950ccaa2a92dd829657ca7b73054b15558ab57702e5a50a9945efc83470535485c7d2af22bf3539a2dfa1877496098ec405eab1445822efb3d4e317cd28396dad1eb7a5afde90c359be8ff6969e20fb055d0a4d23fc78ccae2a7a43279e6a4448b3d5a67d9f068ec1471d5e70e3bf5d51d3e7b98d8a3b8b4b5aa5aabd0769d11ce4e55976ab89ef4bf6553732aabbc251165fd08a0947951622cf72c662d2f8b5275fbfd54a9e42e75e7a9f4777b14c5f39a9bd11549c27cae309d62cb8a12995d669bac51bd49452de9ec964e458be2aa9413f95e7ba79ec771babd397e74c6ad33fbdeb151c3b45d9)))
(br 126
(pk 8 22 0x1725d35489c256b34e567181ff134ec947295e6810a5be0afb331efbca2274c734c88ca4e5b199adccda0a7e3607da2b2bd53e4172d8a9a594af1d9f0e91538fcf41434d7c5dc44da3b4487644b6d894da5794c25b5c4fd6f20b3140eff0a676c0f8df7ba1375443552703fe657b8968f520bc08b3e37d19866fa5a6a3309c68acce1858dadf14f47b8538c4d94ccffafbc62ee459760904b5e50585a678380bbe978ca6aa458949f719e17d16f579962cb643116d484ba6332c4621ad628bdd8159431672995ee335bbcc1ca2c09a50747ad4a25ae2877b5bb4ca83ba257df8e7629f5534f2c1cf)
(br 108
(pk 5 13 0x3b8f4b55a58dd9b1d27ac483968b9c5de2fdf475e82f8d433a93ce5)
(br 135
(pk 3 5 0x1a45e9f4396cdf)
(br 121
(pk 7 20 0x3c253f0a6dc440bde77cb1eeae5589f44ba9754778a6e614a8defca39cb75e51a082ecae7e49aefe411165aa4b25f33af2bbef75090a6f41f65b02149fee853f251ca692ed51f5eaa32bc1c7d15eea2c57a91eb29ec539666718fa14e593cfeaadf)
(pk 9 27 0xfaf788b4c559e8b58afeb5589ac2999a7c55ab92e2b604e68b25b3c9e6b6045a578393e574b58b9d5156a39e8cca3cb5127ce422e3177d90719b2a88fae73293896edf97e05bb2c5a3986dde5dafcef32d13d39cb6dcff0cfd9d8bf2afdb9d9562ad2bf8812e515dd6fa7a6919df9de2d1724acf3b1f7020377f2c8706dddbfc61df6e3369837d7c03fe283b14b7e7112eee836a24f136f466fa51e58f4cf4bba22e3259ea8b14b1aad32d2f1710e1a5efe63d577d65298cc0de3519c5583633963bdf812fd55624f65199097be584e5f5ef1775e0c2ebc5cc07c0b4c8f7aa2b19e7e13c0b3e7afa6b19b2a2cbcf4d69f3dc9eb10d7b16b2ab44de98fa663ee04291a68cebe28ac678384dba871db2a8c4466e30fbccbad32f169e9ad95fc8a4d70aab9452ad1e9667bd956b115138951e9f2db4c9796885ee6a29e43f223eeb7c08d1c14afbae2375533c5cd6ca338675d0365503c547964546f4ce65502fe15df51607e96458a78d46b654bb52ab8c0b07198ae8f7dcfeb10fbe1aaba336f8bbece37a2a86d3c2b3f048219bcdd3d5127aab4cd225a9)))))))))))
(br 98
(br 121
(br 115
(pk 5 16 0x39cfead117eb359b35e31aaabed7ecd51d06424f17b3676a2f087c0b928bfcc667d)
(br 132
(pk 9 27 0x2d43f8159ebb61f6d3b63fdc94c3940e7357a46da91064ad4de13ea72ef20e3f248be339cd068f3d870b7e7726240ebf2d8ceb3bb2a79fd832f3ad700ee6da3b23ecc1fb143bf665b532cb2de946711c5f0a7b2dafde1013ce656902994b52b89c4dc473bc5f2bc672239a5222ad5d66d96cd053d735549ee515542f8f889e354f3bf4bc1def57fec0923578c9fbbe4d1da95761bb68a62fbfcc3398f907ce5c91610c204803afc143fceeb2d5ecc54a2f62e8b071e4c7136a916f79ce0a5b1966ddacdfa1730bc24795de88bbb36420bb488119a8e530fb986efada4a5e17347895ef235d03cb1664d737e9eeed2fc78d481c6259f8dcc3ea547e02c5e22e5a248326db84d872f90e2988781ea5de21db7ee329df0e3be3df7050244462bb339ec6d96833dbbc1f4d02477b0aced727)
(pk 8 30 0x5fea6635aeee6a4acd0b8bee245aa4258f784d3556775f3d20d817cde586e1f9eeef86f8af091e693dc2aa5bed14377d5987c59e5bfdcd5527b87dd6ed309e968a7d4f01b568ed390086445713081f9d805df139b56600cd74e59b299de4a3fbaf2cd162f9e92a6d152f995b0e37ce273f6aee7b804968b23ecce65343bbc9cd13289a077bda29f43705a9b711f6e5b75b88856171025bf33eb3645a88be221382ab4447656f318b36ca4c73d26d7f00c182d8ceff54276f9ee4f1ba0caad256aa48a11f0995163d7d0f78c96c95ebd9b78440835cebc3fe53b40e53e602b96109ad7a56e01e7329de96735173d1ff98056ffa07b1e2fb889cff064fb333)))
(br 161
(br 137
(pk 0 0 0x0)
(br 226
(pk 8 26 0x731b8cd1dcaf7befa894534df8f1ade90b27a6d1e253689d647bcebb17fbe62a169a3d1b87f54b3fa1b8fb679637dde76ccd2abf925b4ece673b3951cf9b331d167372cf2c1476e9ce699eabbbc29cea6778ff523fc79a41b89f9d7f74e7d141bddebe7a44df6a58e913b4237692bf4f4cdb7d2c666f39d671093bad39c86219ebf84fd31cde84ad63717c9b4f8d6c55cc7bfd50dda4665547dd39952a88b362e6a6ba26288d3d5db88aad4df3b676adb25d23d3c4a229ae592cee8d9759b0d21a883bb26d274f828769e73d69cff4d63a5d2221d30e998a9254353e89f8a0fdfa3afe35acb988b4d5a334b5d517b29)
(pk 9 24 0xf855d4f3bda7d9a0a39d9a8fb2a53ebda782f7647936d614c7a44e5837bd20dab6e409d92a7b4bfd259531eef0fbb6d534cff8ab7963bb41b7e89c5426695b87c66d14be7bd9af62a69bde8a3d7d3bf991f9fc1f9f5c44e376351523d6ee3ccb956cb3d247b7cad3f8ad90dbcd647c4b73298639160078fc543b89a52cd38c6fce15fd3b25876da744b370f828ecb70a75a9e7f13e3c1b1ec2fa05e907de89b4b6b11e7a7df31567b812f63321914e6aa542b3e1fde9fd2b52c05e58a9e94fb4ece6f85295bf4848b3edb8cdde4b085172942c377a496d66d39fe90d9a0d2bc4b27a8fa91b43bd69db5caa1172c875dace6d8f3773954a61b9d96ef44d85253523b743f9b5fc4fa9bb50b5bc0aca68f1b9a4d79de2fbafaa4f4ab5ce73ab74516b9bdd1d4391)))
(br 101
(br 137
(pk 0 0 0x0)
(br 171
(pk 7 26 0x39f9f349da81aa85972af33764e7fd4fa2af39bed235a6c66ccdd537fd039b2a9830dc8be677d72c61f3c6ad73a1c76517a453784f75bcb134361299a6e6f23cc8ff7327418508a0d399a4dcb6ad5a93a0cd68639bc24d94c3e0dadd5a333ebf4d306d6f5254149d1ac75e91e69e8d8cd27ba4be64b431fca9e8cc748ffd4192eb4443e5f)
(pk 9 33 0x3b22cf454756acd2c715f31854c393a3c3ea5024ad5b319cf8d9cfef15f37c3af43b3e47abc1352aecb6b554a3c3e612bc148d5cd1b2191b87b3d61d912c86dda1651e9e593735bac650659635dc3b9972fd0d84e0909ecc545554c39137c8f112dbf564b2df3d5a836ebad1d7f1fcdf0fbb45dd81759841a8968b30d68687c6444fefd3d25598c579cef95f03539cc4b58fc84bb4df032df4ac44c75b7237e9487eb2b436479465abce704b5e3d334dcaf151d331fe224e4d16ee45446ed308cd4aeb0a03ff3917a991edf425d67d7e8ea59d8cd9a39bff688f7f43f7c7f6308abd6ada09554897378db4fafd1d591b9dfa62ca94ecf7024da3bcccc2059f73815aa40d56a2525ea62f8376e0271ccb37598dad6e6a9f3d1d11ba2bb96bb1bfdd6e62bd679ddabac5377dc3e6b5b86ea2a91113f556d2d6b46d3b7dc339887ccdbb08824fbaa8d270fe4eb7199ad9b59430771aff0f8121b05d54c9e1139d39a1c74667ed6adca283611abcaf10eca578492614f8125b5bd5192795e960a6f)))
(pk 9 34 0xff7f2ebd15f2cb5e2ad4fd85257acfdf5b9351f82977894661d19298fe331df184519bb2caee506ee6119d7849eabec293c76658670677dfd8c977c7df0fbedde331edb935167b151bb6db893481d8f9c6bd9539199fc55ba1999c68a8fefa0d3bc0562973d9336b30eaccb03fcd03f47f385fb70c8d4d271f4673d25784d2bdffc677894363bd66b44d77f22cc657a1aa07230e2e0ab5c7611f46e82975cf540965198cea3852d30ed2df429b4c29dd0e4948f1579c4af6f0e6d2c9b51c9c55cacd81364331e9b3fa51dfa4b55813cc7f32d983398afba0a96f449368ab7efb3a552a5bb9c9c9fd6b9536e5bd90532c677e9945c9cb27637836331175a0ce521c368bf54a7bb73de6c7da39565286ad4bbec649b68aaef1e312e4ec3b631bcb35a6e552daed35caf3dcab4387d9b68a17129665836379cea3746bad4e4664ba38af8594c96ad7a28d28dead0071147614c075a8cd76693dcffad2d9ecb794cd6b5d3a4b1d82ab50cca21de9b2e71a05e1b253051bd5a332a4b35bee43153d42c75e319994363dfd1bd5a3397c4c6b2ed53d05768c073fb98ddb5ec5f568ce2e73c184a55a63f9bc863a872201bf))))
(br 82
(br 202
(br 164
(pk 8 28 0x12d7e016db3af3d1027bc56796fa161994833e4f73d1bf3954d3d1191527b2956a342dfabc2c57b0ba5c1cd3c7bee0f57ef942975aa1675e22adea37ea7139dfb148b3af15636f7a722efbe7e1dfe5a4bb5a9fbe3446c86fb92c294e648c1aff66a1697cf1726f9a746c6dbf45a37e52a37eb54d5f00b3cebcf58a85aabf803063a20e94b6c512fdd39560e4b4c67b6637c4c1bf56523334bf42bccaac64b75e79cf5f8db33f7f334f611b1d00978e77e212f3dc6625f93dd0b5551a52fd73f39bd0a48f9cbf4e6fe792d419beb31d7d)
(br 158
(pk 5 12 0x5287d79fbaaff2f5bcf547650f3d19a58fad485c46506a7)
(br 137
(pk 0 0 0x0)
(br 102
(pk 7 22 0x6d0bd4a390b8ee4e3684c2ebfa31c88a36b3ff23d8f03516c8b6bc33cd38c6de6a53afed7d86439e24253909211966aebca0b09f58e7eecc135161bfe14134a50c36c174a4bd6f198dbc5fa84cc21f0c852afb42c4dcd59b19edabe1aa57997)
(pk 9 22 0x2ef79a0c7a85464c75dad58ae2b31d0544e42d3636323abb62c350f1fe3cbf3d99b1bc68c87aa41afac797f911fcd55fa3ed9d39c5290558c14663c3e226bedd6e6ab10f41e513562d321bf46b0785ef44e0a62d3d538d994f06653adf11e1ea932a3d549cb30a2f3fd941bf2b409446f7c5e5fa685428673f54f902fcdaa4553921b28d538283c770bea919fab341b4c75eb5f1e8f4849b7b34b7c2ea74e76d80fe63af78fa079be07d9bad06228d23d31d8a4de9898e4d8b88fd3ca07f9b5e77e9c31ace3c0fca2ff29cf5f08f437447e57e9f4a3e6424d0f4e42f0fb8bac1463423ab319d30cbd8299a0c7d2d9763c0ad22f4e5472a8df99ce8c1a860d3341baefceb0506ac43c43445fe428a45865084c5469e72a0ce7c4e747301e722e135ede4271577e53ea722fa701f8a4d4b8173ca25ee2fd186fc2f0565f247d9dd8cfee9743dfa831d59a886653d9fb29cdea3bdb7)))))
(br 161
(pk 0 0 0x0)
(br 210
(br 126
(pk 7 26 0xf8b138d57c88c3e2eed14454794667a9700fb3d9e8063f714a48f16bbec6c8b3dc2d7286bee7d19f7c6db6387c294a6e84746224f0e03bed7e5ba4e230ea385a668f32feaecf4af32858517bf2eb7aa16ca7aefa1adf8d7de9598d7e99fc146f)
(br 158
(pk 7 25 0x19a321fc8b9ee2be6fa563312cdcf738f315a738aaa587af9874221e58981bd343936ff1bc77679e80594f75bdfa93ddf0dccf337cb1c4efe04da11de1d9e97e6e2b537c2ea78319fc49b5ab35e4544e97b333437b41a13c3d1154dc9eb3678eba75987d2fcc54e622cf15e28f66a0cd64b171ee26759986b4de7d8f485)
(br 163
(pk 4 9 0x5298535ed5a96ba1ab511)
(br 192
(pk 7 20 0x36ddeff06ded66cd22c544bad6522832584f74f53dd9a458aa0e2b20de8c41291513d20487de45d5122dee5869ea0d1d653d228387188b8fd4ddccd63a7a4318baf0b525456873d5675a06a09daf119656ac49234779ea8ad77c8128413bbc975a1f332b4a7a3136995434f5213d198367a4964724b350b18aed66af)
(pk 9 31 0x790643f949a0e73774ba3af4021d7996635c882396118d00d18b946160bc18cc0532eeb3466a330352c6c448b3d4fe51be9d7b4539bd0cd55fa0df700d380a436e977c9763db1c66193a26e6bf42596228327009e87d08439ffbe7a01177e6cd32a694eef1e11ccb6990c32a742a93d953da5bdc9601e27b00e794e015794a8f0a85fd804cb2ea8321cc788f1cb8a5e537c86d3358652d080553e40d32f64d3485dc60c1a74363f9fe7f8d47bee7d288687c663aa7551c87bcd2fd8aaa6ea8c44033902543c43d5af5480555a28ad3a1aad4f37e4b2586c923b875cc68061ca754afcf315a121538d7f251c5686a47f4e75ed141a99aa3606a91afc08dbf547efb8cb6d9d7aa4f50356367d68aebe14888ea2c3d5c5af3e811b5f81ab452be4359c8bf6bc43c5ede40115a76f81cd3999feb4963fbd3dc2e312694ea5cd1102434f49c4cad539515db306596e3eda29ea4d3d2119197db8bf86c0ce8aa766c3708d9fafea527b3aebe0a6e8881bad029ba053740590c3f2d7e5d7f308c576425dad3272b6cc87330366f13)))))
(br 125
(pk 8 28 0xf6b755873fae8c3ff1aa056c0204a97be8fcf7ebcf4079dd1fbd79e9fc2e7bd3fd403f30d1ff7d6f5bc385bb92718613df92cdff53dd4af0cd239adbfe887f6c61ebf51b602d5e82d6e5b7a47a633788f0bc3a5afc7c3f51dc3cafca7d3ca14b7af34966a3e07bd7eb68a7961ad33595efd7f85c62b7aa4d2aa013d1bcc64f9481de1cfefd2734a3cf50c2dc7e6f803bb4621f5bdfaaa3783f5bdd9541a1f784f73eadeaabf7af38cd60fcf482c5c459e1e14f67d21319e9fcb4bf2d8ca3b9a5568d4e87213db706e9c2c5b87a8d9e7f27a581e5b6683)
(br 107
(pk 3 2 0x3fa1b31d)
(br 158
(pk 6 21 0xba58367f0d69bc96fec37987d46eb5bd8a271b67bca3fb58cde50b4a59e1e6303dbe59a1)
(br 206
(pk 2 2 0x2ec0971)
(br 217
(pk 7 25 0x1f30ecd622dbbb1eb591eb1fd5959e010f006d40da0b7ea5b0256aba132798a5823fa8dd74bb2ad1ba73c2b543a58b7a36c640f290ab3c5c77d97446b7976dcbafe430fb6394f2c4461b6aed664e0043c6206edd6f958b1008f63c6e4f5d3e8e88cd294a5fb6f966b72d84c2e7327adda374e598d678ead56f3d938dc6d57f694eb3678ea5888521)
(pk 9 26 0x3893804271a7a4d1b3bebf7f88c449cbabf5b446d6f357eea6bfd26d11bfc66011dcf4ef61a3f218ef938f81f27eb3280bdcb3cff74c30f83c96664ea7113d7b8ff46bb8738d996e618c58c141b14b8acf1d1398c21def7efd6a3d4a6dc3e416bf3f57a34315e9c7767279223f50ebdbf0e9381bcf0fe6c53aec8b0d479be6be8572cf20f47afcc93594f6eb61de1b29edc34b60a1f7a47ef318abb5ff7ea9bea3792ec9ca75b16c7c747b2db4a71f7f527a598c3474cc3d0f784d2961f1985dfa5f83c749e57feab5115389834ebdf8ccb6bb5a81eeb992b52db693d4e225fcb0f8eae8da4daebc87d622767a5afc452927fea622ee53c43b8b635d75d5a9e918b4c26b719b893c3a6d7a976601f63f559a727d416bb4b2dcfe373269c66b57111f64fcf0bdb19ce52578c6da426f)))))))))
(br 186
(br 58
(br 126
(br 158
(pk 8 23 0x44a8cee20ed7c9a1fff3d1995c83f33590737b3441cdfd61df880491b83d89e34952909eb06d999259f10f9beaa4d5c8ee2a015176e78a34a1a3dfb4b5e564d008ef6e5532971f49acf31f95d91b1afed3d3cb6df33c99a802661021f4bacc207cbe855be1bdfc445fd235957662397f4d100ac7c8ebfc7b4f47d57198ffdf3fc66dff19cd04a36b5b9ea7d6725cccfe6f9368b09c7a3437f1838ab577734916db66bd46cf35bdea728ea9867a77d8a9766b3cc335bde7a66011e9ae89e4b3bed89ccfe8f09bc9ad3e44bc62a22ecc55f5c3be6c67045f51e4f2677f4b36637695c331768daaa5c9b41f2fb)
(br 152
(pk 8 22 0xbf2ef8b149b1928b0ce31873e5983fb350f9f4dddd6cf2a2519f7bdc4b671b29f4feab673365bc09cd3e13b70dff1bd04ce6be5465b2cd50db6c2e78d09c67d2afb2ad6246a25b36afc8566a7ab77777c88433cf3359c6f7baf9beb321f1847b6dda176bc292cde9e6dc75fc86a0eb79e996dcfb671d74d9a59ab30a42e6b7338cfa3fbdc0852dc13cacd731cecd62caf099a9b07c5cdf6287af7bd9a8e7a7fd85567acde134a7cdae61b6e16ce32428b)
(pk 9 30 0x9ba52127b9d24fcf4852c711c26fddcb15e4d7ddb17f49860fc17db351f8c59e3aa9973d619aad7bf33ded724e1e987ecee0104242b9fb02d15f98d759e3ef6b35e46934891efbe618e8286b15353d75c66ad5f0fbaf9ecd7a2b1b06cb92b19baedf8cc6b735f18d85336c65d2e852279275ba8c273bf9bed13f839da6bda9ace220b88d18cbaecc63433ae8e59c6327736a6323ac0be9db5ba8cf5747bec8666fa481d814bad7109db6b64add6eda244d2ced63adf06fbcfb053d192564c771a8c33ed2684fdbf19e6cd495dd1196cc6fe19536839e736ba0a1f009ef8c460538cfbb6cf381bf6d0e8827b9a53eca83adc666f853eca2fe3ada5c91d1f8b32cdf4a994f4611aa59f845991690890a8b2bae7f78489b2cc6baeb39fd9a54f57c22c66a6bbe36d099721fa3f2971413238502e79249a1a9f8dedc474b6a24256775f37cca66b732c1db4f62623934927b058fc9c05f54dfb52d91ed36cf5dbb6b351d95de8b)))
(br 110
(pk 9 28 0x28c2e83805c412a5b68be9c6d5186bde2f35ea3b2b45129388ace9719a7d470e59444559eab1efd50d567759a9be9459b2c4cd473d17598b3335551def114574e1d5985f181509ecf621979450bf3c450a2f0b9f5fab37c695814699489ee9d06057a4d248079c6d838d766c084675fc97825f9b5db59a08288b1834c182afc5efa2a6b51d9474ae59bfb7cef3985de3135553e8bfa7ddc86836eed66b9e9f4242935359d19ed9f2e0be11b693c6741757105477d59cd784a2934a8c34c6a7778e647ef0f6a9efe63ab327e3d46a71990d60e362c760658845ebf0d59c0d504b1d72778e99fbd4fe44acd488f19eb57cf74fb63a9d95728fd092c74151111d19a5b3428b90d0697828e9afbe963b2a5acd57e6bcebd4e14a8cff07ad3da0894d6cda0e0af3bc2bf58a959b5c89482d614b6603a12c68e39f8dea4f8a4b3333bd2ee80a35ecb6eb17afc3e96cd0357377dda02fec5e9f5141d392310f69de96ef9da6623a9ace6f)
(br 102
(br 129
(pk 6 27 0x1f5e4743eff52ae5470532e3058dbb66113bc227d159cae3e99a8c63705476e0cd8d723a22612da8f68669c42e26f2b414767c2bc11df621ba737b4bb3dc56735bb6a3e7)
(br 195
(pk 7 19 0xaa14c617abecf6da4bd6c12b5de27349e85eaac547112e44c661f13da44e5e7849f1e35f104f1ebf5527bfd0cf2aaad5f84da7ffb9aa7c44150804b12141136a57b27278de234e0b5363306dcab5ce55e2015dcf09c85e4442e21b5b88eba8e2f6b21dfa9e88ff135f9ee09d)
(br 217
(pk 8 30 0x59d7e6f88122d1e4245a1f04d126a666edac9af7ea195116db8fbda4f8c835cd78fb6719a3d47513d67220ce46697538c96fdbbbb907416eeeda0d36f8c0d704edf1b29c43e4266b378f2b6630071188a97368689cf5768eafc88446bb7ba0bf27137921a9144804c6e5f9c45882266b3d51ecaa393bc90ae904858c869f11402290ab53b2a0e05646f73d1813f3bfc66378893e9d462d37cb3c108b3eba6300b0904681b3ab44d466bc942d89d9ec6015cafd746f0d76227d100fb33dec02975f89dcf5a569dd1b)
(pk 9 25 0xbdac276d7b3ca9cb44aa32c49b6e11693dcbb047a74b72893c43942ef5e77b1ae9700f905c8397d9cf605a2378b429346cc93e9cb7ed0279eca32f0b99acb3d945acaff9ded2e23bac0d46f67a0e41c29169cbb7c61ee860a4f2c4037ea70b4c8de739f3318d76bcab1bc8939250bf22ed758de2d0fb5a9c2f4f28ace4ecacf272168c6b67dd1eec4a359c14bed509d92420aba0183df2dc2afc908bb9ad3926cf70a427f8166c8429173cc13c8defbdf5d51c451e330d71f58111226b4358981547113469c79274209c109fac379143226bc179f6a759681514f8defa1e57e8927e739d0494b22310ce6b4e77b56a9c88abed4ead778db2ee21079a816cf6ee73d3d91591fe4ebaeb427357b717fae4c359eb4221379379ec167de197ea536ab58c7b8ca887d8d9bee72b5ce4d3c3f24ff135e6359c44b43794e26a9e26176369c9e90ccff5))))
(br 86
(pk 9 31 0x1365459cb622542a855de13f9ee08c96f9f0ccb55a61adea3baeeb348caba0bdfea3dd0c2a14f744f4ff10ce7b2b776c6d85c9cff7a51a57b3d9516a0e53fc8a16e897fceb16b1fad6a78f7ceb7cd1ce5a36e5cf090f3c1c9953f046bad09b7dd4c4fc120e79b66a6fe0dbf13e8c1a4364cac55967a7c64f7ce0a429713f3e96f7c1efbbf52ab53e2d2b45ba2d9c6b2ce6a8c57827f59c44977a35e8a119f1fdced34fa797d52b4343e37cb5da16e696d7e16dbbc8cf570f8bfd8d6cb44e743e2128856f8a634b8db17afc3e7455f6bf0b5ee4da3c770f85fd6cd829a562a2a3bc9e92e13f38b5627bb8a88ae552b349f4e0d2eb87d6566a54bc34f49350733c4dc517b8a8db8e8674e47a119ba0cb88eb3cae67b1875067eb4140a57b70fa9c49eb38ad84688d7746993a5c97ad3d2b9acf498c45515d15e729c2aae81c391141f9f26cc3057ea327a4f5551358efb05c85442b3ed3358695c3af4f34aef909769a62af613f82e33e433d3596906dd754707b319f553ef67a59b59f466a737d5af26f)
(br 190
(pk 0 0 0x0)
(br 78
(br 121
(pk 7 21 0xe63fec6dbb4542f7b2bbdfce3acb6ccb64bf32357f829a43fec78d09fc9cc3389517866fcf68af9c336fa89159ec1db4737f3781fa8a8e8f26395c57c5b7398af065159a42eb208effaa946f5984e1442d2a3e473969a810a5594517a95ed44838f3d4f)
(br 161
(pk 8 26 0x4e1dfd9ec9e6fa8ef2b14f8feaaf62056f3dcdf67a7ca93ed39a71d1b39ac444ffe222a3cd3ef33d055dccd2aa3fa4ab502a3916c0bfdef7933762958452266d36192ae4e2534dfc1f49691c893fbafc1b38172ac55ebc45349efccfe4fc7909986696f32ad5ad35fa948f3334ac53ed1b7af432e45b44e62c79fb4fadec50fa8e3321479a4ae6fa8b9de91e0abe78fe6ff4ac86c81f9d)
(br 135
(pk 4 11 0x47057e0fd54d27f5926c453e1f)
(br 108
(pk 4 6 0x335068f02f3a17b15)
(br 202
(pk 8 26 0x2e5c5d673f619635293442da0b79abbb56f08f7e116471a7f0fd227ab454c65b7139fb08fa6226fd8da8a7d7e91ec8ebf5167ec6d3e408daad4193dcdecffce66d04c6f6bf10afd7e952934da9f6985a8973881518ac9766da432a282b06dce62d3788504f734bd7ae401d45471024f2bbd040fb0508e4e5b398f9357ea5369ccde2db4931dce44ade3c18ae52ee2b796ab5edfe37a7f3c0b7d829453dd4484408b9e8c6d34f34c9ccd953fa3c17694fd5)
(pk 8 29 0xda27e22ce17156b3833dd5aa3ab8ab335f9c4f639784b1ebe630d92737f5bc57589eef5e7f1b7556fc5fe1f3fa94893bd2ea39c56e9726a8e4e632dafd5a64adf9f04aa6f2a8509b25ecc1fb17846614b4cfe6fc17a05eaa780ff30ba5d666f8ccaa0a64badb59ead839a11fcb8b3adf1b4cfe2d25d472db8afc2fdacd2cd1219239f219b7cb17957109779abf6f04c865a4ad7be7514f82a25ff52776a0969b43bad9ce2a156e0f86f107cc8e7620b9a7355b906a577e731936d44b9348289d9b5a151160cff69bde36d04772d82855b46673ad5128b4a0d3e9e7396c7728b68abad3fbcb3d8c2d0513b3dc694139927bbc5b053799eb9007194b9064e4d81c9388a7d459e2e26ea99fcc632fd22e4caacc29f28ad022d4f23dde37d9a1))))))
(br 91
(pk 6 13 0x1eef7cd91669f8544f7d184672113a35dd1162bdd337a623fa994ab35dfc3a11f3064195ecc34dd3dd4454aee6016534f5332bfbca1)
(br 92
(pk 7 23 0x5118502e6db4475b90c32c6014231f151866959a10d579a27b8576fbb56e61820df1859a242ada978276f8d444096645e4fe6973fb0331ffb66ad7269fde335f4ba8b9fae7b0089c74b77e19599bc5759c6db34aad6cf79348de422bb3697d5ebde1e63a432f0d03ec3576b5edd9aa222691be5eef)
(pk 9 30 0x5b358a9ef1095b05c5675b58bb428122d9f88b7af0f320a8acdae8eaa8d7bcbae00e229bed4d159fccdffa0d6715691771ad068c023b5d70fd2aee8f635d46a7aa6bdd7d6e3ff366c66cc87d26516e236bfc1002fe2a7361b3c7775b8810a5e3358c3cdb899b7bbc2a263f2157ce0c973b94229a51ea2cdce4571e5665bbdc17ba5fde2a17d9c13705a9f351520477e0accd3da35a0d1bc259d15d37dde3f9167ba721177150539091f335fbe6b9ed6c43456221831ef4208d0f34be51d3c2ae6308c5eb33a5d7cb6422ef5a3fd9ca7f2177cd8db745698d0ce423f9c7e42ed5d13bbce67bf326c45102971958a8909d7cac6dd7fde215b5f8d4d945efeb12ee637939c18873ce77855ccb671d66c6bba219cbe92c47bd54e5063dca8e89fd984e452ea0e3c119126b56b6aff9bc9e5fc0afb6d0c711c656c4d9fcf75bcf5e52e2acf1d59b9bb7ae778471fc1220ef93f39166fbb54a37b88295b669c8bd098d6ecd515543)))))))))
(br 66
(br 226
(br 220
(pk 6 19 0x104885c84a5c4e490d2fd77b4e356b6a59f42625dea612687d7e1a016513526b8157736b1216d59e7e3389aa19f7c8fe0a4f56bd1dab167a5913e994d7d7c4724b14268b340c7e23)
(br 46
(pk 8 25 0x2e44661bf36b9c9a1a9f57c30fbac774ac644ebaa5146da364327e7313eb5e4271a56afc929490e85613d987da621834ee1413f3cb89ffe2b79f3c74e757008270536d6afce3761f69d29c4bfa26f3532cd97c9becdb4d9e7a011bfad2d750817bf11bbebb4b75f7c33ea3f37d2eed5d146d80eebf67b3584442872928a73cd804976a6f44357f846caa2a73f337f4c6b5f9f5cd5b9e7310c683f5cab7e18e9eccde9804f55d2ce766dd0fef273e9f3678de1571eaea3589be3aa2ba9767089f5671539bf9cfa611eb27baf9be3bfc8eae9293e916eb57d1b2f014577338cf47575fa9673550236c314fc396d11ca15d6ae496fd3797ac4c2cbd7)
(br 34
(pk 8 28 0x2e88844a3ed10d57245fa3374bb8a73a1206c17d08d9ceb2e97cb974f87dae759afd4e690fb462e95f5f6056bdb4693587bfd6b6811913abb91733347c2708b2d530cf4924d8c3d02b37e8079cd4e57d482a37d068048dfcd4dcf1584e232c42fd26cd7ace6b653fb7c2f5d137e86afc15cf5dcd79a4f5676fd24f0b90823b8a129488dac976fa8c6fbe8377f91bf8895f9d419ce1a83663da126facc46a75fe839583b2e649706db5d55f8e91ad0ff5ae68326b29843e1aeb20fd8054acd4b7141cf0b13ea0f36caf6b3a8cdfad2aab6fc025d7aa710cb23f13a20d02fe6788f15182d51ff987ce77e46ebe573d4263bfb4df59c02966f)
(pk 8 27 0x1ef53f3b88aace2f2fcde7c31ac6d4ebfa15aedf0c858a9ae4357f1770bece51ce44fc37f5d2e44984349a4d4675fea628cbd091ffbeebe53ac7b41f30dd220887da735d7e33b3cd6478b8ae84497f3dd99db24dd0d65f273b285ebb225769aaafd0c711191820bcde97248eacd4aba82321bc2efb8c945678eaeacc6734a5d97df5804538937e8243a35d08fe8d297be72f1388f2c51bb489fd4ef2d3734790d4ba455af275dfc23cca15c7cd73de416eb89d5a7f228f08c1b98a04a32ec12ebf9d7d33f4693ce747d994e57833af9a7e4d70ca7306ec02190a044ead69a0b2856dfca17a19cc024d70bd7f74f5769159cb31fe6bf913f3ae5fa617a190d6b7e1b6e35))))
(br 86
(pk 0 0 0x0)
(br 161
(pk 8 26 0x7d3d38cf7925ffcc022238c44873c669bd5b7259c44f7963b5fe9474ae2a8ef6709e5273cd0aa791ee35108ef4719fff4023a51cbf666d88a379412948ee2a57bddb458abca13eca7712276d8c7b22cdf9a38c7efb9a4859aff5ae37cacf3447724a5c1a13f166d6837fbed13d46c6adf08e987b15cdf42b18b9a576e13d69243e2bb9aaa589fa2c3e227d768d218f402374ad2e49219bfd656b898d091fd7cfc973aef0e831fe82f293bf3f4e41d6d45aceb919a9fd0588e89ba21afb3def222ed2198dd6ef4ac974b827d3b5c254e41082c72fde22a3459be56b492e894f74ef86a236ba8fd62ed4af9c2af9bc9be3aba497f00b1ecdb70e4452b73bc2a26b1bcaafe8269d3d1b)
(pk 9 39 0x9ddb06ad8050a23664b69638c79d627a916739966ae52b19a0a4248b4acdf6d30d9fd6a519a9244747eed289ee95a3f52b35db4b22edd12b3a8d75c5042ccc2b16788e49792ba3f76b35121ae22296ba014230c163268dea708c347484834759e0a5b737e85286a3238a1f2b354bb373f59d4671a71f60846a5771a13f130d2d2b359c68ddecf1df459a97c6a27b3d2e424158ca25b319097f33465b442320aebeb34b0ba1af38ef413fb7eb43de29e3fc9a42908d18f7ca6b4b047985283358a04e91efb7798297c6a6bc830d49623390c6b6e9cd19639e1b88e9ebee61aec670a4d7f694edf3b6ebbcf7bc8e9867a6bcf75d4162ecd9f40f52cd6e6e6aff82b5c924d5de6929eb7de220deb777a0cd7a99be04f30c76de088a7aa2c6d764d506ef111bcd2fa53d9ca3174baea2c378885c3e6315249f48bed80750930c17fdc9e9f59b190530cd7d6b8de17b7d33f9b5cfec1e5b4749dfce311cb1c1a8484f44e7515c8c9be426b415671b414924244747e7be9bb52c320a7bdba8d75edc2473171ea848b38c6f6038850d540d739f9ea63a195739ece960de5ddf5d7cdf769e6dd4641775d7bf))))
(br 190
(pk 8 29 0xf6b4d2cac8da9ddf2bcd751a9c5e6182a94b3df837b50d43eeb3b58cc6aa309b1aedf21b1b9637c522ce37f091db2fb65b164bc5a1537a8cafced2d962a7a9acef22a6146be36dc9a7b759aface2f3b5e45d6e6f25a8c86ad26bc1a8df714134bbeed7bcb38d70a414f920852f39416b2ab8eaa9a485db3e4d1bf4505b644759a0907b464b6a75f8ebf94e131ffb48874afc153e427d2277476bf934657e630f)
(br 202
(br 102
(pk 8 30 0xad9c9a45d291f48df095384737fbe58e4206a0be7e4584d8d8425b7b098cd134ff848e630be8d7f645dccd637a9813ad7a0729ab5eb318dc159b3946e309a8340ab677815246815bc07713d953710e62366afb0c4176741338b48e9f1537b67a946e2d5c801c7335c59e7f475a0e58c86aa37e4cfc6fb8c525951829a595cc45794160286bfd9ebf7959c8e2d31d695b4eeffbddaba4d08e07f7e415b294c89a9fa8c469c9d277b23646b972238fdd63bbddb80159ac49ea734d1b29ee94946f50a5d7c8438d7eb34d53e18e00e32735a7f2b38394d7bd745bc6c86a7e89e07b716daf83281fc9e6b5daa35d7bc07218860b6d)
(pk 9 30 0x21257cd2b1971423eb1ae47d4d4b9af05ecef8654c0b6f23852f78c3316c8c8eeff1ab94b86e01cab1026bdef3eec67a841a475a595b1fd8dfb08cf6fc16b8acef767287d5991b34b1d8d74bb1b59c2915de45dc638dce9c020b8ab9cbafa5279fd2122cd79fadf3f9ad942305f51b881f22f359638eb2b8d3e7923f3e9972d035f52ef3df081635cebd7e0aebe236535a7cfefbfbd8d935db04233d3bf5566016529dbe13769bc82ed1bd06577bd2e25f98d7dda5a7bf535f8ce83411f701c5d665fd38fadf792d9ac02cb463f5f4856775f0d3cdef55359af59f53650af900b68b38bac965348fe8cfd6d35a7c9ca104c9a6d15dbef50a4b91dd9e37bda9ced2736fbc77cd7c266b2102a6a0e6dda7eb6964ae6b7a09b7cbc6be42a33696f1486cab333ff201b7028bc7741633b1b3d4153bcdd))
(br 214
(pk 8 24 0x73a345abbda88e869677a5e66e9d06fa9c88852f20135eca28d6722c444eeb90d62cb9fbde1f192da9e58fa1f4b6eb23bbe9776e7e9c852a576cc28476868a9adbacb1d662326aed87fde9f4b88a8c1f049611c7e2f0f868f77bfb484024e48a5f1a817b3d533dc859461b0db8a99926a1f1f7b622f25bc7e494bb18f21e03d164e116fb5aa3635b21b93cd2a71557741985e128a7bacb28de014e4ab1f4b7fd26a3783d2eca6bd65390a516df0bc79cfdecdf3cc10d1d7dd4f5aed3183d3e9c9f546e3)
(pk 8 30 0x1ecb43f35dda33869090c027af566ddf4b9be32b200ffd96869a5959b09ec87a9ddf37dda3215390b49af053966c867095959cf53cd3cb11146792d5bd65673d65979652c4c21f2f675e0a9db6da99be7acda89644eb4ff166f65a833d4d54a36c773dfc244d62b3f7becf2a6c6c467b610351a9fbed2681fdb4ba5be8e325807c9e44cfa8332b7ddf76df8fe1ebe99a3ec50c71f48acdef75f4b9ea4172f3f33fad19a9beda38d2eeab5c59aa22f4fbf6c804effb35e2bc1345719725c971a2df792e44cf233fdefe127b612683fe8bc5059af26fb4271befaebec6cd6b39eab21e07f6c2abfcb5f68ccd1f20b7176bb6232c1be5a35d6230a246d46b37e3d47f5185d5dc34f56707a8be80595d7c45b4f7dd2583cde8b))))))
(br 194
(br 58
(br 121
(pk 8 27 0xca65273de72baaae487199ee7795ebb41b539de909832f32bacc9f9c668775cf49ee65412b9504827e7b71f55413f3aab285838054a05378eb0552ad4408de5793d8a82b37d55139e92d0a8286c653ddfd05461f6a045473d5223362a0cf5ef7881138ad9994ef41f21f466e77bbcaa594455c7d1f6a8993c330988f84837317f60ca1454950b5f9eebb3de741dfcae0fcebd4754faf787d67438cd06419e83766e3081518360a331113c2ef5e7188b2a857edd77fcb09b109539ecdebdf4a29ee73c78fa42b7c18b6ae7a4f76e13cb0aabc9666151990f1e2639ae58a574b0bfb7b7466c4e47a7bd7ac44f6932b5ebb2c84ff138045ac54fc45ef548d2fa7b9c67a7f1541d1)
(br 158
(pk 7 18 0x3ac14af7d5bbb7daec836f3dff8b7823e27318eb7b52c15bde13fa8e1f7a4f633b52a52b34a0c3e7f19a10362e215996eab0789c68a0e33cafc5d60af64f1538d5348865854cc8975f9cb31526d06ff7334a94f4bad449eaa315bc141b43)
(br 182
(pk 8 20 0x5f877d0938c427abfaaec57d9cf4430bcb77d2dda5b0c7c61f5495c9cf53f04829e7ea74bf1f4662709d2d8664c11ead9faf151389d02f672beced8437545c49caf7384e9a1a7a4f3490c42760cbf3783aaa51437e1f151efb0a138edb2609eb9cf6af1bc14867b3aaaa26d9044eed3d9892d0a8a0ee2bb10f38af1a76c2975c5edcfd6f5e0bb484401de8df6601)
(br 152
(pk 5 18 0x75f4de5720128e2e0077b8cca2fe7bb541c9e83733bd3e7a4bfe2b3)
(br 129
(pk 7 25 0x40fb0d05c3484f675cce6b7ef9065619ddbae1d6f1eea38502bd27b3139804a1e0db90cf905edc56aed9fd6f6321e8827e85df75c624b8f2731bdf380481fe71ab93bd6a4f758c5545c155e02957326fd85c8d6090c9f8af9593e409a4f6f739e813589e179641a3856ec01c4075ca890b9c367b6988936693dc40ae4d6a2203803b9c2e57bd)
(br 217
(pk 7 22 0x632d8eac4660bdd4b76caf278043be320dabffd9cc27175bbfd764f06ce658998fcd76b342b2075b198047d7873fd84e170d27aec1bb7c38730dada1c2ea393f21bd22be886bfee0e858753e146786abdec2a664375cb66305e70343eed18aaadc095af388eb93bcf490dfea5318af0da1)
(br 168
(pk 7 25 0x10e7ff5d1e54e315f948966d0ee67a3feaa7ac8e8ff07ec2e1567bd3d64d29f3df6048409d0ff04a8fe17835282e3a4f8720f682683735b7d1e9a36fd59ea52dd54ac7506b269101d9b114290f473b53f2180995bf05a25fc2c0a514195e1d089e2bce01)
(br 206
(pk 5 19 0x1ce9f8baa82abcfe310256ab71d7341d64f498c027790782a5)
(br 174
(pk 7 21 0x9c271709c27135877f673df6c865da109d7e5b446cbf4d3d90da89ff6d57f53d3ae2249cb6bb3d2a53ecadf0e5ffb4788700e5b75f3c1728f648409652a09e59145f8fa4fc6954b35b29eab8c3aaaf086886f115e1a313d8325ad43e04b182bdf0a01)
(br 163
(pk 4 9 0xaaf71d3490b3d65453e83)
(br 190
(pk 4 6 0xc376cc64fc86b79d7b7)
(pk 9 30 0xe204cc3312a5fab88ccfd7aeb52e56cf0cfd506c383ec9f80420dd76c779024c907ebfb977fd93f5ab2366be340df6ba7793fb5c1df61899b880b51c7c2ffddc87dc4ef27f44a9421063bfb68d81242e278772c8d9afafc3fd6bb21883f6c62943f0fa3c2e41b4aa4093bd559e9a20e0cf8837552222efea02ca86ae4ba749e432eff90386ad4af712353bc2664b14830eaa7f54e6dcb9eb8057620c5d2ecfb0959e135c9dbb793cd21f5488bad767a9f0090dfc3bc7577dadd649677eea110dcaecbaaf4fad9cd6eb79ff72bb9583c3b24eba578273f936ca8d74556fdf41aed6f0bd115e5d02d2b7fa552ff2242a5bf646a35bdbd2e9f480b3a52b4b820115f777e595bac486b90075bc64bbf8a3abf638703c381d6e649af8e805130e2fec05925fe315bcf76a6fa952b2d96e3d188b61aeb96da076db4254abbf69592d5e226be554d04cd2f5e78d5ebb3d55a20bbf975c601bf09a8fd770fc41ea124d438ea8ecd89d48b128e7a8f4be6b795eec106a0cf90e77fd9be959fd3ea202ce354b18f6efafe1c8727eb04e7b0e5787bdd82b29f51549bf067b3e803bfddf21258e49016718c56f51c2757bae5b3bf05526fbbc3efb2698e0f67))))))))))))
(br 226
(pk 9 30 0xf24fddb30c3e27f76bf273ee9c351e015bd6ae2a30ff3a5023fa687ba713b6963bb437ae0be988b9608bd8ba8d2cbbf21f54baf0e7b25bae22f70e1a6fb4d1e7aed7913013b6dd8fe379c27872690f7ea53ac0952e287da684719e8e9d7ef75f6a66f8360c719efccd4ea4ae5be58ba2f6704fce265deb9755e218f7951b4df47d3cb6a56a2baed9344e8fc1e8f8b905a8efc4e964bbb0eed37c2708b4fc89e716a6d2709e1c87967afad30fa13ddaeebe7e1d3df5ddb268f55e13c1602dda4fc3c552ede69dd77b3de751528e8f43c36f388dd6b7a960b2684e352d4614310fb05bfd06cf13b983f76c424c5392c7f61393f232edbc5c93f5c16085787a1cf5e83ccf57ec551678dc9e8320a2df5293481ebff7bc88b1343a9c317afca2b9e87afafd798b904e8cf47becbf64b4d21d3f0086c0f0620f75a563ba9d4a413b42b3af8aaa53f6ad5fe222779f6b7b8a72ba4fdde07fbf42ca4e0da5804ef52a1d0c0d0d80b03c034462230f90d3927e6f)
(br 174
(pk 7 26 0x7bdfde158a8bdaec1b4a46f4e4f41b3da66b43d486acd75cc68dbf5aa08bf8442a3c9e1acf41a5271d3029eea2b12788a2a94bf5066fe6d6f5221ea56f665df30afbbba09cc58c5786d087be8577e6559eec5c0bdfbd20b9601)
(br 70
(pk 7 27 0x172a71ac3cd2ca130080f18f286c0222ab443f878075313823461cb32ce0a1d0b2c7e203fdb8bbc59fb5ce996daecb995a3d4e23ed50ad06428727eeb107db1b1ae06f236d4d8d82a736e04e0b29fdbe0b627ede15102acf4cda77a9d0e83b381b07f9)
(br 125
(pk 7 21 0x694387aed6bb367a7d1162e0786def0366f1165632defdfeb53cafcfbece33e94184e430e47aeabc0da6966f4022af7c897f2c87e39f84c0786e9ca332e988bc8518a0c43c6e15804775da56967a7eb7cf36ed31bc6f856d)
(br 152
(pk 5 24 0x5cb7c021aef2687d764327e173e9c252cf5e1b01214af5f9ed16959fc2622426d)
(br 86
(pk 0 0 0x0)
(br 181
(pk 5 17 0xf315a3fd83f4c1ccbb72198ddb0d00bfc058ee7957ad77bc450b)
(br 163
(pk 4 10 0xfd322ce341acc6d96103cc7a2eb511)
(br 216
(pk 6 24 0x630367b9dc095530cd7aed127a06cef2db5c972e95dbb7043e86e9c06d074d74d79c6e1275ca72db5dbbddb7d230ed4e6b7e7335a5305855fc44ff8a37d3385fd9095e6d11)
(pk 9 36 0x790b88488b873c994bf1afb9f23bc7cc318aec6d237ebde479120a123258d2d6e89cfc9d4e2db0d8eaa9929596d87d47bb0dbe6beebaec4a4c35b88a6fbe92cead4226e4c3aa09b737fc7e7a61aed1214b1bf7bbc3a9a87524e90f70bbca63f8776cbb1891908dbdf75e439dbc16354ba72a836fe0101b439d7a7779ebb67f3ec787402009f5a9acf6e71b2aeddb5a9ce1d751ee121f7aefdbf16c464476c626bf04923ab70fb988d91b439d24d56ba3db40ae9acc363d8ad74448f05436dd9e1f28af5e06c84e5d35d804f43d8ffde3fb68afae9164d4fd3dc29369fcf5f4d2871b44645121e1a79f9ac7562013d3f9b43d0e834a4d296ba69adc3ab77bc3e9d7d30de7e06c8c22b0d6abf3fae8fae6da8976c77c3a3e081ba77911cd86f8f4772bcc35a92e2b35b298d543ebb4582c72dc7e890f96e31cc36c75de7e226e875352ce92456d7c58f0e47ee98203705763c166fa1b82baca8315a721c8ca3bf08dd77f7914522ed97445b5f496ef7ce40579e986c75551e2d96d8c51e1e272ec1b4a4638a69fbd7e871176d760b1a606e0b00a8def114b44a9d8d5e134d46f78052db5391708adf444e953963a2cdf33fb)))))))))))
(pk 0 0 0x0))))))))
(br 190
(br 116
(br 194
(pk 9 32 0x1d7cd3ffd80ccda72686d6a54ce900d77da0d9c36c75fb9a8e619df73ba86a7f66f5c756f8710e060a57ed81b23249edda133dd51d733dcb678dc0277ceef0aedb9d7340cb5d9c8d8e141f8a992ff615bd78eeb5119fddb8390fc411d5e3bbfde17b53aab98afbb683b8968c4836bf1d552b8af52cf249861feb9ee7cb52d41de111bb6e24dcd9ed7e9319f8bdabb6c70f986635ae02cc576934281b57a1654d6ae2ed83497ec2bf892bc3a269f873be0d80383f016b5d7661a4d4e326fc55e69db0ed8e06cdb42d756ae36e1be160e7b490efc5117fb9924065be638afad50776cf7c4b45289aebfad8c5cd5f8a98d62b5712e857d9a0609bfc3b638072b0ed0387ed81b4249f6be54c76c0dd6425c5d206c8cc523823cf96924779923135acdcc55265bb70090d96b3e14bf83a7e7094d058ce0f)
(br 168
(pk 0 0 0x0)
(br 218
(pk 6 33 0x97ad1d6db03518dbecf1d546d1463b75292fdf3faead456b8adca6ba5b6b952ad5530f85bd64ba496fda16f6c3a1e56ae56a1aa57587c2a0b38ad95a4d43f7e76a92bcda3393507)
(br 50
(pk 9 33 0xdc56d500acf3c9e3aed82b3e514bc27cfe367949acc77129c96e49a796f0eb389e2d6337cad371d9621e7dd719cef78c4777c4654c9aa0b1ba0e97eb3b5c56c83df9942be7cb93e5572ff13eb4df0ada92f064bf588d7e370327cb60331b346e4f3863e19b6b9f0f2dd2c284db2aa85cd6c48af3ed4c3b6626387ef3bd462ba0fc96fcd671d4b30f5ff515cc77c725eb39967cf20d46339b2cface557c7240f0eb95dcac5147acadaf09f6f8d81cdbf846b2deb5be35ab90fe31533b2c0efabe8a275a87418e8eacaa30f59afcca8cd62baeb97fbeef26ee74953b70f34538659f68eb9a8c88621bcb1f1899f7f924d8fdaeb847973aea98aa0b0f8891fb0e89dba0c854629bbe24e25cde44afd951899267cf8938d9d20c7dcb0524c8ebf25cb9058d11a9444157b27f99086afc140e50811128afb9eb5b638291d4a790acfb362bb5b3566ef9f4e8a9ca1d8dd687ee8ede786aeb1b4d0752b256e93bf5a0f1311c14fd2d7bc9ae6a311857d47770fbf9c276a9)
(pk 9 36 0x3c849ea6784e4fdae4ef019c303c89db0b1450ac243e59e9870edc89235d075180e585e9666a77c5451b225fe22d14e192fca6a16ec25df3d9b65751dff0e4249a88e0af7a0fdb33d0eed8287d243a49a89aab98ea6fbde424e18b7a67a8f61ecd5551d3951bde3a9c31791f6d8920983fbe83b1b053a5ef2591d4a1f386237415ccd4132f51bde70f6d9dea985e77d9fdaeda1cba0654da6f21f26a97893f8f7b6cc250b2df10b32a1ca1dff6e74bde4d5db38683b990e54ecd4b4f21d96625d27ff1828bdf876241e78dd27a953712126fa0e15d664f76aabc89b124776e5c51d5cbf184cf8ff23fb719622f78473a444c378d471dc49072a65143af1984a253938674dd04dfe83bdec4a1edc23a291e70cbaafb6c5775d558973113878d9feb45bdd07919745e5deda69c2533b377548ce0162a42bace655eee9265e578ea70c0db2b2ea3a7d95ef577e8e876c355dd158ee54f5ef79759863b2e1e0fb19ef7f076a4775288d6f47bf5ccf5890a81952afd36d)))))
(br 146
(br 176
(br 70
(pk 6 21 0x15e033f806f66baaed07b341e3b83f7953ac6ed720d037586e6544c33186e9a01c991eaaf4633a04dceaf657f98d077e31206018d3d5db2a7dcea3abdd)
(pk 9 32 0x4efc9e5ab1206aeff4f93dcfd9ef4515e2b27c83516ea24bf815aaf81e2c9a7b2b93d6a3462e0c9e2a1ab97fafc8794f45d033a975890f0c15bc765fa377fb9c3656221bbee43278eb9f91eeea4dcc6e83117fbac757e5f32a3cf69eb7b9c75261b899eefcc9ed6b8d82fed4add2db98161ea2ffb4d40d0aeca27ecaa7d26ff5d445e475db3d758c8796a572acf85ddd925a957f8ea2273a6a26af58dd770932b157e95c7707856e96d863d81a8e19d64d2c2b3bff7bf628ca4cbf61abb96d05bae3163554019777025d7f6ca42a74a5271e177ddab28afa8e749255dc6eef41839f2eb0acf851d55e40cc917cb69fb54f32ff93ef4455e175ecec3444e9372686e867a3d86536b524bfdd6b78ef6405a79df5d2f826b652b24a78187f5c9bdf83c66aa86fb5c976fcc349953db01c1f86bc8883dd73ac617c6e94a0c9e7783dd6933d0befb835f71327a4d76e716f2a7fd8c6e919b1327a0dd63a77a7cf6c90cf645ac79cd8ce691573a7cd615f6728889ffe2bc3d2efd49d1))
(br 169
(pk 6 22 0x7687bcac834a8dd295add07ff479bafd749e9df6b0a87b29fa9acb6a54ac8636eca169aeb00d3c5e3df6053b1d6ac47)
(br 152
(pk 9 31 0x15099ce1ce262395f64d3d39d3cb61aeb419df64290dfc98b2afb49bb603a9036c88c45518508fda13cefde2bb689e739ed54a9b5ef11c6e697f0a5072a67aa8de4ea3fc8ce7f7bc994c49a5b7587fe2cc37586a8de4afce060a7788fbea15e610f9a7dc5671bbf4555473f3ec07c729e09857e8a9957141d9036c82f6873233259aff59fc8ddd61ae7b1559c29933cb69e77d712418aa8e1734a4c457e9d79090a4aea3135c8fc9b5da59f79ea59479acf5fe267bf6d967988e77b1257c44030f97c39fb3d9199b1eed8cdd924b8953b2cf69891a7a21fbcb207c467623854a40595f2965341bbea22a917c57c3cc5b37dbfc3e6d050ba8e428330a959f9ea8d1eca7a8060a8f432b91e6fe24fd2fbca89fa6d5537230ec4c152309aa43dd7a6075d30ea1eeb0334ccee9)
(pk 8 31 0x1750252b196a87dfa18f976cc4bcbde3591ba64fb06bae64bad5e0a8cfb49aa6b7976b67b76c8ccaedbad3e434908cf6693a5df2e46246549e5488f907fd783ef64fde4e95c8d13cc89ec32e86bb7063b9f0fac0c358bed583cc9f63af4f617d56c72d93d6f41924c33be0624f6c5709bfcc9dbe62a632ed93e7256143e05c07325abefd4b8126b75d8a35985d7126d4771b662caf07ce0582dcd4a77bfdc46e3a07fae36e90ce70180b219deff278dd7eb62fdb1f29acaf213d427a2872e7753e77bfc35fa372bb5611a78e806e93090d67c84ac0c35c58afd278e95c1ed595eda640fdd76c46762f8bd3447))))
(br 114
(br 168
(pk 9 34 0xf4a3954a969305ab2f2634267e56a62c9695f23dfc13a537ca523024da97c5ce368b52cfe6442528d65a2a4f9af8a52d18740b7f6e5d826f7d84d485abdf9fd2b16945ad20c0ddf00ce25a693f689fb3e479dc23e2d4af6e76fa946261d7d8e4d7aa3fa798c6e3bdf35f514adc5cfa608eeba0b5db7d54767c8067f2a36caf551d4b8c572b7e68eef0964752e3badf3e049de82c4f4fc1f6326bb6afc3a3f9baec77e20547f4c6f1e13faf44429f784f53af4515aea6b2b828dc757e1de3c93a33bd77e5d23f86ecf27bd819190bb727dfee2a2e7ad1361d3a637499699ea5b236e288dcec5f68ad09c78ee2796a18772dc4de5e3967b35bd2f15728a96ccb64f685dd81694bb932ed5e7b3d2f1eff94576ef3df58c8e9978934efa5dd6aa435d457c9a32e205749e8199464dfbf0f)
(br 200
(pk 3 3 0xeb6a16e7)
(br 126
(pk 7 27 0x15ff0ffb2fce816cc1dc6c7952ef17aed473ca18bef7db83734cbdb2cde97e8f34bb6a549924ca54ef17d11102a883f759de9331afd9a0e8bcc20fdfdb9535dfb16e77c2051d10adfa237516dbc6ff17b3d274c5b828d5a8343f52b1526ed76d76bf3d230aabc0215032df89be327f)
(br 208
(pk 4 12 0x7402a5ad16a3c3e032bdda0af649)
(br 226
(pk 8 34 0x19b7f62c477bce185c2afc981b39f8bb82dbb844b455d80dfc88848cf0b28a172e738bd45e844ddc06958cb8aa65ca9753296d40176576eb19ce1a5d2485bdef34671ca0bb86f9f9cf1eff2f6566c49135cfefc2e73a5c882a061aff21051ba0ecdcacbf7a1b991300d6892926e0a3abc807679cae55badfe9311df708fad1a7b075c8125e6128c2cf2e95d59a32c5ef87103528ca0e0524c79e89f926fca5b5007c6e596b451f3e364e55c024608b1b2bb89be4252f5a09e6d6aef8eaf25152bf61f1274c21f28ac9270c791717912a611db6a31ffbe963ab4db4af38969deed)
(br 182
(pk 6 20 0x4757b569fc06a54bbae5e179fc06cab940ee919c10983aea23529352bddb0bbf0164b41f8870edcff1598434ab6727f19a31fd24bfd379)
(br 164
(pk 8 25 0x4016bec55cad5df11146c4c926781a3c62373d7f92981c02d7dc4e2ddce3b1d2e2acf52c759e9700c1c7a49cd02a4e8ae4bc3c31300b1bbf077896e0e43ea2a01590b88ccd7f4fc920e93d1e9f86bae431b80577070ef138a4cffe12f5c8af7e28d3f215d82d1109985835ce31057fb34b6d8a975c9261a3384dce51dd8bfcdb962805fdd69a8cff88ce337c44d1e1a17117fb156a09dfa8ee7ca712d0931300aed9fb1bbff6a5)
(pk 9 32 0x15dc328a95e7ec5b1aef799fd1bae5b7b592103f603b63b28ee692382eae5152b318afb0e53e6be2d42dc4551d9ae2a51e3c6951cc434f4025e15efd47ae265f829933f0cfd0c2eea2d26d8d717def07d2e3773c799f852c0b9cf5635c5f17016f67502a3a37133d47978ea2338628e7a8fb3bb42973173d91ca32f826f6146be9305b507a96268f9ae23967175a96f1464c209ace2f42cff0a02efc85a108e1796afcd7c6447c62bb72bc066bc1f7f9af85a5bfb0fafc358b7588cf50d4bc1752db73d75cbe1649abc73bd8697f105a37278eb3cbc44b6cdb2b18a397da82de2bf25d8dce1a579ea13d990b5ec290b03d30e25e0a17f38a281fbf3bd0765cda9a5fb2a6ea9f17e260ae4089b98beba97a0e8cf611f141facdce28d98cf61405ad74bd9c76a0e8f0e9dc6e4b977e946c9796c176366c8f3a93e84f441cbf88061605336e0e8b4b6372d7f6bb73965536a676ac84c8e16a12ec2e2f9d4bb0a5902cc36e3257f7c06226be720bf8ad486cd92ccb157e1936e96efa7dfe0a172121b8b9c685f765780c51bf27f))))))))
(br 98
(br 176
(br 132
(pk 8 20 0x7a3acf5f8671abb1d99e5502d4e06e180d763b0d66c23a168ac6ba5a738d82ebf21498682e74c99e933a99e108186aaa8a723a8ecdcf5d71fdac173ac60b8266ee516b555f1d5e35d984769301d9c1abb2fc7592653b1081b1226cc870eb67c833a9ddc1c80683514ef5f9ad9e63f667bdacdd67780d26359726efba0765bf539eabc031de514bf03a759a929cc6ff3dbd0d1926cffcaa2b3aa53ecf2bcd72b)
(br 194
(pk 6 24 0x1ce1abb1521b12b97fbafbebf6c749a89cea2260d3bfdadecb1b16a072b0c35c81b18514fadc2e47b21b04eea2be3da7)
(br 157
(pk 5 15 0x6b170d32da908853e06a22f47d90eb66778fef46195f0eb754b11)
(pk 9 30 0x17ee7145cf7106dfedf517d487771ad42f6738b82e76016e9b276c77d91d44770cefe24ef911eb9c3454d632eb36cac5f00a6c818eb9bf4359b47a59d22afb128433a580c0b11c5f3869243522a2b17602cb6c1b49baef627cad6abfed377b72dc22adc9a3b6811b964abf79c55a489c97ba44715a3bcd852d4cabe1b8ee8a30d9eeb0300d5a74bc25b5b8cbacd63a2a494f852857e22260a2ad6ddecda4d4b60381c81daf2be3985270eb5e324934765b20706fb4e975d386e33cbcf493e362806677fb293d92cf31bfd2913cecf4d6ca164bcecad536807ec1b6f13d6c4f322b4dcd7bc2a388a7aca833c39ffa568ad375a816631d8b876edbbec5768ce19c3659f6ad7486b51ca8ed941ac90b9ef30a8573c64da5b7f8ea2be7a2285e70c9b47a56e69f2da791ee908eb7812e75d9bb9d22beef86d94d6630cfedfa5931bbefd732d8122be1a892c88e7496c5b037335b3ced3504d7dbac8f3d2f0196a190bb1986a28f3add2b93b9d71a00ddf5df6c470dcf0dd6eca2b17c3717ab5760302e0739c19cddfe6d3d358167540f32da077b1ddf911b568bce976bd836a34e3be059d036637bb3117f1c32df98b7a7b368a963b752dc1b3a4ba9d71b))))
(br 186
(br 183
(pk 6 24 0x16798dcd2b34b698c5ce6f7590d1e0a3396c64a98fe0352bfc6751712d8c8290da6c0ae50b298d7ea777ce9)
(br 200
(pk 5 15 0x3737f3956a521826b6ca17d3a88c86f0abf26a633a5df)
(br 132
(pk 6 17 0x39d55bc06b75c8c96ce7265bdabad7e557d934e52d9cad6376d3e2bb956e75da4dc57f5a1a9f191d75ae4b6eda1)
(pk 9 29 0x3285e0569fb0e486215f945327be2caa29fed37d673dd9154f49e06d97fae58dce454edcda8e5ed4d4e23afca99642acc644c2f35f5da4c4724d53669ef8b2955f0a324269dc8569e2b0dd9e26458f3d01889fc13f77e739c54ee0ddfd8c9f931fa84c91f443c3b3c4bf33ff694132bbd900f45c095dd64515fc5cbf1ddfe3a3bbaac66f888b36e594b539ffd38cf8fb704d647445ccfeca0d40219ae1d51352a3ab321275eb737d64ef31a7fd837dc351451452f788b9e5864f1847b72a66b1b8c9c4a9a1224f3888e19fd66e913119c694ab5380411aa674bddc26b38a9fd9e6b4f98d395929cfe6b67a13ec2dfdd3e595d686797ad526c247ebda597b3e56a76a7db1feb315257cd2e9d3eb3ac81a49d975bf9be035c54b2f054022622f781a88c755296cb7e21baad08262282ddb7326a2304ece3611f664af9851b221734aaa5822ddd05e8a46125fec86e2614d532ce7f424f7db3de3abb649c6c29e702bce9233cbd6e8ff615606c93891c373206a6a14fd599f0ea87da2ac7bed2f11d6703537d66b90a4ffa66f))))
(br 174
(pk 8 25 0x62f75a54c1b66a4c4090976978936eb31afd395ab3df015afdd2cc88996ead6ee5399cb76106bec500ce444ddd03a5adeb5da3398492cd2befc22d79ecc270cea0fd06c03df4f8a8bb817e33af40ef84ad738622ed308eafe2d7134d2c8276eef804091126aea4c6730f6c4d2d4bf715a8bc634a2aca0124d695376d6e4677f4c5ae9c9bb88d9a59252351e9f00d766921367219fb391bbd680447c696932f5b92ccfb24d1fcea2a6126ee1f025956fc416ecb3567c4549eb3836f6496119cff39c18dc44569da66f)
(br 152
(pk 6 18 0x2cb7c67ad730f13c6d63aa948dd64f2f23e9c64a7b35a88bf875f64936adc2ca1e26d75d6a81c9e320af67b03703ad7a70466d6fa9d22386c356e96b5cb5e72932f19c93dad3)
(br 164
(pk 8 22 0x1e94e49daacc349b7f73591fc069ddee468c4aa65faa2fea7019abeab0afa8040b0eeeeb49e682ea7caf77e01bbc00e72211be32ac02ca20b0048efeebe2fb4523c52c321ddee719f5ab356eba17005457b2250392c060da4d8ab33d0527804ff4e5dbf17eff23836936c715f2256a9628d9af8cea74f945ef8995dd8afd67a565af72691af899569475cd2c1b81f12f3ac159ed4c3409e697967c42f13655ad4679601653773be5653a4afd730b1644c92c093519d72a57b2c939ba779cf8acd4e011a9910867206ac938cf9de4d63c1354fe826cdb87e31c38af1b)
(pk 8 30 0x17e136075d8eec57100b2bda94da08e6d00b0334d8d66a61204bf96d6646bb4522526c571ed4b1fdda049b5159de0177ed717e46d3610d91ebae6b319cd296b5ca9d3877c46ca1bbf52804557222812ba83a9be3ab34f86c2fbd592e48e5fb0ad70d117f036b223efa847c4a98af8dae90044e16b524bb69c8dacfaaf92d45249af88e4b3b8273eb925cac9637368eeeb90cb6b9c5214fc2f310ef15a96bbbc05b5eed94022ceb97324aea23979afbae5b1a5f9953a4c4aed723cebecf60a18df86aed2774ed42c475a9454ad745df74e9f71610eab3d3b7071b274a58e9b3b1ae6bc754560d5da6f9c42313f1f9ef63dd31df649b978062617b4c559e2eca3ab300bf86ca923c57b0c024613735113a4bb44d2974e54c0a92b521a73e3))))))
(br 82
(br 202
(pk 9 25 0x12cf407efc28c6176e42c686186ae5264375e163a5e0dbab57924c1a4a47616cd3d23e4dccbd947a555169ca7155aaa5df3dbaca4d5476242efd1d7375f239c35ba584efcb347a9fcd690b4bb14b7e21f3690beb2dafdeeecbf791d3bb84d6a1d7ab35d1fde5c5753902c70f1b4ac26c72ba374191e569eb433a4b4c754bf1817ce4daf6131363ae99c6ecbf3d8f075bf336e17d39af12cbd75a746b526a7fed1edcd48f3d1edd79f1d68bb94f663a802ede59d7943da717a585f6e17e9afd8d9350fe7e62afdb4f72e463fcca598df60d4306ca41ebdc6978f63c6dbb0467a3151c095bcbf34fff29332b1db86b518d1a728ee7b45c4d783f74fe321e2dc931a3259fb0f53a0cf47107cbceaca42f232a7e617d69bc0f4d0092ea7195bce91c3f196c3e6be62fdd6a75a4bb49a378ea2497909792d)
(br 161
(pk 0 0 0x0)
(br 194
(pk 8 28 0x5d4363ffde9908293f0d2a77aa7be858890c23cd318a70db341e062683dd6224354b3cc685b4caf8ff0f13037e4a9a72a2b5713a466b17d986007930adf89b7f6c77f8e90cc607b14b6bf03c4fefd76935792649abcf7fa857e56396c70b657fc77ca493b7b340f01b18260f1d736781ed6630bf3515e3481affe1dd3da78370e3348cb69c84cdf31b89bc92712d1c509477b2dd38c63d0068fd8781e0df7a64fc7ba18b77e07ad407afdee68519e14fd6334a58b4f68870e9c1fbfba9d73bd2b870bb786e61e34c3ea5e11df249ddb7)
(pk 9 31 0x3025d718b14af5bc84dc9e6b18b14afcd7b5d8359bc442b6556d3dc99861f05346dcefc21bb9e831d599d606bbc5465ec62d6885923af2a29745d6f0170e43b696cfb90eef2d9b5db261520fd85253a78646b3ca72d030ebeea8d2ce953bac4c321bf58eb3c17f6ed3b44f894466fcf18ad2d3692f8b25e52b3a4ef1d4d7c2d875d5da85a6a1f3c856eb3c5ab341abc7213cb5da6fa89e4725787c2da73685ac321ca9ef88937ecf0182ff8e1a584c2da12d59a1b4c4341b3dd71d05388cff8df7b8879a69ab4ff7e56d385a5d61c7c34ad9effc4f737cad131d2a7359812959dec5418eb3c96e6b31d1c9e45dfe6bf65ff686ce606d09deba2edc57f5a971fc3f1771d4ef2a9611c55af81bff219181d4561ee8eacdda2d06da752654b96df70fa4c62bb0099ef60632435f82b4c461e6362be42eeaa4d7aea7a807a290e75216461f2bc5a0f769ef4c148884430a3be9c1b11d2c5a13216926f))))
(br 58
(br 194
(pk 8 28 0xffbb7eb34adc56f12fc818d8f9e1a831b8af391ec65da725e6e1c1b03646f60a493c66f168145b6ef7b4c05deca3a187ba1186d6e53852de72769bc5b8929cbfb72dcb50f0b042038f6551d91d5ce2be0a7bbdef6379b45dc5a22b311a8e4910d3bf85bdd1c80c54145a5b9bcc486dcd4c6f7889250b54a7cfed359eb9a6f20a86165740c2380efdd6e72e95f29ccfbff62becc74bf75b354759a5aded8e931d110d3d15f75d8e1da6495b8e7bf6785146fc2a62424d21d5e035386cb753886ccde1bd0cb769bb64d06c925a0113)
(br 126
(pk 8 33 0x2387541fdb159ec24e930c15776e591f3bc0fb09047612266bf6b8b78bfc96d0b51a6a27e0523f6c3def3676e13b35075ed2628a15776e0d40afe5b8470575cc674b09c099f7e3211d6ae2618181607107db6c0aa670c386b2e9871121d072bbae6fbb62203190f9ffbe6256e4d526e2322f3a4c6ef96e75438d2a380385e50b9ae8c0357599c311ed1250e9a186cf034fadd266376cf415ef636327f110fdd2c8079ea315337ec1fa72a3bae932a6594d212e3e309ad19da92b326b913ae83f93ddb8cafd75df26a164697)
(br 102
(br 50
(pk 7 32 0x192ae014f90cef2a6ea81193180dda4d114751ddd2b28a0a2d4bbb6b22dda0429117926aa575c864d4b899788d89386099664327f95f95d8d9af00ee82869b71af23bc99b70eb4f24509e4dea31e8b6514f66dd46d6639386052d91a715c6afb12475926b945b721fb6569356129f8881a89f463789ab1251bd42919a84c7511cd831c3adf369c9c328f9a8ea970988f69656f8d8b86f1f)
(pk 9 27 0x4257b75ae859352e37b293506ea98de4d42afce426974382ee91771d20d4d798eb44d8049ad90cf7ce237f69e488eae71453bc2244bcd6a5d6f744d401c3a105336b25e1bee40222b883a61d3530c768c3aab5c97b8ac4559454243e532d1c3771130bfae37d68a28de9a2cd26efd68e8cbb72e4b885453a86f741c99acd926cd9860373ff054d5472dbae9cb2371d1d594652674ae82620589112acc6f227d1d0bd84bc1fdd390ef2872b2c90ee190efcbf1b97374426d53e43498cbac7432f3ecf74eedbb4ad67bc9db37191d658721c5e9aaec24519bc262d2a674a5d0eb7c6c1bc5e92eb9dee2a549afcc654dec5aef9d2971f3ad0e3aafceb6f90c3abfb2838efba42495aa643a687c2f932cb86e25d972c946cf86d02cf439ebae42526bf769c338d9e7134290ef69f2a6b7935072d11023afe1fc9348482bb58daebdddd3e319e6f178ea9c9c32a82d195d2ebf23))
(br 86
(pk 8 20 0x65e1518b716fcfb1279c7bf35a858f2542f3e21bdc7bbd6c1c4d992cffaab9e1ebe12e87cadc450571117b153d59ecc56854bc02ca5ff854e71372b40cefa5f9d3e17f68cab86535be145ad7f2b59e6f1a484fe17d1052fcaed639efd6e74b15443e03058f0dcca1ca8de1ab9055887dce66dad955bec2f3f90a1cf7c7fcca0a2e35bd21d3c03646fafd643e74a73b6c6f608ec4abac8a2db951d28ed628bfe47cf99f2b23cc92e3a229d26b26d7eed76c9a442195ace6c877b17050fdd)
(br 226
(pk 7 23 0x14eb2197b574ac3e47832b9a544f7658ad4eebacfc8867215eb61a9a9e3656fbc443273551d4e58ab388b5b460d758bc9abdafc06cf636a38727ea3936ca8359cdf1151e17ad1d02f4765ef4e4adcf6287dc30148e9a15bed5d54064966bad66749536787e5cb3da08d4622bdbb594dfa60ec99ef88aea38ca96fccf9597fd77590e060a1f26dd)
(pk 9 27 0x2ce5f1ed31d4baa9a5df5b889eef7a8c51ecb362eb35d2cccfeeaa8de8443dd2285d57a3aaa1aa6b9362af89b693dcd799bd31be2b04756c7b4dfaa0d66ed77d46bab7eb8bbd7112eb7d470fd3944df5bacd94ae37d0a185eaa22b99af02a56ab3dcd222bf0b82f466f84dd685c445e4d571c34380d460142378d82f8feb87da62ba5d0e177376d46839682a4d88afc9e0a47269249a9450fbbf4fa98439ed315fc9abf6f13fc54ad66abaefe5cc70d3d46b165035349be3ab2f62bacdf86943229eeecddd1c351bd95cd2c6baeadda9accaeb4eb49d3907768475af4fd7049421fbab31793558b282f6403473cacaef6c731aeb49b8bddd55dab2d305f15acaadb9bc8ad35848cfb7016dc2bec064d4bb090ab895352a5c3e0b75656c168875a03f22f1579b1aff7aa889342ec0e4d466ac6d0c3b1aeb3baea33484d74feb49aebb0eb7a70a8b9ccde07c5ece042cade0e6be426b4ef353594d591b19a8dfb5ddf5f95376bb623019d787cb26f598b50f39))))))
(br 183
(pk 6 25 0x1e7ffb053799a8654c5e7a9de23491d437c3e8cc609f1113c8b86f960bc926f4d3cd9bbe74862857ea75d)
(br 102
(pk 9 32 0x1cd44443b759de4b3db1d5da4d5d02fe5649ecaf7776aebbe495b84e1c791159c757c32a60fdd73a4461376bad748eedcbe6d6aeb6a65b2198ded672cbcc39532b4bc83f7c7543503576ae8f285ef1d445386bfa5d776db8848c4f91d244310315a94e2329a318bd263352a63141c9aa9574149a5b96a5c9223ed90e0b9628454c4d4b35cb39b0ea64ad4d7ba0198d6dd733d0c11edc292fc6abea2859871975828e9ed3c34a6a9cbb4bc5a4e6abe557edc5de4df5da30279e32f622ca4f37834d19ddc3722495bbae7b28a393dad8dfeb636089bb9dda7023a8def3bbbc8725b4d486b38eab2ed26aeadefc421d6793617793867b8cbaeb3bdd69d77b71192a64dbf04cf7746b74a1a8b61cba44bb8d82fdb0ca19e67cb7ed2b4f77261aecb91c9ec5cade24d5da236c716953636ed90c652e9f26c1ccf7921031c73de17b769780117a33fc39a733cdeae5ba0ead2de072a66bc9a9779219def188e223a8ce7488d74b217f9710196616d15da4dc5ceb4cfca79f095a4649cf85e9e4d0de5c18e7dd192dcea104cdeeba8c3713ce7ec72e2234f2b)
(br 88
(pk 5 20 0x10ea374ae9fc379aed145dc9b5f88a9fba87179af792ebf935e8c8606a17ad1bc75)
(br 94
(pk 8 34 0x328238998d8b88a2fc4fc90eb31d556366bcf402cda2b42f577c579c84d7429f238bc5dd8a11c8ab3c1c5919af6c1a964524da8b2a11ddd06697e8dd54746415ecc609abab4f58dac85d3975c17cd9e6fedc329a02fcce97e9a426b37bbbbe5ac6d39551943cb8020bf8d9599eb993d06ca229bc43ef164bd7e2ab721a7d2b4b835c4537e8c37713fe5644d56dccde0abf49646cd79e48e33bbec6dc4e9127b657197bc464d4ba1c3c0a49b1708777829be731db7a30f7bc874d71305cb49a03eccf88a4297ed08eb743a95db75cb6eb49acef2a31453dde5ef11aafb09bcddf9e9358d884a30f031450b744d72be7e7b958dc14a29fe5a649e805efa7)
(pk 8 26 0x150080de121ac4bcb2f7674511cedefadde1aaeb2a9b829e93d9470d65db268c96c02e23775adcdf42154ae9c17cafc99e95d9afccd8b815ec5ebf3a66cb2b721a8a4206a327a0abf38663086b3e5f274bbe8700878ad6b0df141406874f93cb7cf109d599346f07e3608e4f59b88ddfa7a6baa3aef9d2ed76e5c0a42bd46d11b191bace1c87a7528e9ac49cadd77b554fac8e86acd6b4b70abfba33dd6eda9cd62a5a871bc7b9d7a738a10b8ca729af5a56cf875ede8f30701d9c1bd237da16c0d9ead5b93e3a94b3d6697eba726b4d7ba015713)))))))))))
(br 214
(br 157
(br 168
(pk 8 30 0x1552dda4d599f733cefc5ecaefb9e80c4520d09c69c3b95325765db8979c6de465b2697527e0fff1c59c97560e9e2a35bdfe758c554b647e3b343fa61eb0ed5b4e5cd5a48930b0781e4f9668707b285fd93eae375527f3e08eb94c9fbfd265b7dd0fe4cfe38be7bd5856eaa2c269841ebe2a1c51b41704ae2a9334b31c4743a5a9c9466a20e2a1d24b6d80fec8fbaa89067c6260b34ce41aa18f91940e7488c5e07eafbe3f537161eb16b5de318a4d6f0b7ac92fbb4cd62e6126bae1f54b3c4be3b16fba2b3ea166b563087d9)
(br 152
(pk 0 0 0x0)
(br 175
(pk 8 28 0x19f3e8464c5bdd674b8ea22f62be2f85322c8ac5a8e63f13a0cd6cf4fd915f598bbc91f9144fa738eb2ef8350ae4b327a2759f1c57db1decb22d29a5611d3a5dea20c8eea38ef2babbeb3b16611721251785f190f00b9926cb5034f3d5f7216fd29f2b869e9aec83dc24f952e1491534eaee1af29ae9c9f56a67b28b9c74b019b82e70fb3dab82f669f078bcd67b7433c8d295991fba506275ca0b3095de78e528c713e46a542cc25fe57c3e4977c1f971ac3e0c3b56d3)
(br 170
(pk 8 29 0x9f3fc3465f75149b7ddc576ff67dd06d9bc13fe9cca14d482e44f4ca138bbfd8a4d9ee41cf7baa5508ea5ac26cdb2a2e8db227f54bf8620e78acf8ba89b2eed9c75fdac547217c33d5389c6e5db3ab8fa4f9572d3e1c2a87325db18485db5bd36ff3133eb5c624f2394e43c132494f101867ff18adefbba436dfabae95a8975ca6790bfd76478c4892b74c0897b667f10661dc243aded63853fc94e8306d58344f20de609c7e18e36af23ba561ab97dd473cebc7981149ad756db18982174584e29dd1d2f86a35d251e895370f660ef0e26ffad5c4b5b79787f86e50e1ba8db84e9794f13ce10195cf4a627be9ea0e4dcd601c1b3d3e384e206f22d3a4b6547d22d082b159c3761d52f7b576526d3)
(br 218
(pk 2 1 0xf7ab)
(br 161
(pk 2 2 0x370d87)
(br 200
(pk 8 24 0x316a7ba420fb970ec9fe347ed92a1493622e11c5d75cc56617f99c642e57708dd622aed987c93acd0b08e7abc8ea7d15f17e0d7603f0d2db7fbae37fd5725d2cb86ce6b5bd663e3164b01aec297fb86ca7d662be9e18b033162eb3babbcf08e4c32798300de187d8b5d9bbacd0b3cc9ba432cf1b9039fe4d7c52db847507ed8e75c8de4ed994b9db1f2cab82e1e1a4e62bfc3e1acf07b02f2ddd76b34913f27045a17feed3)
(br 198
(pk 5 13 0x8370954beb38703fc8e15b0a86dd2e9c3db3a45d876149bfdab)
(pk 9 32 0xdc9b590a6061b7576930b6c5cf418dc357661a5d6617a2ba99f3e0f8537df620ace785cb26da79eea8210313dd1179715d5261fb9027821bda6196d2e1f49a3f557d4445e406b799cf2c4857e188a8aea35e78564c3c5d1bcfa86e9b7c3279925b01e8ffbe7f9aff53d05dd1b27ef88bf41e8f3d018dc6d993d93c07293c93eb77899c03bb3cc9a0cbe491452764d683194f8964bba4e4569e6b41a8a7d262e652a1b95f3ddd88a7fd39e889740d66bae2c19f2ac8f83f5aa5cf7df128c3a34adc40c7562c5f7eab7865f7653c2e1179565ac4f2c8e52eb7aabe36d7659e9c5d73ae3e340ea39f7291112c0c451efd2ba896fc870d1e42b962ec9645d5dd4529358b6c426962cb6dfa972b944f5195642aee6947b2a5275295724d97c1517cc9baa5a914735b25292bac535fc8c9278d18bb91b6a3bc8ee6907fd7136449c4be50f0d672947175290a9c1f2a4926cb5448652fc938652e35767a23fe4b2d43eb7924d29e13dd153dfc32e694b78d113713613dc30d3d4ab359851ef3660d26e10cf0f8c4c97fade5b6280c1ec2879701fa65f3df6c82924488e81de3592d13f050e2f8dc4740e7492446c59c30b)))))))))
(br 169
(br 176
(br 146
(pk 8 27 0x1f70724f0baa9731efb8ee13d2449b930c2e6b77e59643c4423624e09fffacae592a08dbc7619ff3b72a930d40711dd636d9b0ee0c834f2aad95468cdd92a17c3ced9d112cbd3efbea75998ec34986992b902b74847e20e9dbae62d530895e7ffd8324c9db886bfc75278be02d46ed985f75525f68e9b87435c4365975a59256f2db115fa5713964a9621e13e5710303d2c4d93492e2fd07e9f2baa7caa95f0ec2aaa32b9f63a1d272d534c5e24b13dbc3234571d7a17fee0ef5bef3e09cab638c96cf5c40ee8bbf7a5)
(br 170
(pk 7 24 0x26d5624ae8f5d4e917c44f5e47b74edcb2adcfb32a12dc66a55d5c96e9a7a225e679649e0c7a2f3a1b6aafa0ede3a4b411c5a61bc2b915f275b077b5711d8184e1716d983436cba4e1dc3f2d6e5fe90d5b8b89a57c4f5b711d325b877271ee611dcb73b5a96e64eda072bfec4a7dbc25e7f96f88a03ade7d4b642a39f494bf0c769f54bcdd7dced96c1)
(br 104
(pk 3 6 0x1e3ab7bca7c1b21)
(br 186
(pk 9 24 0x50affc9c75668f412ae7946b4273b80413eb76383d6c5bf3cb6b37846e27d5f256ae1784ffe861392a5d1f95ac328c9927143eac07498ee3a62c78696dda17f5d2bf09c31d2f518511beda5caa772de4c27b873e3b76fe49f57248e8e949c7c1331c978b647d62471c984ef5510f199d2c33d3afae88d91236ddf0d0fa9563a4764cb7ed911b13cacc56789cae5b1d612dd2544a62db20f6c2f6a0b895a98e8bcaeb3412c879c63a93fe43ddf5049271bb5958970d1edb64f1119fdc758bd9e3a2ec072dbaeb34ac678bf60fa86bac0c3baa9e95dfa8f4addb15e0d0b3256f3ace8356c5b4259a18929377d5b2e2d60c84772da595d54db0e87964dc8305d04ea8a56aa59372196a26c5c3eaed36cb5cc73ad0ff991d7db1d2d9042e26caa0c77d98b70d473b73cab648ff230d084b6f0dc0cf61a6496db31d64834da58e990a878f579358ea9f5962d2c1ea53d5899989fbdd)
(pk 8 25 0xbb8b2e9951e59036125e7c354a0d8b45e27992953e1a5d2f7e805945f0252f6e528c3670217c44293eaa466b4ae841da06b77d374949f13f91d27fe2c77e25d8ac136d49e2b8b1d009bbb3c40e331ea31999b2dd85c658c39e4488939ea40f3e5df240f44edd6974952e2d2b8b9d64db9abee3b9d2c0bbf04ff2a95c4e19e2d263d3ab3678760b75c3ab776bae4f3aef7604669f49ad401df782c205e07ed8cae609ea0c1fb149f9243eaeb93d6a32fb96db88ee05636cae9f5917d6fd84177230fafecb60321b8a4df776cf67bbbf0c2a667b51c08e836b29f0f)))))
(br 164
(pk 9 27 0xba4a966bec093f4996c97c595c72de08ee41b552a5cb72ac47624a67ab02ff2ec17051edb61760c1636c849afa885c952e191d67b8ccfa525d9a9e4324b1658836e96d2e3dc37bb9eca7dd3cfbff98b2ae2434992e64553755a114ab1fb974ddfe55b88ab3a430ec9a565e498ea3e8c4b92eb5171c6678b91ccdb7187d71c7f7825ba7b6d89704e335f5ae49628eeb5714bea4a958c4c124e58eaccaefd1988b88236a2b25d19ac9f4471b02e3382c54ad6afba8bde6beb2cc7449056aebb15f77f924e335f36d46c5fb3b1c6dd0b6ee7dcbe1ed84a4d2ea524bcbbeb27925b86fb8c92cfbf94a515a7e091ff7c37f78ae978959c08fa2adedef71e363efdf5d5919458cf1d555954cd7c5e497bd1267a5de5df11d5564ae498f05c29e7d191e427aa8f6d9d8dea90bcbe02c6042e766ee21db6309859c35486e5f22c058df6f07)
(br 168
(pk 7 31 0x6f1ab37f1155fa8e6c88a2516e3d4a9eb107e1f7e8478585ddf6983e540d0347eb10252d264942dd22db59a66e3ae138db831639b2e13d0c4d94f8f0b86fa61d2517d2b7b884e107dd4cda25ae1beace17dc1e7a3a012f1ffa6b25a1c2749e8f1b990743e5c1d32e2269b85e9201678356c3e85bbed34b93e5a7d5bc1)
(br 158
(pk 6 18 0x3df4cbe3341839df8241e2fd97790075bd6ac241c3c03e5c4e1f7493c5dcf46539d585ffb989497590b1b93dd62f07f6c3a74d344759)
(br 180
(pk 9 30 0x54ddab5c924d11cc2f5e85a4dd67ad5f5d5d4f7628121af62daeae46f0d33d663a2a9f359ea8f22552225bb9949400e530a70720f6bb56eb1624e3aafecc51d048ca4e9a85804f43ca50c561ae43e3339acb49beec482fa87aa8db084a2acf6683f25e03842657070d153c51856cc53351ea484a24e6f6c54ddbeb8497a93ea555224b1ce9035c4bbeed9092ba0e33fb9d8cc74b1d07e0f3ef9e7b8ddfe761f5cbb7c49592d2607f6225bb94b6bb0b12a55895c3b29419f43e0486beeb93867b1737740e429f51d52b5d07ba4d42e0861f69f3dd896da946e4f13ea868cc7f6fb9d85755f72b39ac1cb37a3f49436df49ab5df754a7d47ba93215d45f6adebf8e1daeaea933dc358a04a16f78b07c3bf67b99f62cd0dc2f75754f8cd3b415d4a86e438125b584a349330df75c935fefd0fbad81138789f8fd592f1607a183b0fa24aded453cc5bd9d3eeed9f730d0b2124b34d64347b4cd7d8b1547eb78db3b208db66a16ddc37dc843b9ed0ed3ef68303887071ac3dabaa25c786b3d75544e3a3587bad8b2f804fd2b9eeabd2f38e4a526571d13bae433256f24cdb552db2bfd6ba162afb2dbeeff5d1d1a41adfc73b26b89c7a962d2e2fb563799)
(pk 6 33 0x65c53526db62f8bc2697fdce3aa69cb0258ad87cdd4a7aca030d55151e1c12245b9493dd6193acd498bdc2b2c5b566176ded460f42da63377c9297))))))
(br 175
(br 164
(pk 8 33 0x2e8bc38367ded4bb4e3162b89be2d65d2e2e011b6fb8eef2b2a58737cf50be439026f8eac8b5767b1590f2b21d09ec63887b5239c6cea90397de1d72bb18875e94a31ca77dc8e7dece9623749743115c3cf99cfb9781b2982f80646fbdd81d9a5d858fb6b84a9f5d7dc87b521baebb714e52f6e2daec1c977dc31baf681d641b0c7114fb02f1e7e82628db0dc3683bfdf72a6eda57c7)
(br 88
(pk 8 37 0x3a4e140fe576db6458bc5330c1e9f51d3df61f1b91223b8eb7aecf29fff27f3c9597ae4ec20f1cce36d762fdf576df72095f12ff0c756f07a80e23a9ce15d5843dcb87d6f74c9a961c849531bda68581df34b8c555d270c8b129093e1938afbc64bb08dd52859537dddb032c70de784771b6e6b90d75d76552aae52705c4625ad3b8e4153a5d2d1641b31d3b27caf90e5f21c9b194baa4fa81cddd6a2bef195c6779128782e827a6bda98e88d5043d2c839711c8d73770dfe315f79046c337527fefece2cf21fda5c0c32972769b348c612d6ad8b5d)
(br 168
(pk 9 28 0x26a5d54a463a6787548850cbe9779359163ab35397d52612d4d67e295a7c23d966bee299256b90bb707a08825a871ee831b99b4e4f20ecc743a1e6b0743da42db0fe66283f4c253dc5c0fffc820f1d5534a9dcd0e2d35aa5a606a8fe0b107be673af3feca7858b3f78b29c0c95d961067f632a55bd7685924535959c3aa17a9b3f21a7df766ad707c0e191e45f53968c5fff7308640d23b09a5cd40741658e4fd764f8be2288e0e7eecf3c31de2b27485a79aee6b53b3c5c3a83ffecaae29fd307afdce91dcb1de369aea5a6111a1e383a1e07818def2bb169ea5eac26c7472cd359943c2efbaed7534ac8be74b16d5907fc3a7ba6963290b08c2b3a662feea72df527a0f58818b643415bc2e1f2b8ecf9678e5930bee0f7f8dd6f1d0fc393e3bf2e77ebbc10e8d21b16965cc39ff64df09fa354ad9ab95d80d8b4b4920d49678ed5993fd65ab1b9ad463a90919ddf07963bde1a663e99e8d72cde0d193a50616e1)
(br 176
(br 158
(pk 5 14 0x10447b282612f1bb62bfc50b77d755b8c92453)
(br 165
(pk 7 25 0x31472a92192fcd3caeb79a53ea14b8bdacc9261a70af062fda92e858b3da0cf70f95cf51f8c9ea7d4fac4c2e2a9b24f87aa886422fe792e49270ecbc022a5c265a75517acdd1093654dd37)
(pk 9 33 0x2f0f8127b85ffe7ab78eed8eb27fcfacd7520c185e74d6e297079c2616782effebb9acbee9717d03a576ef86190f5f50fedc46786f5f5565d46d3ce385d6f3e4ac9e8d461a7f7e93c2959df16516322e9efd5c46d8136a0bd77136451eb4877186f1a5df73d53f54f0cd39e6b09fe6cabb0a4e35d4d26baa298c93ea5f0f27e0c82f2335d45eba9741b16b3527c30247771079acbb7ae10729f13706f2a91783ce8177a58e6d0666c94cda6c7a1e66f2aa4e68319d94e1bc8ce0ab87d793b30b3ce31d41aa575199c4c253359a58bb313c669fd9c75d4b8e9c2cf41a138e864b892e141a56575992d5dc67fc1eaa1ddb861b8556c9ad9e259b956b39636f3c3186b19492f360f39887fe9c30dc7cb541cc1809b3358d294acbfd546e2f59d499557e1dd1c2b97fb295cb9dfa506b35566df75492b1a2f3b876ff065f7651cb12f86aab7ba6b54c11973d2e8229f2c19e186f13beb2228bd297850c9c1713c2eb512e539f3b2d7162faea4270a9d4a7bff3587d6f167d9d259dc9fe25bd9f7641386a4872601)))
(br 170
(pk 0 0 0x0)
(br 180
(pk 9 35 0x379677c53eca2d0848e426c729f82f441b94fc9f172082441dab3572c310529710b8e986231cf6c973f3e7d2985314c12598aa5e5b6d158948a14c4ae633539cc5ce696f5f7169a6727de5c3b73b5fd8394f8125cb0d9aa74b8b4743c02105e83c3e83cd62df757149f812b7aed6a3494b345a4e1ef0a4ec359a977dfd83d729f026e9cd53750a7b95ab156bbd786a561b69fbc9568366b9aace97d5f0fd991549f9e89fd383c0f9f66aefbb9ec696bf6d6f00ff80469e9f77db6fda7d7ddc1ed5f5bdc4b94240277071073fccb157551d3f2b7355aa100f3b34ac8229dd993f2c9f967c4745bed750734e4201932a431c9fb7720e14cff96f867ab4cc3f6bb038253b01fbcf367a8ed30f4b54b8909bc41c68b4650c82cf8587b0e4743c840f858d79a3dd0d755d6100a59c49c1a011690f350dffe3281cbe1eeff1bda66f804c2e27b174e486934fae9de2c7f8e8789f5606e390d858390f6686f5262e7c8642e9c13eacb4838c75d83ed5bd00a098115c2787eb97843589aa693be4ff99ac74625c91fb30355f399b685991be24349886f79a7378620a4cabc0805624b3b3e554f8edd3b2f)
(pk 7 25 0x194f2df44642838a7034935b3f98e1b78c411fb53878666f9aca985dc4faa3499c36762da60d69fcc625e6992c9e5f543b6858e53c6e6b0bd90ed8952cc370b4dc4451781aab3c46420f433b6ac5f54a089df75d)))))))
(br 181
(br 164
(pk 9 31 0x32a949dfe61bda4d72c3c5cc766aec356b8e3327bb925b58c3ff8221c58550cec6f5180b17c198f80e7633bf56511c5f2c7418b527ec659aa9a701dca695a8ac90c9cecc353a4d720de5c98bf53e7600e338bfec73138dea73b0ec68c9ee2f9be1de559c09ed8b1913dae416b14e2735a09922ffb1921aa4942bffe310c2c3b669788d7b5129273d889add75da95ff8b4f90c5e85964ac384fdb067f6970d82bf0eddceb863728742cddd9ab57fdb94e821d950e34bb35feb9c0ad88e41648776e8304e31595996cabfd3ea9218bcd613b24a64bc2d6b072d567c7094b9538de1a030ee58e6990698684ff2f16ca864559b7613a19d92decb70e118ce0596eddc4399df0cdddfe5b212378c4d7c5e2392f0685adcbe2c8530e1b3b620adacbfc7701da806378e105941fa9577813b47a8c6f1afdba5d4e2f90b2f216864bd4c1cdc652dc1ca1254c56084722a33b62c5e109dcbbc90b2f9967cc5c3886c9d)
(br 168
(pk 8 29 0x556646a2d59c71f0a72e7b11ed7167ed47ee4d42d9a6517e79c779592d09ae1378e121ecb4ddab778cf61e5bc2c71c6e2a1f5ae1a4d5059892bef18ce1f8a6aacd42e0aad2befb416c2b47eb7be18c43e59f35900aea02c1c8196e83fe7b3867c86228f7c72a384de6af34caf6d6465dcd4d0e70bd825b5c02bbb7c592e629bbfcb693599c7b2b706ca47499c1b06730f96d45941e9f1fef0ea9f70fb58aa5c731f15934192ecfd85e2f894b61bb8566178f8ceff4bcd1c2836aca72f2107aca16c5818aa965e12a17910acfeec59fe23aedd77bb710d905af297c701aed0b4ba3c46f62575cc261c11d933e78872d38eb3bc359a168312b360faf20c338d0ef04e96504738320d280b5bacac474ae6e1de38699)
(br 176
(pk 9 28 0x55cf078052e1f3840322b8305f16e111a8bb5e1a5c2a3eb6bb7dd2eba6ee170564579e07fe56e07c5c977094c94d381fc11c2fb878e1b9f614c67079dc30bb674a0add073ea2987488e4bb0add73efe1b1630f8c9467861a8abb0ffb5d15f86c59ecf5f7494db8a4532f85bc14f83c46b97dfdd9a94b77c31c3db7dcbb8b14d063840d17c583cc5a121d91522998b2ec91ae1a33adc45045fff1078b186e17de9407ec2b2594b0d70be1d57c51f1619fe1ada5c0b86770987b6118fbee773eeedbe1d9938339dd9b2bb98890c42740574aa74784e6ef8620fe1cb8456cffb3377415ba7cc8544e5a1076ac55988e2261edbee3ed93b776709ebc5dc7d727f8bea2b27dc69680b20add6c1559fb2ce0c1f372dae4ee1d3215030f0d297f8a5074e00f3c7715423ffb664ae58a96bb75d058ce1aba231de978e67c2c967c382148b564b7c5beea51900c98fbc12eedc0b8674b9e3b96ffe01d3ac43476525c94cff8593ec252e932f)
(br 159
(pk 5 18 0x2083c62b3a588e2f7f81cfdc55db3b03f83b576e223bfb01869c2cd)
(br 98
(pk 5 24 0x127ff293b59a0ca9b356ad59bb96cc22a3a422387edc0621b27b70aea16324d)
(br 170
(pk 7 23 0x2c8e9902f9e94fb17aecdc1dfb7ba7c94e50bc3b376b5993e0fcf77af0b9f5760c2f41d883bb3d12cc7c863dabb98bcf766d5bd7ac58a2f9507c0bc1e2bf566aafd39ebc3b2f9305a61cf2dad508c9ecedb8640c77)
(pk 9 35 0x6ae4d4ab5dfe858dcb1c9624caa959e2d0fa9fda5c2d1ac2d7b2bebcbe29e4c1e858c25f377594bf300b2882413bf706309b9441df365418fac27b8b45ea7f6010be5c833701feea483b7721e044bcfcd3dda9076b877fe039599dbfcfb979e18c3da9332552650f4b9ebdbb9ebcbfed9a30da9263e4342c94008dfd7a8ecd5db2a0c87576e4b82f3b37778c9afb3d95f0eccc2f2511c670facf6c0608c0cd6398c494fa7bc3d3e6ba301f76a3e4ca47336cc71732e7a580347ca4bcfba0d532dccda6767afd58bfecff2d00ec9d23c31db08079ab537823035bd54622285b34a9a4de4b92a72dc214a2f5c918a6aaf8860c86cd3b42c6717dab308af8d39774a0aed263427d9e2ff6d321bfc34e11bb1466cd652a6762c7827705e76c542d6bb28beaa3375d761f3776afb564202c62977af3a22bb71dd071bd341cd7366a7155ae83005e19721fa0e97b74162d3d797fd8f5f6e5c9d80477b42383c57fb607eac3ea04906d59a859abb2423b8ce709356c7bced8bc95654a761860d6472a937717d9a4d42d3e83dd19)))))))
(br 187
(br 168
(pk 9 31 0x14e0ded75bc620115248eea501d3e2b164d1bda6236ade3253db4c0beac17e392823dbe2c257bab4bd2eb21e8dcc93dddf2bb98be2a1ee29553fd8b6dc13f30f8f6eb92db75c776ee17a49656de311a4d5a97871d21652c5f8e0ef92f8464aa567c396c6f69935a990bee036acce3c6737a4a2d19f34030bc77249345a235685e861df75ae979f12b119e99c4a53db87d5d7188698b3afbad7326ac9f0bcbb9f50e7b951d0f3dac8afa8bca9c29c3b087bc7056dc470a7554e82c873d612c71dc9f50f2de070ee5e4387c5e4fd8a2319fc7ec2ff5eb5c4de696d5a7a8cc10774952a4c64f66e309d0c99b0fb0a8f044f1d5b006424fd0ec2971a1ec12f3f5550e373d9da910c87e67ab790e741e411f4b6ac7a065dcd70bfaeb21d9321e8e4649b4c1987aeed580c92b5dd259e38355241aca7dfabf5757362d8deacf41eaa2352a3a9a11aa958b5ddab49b8e339ab030bf75249d200f56e6323be4a32f62fee064e9f26ed5b367a9307ac87d064fa23ee06cd6994a9a3253b9986fbada4cdee1)
(br 164
(pk 9 31 0x465fe35ae5b47e497b548a696f2b2ba81d2b103dd71c656bf6d9fa16cd04395f298690c0d59bc5b86b23347e6fa8def793e9bbb6d9eac0c0eb5c6f5d8b6dcb7821090f2876e4cbb1c9f8869a9973cab1bc6be35fa24367ae505945c63793f1156d460df6032e4b9f7261ef2c3a5323f821971864944fd729e139cccac91a9b6199f068cd10751ba3665abbb1b225891284e9e71a109b7aa4c534fa88e90914a2862893cac93cf8711a95dc32ab27e87117444406840d44b8b289097926552fcd329946853cf4facb16cc717989b720bf662c2a962541c4857cc392d9b65a301dd24d54f5416a2ba4f2d89c9a8bca30f4e4132c1695a9cab5bacf1cec5d78d9406978b37c6282c9ab346f7912977ee5f0ea8d6b8bc4f1d93018b493f631411c6931680c6bb602d4ab7377970645e17dba72ff4ad71dc4d6e43b4fccdd192bc51afda972378cad598eb5d769327ec51af69716e9ca62d1af94e5f0ede1925722d4165741859265c9902b663973ec4ea2cd1568232cd3dd6c97b528d725e1786db8de7b5bd3e04b94117a8c92b722ded4e679bdb6c5a97fba9482f8e0c8342f3eb2606e598e2197a4ced0b329bdeca37b9753ea707)
(br 176
(br 159
(pk 9 34 0x10c43cd99bb91c73eaed97219372cd90c6837da7d51a9db0ba8a108c8be14aa90d3ea346eedd10ea5566c74af735210d1cf2a9142da0c46333a58af23ae7725570a8e559a4436651417ed90c9a9e1bac90c559e554fd8e4fa9789e3ea730c5bd1d72d1b4ad6f0d7b114e3316b7a73dd6422d52acae3a30d3c3869e7bacd120713ed494d171ce14227a183b17b313c4fa25e10dd18515a8cddc6daa9eae3d9cf969f51f5c96cc5324fc095bcc378d2930b16aafd4b0bf75c7156c8ce4d83c78655c2551915252e892e136ca926d0ccf21f31d2a956a22faa59eb7187cc70cb4f1364516f6196a17c6688c25362e7d414fb13f9812ab4e0ec530f8eaa957647515f129ee71bb46717cf2e119aea10ceb38eeb724bbf4a214faab8ba9b0ba960f280d4049f4204ee652529bba959164f190c99a8e197bcfaa9609043841fe505c74daa59e6162c8964aa5f2d)
(pk 9 31 0x1b6ca830db709c6590f61b31f14f70f93664b16eba563dc3edc37b554a888a2f53a0acd2fec15c773d23520906cd8662978ab3a7620e2a9f8e5d73c5861e2b84b377ed2b0673a26f9a56eba8e859c23e51cf186b35b9a4759e1abb972ebdd6f9f505caab73e87dfaa5255aa56614e08bc3b9021de9c30ead1f655b792c8a42cf1d4f07d6f9494d3cae46ab51144161952ab8482335907bd5482f440b9523ec3b13e0e79749f8b1a508049794f2b306431d0d9f186708aa0d2ecf0d27600eb2427a70cf9ed3ca7b30ed46deb59316eb26159b990e2ce14bade0916689683ab3f6e683515a9c7cf155bcc5c98681f2e6796dd4155862be28a9e1aecd21f3d192742a6da0c835bbcaea96bb0fb8f67ed9eb79663ab7c9cfa8654b735730b9c2f7309102a22290d51c23e935bd66cf1d794f184120be7d5cc095488a4c87164a0e13176f553de4097eaea0f5d151d4984f5b89e3fec74fd5c224fdcbcfa86f6f24f3d0b27d4b5065f0b7b916aea435dbf4bdfaad59566831d30d2e958ce70a4e9459e3ad80a4eac86aec7707e78695b9fb187549fb33dda83e5f2cf31c6dade43512dd04dc1ea7215299))
(pk 9 36 0x3de339fb3dc99af8943b8c92609efb6c58ca4ee11bc0323bb5644604d7dacae4df267b0c29f1a23f68b95d8bdccde9eed86f6186fcf1bb340cb3a25399164deb641d2504e90f89d74ec20d992474549eb5cecd7d2eed9292f2085f8134ad41ebab4c83940febacd5208ae9f9db619048aca0f252d7a70765f454a649bb82f7ddebc7774252eb9e1d559c15ae59a0c01c1f9e196da7e5ae6c4f07e5e20e0b27d9f7cf1afbb6c559aab3e892dfaa7cc352acd8a8432608f85e9a53dd78e0bb2a59bcb5cc33276b8e47f7207d2994def5e421f678ca5d6b9360e048550f3eed2b30fbd7bb633ef563e8ec9a83a8dd93f73f63375dfa431154ea39ee9506cabaa8ae83d64ae3781cf3b329cc8c4743a3e69eac092690bd009c704fc01cc9f61787a9506b367fdc179dae8db41acee467eee24b145e5ca2d3ef5eb5e0bae0eee7b4b33787664b5e5c86bb26ad484682078e7bbd79a59a9f5d465ab2d0ecaaa274bb49eba9f552d3ac86b4c026eed587f163b50a9d6d0bb7))))
(br 133
(pk 6 16 0x314e39941c5acd1a4381b70a0e3b56ad86979a595c72d8ec55cc7c2f032856971520e5e4e0bc7eea71ecd260d3844e1e51cf)
(br 115
(pk 9 31 0x25c01d396d6b8af9d2970f98434972d0365ec5fb0eccc0dc126a0ee381bb7166e74e3117b8e71ead68e38bfdb569e41d5a42eaa11276e0786c933b5aab40dd3b8f4406c46b72f71eea3d5c75bd6e7b8dc0a555faf1a4dcc3dceecfd868678bf860a299fc355016b7829cf2d836c2118ceea0efc32f8036512b3fd8bd04853c5b0e06d0e7b25f5748ce54c46492639eeb9278dddaaab78c50b41d6e5b1d3b5689ae2c4ee3b36c8762ebec942e76978e9bba0714ade032df4e017c719fec8c855b0e11daefb90f2e85909269c731668ad3bb72b4ce5b938b6e3c1cb733e1c3e316697ccf09452edb9bae3a1ab796d0b11bee9726b3503bc633a0e4256b8c44e1e00ca766e87703e1b6d2fd3f55df717d8b55118708c6fb41d9a1de5c9a06c464d5ab34765e699bd0b00e4d6b81b16d81b8e620abf67a935071d8de1b653c873a1bdbcf7044ee1)
(br 61
(pk 8 36 0x294343e4e71edce12dd669a56ac9c21f4b804f54566b612fad3ac986d33b378368705ef7e1263aa56a6975c40ab54a2f68d9b6a25b6590fc36c68078a7bab0e2d1ed84364d6ac06ece031b72eb7972aa1b66438bdcc06b526b56b78363b88b292b49cad8392f6e0d37a78650730ad4760343c2c00d3d0b26393485052ea541f996c5eb55ba8ade0fce1931072f5bd2e829316b6e510bc389497ac567ecec870f1ee4cde13e1cc5d6a08d2176b95a6715d6cf62f0d8b24f8749a16b783d4a3b41c9ab7612c818764e17decb5abcf38e877b4b9d)
(br 88
(pk 7 28 0x33c7733e1c05b152e0f5bc3eed42d9a7baea70a4c5af6d59d2032d9849a71c7b01ad7e1b8eff496dc3aea19273ef756b8be43e2cc58d42dab3841f4996d34efb08b47b3b385fe92db75c84ad719138b5ab970ef354512e7641936adda0f42ce101ade610f98b4c2d9d8dd9e1d979bce39d)
(pk 9 24 0x57625eea3b9b408a62158ccf5af90ee3aeb99ef3c4ead47a8ed670a7b8e2766a5d0716ab56e7b0f1c35dd9e384ec6bd5e7e28f8da47b0d0f3848f4f4109e8e336271ae1afd89c7b618241cf1db165513b856d8e70eb70fa16838ece15ad38e83eba82589d95b0b5b9ecbc82347bd11ee3bcd6acbaf2a38cd6f71c5e32271d6acaee104eaaf7511880dc75ba9c748a0bc69e6e41f90e455166b566acae2f1db8ee1e6a5dcf372d47bec06b318b352669731d8eb3c4ead21c76709ef8e3a5e2d398e3f7ae9f4aa4af99c78ac7712cf3124a3874c7be7818228c7db96e271d0f21d0b1398bcd09cec7ae15a9ee575d69f360d17b8e1f2b49c27b34b96f9a012c41bcf0362f0486f8399f2617dd474cf09c6b34fb9bd5a934b87fd8b89e03dac6e66b842f85a1c8759b569f9b087ba17dbda89fed6f3be3e858e1cd14feeccf61eb237bdccdc984ee39d0b44f87308de4176dbb341b13cbc87b320c2c0d9c28771d6a2d56ac9b8b2caba33a0e3bfb0f4996e7468c28217d5b0762dabcfa9))))))))))
(br 168
(pk 0 0 0x0)
(br 202
(br 152
(br 164
(pk 7 22 0x298c6eeb30d76cf5bcaab37ec5c0877c5ce8f2102ecaa7f9ecbfca2ade3273acb13ccb38a76e7e77eff3b39ede59b5528df6d2adbbacb2343b0fc98ed239ae4ec26b39e530293da9d98fa7aae59ca1a5cd1e5367945599bb8bb88afd604fe02cafe439d6e7a266d257e446f790b6ef7eef8e78f23e89be9f11bcae4bf561db980b5495c577b4e01)
(br 186
(br 158
(pk 5 16 0x3dffbac298f8cea719a49f54a9375dc4ed79607b64d738934dd3)
(br 153
(pk 5 21 0xe30f09a8aaaecaeb33df33fc5d815b92ba708d2bbf3fe4c53fffe872733727b9cc971)
(br 161
(pk 8 28 0x7b1f07e4d9aeb0d2cf7dabe3162ade6251e2a04caa7dcddb4fcff233ebac3e51547f247bf90a9c3c7d336c724dc5d6ed24add8a860c53f6499b75bfcfef60f8d24c8cbbe7712fedc8f51462c506dbec94c1a3fc8d7e331c737d70d1f03c4f218fafc54eb3735f7cb231c8fb783f8acf2389213115c4fe00efb8c4475bb57ddf3d82b64751f3c25df6af878b29b7d2cf3adec503f3c668b2ca7d9ac55bde562a71d43486effe834dabf73b8b0adb1c29a1bacfb54731f62bf5557e649553de9df67b8c1b93ec965ad3ecf38cf69f24881785d73dc5486709fce3e6f3812ec70a3c2655feae01)
(pk 8 22 0x29e9e4fd9cefca7fd29d5d647ba103e881e2601ff2ab5a4d6e6b4799295b4c66832990bf49f3e03efd1e7fc9992577083e6e2e7fd67c598eff3fa8eeb9c68f19aa90a56537e95c021cb8e7893236294519acd6eff605fef549416d3cdbb540777c3d43cd1b70b5353b02832324d367fdb82989ca384dc299d7d8c091b8c1f95084da1f66ca670a1817d7d90c3e649bb9359a425bd4ab939d53129a3366bf4aee119a4bf4ae7d369bbb1282cebc9aed77de5c63864d2b5fb89fff71a38421853493587998e7191855cb0ad05b021cbfdc4aea700affaca7e7))))
(pk 9 34 0x1c2e95f8561581ba665d60fbd62bb67f2943b8038343d2618e18f58bd663fbd0aed231c27f7eb156a42ed8af95cfa66e23842fafdd2459d7ab1dcf45362bb67f19b1813b269654785cfae6204f527e1e13785a6656319bcbad76fd6697d3e3207d55e17eaec56fd3934b99ac6ecd4793dd61a739fd58153f261e8798d1efd67814c4ca0a87eaf14cdeb19fb294623b83f7598674a56935db9f11fa518f3d4fc4ff89cf124251c4d0b28a1bc27b81efa9f1997db82fe57b4adfa2f39bda4c9a8f5f931d55fa4f01e15fec2f4af4e2dc473cbdaa96f7e3ab3c3f565bbd0cacfc46559e1f46f1bb4fe3338d893e8ff2dd8d4e7a430698ca95376924d78c878cce13f97fee0dc78467577e27eebddf5a9df6bd2b4e58c2b76176563dcdd6e25e3b42695bc9353e93195a92756e6ff21711a09bf97efa719ce9f9c1a3291cd6cf4f9af9f46ac5d3e2ff6db96446bb38789ab384bde31c2ed7eb8aec9a637fc094e5a01)))
(br 164
(br 114
(pk 8 24 0x12efb8868ac8f79d72f69f51824dffdddb01647f7cda3d18e177e3bf97ef7924efbb6fe71b98597ea3157ceb3a8a7e587ff188e970db52ff28bf7a963d23887368325bbebb51adcc56a3db5f4b1a3fa59ed1ddb2ce5d4c478df27fdbf1caf72b76ce94a5474f85cab0436e9766a4d66bb35f196257e34d40e788167f935c6c3aa287431dce4d979761d2f6be05ee398eb3259b902f60a74a7cc71e27ebf5c9fdec5dce72f2486da9ce96b27f1def843bf7a5fb17ee2601)
(br 170
(pk 9 25 0x718b977762e5486c2b75b236d8ecab175efce70b1cbf7e02c6f9eb5f82c3ebddefc7aab58b2bcba4cff5315f3ddcba5f54c118638cf76b165b576d2e2ee1b618e977e8d6f5815897f8c3fdead436fd1fac5462f238aabacaff71f1d3a58fd56694a0dee320a4f3c34a373586659faab0dc9e6b4a52ea85798fa38ee7fc15b958addebdef75962f74a471f91f55611f6da58fa3255afc55b6d7694bde6ea935dd0b3aeeb12bbfebe8c9fa6e3ea788baa6b1c3e6f29715882dc6cdfce6e27f358a9564f13ea67c2d54ebf36dd7b89c25293fa0c71f28f4a6a72967106f77d71384a2b153dfe42954e2415a92eaacb1b9f54ee662f12ebfefcc53202990d5c8aa52a72db67b9aa53c9f73624fa2ab92ac6ee25e3eaebfe04fd57506588dd1f9949accb519a5730db2f2ab3c6275c2ace7c5bed40a668e0ccbad8bb6a74dc86eebe25d26ac496d9e9637557fdf9625fb3ee8fb54cafe15e673321eed65e7a15a73f53725f12d6cd3f29c1)
(br 82
(pk 8 19 0x348f0c42f5154a5b618dfbf8c92dfb8972d131ac157475cde83d33637fd1fdf3862d0502c2f5facc5aff75cacfbf7c6243479922a74a0c67737f796d0332e17898d5d8bbbc9aff10f72f358c52ee253e55fdb804bb2df14ffb517afcc72c1ed513599af11804dae6bb8d9df1ffd62ad8ea26313f5b388d23e4d6a0db93d29cb65c9cdf9c414c5bf32777c35c8280b77c4ffaeb78f73431eafaecbbc227e6497e25f92cbcc462854b8d38afcbfbb1e01b71df538bdbeff0b)
(br 97
(pk 8 29 0x3bf2ca2e793d664b0aba4af989e7f8b73cd632bb2e6518fdab89e0d28422c1cf5bd6e6dff13d0d6420e3757ee17ab8839f94cf6b12d8fd8c8a3961702115ccab529fcb1719048125fea13f3d55099f6a6933f284b2f36a79bee7792d90d75649b192bacce331296a351d29199fc86b3793ee7ff8456b3bb8f53fe5c0389f0666bfc2ef6eb80398ce96294a0fe90598cc96686a8bfd066d21ade2fe2710a7faba63dd727b3d8daced8eba9c91c293cbf912b726cf7cce19c704ba84748223cbdcce337cd2b3298e85082ae2666b22139c7be829c1172ee52a01)
(br 50
(br 169
(pk 8 24 0x3122aff4c4b8c38ff4e8b7ab95466bf77d8e55f4e4e90a43f49af2ddbeebe4ae1a9c32dbae82ca9a5c9a9fae314527d1cb16d046efb8cb2bae7f2ff3dfa519690c5403e4c4874fbbcb553867bb94d66f2217a3d10cb7eb8d4774aab31f509ac4374038d89a804c48ca4e567f169e509e5f58a51cbb21ea322ef211ca82f9e37359ed56cd82795897c3591ebdc84f7c4e25af7cbc2a5a099c7742fa357)
(pk 9 28 0xe33ce522d390e5673293d8af2aaf9aca28a91c7edd97a8c70c552eb3791775d856213fbde175f872154c721b15e52959f11948f4e2efbe7863ab2fd0e54afd52928aa30dd8e1ad0dfa1cbda5dd710dc6f425cabbef6cf386475199e86bb59d55d7592d0099e3a1eb5ddc261bb8c295a93c5e737f65109d1e5c7745b59dd82614b588d53638d452a153e936134a62b0ae3629788e4fdebc119b76e24300acd8af2d8e29c2bd4175d96dcbf0e474b3b8ce29a8f7e6a59c76ea88a285961ee63b01c421a6188ccada9309aa7f7e5ac109db1c01c467b97f7c49003adfbf721d20addbc51f7fae1b89e0b2488decdaeb9d32c977e14b88849e57a7646cf504f30592edca3f1c5615cb92ba12385e1a4d9bafc57a73ddd1a94e0e65d18affbabe5f9eef725d97a9c00e9fa8e56c6c82f2173fa887259cc5fa7e9553931dc6555cafca21526cd3353dd725ae56e132f2e60e799e0a37731d27a4d2fa994abd9c69cb77b26a82dc44c5a00eb79c609d751b1271fe87e2d8ee9589c2f13bf5faa08d0e990cb6998fecb7f1c504d72214f71209d0a454f44283cc13791725d1d98f7178b4e72617f11d197b97108cacaddc57e935143ff))
(br 169
(pk 7 23 0xab548a54c34b6c5b428320e6b1b2a9507e28abb9e4b931914519f2681b23a1ad45b325632f37e7b20b0c00f262f7c318ac98930ee9eeeb121df874cab8ca96e185e552b74229d056af7d65e4836615a30eaa90d641fbc95305bf2cc15656f1795dec757e4728ecab377c13577bd5f54d4f61aaab3191d5ff1008f72b10ffae86b3d4649978e9472ce397)
(br 187
(pk 8 26 0x37a322deee74cb050d599eb9a0ca7b7885eedc2d2a1eaa89c123f5b885059a32a398eaee7bbfb28afc74b6e5f57d0b7887defaeb8c9f55982924ab1369ab8852b200e31b93bef2a70c27be4d658f5fdc47d82316d1ef31c8ffc66d75d26461236341fbae237173cb89645a245b23ae413f69308e3bbdbc9746c6d3c130ee748b88d2b47e459356293c352653a3fb7ae445c11368241f2b3e307e4be24124d3e5cca371d09b349e935d0c55dcde509ed0544f75d1d592b8920a5c771ce8b38c624e2a73e6a4c43742a5993d1cf0df792d28aca459a49ea27f04ecbae5fbd59aaa1926822336addb1c9235f5bdd9eb888b96b92f)
(pk 9 29 0x66c5e6b336394b9a078a9c5a62508743a0b678205e6a02c17192ff0c0214adb9d272ef278dfd562eef6b151868cd2b2b94fb6d64b39471e6cc4f115cf77bb7389ad191e5e2adda5e5611e096fb1c348f28a1414bc282b3c6d944c57732d09b7b59b36260a2f5565731d7389bb2098a54777724cd8e2dc49eef766c76a367f2cb8631247d02149720b6e53b134655718aea2bd4333df30817b9c66951c71f1adc5cd039f9772b3e18b5ef1b11e15777e1c71e2bc1514b39b36d8a47be6b257177501d6f891ccaf057eb22f35f4ad9b26aa03a5d84be953be3dc7ac572332a4965593c992b351ddcafbbba241d13f19602df8e93500a5de8d22742d2eb713549369c5271f88e24851ee0a9d6ebf519fd06aacd827891d0535ae9366965592a8b1532ba236b711b1566326d5bc6d619265e3c95b925dc659c6f2f0ac1f429c6cf427b8655d891ba885788e3b517684f73985349ac57133dbf166e286565fd51cf64e7e6e27a5e861b50b1afdfdd9639849124ba8a1a8fd6e5391d0497e26c795a5973857d7))))))))
(br 180
(br 161
(br 133
(pk 6 14 0x1f49b691a8d63f7e739b97fcc1987bd713affc0f39f562a738f0a6ad3c050fe397e1a0f758c6764e7e9fbcf0201)
(br 221
(pk 9 27 0xfbb18c7725cf5b8962c309bff67992140a94dd976fb9b65d64c979a4b795976ae4633d46489839ff171860a9ae67bba5a8cdf7926873893378a4c977413340ac8cd472cf4ffe609dd6372cf4392ba4cda23984e25a6511bf925e2813c46c17fc40aea4f63944ea498d29962aa3ac50f3b03c464bb78d6c605eb0d7ddfa669d4993e7c059f31c786d8721eb3fb51ec630329ff1eddf1cfd04ea8eb03521d9e9347730d6f42d9abb73a4c3beb0507aa69c02557f8054e31a78dd7eba3a7f98c03d63f6abf9a7fdd9ec7788d75257766b12d02a3b639e9ac749e2a056f4bbf5c5f0c461aa9318d7297bc105f8f078ed042f8e89ee8d46dee498aef7351bef9a3663a267fb06dbb4a60fdfa69f7c0b0b4baa54e130d70c676bb7bb9afa5ece14c2fdde699ee3f109c359afd4b93c5fff73952fd1e36857b717f82aa97fb4dd8773a8567c8f1a459fe694798dc496698fcffeb23ecbc8b8352c8c1a964711e343cf403ab)
(pk 9 34 0x17bab36f09ee15ba3b615a4dc5d61bff8c4d5d480b2e9c4de383c97627853c973e68db34eb938227bd008173b2783d0b14c966eba3ab226f646b9b4859ab5c477683d045c9d8694d4a0489f0b18876b2434574e775ff1b65d64ccd3ee4eeb0fa4dcc77881e4f7ecf8b10d738db05351b024a6549f2e4a8ee1cb88dc8d44e575aefbbb61f02a7c7876e2baafdcea50d6faa3d6b9359a94dd9fe1cb8aec455383d1e2a26b193f27c713ed31146da5a3c554e4b130ecea9c94d6ba5c70c681a36db1d3917538272d2f81b39045f1d7ea7c36a44f31bd00be81d87762c6bb6c734bfca60be1ccba71d278e277ecba547f853193de8373b42a91e8796f13bc257712eb18c5f74b499eaa63cb147f1c3d9d8295d6f4b94c62e2eb49a524f0f8ec173aea0a94d6f7dd261f75aa49eb19f0be42fd58a52f26b3f43d652cf42e4f2ba7d044071a0133)))
(br 133
(pk 7 23 0xd5b8ecd2d8ee6b1526878132b3dc47212d9d2c5102fbb0ac1f0fc680a5feb47826a943d6d86b158c3d2fc2c2fc9a5aec64c089fae41f9a53e34c6ac49f94c00e1e1429cad1f83535d75d89b4a2152956c6010c9dce72676e71db2c0f7afba9407d13b07ccaec021b7e13f1)
(br 159
(pk 8 34 0xb914bfe0a6375ad7bf4a5fabad8567860a9fa506cd0ee9c62259da2c5b7cd5661918eb38a53b173ff6387f0214aeb95c66d3ef8db66acd673b5bca61dc780a7654ffbb54b6864ee5391ca5d583ba51dd76eb15e25fbac1203f71049b5ed856631ddd6c21d828cc890294d6bacebb47985ab2fca992341ee760fc777b5d5d40954e5076ff0a340ac20dd5977ac1daff2a6aec29876c71e5d8ef894af79e5d8f878b1150f1d37723553b639921a324c615769633c7)
(br 181
(pk 7 28 0x76e3e1587d1f98e59dc99e473fe5fb1ffc7a703e94f76bade75d6c83d60480fc2b9317cf77e6120c76b30983c095bcc2c96ac9ae720c761d91d6b84d4acd6ac5f5f9352661632100aed0b)
(br 193
(pk 5 14 0x175febf499b4ff47e23212edf1c5f0243d4eb936a4ddb2a07f8f045bdb4ec2bac396c7)
(br 163
(pk 9 25 0x1440949a0c743e3485faab32ec1b99afd38bfe394c13630d176cc8b7f9f4c531cb2db73822ec176c261a54b7904abec92a28fd8d4ef6a72688d95b4ddccc72383f62855251f836e5a6cfff05382cf2690977c1fbc2a2966ee8fc864cd37f83fbf529d8a50ba4c46bec35a677670a6651da0c3b4f0167a84d621d95272d7c2f04fabacf9752cd2fb454b38255e72af1d44192df1583ec19f1e7c748d610c8f41fb34658bdbab19464baf552b67aeb999e83ff33c8a17ce8764caa698f184adf8bb523b0248f2b4e538138a2db1a4acda93588a8ec10ec567e1606e5731d19fc717c478a518f0817b86dae4da1f603875b7b259aff3987d54d8e63c50a7df7f827ab18ecde8b78d2a06855b59a934797e160facde45373048a57b59aea4dcf8f0452d11968f1c64a9504c774cb7575b36fc11a8aa21a2138d93e4704deeba0db11bb307ec567fb5c926a55cc7e493b0f)
(pk 8 27 0x3aa79d8dc8fceae58d6727ffd523197c63d5b9d4aa703cf5061a32932fc821e4f4a5ce39878d5c82e30c01c3d2c1f9d817d7ddcd7ddb7913ff06ffb01c62f860491c929ae2be6c3b5b61d7d4ef0acffeba3f1eefd73ebf2d9b7025fb240786ff8c52f5606ff97cc56100a3c8fc77166da76551bc49bb812098ab35feaa37278b6eccf7776f121ddee970f81e7553045559b343477c0b3d267bcb6acfd59b341eb2d373a5c3e96d5bd3b4da5f3099474f41a4fe083f1592f8114ce3b0c644ffb6cd302b3191d079d9fa27f1c6da532c77c6342b1999aab2db083e61b35892f904c24f38e4fdb59fdb8a01633be3dc503f3b738c4026107d3fb)))))))
(br 114
(pk 5 16 0x1a09de49f4cf5d2e1e3bb5ef17c7ac69cbc685bbe1371)
(br 174
(pk 6 26 0x1d9252977cd2e67a1a82c532f2d87cda6beb524ac575024359505855390b7d576273e8ba5d75bfc8d7f193529b7d4ddc9a6316863cb92f5219c2c57cff5db88b4d7c1492c2ed)
(br 192
(br 170
(pk 8 29 0x75a0b3fd8ea96bab6388d4b6659c7ade4332714b32af58a90cc93488ed54484559b67b1687d1e3a5b6cf324549ab7978c63b74598bd9ec6f60db631f325e31710c5b76769384f634fa95059921f78c9fbb4d2f6271d3dd76fd459a78ea14a486e664bba70b46e2a270beea8b29e868e907f52db105942ea2f329157af349eb987c74b6fdb531fa2767ca49afd52c3474d36a0fff105625e4f75bc67a32bb13e9dda3b2615d66631efb1bc126bf45a3d803a95db8a5b1890ffb3cd22717c75ce0c82a91d6158dd2b139b1fae19235d454bab6a510c7c432f27e4cc925a0aeff9062325b4ffdf0c54c9f6e1)
(pk 9 31 0x3b05c4be305e13dc87983b38c19376dd777cc48264e355f70256fc091ae2c7ed2d8afa9d0b07926f6660bf8e99ed843b2704aea83f3b59909047dfaff3dcf6326e8309f052976a0d66e1e044e2a2cf03faade8f20ab87b9fe9a16fb984660f6324e0b142e82c1f812b7a94f848d016056417d2271ce09f48db09beeb797935da5b1c34e44521016056137bbbb45e6bdfaadefbb1e04456774076fa91ae2bed342cc27b0f53baf24c1f868c5559e4120c999fd754a80eb53242a1fb4c1a86df515f1bf15bc091ecca5587ac56a555475386413720bdcd78df4f20cb17d8ce24e1ac37883b8f5569b19a4ed30c8354c971f636cbc08fc4ed6f4fbffc80d0fad491b4f1383d956f7fb88dd8cc883e431c1191390ade473d8bd5320c986680e11d34efa6a11fb5bea2be05602f020b5ab057254ced66205cc630f785beacd15f7113b3c47e77ed4eb63c3056674803bb5cc49faf3d7b1f13dd39e9a584a60ed04930f94d6bae49a36d8ae90dbb))
(pk 8 29 0x709b4350b66a94eb9d876b78c9c70ece8c85077964e603a11fa4ee3a7e6377e27e5f66b1b849dd263446d0506b516fe3a4efd6681d0b2de35df47e49668927631990254bfe5a8e3ffb84fa0f52a099c1da4864beff5aa3c1e2a04a950b49a9d6cbf369861f49acc854e5b0792409528b1749dbbe858bd920bf8e0f0c9d77c83529d8c6541f864696f94b3c212f934f99285acc6766e1581aba8ee8f41a9c29863396c31d665fdc8c96dc16318e86a4de47685b357eff19d66cfe22ff8e96c207cc919f8eb3129ff325c2d8e61591b64977dda8596f2f3fccb35c54b7613)))))))
(br 94
(br 146
(br 176
(pk 8 34 0xe65a7d1a7cd1b2afd27d5c4fc07cd1e7a150f232a6ce6375a0dd7c927fbf53b4d8ceeb87204a7c86b12baabd8ee36ddf3ddda522bcef83f76552921b34920607c4fa81e201c9876aa71c0d8c57aeddf24a890cc6ff0164d0d708f2a3e98e0efd92606ff21a8fe82e0e49ae2e9e434f9eb2c277b09fffac9485c93aee0f47f30ab0365830edfeb7a952657803bac1efd7b643dabc545727715291a4ddf479e93506ebebb31bad672483db40a659b8f86af07ea675795319b40975c6e4e01c18c8dbfe192b24e639640eb232aaeb89bca6d66cc63766bfd07eced2b8c664d29f5bdd755215280d94ec13e5eb19aeb95d4eaacaa94bf642048ca95d6ffbb01359ca1485d57fcca6e8f4faee883e03932c89f99ededd11)
(pk 8 35 0x7b49951952bb41ae372bb9293c119ecef93b0adb1c2f753e964dcb9ee0c83e65ddc93e935bd54d24d927ae7bb52ecdc9e3a336d026f9a7e5d745e4490c75edb443b3d612a7c66732ac524a943beb550a36ad49726a53df111a97bad444e3aaaa96a682bbfe06db9a5ffa0c94a5b1526b5eb82692bf1c0ab8d9759bdc700e0878f5fe4bbbf2d9a0a0f4984eae0f707c1971988c3575f4192565755e1da4cdae182ec636945568f555bdbea64b6ae5c426b1652787c758c63ff40e8fde32e4ce04807a9ad54a316e97806e1877d8d4ae64f1d5bd4076d6a60ac25dbb1c3495aecd2bdc74d))
(br 170
(br 164
(pk 6 17 0x191b9905aae2fbbf526831573825525c46e707c62ed55ce0c786ef504bc69c36f12f0658c4775bfc545e2e2592d1)
(br 180
(pk 8 27 0x770ea931862ff717abb419bd7157276233fd34e3263a1f539e9784f7b2b257760ba5795d71814acbdd72da4dda5a1d9fea247f2c54bc57ddaf0aa486648c7755d829ffcadd72721e7c09d8c766d17713219e760fcbd529f0faec6429e5451e1f4986429e6eca34e2f07f88a366beed3d4e575423d9d8b53e43f1268c57622a4dd7052c9291b62727ad4759e764d5d57695a8a7d265e2ee33459fe7f8c6321ae36b25158fa40b236ebcb18c2aecf7710529f948c7e4ed9318dcd84aa4f654ff833def25589d0ea31da2b325062a31b0926aa5db662cc148e7dbc8b3f654f6c25523f5f75576730a5495526fd41acd8cc92c1294ffa29584ec647b68ee970ed6ca376932683b3df3cbc1fe6737a0ff11d0f)
(br 192
(pk 8 32 0x1da59a95b1d62bb110fb15ee1f528811d894c91158fb13d6dbf5e109f2926f28ac134a3cf5076a9831534f9208db11c46431149bfe59664567865daae41bee5b6cf4addaaaff9f27d4fcc1052c94e19a6abecf799495c4519a9d265e3d8ed06c6bb0c95f252b32cd8d26bb0fc3b611288d4e2a2e3a50659c112bc2657b88dcc062d76b3c6e2a64a9dfebb2bc5e84033af9e7b95e9488d76a319bac3c2f07dd4555991d1)
(pk 9 24 0x152ae7efc96d52ff7d4e423d4d4a14bfd158b89ab1ce189494979f0cf86651e2529f985e9b0a52b386f52cc4e5b7ddfa2fa2aa2efc8781e8b1362a7d2945c030f198534614c17538ec4d7a7c0bfce1aa8941ee97bb81aa948b51d9c7b7aa5991b7acf7101a3c1ae95a8a3f2ec8c3713a3d477311aa4864f15019352bfd5076496030bd4bc4b62705d9ef86437dc068f4acc95ca94b6eb9fe5e76a222150f16f685333c3e7c13f3fc81eaf5d8aa8aa9e49cf3fe5b1bbb5080327fede1628656c32af3c39e02cc0cb157c13ecd8bdaa5163cface833b46e2c7b33251fdca31e8cbad764595f59c4bcc252afea6181f2b35d9eaa95f22c3cf6322775b3c55f8fc7381d4eca8327bac4e47e6442360d56393f1d8cee90db2bd2d54c907d2cdc4e7bcf75936337e67c8e081d799beea6960f38775))))
(br 98
(pk 9 29 0x76179e145945c34f91fc780b54b8d90efc66bcb35a21c9a3bb2672c8a88a42a760445524619c76664395f2b5b5750da5e42272bded0e1c31d679dbdee2368bc163c3ec6ca2f749b5816a62be82df777c0ad1f90bde03ff01609cfaa4ff75aec49c3f14f8299c7f9d84e9a7a932bc1441c3818767deff188844b861311539afd6dd21cad23c9a33dd3d18805c354867ba8e19109ca6337bc3d879c8291c1d96e7fdd62acdc31980d814ac7a295488c39e3fb8e180477c41af3b1187230165d5bb691ecae23391c17b46517bf4f44cd78525bce4022335f11de31136dae302671763c064d90ea623f87b2b5c76d90359c939ad66c02fa13cc64375dd669735d5c56f2da4c549f83e3388c9cba6649dd9779e31d98c9032e80c9e84461c920ac21ef64de21d541d9b89c05a0d8d527aca23747b7500d5a55f3a44fd2769286a0e55a43151891ad7539c4063100cc29a0a2f21cecb51dbda1cd7ba4a9490070e464395f21eea4f156d7dc179ddb95a3b2ec38bd1f93c55f708d985f9e5ae57c31dd47e57aec5406cd88a0d5bc4631db091fa4d9c2275cc6f25)
(br 164
(pk 0 0 0x0)
(br 186
(br 58
(br 192
(pk 6 22 0xdb5cb2a3d062ae705e6e9eb6390926ab5c4664a9cf606422f6d3db3431d84f73e2166a0f88c7267124ad53e2ff18f76a27735cb093b73c53fb3c667acf7fe0f)
(pk 9 34 0x2976f296a296d76c57c307eb3bae54dabe4d363e365ae69266d13f55936e93e54e94920c6df721407dd16bffac2f75f11265eae3ae08bdd752cac95a4c724acf36b94e46173cd9c95e7a5a7c1ffb3d96b82e8152a7c9a54d26642f28b8fb0bd25d75da949a5919669254a149c2f2eb2994810a1d7af085f442f9fa4649aa53dc9926392d7e222fac2a85e496dc2593acd9e2a4fdc49a71a55120c98eac95cb219ad525dd2b8af267a3a5e36874bd4a5b0fb73883c4e64b5fb4475a9845ac67f818a71099bef982f67fd1e5b318cff62f571cf4087dd6173253e2b662cff82ec6640276878b79bac81f45ccaeeb8334f4fa89f6487fc7ba8f84ff516d1e5ee55ec9ccda0a3c85b1d720f4f9921f759ea9ee82ac64f68132465cc01c1eb90f89dedd7032de0079323c852e88b4c92cd3c1f11ade2ff089e45192f7529ed6cbbd6678787f49a440b28dc85d64f16b3c4507818c806ee1ce20a11946ff7a8cc0c66f919a48e32623b24335a23ca48cad9642f2a5ad9fb3c969bc2bbfd3e0f09c39058c149a6bd673090bc66eb891))
(br 66
(pk 8 26 0x1467f9e1229ae4b228e88fda0bec41bfc77b4c9462ab5e1a84597039aae32125be28aab3b7734b61231b237d61169cdb82362dcbcc278c151329959b15769849edba3c08d90a5c5c0e6dcd7bfe9c9a539bde4e642a5028bdecc6835526c73b3bd3876e11b5e2dca90dc68c7b2aa571904e7c65cb72126d0e1319570267b90c856f75cb633e4de3ca0fb6a6b388e7486f4926b346d11e34e79a21fe635990dfae6f727dba9c4562379086e3d7dbffa1e0cb7a8aeaa1bff96f479541a949a3a1f3248326338f506416338c29fa3db75b3fc0bec67416a53269c6317818c72e7b1deb1352e94bff896e2a571333c63875d8e9b5d684b705d951ebb019a43e2349872eb8753908ea94c897a7353831788c8dd)
(pk 9 28 0x4982692050925f6e96c24b7f6377d4c854e6bceb5dae54a49827b4166a7d27e4825a7bed24cb622ce931fb13bc80c3e4d4c3c422c3c8e29edc0fa26bdc5b4f282a77113a949a88e2d76ac87c066453d18143c3e22f236db918f724bded4c2902b8f935e2dc13a5347d113c2a3411148d8177d28879084d80d76fd7841af91b13411119459c6599f28d653c6e28ffaecff4f32486c559c4eebe148dd6446587c0feb06e1773b3b3dfa968292f30e05f058c6da0c832641efb3c3eff24bac472e4124963e4653c6ef76e6815c98d531ef73b74a6a88ace416bc83462790e3624a6a13f9aa96c9263238f36e2e1f259ee1ba13d5155258bc3801f24b83fa249076e6bd3eae5ba1fb479824f05188a8052e46133d8bc54060119714f8296ec806322f057b59c9235e2eed5505e8db42d22bb2ed519bc0126bcb3af324f771152696ddb4ef51469f509acc38567ccf0f528564c876496c9a5dbdade54d9e7a06972dc743e0f0de1de4aa542b9e974b07c0d8c17dba5d26f7c46375414c141a9de49a87c5428848dd)))
(pk 9 35 0x4c533f52a837ddcd7655eb7f9773c3345be1a14fa2b27c3a952eb3a724951831907761d9aeb02fadacb9744c6240e9eff0081206a539bc210c3dd388bb9506e64f875292aeccae24dacd4a4feb271cc2b66ff552681201039f820189eea029a6c4de527c39065c62bb27511702bc0d67aa2985c25ebe81c3ef22bc824f6f2eaef9bef0e9724e0419dd99556e91f66cd0fac42e837ea7c3e612a7bf4fd96278fd214caf58a5bf5787cbef0e27a2cefbf513053205742f814fa946366f58967ed57dd3f0e33b5820118fb2d4599b4a8dc6daa9c55e61b31ca98c56f529345bdfac3a075518a94f7b527819b9fb5be1c9a311f38f5b3544a62ec3a9575ffa7069298f47c279a5d7761f5d5d741819d79a6320fdd6f874b83fc4764c3c996eb3cd2fbb35da4e932baea7b0e4991a95cc743c3d7f1825a668044f64146f))))))
(br 70
(br 146
(pk 8 33 0xe193dd68308eecf49a81dfa1378c47094ce691175f4b806056d13f157ff3a6b90fb1c6e9375bdbff9e0c83efb3f0179e7c4d6b1470536bf4d71f75207f796f1c59a01d6f0ff388eff2243a6cf63681ab9c42a835d5b5954acd17ad5fe62478dd949b3486ffa0d73311e6d4f9a59576b50f95d35ff9b09d77da09e1cc657050ce0decc85bc9c9b0fbfd3e548c5d4a8dcae9f3595ef69ae858288ea9060343bacaebb7a0ddef9cf43e325bc9c71036ee67e2633ad718cbdd09c2357878fec243f1c78d5d54eb6d5db8aead742d407119fc67048731b8e0a74e73792fab)
(br 170
(pk 8 28 0x3c8f29f27ecc83192ae660ab4f59725c8d45ceba95a5e6929cf7da5d4bc9437e23b5efe26311828cd8a13f9349eaec5f6e17a9d6ffaf7e783f3d5db145e4f8db190fa9f66a32ee725c8c0d454d611c886ed78b1c47e325e9cd2fd5d54754d8ee26911cc21078db9167d30a3c4a22ba80c47cf0be88cbac3c050f3a17b9dfc833f8143ec85a958cb15ce9a066d443c5661f7b75c0c2b76256061e21df53531195f1f56391f6e2d8bc06bb75dce2beba87d6632272dc3d34232ee38aed472a27416d8eff75aa9e93d942a1e37a7007e5ec70dfc74882c781c65da05637b72d2c4213e80d68e5bf2273d2bd9b022aed08c8a52aa3ea2c6e3c35729accf2b8a9e8dc9e6b250cdb88f235b99846389558e1f061c0ae3ab)
(br 158
(pk 4 9 0x166ed9777d0391241859a4fe4d)
(br 164
(pk 6 23 0x216b35917bdf8d0b1290919cfe70f9cda23e9ee88ad03edbfd23c47ddbfc6711875a9b7be0575b34859eb37b40f6b8ba5e623ad58456ac659e3a57ca11ad76aedcf32e0141)
(pk 9 35 0x9fc681c19c8c20e3c297b6a04dc8f4f15b26d1365dc0319d9955e9d7c3d7d2368b4e5db482acd7d981dd7cd26d19d4e6bcd8d7a2bfd20c5e03ba00dcf772853223b0e739246711cde3892a091bc270d45754fa9e1c533b53eaeb3a8c876975f01aa2bf273998579191c81ff4cd04fc443eb0315f764171633d18d98e85d93e64818061c29c2c03e28ad08afb3fb21fe3e978ca70eebaecc611c31d15b0915fb29a106f36694b28af4ecf5d48b62c7daa1289bf402ebf0e0a705c30cc8e3a3159f63f83d66d084cfa5367f65677b518af047f41255d426e1e9f020a496121cfa47d2508f6457551d75a8c66b29f2314efa50567d92581055d5d790b5d2e90e670319bb47433d900991f6334fbc8824a7a85fa31d913e064707d06ec19f384dd61f795140ecda70853e5781bde2e1c9f515287d76ba82b170b1d24b08c4028901588943c2edc2165ddb6d66dc9acfcd7de33f888ce1bcb36eed22449f18cecff9c0275e23a0dae045b4a68ac31c46f19d7a8aeac088e4942e5c13db984da4911eacd4dab050f)))))
(br 58
(br 226
(br 187
(pk 8 29 0x16a46a132107b3c833e2f4ad9aef9250b193f88c6100a4d723227052bbfb5ab8e748b1e09d8938b335ce9fb20073d07887774e1269e575c77b13adee74124b6815cf44cd65ce2a0405a8ebb71268cd42767aed3f6038cfb2af39fb427cd09cea160ff1c8200aed80ecd11b0d98ee3b3c84c9593b09d759b6f093cf33f35ececbccf2de185e193d9c46ed0449f34970b41bda4c436659f1e88bacf3aec32171cedc545ce57a958b0e8aeb367939dfc5b8e8fcaf52a7e4a2bb89b8439cec9cc342c407712bcc866d61c06632fa49519ebcdc47d821325dbcf2ae2b936e19d731553b07968da70eac62d0ef406cfc6262cbcfa2ee5af1414bb562dad)
(br 115
(pk 8 27 0xf9359fabfc4626d3246debade827d3be61972071dc134fa9cf29fed8b0ecbdfaade4d826923ab30e7159dae02ce2a237c2c0f7080fb697584ef9beec4391e2c03b25defa92ee12c724f38617b0317aece108f161f079392fab24c9f19b3ecc477ea83e3a3c0eccae02cd285acb9d76b7c3861827f79556d3c92904062f62bda7e4583c6230a68deb5c43f39b505c74b9c370967161c30f95ab57823930a38fe4b436bfaebcad73ea9dece3ce5045a9709a1dabad)
(pk 9 28 0x7171c0375966d572b7c389cd8f9a7ba2127c7971dd6492650b38f6b827e3ce4b978063b7b17dd2d5b1c075a019c6b58ab90c6deb504ac2bad4b6d00d84023bc5ab47e1d652643b0f11873545750b73b162b477897985664e24e1bab69c1eeff5c528f446b51de7dd756c389d741e0118b9d121c7eb872d3890622f676224abc41e85ac979d75a6d279bdefac9fd5f5289c3eb2cd01aceff4924058b47771d6f42d75ce8271d75b42817873d89ec2cd1eb9f046201209692de90f74141eaf2b56415d72241e37eac43b6a5d7415c741708da57b8e3b050ecde9abb1c45e6e9700f3d3e369d21c93ec2fb5c4399b3d9aeb8c476a3b09c45e9a7b3230a1c9c492d075f9c8e2d9eb94bad4027a822d43d69ec1f62cbf1c2324eb4292cc5f7c87b342d26310f906e11b466a9a7b7fa41eba4d18b01e7d9e0ad5b34022d1bd5ec9)))
(br 238
(pk 9 33 0x9bce178136f7b00eb462b90094e541342d74e7c517913763bf0e46071656eb7c2c9aaef6813b1c0e9f057b56d2a738b136d5268fc466d711d67b296c62bb5a89c15ed4f6e18d7576caf7e2c54639f546f27f1135f1fc275a232eb6b3f00dae568db7406ef88ddaa37930943929c4b4474b85a1e821384b6e21c0633e4b63e99fea6bcb3f7a8c634f80cdb0ae653e691d51c18e9207f244276d3c8236a032d995dcb8b382877315f896f54d20810196b2f048d462bb599a42e4a2ee9f2dcbc5a6bfec2735b3d94d79b4fa7a3126a0c8b35f5576d12ef9c09b1efaa37bedec8b2e97320ac77f2dc14764ced25704d7c62a2b2e24d1691c13c1ad044332e6d82ad1773f96c9ae3e38c5f3a16f66f1ce34e2c0647898f42755ceebde239d2331d00613baae249e89c874db25bed749976460f6ac73ff889bc0fe3a0a16e1)
(br 262
(br 169
(pk 8 36 0x10984d69f51ce36789d6a7d11c26b5d2c64f52124d466da96df5248b447098afbb41fb8ae59e3ac63aea4d72cf42173ecb35b70562e38db4f90606cf613b4cd4bbce1d276b5759743f1d4b3092db5c92bb5cbc18e3a1f2e550790b46cf524a0d3ea3ad709b8470d57161283c5ab796db89af925df09bb58b2dee18fc4d55078b40b22503ac8e7965bf88e888cc2b64f52e899c6a20f01667f1c71e3cf9ce1d3b321d8c217ba19f2eb1d71c1e02c941dbae11c338403bab31d3d11c58cf08af544ec75c7d8cf7b3b49b8ae4bc020ed6c05805ce372d871ea29429b44ecf2d8e9f66afa94932b257c721cfaf25d2f2509ded4bd70bc4e84ec57dda2ce5c7e6502c02f9c036e078b4dbab092c26f2ddabad)
(br 115
(pk 9 33 0x31c613847d41212386ed732eda3353d4a988e490c3048c1e3e99ac84c890c23b1f0249597682c230a258a64836ecb845db0bc9b5cc4b7507ecf27dcf0db7726019e1a4c5ec24611840c9c77cef9cf68266a593a3843e1dcdda2f5c8eeb518adeaa18ea3079ebc492a27f26912e72d0c3ed9e64bae2d2db9cde1c5640dd71f79cc249a0f24bbe2f16c3c7e00c031f58422f3f70e2d3244f039c45b6e02c786708b4841eca82fd49a36ed70c400f3f88789d2e43f3862e108dfc755427b2238cf8e598959554d2491991268abbec1ec501681d6b8de5d97b8c710bd9137ec0bbff300d66a9b4665927c596beac3be5e49b71bca2256d24c8b2bb4ed0328969e6568fc05b16d59c26173850f61f3840c8201d6f1502b24fc9a2bacd6426bb2700dc626c982b0825ba2f59e715fbeaa02dc712b870f89cfeba8fc3d8b31794b26f18ad719f2e872d6ad5e62dabad)
(pk 9 24 0x105cfc4274d17912bb3a5e4645db0fb389d8c21f1d5a8978307e4e07e5e30a2572cf1db2412b8428af21d87891199c7165d4d1c214e2a992487ef8e14bdd9df3350ed12da0613260f13d65d76e73f82a3f0164d224b45dc38ee071b6d703902b891593b30947e02d039eed70ed34f6af0ddb4e916924de1c2c9d5903b575a0b42833b397bae8343b8ab5edcf6e4185b2e11846af38462558244d1b3315f66935b8ecb3bb21d04e338444b39711ece59c1f64148297ade3bac3b25db92e5d62d584c870f3d05af70e6d5bc2744cf1f24cbc2d30b169a709c7384c96c76ac5e9e71ba192766f1d56876e38b4b62db0367b56589bc23c075ae0fc70f3ae9c72f38a07ad1ecec5ae36fd6b717b16762d0b73ca98120fc966f3244747e00fad2c622d615ae02dab739d738477c71dd5a8906f3ae7a1e424907e1f26b9cec83c71ecedda5b0f8ee18e8fd8b2385b9dc100e2be0ecdee770b56610a019f)))
(br 152
(pk 7 24 0x663bfcb6a53688a5bca0742c5fce7df6152f1b84d2d5564a2bb708573cb608c0d081f9336b247b03551952bca4845eb3fce19f0082a8b0f24c54b2465b6b528aa540e54cf775cc2078f9b40feb0a1097f28d1681c1eefb167a913b08f56386d73bee7195547e02d0b7683d6bb565aad)
(br 114
(pk 4 8 0x154f8780c5dcfe962261)
(br 164
(pk 5 19 0xcb6a4c02efaed1f96c31d03added9a134396f0b3d45abae7)
(br 88
(pk 7 20 0x759db8f045e270ed04af0f04cc9af349fc3ecff30c2ae30f334a7c1f578f5c70f9f506391c61bb0ee95ce27e26fae8fc2856c2fef2faa571c058feaf297ad3e7a9edc639bec0e66879181e74a559e2ce1)
(br 186
(pk 9 29 0xaa7a6d18ca8ae6d67b16a9a0d942cdeb3d2c01d8d4e31e81f636ad9ee8882543f1b5924107ed5f9352bb4552fb5009d67597dc8daebbb1534b5aa56a75caef8e7b7fa7d03bb5e41e3878b230faf2dacc72a6c5ae45426ba0f0ad3b340fa266c2cc9eb9440a97c72a6a50b6f358dd64e003e81138cd5df1295376a4dc75292b11a159cffa74f990a93c747f97f59ad454a373685fceb530baeca1ecf966197a3ae7ffecc907bf50b8cdccc94189b9f5668ca9c43663a57ff6792be71bbdb63a95e1270579e3c023db9e89257526d8e9f5b070ad59a55d6cfbb031086d8196c0227bad9ffe2bb69da3df7667b3a289387847078c5a24ee396cc98a2732474bd8e1c3e93e2b854ccd476a6f57d27dff2c8493ee1a2d66f7bb40fa3b711ddf20b19af2dfcb9cfe612d)
(pk 8 23 0x105cc1e7b9f3d59465824aa211984f64f276113f32eb39e68be087c19b34f8c7745e0f0fb9818061f85c38f7165d185feb3ec6164908c8289d9a2f07dd813b0b343e70d8b9fb84035d3dabcf4463d65516788ffdd601dd8f4063e5d88d7ff9f7c87129c20581e7d5dbc988e380d6f0e77cf6c20315f9e2f5b80b05e07bb42c71e1d771443b2470955512d38c79c2141e3cb18d9f82912a169f3d4fa3351bccb27e09d684612821f6b8c5e3916b30f8afaeb9c31ddf42c7b01f7c9202d80e0f18f16739c33240595eb9529241e822fbb628cade1d2db40201e8b41b777c926bc05a16a33fbde134b2d)))))))))
(br 226
(br 46
(br 164
(pk 6 18 0x1f50544654ed14f5357c4e321f1dc40671ff0c75a85ee24639f1e5ddf412510968852b1339e16bab7bee87)
(br 163
(pk 5 19 0x1554595da226d379c368a137b5ae1bc464a7d42d05ab16b9dc7)
(br 114
(pk 4 13 0x27f39fc1e1359c4eb542c477dc9a4959)
(br 158
(pk 3 5 0x3f9c377df426ed)
(br 146
(pk 7 25 0x13bad6f4e4e1866babb7f861270f83e072c70d3f7fad4672dd7ec870e3dcb2f0ae8a7f84cde5d976588ca9bd4a35d099886f7a7380c75fc23f7892b36ba162bd77f71ece93caf138deda732dfce440c957bfc9c8632493688c3a692f04231d4a78e150f)
(pk 9 29 0x21cfe23711d3d63693bb56487ba649046481bace7759d9d6893de038e12153b82c1561cd85e863d8bd9a74ad484980ff0d4eeb89c6254920f410ed924ba1dd9284492235900c0e0190cc98ac335f71da946249256117a2b4d38bd93d5ddef07934faf2b33e09efe9129cfa0545663aaa36719e65baea73ddd3b00825f6f4b527c10cb449ec96f53a4c84c89fabd0b19c38772e0f0940ffc7faea5c3833ff647f5d18c9baec57bd2e00d1b887a113b0193d4a5d2f38d2c930e2e97cb929743c4f26c119a2c3d5251fbb57551192bd6a0f11ce966dae11857da80c97ff3ff14879f36c10c97fb9e1eecff310cb9cec51ca4232525cb87bcbc1188e9781daee1c8e3c60505fce7f2e243c1a4d443b3699422532e1973834b27a8a2b3fd384624c7923a74b970b90a0b3df9b13ece4a7a459fdea0cbd92a8b881aa7d15b8c9311879c5ed6222b9c9e4da7c623b03cbc854725c5da9bdeca71998769bc700f0bc948cab0d423ebe11f384bb6c9e12a2c7fd14a3961308fbe8aca771079904ec9d95e6d3a4666f))))))
(br 22
(br 133
(pk 6 20 0xc59d9ea0dd75d8cc39c797024876138d26378b414061ce53c739e2c85bc2697ebca5a3dee13aebdf4984f9a730a5e17a1dc20ec28785bab)
(br 187
(pk 7 24 0x7afeb227a8cb1c382e738f4671dceba4a4d73ae4be470d81a70098b1289d4ae3875d2445acb13fa370802f5198705018ede546e3f3847d7179ea013a5475a9c68251c08ce333d22e5cca71ed4c5bd5aee74b9c68a2b67a1d06b47a87b562d00661a8b3cedab08cbc1da4cab4181a142c9a12fdcaf07829ce92331692dc26d3a55a6f)
(pk 9 28 0x3de5559b989d9e37ac8e87a5fefc58cc308bf929dc671094f6cfa2876147a27423c92bd43cb692ab608045a4b84a3990e894e5feb414c24d2b4deb5f161bf9c5a7a81bf9d265d33526a6ee339a991d3908fbe4a6d413a4eba68a52587169d8bb26971184b0ead16e04c5a1dc64459d5b05a9c6ec2b3a4c911c3e832eed437e2550afd2ac3911d0eecc9441258ac9a3359e38da76f1c6f0f08b3b5d29c1791b9b8e379d245672122d9e0a4d24a09286720382f8b07364672c217f6685dedd72bc15d64d73559c1fab0203cb653d192fe0319c38de9771d813d5ab75a083c15c209e19f72f02ba02d0b7dcda4d5ae21fac06f78b21d2c80e0f03dea9722bad38eacad00b0acc91d87f9ceb2d08c3270c3934e9499fc66b341992ad38c8be3846f2822d6adc75d42fad0a08a203c3b45478cde546827a83c6f6ace1448874f591bcd60abacd3f8b4da8368a7186f59c5b56af9f)))
(br 164
(pk 6 23 0x2af3b3c15faff7dc754433046499c254117a1603e211d14263480ee803238705efbdf39df719ec8ffaa8773a16bad148427943ae3bd38ac9776ac02712d)
(br 114
(pk 1 0 0x23)
(br 163
(pk 5 16 0x36a4dece362ddaef9352ce937a16826116b9dc7)
(pk 9 35 0x2bdfe59def053e42cf73a883df78ee270b350b9777d7524baf84cfe3d6cb4539e5870c16d026441e337bcfb744938f269a0765e71e0bae75e293644752c171c8c2c96c720abc3b5aff8c226858b33b3790c6149208784e9a4a3be0bc54de54d44ece1b26bdecaf3e9c3139b716208189dfe960544c87763b545229f08e789c020744d2d9a0993b3d3f04d223baf864a32d0661a4d3f67fc1ac960b53734facd1b9cb33fa0908054ab29f230a93cff4ff359bae9682d463db2b136805f4ec2701f1007555e01a0b8c20a8c4ce1fb2125978d6fe24d91c25c6275d54720be8faf42a67190a8ed06b33d4a5474b19c0d3f7470cf55470cf4bc9a7eaab63b5328aba069cb450dccf2103b2157fe0327067cd9d7100c44d5598aabcbab394102b5b203785edbf4b3d3e437688c8ac8aba9af4e4d72c22753238b0af7d511d8ebb27ab8b86f6bb6573888e7d6e22bdc5760bfb17be955070267d91d23363bb5c6baf1cd14f500a59ea0803b2fbae8eb3c02965e6666e5abbaea00eb79564d7b0e44532bf8ebeeaaf0d9c978176880ec6cd788c3ff3e2d3968a4b7688cfef52cbd38601a24b2ddc45c770c387a9fd9e0175f51c3b8eed2d))))))
(br 164
(pk 6 22 0x1769f7ff1cdaf6cd515d16b9c31c2685c15dac8bbbbe2d7dc0abbcfc83c4677b66aea584c230b11b9cb5c6384b3a27738ddef8984b1abae0afb912e3eac158969fc3a07)
(br 192
(pk 6 26 0xf65725097cb3dcd6693829f5133f0f2deea41239e432ff27a9526cf1176631a17307c1479ebe8257307c12f0b6bb7f9e83df58d4d7a72f26679d5f1dc5ce2d4b03c6384d750b)
(br 46
(br 158
(pk 6 37 0xfa0bb571f96c0977ffd76cd1973bdbb4d7def410c7456b5de4e3a1cd6ca4f790c73dc159dd7a07323676ebb742c0ac44fe239242637b4526b6db0261)
(br 114
(pk 5 18 0x1c7052695e3218e1342dce73f17b309c2031111cfe4915e037ddc723)
(br 180
(pk 8 28 0x21fb52b75e8cf7a9d1e2a87ba42f202f8f5127aabebdeddcc24f59447e737d59baf154562f26aee099fc43effd3b6d9cd9f811d7a111767184913e4ca9618c8d7d8f7ff0fc11edce0852eece7f9d9ed6ccf43257fa7d03bcc102b653d7857551739e58c2f7dd039c373b5f1947946764b59c55cf4e53f126a1ecd78e1d9fe2f0518c126aedd6e24e76e8a11f45edd74f9534ad74650e761ff2f8fda7ab281d6b8cc028ad05ea5d83f219af8c412ae9b4ededdf2a68fd0e2ab5d3e8ad7544ac8cda29f503b9ddafa4656c71d9e8e935ef41e3945754100815bb5f4aeb3463e2eb68a1e13)
(br 218
(pk 3 3 0x1587dd6e1)
(br 174
(pk 8 28 0x4f7088eed4a11272d8dbc462b7858ebae1ff3097968a0acf3e9ec272eb849e01873dcb53bc8bc43928fa160be78ff870f9c246f792b159aeb9b4b1c4e85953319d9544c966621c06709efb9a0da289c297bc47640fbdf7e072ef8eeb0544b6d85d91bbee2b78a87d9e2f36984770e42a70c742c2959da29fd7427159760ae28321d3c31cfaf2cf4d3c9c2875d5bea8fcebdc745654c661340eb2f5)
(pk 9 37 0x129fabfc291641ee1768159844b5505129d83c0ac31cb3da8b3e9d2fb8317095d55d651bd40a1e71876fab2465b31a242fcf269bc09893640add60f68ae159df738c31cfa70c47bbb984a3f3ae0712c8dd78a2763309426223345bee940984863a3f40e719f4e19f49d7d9ab6d88919b1b7140eeb30951d674e5a2aea149fe2b0efc8c70493c0b8e018ec768359b01c01c751ee6bb9f51129ef3ed45c465f0d4a9f04dba51366a1db8c610f3d5754563340e27d5638448c22cebecc61f35290b3c4dbdabbe8e6e9c08743c25ba8297194bc413befc3513d8fa46ca70d677926a0b033e3d38c66f508f66bc71fc9e9238cc2275d4067a8cd03a7df752dd5908cfee38ed6466e100ad6f0fbd85cf676227a150fdd865b2610251f93ff83eff114611d931c454793a79edfe30abcebc9ae366aeb18deceb85662f4179130764a0101bbe494138466b255191840ce189c754a3b9763e8fc4ce3ad8e65dd4afa05630b8cf3c5b6d158e9c081dc4d74f59e014165b309448529f5d4e1bc9fda290caf1141119c68adb6cfb03be92ea0ff2f0a484ed765780c1e3fa78e982ba9c24a8976a2b19b6846ef98c4aba9f0a492232e1c1bdc243b00e1d121340f0b))))))
(pk 8 35 0x1c22ebdcb0af7fa692f9dc22319875e9ece1449ff763883970daaed9e433181c38f43cbada15c4d2def7dc468ac864a3d899363bb9925753688c869f7f9c36068c7a5e858b3c4af3842eba963b2a94e37faec57f8e5bed7272d15c7b713f71aa3282d766489c67c7733de7934e67db377cf6622a6299c1e0338bfadecd4fa16d142696235d82010fd79d75605a29bbdd0aff1c46b5c881e01d58da377b3790b2d))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal hs ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1.result

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
-- Credit: @wholien
-- The earlier proof on main is credited above. The search here was independent.
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
The branching certificate has 32798 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
def forceBlue17 (M d b : Nat) : Nat :=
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
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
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
def twoBlue17At (M u b d : Nat) : Nat :=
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
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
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
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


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
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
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

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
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

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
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

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x10028000500000000000000000000000000000000, 0x10110000045554001a01000000015540000000000000000000) :=
  (br 114
(br 186
(br 92
(br 124
(k 6 9 0x2c21f9614b6b6209330c6ccc39a6308558e69ee143184635b139a6990a1562366182ad6d354912f41d654c9308f1f6558244fb0479567b9aa2ca09b5b4bd23e1612d67d8698521948503dc610a4812dccd)
(br 89
(k 8 13 0x354790d096e488c78658f22441ce3c89177d5903d96e17b39cd54656d14318b30e644645652dc1325b9cd2cacc86856d564165664ac8fa196c28ba0c318534cb71a50ba156149960b730c1e46159932d591d226aba1fe0fab28879963562bec69431191b95b5611cd2da4281a5584e6b323f8b085d1ee8ca3e322584e6aca2b20931259902ac9312485043cab6647508f89742c14d0f1e4cb2dc24c4651f0615995ecc39fe196879aa6686343bec7ada2641df63d6d1f5593621a650c1fd1b034cb72ad59244bd)
(k 8 12 0x91775cd0488792ac76ada0dcada48ab211f1961ce32cab0cb3b5cd66446c15364ce721e65843ccb1e469018643a3eae8186cb8c25e9d21961f6488488796e432d990b39963483bcc38c21de409d2c2839cd10d998e8586395911f39cd305ccbf2ac5ccff46c61c6345a8668d0ada4895638235e2c67d956ac8b68cd464d515d17a74a7e17a0bd695b30b9a7e0d362ce70a42f44d89218617a34c6196ea1849861cd32dc2c253c9330c10a5b8c7926b9862c91099122ac97a8d8e90990e96c409713416e3f8faae8cd01a8fa76b321da1ce1433347696e4d81a44525c7932ceb)))
(br 76
(k 8 16 0x7b97a17aa19ba0559a60b295636b826eb321cd0d25e82cd991aa2f47d0b0a320c75840c75848502dce7464748cafc8c20c59ad39d196c40af2141ce42956e6b3211130c1568898e0ab39c39c88a322e8598bd063b32888688bd50c852442142e830c6b194690ab15e18e62c3587f2dc444c59223a42221a21cb9a705991f4dd65401d7e5850f68fa17ac2aba2c2222c29c9031ceb1fe598b0a864881fee596650c6583fcb30b332cbfbda31a39d610cb057b6688b0acc9baac8d0816624b426a8658b51aa368122599ce46c1ce8f9960d8b164287d0c25b9ba0912ace487d17a1d7724d59b90878ff4448dbce0cb43d4b0ab3921f446c91704b306e8bd2dc39c156c98fa2f4d53ec196c782cd8f5dc758dd50d590d50c33740f77251b0739ba3f8d89b90d30f7355c961cbd3e56d)
(br 94
(k 7 13 0x658d20924782ad8f34a19e30a8604d9f634c7685f64c3550f0678ab26c5996e05b9112ccab1da0c29612ccb71aad289206d26c598d24883759519a2de06e8b30d5c10dd1663882fcab1b43ec6e82dd6d2cc870cf16661d8b46c1645f87b8b58932fd8705d614d5244f916b1b551c0c24d9020d2ca830ab23627241a5cd0810d219e3084b833ca7b5a30b92e0818451c6972425c59c6eb620a38fe678dd185c12c2ca8e083bc611fd591f4e9)
(k 8 12 0x6788f9861863e424c464cf5ccb294e1591f2429652ac0c329e539d603c94e4787f865cff30c6148799e59ab288857cb09662fea7867850ccf26c0852acf72cd7316b12e177584f747c16b2be8fa367c8b58852ca18523c30abd96527e59a22ac96e0c696d16633d435645642dcac90a16e6551f46cd113f0c2aba1f6334444444591b56d2ac156e688fb0a0af6e447ccd5b4f93541916f46443ad953a4ac810e249ab0912cc74ab2c2aba1c12860cb12585122ac9da23e23e584b70ef3546583c80ab39c793540ab52ce08f2659661961241932ac5b9ce0eb63c21e55966658f2a1ab209b1e4f95b4b5))))
(br 174
(br 116
(k 8 15 0x33c19e8896e10f33c9f95e11115e30ab219e4ec08d59c4b9860b58fa2359102ce43d911f4acad6bd99e578ac9666c83ac7d0c289f8fae0ab21964fc5d8b33541fe5783e8e0ab25b9ba4c8615591a90409a937595081614691b13921020c5a91471a46a46e89b91b6cd590cbb420498c2329a92c2ca8fa3f8704695611c176446cbfb92ca87583bc758fae4b52c397a0f205316161ceb06ab229f8fa27e4a86c4d48d4897105950d913225559614b516708747c17ad5b0a0b99aa5d8ef0bf17a7d8d34fc2ce26e35a3e96e1b12f46cb564b830a5e8c24c9d60953642543fc4a986268bd2ccb9)
(br 76
(br 110
(k 8 13 0x6c86c9660ea4644640c97f2cd6d05fcd962c1b2ccb2a2da2f5a91f418c2ceb181d5592cc1665b8bdace619fe0638b72c6c59560ff2142542b98e0d64587515909b1f4b72cce709f94e2da27eb38b68fa5b8a983a98e0ea30cff2cceb4440c67581d4b31567382a6b6a3eb583a65b8af2cc1f567584cb0b316e18b0fa5b9d607f96648832c630f73459566417ac5817aaf8f72dc31cff2cc06390a599fe8fb528d8bf832cab0a72f42da5656b07fafe4ecb1936578578619fe1a2cf87fad659b960e72447044686fce74642cc2cdc1665951530b33fd596bd43)
(k 8 15 0x3656d0bd6a5611c90d2888b291f16e8d859d590d20bd46da9614176b98638d31441a65c92e1b21b25656b1675fcd50e70e73643fd594448da7e161694cc8c68ba1b134ab697a2c22345b4bd16d634ca84ab320b5b526a861da95862d1440b2956ccb823327256112a02e92accb9afa84abb212210a638b69d93642f47f9aa1fe888b9a369f8d49730c896d6fc595a917a7385642343cb523e8d3ada6586a45e9ce1a9214ff0d49720fa6c8bd2dc18e3647d32d6110f1956651107d17b3dd1b68446c888349721611ee659113643548d0b09ce092364f72f5852cc0fa538b31592d4564bd0644a708f2ccd90d317a18634c24c69b1653861cd926c34c0378e623dc91f4d917a5996e049847976c387f1f443c479662eeb3996b08b286c5651f408f32c8d2d418c31d3f2f51b07d17a0a716c5985988cac3168a20bd1942e47d7d41941666c8fad782f4618d9195d950ceb))
(br 92
(k 8 14 0x11f3dc9302d8b32dd431910bd0fb166b9b0a1d6322166c2acacc8b298b07d85e966b988355f595856a51b09707d2dad28b69332cc15639d6b32c3422acb30d6ae67581d6d489a2ac5ebb28d90a05a9fe5980d32ccab21573048b525e8d482f5e96143f210af4b322da245a911908509b36414b3210f6846848517ad4aee1b22f5852cc23e698488c702eb22384d92cc31c6c9fe18d1853b26c9667ba7e12234a7d430673b16166465cd2da428b98d3183276018562762b9d65b8bb84287d3ac1562f5470972dc30a41839d1f21ed092659996b0847c7657f0bd585a91652fe5858505b8b29fe11f25412a8f8fa2f4e75acb0861c558fa5b46645ec1ec3590ad492abb86c84b873aca3c86c92ac296639a5b4c282cc5eb0aec83dcb71857657f2c21670c68f21ce6c966b58c28af5fd594fcd5)
(br 108
(k 8 12 0x9f85dac630c156b1859a1e6784089315e28623c4fca18b655831c55b7e08f30c67a1e599ce4a825454d85564166de8b0b2a3e96a0cf43c392b09533acbd03e9fe185564322b18fa5a8878eb2f42de5e82ac8533c75a861c90fa2342e9221c21f4b696a10a5b4342b68fa17b26c694d09664897ab096e19e07d444a98b687d07d2bd612d4cb16105b0af5fde905b5612fee4aee0652ac56426e538fa4a99e0b9ac2346bf9262fe6ecd316b17e1ee3ec9b58d3f07258721e3e819ce1191342332684b08f23e92a0e71f4bd2ccd5)
(k 8 13 0x2f42f49707133c08f33c9117a0ab4fc679a277823cab39c04799e4896a758619731a20b3244bd0b30ae20cf7059ae60c29228896a75a3627e1228f8bd15f23e2f4711730cd122ec90a1d6a1859d8501f4912d4eb07d39d110910889d65a82487d8d39ce4897ab096e1851e46882497a2da5a9961a225432c2f44aa36ec8558614610925e87584a8c29962496a1950a98e72cd852d47901f46eb2ae08bbada09b14e478d38afb3259b0a1c16541663c849614b517716d634704b69d91baca83bc8f166c297a488654c68f2664d14440c8a7e0f2598fa12e2cc1eb0ad98688c29a119e0fb19e4d892488598598820915ada1023ce72d5331e4ab0b59a1165234790496441111e48d6149535559)))))
(br 198
(br 176
(br 110
(k 7 12 0x6c8990ff46c1027c8d916d264b7030cab2643e4392b6843999564992dcfb0254b71c46885acd922248835e1bb5a4fc3641b236832b686c8438921fe32c428950ab5b4195640e2214e71fe2d63fd1b244992cc236488cd091564244564bd12a6c818c73a320e7244306df8b798b6bd99654b68345cb38a306464b6b92ac932a1835a4c8d48aaca8264d9564e9)
(br 94
(k 8 13 0xb69020af1361c926ccf20434232db12e40e730c659664c8921a121409da7e46cfb26c8105b8f293640b2a166204b93641ce6981f6b596e39d6d02cdb50d426c5b4b364ccf07b96e9f87791b0b79f61f623422c5d2ccb7614910f92de232565850b9a7e3e51f06c848972758658b73dcb30489191b267864cbdab2364eb50c1b205f184ef56436445c851325c9d23f83a5e90738e93d2c29662162cc364f70b939cf90c196e30c364bb06996e32ce73ac1665b90b0b30d31666a9ce9fb0e0c5922565e901b2488489726a9f61221226c85b972c5a7e0b72da1f6ac85b43ed3f0d42dd85464910490b7244b92cc3ec428b93e4ab)
(k 8 14 0x9f83ecab564d508509fba26c56506a5d1595fd1a20ab56464c2ccd5196e49b24c8364ff0ff564805fd04c926364c591f46c3acf285ad9347ccb07255964d432d427e16e61ceb1940cf3fd1b04fccf564e92541fe3bd590779562cce10611b2254365851991855940ca2a9b2fe93219e4fc9135432c1867492a04fcb32ad592323656d032c678fe255590953a451061d0f34c364eb3e44642cd590c59d6166ac8f97a41b2d99d2c296a0559a12441323f89516d352369a11e5590cb0fb4fc41267b426c9a24683aac29f21111e40a796e7dada614714640fe22255ada6142864fcab166248599732220b3144c296e8c9221651965585b56504d14e09a4b8a2174232b68f90ba4280f72cc4d1442e922187154812dc10a7c83fc792cc2cc55a1e244d52e4cd)))
(br 194
(br 116
(k 6 8 0x53c2fe5ad870bd16b53c2f5536c41536c4bd1a5a91870fb1d66c85acdc8c24c9720dd3641b24abea17a153234d96cd59)
(br 136
(k 7 11 0x75875ada0c797f60c8f16639d190910699221fe1a648b624cb520dd2659905e835a39dd11a7664b3375a90b68b6b16dc999365530a99335dc10f2d4790639d6165334ff2441b26646645d37415318e23db3744cc9d63fc992cd59)
(k 8 14 0xd495f15f6bc1f210eccabe8f86185e96e1a6cb82555f2ec6849713b4fcfb1a10d99876c4ccabe1b21ce6844c956255592cc1f6af869ab213b62c47cf70bf0af8b617a4896e7d9f212a15362cab33c2ac3649917a31e6842f68c89557cfb0993fcb30264dd47c1c461c990cc93273813255aa67b96665ad618f2e61727d8b98fb0bd3e4306e88e1365e90b966417a7d85e9f20fb3b45e972d485e8b596e3166c8b296b172d4a9e0b96e463d5f54c57c1758711a166234bd173464716c42cccc82451902f4b3745593321485cce196b2f5a90d90d92346eb8a11a1725e9190dd0fb0925eb522cacc85e8d998f2d6d4a9e23e1d63fcb354db12642f47b84a859b0e7f82dc166b593f57d1912a16b27ed094f2acfb3551b)))
(br 182
(br 136
(k 6 10 0x3ac3bcbd2441565e8558cd1aa4883c8912cd5904692221e16661ceb2f4d902acb30296e4d911a1d61668c9872f4236758b19a90c3166ac9fe11931c7f8850ff2bc5b8328852ace737499)
(k 8 13 0x2a68f84c87398e0e72ad532cc1b2688b9023e2296e23462c0fb57cb72cc61c8d2f4f96c437430c5b88f2d65e8791c90dd2dc1b4468dd3e4d908d1192d60fed097a3423fc58c124b35acdd6c43e43648d0ab15f2dc54cb3375c52651b0dc8ab5645c8710dc9bd2e5b10a99ba3fc3445dc166e4b266c88d05b953166ac9bae2932a182cd3f1f23643264fcb31545643656b06c9592cd931f25a89119a0f930c5b808b2049b0379664c97a3bc1ec4c8af94e16e29cf915f0992be239667dad613b4fc132498bd3e48f89f8699f2c5afe8c858ca79f24fc5982c69f8b19f27d83ec4fda158d8b0b72961a11327dab259afe07caa6c58b985f8b9176b18229633e4fb09917a085172d08992c67d966b581ceac8b35dc564cf50cab0f71435dc5ad3f61cd5))
(k 8 12 0x1aaa183554368c44597074a9e31e33c33c749115dd4308d1c92f4444684d517a26bca3324ec7492a0d7afe888e9375a908d14337a0fb3649514311a464bd3545fc5fcb30cb97a19e3756b50d1106e85fc61235e10a196f10f5ad970955fcd93a5b50e91aa3344883542866e9326586882ac2acb337499445991b31560eb6cc558a18e9222fe8ca6d41f66a807fad62499e579d24a88885ec5edab33c9506d0598a98ff005dd11adf9326e9b2c885e8f90610f217ad8972286199352708d09990bb8c33ecd0b22ac9aa4a832a0d216648b524ca361c13226ca8602ccc71991996a55939c2dceb2651137565))))
(br 182
(br 210
(br 136
(k 6 7 0xeb0779225e86882ac612f40d46a8478b32f4915641365588d0b79873acbd3642cc2cc2ccab1d10eb0a5b93643648d0eb2321856a5872f499)
(br 106
(k 8 15 0x159024cb33659307d3e43ec364539f2488c98f91b94fc4fc5d868439d93364b31f4990266364a712e7d8ef05992625ce72e42bc599650e713f2ec792640f262cef01c49b1e42cc3c8fa4c8da1de4cccd04d9021722cc99029d3f05ed3f26c492041ce59932e485c8996c412e7d82ccb193625ce7364bd4642642f4e70c332658cfb0b29470a40bd365a17258b1650d31dec784fce724c1636e4d497236458cf92dc36463dc951d7f02cdc3073966d3af60fb3e4364cf58c3bc738738b32c71084cb929fad6063aca364fb46c0b0b1e5fce719ec9859839d5905b1666c8da17211a2f4d96f57706c99e2de23cfb3e5432ac6a458450cd91436a577052d4339c7f899b0a18f17f2dcb59ce3fd932cc4653f09b17e2d68785f8ab0992ecf73e587)
(br 141
(k 7 10 0x8c9871565c811a5e9f2d8868850c65ab212647cf9119156724d92d423261cb715f083464c39862ac30e5b8ab334b91b1119204156309720fa1ee3acb71ad2ee16e19e47b1e19eb5b266c97ab08759b10932d43ac23c7596665831cb33263e44685b8b308b87f2dcf91f4d9119063b56e4861059b0e6c86e5877b41b2dc82cd87595b12f499)
(k 8 13 0x9d9a658d1905e9d6e486188cb268f8b18b79f20d89a614e2fcd93e58716306c8c739c7d8eb2e416a364bd2fd1908cb42e4b1605fda119361cd926420caf843cd32ac5bc9fa320f9595872e44681ee8c9725fc5ed3b055ab23e5653340d3214b91320c44643dcb916534c679221a1214684911326c97a5985e82f4d90de972e290a30e422c985c8b7956316c39f2b08365c90d917a11a30eb08a22ca1fe5bdc51875846d5dc2cc6a4ac9a60598dae49b2c985c8bd061c7d187156dcac26c818763dab584b79867c932a184c82acb91772656f09918eb58615c32c62de0493924c8ac885ad636b2619f5eda130ae986c8684b32e51f1c91a961c34e6c9591b543584cb))))
(br 92
(k 8 11 0x1a76846e458c24c5b966dea861f218646c9107d98b46c3e5432f49900e4b746446c43cb70b730cf907cb2662c2c624a321b28d855996d0832cab1a11f22c68c82cd8561cb733410ec98c581f4d91225b8cb4640d321c0be6997b62cb71965580c25b8993e42dc59b0ac397ab08bd859849073af64c97a14e2dc778176bda7e3421b2b0966738fa1a12cc2d6585b94fc3dcf907d12213b2449710f2cccd07c8c20b30b3125a12143729f85b96b3e4912f4ab0bd18b3524b80ff2bd6b6f4c29660993dcf961cd5)
(br 108
(k 8 13 0x61c2fc4695616b11a5585acfb26d630598bb1170a3b0ed397b62d6119316e8d8878eb4447442bc5589b58c599aa5e81862dc7d1561a5df0b315e1aa2bc290d2c38a191b11b1a4244ab8245ec858428286b086a1a46d2cc23450c599bab18859631cb27e0b31d4290598da2226e92255858c651a5df0bd21658c744a70a1ac258cdd11123635451c0fa7cad62fe5bac2598328d2c3b7217658c5985d8b350c6586a8b18b346cbd18719642c16e7c8cb58c0dea98368f282dd7b1cda1584584b985acd52c257b0e1a4b31f430ec58b59961562cc2dd8b46c2c6b5a866eb924c84b88f3a213624cb306f136b183fd8b1436ec3e56307d2cd61193057b92c3841264b5)
(k 8 12 0x1651875dc5acbd16a1aa1aa2f4a7b0ec288f823e59ad68d82acc3966888222df95661c5ec10ec9ad64fc7d2dc1ce889226e869c8f2760d50f659ae616f23d1111f16e1de6a8cb2d42cc2766687b8598925eb0a16a0b31562dccd5cc166368599f65ea360b33ac3bcbd4449107791a02cc49684851f45a82c66a9360d52c2739661362cc912f40b332d6b0598ab39d110631ce2f4584b590a27e39c7b8fa2ce47c612dcdd265190c397a30c30cdd08f8932d41a65a9020a388f926489663a258c51cc596619a0fe3e94e5e8e209330c30cdd2651b02f4995bc23e61c910c3abe62cbd0dd2651b061c7d0d3264bd06989b1f4b50c397a66ac25b81f62cd635fc58d6b02f57b3ed190d08b1ad6488992ac2d68788f9673dd87354f9))))
(br 194
(br 204
(k 6 10 0x810f22fe44416e445197349106596546c2dc55ac210f2044883c89125c3ec878792ccd52e41e939d110f9075959444913342c2ec8e70ab16b2cc3661665598e30d112444445ac88bdaac9326e85c829c91444ed)
(br 210
(k 7 10 0x2adb90b309a8c816f585d13651103083d3a42321a9220c20e9185b111b1d22be5accb0d4992e43e48c82368c9325cb9a13f46c3a488aee5bcb38372d9ab2b5b7a01c4b75841e4389aa5648d1591aa2b2889221962bebf89d9b95ac2444647505ea3223632db96b5612e4cd024559444ed)
(k 8 13 0x749191472fe13251c40a363485bd1907107131e4d84d9612cd1b08d153465112440ca4c859cfc8350b395f25c813a5c12e453c3a438853ce91a48d0e90749d62363a43a587154b9205bd03ca2ea322f6309722221661a5b315618b5bc3dd1b2228c922e6832c1c47923447c3ecbd30e17a17ae6a364449101c48d0ab2442f5bd3542f462c5982cd7b7349146cf90e6a361b95ec559190b2881166b5b7a6a81962e83a96e8c82323c8912cd7b0cb16ed6ac25c99a0e744419e349d2122668388748d20c3936749021661c4889225e86c874b5a352348618bd0ff2cc3a257d190d32d639da944491264dd024511236a988d848a22af83ed1b2e4ed)))
(k 8 13 0xd503dc9b2ac354b93e5cd0c38deb526a9611430b91b28d831c87bc22b26c9aada818ef08d92e40912e4365193542ac8c848b52b08fa17226b9a5e82d4aca227683f88882c23e8721663ec8d1242ccb59370b596e2cc5ed1f1228dbba6e8e682f476b9a07d2f476b7ad49721720b72e42363547d11b1aa5caf6e68d48e0b5a172da85ecc7ac26f4245a9734bd04c8cd2dc1225e89946cdd3e4584da83eb9a034bb2382de8b0b5aca9ba6cb621613e42e446cf97740eb6c51b0cf19a889da03e9b26888892218e26e5f8c31ad1b56f4e70c59616551b02ace7444d125439c58d432d614b31d1f11b57c6545ec234888fa245a96b49937599))))))
(br 90
(br 180
(br 182
(br 85
(k 8 14 0x5dae6738564a39de17339cb750c3bc39c77831ce73fc08e738ef54d7502397339c18ad493b3bd6132c0c5584f746c2266985657f17f63c2f45d49994e0bf9a64cdeb0971f2c78c7ac64db3a2b263cbaace7b827e59aba2f40b360ca9ab217f2f6cea8e0d117ab0b1e238a9859b0a5846757f0cf50d7339c2e4b18ce98b63c28651c890cea8ed2823c449a6c788e2ea62c58d435ccef354102df99b1610971f2e296e10a19f54d750b31ce2862cc2bc2ccd97adb92e66a82ee31cbd6d48d842d9723e3bd536755919738e2f6ce81a64cc896a43dc4ccd96fc584cd11c2246a88d9a22666cbd61b2418a182ccc71a6da8cb5cd47046da513e6c8b0865aea5fcd13fcf3)
(br 195
(k 7 10 0x57d61236286166b091b1aaa381de65ac246d8f11b0cd0af966688d93cc6a9fe0af354b087f9ea11b2c26c8b198f0bab1e7c9aa7b86a8698364b3354af15f336bf9e61fe58446c5860118466d7f3adeb19d38a2ee1fe5998f58435a7f98f58c50c6545998f584352334f33fc58415e364f32ccd551d731630af2fe2ccb19aa2c265875a3614716eb091b1fcbf)
(br 206
(br 30
(k 7 9 0x18f54c7f86c9ad0cb3441d6ba8f717532d5350c65c3dd5908b0d117a9f98e1b257424c3dd7f344ff3cc2f47c8639ce31e6c81f25bb1ec681e6eb8e75dcb9823cb763d4758417a314659d60f72dc634cbb26102584f93651b)
(br 63
(k 6 7 0x11a69451c7f9125fc2c231cf30cf32cef0ff0cb13f3ccc739c10a3ccff0f71e615f6948546c3fcc781f2e2b1ec6947584d9)
(br 41
(k 8 12 0x6a86991b3641963bcd51b23e86287991b07b1666a8b20f34fc8d9b22e83cd77286668468798799de6688d8798a398ab09b223628eb08388d91f40ef584c51b2468b2d687b8c5b4a1b22dca98739aaa184fc6990223434a6a8b31026c9e631a51d610eb1aa8daba16132c2ea7b9aa46c46c2d0584896340e75dc39d5f6343cd975645d4bda8ea58798ff2361ce6a88dbd631e0f33fc8d8d52cc44ae6bf83543549d9ee3bc7d19a579a21753cc28e79851c8f07b204b75843ac62cd946c20424c9119a31657c8d1532b2cb811e2cc8d2bd47354f9)
(k 7 11 0x39c346afb1a17a1a2a98ff06997a34418f2f68f9de448d9584cb0ef13f2c62c66c9ce0cb4ccf703e58f51d6102ee448658b27b9a23be5dc778bb8593ddc10479a63dcf95d4d513f0eb34c354a38b724464cbf9a20d52442ee669027c86a86a8ea1a6429b217a17a345771ea449e60cdabe6985dd750c5364f7026cbd6943445dcd92ccf30f706133c695473ad1b))))
(k 8 12 0x1642dc7950c19a34c810f21b51e446c81364224716c43fc1ea2c98b14754c7f9e61a218f6b468aa61a27f9961d68daea3060f23341e42fe798e7224d16e4694634d2aba081315ad36561044a8617f306a18a1a76166b9be234a1e6599b20e762c8d8b99ee6885998b3e439c16673b065cc1476957f0a3b4abab1ee09aa05d9ceb0830c679de2ea2ea17ab09ee739961613dd1b02051b3643883bccb1473cc39c32cb93fc8daea1121967782e4cb18e738a38bbb2a2fec285bcc50f747d8f17705ba8eca8e2b1ef88102c28ba2f5e1365617d43cc39c3c8b185da366c8716c45fc3cc659de39d7505e91231e778639ce1ce31a63cf7365617247f))))
(br 174
(br 176
(k 8 14 0x3358b1c2ce8c68c6b3ad48c58a3b3abb8c58ce99e1ec3448908d0f2224e965431c3cc2ac898b798d3ccc74fc25c7f8cb1c28d8bb91f06759f5ad8d3dc2366887f9c2079a7e639de1de33a6a8ce9c27b8e2f3862d9516e30e54c7acf35ac2d6ceb922a627e3dc6a45fdad73c314cf88eb0e65ad6c68276698419e63922acc39eeb5ade062b6668dad11b30e2ce4edb311b30e88b2ac18cf81e68fb0ed485ad876743e2c38f8b06caa8edd8798798ce987724e71770c51a63dd7f031457aeece818adf9c56748fb521bb2bc62b2ac3a8e35a2e651d955bc6b41e6c38f76558318b30e3165bc4a8658ff315950f7222c184fdc51e912a1b262b5a1c93859d0e727618a0f270b3ad4ad6c696617f08f88f98abfa8e30a0c57158b5bc4ec774e299a19a385c919d392775a96356b023679adec5aee0b7b46bb84443ccab5bd8b655a5)
(br 206
(br 106
(k 8 11 0xc58af0f34fc186778f33347b874879abe1e6c5a360cb0cf344790999ee4485653f2367490e31618e0e27981f4c7784af0bf9ce15919ae19e69f83fce11a92b279a360af3fca18c58af46c2347f9d22a61c2c5869a8673851cc6ab2316669e7149662861eebf81f4791d277c3855f46c4fc65c5ed472bc5ad3303851b2cabf97b6bdc31a90cd3cc6a4669de166364e109122659434d332fd8b69461c6557b30a2bea98afa361bf27e738f31113bc2665dc3858d09cbf62dbb)
(k 8 14 0x1b23a43a49fb861975dc3dd8d54c0d3364f32221c23fc639d2c583ad111d21eea18778679bd31c33cc6a7e222c3b861d62ac63b1611161c50cf754c62c2b2659d219762cb28678689ee579c28d8c68a1b6e4cc3dc6695e19a4fdc30a19eea985793f62c384578708eb62d1b824490d10e92cc1b2799113d461cb9899b0aa981e46c9e63a422446a22c5817ce918b1c23a4384448e97f4b303855f614c5b768d83dd8514722ec38b58ca8f54458b0d10b20e117ce946c110b32a614354cf70e922263892f687f833c10a4685fd5f3160d424cc5174b33443fc46c911a62c87f83dccd54cd93cc1f46c87998e0c532cff13b54ce700b746da52f4591120cd54cd93ac81))
(br 194
(k 7 10 0x2ac2e662d957d41de3a4c718b3cdb306bcab62c3ccb2855b06b79536ec334658388cb6c469459866b168884ecb93a470ca998b0f70bb4fc4fcb30f435259b0e16662cab3556b1a513315e559870d99ee1eac39fe0e2b52b59835bd7f062c15e59ae66a9e630e758628b303fcb3355653846945785eb2a3da8f8638d496f2cd733a51b)
(k 8 14 0x3845fc46caf2e47147d0b903ccb95fd6b0b7b62a19ea0f22047102ce628f21f4b93a42362d67643e8f52ac1f4e92e42acd56943a462b1a0b79ee598d89ea2de39277cb78d52bc77cb79eebd98d01727498aa996f61c3cc3ccab30e30e7585b9a6c58578f731a0f70f77acb361c18d61dc30c3b2e635535cc5cc1deb7a76594172798d53343a4c762d6b0ef8ab039cc6966f098e0e12acef9ee1eac39fe0fa16766cf51c583c8e866cd34cc0f2aca5cb621727498ab788f8f28d55958b5fc31427c799d2362355650b91c21ee1d2314f379c2543165c8710b93a4c52cd7346da9))))
(br 142
(k 8 12 0x11b1752a617354cf30cb9b28d902d688d92a0408e25ac79aa60aa6942c663d7f7543bc2ccf354c58d8b3540fa2c8d90d932e798c989fb1a75a365e88d811b674d52245cbaa10a061d53224f3236ceb5ad482ccf730e5cc1dec6aa6081172a9aea2666340a72059d70c32e08165d736755317518a2d61a622434cd92059d62cf30b59565d4166738f30fa0be1e63d8799662c8bf8f314624c334532242a67b87b8f33643dcc58c7aa62c97ace9aa19707f63da518a3260a987ba96499b20eb1642dcd92f58d0c99b20d53dc5965d9d46dc10738790b73920cf1e59d6342e5d50b7384951c50a3b3a2e439c2adb9147674593142dce16b46741ce3bc6aa8e6344a8e21e63ac8d06987382f9de355470b5bba7a58d674592f561)
(br 198
(br 102
(k 8 13 0x7c9722fe50cd51116a417a1722c67f9a2a1ac2352172102344d903c8812dcf9584c50d91120f32c21ee3ccd522462ca18bb88d26c758409ee6c97a062ca9902584f30f34fc790b09ee6c8286b09e6449a20eb57c54c235613cc30e5dc790598f211e4886a6a9f2ce83fca99e61fe366c98559870890e22be35b3a15f3ccb35ac2acc381adc36743ccb35fcd50409b20f275a221113c2d68f89e9675610276478799666a8798ef32c888f203086a6a9613640b32e4d50b09e60799661a9aa3c9f20b91aa0aa0a361c5d364f319d376778eb0445f118b6e5b316b2c2445870eb0f3222628716748d06dcf372c25205c50ab1fe4446583bd8b038b3a1122391e2ccd529d85)
(br 94
(k 8 12 0x12ab08d98e9222da8366f09a95843fa754f09a912eb092a2ab2a2a65d43ad1b04786a6a8678d5062c71354cab724481a539cb758409b39d850d307cb164cc639de2667bb3a6a86d561654592443a4224d512a11b1fc50c3bd112ea5583bd750744ab6a0f72c60af3dc8d07b95e57dc33541e6afa361b21e63bcab0d91d68d86a5bb54d436743cc7b853b3a2ac166558389a531db50f7069b4a354539e606cd5f6753f3ad1b07b8d34cc1fc1c4ab5d55361559)
(k 8 14 0xf908d9f256446c2acc39e65c86ed1b3843847107cb721c2f48bae285ccf90699b24a9d24440b95ccf91732545fceb0f936a6a8748eb445a90364f31c2688708f8b2a6a4f90b90798cb1b25c8e1075b50910748f33e4b90d9384c50f303e5f16543a4799720e9754e134c1d2f8879972384d9255610798e158431e698d93a41a6364488e1584888c58b33542b22cd7f2221c2b0c425588883cc314cb2e470ac21ee1e63bd8b0f32ccd50d50c99b25c82bce10d91963e4b96e434da93a5b30dc9aa16631e6ecbf96b3a4b09721aa48862c599aa1536e4e93858761430a6a847c793440ff3bcd10f92be3fc3dc5795f3557f15f0d93fca983dcff26657cd56155906a88f8f2688f90594793447cbc21aa30adcab20354f7344790d53e5a92443442c261433cd11e42482ccd30493dc758afbc22c6dc9f28d83d2699661c42ccf91a26a83ac2bcd33e4e93859d)))
(br 94
(br 186
(k 8 15 0x4447134c892ad533d5ad0e91ea36662c0b240819aa3b0e2ac8954d850ef1d634a2cae09123a41fc614cb956ac854c893d5b56f446c5ddc918520410458426cd5334ac83acb08d524446c50cc2aa6ac86a99a04d996a99ea388ac98b236585a50a5b162b2334da8c59e635553075ab28db824481f4f718e19e3cc75a3607b9aac9aa60eb2dc2ac778eb1f5bd0b09de23663ceb65418ec58798cb54cf51643341aaac86ab4a489f22d60871f42a86a8e2ca88d8c72feac8ac82a871655773a59d)
(k 8 12 0x1126a82d6a3b4a6556114e15f3cca98699531b2888e901c4951560f316491654364478ab0ab29ccd585ad05bd472a6dd8ca8ca9596ed1b1592a60ef444564d52ac5bca9b0e1d22a6c5b66b5b7a15f46ca9857d950ef14e66ac23461a634a354f357ca98364758ef14e6686c4d1abecaac2a38468a718f08d16b7cd871ee102ee8888f31aa764e0b7ea98a5b169987a8778a72042b2e18c7aa662c0b240871156539aacbb3a1d631cde81d11b35a4a832ea18e0b5ab791b6c439c778d98daad679836a699e66383cc7b9b20c5b2a6a55f3ad1b67462c1de4485aca195616b2ac7d6d462c1ce5998b5ad856f41f451cc7b5e5cc1bf5657f6d40e0aee489f20fa6c95e1473cd5f02ac48ad673858d6b3bc5acf362d9d35565))
(br 102
(k 8 13 0x65c4ccc1aa61ea7758b03c9a22661c93d43bc5acf91a2a1a8ea983ccd11f2c5b3a05c9ad31464c3bcd11f2cea8e1ad3158358462c50c888f56f4445ad1ad1431aa3e8c50c5aea7ab8214309a7c8469431770ef50dc10598f2364449a27f83cc4b88934411334c7783cc79134d53e58b675650ef1651ea714f31535d43cc61ceb081365110798a338a3dc9f9b23d260db35841aa7c8798b09b22c22c26c98a1532c2a3972408559870b3b86bf859ad60811d66ca220d92ac366bf9951b330ec9a8e60d61234172224d5047d9351c2ad83584a77743cc6c82ccf320454cc58a9b0e1972cc53d8b6cd6b09986a94e3d5530a70998893ccf562d756f4222249610d929c364f50eb0b09aa77827eb098a1d66c8a98a3ac2354893cc0f354d330c506598a3656151dc52040b7146a3ac20a716123435354f967585)
(k 7 14 0x38646c6555f07b1021a6c595f54c3e2ca8e15843ac2b2409b20f8ab2366ca8e157c65428ce131415944d5f18afda36222384d89a9102a986a831ed89a357d950d514670ac2a38204ff0154813642ac205dd34d530810f36541ee7fab2244d54cc3d43a4e10d920414b70caf1534ccc59aacb844479ae63643644086cb0a0f3364d13fc185654ac9b23851b0b3386166578488e157c364778e162c33cd135565)))))))
(br 186
(br 116
(k 6 9 0xac827e3089f8f25c98a1b46d439c4b8ee8eac2818e4b889615e10638f25c9da0e23721d9135b11046141dac299d185592f43bc674b092e1725653f1c93ac1d66e4ca95967446c09b1853f31c7f2f47d)
(br 124
(br 94
(k 7 14 0x53d6b34c2cc344c58ef23d6f02d9de316a38c58ef5ad533cc2ccc5834c9b16675a3619d5642c8ce904b721631c961c0e6698930d65593633a5f8b20ba1262ed8715668ada6a9222de58405785b3bccd0e4b0e244d323c29e5843d56b05b564d32acf30911a63ad1b1851b1392b6867834cbf11f26cf704d9a677b3a18533a7055916b09b10eac8dcb6205a48ada559aa448a18b6ac218b1227985858750c8f1872da8d813451cb581161d6d35499)
(k 8 13 0x11b2446298718b464172d888116b2442a6e4a867a82ccf30913dc3bc33a489ee8f9aa2292440a19ee6a922e48e49ea68812ed898a186362244d33cc2643c96e7382648f82045599e08f204519a67a8a99cea183d4d30739d6e48224cf09b1021ea30ea391269b62798a18c59672bc15677863c993dd1f3546d0758b795307a912067ad6449022e4ef0f53aca350c24c0b71863b89f926ceaca8d82ad8b2362ceb084090a18ab283c8b384892e2c25bb3a33a30cef47c1564d8408ce8f262818d872de28e2044bac27795e06761c55821cd315e27cc381acd32ad8b1472d6b79533d4f30ac9361862bc4d9de104464268850598933cd650b309314630cef0b73dd1f2242cc3ced88618c38ab3dc5acf36e41845657f6751f08f102372204b92bd6d167166102092104792bc1361367789a18616e7b825cb33cc8947d85354cd))
(br 172
(br 228
(k 8 15 0x2e9110ab32c224bd19d354f306ab8219743c1eb3556d3823c9a21a643cbd39c1226882dcf30f347c658b20e767426c5f97a1ce1de5e902248ce8658c539c99065cbd2867056d11d1930355e72f58f5b43444747d6bca1b6a11f26666818332e8786599a6a9deae87687799a236584d30b59ce0be798698e71e616e7b9566a97a1962f42ac43cd53bc34ca597f3cc3540fa878f2739a2ce91211f1960be224bd08fada0f2ce9aa79834434cbd64c32c5b42ba3cb3a0fac19aa879ce59aee023ebbb3a1e4cd0769d56d46d7045b4ca8cb8b70ef3341aa5dc8975444432ce743d9d57422431cef06ab261963a88891f79c44465a96798ae89121e07d64c3550f1e4e73440fe3e81de1ab3a173675d92441da76439c77902ce89223623c598b69da2c22ba6a8e08268e2ea838853876aeeb6b1a43d9d224bd33c0cd205c10c5040865912668c56755d08d8991124884906982044913726427674b32f4eb)
(br 72
(k 8 13 0x5e85e9d90997459d0bd0ce99a3b47908899a3b4b9614172e08c50bd5b43442dc2f59305ae09d16740c5132ceba20d30c52659d45ae08a219a574382ce9a2fa80992f46686a17b14b3a315d98245b4da8c7876a3e0d52f447ced6d5850d297a6d4066afeae81de8891b0b32ac352f61167463c3acb30ef0ef6cc76a3e0ef2f43bc768b71aad28768af0d52f43550f8a59d615d103555d08d89a5eb3a1a547c3b43bcd567585764491c102f51f7441724285e9aae0ada0bb9de6a86abb27443546943cc8d8d55b5d11a576446c3bc8d9117445dcd5704bd16100aa73ada31e31ea9b723e9aa68b3a1da03147ccd0f31de3b4558668be65cbd6145b46d427e1de6a9563b56d2f43546683b5110779da5eb822cc33446ced47d8578489)
(k 8 12 0x17a2c82acbd30a2489f93230a0b6aba2f53f0b933e090bd2c20ab1da8f95d0ed7056d064c3b5d519ea197ada8668659da0e72f48c8ed47d8522401ce3b4856951f5b55d076b6a1ce3bc6f4d295d22447ced5b4bd0449da1dac78b30798ef2ac76a3ec2892f083a267b3a0744cd10f39cb319ece9a22a619a3b5d90779565743bc674eb335d102e8cd2ac76bc2c28b6876876ba2ce819d4fcef19d3accd11117223e659dac289209b35406599ace9aa39c674ed57427e33cef0b699d43ce73440e75746d0499aa33a5dcf31d666846d1f0590da478a99373bced6145b423e768cd615e122479)))
(br 92
(k 8 13 0x7a8926683d4f322211257c629967684743cc888cb3b5c12040752ded89d60ef1221d4ed0488790751225bcb29d679ace678ea967209314d30ef04893e758b6865b0a112e09913b4cd5741653cd9134401aaa5966668ed205851ad16d34407a91e1e8b68ba6688d9da1aa222174cd1da22b0a4887698d1ad0cf3456d10f2ce0f323c3ac5d0d519e2ac4533433c8d9dac28f2122073b1a768a98ed31a5b4910668ed0f34fc610cd245ad20419a7a87d3460903b56d0d51dac2830a6a99a309020853cc5b4d50d51e4d1225b9)
(k 8 16 0x65865aa619e2ee63a267a80816544891e314cf08eb82614d516523632c638b39932cc4741e448c02222a596533cd13cc27e23a1960e4688d5804cf22c4fc5746a8d133dd5024c896145dccb334ef0ef0cb25c34d3f0799531e42223c9562862de7990219704923c2ce27c8f14e3c9e66384499a01967ab26e4902574205855b41c488922679da16e09323ca985bade798e282056f444a199e16e54c5756f32c1e604891e79ade09127d53167049b065bc167704c28f2244f32864799e0b79531163c91e659ea0478cf18e7a9e62ba65ada76814e11665902574f531446c32ced16e0b096e3d4124b0a22ae9222c270454c44465b565bce096161479334eb)))))
(br 174
(br 117
(br 108
(k 7 10 0xff594bf82e5a51668894307f98d28e238d799f0c593e7fb665fd610d290254c19eb3a6e13e34a7f9371ad5bd7f0bf9871537648f0ff2a673a8635a1ad33416e73aeee48c28b932a11ec1bb2b09ee143222478888a19ea2cd53051a86444599720bf90232a8894709f6cc5b11128e59ac269811e59a6e61c204598ff6745fce90b90bf9726ec5b16688833c5dcb7464655d95853f)
(br 116
(k 6 10 0x3146546f5911f418444446ccb25c1844b8de8b9a36498a6d98356196a3b52248264e1065a3634c44816b7a3eb9207d6a434c3eb2a27670b62ce86447e5611842242496172587)
(br 172
(k 6 9 0x1431c52222da1dac2892f086284cada2e6236bb8314afa36c182042f48918a8dafeceb920991a61329fb3a0768b369d850c71a64fd9d44434d430b29320b3615110c185eb566355f18a0cd4442ccbd7259d46c91)
(k 8 14 0x3d4594c28f50a398a1eb6618a3d41ac54c7f98a595d92865859d07b91b1ea658c29c224813623cd33cc34d430bd46c910408996a42143d42dccb204b080d39ea88902c89617e46102056113213289a363cc334cb09919d50cf50a98bf88b17f6456f3d51172411b1966689b9ea448996c460c31cb098311319d4fd8d46c79846ccd1a64285fcd32867a831cd32860856751b59430aa9820ca713676831cf533c12430ab086266a2248a3208582433c619122221ea19e8887a96d18b615ab062d854456f6c44908538a1ea32db12c23083d5b12c206791e2cd854440fa888d3204911610ff08d943594a3b663b43fc2ca132c29e646c1eebfa86d9846c813b4196c418e9f8639a658430eec869932a184296546c916a4b9))))
(br 103
(br 108
(k 7 11 0x1e903e95e32c4fc1f4af2ccd50645472f632c8516d1560fa3345e824c9f9e659b3a6aad62a62bc2dd8b055ada1661661f4af674d5062d9d704316ce8cebb2d89912142bc0ff2de419ee1feb190a33a6ab5ea180952bda53fc254b90ce8fa0fa5c9ce888824f30798b7196df8bbb4a7b82548d19aec81ee5999a166708d28578896757772561)
(k 8 13 0x22c5997315e70a3615e3b54305798e18b23cd30ed1c20bd34432ced0b33859d46c3841ea17a3d5a9614f3196b582f657879b16ce8715a933ad7a8638859c8f0c88fa2de29cd33cc1671e4c708f14e489133b408f62cab0c59e623cc73bd110c50658912f4ef033a59a362dcaf385610cb2860f3102e488d9431259d1a92da12aec8af857922ce90a2da17772432c344658f25785acaf1ce0e499a3c9e6afb3a06d15eb59432acd503c9a22365bced018523cc769db73bc0fa6a9ce88ab20ed0ed335850102c5bd2c29220cd11e59ced31ad88448496443856111b0a1a8e15eb59aa12a2ad616a43cc47450caf3546141dac28f20d3b4ac298d24511564b9))
(br 159
(br 116
(k 7 13 0x3095e1732ecff1592c21b30fa6a86456b2e4b0bf2089584674d48fa1ce708b96c40b78fab0b522765cce10872e47934c0e713e4a87d2e46a47102143e90e10417c992e433a2b818d7745d13e4a87d2e4496c41f4ec83e9d92b2f08c283eb22585f918416139ce109f2e40faceb523c98e382644354c2839d371fe33a6ab22ac84682ccf30b339c9f2e4d9)
(br 108
(k 7 11 0x58dbf3dc6ac66bb214716e7b8ce8ea8ea2dce70ce84d9567b85e833a4dbd21363e96673ad6584d50698b658c2c20fadf8be1d4b344434ee099d0b3972c8816c2ad6b644172655ab5844905c92a1773fd950314813359d82418d5fd850d56745fc2fe9b8d5675c10dd8b34444dd9d09b0ab33a599aac8ab20ff2dc1aa578ab2e4628558c527c5e86ccb5b624442e40532047d675370b5b62b784d91d1b32d6674af354b37a4f3)
(k 8 12 0x3b416b2acd33bd1102ecb31a670a360638f509b244369a63621326c56b1d5584b93cc04998e599653fc5cc699da0d32e4f346da908899a34a1e6c29aa0408d55fd9516d6341ce888d56143548d9117e4610355116142bc39d110d346c3145fde93cd9d0c18e1afece866857d9d1566ab0aec834d111aae08738c711133430a559aa073afeca83b4d30d31aa798639cec2b862da22235585635e10cd0b33542dac685acd5615e97e4790e108504cc12ce9e60c29da69834cf33351105783d6145b426457b0a558738ef674d524559)))
(br 187
(br 75
(k 7 11 0x47caf9b20d53647f95e0d13fc1026c9aa7b81fe1fe564d5674e90e70cb0ff364e905c99a19ac59e65786cc3659d1af33ad39aa7bafe2be1af18e1767f967675630335df5fcb795e888668550889de39d630d59e60bd36477bb234451ce72bc2e434a19aceb9217232a614cd764d93dd6111f19d23e18e5b848ab22e465cac8b29726a9e61967683cda93a51b)
(br 89
(k 8 12 0x3522bd1b0af3fc7a8a996f05cad66c8564b5ae68d9ee33a1d40ead595e0c66982ed9d58c352b6ac21a609907d26dbf2766cad6185565111612b21613dc1eab59612b23c932659ce1536746383a85eb528d8d497212219d27c795642da8d861caf0af46cb919d19d18e578c28634796751b564d508f15e2b203cb52629727b9ce13e33a655c9045066b923cb0e2d62d6a996f1472d6b09ee1472d66a96f16b19d16f32a24b0e17a5cdab584af364f30639e639ca38ce96118733a33aa3b521ce0d339d47155950699ce708354d9564352c686c8990f2235852e4e9)
(k 7 13 0xab34c28e698ceac6778518518d114c28c65453156d39ee16523e59db107795e266a9b3a153674674688a611f564ab0bd136163344ab39c1a658c775b32cad488f99d564ef3556b03e8cd2da5b8764d93526a847ccb3bc16d2dcd935273ac22b20ef46467454ced1ceac9a62b2136e09b288828d1f0d33b51b06ac1a1111fed886747d7259511b0b18fa6586743e9aa28e58d6134da90d9564e9)))
(k 8 13 0x1b139c1e45ace13547981545e9e61fe594e146c3cc8d8638489e646c9902bd1b3ccd52e44443fcb28b58b99fe579c28c815e674559e62367088882ac5d354e71e43cc915640f22c2564585192bcf302e466bb2478af099156659ee15939c7b91204f8b93dc4dcaf866b16ce9e60e75ac19a3c83a8812bcf335403c99a4fb162bc08a1d434c5d2e4e7445e93646a46a59d12a16b67451c51cd56cc3fcd4846851da96743f882ca8389c212a10f6cc8d2e5b10f89a938434c34d112343825c8704b9764d48ba3c8ac83c9726c9d218e0bb124489aa1aa1aa8d9720f33547686a8c206a9e68d922ac83bccd46432c638ac9f91841aad986a9a908d105951112e5b13a4594bf91117f64439d610ac99139c3d2b781ea478e93fcb7afe31619a7fb3a0d5902caac27995e0ac9324cc6aafe0cd32a60dd9584f736497)))))
(br 198
(br 108
(br 182
(k 8 14 0x5dc6546ab267a41d65b8ce9bd29632ae4b262e8224f333427e6a9c50c99ee775c91b42d6565a527e29c25cf481026a9612bd6b2cc30e5784ca863cc56454c1a6449aabb855a7e4d85b97e7382cc8911b0559aa9f8564d55dc9b0ce8d55dcaf3dc2b2b091b0b2a36584c7b0e7597a0cf15f4fde904fc810598a2224853cd9d0798cf7249fac26888d81e6afb0ef48afa3214b3a2c39c5034ac896621623659b8a55ab24c8c787fa967a43162d879966558afa326a8166409e608f88d63dd12240892ccab565616141365591f0234896455904fcbb63c315638242cc758f70209a63dc23434aac9a63dc4967433a2482bed2912c8855bf20c673e0958416e166579ee0c5166c39d64ca360598fe61c8108d6742b2d2861ccd11259ac20cd98a5b8628b35ac993cc54c1e6369362cc166b59612a62b2af834c79b1629b3a11e2d65986991f3dc52cb59e6c3834cf71e6112538448992ccab354f9)
(br 194
(k 8 12 0x7b9375dcb084095f6748f834c953a415f3ad9d06192a748aa0f32044a89d86b08c93e75b161117a4c5069897254e92e408a2e44905c8b66a9c21a63cc7480a7585d30b095e8f83ad1b3a5d10264b3355b96cc08a8f8b32ac264d28f88d56dc1e634c24d1b1774fdd157d9d2f45ac3ccce8d55942be3cdd10314813cd110599726aab20815843dd1905991f2ac57d9d5644907b94e32c144c51722223820a72cdb11740ac95e799666a87989b0eb1e64f88a0f31743cc4789b354f91e416b62d532be31615f3cd111aa5c83ad1b18b3cc1d68d8af9e6d886acb3444c5205e90f716b2b2464c595f35411f74457d9d56561224cd)
(k 8 13 0x3aa3e48e83a48d0b7b2e53da52f43e41f246b6a1d24ab220891f2255d53920af99e8db2227e3e42365e82ed1b1aa7cabebf8748ee8f1ba22a70289bb4a2be1ff57d7f089725d52f446c738669a53ccd10f71c915f19ac8a360d5334f33e57709f9430d2aee33dc92f40ba7b9a22be34a6687b95f0af2be66b227cad6ce83d2445c13141e62fe8d8bfba25e87c8891a20f91e43e4812226299aceaca070b5a8c868ab22093843ad593e43e47482322a96663e090891f212e3f8ab05da7e3e49508d0eb1d13e4b5b4ada83e5d53925ad9d564bd016e3ccf9204205c93140eb1e65e8d122460c1cf63d7316360e093e59d33561)))
(br 172
(k 8 12 0x57aeee88e89613443447442697f3e403509ac89f20bbb4a1a84d2f40ab3cc8d89a68c224882045dcb08bbbaa4497a2ee6881aad2ad611204d2bc40b8abf9f2e482321a9222a61d6b088c9aa4482486a912f48244f33441190f32acd547c74435491009a579aa205c57259d3e56d01613fcf319d2c29f8f26881e6e88f207596e3cc79584f93143b45984088947c2bc3b51f081314585f918457c4082e511040b3a2acd56e43ac628584c5205d10bbb7a088a322adaf2cc2ac8896147c62bc20b33d26a8e2ac2fc8f218a57c798708314eb2dc79ac215f1568f85ad332bece9aa0d30b91a6bb9e611e33a464b33ad1124585)
(k 8 12 0x8d8d512234413f3bcbd5843541fe7084887907132c14ef4891444eb57c22208d3ac7785b9c2ce8316889d63bc457a43bc89585851850bd2ca214eb09b1661e423e4098a23e4dca9b3a214f30791a92242be4484d8f2ce8598579ee2bebf8499e62e647c998c7a9e57d6b6141568f99d15e31e186b59de0b35acf35b4d50c2862c9316ece88118416e3cc8106156b1ee6a84996b3cc3cc7596e44b621ee10a24ceb0618619121864d9de6a8578314af11a714930ce91ab59e62ca0d526c53b3a0d114eb291e3d2628156538d53dc79a3e5b8f2b09f20b5889354b09f20f9584c50204f30f35841872eeb5b622ca489aa7c83e5613456d1112322cc5846a8758ed444910b305d3543ad110cb2ca355a9030ed89613ad1146479076a363543ac3cc5fc3baee1d6a99228883ad1b1e644409723c54cb361cd56e4810499e61b13cd610932d6122478b3354f9614b9)))
(br 182
(br 176
(k 7 10 0x1663d62cc7d18b23ee883ccaf2cac888f8d1166558c28c281f4b32f4f34646147c99d56430e15ec787b57b79cf918f28e3442fc63d6f2f67caee28e17b30edba3e156c5b0a08164c1e662c66966c28538b30af3dcbd4641932ac64dd12f4166675d13e42ad855648908f8bdb3abb84c99d18f2d68fb260c3a8ebb8c7beafe8c78d398f6ac674d58738f37f5773440cf47d936b5c9)
(k 8 11 0x698e71fea18b18d31d68d820468bd20cf0a59e68d9a21e61ee15f44ceb46cbd6742de5e8798dad890a0f92ac7f87c87cb8a8d8c988db0a19346cbd1f2f68675c935a286236598479962365f85f8a1b92236f69123685f97a409321595dc177644b31f41675dcc98fa334f30ab07257b2acc3aee64c6d1190b59591e659b260ab5642acc39ce14b61c559eebb97a2961b952de90b58b62fe738599e65586e54b465850f318b26c668798a71b40f726c5fac6ce85ad0f14744c28c28e5ac9b34cf70bbabe07d2bca70cd0a38af6447d2ccf361c2b252cb19362ccab3e4d5))
(k 8 13 0x102da8704bd1a21aa52cb1b06ce833cd10a586a9b137218b355e90f71473cd871771eeb19f21fe584d1674cd09536a30e6e417e408d10eb1e6448355b91f4cd0f1b06acb3a5eaca2d61aa708a5ab215f2b28d84d86283c96615f7a46290279a2214f5ac61d5f0598b9079af6d9ab2de83cd6707cad652d591832b2afb3a6a86aca58316d3b56c3bba6741ab5647b8ea29661c5ed9d3e46aca5811db961c28ebb9ab67481225613341d64083cc7b9aa0b33dc51cbb89b3cd61224156b083a42acd55edbd14b675592f585))))))
(br 102
(br 186
(br 92
(br 118
(k 8 13 0x54ceb4442a6479961ea1d6b683ad110c532d850b98cb31432d8570422448b22ae86593f3441063ad4f07927e0f24b98e12e5583445eada17ac2a3630a1843ac68847b0a3c9960892f40fa5e8c21ea32c3d4d11e4350811a103ac2953d852442cec28758523ca22dc82485e8c28bd124891110445a55b432c88b0aae844888a7e688f223e2da5e8ae8c28d29d108dbbad0ada5e89214f3823158544491564196bf9dd07589f0a4408b2aba6281e417465902774aeb42224f50791022be774ae8cb3d5d91dd0af902224f56441962881e55f7641963e8888f54fcd17341d6628fb1d53cc09f1e44088a7a822823c4524459c27d5d1e427c11e7585240a220793ac1144448123c3ac2249759ccb61599)
(br 117
(k 8 14 0x2a60f225c059c5357c8f31c1dc479fe0b33fc976cc3fd873cc0a7a22489691d429e888c391932c7916531a18d57d850c68f21f5610cb059996afa32cc8c18b30c1b6631c491221732ca48ab22ca6ac214448091fc5dcaf8bbade222c1a32ccaba1ea1dc24c50cf52243d4853e41f42be498a611e2be3dc998a64b84984bb6612e638d98c722c7f0b48f21f25a4910892d24b8584a3b722e6b4afe2d2b2b0e4096e22229c4447f0f509111688a32678b48691191962a6d58659eac295d05996546c0f224519332122aea225387a8cca22187694778464cca22c591e0693cc6e42326cd856646658b444694cb59c3d54322c39a8882cd111110b31fd995745a4349023e93e0fe61c7c84903e9111fc1161f5b961c911831de1b363cd0b4a54c4fd8b5a4bd)
(br 119
(k 7 10 0x6656909f2ec12627cf961c15321cd308f88f91211e429f28c85f8b58b4a8e2d22d6a992669b0e6a8bf97718e0ff27c5747c92602da8e12e7f8224f921c930f4af0f908f23e4d8970d88613e432ec5ad257b0e79815347ca193e1e64baee079a3eb0851c3c93ea981a2c6aa64b84f8a18bd1fc7b5a4cb)
(br 106
(k 8 13 0xb296632c24c24c5b2665784b816c4795ec287a03aada5781e4b316b5b5b91731735b56961c3ec3e89f09b0f90e4af2ac2bc6587d39a1f6c287c84892e08f12e4085e922c287a0491f40fa5e92233c2b211e498ea06547c853e4ab0c289125c122b69f216d63d6961cf71c12a63fc3cd8b0f71e634c8f2862ca04493f24c970b6798658bbb4260d0f2cc16609124c9706b0c2de9021e43d10f0813b2798a98154890f2645bd14b5b5b92d2c38ae8c8879a9e7c87b8cf244574792ac2dc678ff464f5)
(k 8 12 0x13f24c638cb14c16c3e8f50f514c1ea5946b31c0e4b49964b8489990e38bdbfaccac264431c12e2992215f2ba48b227a856479122e6966d9816d25cb324424c2242d9661e5b917f2cab4b0e03d4913fc3909726c25ccb0a307f93f5ecb496617b2ca488790815a4970813e4b72ac33cc599915319e6650f1690b743d430b49120f725cab1692dccb05a49307a8532443d56925db30970c595e2dcf90b9b16b4b0e2d228c578b284296e316266b395e7c810248b2231647dcd25cab3ccd3)))))
(br 68
(br 204
(k 8 13 0x15e024c81675653ac24c6183ac678fe1d6176a9b3a40854d9d1d63d48f16f0ce8f53ac8f2dd4311f068a3e5bc3627a91e1ea9b96e3fa11ece8a99ea0a67596633a44cb78204d323caf3cc2cc13e3f96e1e6d28778eb0ef4648f07a9c12cc27c7f1da0aeb0a7684f8b74648f5bc0bb166408478530fe3b5c118f1da8c93e1d60873ac7791e61aa66584283ed6b30c0e44b8a32dc15e2cdb30d116615e2d8a396b0ac92e59457aee51b3a7981e4b70c316e65830cb314ceb18518529c1d631e32c9f9a2ce84dc9f614b73b51b0b716607d97e77aca0b73dc799962d611645cb30d32dcf5053a3e32c2dc598fa1262dc3cc879662eeae8af993027cd343d65644f50b30b347c3bc599962be54c67c87aba7ab0a1d57045747d1532ba7ab920f50b62a82d6245c167c3bd0f57416b11e2d9e61365d8b720408785b1eac7b9e21eb3b82694f9674530a317e0ef674f5464d5)
(br 180
(k 6 10 0x10f1a65eb3a53c29e7ab0a0659e6688618bb9e65e83bc5e9960cb17a7596e11e6b468868aee799020a1977674bd30a6aac21ea0ef34422c2fcef2040fa2eceb1de5e8759866585e8b33cc204c28f50d9b0a2045335553)
(br 172
(k 8 12 0xf33445e9530599650ceb4a5e9e69b82ccd108f3ac2dc5e9da8d826cf70bd3bc6140b67cb3a5945335433ae88298ed0f930a75a361e616665aa616e3cd370531de6a8f208dae6e096111f6345ccfe8bdac23e89b9ba31e17a1aae09661611a54315d1f20cb1aa2f9972f51f5b42f440831abb8eb32c63475902a982f4f34dc1dac685e9d68d85b4269f20ef574cb0b6aee4cc8797a2ba04d47cf914c8c9aaceb9218523c598204cb1fd30a0ed50d6d2f58f03ccbd5b44082f4409deb082ee779963cd530ed46c2c2d99193551f0dd595e1)
(k 8 11 0x1610c354c23e40875ac25b8439d72d62daa3859828eb68c2579021661662bd4716e15e40ac22d6a99e612e17a16c25cb696668857847d6b30c25c214c39465b9ba1a55945e9d68d86ac8fb0a1c92f56d0ef3d430c3bd650b6892136488724311c91244d061214bd0ef0b316e429eace8498a709b0cf3d4bb0bd9e6598698f72dc533541d68d83bc8f32c17e779aa0cf13e8d81d68d86145d1da4793e658698ef3546d0b70b71d68d88f8bf0b71a63bcf5354f9076a362d63b4cb075a361d632860ceb584b757519))))
(br 94
(k 7 14 0x32c2c25ac91068a8e54cc590279827eea88d8d51eee488d965764b4b3a17e33a4d8b36142c21f5cd0ef1d6ce865c6ac674dc35679ac2c2b4a1e606a9a5724e8b3a0f7354ab26c1deb597e2cd6d0778c21de2ac7d20410275816648969344f31a55916f1c11ab28e2dd6d16b28ea99e60d33ccab062d6d34413e5989b3ad1b0bf01b5b95b49b0bf069b0e2ac9b1c4d50eb1de34403dc5b26c559aa3885591b0d59d214f9)
(br 72
(br 124
(k 7 10 0x77a3ec8aa62ac1773ad6f2dc09f3d4b70af9ea0dd47c7a902599530564972cc2dc4f9a211e26cd32acf30cf0ce8ab33d650fb47c2dc18c4b966798b29d68d8618b70f52ac51c5b84087a95f6843dcb7705dd0fb08731e8f8c38ab3d56d1a503b96eb68d2b321ea0756756d824248820f726c34c4d8bf2ac12647cc30b711f2acf70ab3d4a71c4d5)
(br 140
(k 7 11 0x1d647c1fe369ea306306ae87687a9d6a196e12e19e7f830c574ab3fcdd0a719e0c73fc679ba16e2cc322afb1a60c44c853ad7346c15634c1661c829b0a15627d8b09f059af6678da7f9ba19e7684cc2ed6f27c69cbd84385d0d24fb0a0b37243a62e6d3b32fa822654c1953327c8f09f2cd8511423c0999531e48f27cbb08f2cc6d3ad11)
(k 8 12 0x6142cc813ac222cc809a59a224096e1a613e26cbb1de6a84086386b0f527cd109f1a655863469b3220450c6751f344b73cc08137430a409d6888628a18c28d162c27c7baa6598204b31a60ff27c699a2559e634827cb30f333c46c799d60b33cc758758eeb280ff1c4ab16e768344970b709b25cab09f07fb822e96679a3e0cf14e76829c8f06959d66427d852cceb4442223bc229cd1cd081675a5664176d58768d9902062ea86ab3a8f8d287583534acc83acb316d20487ba288b0a1de3ac598d08cebb2428778799ba8f8768f304d91e0a6599d688843c75b3ab2aba2483a2538eb46c57430c27cab61476827c5391e08f29c6196675a221771a2574c5025c35a3e689560d118c50c09f47cd10cbb0aae94317cff0c28b2aba6e842965344972ccf31a559)))
(k 7 10 0x2c25b8ef19d14308f9663acb71562e9e60cb27c7583449f09f1a618e30a585c5444ab15e798d219e1d613ea9ad20932cc698ef0b309304d8a66596e758f2ac8558eb05bc5b27c5581095e79826c791ea2c24982ad1f37424ceb2dcf9)))))
(br 198
(br 136
(br 117
(k 8 13 0x19902285386a2be54cb096647b0a3c823cb717e4085b51b11a204bd0bf0638ba538bd1332041465f88c9a526c53b1614e1532048d936a1826634c6909988a8c93e18e2321a49f29c27c1024f96e4d91e332204204690ceaba1a96cc4fd9d61406ac28f2ac827c8f06346cd90439861fe0ba0d48f27d192cc910bd0811b230a3c81e49f6ec450bd13627c5b0154c78c58b6c290216d68415f464695590acb76cc8f22ca05b62c9f245851148f16f35a3523523326a5c3195e515d17ab6a861fe22c22c8d0564332c391957c7961421446aba2da1b311585204b701a5852ba5393e08b244bd2ccb9)
(k 8 12 0x5586927c2c2b48810a30ab0af27c15e4f86a65858c6d30cd923408b1ec1a4852cc4f8598368d220410a5998e1665acbf2ac5742ac348da619221f927c3448d0b31a64880d4d130a2447916917a04090e6e922ac85589b0b324c374558af1664f8688b690a5e869427d3726c46c2983688f86727e2992e5992204b96e2bc450344b715e6e85792e2d8344c29612dd37234d902cd876141224f82289110a59aba31631481012222b4a21c9719e6985b5a510e4fc10ab69666897279834a5c9e608f97279aee0314910c531cb93cd3f057c9f244ac8c2810e328615991149f5745ec4f91324424458db911f18a61599204b933ced))
(br 106
(br 121
(k 8 13 0x368f95b4b3062ca19725781023e48913420427c5dc57d9125c890c5ad21ac13f57c972248d614b305848132c0f230a409725785a4810b90ff0d646b0a5987ad98448564891461592246c83d26cbd0810f232c23426638b4a4d95e0299f2468684970409fe7d8408cf22c5dc468bb9b208b16c6c90209716cf914c892cd9d03e46193632cbd08914625c11e24c9732cb90cb1a526c11e7c8b094325cb92bc6144287f9020478b67f8af8c8b423fc9722415f16c25c6d6145c8f91c35a48d18606d24c2245c9fe45966c387c8579720b93e459ad602f56d2e48504b89f26c91564ab)
(br 119
(k 7 12 0x16f065a761f261834caf2a633c8170c11e698ff4fc5dc1feb4b86a18ce87f92e1852d21f261b1e1655a4ff70c0ff112bb9691f2ce85c8a314e7d87c97747d970499a69fafe1221227c8698c32241f261b0e1128c82d8cf30e5c861824cc307c92633cb934ca70c31f24fcaf0f91120bf3e431632cbf2259d07f85756930c891f2c381b45ccf92251928d6b)
(k 8 13 0x24ca716608d675610ce94e23c59ad6089674b5a1e15610250d170813fc097224b3044a3653986163684af8b59850c2966b0a320da5597e04dac64898e7d80cf5a4713e41662d86d0498f27c8678ac829c8f1667c9a638b0a1b232c19e18b0a32830a7c94e48829c7db0a07f9662986511f0aca325f84785fa3251811e7fb0e1595acb0a3259b0a36823427c4d6744642dc29c59ad6c5853abec29f2449c203193b2ec33d6b26c1f24894e0a7244d78ae9af058d995dc7f9176757f15d03d6ccc384895608b26c224a76756b23c3e408927c7c9362986c85853f27c2d62dcab1767c94e8f813640afe17e9d814c890ac9696745845325cb705f9331ec1725b92e559f60bd5645b48905db7658c1025c88913461d6d0af6756902bd9d26ccf50cf7)))
(br 176
(br 101
(k 8 13 0x7f9592321de3acb90dd1a26c8598a1870ad2135e51696742ccdd214194b48b4b3a16e13e344ff3742d27f46533a1766758523c1decc8d90f299d6843bc70b1eb4a3e17a3845ec1fe5dae6ce854c29d5f3ac3649306d385852cc890eb0b918a0bd18a75ad23740b9026dc9684b49b25b98a2990217a4285e8c30810d28c2194b699d5a48f0e134a8f8368408a66742f56d2cc890543cc3659306cb422862da599127583644098a3325654337403cd990848136461c68ada37416d23c6cc144af3fcd1057a8647c59902448bd02ecd9204c55a595)
(br 121
(br 75
(k 7 11 0x9f8d13640f24f8558af12623e5b9f21a26c91a1fe1562dc9d8f215630c68817a7da7e248d28f2ac859830e3dda52cc2d2d29a21a9b24883bc4d97a27608f102ce96d34434a409b259822c81040a7e23d590468da204ff2bc20457d370811c42762f46c966c585e8d90d926c5b4ce9a2d28688650bfa764090e5b91239a5b42d2195e50699f6c28688d22fe0b71a6c2aca2fe2fec59b229b661b2332b2834cd147d8702bda519962cd92acb9)
(br 127
(k 7 9 0x2d21263c84f9b20d09a23c8578688b61462ad372d26c91a0599a23c82e659a867b88f96556418a5186e9566c9220d12dc1f65a4ef2bc4ec08d5a59d2da689664484f8af06298e27e5785ecb9a7e344b36cc2d26c8af0b69a259b0e2acb9)
(br 49
(k 7 11 0x24ccc91a2442dc56461c4911a599120b324c5646c92216e2cc8923c2fe1125196e11233c344f72cc5790207db0ad99872e43dc24caf02dc57b16af8204d90f21eb3a14615e408578b324c6902dcd10b7126afb4215e2cc2bc8114f2be332b296ed984fcb70b92bc23e23cd12cd6b61e030689660578b324c8d0b316e449f210eac87c8ac92209b2f45b8b32248f16d0b315e2f4552040d12cdb31851655b5872e5e9)
(k 8 12 0x6e92213f0c24995e16b2b2ef8598af6cc691730930b32dd1f09fb4a235d52ac27e204af0af5ac5a49f8dd2dc2dcc308112617a0f26c9652dcd161c4ec1e43890b34c27c6387351f2dcd10b293b37405d1025b9122e4d121c15e6e82a9a2c585e89f18728c30a3882048921caf3bc0b324c4fb661d62dd870d12d203bc5b2bdb30b361cb9047cd13e45c96e46823d9d0af166c3857b660af21c77ab226e0a6df859b161f223e6890e5b91213f5b42cc5b98a2262bc5e80f26896e2bd3b154810bde9))))
(br 91
(k 8 15 0x1121121ab3a0911025584d8ab1192cdbf0b30b32444284297a1a240b4a7b83dc7f9b20fb15e7c8146409fe6c91a1fe62c20430cff50c15e15e13b3a0ee2bc5305d90a11a578fe7d9126e821c5db1e60c2e440abe3161f650cbb214081225990893e40628afb0a29972cc95903fabe7cb6610a7e41b362cb90c591e30a59912ccb0eb2860d5d143114114b308d04691e449f212628c318ff0519fe299026c8674c3b060b91b2c3853b3a3ec29cb357cbd0b795f6b49f818accb5a2be9f966204564cc8c28599023c82cd85464870bdb665a45a46cb92465a50a72ed3b3ac1f623c3fc1d05197e2cc6148f3e428c1948f199057cb5b3a5d8b35a4ff344890d9044ad26887593f0c55a55d05d0d911585244e1)
(k 8 11 0x1025acff3743ec2ccff38456427cb999d5a4ef0810409b26748cb3261ceb0ab19967424c3fcab02bc89122599867d818ca996633cf707c9565941127f95e1ee18e7f87f9860f72047f99e6c9ba0cf09317e7d83c9591b27f91a16647c614b2ab23649107f97e0ff2fca30f91ba13e6895e0c63fc3e59d03fddd6642beccbaac2966449c21023fc27e598c59724986182259915f3e59d0618ff6658759429c18cc388128c30cb3016c8f2fc2cca71864f9b213f24c57da10b3172c7857d3f564bd3ad1b))))
(br 206
(br 161
(k 8 14 0x538b32ba0d12c66c8315691e5991690b71666891215d146598ae8d12dc9105a489028c836fcc59b25b86e8eb2cc810b30b59ba5b83746595e1ba5b8b35742bc664b496e6882059906595e2dc59aba4685987696e488922ba2042243cc9734420419668912578665692b21226e81e5c33acb32141bab18489a22043fc13e595693cd8b08d07986a4883cc91215992ac2da6c8628664dd5ac17a698518d91e339e65b32bbab21fe5641e6c58c50bbab25adfd2cc2cc55877946ddad2a98d7875aca1836bd190d10d17242f4ccaca6c8c79830598c33ad7f0cc8bd2ec1c244897345775651b)
(br 121
(k 8 13 0x32c564ff0a98fe4f827cd92ba1fe13643ab25b8a99592ac0b7344d92f48108d9f2087565d10d111b3e4cc8722ca3aa6c8cc9775a5c10ef2d22a67c846d8b3656d2441a23325583dacc9a2598f22a67c85583455d2dcd923421c4dcbd0b29594dcb70531bf3166c8ac95305b0fe244ff344b32241227444096e4dca9823dab0b68c76ac2f468aeee88d281de48afeeab92ac82bcc71772d6a9ad2388638b315609f112b486a1691df322ac9a21a5564f97b42a6166695e92ba6c8ae8c715d3fca9ad210e6945eab24081a8f91b2062c970d4d92442cc8966485)
(br 141
(br 66
(k 6 10 0x16e05416667ac67c82447a42dc4f8b19c2f09c12259957412416e688d09b92f4d95b41f22db08922026835644f917a0419667b9a26c858d771635ac9b81a80d4d924424c57c9f2257f66559)
(k 8 14 0x1b232e1853e4610f21ee2da6883ad5f0eb62c5d97a6cba21ee2ca75857d7f3440cb28ce109319675abacc91206c9f23c81f2758f21a216e7c9b2e881e46c9fe05b8f26c9ee2ee59432c6cb861b29f9d6cc91a0688bd46437427c5e9d66c8b195309f15c1a6af91e7c85651906a16bda30a3e4b28ae9591f28f8224fb1593acbd0bb9661f55b4234b6ab27c85997a2da689b2e8827ceb0759463586e8f747c13e758f7365992443ac2dc5eab20a9926759f21121261ee4f98a0ff62d6d0631461ee4f8aa6c90204d9ee6c817a12670a2e11e1a25198631623e5196e7d8344e10a3374769fe1c2364f72243746145ea325642be54cae9bacc82bec2b3219957c23c17a4d9f6ac9b2ea81f2478fb3643523447c7682cd850269f2b28598b747ce12444915f15f15e2be75ada1c2b28688bd05e8659d6afb0a0ed13f1f55dcb77455d46427e7580922457f755c956471))
(k 5 6 0x8131428c3dd530a313354c8f2241a24682ac81314dd0811c23dcb3))))
(br 216
(br 56
(k 6 10 0x314559371c53560c5204556142a6409955b40c56a4dd39a0a77d4374798498af922698eb6cc384798498bd34c75b0ec282dcb59ba3ad6d46c47c23e5745eada2d652c19675abec2a3650d19)
(k 8 16 0x9991f0a318a6e87096629e1667341d61e4d904f8ab3648116b2e65c98aa9829c7d96616e1b27fa3e1763e4d483643d6643ad190eb3b573032d192358f57c32c2f4eb05e9727682cca596362c1567d9766cada0b33ac6e83ec9706655f6fceb2e411f224b71d67c87584098a30a644c38f72cc29c7a4ab3ecd959423e8c81f65e912bb8659c223217a5c86a4b9232899d6aea362a659409f2cc5b902081112c3862beac284882cd1b26e44aca7c85accc8598ab14d850c50911123ecb36fc11a62829966c59b2011e59b0a3c98a0bd1873e56d0541e42cc769875b427c5949705989714d87614552e4f305e9c93642f4d482687598a0ff6ccc8844991364dd665650f30d30ff46c5d9d6aea8623e2cc1373e44d0f97343e4dd0375993655d1b91873656d3cc3ace682d67fa321ee58cd937409ad485c8ab09a3759959457461cbd0ff6a56d50c85))
(k 6 8 0x322065565cd06c8ab6841a661d435a416e6c8778f35a4d15b45fcae816b5cda1575cd02ada1187196b4aba061d7f3ccb33456d2e415e2ac2bc47cab0ab32c695a45645b56923471))))))
(br 180
(br 136
(k 8 13 0x9f058c5789f32c58cc31a415e58ccb16330cd92340b36b4810a76142cd5d24424430a658478bb244156899a63c9ea0d32442cc57845b0a16634c13f27c4b95627e599a24684fcb30c51566992234826c16e27e598598ab5959d3448d1e411a2f42995e0972dc204af11430a11a2459d665a516d08f8ce61c9f8c32445e9666c9e607d30a30a6c88a0bb1664f84fcd90f25b85b8bf1548119d0a70a716e27c8f09f2cd850d90cf13e34811ed293e1614fcc70255d09f863d3f2dc9b047b76116105a52fc2ca5b83e93e5990248861cd92f4eb)
(br 106
(br 85
(k 7 10 0x58c6d3643166743cd6d3e47109b1661eeb68c2826cf95b46d0b35747903cd8507991ab68e25e833c4f8ae8da3c8f907b8da2da7c94e0fa1332da7bb1e0bd3dd630cf3d49b0f90d93ec24c999ee5f92217a1dd6a43d4bd59429c7c88d18b2664883ccf511a2f5bd0f71e68eb0a2c22c20fa579f207d5fca18428c20f72c25b933244bd5b42c233cf716d3cc2bc51d7f0b35acf5574b9)
(br 195
(k 7 11 0xae8ae9ea6841ea698ff57c13617ab1b3ab283167aaba0bd2246845798b5946ec59abace899823cef26d855ac684d48754cab527a862da16745ccce82bd5d1f2caadaa183fce11430c7a8ece9de0bd25c15d654ceb42449eeb08a18cb0cb2f43e45e8479432e4af09f1462861473e4116a392e4795edd8478d792e0ff22419c811864f81c440ade2f416f16c8b2e4af2ccf3)
(k 8 14 0xbfada2045fcd09a92c25b434ab58d49a55fcf557405b9a67aaba0b73d43dcd95b49119502eea1bcacc8166a1b3229e316665436f5c15946a4685611990c5ad6d49eaae862c62caf0234af3cc7f966b582cc63823caf16679b86bf87987b912b0b0a32a12209717a3e5772e4172b5850d99775c15945845381f25392205991a799612e5dd18b0ef172538b36f5850f5b304f9761ee5b8664699c25985f85acf52ec5b81216617607d32c9996e7b8ef08b3cc8104f8af2fc598579de16e2bcf705799626c779022c2614f92341ea4785d8b726c594bf2440449367dafe1e6ae88d07995e5ed430ef1e61362bc3cc913e58b07b9b20f736547584bd15f266065b427b8b70f32cc810d90af1eb0e2dd8bf98b18b65c62d33694090af1362cc2cc7132e2a665d853e41ee5b8b32048d05d8b723c1ee5d87b96e4d8228f929c9114c29c598c29020b71024d83dcf929c9104d922204bd0f59d)))
(br 121
(br 176
(k 8 13 0xd08408bd65413ee58930dd33a2f461c4f88f8cb2ac5798a408bd89f2442cc698349732762e6ce92206598751c61da16748d1e42bc27c6596605b9664985993e2e84f84fa7e0ff31587244694bd0579963666749f08593e9f8ce84ba16c391a6c862c60d733142cc4b9732ac6642cd7361cb9574574e28ff30e1a655811265b3a47c5fcfb51c1b232d6b19561d6f1b360d8506917a0f73649117722437e578b9a8e1ee2f69fb42ce85ccbda7e3dc5cc4b8cb34cab0a38ff11c6fd7f0ceabe28e5bd9511360caf61d6d)
(br 206
(k 7 10 0x2adbb0c3a3e598448e230e2ba1666891a429020b33440599126886cb0a46902f687b83dd975cc6146154b7b41773dc7b02f5856ec59a9640aa60d13fc594244110ff15646868869acaa1bda1a60ba5ec7c8a9912388b68598791b2ae90a40b1615d3fc3649f16e17765c3c9560ab3642ca688b70d32ac7923416511a688f211e2ba6884f9666c92216616e409122a62eecb85585b09f11a6caba0ab3756521599)
(k 8 12 0x913d41727ab661b350d651c905c98ab986ccb93d4ca850d99595a90afa3a5746cc11646a3ac983fdb303fcdd2cd87156b5b0a1531561127bb923265fd875b415e2cc409121ee61dc31bd0b6b9ee484085b5c934cab1c116b07fbda7ab0a1fe51d6d61d6f0af0a79566985b55f61d8b1471855ad530b995615e0d634cab1a41fe54d8705ad853e454cc59a62da6895646b8a3886642acd9b6271462c6b46eae6b583d5a50cb6657f5743425c8cc843b62328cc8ab3756506e8e28dd61c2debfae617206597b2e5b36c4f55742ac21db109a0912acdd595a90af3263163fd8706cb0e0bfaba345872e5c55b485)))
(br 161
(br 91
(k 7 12 0xe230e1ba384ab2141ea42b520f70dd204cc9fece86857b0eb62c2ad830eb0af3dd8758451cbb8e48ab30ed8819b6c4ceaf65fd5d0dd344ff07f9ba3acb1b163ce0bd3dc7b0dd2bd615b4374332578314eb6a5b117731634a0f73748fae62c63dd7f0b587d96b2059917b34a62c3666fd6b664d15dcff67565)
(k 8 12 0xcc9c5054c7fb9ee485c956d8861c708eb5cc7ab523161c2558778eb61d610eb0b59a162c8f18b3320d2ac2448812bcff0691b255b3a15611a38869869963724c3b620579027fb3a27624c60cc3a8e17b6b4ff5856d07056f1773fdb11b12ac314c58579990b3204ff6756507f91a1563fcb30ff3d40ef085081675bd3fcaf1eebd82acce95e0c56742bc62956cc96f5fc2e47a8e28a9b3a2d6b0966c38374ff08315e19b3fccc87fbc60b90e2ae98ad4b6221e04091ad08ae8810d11024495e0e2629feceaca2ee10a2ac7b440b3ad09472a60af15642810ad6a8e1567fb62b785dd9532661d615b4cb))
(k 8 13 0x15e07f9f64091218f08751cc19261992045dcbdaba2ba4fc5b4aeb92b79834ec2cc638d99872e4bd3ac15d5cc910b9860d3b23d5d224e10a70f728ed984094761c34aa3b3a1f216661ceb0d10598ab694bd3dd6d04489f30e1669f9d61667082e659af60812cceb3dd5d36411f6657f062b82b282251f0e11ba598f28559022e4c561447c2f4204204af9fe54c897041876148d714710ef1ba2cc23e5cd5d0ef1bab2b82428204c518e23a186ae8384b3081315730691b222440b0a7f88e840840a6610262b0aa9b3a1533bc2167096617a1c23bc89724344558f7061c5cc792cc8d0ae9fe449c215f0890f243966314eb11f18a77a8e0ae855ae66c9ee1021725e87b86cd776646cd87574eb030d7730ece861a3e314ef6846b45ac8f8c2a7630e1fe42d955cd5d0e187bba66291f5b56f584cb)))))
(br 204
(br 194
(br 68
(br 176
(k 8 16 0x364374b78f918b16647d5d2dc1b2ee9aa23e1a13acb332c2ce3163edab3642160813ecb33642dc799d634a13f14e6c8659d659a9603acb35948fabe3ee68ce9b420fb2dc79b161ba3bc3d0811961663ecf31fd7b7741965980c5dd09f0599aa18b7219370dd55ed1d075a7613b2dc59ccb134342b398b1021d6598775a132c3ecc59aa6cabad98d091d166049ace575a105390f0bed0b726c8384cb0a31866ecd28b33542bc619e68f81e63ac931c236e9b8644f342ddd595870659de37407ad29191d43cc3acb305195e32cef2342be62da50ef21c29c5dc469e6599aa2ca11e5ad470c595f2dcb5af67c87785b8d53ec35423a9b90b2dc598a60d52ec9f8c19a75edab1d30b70a6c387d9e11d307d966d9bca9faee408c5a0118b7a462de15759d)
(k 8 13 0x57c574575b31bd61c47ced46c2dcde8ed3cc0d92cc6ac57d372dcf30b2abe5ec5942cc5baee234810c59c224475aba8d830caf2a613e2cc1f657876abe0a62a9023e436e62d656ac33c5b8ed075966188b297b3e5770dd0ed0af70cfb12219675aba8d892ce81868f8799668d8af95d5fc3d43d58b13618659ad616616e0ff28cb315c366b38798870fb2cd774741773cd6557c14643d6b1e6c5b3a0a70afaf6364b346c23c8f8b35ac06c9e659a361fe2bed0afe2a657d6b61c166bb8bb9020f360cb2abe0b7166b58f362d9d14c57c2f6afafe2be54d6b464d5))
(br 92
(br 176
(k 7 10 0x3653b1220b31963ecd91dd3ac1966acd908d4455d1f28c8234489b2166758888c71b21667590211a1b22cc911f20c21de3ac292057b23a0eb1834ec4dc4fcb36acd90d318b3ad11575b30a395d3645bc75a2227e4dcc584fd6b70cbd83acaf8ff2cdf959587)
(k 8 13 0x61cb5827c7908f25ced3cc3ac598758ed0eb1da49aca0b33accb048827c53204b33651b04595616528d8706c9f62ca1023ecd92cd1b0af23a59c3d55d1674641eaae8d0acec3afe0f90f32cd3b1672b260ca3ae60599b215ebdb66166c3acab59aa0c725c1e64f8ba11b24459c4d8f22f632c8b0f315362c44c5bcf359c9f7f41d6af87584fabe1593157b3b5cd03c8eb3764f80ed1246ad7f3cc9f0798f20eb4649131c30eb287991327c27c7911a35ace0f51e43d42e9220eb2343c870565075a263cc9f2444523c18713e4888d3ac3ac5586cb0e79966ae8c38d30b331634cf315f05958b14db3079916c39d604f9d62ca67b1619e2be26cd288d1e48f0cf314ed20511))
(br 72
(k 8 11 0x47c0b3475e93643746c9e60dd1ee8f84f80d4a77a4d90dbb4e60cb2806a599c23751f1242cc6182345b9f22087787c8d92cc353cd9d1d5276594ce82dc79b3a3c84fcb70229d69da321562cc3151b04f86a5b85b859b4a2341665b88a149b2b08d28b58ca07991e4f86a08a2ba5ada50bf14e1abd227e1486c8e10976cc6cc14e8e95f6743556410eee8af8c5853abece86a2fe73457cbdb3a209f26a8375b7106306af87985997b3ac79051a6e0b7356052ae9662de2ee574b330cf309f08f2cceb36408a768d30618ab13e19e369ba7f827cd3aba34e5ed8318b5bceb46511)
(k 8 12 0x13e8e82ad1b09313e79bd23e43ac46cf902ac4f9e609f93ed5a36f49b2ce854c3cc00cb714c7d9b20ee8d5b3a798b73e5e95843d279a221aa05b354f90d512427c0ba5851b1aa7c83ec3cc5d46c27c9b8f344414632c5b3545136433a659110559065842ecc5a222c215647d111ea0e814c7dac2354650370fb0ba1856111b1e61e688bd2629b20b708b2cc6751b17430eee99d5842cc1e659af61ea16b23c3ccb36f587041674d53e4810cb09b10f2ccd52220d51d6ce85985bc9f23d111610fb136166879aa7c8821de2be5cc1d6ceab21113ad192cc0eb1751b02de4f91e75a225383556711e3ac599961a8798364b291e8d87986c8eb46d9d0d396e1d6658798778eb32de9584c51e48d))))
(br 178
(br 206
(br 68
(k 7 13 0x2bc2ee28db706e9772dd8b0779021966895e36e62c5d05b9a242a8617b2ccf31874dc3b47585dceb5743acf90eb0d92f615e299f24283b4a31d60b7374768eb2040bf27e518374b75ecfb1d67c8928d8af8571e623c1d6d28bd9c28d8598af0eb46c6583ecdd15f0cb12662c533acb72041c2374658f35ec878658b72043847991e68ac21e60b715d770d90d358479abe13b28c8783bc799f2bdb162ee3e41f67c96e0cf1febd90f2cc3cd5f14cd5)
(k 8 12 0x6e8bbb6e488578445f50cf1d6382bbb6e488f49f531479075ac21d68d80fae085b90a2acf307592607d1ba708920eb1342ac7d2151b0459561a62ad8b2be0f769441354913e40bd9770a70496eeb87f88d9ee4f86e84dcdd1430c53cd5d27c1961762bc9b6f4628444af93e2867a9ba4083cd3f081374d12344443e4d506ea3658416675a2205b8fa3dcf9355d71110888f37643cc889ba1e48db1607d46c2225b9e6af93e07f1667c87991b37485244d9))
(br 176
(k 8 13 0xf3326326c78364dd0b93157309fae610498a374d95bc1ba314d91731095631e60c3846e82dd8f3153f0599d613f1d63ebca314224dd18b13f079a7e62b8e27e63dd36ac3641ba5590a0dd1d69fa3632ca75edb36b432a9f8c9aee1af7943645c98a16e3265dc9f3757b01ee4098a13e6e9b23e43e4b92ac364af8dd0dd1f2365950b90853ac322599b2bb94b1c72be4dc6bc6e4b5bce06a9127089a17227e8da6e1e685bca22232c4f874c817641d65b9f20eb2043bcf92e4c50d926e42cdd5edb30e10eb0ff1d62690b79415e9b9ba0fa42c6e8c53e40faf28858b3374629b20799a2081315d910b26e314f9794b961ddd)
(k 8 12 0x62ae65ac2e42e5b31561b4774aeb6ea188d88d89a02dd6b3fc8d9126e82e444aee0892de3ca5c8fe17255a86d890a1432cc2d6c3aba036956a1bca15618b30e44ad67a9aa0598d9859b0e758fa166166ae9ba3ba629b20eb7743167ab7a114794de8f2bceae81f55d1da0ddb16f29d6148b98ae9ea316092e5110d98ab50c3168d943134236449ba076ae68d8b3ad61d61567a86d060cb9775b70b931543065ad60b915eee82e47f156f2a8642b621221b33ac3ccd10ed040b6675b5a1a211a204f56f4b944462c1663d46d5dc18b5dd7b2e443cbd9f21eaae84887c972559aad4850cafbba5743743e44487cbca374f30b91566cd430c5ad650c50c2e444a36268798c391b156468559f205b9a27f9126ebb2428b581725795f58db311b17727eb5b0e0f4a7ed28f5574d50167316d69dd3fcdd3647743aceebca0eb204f50eb0eb50c268f5764b944591)))
(br 174
(br 92
(k 8 12 0x62c2cc2cc6c9e646d77062c9f16ea191b3ac1567982dceb50c1d6a191b0ca236195cd059855afe798758cf50cf5764684d483cd7709b8ca75bca3b2316d0b9ae290a0d91f450cf503ccc88fa6c8bb8b99912fe9f9eac386c81eeb599e7a9566a8658658d9a767582dceb21413e578c50d68f211a24bb21cd18a558d2b660b3715876841962dde5224d958432c67833d0f34c19160d3f1615dc5585dc970d92cd873cc2ce79863a7e1772e64f99e768064810b30ed24c5d0930971365b99630e316033922afafe0fa2be1f5191dabbb562fea38d08bb9bd3fa3d58b5bc9f3ad11)
(br 68
(k 8 10 0x2dd432361a15dc1b23d4eb50c3ad1b1770b791e1667fa8642b621fe1a310a57aee17f0dd1d6c59fea186e86eb621b15cc910c1ae675a36ce833a7799e2e6758b999d3745cc6e8eb46c2041b29f8ceaee708c188504b9666c8bb8b797714d3b3ac19d28caf1b26e96e17f14747461da13ac1c23e9ba3422324ecce91e0c33bd1f0d89d61b2674e12cd7732d6106c8fa166166879ea2ee2feaf89f97762d9d0d90b99616840f7684e49b2fe8fa19e0d32dc28cb35acbf9ea27e10f1b259aee57d9d14cd5)
(k 8 13 0x674dd2041ba8887782cd5f0d4695f51113759d24410a6a9110c52d60c74fd8308f8d51961e688b3e1de32c8889143d7767479046c65b3a0cb67c7901e4cb222cf9a24686e8eb075ac25b8674c19d60eb674850dd47d1b07f87f93e6e8679da34e17f57c5fcbbb160bf62d6f27ceb444914645ac13e79827cf33caecb3a07d27c578b395613e2ee374ab32c1633dd3f1d617725c174b31e612675b42374b7584166b0963027c9f9d6b096e05b83e96627e68b82ce8bf80a5c167423c674b71563390a13e02acb311467695613cc3cc07d2ccf30a996675b4e08f27e7582acb33cc9f44427cd385599e0fb58c3fc799ea9f9aa488678889ba1d60fa0eb2dcc50c3b8a654dd69c3ac654dd32c0eb61c7d0b79612dc559bac886281249b6f415628dbf1766e826dbd3559d2041e6af83cd371f41e69f98a26e2224888896132a409ba4f826e79a7e22258424429374d1234d9)))
(k 6 12 0x11658c0f34fc758214f31966eafe1e63558370c3cc6a8b9a96cf8450b71de1221662dc893ccd16744642f6bb8bdb567940b33cd771ba689121221ba2048965561))))
(br 174
(br 92
(br 172
(k 6 11 0x3cc5ecd487997b685c503b5771833ad6d0eb6441a655812e33dc1244b390f3b42cc6c8dd8b334a489d6c2a222ee1b29f83ec799b2c2833cf718527e2ccf32acd5)
(br 212
(k 7 11 0x3bcc59a117705192e2cd870850f71f4ab35411f27e778eb61d61055850cf50ab5957b0bf9ea879aa18747d611d9079b0e342b9ac230e2acd57e4790f52360932cc559873cc12ebb8cf35413f166558ef47c0b3755a15cd61244224355bd046d97112b6834c57afe6f43cc8d851cab355975957714309b2ee316dea360d9b2262d432145cd613ac1a63ddb32d60973b4244e19d68d8d59650f52acd5615b1)
(k 8 12 0x559ee79b0a15633c5fceb2143ac5ad857146149f89f89f96b614ab0684f32cc3cd3f61cd507d05796633c2fe59a7e2987993f3ad110c385dd876ad610f51871a53556b2220b2b16b5b9a0f32ac2c619e2ccf72ad830c561d6168459c58c75a861e6156678eb0f309f3ac6789af2848875b163edcd0799aa19e4fd6b3d591012e559ee7984fc59b0e0fb5dc2bcf313f2ac705875fcd50e8859b4e62c53059a7e75a220fb2bc6853f0791127b8204f72ac16b71da10f71e6d5b0eb0b0aec88d9910b9a36c287659121437a12204f91e4885991ad8b0a644eb44430a30ad996632c7d8ef04196f3fc678b786296f5dc5cd832dceb58519)))
(br 108
(br 176
(k 8 12 0x2bc558d097f1a161ccb04b82285d2ccf71b33ac27cdd2dc2e6bb8d2b420b33ec6eac61b3146598dd09f3ad8718b18767461da116d156163684d5075b425bb229f9222c62bc27e758204b33dc7096e03859d5dcaf07bb2261da132c674d08c59a114cd522461ce688913f183684f2ada0f73ac24461c6a9111b444aee30ed0b4a5e827e75a221126585bc6e9fe17a7b8599d65ba3211261c9b8156688c5685630559aa7d86786296617a3664695e04893e2ad85059cb715e46b229f8599c90ab16e2cdb308d2bc1ba4689212651b0e79867c27cff6cc51d7f02fcb72cd3f3ac27c61cc2822b4a362ca96e1025e858c204b32dc893ddd9)
(k 8 14 0x810538ab214dd0812cc2cc2ccf71b10598f70ab1669fb22ec8d8959104b2a1b34dc7bb22ecafe4281660ff4fcd12da4886891ae8875831cd118a9f84dd3f30e5b43dcb697a0b724c4f98a599021563dc2cd048298bd56469cc59537a4812159d3cc3cc558479d60a99ee75837419e57858cdd2dc893fca9892ce83cc75b0e2de54cf705b9ba15628ccf58c8550c0578a2104bd26c0fa409660f7029af662c57b3a2accf50c1ee448c38999ee2bde90f756430e4496630a3a211246b3a0f7225c116d0299472259d7240d457c891d1615595dc3dc2ccf34fd7f09b17a0f76745599e1912de9b83ccc73d46443ed9d58d3f0f31f659ad66a82ce558c3122b18c38af057953115bb16f30a33da513f30e2f4b33cc54c2cd3f3ad11))
(br 172
(k 8 12 0x913741952fea191a0e17843c90ae2846c46c89744408bf95302acd116634837481214f30f30f31d65e88504d9d62487987998e059abe5e9d6d5a36488758799020813cd770a99e614631c2f4eb46d830488f318ae88698449d640815e44ba22047114305e9d68d892bfb92ce816e249d62f414e7681bf46d83674674b6b2a13611b1365992631c166d3bc2c29d617f3fc54c7f87989f9feceb0a2de3fd95374914442245fdc905dda12667792210216616643d9d1e43bc26c53a7e488bd8b706d38428cef224530792acd5)
(k 8 14 0xdd47c6746e9661ba3282459138a0dd47c6f41ba6ccb70b33fd9509b23e35659b0ab9861577059ae6708b99d62eb620b311a0b35cc9117ad8847c5e922e4851cb306eaf63ac8911f17a489a903ad952242f491726091b10518eb70c2cc5e8924487906298b1ba8f8c597a48ba2cea36057b3a3880cb3fdb12146c5910248519227fb3a6e87a8a999675a860698e482d30a072ca9fe6e84f84f99e768b985ccb33065bd1b0d596f23cd3014ba216e614657040ba062c9f2dc6511595724eb24511028cff2bc658655112442dc6584f8bba7e08f2cda72de34ec185b96f0b760d73244eb1770bb912479de0b75dc29d47054c932de60d1b1772de60cb75cc30a374374c28e21e48d0b3224cb38561))))
(br 194
(k 8 15 0x11aaf95946c1fe53d6d2b233a61d5f0ab30e1f6c983fcacace2b2afb3a7981fe8f8fb29eb696719d1a161d5f5fc26e33ade8d999d3dc1128f99d46d7b2de61d6b3542e42e4af08d8ab5645318615f2de8d87655f61ceb44446c2d6599ee2765ac29c298ab2328db421fe1062444b8bf9c3276318bb22614f684ecb9a1e6d6b66675ab17f11b1eed086a8cb366675ab52c2363dc3cd6d6e428c5ac51cb5b2659a32b781e659ad614ea38598c531611351d776ac1ee1d661b662d679875a26d08316d1875a261ab30cf36e56d1473566e59d61d61)
(br 178
(k 7 10 0xb08b08b08d20bdab2b08d56cdcd1c13d40ab5bcc38758f91a56131444464c7b8f95841432bc7bac27d47f0f70b09ee598cf1613e4ab1611615dc3ade90a39e6372b09f2c3ada2ee61ca582b26e497161225773441633557702cd1b5ecc39e61661bd1663e99e7b89b88998746ceb2f4214704dc9aa21eb0864cf71613cd87042a362d643c7b8fb355633e59d)
(k 8 13 0xf31d60bd355776747441e6e4ac218774433c61c89355c11770b93ac2e48519d30e6a83ad1103ed9311b3adc9585ad2043922ac40ac22221e6b0b262221e60f75eda1040b42598895857734415964c685432cc5645849b1a230e1786751b30e09f46cd10cbab261966bb8ac869d9314e236bb9667d85c82ad7735431e5985acb364c0b6798799432cd77584f70b90bfb0e8d9d65e858c7d8eb46c12e2045b83a863dfd3dae7a36448c38c38ab2dc2251b0d423661c8d0c38fa5ebf215664416f23c357455958458c58463d6367409b234af1eec38468538bf163104912acd53e56d))))))))
(br 108
(br 198
(br 94
(br 106
(br 123
(k 7 11 0x1f66992e5c8a709114e34a1344c84ca3a0be2dc9126c1462bcbf05ac5f0913e46f0f92649b09d9d05b92e2c213213257ada136489f2c38276b49720810f91bda518a4892a16d26c29c5b45b42b8478daac837a3a4d9120920fb1cc429125c85f8b722e27e4ecfb244ab)
(br 115
(k 7 11 0x5589b09b33c63c2b2bb9191149708116b1bc4c9661a65a41a65b92e04489926d6d02556b1bcb92cd8705b90f60c5d8cb887b06c98c18bb5dc63c136598ab10c5b4b0b062ed6909b05c89b6949533d630b69025644642ec5b9022546f0c3ada1763782da2f849675592642fe4d8d30c513726cf32443cc6984a90a30616eb099325cb94fc16e25c6f08f17e2763592210212243c6f2542ccb085989704aab2b294f2041e60e6598be43c6f264af)
(k 8 12 0xac843d592542eccb811a3795e2dd1304c8bf2b2b5a1e0b189b11ab689109c2445848788d5649533cf913f34a4dc2bcb30af0922c2c98afa764088989f932193264810d327e1a64fc5fc496fc5842ad6d1227c8ded082764cb0a1a64fd6109934a0bec98449f2ce89d8399f208125c3783191346c69b4a4a834cb68c53e4c9956ac86785788a0a73e446c26cd333da509f99e31d370cf06f2ca57966b59e62b22da4c858c44ab24a82fd634ec734465611610aac784c8810599262342c29d9028c842956b68408890810f419d2243cc9d902d282491a4a846956ac93604b9a62f85acbf1a6c986cc972c61a62be5fa7e9d9721726742766283785b2c6d292a0bf3e49f81bc9b58cab244fb)))
(br 210
(br 116
(k 7 12 0x254b90b08b59774dd592242de67bd20955a54f0879f957c16f6d59730aac85657b585e105baba564565616ac17e598599e60ce8de8999e2d629eb48caac20b5b0ad98b5b3aacb268d8b09931f62c21df785590da99d5659322e30ccf19d2babb82e54f5a5630b30b32dc2ba5982e4e4966b09ce2be172ae9613ad87)
(br 136
(k 6 11 0xb905cac213e33d5964c5642e55f2dc2342c2d585b55f2b2f491223225d7b146578bb85c84525c26ccf34c5dc102214b912259b0e33a2c2c38af99346ceb)
(k 8 13 0x895b45b458caeb162d614e5badea189b879a861935b411d64db95651b0ac9a6040889725593ec565431259d0c3bda2da6e4565ed204154564ce9ee9b8c728605bb7238ee4ada07cadadc85bab2f6a364c8c288b87bad6c982656d16d5a42de3dce7b1e0b1ade5d8d9ad6f0844b42ac9f21221125a4b9075b925a481091048b924c85c8920972442a85c8924988c8d5b263569d902d085a4b9067b924656d5ac4ecc99b517b3264b85989d99325c990b795e12a64d1b35624ab27985accf1930c992ebd96b5641265ada15a5430c296d102214224914642641eec98cf1d61664c922e4813e3dde563c58d6d0e765446cb18c52dad08c78d0848b1eb6b92b486296b1a16143a2725b50a79633dc971fc2d6e4b3a0539ee59834cb7912214f92ad592dd61)))
(br 197
(k 8 14 0x2c2249931614ecf306f132172124af14343cc99d22be50c15e8588d8b095e599e612a64ce924c1724a8ab12609526413b465612ccaf1611616c5870b91613cc45c678a78af22e33c933e458445d9d232c9a3613224d4308e8de0590925c92a43c255933a5a10b099e0f961c1f2858ae966d887c99367442c59ac27982ccf350c3268e85845f0951f6c990f2e4e95ac614236c2b6208d2bce90f29692445a4b95842c68d8b4ac23ae58d1d05988546c5a5612459d1610e485dad2b09ce2ee57ceb1611617fc584930e4ac2d89e62c62da0eb46d9d1d2f48245617241161c122b084dc598de79a3211d122ce8ae99d3cc2d2244e71873cd612acb70578afa6e2360be64c232b0a76579667986785b9bb0b72cd873ad11)
(br 93
(k 7 12 0x6784d8c539c27e629d62c208a2ccd30af04d8c31664f8a70992bcf93ed1b1691532642bc2f9f616e75a86166205111dd0e71bc15eac9f6073ab2b084fa6e2c66385656116333c85baa2f90f11d05b26e378890b09ce3ac992dce9)
(br 54
(k 8 10 0xc9ac21322b2b08490b6b62584f946c5fc30a1d6ac8fe2d65843acdcab234b262b2879d218f16675a2230a5bc8d854d6b2861f28db620c7855ab27ca363262329d88c89dad6b684fdc9156ac9e6b08ac9432c230a5641324d8d227e36ab18bec990f3a43262329d8eb24464c75ada88c1a08993f1cf68559584166488da96d2144642162cd6b5b5613cc474b68a9b622dab081255946c5854326430a8e8315b51b5372348598af1852c2d0b66ac9d20c29197442cd6d3cc66ceb445bf)
(br 2
(k 7 13 0x2cd851432dc29cf309f1f20555644916e14e79b3a1f658c09f8892bcfb14e4089b90b24cf311f28645c1fca72dd6102bc8929c27e3f9d6888498579f67485648e8e62da57846c46ceb1a6ac83b9af4745781ee409e62de54d430b746c910ce8e94dc50d532370e8c6047cb7204639220f946caf03ecdd1f26885656126e7382dc579ba3e56b1cdcf0409d61a25ac730bf18e1363ac7c96e488af66c99)
(k 8 14 0x2a65845bc13e264166449720b34fc74d69244e704649107f1565a48c972599ee28673c5a5b53ad612dc0912cd9d093089565611590d0ab2b090a26434c214264af3dc18e4d84c95e7d8921a6166159675431872de58cb5ac27b8564a1932306b09d65ba3630a30a5b5870fe1662542545992236a0ab17259ada4287c9850c75b4996c44dc54cf909b96d5744dd5f2dd9d02cd6d2bc244698c60d9a76b4b6a12223e29ccf08112259a32b09e60b09ba62857a8628617222b762a6585370b68b9214488af2cc50c0b722448b6a599d688846c9b09b11a1ce4a9720952e42363f8bf1323ec9b214195584b196e3985853f26e0e71323ec9b58cc70af95946c1b93cd6b5bc5641e6468be2dd612bce9)))))))
(br 70
(br 74
(k 8 11 0xe12ca1c21f2ac81767dab224b3a05b34c374ff5841f6ac9320bb1ec1591259d0e1584a31591ba4ca860c30931a59506999325c27e37e67b3211f42cf2ad2b09727980bb0f49b1860f92ec5f85a7d861844c28d6b2fda50b617e0992fca30f919e57ac670834c678f22d216c9b9e614314c379ee0f24fc64c973ecb935407f8b18a61fe44c1b46164c29e8989ba162f84fa1e67ab2578378970a79e61e664c9734c6184dc530af0af7545f053d1314d9304185ac8309358c9b95e298c377ccf2e4e9)
(br 104
(k 7 12 0x8d94309ba365f8b70972e429c558c30f35a40912dcf34fc17c1fe2a96e6e816e8d9227c87c833d1b2fc1e67f83dd592c61e67f9225b90ace8ae9591596444fc7cada0dd6445642aadae282dc448dd1b93cdd115d23a286acb32ce9322da156ac85c8b485b8b6b69e68885b8618b750c2dc42d9517211b69485837467a16f086545ca16ccad2798798dd3ec1e62dc9b3e561)
(br 76
(k 7 12 0xbb8df9ba2ee374450e901d2578c365c6147d97644aee35a65cdd1b444447c8889f8bb585590ff0be25c3eceb0971d6d08dd19d0e11241e6c28aa44b320f32223a43fcd56e43a442c7d956ac9ad02fc65a7623a564896146eb323682762dcf31d616e50d1d1c2cc86a874a221d6685435655d27c17e24446d8f1bc1aa7086aadab58b68912dcf9)
(br 92
(k 8 14 0xe95a44641b329d930a71612bd3b3cc1bc1e6b08b09853a45306f2bc58418a759220f43f85849b9d6c394e5b829cf31f65583cd610f344416e9f8744af96ec39d21d21d2b49616b42d2429112c2ccb6a1e613422232bfa0f71e6478fb0af3a5851540e91f6c292e18b0d31ee3ecc525c5309d92e1e69fb0e26e3ed19354811850f318a3ec50c658314fcb7e62cf3665611851433ad1116122227e12e3ad873a42feaf96922227eb0b5a1654443ad61664590889614643ccab32e0f31e45d879b2ebd87b86a9f620c61c559e69f86cd85222584444b0b6ad680de3ec5b3543ad1105b93b3cc7dac2cc90207596eb0879a222c24444fc4fd871566a89f8910f31d6df875b16222585d50f727e61c559aadd8b61b31566acaf30e3dda513f0fb585375749f)
(k 7 12 0x50c7d86ad28194bb16e2d87da6e0b73e43293630e0d63ed6318b4dcbf01a4ab12e3684ec911850eb4ec579e60e61e6b09112ac1564d83d8971853a51d0eb244b72046b4cb8b0a7623a5b81e65fc6d3543cd1105b5657a46155964c2bc244512dd3f11d0888d54ec5b9224b93e0d23847983adb516e0d279ac20af5ac1027b8fb56429c5f8f7384d53e4c5)))))
(br 110
(br 76
(k 8 14 0x2c61a20caaeb923e415616639a762ba614315992dc5b49b8c9ac216eae8c98ab33a255850655904a841885345931f2348cc868ada2b2c2a3a18e34431c5f0629022c268a763e4911110f97944445ed4316130ac9ab211b1933a58547442c50d635b41833456118564c8e83264ecab2440fec2a3a1c8889e523ae089f9611fe1fe584ab185392c98f95b60d1b42ba595c1040a76629e517f2ca73407f98ad693f122ccac2ca857d994742ee3fd430e88d133288b2218339c5bcc19a2b08a18b18fb3fc1fe7b9962c2445fd1431962861fe658920ff58c8f831c852cc055b5e7fac6a196ecc819432c450b31d232c6d7d44ab0aee84095d1d13720cc9d8b7614c556434c9f86d14f2a6654d10a1ba2286d084ec8f82bcd150c65059a8636b92ae867cd09566e5850c506d3ccf95b5bf0b2b820814ecc53ca2223923496539a165122ccac2ca91d1531a26141e64ec1023296eaeb922362dcf95b58b)
(k 8 12 0x204b33cc46c50c9f0f32364090a1f60be8d80fb64c9d902599e6b081ee0cec596e398748798cb0d3276889560975648d8298aa2b212e328610530e63fc55584154e92dc9b0e913f2762dcff07b1962dc888e926c9f01451127c13e204f30cb93e88a764898a1ee3fc2146c43fd61654614c98e8b3a1433fd612441fe1fecaac22c24299e09128cc346c2140c5166e5ab2b082cc4282cd59584f90850c5166b0a762986556115e10233cb36fc19e59b16798ca8b089f9660c71024d82049b2cc5799e1a62bc9f0af0409662bd8564d593a495))
(br 142
(br 98
(k 7 12 0xe931c5742d21565ad85097574e71e66a8ae9d25983fc1149f16313eb48f62864b92209f6741667389f3a429eb4826cb3614d50cb0931c130a4f9d20e8b58f7057a7e2ccf34ec1a15b55d30a0971cc564eb67407314cb31ee6a8b595918733ab484b8a795915427c4b8bac29d25b90238234463c5ad59102c28166398650b5ab240b0a0e80d5704811a2b68204d56153b0ceab22cc50c972dc99)
(k 8 12 0xab2cc22b0a0558f71756d574614ae9120932cc1ee5b8b4a764b8da83dd7b6145306aca192e5b8bb93f17f5a53b61c615192042fc2ec5f93f19e15f675d50acb0ac98be18f27c2d65d8f71b33cc814ec2d650ce70813dcb724432c5f93f07f9762863ccb30c71669f81142b2bf8dac2baa2f817e9f8b35ad3b02acce873966acb0ac993206d0f35756d05653f2d2408204d88e95743a4acb222686855d7343cc30e6a8f7040b4a1ee599e6aeada5c83ad9939a39a050ddd16e40b32ceab22765756d26485))
(br 174
(br 54
(k 7 9 0xe13ac24470855891195cd0a1b42b69321362fc27e5a5857542fd3b079922166564e113f12227e2cc50c59956acada4c9aa09f96961cd52b213f1696ccc39aa4898a13b5846a8798bf8bfb0a34ac89aa09b0972cc124d295ec89d2ac85fc558af13b2ccd538495)
(k 8 14 0x2d25c96e4083ac27d692dc91013e5c9592dc813a450cf68685c95843ad0f0971d61220f2659665b9321693221562b86644fd917d58b1a17342cc4fcd0865ad240ada5c82da675a156438599264850cf2d22646942cc584b90b9125bf03dd695853b3cc05799e4fd915640af33c4fb7e16627d0f2e4e92541663ccb718b1f5194e68c399102c6df98b2ccab6856d2e439a6753f16d6843859926412e5b8b083cc936fc1e65bb1659865874a1e0b1ada1d2ac8e60f227c3dc2cc7914c12e338738f31e58b2e4b72041864b84b8ac9027593262818a9d859b160f606f2e4b36fcf304f8b356427e34cb318a5c9d24a84b8ac8448b58892cce1254070479614932cc4b8c58658970b32fe704b0902628a62da16b314d0b0a30a185204c56642cd6961c38412e5998a2da4282dc70b0a5b4892ac332c288798a0e628c599c24a9721124fc5649b9637543842d6c296d20462caf93e9d82fce72dc913545d))
(k 8 13 0x15362cd09b91875a44c8bb879a7e0799263165b97205f18b2dd9d169584912ccd1059b0e1f615f39c7996613f14c79b0e4085c87db1e0b631ec3b0a17e7c9226a8c385985995616e2ac3e414c798fb2e42ec2dc7f3acb324c4fc2cc9f9724f862c6a8e62e4972040f37243cd853ac3cc599a20b33cc8d8b091b176619f24c98a08b8fb2d65d9f218b22e2d8c78c770417e2d9633e4ab0f70afb829d8f961c2c62ecf90bf08926c489560f34fcc288f9f2c393213b2ac61c9d90f2643724c9a24283acb3161169444ab0eb43c30e6aa762c22c27983cd87354f9061cd54ec913146d))))))
(br 174
(br 176
(br 92
(br 180
(k 6 11 0x6c4d68254e166462da11991c22286858b30a0e162cc29a63dc68462cb7a763168fb32d286b40cb6fcb39ee4fdb167c614c58c29eed286bd7718371c9d8c18af317068628a3b6270b322f61fc1eec198b25462d6d684b3)
(br 204
(k 7 12 0x7f15e31c2088992e30a204d69a1025c39254452c64dc0d18508d1c29f83e87091a678f207d2bc7e4fe847cb7276f2bea07d7f45dc7d583835a103ac9f235850a409f444951f50e29dd7f5a11f425433c9f8fb05b3ac9f23435ad285dcc59834edf504a91aec81e63ec9f235857940fa5b98538449060ddd7f4355850c589530aee9c2057875b163e88d2dc2bccb79489)
(k 8 12 0x3662f49db0a183774d28a39837d4c2b222c630a1a613e9fbba30aeab661d558c093164eeb22698469dd13e9f92a0ff046baa5b96725c694a59d60c32545e966c3b4230a30a1e6bb8c505baee5eb4a112316d283dc65b8e1962ddab615b10d79d61d60d5b16d383dd1f5acb74fc3567985791ac2b228c8734629561e64a81f6b18629ee558798598cf3dc9560c1664a8c561c35433c58c6a8f71bb16679a7e4a80bfb76579e69f84f9373ac8d6443acbb8758b393b30ebbb560b392a58cc8af661cfcb42d287988108d1e411a3c89d8456ec9bc1a11a2482688d1c311b0691216e17f2ddc751c3ec1aa3cc2db762ccf760c3dc798798b74641a43225ba6ed986fcd9b6211ad29c5795ab615d9)))
(br 112
(k 7 11 0x1662d2628990b796b4fc5dda5044aeece8725a516b16f58d3f0bb8452c64a99e11222639c992cd990518ab51cd28e28ceb920da44966b49aa1af33abb867cb59475dc59c59b0acc8c532c09f9660a32cc2cd992247d26416913491314b7)
(br 202
(br 204
(k 7 10 0x4ec3065fce71d6e386290b5cc1662e8629d63ec1e6b39bae9827c6891a3745fcb9c1216e3548969c0b42224a8c51341e68c85b98a6e88230e187314f718732c306d68c197f6c4451a704c96e7b8c38629ee30e658b62d23562eefebba22b4a183356f281b3344896ac2ce9f8cf685dd58c3cc3bad088f99f60c5cd87264342d38d382493e798f725413f2dc658d55a4c52cc7d)
(k 8 12 0x2e6d98b79a1254d31b11ba322c186bd7306e932105d56856308f8715675cc1d63ebaad0b0e1631bf39d111770b3374c29e60af204489110f307d1a515e7b8d38f3244b76c4bd18a8c84a879837885187264b72f4314314bd05ea32132204c5376090b71aa17a8c9a52242fecf8d0be60b35cd3f2c6232d585e8d50bd4642f44ab4a449221660bd34ab3b561ab59d830c532c31446879b0649843c276d59e64aa2204c8af7545f51c6976430ed08698b9a7e216c398a3763165cd0b05bbe6598bb98b0eb0972ce7996642d3f18b10b3143acc5bb21673cc2ce79a16d0b0ee9861cc532c5b44a8b38b73142540eb1f4b73144534a0cb59c07d204c52dcb33dd69))
(br 182
(k 8 14 0x599e61e66e858c685f54fc1361b5a55dcd51bf0479ee298598c58af2fe5ba7e33a33ad282dcf32cd77040b4a1475fcb33ac4fc598f703ccb30d47d35450c5986d030e658face8684af166a1b7e16662d3b0b32ee19450cce845d9d6fc6b4d09c562c7d2dcdd26409a5b89f9ad34a3682dc5bc99714dd10f09104b9220fa0fa4cb8a09d8fa598eb69453156c5983684c508f8924ec6749d9aa17f30e3f84b82cd771874fce71d64896e5e82ccf30ce9ce0b36743dda55dc6c5852dd1919d34a166316d28c1b5ae4860c3fdbf21e19d5dcc196e628306a396e5eb6213f62c3dd8368569)
(k 8 12 0x60c4484a8d0879a098548d64444444b0a35613b2f44a912d284a83cc956845ec4a8b19cf60c16e3ee7fbaac380eb2dc976844fc5b8dd3fd9d31468404496e5eaeece81b45b8b35dc7598ad2b921a54442bc698b3b0e7983ccbd2dd190d3146055842966d38a18b315e4f92a18634c59cbd3ad111ab16b2c6c18bb93f16927e2f4b334c5dc9f8c508f18e5e93e33234c34d6927e4284f93f0b334ceb2dc4fcea8598c296975409f314af07d2cdbf1d46ac5e96b0bd216c1ace11117730ad5ade3321e457862a7e4f8d32dcf379491)))))
(br 161
(br 117
(k 6 8 0x34a54c444429722d2322306cc9a12e5870429720b92dc5fc4f953264e703d4812142ccc50b796e4c91e7b8a98b91ce16630e9d95323cd3)
(br 103
(k 8 11 0x15e3225c8d08b796962cd30b59112e4bb156102254c581d2354af2545e83e83dc579a1644952e445694172428578ab1722d60c23326847d2bc34a57b3a4a9aa7a85bc478ab0e68f207968443d99322369aa4a834cd52f469cd088cb061c166434cb721ec584a820c952323eb225c96635e654d396b0cbb423422dda70b38b73fd955cc2d632a342ceb4e6a82e5970dd0cb65da10ceb4ed79febd85b4b59ce3fc1567f96e1362cc5ac65da72ad0f62d63)
(k 8 13 0xd305ca1e1bf2bc61d0f26c61c87a9630e17334c61cb969c39ab9b328f9ce08569c47d6f3dc39acc8214f730e66427c57b165c84b8ea85cb5e332df95e6a8172e08f21727b89d89f37e5aca395eb79e61ea6946947a9aa0fa08a2cc34c3fdf53d4850f53541f4598798f73d5a10e28d32143eb4a5c8bd18b0e73dc0b762cab30e4282ccbd1ce888ca8af18a32a2bcab1c961cd55b4332c398b18b69434c4a9ea07991a2f4d51533dccc8f630e62c66c3557b316d283143e9aa7a92e0628bacc9530b583e93652ce71e66a966cead21992cc5b83d4b734c7d8f704c8672dc19626c992bc1964c81fc519ee2bcb73d416f59cc31461461321af264cb344b758cff04d89116c598799ea09f65c122cc9cec384c8264e716f3cc5b0799327a95e0b78b60b7264f53ccd30e704c84cace6180fe4c9a2659feb195609f0ea59856465c7527cd354cdd)))
(br 181
(br 116
(k 7 10 0xb3615b10619660cf234af644614bd07f8679aa28cbb19d0dd17b39267b22578e089f8c59372bd9d2f47d0bb1ad31ce682ccc39aac283d8614812ccc504c9ce5ea3a1850674b712a3bb229f8738ff1a13229b85ed915bcaf1531aa6746285bc81059b226a92a69ab20fe0579e63b85d4fc0bd136234af1fc2c6bd92a6785e8c50b3851a76628f2214266124e70249ce9d83cd9159c952ccb9)
(br 101
(k 6 10 0x58c429ba1ee34447d6911f2ce344cf0f307d0d396f6846790a7b9665c85787a87ab0a674f719d0b73dcd107f96e18e5791f0ff59cdd10b0af3cc16eb79ee599320a716e1fc639ba1021e66a816e7ba3e23c992ccc5)
(br 106
(br 89
(k 8 14 0x2dc6785b8cf3845dc4cc2ee398de95e3eb3230a4fde90930bd2541c24a8709329980f270b3a24c27e709323e814d1d0bf23e12a5dcaf4cc13223e4d8e61325dc2649b2bc7d1d42645649517704a8bd6755926c264e1125bf0b69771245a4197735995dc7d4ec1f41f4c517a5b9ce0c71f458c538b18952fd3b0d318e2fd673ec31c5183e8cf10a12a518ce1721f453b0e1bf70c47c6fdc316c678254628fa63a7e3b670c5c82e5472546f4ce96f5ec2de7a8b7ab22e5652bcf3)
(k 8 12 0xbb17213616f3dcab2f46643d5d90e111ace92a12a12a338694e72bc12ac29ee073b162767db0a12a0f7564bd674895a40ab5bcf71ce0ab5bc7d9461560c5594af3cc39cb78f311428c2dcf7012a63aca579e67a86c4acb3a1e6c882ec931463cda12de9b86858b2da13b3ed910c1b7e0c539c7b96eceac69f81a626c5d85dd132dc7d6741a65389b156638ac96d2f41f42ca5c8f51c21ea3846b0b2b223eb1617b3cd1f0359560face91f43c34c6f41ea69b3a5787a8f72ad67254cf))
(k 8 15 0x4a8519721b417262812a488a32e4670910911465b8b998e9f83c8519727b96615611e2f44a82dd870c74fc912cd9d0ab05f2dc18b2f4b73742e45e869ace17a1fcb733c0b625416eed8b9b865c96519c674bb9a12ca1e5870ec8c72e44a82f45c96e12a306b998e2e84884a84ab625caca9f84a88e8b2973684b93dcb32142dae48564bb96ecc8f71a62bc1360ceb86688b61a2288558ff374b707d18e578314b68f50be5b8ba3dc33aacaca9f8685c91370acb22b7a7e2de7b830c7a8630d28b63ebb60c74fc18e684851742b29facae18408b298e51b325993215630c2de578451676942442e87d0ce146c3863a7e1721725958b2bcb33cc2cc0c2853664b92cdf334a15e091199564952cc58cff1a52c619e599560950cf58d8b05589a0924cc2e92a1912540f32bc3924c7d2ccb96fc2e4b481f4b933d0f39d11))))
(br 191
(br 116
(k 7 13 0x813144fd911a530e3fc61cf4b4e5bd8504a843cd2b4ed9bd234e18a15e5ebd21aa3cb821a61ab2c6234b739a9f8366d291a1664ab0a0f360c7586cdc308d69d857659116f34a1fe5bd855a4b9013f6eda76cdc108589f85bb569bb82ce82047f09bb82d986ab3a1d539a9f9852e477495645590d29a658c6a8b19fe1d634ebbb921a61a658d9156595)
(br 106
(br 159
(k 7 11 0x1666bc5651f1f6c2839d832220b360d47644132e085f91ace8558a39f609f2cca386ecaf03e93e59ab279869de9332738d996902e4f31a718366cab705590a39ea18a3dc79ab2ce866cc19117242cc79ab2c8baa3a804fbd2d5b660af1772cdab1a6ac9e6b3818c498d30970fa599ce0c527c58cbd3dcb7)
(k 8 14 0x7a87d967644ac84a8b96646cc47d9107f9ea474470f75642dd992242bccb83dd8317c60d6721e3670083edc332ecdbd228e33a1ea3843d470b622bc8eb66d59871a711d1ead5851cb906d3d58776470c1e69b99d322d5ab212a1ce3ccb9067474264c38951b5992cc694ce82ad850f5675c10d2ada12a1f45eb3ae4855857dd16755905ccab6141f47448d675991851951eace9c1039cfa88933ee8b3aac82dda50f52daca839c628bd2dd9d72439c6756721ecc92e35658c0f5224d37040ea2dd9d0d9b4e69963724112d38d5b0aac86282b2d38e11b451c24b0a4a8ac9472ac1c23eb3acc966bb866cb7b0a1c7615990c2a3a19f67471c46b0a708738d31eeb6b4a0bb0c73145c9fe0ab15e3aa8e0ff1ee4f8c72dcf504a8961ce558cec0a61c30e6282ad8361465cdf8c5675992cd69))
(br 136
(k 7 11 0x5cc16e6186bd6f10255ac60af3742e44f96f4fc244614b913f30a6fd6f0c28614af4fcb9115bb199053ba25b459cb9614b4b4a27e04d90a558b96642bd8b2ccf3027cdd0dd62c04292e599ba6386e9fe4c86558b05983a9229f8af31c5dc6e9fe4a8694c29995dc36eea86647d2dd3f2e4e71a507988f34d6f0d28b3664322c5a7e0976ecd28bd0b72ccd32e4eb)
(k 8 12 0x2e6059972c2b5616f6ec9b828cb92ccf70f50b98bd2e4eb34c3e63a9670d9972314b74fc26e7b85989b96e0fa62a7e13f2dda30c734d9d18719d095665770bd1596bc2665c9d634e665773dc6947a8dd8f55dc2acdd07a8bd2e4eb34c3225c85c8ea2b2b38db91d1b10e4b74fc8513f17718ec584756713f2dce2a6e025d1d2dcf70b39ba579fe2da16f4fc5f0bbb7e1e5204d28e0bdac886eb3a3a8d783fd9509b26e2da51c3dcff2059d5dc1c55bc534fcb77241852dd1d03d4af37413e5b9d67f8d39951952dd4766413f2dd3704b956598cf89f84dd3f1f45dc5bc9bbfe6e96e1ab675670559661860f25ba6ef98a61ed70459d991c16446d56499))))
(br 136
(br 221
(k 8 13 0xfa5bc95172678644c297269812a4095e0cc91ac28cf2e459c09f91ac2ace5c8488bd1561bf4fcb911f1853a461c60d8559caf5bca98b615e54c61412e698af33c6442bc665676153f2e445062c7d2dc614cca7e316578ab2a6599e630a2da25448b160c89663e8913542fc4ccc1a1ea984b8ab1851bf4fc9504baee0f20d523cd32cc0eac298b4fc5d19918318b5ed9118b1a12cd6d1f4b939c2fc5d8bd11e1872045e9a613e3322cec596608a2f418b5dcb72ccd32e4eb)
(br 211
(k 8 12 0x10f1ce2de7987382e4f325d7705c9993cc6999e3321e45bc5645c86a8b962d7734c451770eb05c9aa738558d52dc9dae60b73cc2e4eb0b739d8701f4b730a30a0a6df8af96ed58488b761ce7062cb91f430adf93b254f31e41a15b46a8d08664b95dc7d39c23c738bd0bd16e5c9d6698645870e71d6c188c98b5dd3f2cc3165584c96e13b09928c5b8c89727f82cd9143ce904cb7e2e443c4795637e2ee878bb8cf27e2985dd0f23cb30598fa374b739d63)
(k 8 12 0x3cd852da2da19f2329f85c9196658559c39c2dceb62c254738e916f0b905e99ee7b1669b4a1ce1d628c1476ccd305c9ce3ad3f2dc172579e6c5828c659a6a983e8990ab0f32549102cebb8fa7582e6de8fa79972cc96631659c09934aca89f972c89d21d22da43d8b17723c3a462cb32dce758c2dc998cb09128c3544a9ce16776477c8f87facedf9e616e2345e9d6079956c58d5048b32122698b6ba2a996630e0cecc87591a16d62cbd69406b264b714611a74819ecb90f62c2cc8f0992dce758d9d)))
(k 8 14 0xd28166b98fa0910fae0bda234d50b4b3619957cb496d62cc18c58c59372047faeedf89f89b9662bc18a558af1661c9a508d0af0578fa63a7e0cc95e3e9666a8d28488de8c1ab23e88d355d50c707b1ba5587a87d031d47794e89220f752d6d2cc62cbb9bd2da2345b4cc93257b7e3a8cc8628910fa2bec598e09727e5783e9666a829c59b569b8b48254629ea15e59b161ea765370314b49ea15e59b1631661ceca6e37b420b30d331d5f05e9a66785995e1691d62cc559ea37a3e9c56642ccc586649f9223d58530e9b9260bd614165264b30b296662b0634a2ee60cab0b30c1b7a3e9aacc8bb8d08244b36ad854dd590c30f23dc4fcab0264811444fc3d4dd27caf3fd6708d046c121ea5b457b9209b97ad2ab24c89f98b26e0d362c1ab6153f4dc1ea3b2d5a7e7fb660993fcaf2041662e88d03acf50fa4098a07591a1a75dde52442cec19771832eef99a55646146993f0fa039704dd3d499664b7))))))
(br 210
(br 182
(br 94
(br 176
(k 8 14 0xb318535434c7b9e60eb63c3544c9ce1ce5da860c3966724f312463cb1863dc90f72ad7b18f044b62c385adc90b3224d0af6bb83cd192f616f1668cb0ec285ed7731e0910fa7b8fe1ee55ad25b87585dcc29e6578f71771ce3dd7b2c61a658c63cf75a53b1a12d617b2cca70931a12dcf70b58d516e3e9ce18f2d6599f62f65dc6ac3cc739aa46c3449317b2dda109909335458cb763c47c5eda10cf6b56b7243dcef99d0ab784166559ab0c7ba62762acfb5bdc916f0fb0fb685c97f4c2ab208fb92c787b8c784bbfa1d3725ad2ada15a59307f33a372c38518f30b20550fa2c9aa17e2491a1ee28e3d84796b0fa798b719d1566a8558ceba2ac91205508f1f4290f39771877f5471a40fac38b59471a5f9264f9)
(k 8 13 0x1870f91b961d1b0b728e20411e79a8631c16edc8e38b58b76e5870d099371dc946c2ac4d8b79ee2eec381a4b915661d43215b10f318e11a2be698234f93ec758bb9690475c1565932151b6741fc64c63b3a12ec388d85cade2d88d9661872e461c5659346ceb44446c3cc7d879902264b30f70738812cc5faf66782344bad23e45a4678f906f11c7d9360b5ac6bf97b2fc2519314b2b2bb8c7963236b490a1e614b6e58514b392bb83b844c8f1f44d8b306f09b34cf71473cc5ac5acf71e6139f2c383082fc612441ee2d96322418611e4d9122c62d65f922368a582dab21633ecb30e70c223658c595a4852ac2cca796b28e2fe1722116845c90a204b33ec58ce7464d5))
(br 70
(k 7 10 0x1873ac584204b0972b484449716128e4449f0f32224083d4d51331084b8eb0eb1aaf4b0ec283487bab2222584ac91222225d6908d9610b1b7a5a59d214cf3441b5315610b58592fc69cac8dcb0e0a21298a6a8b18c799d1bc2fd47163055584b71870af17ea388d8de2ddf9264f9)
(br 54
(k 8 12 0x1f22ca12ec285d8bf3e58708899e5a46383cd612960b631d590d31eeb4b0a126564b59fd3e4ab3543e46584f87d3cc2cc5a4e74440799f2e4b0e6a839d11187354913141863e8559aa2ee29e46c286bba9658c2c246cf92eeef8fe0f30b3355850b0b0a345770449aa7c9561773e4758598c28d15dc584a39f22383e4d52fd876e45dc1f47f046cb30b3614d52ad590c38d33a27987ca860c3966744f3286e2859875993196d6ac22ee1762c65acbf3e4d572499)
(k 8 13 0x3449903adc9204c50c98699475a59d30e614d51691931a17a4b48d09696b4812142d2348b48c55841662459d0b361c6844482ee07a75912d8906b3ae49321a13268c8c50c98c39d6e4932d6902025ccf1a4850c797f17f2dc63cbfb7eb08a5844825b42b0846c8117b5855964c187204b30798ff2059d0c9b42342598ce912b0aee4c9a230e0d361cc5014e4998633a0d2419662de5ecc39e633a30e30e478525bac235450c0d2ef8bb96b28608f0a4b761d610b085ba36c384afc88d8a58628b361cd5724993e47d))))
(br 142
(k 8 15 0x26464cd18f30da9e6b39aa0eb18f5dc9917706d2acd564468c7582ac6a9ceb58224b3932798344ff0d10f72f5b50559ce5ac344629e6ccb2632ea5850ce71d2b18798eb06a9995dcb5b2652c46c74ac6c1b3a0b31932be5ac57db1060d9957cacb3a7985add946c990bb19e04657b5ace7059d4b6748c9e659839c1bc732cc03795e798c98b3afe4b97a408bf8cf244314149320f20b32f4810739664c89a1e8b582cc810e7029c73136559ee4497a1592fe4b839c3d11b2acb32646d35457c3562d68daf616764d4b6cc2cea5b3a29e12e3ad5f61ce961434c8d88db3a08d97a40811ad9b0a5c9d20bd1ea314ab0538da1262fe4b8369221e82d6488da55b0a16625cf68738f317f27c39c798b2614409222fe29c8d98b2f59d35569)
(br 94
(k 8 14 0x16b3a40eb444810b38c5ad2ce9aa169232df86acf31ab6756716f1a630e764b48aa5bac2061d1153d6706a99d3cc88abe08cb5ab7ac2e892228e2de698539ee6ac39c6982cc893dcb70f712a3ad1b11b30e5bc618b39d6888b495f1b330ea79d228e372b48b7ba21d68884a0ab2340cf24ce9255cd11b16b2d2a7b7a5c83dc18c2551311f5ad1b5ec224888b591b0e8b2646ce90f344495064cd3b72bd8b5ad2d9b7a18e5aca588dad2ceab20997045bc4a8a3b2ab085a5b50b7987704342c38b48b4b062d2db972565b5355bd03b24aba24c82e48518a16f19332ad08fa8c8ac9e9254d51d116b5643dd4b159232b7ac2e68286ec93235446c798464d530e163355b911b1aab48fade8b386ab2e18f845d114b70446c46d6360d5967565)
(k 7 11 0xf33541ea564d533c5a4224758c50b24f87b8c52046f444879ad232638458dbd2d2124cf11b1e65a43cccf154956640f52dcf32d21591a44296925c3ccb099e6883a45d8990d2ac832eb49472be6a9ea1aa05929c8124433c4c859ccc9592d2448798579d26792a2a8584910811f22655909585))))
(br 180
(br 182
(br 222
(k 6 11 0xf34444448d888a2ece8c58d50d507b9aa5ba362c60c591ecf96621454cc5b3a0b31642cd9d3554303d9d68897a0c597ad88354b746cb9)
(k 8 13 0x6a846cb08d5204c50f32360d09a216e2ecbd1f4344ff58463d111fc2e466dc11432c24441aa59a2eca859831595614244f914716128e444af1472cc8597ad8b0e0d53143165fcf323618f6856118f444d10fb0d516446c888d5051d612cd4321e488b08d531e42c8d059852d9316e2eba60b768d7b204bd6743cc1665fcf31966882acf32f42345ea220913e431e31c910913e42244897a559aa08161cda8c98bfb0ee0b0a17e3d41aae28d1b0a10b204f93142aca39112f5b108111b2f4143235a11470f36843ccd10c9b4233e64cf3196d698ab08d88c99630bd2ada1446051b41563688d9610ab13f10b166c3b621e6235ad204b911b32a2c63f8cab0e0c73cc3cd1b0f32359d34463c5585998f16e8d86c44d9562ce2dd9d4fc16ea391761c62c54d430b746c2ac9f987286d88598eb446052f485))
(k 8 13 0x6f432aec90a32a754de83264a90a59a221b511b08d655d921432ada9aa5e83cc889a20b746c65406a40ab26a97a079b1637e43d99079879a227f9a24688d8c7b820aa6a97ade87982ac39254468638af8bb0ca922c5a361a12be2547d354bd2159d0cf0629f21ea4a858495155d51590aade83680a744491155952b22226741bf39d111593a5bd254dd0811220512ccac81eec79025648d0758dd63c87922ce8d69591b40aa11a0f56165432e488ac89115428ecaac2cebaa1aa46c62cce8c78b31c731e2ccb935436a46d593a56b0a78951546ec1d646b3aaca22de97ac283a40da44841a1e8b38dabf9226a86a8bd0599aa30e1126a97ab5b7ac287547d0b70aa1ea638b261440816e3ad8f0d52cccc851cb729c813aa628de8de90218b3cc8d8799532364090a122122ea80f459c0d5ed154816f40ab62ce70b33cc85354bd6751d))
(k 8 13 0x3cd372641fe9f9a22b23848507d93f2ec3dc8d8579aa6788d8f327e33c5517715627e2adb731668b7a14e27c1e6449322662447a84c82fd3f19e4a8aaea84cd590f32222ab7ac288884c8e0a22e88798cb17b445590993d4584888f56b4069dc1445d12442c2d6b2aea87c8a1ace222d68a191b6742ce62c9111a16f585ad65464434e6dddf43ab083cebbb6eceab2428ce8d883ccacb6a8899d255bd0619611327980da5999d745110556547a81e51d4b3a224884885981488d2ac30c659117d40c74dc38288966149221967a8da4cbda33a46c88b7ac29ba0d52640f30599e61abda4c90a6f40aa0f375499224450154628a67983cdd5264d1073abe1ce675590c3abe56436618e2cc6d2659308d674f306a8bbb3aac86bdb330e6755f46c355bd6151d)))))
(br 117
(k 8 13 0x50c9f01ce3aafe46cb331c0b327c631ce6185948cb1627eb383a9661fe1fe30cb346cbf0a316e09322c5bab22361944ed591c439cbd89d8e71a439d1958427e4ece7019c7d2dc51873af626e31d653cc2dc478bb0bb0ff2cce750c27e5bc49aca8d932628628d30d098a374699e61a6a18d98b70c73751b09b95334ace82665b98a2cd75059aa62ce63a2250c5945fd9d0bf2dc0e22ee5cd3726ccf46d590d2ac21a404db4a2ccf309f1125bac29f81ceddac22058706e84fcbf33dbb46d692f41d4798b70f34fc1f4a18464b7286ba819cb71875ed6131417a8d95911b0352408ba799ea2982dc2ea22286102798b796e428b298a8c8ec82d8b3584b484984c97a2eab298a3b25d4a181262eb32889eac39a62227d43d5190a18ccb1613e3a8bd444ed33cb9)
(br 99
(br 106
(k 8 13 0x1f458cdd2ca18a16b58ce16743cc5e8cf9ce1de39c558bd61415e7f8e7375a908da6e1dc5e823cbd3bc674bf9ce0ab1e4798d49cec28ce862aca0c2aea2debfbaa2d6df9de38458cc1823e2fad6df8ba96b22c26c6296e73a7e1372c6d087797a2221e60925eb3a3421b43bc738492f56b254126444ef1ce5599e1461ced38675855d41ce578d315f15e15e34c996a4b3afe1fe0c558ce70af0fb58c39c996a41132bc8726eb3ad66eab20cf1e41fe708ce9e68d8ce8214ab1642ac578f29f839cfb19d0ce89215651a7e46c590c51e4871991855ac0fa374d315f3165b53f6744446644b8b3a7ebf819ecc93f6742bc5d89f8d9b32c1b0ab58f27a8584ce8239a633a33af4839d7f0f36749f2ca9f8b22d613e8896523a3324fcb59611f47969569)
(k 8 13 0x1f427eb192e1a62e44296613f17b2cc7d31408375d3f16325cbd0b32d2314e116116e0fa598519a61695843899e04284b8ba7a9a60fa5945d46c4ba8ba7a9ce5c82e49715918a12a5ca7e2c25644c8b90b90b933a5d4f52164b9a62ca27cb09591615a45d44dd612e4cf2f42f627ccf07d2cc166172c889f4fc85033c7d6742cc124cf5d42cc2cc5ca7e12e6990ab28675693d425c4fcab19d12e5b8b288b0cf6ac1ac2788f19eba93f2cce7344f308b0b3ab2b58518b34fc1161d4b339c21ecc8739a6075045823cf312585254cf3b4b90f31191722dcb392e2b221e2c677af611e2b22e4ed27ccf113374bd4440ea6285985990a6889f83148734c3145c8628b93fccf3b43fc1f619e59af6b48c88688599736a57b264dd0d10b18b30628af2cdab32e7f8689a6b99653851b))
(br 105
(br 92
(k 8 14 0x24ca382ad595d44fc87afe07d17a449730cf34a21c62867b16b2ad612a1123556950c1f4c2855ab230a6fc615592f5110b295e16e2bcd28dd9a516c43b0e169354950b788f9aad285b8af0e62ceb28b616e438be1852d2c59592222d2308d51111695941ccd56943448725c0855949533cf308f84392e33cf30ec90a5d475461c4a90ab08a19a7059963225612f4b72220bb23e2f84a855aca6784a82ac4a8e6595cd07d6449704512a0c61dc7d045d6d2ac4a97a449aa7383984b9325d443c6796950c362166386b2b323aa221e61e630a4b8b30d55a4734742cc9f84bad2132355650478ef4442da22822ad26a9125e8b997f332444354c596717f1a93cc88aee4b8cc9432cc254e6839d9944425cd49e69f8316a1b620bd13f62d6b0bd3aa25d4335569174f5)
(br 180
(k 8 12 0x3cc8d91116520410b25c598e674d6111b0e7584890b590b3cc40834a42cf374d611a40f3664a983cc70b768db3a0b72bc12e79ba621e46c0ba1663e9125b9c2b09a22360f31471a49f584c50730e738e4ec39c39c88b2ece93e0bb116cbaca12a3147909d9c20ee2fc2545597a778559ce448b2833a4f97a7985d9ce1e639c6756533c4ec8882bce711ace862aca3c89d8b287d18b09b254684c59565e9de18b2f4e7225a504a97a1ce5d84a96e22212a2ad6533c6e8a18a192a1ce4d86856b2762d673817d431eb23d0f2ac5aca18a18479562d653a1e2fe899762861f45e96e4481b43e95e12a19e879132ec793d4d5)
(br 172
(k 7 12 0x6842dcf33443aaba8374bd4456f021ebb9de375110bd0bd33c1cc2f4ab374f354c3441d4c517719d16e5e8c53b470a362ca0ee43c5f8b5823cab43cbd3bc0be5e8b739c3227387785b9cebb92e13630c39d851122341e43d0ef16b39c1e4439e64a877956678bf96f13b6342d6dd8b5b4ecf82544d8992f44ecb28cf314f31c218a73a7e1c35fc0be4f8a713f7442ce9f96b03b8e221d97264f305d92a29c1762f495224fb374d5)
(k 8 13 0x2dc5e9e646c2ced094735446c62851d7f2366ab0a14339c709661c204797a315613cc31470a369f88991b0a71971024f8ce89f2bcf33741771ceb096e1666351b0f50e70b73d5770ef0e72ec5ba7e2d60ddad6b2b0a0a650c49887ad67a8da16e4fc1debb93f2ac7d07aad651cdd35446c6283cd673543558507992e1ce2fcd50f312e62a7e05d4ab50ce70e7314709662d6055966f98b59aa0b33d470b7e0af5ada91d4458b08d096b35430c59956b39ba4cb3233a46c888738ef5843cc2f96716f2dc971662de5ac8d8768cf2222f96711b102584b75dc4448da7e1c25dcd10f304f9e6b08799326288d91716f28e5ac10e628ea0712f45f16f2c2b38b585e8be18a3a8b0acebb82642d84f8e25e8c5614f337519))))
(k 7 11 0x6747d1721721724b8d13bc44425c584c52dc07d5645e9566a9ce16118a33d430ac99e6a9c22d22ea678b70b94440c628c2d6cc912bb8c2868afe5ad690ab0da2d6255691726787a86745ad87225690af33ce106d0895a4628225771d55a413e2a8ba5c9ce6a85c82c668ae67082cc4286aaca166579c27f827e2cd733842d62cd69374fb46cbb))))))))

theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  have h129 : c 129 = false := hq (129, false) (by decide)
  have h130 : c 130 = true := hq (130, true) (by decide)
  have h131 : c 131 = false := hq (131, false) (by decide)
  have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
  rw [h128] at h150
  have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
  rw [h129] at h149
  have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
  rw [h130] at h148
  have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
  rw [h131] at h147
  let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++ [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x10028000500000000000000000000000000000000, 0x10110000045554001a01000000015540000000000000000000) := by unfold fixed; decide +kernel
  refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed0)
  unfold fixed
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h132, h146, h128, h150, h149, h148, h147]
  · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1.result

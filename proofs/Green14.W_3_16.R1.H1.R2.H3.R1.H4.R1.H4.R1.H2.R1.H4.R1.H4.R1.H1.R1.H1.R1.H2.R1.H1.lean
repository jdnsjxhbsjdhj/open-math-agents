import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
No extension of the listed partial boards avoids both progressions.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at three more binary choices.
A frequency table shortens common branches. Each board uses 480 bits
in the parallel checker, with a gap for shifts between boards.
Only the search uses heuristics. The proof checks both colors of every cell
it branches on and derives a clash in each remaining case.

The search, encoding and certificates here are new. The lane checker,
its soundness lemmas and the conversion of fixed cells into bit masks
are adapted from @bigdegenenergy's proof for a sibling, based in turn
on Michael Siebert's work on W(3,15).
Source https://github.com/lefttosolve2/open-math-agents/blob/447c1230348e167c34a4d588c1a9bc79c8c933a1/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean
-/

namespace OMA.Board238

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcbcac1b4ac88868482807f7e7c7b7a78767472716f6e6d68613a372d2b29282726242321201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100c5c3c425c9c8cc22c78abd33312f352ab6bbc62ebfc28c2cbcb1be32aaa6b3393db7ad38b2bab536b93b30b0c0343fb8a53c43413e4b4a518dabafa3839f444656478ba84c9b8e9099538f9ea492a9a1459c499da797429348aea06b508781984d96859a587d916c40646066945f545a775767a2556a4e694f5c6570597563628952735d5e79955b

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 4 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch0 : ClosedState 0 238 (0x200000000000000010000000040008104000000000000000000000000001, 0x55d5448000000000000000000000000000) :=
(br 139
(br 112
(k 9 15 0xf24f1c6fd5c719d1e5969a368daea161e6fc861184d6608cc4edac4e958e665135703e7359922773a57b29683e014d09d189d9aecae61d9b90ecb1225a7655b289858186e0e958e20b0059f9da88e26ed66a14479030b174b0fae627861b2b2c5de436a7b383e490f595c4c35795f52f626a6018466792cec233d7d0f6269ec0666e64709ee27b018f8085f438fc8c2d2f9e85f23274655317c2cfcec3f0fc8c735f0dcc4e45c269f803b10669b961ecfcedcc4f2585b961f9d8e966274167e766e6a0a1685a17d95345c4d3589a0fc155c5ce4328140c0f81808f22b97c5a062e7a39832969345f2c399945d9c1f549ac6d437b2fcd64ed48ca2e4303131502e666394cec5505c540b9c956350b998ecfdcc7113c2e01031c4f65485c0c7c3e9ec04b33b304c41434b88623b0081aa918766b2686200c545d5cdc1712cd4f6358ea05c1f20103573dd98a53e93ccc2eca319ec3125b59d87ba9368154c74349a9ec15ca6e29e3596665572681d5855713d9e64f5481918ae53171321)
(br 100
(k 9 14 0x43a449b08b18372d0d25a1724c044c54168262f220089e1ce40b804544504c7400918a8053512c9c2e498d40611bc809cdb9f811790170e81b8806960d87c7e17117704c059b089241a938924b173909c2e2b62be04c74b3118a8e40b5c41301c16d1dd7c4505c132d0142e03228eb8846020a8390ab39b81739034bb726c0209a484e2492c5ce4270b82f224b046f21181808ad8ab84b0aaf8bd5f0dc3b825a06cb43a018a91a38721ad4a3ac60ac8802390147467018a918c62343b823914c8a1513916d013355308e6a0a018d49c098192c5cbd0b8d81d099691a018e84c5c4b2493a2896053046c13795e8366afabea24182627053514b1705c6c134504c61237d5f234488b9b89c171c54c0145132d002258dcd5ac08d667e6a4e1aca67e5f17393b)
(br 88
(k 8 14 0x30828be151717cac5492c2e3082998d896258bc014f16a29d82e0b958a918414cc008a8b8d89e288a26501eb8a909180a19817523a8280a5a1a85cd9335f510ecb3212a40a0daf99c18422a02c1b13d52172b5f51014b4275140657060148457349c1112c8a5629814966a0085c420149a0b175f6105609c14966a661a804ec68e0954860c2f298220595a2822389a829684e1719c8a2f1345c8455cc00968534b3045a2991829a84b018b914ac0505d66aa05d548c4a958045305c1211d03a46311681d23169586c60c189a57184153c11aab0474c319d94da2a4207dac3605b080088aaad67f062d3b37)
(br 76
(k 8 12 0x58ac1b052d0ce0c3a84613030106c1454791d48379b709c263111999c81db902c0a028e80a0123074350460c4b032cc2a1e6ccd4149c2308809cdb81327c18222a02c44e4028060c05008adc999f82b2d07484279582c4c028e86c2d0842e3a560b89e1626c60e82a0b133103a59939581b5500c4e3e161689c1d168c6dc14e55c350d82d0ea286c131785a1b332700cc21d254ab062e561f8e4089189c6c731560c13b99c8534b1d35051a411770e40383b10b5f)
(k 9 14 0xac2150ec5f0040c171a829c80a2a0d8ec5f2d1669d030f806355f390ac8938da1148722060185c16c8a2958062280cb4431154ce42c4c00454c4050085a5611436160980988232b1d510ba0282c56ef6e1682a2658924e5b55c1f0b4ba49010499d2a83a622e0a1c9842cec1505a01c91c875442a9d406710e5dedc2286cb42a0f9cb6ab8061f12404032284c2e1677220a801032586a0a28b08262a460158c210982a9082b1db8e8012f0b8d40b00aa85613858040c1195c5c6a0a720f80c9d01154519d096aaee0a04e0535390b3b3f370553a1b0d67e110fc746090842151ac421703166421745135709c27512b815132bc882122a6842f6573f33274f6172752c4205c4c91331fa29d808af21026ae13a44cc6e85c9d7c2115cbe10a44cc9e9c0c57074774e86c9ccd2c5108877511d09d2748a8998488b898724e1d5f04c5f0993ad41085c4c6f22ae8a563585c13066571317076921a93a761b05c4ccc1711270302e760d8073a4e960ec369d8e57c360accc2f3a4e0ae562e268a161a866020b83e766e07d5c9d5987c5f173b0777a3d8d5cc0ec736615bd39a89993876011b83b1c8f8ae2e4e2b8aa763b6a2b8aa3a02ccc4402c0cf64e27808be3317391dcf62776c7235aa8b8046d8e49c2cec139d84e0b330ec3a0213cec21258eaa8e63739353f0583)))))
(br 125
(br 115
(k 8 14 0x278122d0124abe1298a492a610ec120f904a3709e713c5a02060ec3b1cd4825cc17da51c0f0e40c4728b9a48924e81c19380f41d58a24330a542b034f184d20f9a40fe533a4a5428d88ac83289381af929981eaf9841e960b4be562f9481e4e921d8ac4f060b4ac8e169e8c42d3b37170e45a090e47a520be721688b4895019ca49382f988792a98438f5a4b41e1e9c87b830f42711124cc3c27199c9f87a088947ad234a6406251ea1886022562e070602e0722019f8270f250e40b888e6444a1685cf4110b9fd8a4af8019427ad25a0127e92049e9c802690f5b4991e9b4dc67490f00c1e15a1c1ab8009eb48d2009b8786d0f2180e0cec00d06667e03e0c56171c9067722192be4f33250691d96c8936495f3d5113)
(br 133
(k 7 11 0x2b9a4c711c7aee122107442075dcae125620c6c1f018087e2703e1c4913a4e060da8c19582735bb84e368e558d63a012ac8d27091dc220920c0613825458cae561252abe364a664a80e8e40c04750185f4901c187e5f2b9c95ce815c74851c1d3d03aae15c74846628af95bb83d0f49c572a362e1c8064904e2b7909c5607073a0ec9c4a04812be332b772f)
(k 9 14 0x2d0af82630905a01031505ae62e0e8ec511db19561d07c022aae579a4da36ab94491009d9689801030aae62e3da449200c92ae02270600c24a623446df94db4ab9d091700227151c80107dc6dcfc3ec881d3ebbb892a7b0fa4af850c8a0e6c924a87dc41d0a80ab81e7626860f48e239987a261e1980615c0cf44c740992a070e0255c912f95c5cf4e4131682f2e4ce4f130f18c2e1e9b44cb55c0245c5e1e5993cb51c090aa5a31908b803210af82125e087279fb1db8aeda263a6e04d544ebba18a214a48494d2886649571315c674d2f0f092122d1092ebe11cae122d15ce413ceaf8b8022115c24720e89d7cbc0b8249ccca9218845f10d5c5c4c0e0cac271583e2b09b48426900b080204a98330173134ac6d690f04bbdcd8f89c4d0d808ce7b1b52e031f69150744d4731992470855cc41ea885d248783e27008aab898025088474265e6e03e12c2025242f959987a260084cbc3c018485764959994c1fd08acbc7403198da0315cf44c0109978aa187b470ac7b095f004422384812be06158f62b090f7563d86c0f2b5f1ec552400d8800bd849384e5606662ac450e559982a4f5110c1bdb01e249e50f7c7ba6555f09c490109d56e933571303a4210c1e66561389a7b079995c4ca10983aab33012f8325)))
(br 90
(br 112
(k 9 14 0x147b259c47b0507848ae399ed8c848706e7599e51b30e5f0958ec42b9b88c3a3a944970443b482c2b9082eac960e88f4e46ba061b90e3eaf9390e570f74abe4a921d982ae4681622218710c652550c0b1189c0ec492be2e438467609d7ce4171384e7203c064e760780c942c632395c252344e25e1095257c24573861c870755f04051f47c570ed98ab1d09632c54e598a9471f07c673dc6828bd472b84e09190a98466b01215231f003210ab1982d602704046303c9e03c11f57194922e818693588c85540f1829e0183c56aca96091ccc39560847c4e2a80ead8cb153919d82e05d94cf4305f86c4530a824530795607e692be260947c0f0104abe4e138ab4d3885c5417048465f2753650d44a0544d5c01e0925342f93bd85f0189a9a18126b2b83e1384a9a59782e12c0b2a6a07c028795194673db9a99080185d3816be11aa74e0f93d1ac6424e0a6c601412c64e6b211d2cc3490854653da983e0b0f07f8860f954432984b283e0949df0032b9089aa6ca4ab3d0c0901a4d58160069ae60b43024875f6517131b30e3e966cfe90137a04d4ecaf80254a34240955a6e08064cd581e098a825ba4b51632533)
(k 9 14 0x6023e1c873125f07c5e030e00c5eb487908d41b06c9ccc152f1454d1c07c06762e0d8024903002492d0f130065a019c827030bc4803d5401034f13570537509c2607620d54c2e10c444ddc66bf0e2583c35278244e0603c9ccc13888d412a68e1600cec3587d5c07ae81d5777249d8b813858889e42350361c93af9982a2f9561e328a8465a362f888b8720eab83a0d8d4e57d4e1c0f09e0f0aae8192a73139985aa68e0a1089c1d2f848a20f4f144e228855ec510f1aa4821572a55603d769d1c54e4a882a0a9682d0aa3c3c489ebe06028ae420915c3c5706c168e01878036525a8a7857211d0ae0a144240a9202812ca062a01e4e1664ba432deec8bde1234fbd2c612328d60f0b1552c43b0828daf99803150aa034c87952030f8aab8009ad948c4f0044e169b91e482a66a20781533651dc668607962031532545257c4c0987c2d055701f490f1243ab88296a38e2b113c96ee07a483a0f335f5309c2a13818032109c4d211565021874f0ab36871511cbe4e8614cd427154b2f25))
(br 83
(k 9 16 0x2c4e9617c947b1900b4fd34b9cc19714b09e7e8612418e48327928e27b19210be1a89ce52c110524cae1380b029f88822320892af84906191c9082147064e45524734a91c1b1cd2c2c28aa91a3f870d25573470050e4197c2a7e920a10c247b26802ae0fb19080a090a87635134e6127e92320250c094b10caf060755cea06d7c2ad20a12c86120e8091955210dca9060d98212be15c14b4091912c0a1b00824552494cc65038d58a57cae12860a924ca135944d494aa18c83b1952a328616289c4ce1685a22169e87aa50642c2594831eaa83d054368e1f611c466aaee17c9c0595d94fd24142abca540678e540a82b383205719d04f2a3639a0c0497e54642c2ac182a9f89e0c05615f0aa8e3d15ece55051d11c422aee962e248122702e09571d04eae72861a46c83210ee13bdc1a18f6691c4577b4315250cc46119e89c731f1a44e1a58c463e420f6d63d9387da4542fcf55cd219a6b8c6936ba99e6b71054d61a4f49ded0c644c350d5ec7b719c85f870423a8e1189c23139c86a3a7a9612c6769076be4ea21cda4b42fc38467a72160275f4708c4e7aa250a345f28919684b35108428e1a8ca962f889e8e8282f88b281dab0447c124a4055f113f0c6339f8893848761108c7e1251718583e0ed98c639119490826bdb983e9733b490c1ee78f6971f19c677b0f65c9d944c654c30e1e0c3a270745783210aa6e3dc190e370bf064e862a0ec9c138884c12ca3d8c255371515c9a09855ec651b44d4d0c640249c57019d15e2f8ed0c9c4197cd495dc27194860919534b2f)
(br 146
(br 119
(k 7 11 0xc03079b826bf268e50c030045a1e0ab289a13bd82713008aa19280f04c12011589c0d5c15650e57e05c4c17334d0be1984db49ded0c64090ac09390722e09008af192b9d5713c2aee534b)
(k 9 16 0x368e9609d1c140da589e1b3d8a22a0a4a0aa23828ea183a33ab8ec014a5842ab38ea39620eabc14ab0e962e1083a861a84e1d2b00a58be270d26a52448e828111c938585f11a18ee6bb4a583a5f0525635230509c15879485a384235042d2020543a6a1f95ce41415d1c3c5a168244b231d0fcae72560ec3c04a1814e42cdc3b0e7341dd4844218729024763a15d1c3a2b9c85a766e3221c4d1d890750e3213624da8e23918563504812050b5f2510c160784e2b1d4b08c1e1d052fc860b1941415878aa3a970e2385a0e8b61cac0aab91c140f0b370ec2d05c897c2d108153f395717e1c645c0b51d94474b09cb313a3829429d4386b522d3054e1b49d8c1710856447464090b51c1516d882b04de802ae2a4be121502968c929981817079621cdb9321e06860c67e461d0fe1c2113d0c0fa787817711081ab9b806009c6463b0f10c060f910ae1e09c2e064307e461f6e0183c86bf0e1606d42d2005a43c03079442e87ab9b8e20a90b2899368aa2b030f00c550c94056643c0910801a10489c3da4693681255df1e4da2e861c42aca69017324c825a43d740785942d2651a4254d05a181f89d5c166e388ae42ca05a1d58430b2bc579d21c2d945c0c644c5f018091d4706a520d5a47c1949ce4171949c9e2606022d24e29470b0365a3906a72520e4476e14c48e836195449c52024d4219a908ea38280304814048d57c26d25a088789650896be47051828e05210fc3f5f0fd825f47091d2553))
(br 76
(br 84
(k 8 12 0x11a270989446014541a844140a899289e1706089c9f83609ce66a1b050d43611194d22180e0c4c2c0285c96e66c8860f01b1938060f132b01e328a898c601958c6d636385b2c6224abe1c804278992872562a9aca60a0d8e4170d84d0f8302e9e1c93a1827630da59581bc1022560a8985637b24a08856111b0d4951b550d436720abf7202c440f2b036160d84414053657cae341586c3c052d0a91805e9878cf06150162ba11697c2ad24e1420d92d7c2aefb20585f771bc125470172b1a84fa429d38078e922a814061540a1e1381ae8b9032a8723505674d19)
(br 72
(k 8 17 0x1aa98bc65170998c02e4918194d25a4a2b058644c2d02cd54c5e03cac25bc827c67a2f820d49c219a4d54c259a978d2530a8744e262192aca2687896f23594dc42b05aa8b9f8958304c258e8b8bd0c8321d8bb83e06c1e2f252d0bc3e14f064a3d1327005d911174901e218144ea1032b00a36a61acacbc29b287a2f83248744f271300d2a7180d9400ec594771f8bd0c2b1e86527d48302d2c0b1e94256158644d0f4c1951ae67a1d1c6ca1481d8926245f0c55154fc034b03a06ca5c9560c27134fd24328d864960b46c1c9f9a82806650b53162ca12822160b8c9f8161999131944e079584d49190aaee534b2f67)
(br 168
(k 7 12 0xd42e321d037a2150c82e2b1d5701e8e0b9e8dc4a1da10034d3d94c5e8e00c645c2f0438d05531d2103c061945456018583a0a018c8b83a25531796819350b419350303a7a0e958b8052d0147409607664232a6c62581400828844f86028844e060165c6e4b80c9d24028e80f94e8806b17085293664ea612cac8d192f39)
(k 9 14 0x543a6a0102a193d17095061f294146534924ae193d2d004254705c640ea588e4a0b8c818ae018303aa60a4205c4a0b0315e0c2d05c022a7a2482e061945c49153d19130745302c7a26058142d0e958bab8a61577c570e9e898cb18021b80c5c252d02e0a250042e353f15056e45505c143ea7074151f02e0a394e0b9f82e0b8847c0a05474f704648c01898bc7e008ac1aa982dc83e608e87a052d5714c2f30446076209c0c0a3d4919390554202854b4773d8046a421e87a2a1d0c86f420c9688e2b13464845c252b83a1092a3864bc3f5c81e0b8193c163d5710c060b3d8f692055ec3d0f32c0d34644c1694c2b1710c4305c0cac0f0b054f44d5c030854c07cc80c0ab290cf44c658c373c8f25a151f80aae8183a028a8b83aa63b97a382e534b9ec432a9740c0f018ca05674d19230fd82227898d408c18b83d131d04b3d158b8713d13c2c4f109589ab8111a818d21ea1898c8052d0940a2a088040b17558034e0d50c4a17a58349a8e66b010305153f10c060185c5e6e086963a15774700610a98bc2e00da486261f90f4691329c0443173f192302903271788626168b32716a98bc168589ab83d1353ac42984c9f84643d8223e132704c5e02138048311b35284b8d54c5321898226703270847a0501233f39b7))))
(k 9 14 0x263e030b0cc760a1e056261e1fa880f135700c130f028e8ecdc28446060f2f1980653092661e161794c7701b08491f1780c3d2c2103c2103230030b0db083ccc1a8ea982a38960508e122f6108c0980c8d441312e0313015709242298485e0323470f0096553084bc74944b012a65e076a65fc619842262f05e1213537114c530597024aa04a48aa493308412a62689a562484978334927825324c9a416aa261e194d20fb1a6842155015660b24d582205848ecaa1df1a580a272a85e123287d66194cd548447178ccac573582b2769085944c0115424332b1ac1e53130b2303190aca1078584e2842c043292ee4a2560a05c8801051587651146447b12cd4fc9e0c1b418ee1b4b1cd420f0b254065097caae60a8e0492c21076aa1227050244b8d4149d24a115424a155908a14d27031900c030fc3a570f3703e0c348d84e0486a1b376b030ae3b37418785942270caa246078b4832757252847b04f4271b58184855a1278d200b989424030de649c2ad086d2b270b0f076336d0195484644c0183a128e1a44c4e09cec12349aa3858659b19403492700da49436c6806422699424938cdb40b284ca4e06260789eca2ac4ecaf625996342464139c8a1270d25ae61a8ea387b46848bd46848d613c68e908c80dd9a84033b9257cb4091d2505530842b879b8060f8302b13c18552d04d5cdc3c41b5906ae4200c9ccaa64a1349c1ac4e2635849b8782717a4eca12a6320044e2b9d3b81909534b2f67)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch18 : ClosedState 0 238 (0x200000000000000010000000000008104000000000000000000000000001, 0x455d5448000000000000000000000000000) :=
(br 140
(br 96
(k 9 14 0x32221d525060107f0f49116eb061602b260a88a482896169842c0a3ac1a380d94e4c830aa3a49e88b75062a60794f74933d00b3f01054919c506f823d1841e0f120031b0f0a82a029607c8bab264074e1e16458dc03c2e2c44008aa48280a6112c0a22c44eaa70b0f01b00c5828aa382e1b0581405eac9e3e1d47c2c31050f0704749c58a8299385ce405cf64f162ac67a4986f4e02406160783ba8931182e0908c3e0a7e160f83e938584e7d0902c3e267ea6221ac050704d4e9cc4030d423218b18e421507c161e261fc9cc118908fa120590a031f13530fe4e498dc4c120ec632ba0d8143a878eb0616058620600e74051b1f42c5c830595e32262fe50370f0b0281b05a5a3816153d1ac136305c2c65744b0c82c4b0c82f4c7b0642c04729200b4f0602dd46220c7a0501014269c3c05190729)
(br 84
(k 9 15 0x2585f110506c0d93a58360a1a0552c150547045918286816058220a0e2581a86c8c221a0a2a0aa0a3f858681ec361a46110515b13f02c0e4582c344b11816220346c030b02c2878064b046118705155b01605630ac0a4284c9e16220889605154901b2b8b027311b4b0fee6851bc1b8b231ec36220a15837167907f3a02bf888586a88d61b0580b4b01b554b12c0605738b0d3080e1b06d2c1b214ea0e0a0d9242a8d868e622161e258f6194c316360a2a8eba00456ea110be230e1686c530be4e369612c5cd62d2b09c8bc924c1b115f0b0d3902223844ae0c8741811874195808c1dc838030ac3f343108b9a3c58491067e22be0061e922983c451c45888228ea21612485875f0ea15a48443c492e4460cfc02e2c454445aa91a0f310fcde227547054d)
(br 72
(k 8 14 0x14ca4140894a242e1c1ce246787d4ca41411844a42c343c9c8537908948c8ea4b0c82247006530505868f62411064c41b00d73258ca9bc81605868ca4b058cba808ce9584e130b8339b105e53471e90611065d4e40c8f4453423858a60a02ea686873a8c88f065382034222b14d1d2c069189529cd80d5387158891c2c088ea8e061f4de1a81222ea1aa60a418060a0891c2f94321e85275470ac320b00cd553050270716229a7e09c1432089c8872b0581118b78285625ce86c3953b91bc0b0f0acaf04b7c1a3821049be260488e42de05a4c2272a632524383f110b07e220a1c81e17e881e12531c844f407854f4220fc45bc16e42b03c2c2b83470c5260ac0c128e14f4403048987d093f11194d49)
(br 168
(k 7 10 0x28180aa68e048ea5a0e03c140194c14161a07c0c2e13a99e80f3703c732d148281e0194cb452160ec606c348e4382787238185a00ce792470f07053102c31c904e160f8bca90f9521f53274b8712c530bb18092985c4ec6c90d3d39)
(k 9 16 0x1f2984cf4645b0246f3d19070151e82b1f048f4356c3d3247a1aa23a8551c29068533d11195d2312687190930a3714a38044f4641d8c47174648d341261c0dae86e48035b070530d5b0a61aa2960a41c8703829075bc9050b42a4b0bb16530a41c151c270988c268baa6420747193121c1a3d01a3d5d24ad81a3d510530d5d2486249871e8c9c80c84819920280a6e7e2e02c0b0e0480c038305c0f830b029f81f09c38034b029f8c8880f04454fc044240c26320120613195d3d024558305b1f1300ab6121e048c839061f8c809c5444fcf41fc1e11833f0121e4984414641d34058161c2582c0aa67a00c043184414544b00c2c34458a9eae80552c0a0dc5ae86e48350b264371581a5806045bc1b1abaa982816050566eea0052c1601828ac44018f62c0a9a06c023d4b00c7a098447c2c0a3a9594878061a8252c2594916227a0040c0d089362c1454fc14c4413635d0f64c0469d761c130170b2b0d012c60484d4c172984c6f07c140c1700415fc2c4414c1516229a02b0302c5d2c1e8252c0aa6ba527e32460357415052855d0d4b1745d23050141c0ac38340ac38295d0d4b0470e0d0500f270507c93845311908537911899b26309c8b13e111193121c2f046ba02de55427838b0d00b89de62c34f40d02f750d08b1794df4036f0d5d9310c06793a827458bc26eb6222c274be15d871939b7)))))
(br 142
(br 139
(br 108
(k 9 18 0x1581d8c0bc422e4b2b0bc6602070d02f170703e2208908281e1c806421a1ca944404fc0042a05791471400bd8d456fe0541e053303b6df84b07ca86701de41537435ec15b66c05054161d59416f45480c8836328040c1e575e24845344b329e42b32d78791712c6c1f2a1e41f6206cce0a66dbb6178492b170bc3380cac5d2c5e9e45c544b0190876058881c26a484d17332b0f1344a9f81c2ef20b9a1a866210d52d8c05cccac0e19944653d8bcfcae021a2752c071f8081f55998f61f6f168288b99384d212584e059f81c4b01456438ec6138ac2e759086616facfc0457630d0067f07e021e4e294be630b008b8842d00884632717c5cb51449dbc14442728821008780e0adaea3a05c6a070e9f803368bab8161f8281cec239f81c2b8eddc0b3f03b1e380e908288f62018138d90828f6078159cf2196bc0c04fc0e1a3b82af219d2d555e03b6ba9b85480d79340442c02062e0b5fc6c670184d032b210113ac980cce021385c2c2721c5c57012b0f13)
(k 9 17 0x7422ab9b88a059b1158407110f408ad838a80b1eab8444c0b86874ae1a8443a0a42109c2238bd249c111d0221e08a2822163d135f0797500a45510d03444742f088ac0b95a286a0a0443c6e8220d172b4517ef608a882ce83505075af0d8781a8a56be18efc350569b0d1b510780680df945edfc3d8885e0e2a4e1e644006bc3c0bb1a2958a2160713330428e09a48561d00ade5507055841d2101c05898fa3d938a9f88b183d630f48e921bc1416470e8162622be0148a216589d442724c4d24932e4a38ec63f816be038e82e0f0289efe4e1f898899a6800d1c9c269224d6c13819476caec623926473ed7845af13750840f4901601271440226221083c071505c226104c0515d5b4ec229f43cce8ba5855155fc34bc1705c6a0a0684404fc510a2661a0088436ba834cc92019452f1c0a8016b0ba28142b4bb706e540d39bf936069081a66daf20840a6f0345c6f0682b0e67920022e210d43e6f00cf3660b6e0d82cccfc33114fc336d3b112707e33511e421258171d8cea0045c4217cfcda0a223a0f29e110b8187f0b1b06c173d150ac1601398da111745130793506c35254aa36f210815ec340d808022e0575b72880300a7ef21a0b95477af7500aeadaae3b3739))
(br 133
(k 9 14 0x350d86a2a2115c7d3a914fc24350d4842b090446a2d9d48a123e065c8423d15ab96cc909d5c110f27a05153fb717056121dc0a6a971bc9d02ba9140c07a5c6ade42a5df48a923e00635477706a22163e9d48b3a3a828aab90277d43cabc8fe75031b171dc26cf5dd2e1e89c573a125ebe4a80a2293819242701ba8097702dd48a095c3797d06a164701ba8020b4517293b0455579216743e8d61404ab8ee5c3fbc879859d04efa362e0347f110ac28a20dc53395274360b0350506c5e152e52922d90a0b6121405670ac86ea5982e568b3a06c9c02229592a3502caccdfc951a8ac3a91674362e2d9d47ca40c2b06e2e1b808120bab95ce979c8560159cb72a1a8b656524ba14850165f0c295b04430ba854726a92008d4018718452b6074565214b0ba818f84b82808ac6a1586c2b1b256be390a9ac287f3aa898ab63a092cf5e0154431837156e541ac2839956706ae606e76156e1c0f316140d6dd8b0a06fe0d6bc920375273312b0a0084e0195158192a239a849852a8c50ac0b0a935e14716559c33c28935e1fb16541a9f94adb786e2b3086a2b7f03e353f291fd5e57b16152413af8af273f0b71bd793b180652eeea0187e0d1ddd4dc49124225b672c52a1f034ac0c630a9ac28feaf0f98a08b1ca8c66a3a8be3bbaec98c5b248695938bd0f4280c3e16d2401babb958026a530e2e1bcd9a5199a85b0a5d4443335270b675270fe753f370114452428270d1c8a56d2429752b2f41)
(br 131
(k 9 15 0x56038022b13178787e411729a411d83828663b0860f0701c164c05410ac6d0cc229a861287a4e048385214a69587e9807269980e7602a080ad87e5723956248bc9d7c660090c33274d10c1e078a81f0f0c212869a410711cbe0480649110045a0e9a255664e3d808b4571f3908e020190a08285613882021e126e48e399242b16a69041c159c088380eda0951c11634d034921110c0aa14d3310a2a2b022660705415b6f0d45621098b60e0ac8425135f0214725022061f8981d8c470ac0a0e9f9424749115f08e4a2fa842622669a2184e2a2b0b429248447c113305390840d330b61e0a56c541c0096c0c66158041c15061c0be4a12922489a4a26124241c6d139782709cbd7c9a422385e9a104013b7307150823b0113476411044a66ee2f8014d2b99807013b49057d0122b250ac09134ad7c36808af92a69599a485f0123e9a4a10812be085bd34572f9c84e4d332b030024939125b45709d7c3da1a69289a26998ee2d022869abe13524c61992ab95898129b308862230847490910cc2116311c22669a0869e1ad4a09a701293b0745)
(br 135
(k 8 13 0x12214d1c904853de188a7505841633a8280f051fc356b83416140d1d1f4674d25953335c212902c2086b5c159c20a14ac209582e55fc0d1481a3b9495a28054102c47051094ba8b87e6d18d344d3335c17009f8ea8e820da6ec67505c360d8253c7d3a91404a4ec1c4108a42da0a28215a6998e403a780f0b114accc452163c7134823f85eb88a1d808635721291041b1053cec432286d453304117430a515dcac4f0085ba8572f9088a229e57ca22b8fa45934d3325130cc7f0ea9e1e3a8aa080f048548a527a1149a23b6af81e210a9568a0788401454d33252f)
(k 9 15 0xb80c262f2481c1b844fd721fb1fc95170423e2b0300b113f2b898bc1ba781fc91f8883db82e088840c0b158840e858ac444c09c4c12de3da2a488a250ae8a565ebe0981c421444c0e220b822260b81626922289c23939288a565ebe19dcc08a656e54920984707111d4de15a2929799b68010ac84252f11d2744019684c2b210422d4749af09447492d84300838ad142423a4b680b15898564208a3e7e221b8441d8c170ac0c26018ac840b87c0b133f110ac11252f1a649b78bcf42295813f1179e8955c22128ad1d257cb92881384d6fcc133f4935cb928e3b183e13028a21604d6c8e512b11004011d0bcac010f8b45e272f85f42de238b6230e3987e9200956565e8a4a669a01c9c020b044011386e110b130dc922b804a41e9c491484c8e37022061b44d242dd40701c16268a7600d6c8b84e1d2411c369c69af91c4d5b870bc3a13753305a199581833089385a2b4f0b45606588de752715a4898582716888ce0200c921f8880600ca8eb789211168ae1c5c270e82bc536934b30eb5e4d2d03d133050561ff6987e022785c16d3c2c57a61265e17152780c38292f13c2f295b1dba829010b5bc87378059c6f05c056c0375050741)))))
(br 146
(br 133
(br 119
(k 8 14 0x1c8c84832392b174111d8945409094cc2712988cbb833012245256489d89d09024ace55c006bcec85004126e7209c041a008d454350044e4a62428dce4352b99837010549cec710784ae835034ac8c00928d4c4193b07e0d0139033ba1aa1536e215878494b490a290249c4aa613cd411054d49c330aa6e2f908c4e57974871f9c9bf386e27a10104f470a4d40d0f8a1355f27dd0341e39032b41)
(br 129
(k 8 13 0x17c06360357424411d06a3e0f85c367386cd40c06ae84c28ca1b10a066a329366a1252079396e8d87f85149aaf87c65072ca36148cf0a6a061a6147d46b38526a328526a06124e0d4e4111c81a6bae389270a1a4e76185351f03a3e1c80bc2ce8f99c9c439c4a430f3c29a818290d10aba896726c9d030bb3603851f03486aec28a4d4242c429c90a123506a72161047485392718405938278535390e45b2917c73123b0e2881b4114a15842905d04751c5d208360326db6ce4e0847117411d07fb73920a24511fce46206c2ece82bb0a4287c6a428d66c7681b294868286a61184c41d890845f11cbe623601fa7d2b8a1406ca12036053f0d11cc42189c8eee34a1c85053f5f352925)
(br 139
(k 7 12 0x36069195e4e0088e4657939d82e5519c06108362e3082e2e68553f37390ec8a55132aa07cd8a23b01b55510ddb230030f9d014549c0f08436622a9c806766eba49861056736c019f98ab70e07a38010d8062e7e0191c035b289988e2aa8ae86918031700c3c05af272742b817633fb70d1dc7e8e3a0f814060181d1767553741)
(k 9 14 0x57e38d4648e0c9d82892a7809251508a3527128cae827158e80a278709e36354741162762bcd412052aae861356b83a8723aa83a2a9859c15041a9f854208f2be0b0e4717dae0519291717405410820b0a0495c364a0595e0a02c240b2082c2876390ce0a826e2e1c8541e2080b20b08e64c6134872826b0a1d8e4826e3e9242954092b82e240e958d41a8ac257c129a8717705959194842b303242aa238048719353110cc21b80b0b122939084b32a808866a004e4149f8e95a08764e8159fa1956dce43f23861470dc4e326201614e40f308648a853b5d032370649d8c608e8dc0c8e486155c1d8e4746e850b890840215ce80a0917485a41d91c2232ee4e812860f0285948211586852856106e309f80871219f9a9c8ee1b82c220d3f1d411f0b61a471d8ae428d9c8c2190564a8a5503443834840a721548466157409d0a725f2dc381d0109cacbe5b0d23a0998522f88c6656154fc050d0fc64e45587c64020e8646f229c95ce852148e85f2b948cbb856028ad8413b38ac3c154fc046732939c8d815868480d23844a57c00a1a6a3795949183e55064d4c41f13a611f0f0e83f1f193b0b04e16d84145604e010e8aedce4dcfc1587c385f292cc561e2f88c751c14ea9666527004dc2942828523196cae5f0a4fe1c9d452b0d411703))))
(br 139
(br 148
(k 8 12 0x7143018010581816bc0b02aa81655154155c0155ddc6410818362a0f8ac161e00884140681d5c0106a891c09b055cc6326206484551505c55570842e32062b8641955053908f322bc3c2a451f05e19bf05416038083e335e0676ba4c85e38a1818021f4c876074ed741582dc41f2380db818ae470076e3a0b5e006360d828f21f328a8088a152f0471d0aae90aaa082b098855c06a442eb86444c0e3a322e9240f0ea3a081b0b0282e32720b6448e22882e207a48581e0d8a838228fb183e4791193b6d)
(br 99
(k 8 14 0x390ea08669ab60b6da663d8b4171b3914f5e2bae8a79308b69dc880785436ba462b96cc4089f9c81b2333036720f4187066824d0e52419845b403022062e2fa29cc88430b884030f4d11a8a72114e41e830e56268729210ca6722e9d872079db6c88710f176c47101e9a411c88819561c2c3320815279982a62ae19a4c824d24c22416d5b0b41e2183c54ec1c9301c310b110161e05818da369340de45c331d8ae62078063507cc4766ddd13ead8c4d933c908f21084df7008783fc7b10c0c36c887d580379171519)
(k 9 15 0xf3520caa51401150550c1b42c6c561e198da5f2a9d84f0f218322a22185142a67411b4aa1521bc8b81107e725b0113465e407d904411505bbf3920882ca36c20a208570102cee44412f96e1cb11083629814441b1581545741f8cd6c2a815754504344300c55151702e3e06c555484171546c2c186a41e36218821e03171540d41212b00c39550730e474d135e45b6105cd2314c79050766d2386d0d41452980d41055105f3a11ef48a622f415320bd1db5043c0302e825629858bdaf06d7c5f310368d5ec380b5d3686a0829c89936838bdaf0f6421103a6828a829908686693070011781839d81e57288222a0a998c40b0a82a0e76ba6e82f07d7976642dd782a085f054cc2d99a0868760edbb65881f32178180e4700e62153b00c0a7207a640103cac0c0a835e10c43320b407a095c391c0f070310e7223988873941054d0ac722481e5f3a068b6473311d240f07410142f2b8920f979d838ab6e69380a2f9541601912bd3a02d7ddc7f0e0aa050d51238329084464c487390340e0143544791933044160a842c60b858c9dae8010596e1c330707ebe8e548541e0091c8421ab00c5c65341d8c80b8a8cbc80e0a8ec64448eda014cc9a1583e020b18c2b05804fd5c331f866dab63681e051b40b7e2a8159d75443400934fc2126bb94e019bc8c028088435751c0305d540a0b1851c6d5b07411d)))
(br 135
(k 9 13 0x170d914210d85c8aee052121b712245c89148e4824206038720f8704117048e8e5dc07084e436898a43c5bbc9040789238e81a184213cfcda8903d041c45008824226208e40f0e80f07418918c231cab904840cdc2f0bca41f0472b94a240c04c414a02362103650da1e02474210f07c022a061083c03808a97a1928262f02f0f284428b323e0380e061ec0e765e020a47206560541c21130ac55b884854130f84f130fab9081b2809071343777130a40483c480e6e1981d1c0c1a84e8435152f431909e860826e1e0cbb838009c8d8e219064dc3c134da9e3227865dd0c4c27b886c448e8b8321b0823b10477123a2e2082e1b893dc04321e6e1c402190263a4e94a78481e38804d3891d1743030b0c499148943c331bc474f411d1043120c48a8d542848d464104dc8e9e7106a321d330823a19077705)
(br 137
(k 9 14 0x3b686d414904eda2900eda264c9b504bca109847274114841098270e9a6dd300253320603f1206130bc571311ca48c11cbea454a381a09b85e0987b2b8097ae826033107c47090183e093380ccc470ac2b2f5f6d490ac99019782b1781a689215818be332f6d43250041b808f81f9907da42418cdc07116d03e2b6921a69320ccac3ed2ba26174dad21a424bd498f8380f93c4826daf6924c8992715c0e02ce0980489991b4cd4d691f069136d0664a2189a69581826045b49abe0949b2601c9c4a8e6601c9c2625311a4092245f48b693bd8499384893271b8f839d978c876318d599310324e763e1fd044f29268e217c940e221b8442e32da0641100865a5b43b13c3b2719995d1305d448f9881f37099d9041304cec13416d490ce495f03b14b4b5e6c3be71f022d2496d531520994c1f201270441d309889d273b04c37170890cd7cc9333a4fce3e04c4e9234a676c118ee443a6ece00b0cd201c44920980939681192432264e099045c365606160458ca10a9982789239891247410cc623d99d0433a09b8666d254901c17335847c692266403904744d25612d0370e80d782d313346e824e1197c1d30989042d9ca10c24652038612917412b0305)
(k 8 14 0x4e1f07c5a558664e3a12ca06a1f8494868f62709a66311f09c840909d7c626a3a864e8230a1b72c06098d24ba605db4073a0489d1169853505c170308a034f09650b0526a1a3966b0a2145c23e58311d25429acd87929224bf0494c280d9433a8836795e9c842091d06a8e439c836218d11c2404b28bd090d8d66c111a8850c34a4138e91c47658ca4e1a04211290d11c7408869c9babf6109184f23665b74d6141b1a86abe310669a5a0662d5b2389a895f090bf4a2d1b6106631091d257b05)))))
(br 139
(k 9 16 0xa83d1cb51f91c7aa21901e153f0f55c0e958154432c623864a21ae382b014d47aa210a383a32d600c0a42f603c5c7e07a38065f829558ea2361a0281c21058041d8700a421a03edc1d5c2a87c2c1b07caa460206c043544051540a36028d6573d8f9081e0e8e3c8d413108d6cc4505c0d9464c42d0988405491181d3080a427e5715c7a1d0b41cca32c607cc2051841d5c114844f0715015851c550280aca32629a01cb42609a481a098ac109586805435e5ae5a133d5701522969e8421513c4215131d038cb1b682aa1de4ee0b81b031e8149d8c1cc960a0daabc86db87e0920655029f8f575440f5e4341f0421779053102703496d571749200ace1881aeb283c868c576dc496d19390031abbeb801030281c21228f62a3e058141530838f40304ddc641f12c32060c82e3b19363b40ebd2401058c21f050051c0f00f4f1f150702c07a707d8c64c5740703c64f208432bb8e1e82c320193c1c5fae789742103c9c03c88a97a4b69d81d511d91c2947472061caa9f80f010715c073b1440a1da5e383f1d1142c17050541de58c0e40cfc030711cf6510421755084470106cfc2e0ace368845e03a5642238cea202aa178ae4701af035d04d8a80aa8c221009ccca0a2a8420a02804fc65008e665051757006055d51790d004164704b5106c540554b10355c0b6bc0d1c140b15c760a2e08402aaaf02a02215d1a8f8154709c2e153b07312e46a1a8f85daf0301527169d8340d4702d1c81c8abb690e0d1930e3f57054941)
(br 133
(k 9 15 0x5635108ce4509024a52b1a99c09152324f2b1aa1421555d230aa1201186aa420e864d4c45d064a44ee38a45d14ab8ba336e359a416510c8120e95abc49c8432a8088e148e9583a219c9aa0822a78d4c41448a850565f1d8c1a315d12eee3e8569e971a92e209a86f209aa1e1915c4a4d707241432a8631c9050e1ca40c918e47603c8c72de048d5541907812350d855d354a50850441389a948421092a77355503c6b0aba62188138c4657419293b0ac3a828a06054d415054c4ec511d92e038939072060c4e4d505247c074030db73f4483d7921cfe4503570341ab887e570cbc80a9aa3865dc15a19750e2abf8194918aa0360b3b9f81605632924be8528a760687692630f414dbb78f2faae009f46ce403472360606e243957154ec143b278742c57193100c620a2aa050568a85030d016a2078561c1a62ba579fc8a31d707c4ab8828c34322819483e07c561a390300d2b8715c76620a92822e0126b690d0046a0a9e928ae0f474693b9581ebade2bbe87a349a8adfca41511c7f0f4aa097d22b487aae52760b804321e8de33a5df424492b57175ae1da25247d3f94b49c86b8f88a06520a4ba021740cac341a8f81a390349412f)
(br 135
(k 9 17 0x2a0a86456422e8c4438c4d43af6008765c141ed2ee6322b094311d8c90a28022117464350488406848c9482b210c99c23944e60f010041d289590805849580465748c210525d470110c5d011906c2cc403a1aba4235475141682024425241438560c848121084209192320b78430eba008ae420b02cca04e18caba3262004424a1942462149d8c882568a3e061d82281c4804a45d148e4340e8821a0608ca61c0194bf81094b1810ae86a0a29581e67194ce33caa78ce1bc3dcc04141deb8060187948c42c5c010430183c1d454f0523a42c656148da5d438060f4f6300c860f072360f01310b02315cc40431210f250061d88c84a44d00cfe7d2903a42428de060f095d6315c940908412e6358e8ecc4644c049489437b689702d3edc9a7e025742d07b781e2d7f22c4b18008a82d5c0ac493d1cc40d0fe9e1e01e9ec60d4517431170b4102a52036621e167602a3a3e8fa2a32a29487d21848fa2a0f22a6b18fe14be8528a762389e228269d5cc4641c3f9143c2a1d9c8343b06839be8a8768a523203c2a10854a4194d23252f)
(k 9 15 0x236f43914138a494c40d1485202a0c380b3b20a283b053101605415c86221c15059d245c2b065cc9218c76ba0658c293b450644f13c4f47450b311f0ec636f04a634d1db380cae5ccc69a3b4503e8e2b8c98848525ca49123f0cb18fe453b3d0706416119040b3b290ce933d0273da73b20a48e20853471292b0995d36a79c42c6d1fd341f379fd74658c13425ccc11f05d4f1f0b310ae0ca68ba196d6315c194d06402095d23144a90fab864c4944c231d8568208ca4830e04c2c418701416decd10ade8704a32463b1f032464108c830e56ba4380b5e8936813493b092161245c15059c0104c2e009685852618a48c8256fe02894010285817ea23814130bb311217052d00e4989014a405058321d82d49130eba3e6206068d23f94918452394925040391d241a230f607493b1902a134906852463f914ecf41bc3e030115c7f37a39487a9a464a5e0aca42b0c918293f2b8143272410020a2b0cae914128a84dc32e828319284a2882d705686520962432ba20a28182a2d11c24090a8de870539054ed247c24d0854250909a7e1b454658c45411242d090a94e45114fa2a32760e15ca4278e4091d3f0250e9157631b4494d15ce40f0a9d9e85d369d892138a9c82b0fae8a58c64190064e2315c5723192915d34944c6f085fc39490a4720f80d04347d054720a9da4834f4539f4ec7232032524d23252f97)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000010000000000008104000000000000000000000000001, 0x55d5448000000000000000000000000000) :=
(br 138
branch0
branch18)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch43 : ClosedState 0 238 (0x200000000000000004000000040008104000000000000000000000000001, 0x100000000055d5448000000000000000000000000000) :=
(br 112
(br 139
(k 9 14 0xc72990cc2e22997410b09984b3383790542d274ec5c1d210170f9d8c6667e6a118542bd59ac5c4c109f82a173c8987415028848c04011d96a420f866d63a548842e26620600c5caa150141c978ac696655244ec5521084541a8842b22663a15c3a3d630537d0bf0c88398b81d18ab2100c542ff4a8c03911733136d1944d010d26a0b4b02e4ca789a984b019a47d0bed9f84f671a80dad321340c036901210046a0048ecc010ece80048c3a9e4b67074d55414171ac3301390b42e7a02e0246008e90996670f4d60103131551014131502e350525ce86a1e879cb33898a968171aa58142c1ebe83a2e1885c4f1d2132c1f4f1353810166a20c043e9d9a8021d9a8f8282181898a8350e9f83b7d1a8353fc76b0e203135726908578292c2ace2be0c3e054f0fc3b91350d45d9d07ecaae1d968263b0b031737)
(k 9 17 0x1940a1e634ca864b002c24b1507e0107a963e121a52c86010047c8402c250c5705a58bca83e1507c2b06651cce23d1c47c38b5908d62ad23584dcf35e1a1898860d4120a04a5ce86132829681704c28ca0a1e8d52c2e04014189a860fc711f35cea59783c80a0b6751690227e6b19cf502962f8240f82c0b090241444fc0fc44246738a5c14f594650fe145e86a6108020a10c244205330124f4317194863283b323e0cd0db405c887eae01d1daecc8767f223e6e06349944899a187e1a416573f030c676575d371307c020ab289a862ba59780f1d85815029682d940905a5c0ba86e1ba58811b8285963638151094c6e8113e96527416534bc309e29d0ac881332990902330914c2a40908465737139904b04ca8b92a2601412170242a98bc170194c09826fe045f867543054a6692582dad04d8cdc5114e040bec0d026e12d3c29acd08546318c442401b4902a643b603a071208eb54604d8ccd471e647c1bda80746330ae96432f4705e8625a8896438108d25a980525a9c090918a2631a574662192e04745d2b4c7024095a23031737176d228fa40901c0a18b50258e04dc4dac230249e0340d68812b40c8e8c66219782b93ed48c25ed484cf15a3130131))
(br 100
(k 9 14 0x5327e0c2ca0e6d625882641c0cde1a1872590350fc247604671c9643a2f3696122860913142110b06b3e47942ce509433e6aa296a6d21652c4307d84ce2e1c67c594313370b4431bbb83a5906c6ec30211a7c4b590b46a1682594754c14010a2726a0e2fa264e9c45135cf9aa98390108c48b59c9a89f532d0527d02370e83a3740b08359f0e8069f2d510074630bb8ae3b370c33e4b51390041abb9467c97062e1ba050611861a3185062f3ebe0442f3a061f7179f5f0dd07025a360040c01168d82ddcc3a83817923c7225abbb97e030e4c62d73244261f95117158b184a23914c01136928c060ea9806ee04ce42a69c70020b81098e41315b1430c20f090240c1f8e43b362e814b18406691dc06a2044c201ab05443130f90a5b3703060734677510ec0a97c5c5a1680a886d1581db1f42e0139d4fc880544b4721445c28c8844b4289184c0456c416c0826098047c012d51838b03a0241874246918c241607968f9561d0a8c68f22c17225a2e009c43b630586d9b388a281012d133745)
(k 9 14 0x8a31408f8391b17178812b8c4541aced144261205222a3a392745a1b518b0741d0e4d403161d896620e5c4394b8b1cc960dc8808b8e2430e4891d030ec772c8543b02fa2b8ee760e818c21d8131054a23b8c4e62c7c14078d82d078f8912d1143c5cec0d2028a5a479027607f1e8a314f0c48a021e26188622614477221a9fc59c8585e953485e6e348dd141d1b9141d9b89a3a1317072960e8e4132d4504c55cc1c9f91e5737006ae00d5c544c479f8dc6951408e90c582a8b83b171f77074c265810d46e0aa7639171a9f81b3b06d5c370d47554510b46b3e3b9b9cb5896269f8a23a1f944dc062c140445c1acf99bb90a4b02c08723b00a6b2d0d8d67c1b0b89c58721b008022617ceca10790c4c7c370d7173e008996a285c18690da886a03164bdd428998bc2f23311451417bb84bc2875dd160c1d48aee1b171dcbcdc1697da49b08a66d2a20d2065a0f12c258bba89f25a797cc4349da2a8d880f17370b27ca2830ec3741bb8b8371f1998837170c42e33950741d370375050151710835908ab98373ea2348742a1a86c1d21114e61d0151c70846a050aa423a9f0c1211d4fa8c1906118e8b4361560cb315cd6aa3a008a9084896a88013f833b378b47)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch47 : ClosedState 0 238 (0x200000000000000004000000000008104000000000000000000000000001, 0x100000000455d5448000000000000000000000000000) :=
(br 142
(br 144
(br 125
(k 8 13 0x1b0ec1a6e1d05a66271612c242602237ab096506e120450c4c7c0d04d24b44b1e46ed625844661aaa4793c11651e409295503fad111d09ef256aee4c3f5688898195553cfd1e0d3701070ca1f0d80454770389946650966e111f12cbc24733283a37010222f00e6922110d73e5ec6618b2d3d076422d08408a6809f843328480e02523290e140098c5a7a3b8b4ec4780839b80e6307e1201111d190446537098851f06efe852d0cc111b8f4b59c3c37044752c0983613339b0cc76198d80612ca1d9ac1a49844f4dd492d9f0b)
(br 139
(k 8 12 0x1e0e1d03d3e1080e2e961b670aa0e9e0f45c25210984a2f0780c7873010d87a49139302e1d014ec2b8a838051717c783d258158cd5dc0bc27339a0086f0a80df86c174a1e6e0345a360586c6696128a93e150d805fc318cd2c3a130f67c5c4212c5c369304c4a9e1e2239874ae1f87426020044c33251b06c2e3fa482ecdec65a7a5f3e0d4362f7f06c0b17334b1f412cf67c5c9f2f27c1ecf8b84a037e096fcfe362a0095c054cc946c8403808a5cb13efa762e1098d4a6a0966163251b0579)
(br 83
(k 8 13 0x35b2894173e008a8088382233868637c3f411bbb9e40d024844e83e07c3091985051841a85855330a81a6a0e3d9f0ce2f09064191b9ef28075517b580e2a03855079f33d105579070bc5505b3848362f1080f4ad60883621048691e07088c9a80a0b00ef2c611333f0f43231b581a05b19a80e1908998e829075180e2f5702c0ea306eee078fc102c1f81659a57907088d605509a86a1f94554258cdf18c7e2200f8a7e5581d8de4cc952cab0c82784929561fa7838650c1e8120e873e12ae6022a1e93e1a9f83843091092a58121f01f3585d10c2022a87c2485353f06337954fc3f3309250597)
(k 9 14 0x7a19284942d4cb583213c4c120e2f430499b0700e2e09951682833b30ccb42c0901c832a076946766518ccb41296904bc04358b4942d3d04c9509168385e03c4c4a5a410142d090a85a9e0e032e0b8cc071b8089e3307694416a8143307019505c661ba7c1c3b661e804bd2c591e89492191782f990746e0a8cc966c046730c09c9cf80cb42c13ccc6c6759178b267179a83659570a5071bb38d4412f01294b2010374a1280ca8075906b12d2838d80e2e128dc06cc3d0f564025f7696fe198b42f2905a2fcd490b413108fc29be790891e6e0a8021e1aa18381e431904a5a0b2e05c16c207a5c7c030c8869e1502d84d4078182941432f4b01e520d8d443970cc521e9a02c2aa92e034f89f090526e02033c34d550b0f066a50d625a52a848e6175927ce66a0e0520e37014103c2d2d9c02caacc3e24cf4011110463151283db886050901c0b02c280a0b9f18a63df089299886a3068861680844cc11198c83592602e62a26c043c354307024250705972543e0087cb2353f00b039f8880b93cfc1c010386a09480d3182cf46b0a8d41cdc338b9645e039acf82f0907ac6ee0cc04335918cd41c63411d4b5b6f))))
(br 150
(k 9 14 0x12442248644cb2099b8024da152407372d08612079686e6a0790c1c6100649252d059703c0c9b898860b0286a32eeaa0643c089286419179eb48250380e7e190f0100206494b954140f03c5c570c89857692f3728b385e1ac025e6e014032a0c97a881284cbdac491a4bc69511b8082c3dfc2f00e322f372545ea210c2c048cc268632044320e4280e479f3305770dd3e1280454421784aee860091699dca482cbbe822471b8ca009686621b197802650c66e112f3fb9156121300892ca04e5c7caa3584469218997633012f250583e1b97809025dc1c090dc04bd546514010b41c61054bcf41846c5e5a2b84215a301250a33301026c632318cc1f1c1e8d84a0326066920f9f82e7a01030849201451100e3d171080e3d9f01426128f57c5f191103a9f129684a424f836151092af93e2533477702c3201066a301250161a84c6546678e0de215f2502d012533470be0f9f58c727e32cfccc1c9f872023da3115100e5a21002ae191305a13ad2501c3d5708a5a21098cb187a1939378b)
(br 108
(k 8 12 0x8a4278985e999f04c02171ad6714132c82e5e528094ad8393f1981c510032a295b6f00c288ecaba8281d17598021b81924b42c0f04c5c05df4eaee0a01486fa31ba8dc1d547d1b90a130b45e359f2140f134fe289e15295b0dc42802520eb60b2e1f91c660758c14d9ac852020e0386e29012f08e0d5102c3701170d4171aad8385b070fc521d1b8097bf90a290a4dc589481d954fa8b383f9500e6a2f9f00d3f0ecaa7f14470bc3427844fc1a2c8d58c1ca56dbc47248295b1b818025e238dc1acf93f8a03417632f295b07754b)
(k 9 14 0x7d4b82da4c1c4d1406af3727e2d944fa452bc661eb1bc89c583d0c97866961e4aa00bf978455f2a82e029a82f69017f733f0341f8cd2c2c7a0d45a177f3a9f41717a28cc28171ac5806114b40d358b0b12ca33b9e4bcf67c3f09f22a20d8335b0f03c371616a28580222979e8008180203158b066b61e32264285ed225be8020f4325e96fe0ca2800654192fdf00c27261e018bc359786c5c010c834cd2c791e4191e8064c4c0b05cf67e2d6c05008bc198b13e66f2a38a720180110819b816074d8840282c5c3e22049d81f28c0414130b395b0dc091cad89437072f00e0c899b80e470c811070223b07098cbe8014fc442c110706a0a431975770842a1d4fa6e0e0ea722a325eaa0bcee0840a326e068220eb6de3490c0c979b81c898c815193723bbbecb8791d444fc11058127d2506e7e0f6200e2a092fb90125e055f41f0bdf424440f8483d092f0d4120e6e3203e1206088745c049e9782a0903e12151102f4a0937075b03d092f024278d4448efa09417191100c0910cd4bd1dd5dd7c0fa8e547f00b029fa8c456c6e060667423cfcd47a1f96c05a4bce52c1ebb80cbb848ec1c4317d320fa192822163d15e7602263392e3e00885940c07c24f44303eb62237070f464130c812693b9eaf8693b9e4f40119392f4529))))
(br 144
(br 112
(br 129
(k 9 14 0x4289e4b323290c4b0f8881d4b168ecf4a5168c41d429d865168e9e828b8cf10cca8a7622c7c443b19cca467a0c43f2311244f4488e84345853b1703b088f515cc32924249964cf5161427cc8c6d608c0cf474032653c94b42c33995f433b88baca8a038c41f118d0ca1f58ec4451a523e892248590cab03a4d95148d31850de21995144986be9e84b08aca167e0967efa450d08a7e3e2246086d68a37845230d08c4325b79158cf40b0687c44742300c1e05b3b781e8d17a4f632f49f5bbe13d9c438d7906bbdbb2f43f5a46624a122d8121f0b43e92e6074121f01376d6b62791a121f319916c629b1fcfa312f431cc1ecd86f731296ad9362d7f0dee6fa1183e0f868e88d47e793c036f25310508c7119838c68d028cee2319986b7f1bc2e1f5b231d08c2f4db79f4242187c1a3a5d8438d0916af29e4a6296b20ca521a330fc861643e7ead0d23094258f1155a1a194fc3e914fc45ad0d16a3f6f2523090d6460de0a47221ae3c94230f3160532d6868e8924332a2c6545a29d86b8d0e894214cb5b1a1d08d092787eb4977c35c68054f4692bc804d591ad77610eacd61fb5164964687c26b48cc48403c9a45463326465430b5ac2d3d231944f4303c0616fe024ed2f4307c1109657d09e0e28c9f76792648647561f086061781c25acc41736f2c1f4f8b13)
(br 131
(k 8 12 0x4c420503c0a098d50dbc353f826356f04c4235310314625010dc4c540090a28ab0f988330f829a886273a189460cdacc484152850c4c3f0964417a3f3c2a188f47e188f4dc4a960f8cc158cd5dc08b988c6e0987c7f99046b609895fc374501114feca2a1a87b1a231b89414b40fb191e551541494f70a8257f3e8c4611f9ac86de963e96caa0a6a078ca8a050f20a458d03c0d18a2854dc568a928081b988e20f6f4b1fc621e495bc1564550aad6010c50c3c1f151307)
(br 133
(k 9 17 0x35976663a1298ac81198d58461a0e87e0d2911034467a068ea7e4a06aac1f110fc948d0f9eb18de4518b58488f3d0fc6b114fc3e92da9185e450e24a9e8f115561f03630908c3300cfe463a18e3c63330fc4a5b230908c1f1d18d6a4a62b20b874620b8463a1ac8cc40c1f4884a7e2c80dae3c8412844fc111b8ce446b1e88f73089f87e17b5a44743f188741d3d371167d1d1892b19abb8623cd29421ea3d5b4a2a10c74713a8ea3bb88158c7147877713d09416ee94250946e7e0e8947f3ad2986b4478fe7a3a250fe992d8e89624223763a11763a662b6344a626a3a8c2716f3e8ca3c9f8dc3f4798c74794792dd8fa3cb784b76664689e4a62b2164717d229f88a08aaa3c31d89f948c61e6b4c463118d0a50fa7a348a7d63189b8668f278667518c686763044f27efa4a120e1986f670298827b8aa8141c311527e46221c694467a1881f2311244f45c032a8c6311f49422ce07e664a5a8717d229f91d88671c6544f1c5f55468888fb18061fce87ee24652124887a1d6303e92888fa3a3a86b18481d63310fc3f1d33350b)
(br 135
(k 8 13 0x9a00818026d0d601250f98878e601809f45411ad612217301c0603b980a287175134844f108a81203808014d2145650eee20cee602389dc9a428a359cc73011f4014521158b334661dc0f76039b845b4710184838b9995dc4d1a6e604b2bbe1be8250109835730d4b24b4219908e6079284a6608d34296b1313c1c24c4710ac5a18e21c41e0e020654f0775188857303486cafa120ec62ee0cc7d230918a69083bc2b99d4074c90c6e621c5cccf251bc59a8286e38831a7988a21fb8be84a18de1ba786e06378229e03130f1f49e0f050b)
(k 9 13 0x194041bc7e79a601cb2786a2f0bc6b96548f4238f6f27a18027106b9e07d3c6ae2118df0ddc188ccd4ca9a420045a05be80e0dddc84310385a7b88f2378de5a7a279d8b82dcb01c0403e58f29e3a3a928026e6a0a00407008299d3c1090c0bda00eef1e47815e48f10b3b999e108f814024afa0f276118d2b41191068e8917913034dc6b068048c5c4d1340412805fcb4bc540e889521f3b0ecf407c2ad6760e888de1508f1d1bb8979e9683f3585e867607c8c3a222b4b4a33b3d170f49a0467ad61b876a4b42d1985a7a498f838083e1bbb8ca9a428a128bc734c8f8deb24687c18a197898e63984e8c04899886623024c4940413015163e00964264d844256ca1188622601808010f9ae640a4309259d0240218ac812590c51626118c42202e6459247c18ac84c490290c243119a3c8f2301254d015229e80926374c8e60212448120111950140559b30020a591324302b189462120488c68ba24d8d6c1d08a4dd462008014f138b09373090dc05147c1c4f0f59c1f030cf9e1ce4ccede0fa783a1d88c626e8a1bd9c0c041f1cc3e676f1323e9e03130b0f)))))
(br 106
(br 92
(k 8 13 0x2a21651f4d531430faa23a886fa2a0a08415016f0867d152f3700eb6310665aa10453c2c3acc8f43330ad801ad99ac93a2d0905016017f0b22f6b0b414863581c912d016f07cc4dc3c019084f9b0c6ac240629e12ca18807632d0bb3f9b13eac256c2c1a9666c0e860b69e122d90842096110c1acb58c2d335b590553304c63c9ac1a623c842fe7505ec6fa1a8b2f2636a0bdfcfa7a0183c5e13c078f712883f3302d8de5f44f01ba96a63b63080ece01c05fc117502d6a63aa0f5dc165ac034a0e2f374b0143894cd5bc050d4052d009b8453c27cc85e7a03dbc9e022a3e8d49e0345e6eae1f805344f53218b)
(br 152
(k 7 10 0x6c421565218fa0d8d5d41408858468604612ea0a1e1f8d42a3548d647d0041a91ba9622ccd815f4fc1fa7834b2663604466314f3540a1a16961688f011505a1a27854021b3313c548d8698bc83500a78265a808a81e050047a2a5a25842aa4d9846a0a03c04f46c8c2a4cc6c0f2d07e1f334f0cc023d15118b)
(k 9 14 0xea8b12d16220048c090893ccd6c0980a8b2d911fd16467a1e01d6c31038467a0a01c62f23d4b59079074b04403160b48c278be2ccd6c0525803167a2a0b4142d2589e11ba8c54c240480e3105970c42d1882a980e118485e530398a5ac821118086e0513e2cb412118b2ae028253cc43c22cf4b43e95d46aa25a2cf40425d1848a325df6ec4d7907150361ea9c5862188433153050f20e478483f37848d48c43314b5923c6222cb4ae8fbb0024a84a58620a1ec5918783d0481c14010494a0104843637d074b0991b0bcf4b40e15de44603162b6f6a0281b0510a58366d846b612a601d0c07050360a963a8c432ba8c76cb6a69e038420dd741b05b091808863248d1e6e0893c05235b0360523750900a465b264d647808c6358057412614f37310f12c6a0287e374b07118437117898ca430dc07119fa5848038280a534b992198ac8b604828dc051f50c3e95c040e6eaa0040f80ab81cde5c04bb8b24795df41d2c54a43312d6a02556164b13c6a0a7e463887aa6278a6421e8146d840110822231b0f01e549796811bd002463a95444cc6c562c489846c023c8dc2414cb4610a83c6e2c44459acf4612593c258c4f07e9e12112300412d8de44f3f092b47e2266de1a89612025bc5e4592cf4258583282a5a2c6cfc8df4028dc371bc165c374b19212052b56a46016c5e54ca40d8280b2e05a58b65a91a9b08090ccde0b2e0dd5c36962183517daa592e5a95de4460aa6b202c7cb26484814b52315c571f370f310d)))
(br 100
(br 139
(k 8 12 0x880d5b2f29848cf93e2ee2531b1c45e0da981a2e0091e5ed68a0b62f3e008536b350ba586b2d0985a2e8a3a0d81b352304c35231d014491e479912f9f0469f911b0d67379344a6468a5aa2258712996a286a3894c0a5ade298534b1d1d8056f22968b8461b80a53232d0dc53230d1b6112c0b6f1d8960741dbc76359180805b585fcc8d0447448d89bb792635978de6b01452d08ccb2ddbc2d457108b2692261b8ec52984048c499b96cb46c3c02924221e4f995148d1fe7cbc1b8c2461d0f0dcd1231bcd6111d2f01d6b2d450111e490f13f364900a28981d6303ac77615c3a0d673727c0d1d11096c6489845e178683a2d11bf26bc8b92a5105de4bd234f8dc0448c356c45651b15)
(k 9 16 0x12d730bc00898fa181b96b98281f43225242c098b402e60a4dc2d9c0b6445ed6038b4042f430040e171682817a55088c9f0188c13932d0b1222f1f0b404038fa545e864a863932d051ac2dbd6c0e808172d0b7f01c462c856846302968020090e8465008a8b215057f01205617d970fa1a1d2c893119680780c2f4a07986858c61231d0d5032d7f0341e42a7cb5bcb121925f42c08cd56400d84753e5a2cacc9f3096b780db0968855b597f0d48649024611b657d055300e1516463151700422058e21507631da505414c0e6ac63b421a964352ca99181945e0235371d0d47726d4c073b94eee95641641d35073bd28abf80705808242983e1b97b183e2f23090d0dcc20f01d9c1a83807356107ad8e86e4d82849b88f8c66a0e23dac0a46b206e6aee13e1db3528b89bb30fac83a6a0e2ade0146e361bb4424051b9181a02dc40b35371d1ac537100ae246b2fa960a8358b8a82a5eca3080e2b2e2fc7c0f8041c012d730f012a627c2434178994c74014e81f09070f01f070f154313649510345088d6c744907584170e8459cb54c6105ef40d027e2110696c990a73248a11d37670f0b05c07090dc463287ca22f090d28437091d4b45))
(br 115
(k 9 13 0x11418828d80e228481737148da5809075319a295b01453290701c1a918c409074b3728a78450888a28a989813534fa48aa613791012a65510aa6c20e5a25a2c8b451569b0d4154c08d58152d16b62a8623e13d551618c5d2dac0222a2e4433aa92c3b8b3f3705b534f16c968b1f0e296435085d54a512d16c20a0e3a04812920701231296aaa845105c4a48d1188ab51dd50d53e9219c06456100e065581d14a56d2c20b5444310c66c0a6a0622e091a9489e17025146ac20ea62a811171a84636c208a8c58684611899263a919d8010e9188805011984c761cc04012911004264107c44756c16c999d24ab05b4119b7952118fa28880a551b0d0024631007521f10ce2463113037160f9885a1f453b026d60122e44452084cfc74dc4f0d862863389e4d31371bc8a37c983a370dc22269e16cb40c7c0d93e5b2616c7441294fa78992d0305070f)
(br 121
(k 9 14 0x3a918d8ec8b3a8e8764b93c82020d87829919a8ed64631d0ec1e008cc8b3b1505a1e0d48cf3163b22b642a7c970d8821b0f03c3e51593f490b42d488e81e328d52c4b5503e445c0912d6459078e9f80d92d2ec22aa2d2e2a37a2c3fc462020e8960acbbe82a0e87c581e5925d843a623e6e1184b4b8a965041d0361e075052ca646ea02a610b918dc58599306ca60f05c7153592310474c48b0a8361e12c1e3630a981e827e0a2a66b3e922a83d2e2d00caa0d87a5d74048d65df4109665c414ba58034b078b32e3e2a52c1e2e620cac20f1b8b370d082fa3102482311d462a76218c82b63a107c44b2d9488b1b4bc68369712e4b6f10441497d3f0d25cb40b62c5c75847f378625b8d26c43ed1247c234c73c7130a7dbdcc1f0c63a9f2d1ac9218a19aada98de0eb583ae22ed6cbb75351984fa7a94deb67f01a9eea820d634c52d6406ae6aa389652f447d1d7540b8eab3aa1aada585b32de45e2c74248b81a3ad8aa966a52c8926a973e2a0b47c2d00b992c495d10b1a62248294f01a5ba82dbb11a021b938b13e9e185329f1a44a4c7c992183a032a27d3c9fbf9b004b32e004749b9f2d5b0f07)
(k 9 17 0x3c731509e2f078a8461d1b44d14b4231b08c7e0548a5a3ab60361e1513490ca2dc688c6c341686d84548271e31b50f08c762a2788b1e3f054ae2d911d0c45a119946c34dc2ac6ec2048780ba28c754494688e2c118b9b868d82fab2482a488e8de310dd508d1e378e82a0f148681a626e829609e6e13450744f370229e261e03e4c4993c3c654537150261e05e7c261d1503c0f1304c3a2baa27cb41e098a8352400985140d1688a261e6f1e114dc9f0042e3a0d8e66545371555104311b08a7e120f86212b613d2e1204be83e550498914dc8f0d82e33090a48f11466131a374f0248f8d1b86b08b6451d5041bc78f2410fc446eaace01a3d8418684634137351d104451f0d8e62d94802a537052b6459508a6e3e5a88645298d090f104353ea2cdcbd278d4740f0ba7cd51d8f03ae20e8ddf4045e5cd3e37083aa371d170ce6e6aaa2aa3c33be9b848a80d370e86b3e3a83a4fa48926e06b6e293f0eaddd81e688753e2a351dc76b3a6d4dc43f0eb5b78a66b06eaa2afb4a1c437675518d6c15194aae2fa2aa25d424155bc343f2d8e99835b1a8c5c6605c9e5298dacd5fc3724892ce26c5c3e46d28293f355b6f0a43a3785c9e1aea822a8d449069b835990d43409438d31594b07))))))
(br 146
(br 133
(k 9 16 0x2a188a4645e2f8d82f84928ae41070c4663210824368eb201d649f39185042f295b053432114c5e121885e8e0e8f85e5309595103215079b912921c8de2c2d9481b5b611ca9c98323f8a4dc0aaa2368e250c8470c888b86e890861232330375723948c632621fa083bb83600928cc17008c236622d8dce62c0b16c3459082b6520e0d964954c0c8480401250dc66448255947310b6375941072f4f0041a4289464290c8321a6e00abaa20281e240d1121a0e1441a2e82393712a481b371980e234f86eba622d8753e029b9cc592222c8b1982a896c34292085941890712a980e13cc41886e829e0e0c4820e2eb25e86e3f192240ab19483848070901c82aa025ece308a4021cc88390b4fa489219ad8685214a79649f4581a5eb649470b2158508955028a829a7a0ac861890d9f0a6b65244882b63a0e265dc5f178620e521a4be143a321485246298d2532f0641cc4940da885406a881a326203c480e3481cbca40d82e2c5e72008468e0e83a09b9a84a1d08e410708c232fa3929480f888c4475f2919072416111c52888c4318371422820e52b605c1232070348e184342906ac838991f02c5c3107198501432071d02562191841907064bcc4962447068690d19076240d0343a22848383f0b008342f2507f768e460345c3e2e9774a4507312900e1e590e8421b334ba02070d41034350b224045d19393703)
(br 139
(k 9 14 0x74490b2382a1d0703a5f022be2a9a4a0284a2a450763a250e58e11134f0762e239085a4a638444c0c1089894d464070c8469f0d24c267603c15cd1f0541b01b0a7c14e56c390786c068d8583a320346c2d1086d349415298fa1c8b82319928d82b38160e64404029180b4f9c88868861d4fa38761102c9a3a10c444c641b1888c2f8cd1c3f0091a692a784ea18863226028861182a69289a2f8584a4306924167cd5440d8687467510343a06a8809b195c16074f01a2e0602c14d464c41d2881e21244542f45193b0640b0cbb82108403171507c3c64572886a320aba726e03a02b62d868159f0aa159f0d063115b1d07074499f4701c723b0ec4510d9842aa638021711151d01f8e24454444c642288474330d01a1e475f17c8ea2228141321190b4422381a06cb524446abf6a17464495f054260133b306abf4faf83ab6a64a068ba0a838e8ae3b3915c0e0e82a0ec6249c8c6913b19376d)
(k 9 16 0x2f4309e51130b1b40700c6ad20480e9e0f8183e6ab2861281c039a8685a0fc0e1a6ad21866c6d019680d03b09a4d524448441c951ab48229113c69350d51430b164ce12834d418874941d0d5645a0eb64d8065a35490440e019089b4f428484f072889e0339170a21a2156c7491069c9a8074f2540c248681c312535594305531b4289883e098bc0e025200b69b86d4a86d012fbf05eda068624818838484c01d3a6e122101c4c7e64084277e031f6904a9a368cc3731570b626250c4dc1c04492fc5f04a7ca8024f2f1132a009781a18c8991b8f81f010c99c009326919375d1304c1367490760d1283e0eb633a4a982e148fe6e360746e2e3e268da4a5a0616022088690c2423188e4040d9299852148346cb20cc823a020e082b620a1a78bca8ce9202c9e2d8dc162e0580b38111b10c5c290e80ca81d95308f8925782d9c492db0a64b40c143c990da039486d0fc3030462a5e024a84203c481b292a05534bc06224541d0c13178178780e8b323e018bc2280cc41c0471034e20180a289e0315114063300c4c85941d048d4023b999421a8a803291b894241c55b3d22ee045b41c9a260269e1281d08ae1b9a8a97a18c83bea8dc5c27948640c894dc3c1c0703c940127c869e00879b838a7a18434f0f191305c29078647f0b8ce1e026e038dc2e0fd3c6401f73ad3170f43030b0d41965019070a2ca370e50c5efc1b8b82a14816e2320e9e0c81c070ca18dcd5dc0d0a43a8e0e83866278d48509071911a0f090541a363525950555)))
(br 139
(br 150
(k 7 12 0x316101c54070f09415071d184011e8ee4a07150020712da8783e179e9c831010622a0e5a874943fa0c40415070940e3b72ae09e1e452d03c2a1d329082a1d2316a1e1502103a78d6d584c51c131c84a460bc54188084c3c014517e8352105c39189a8283903978a8231c8c404420f8987823010b41c428b6a108142a456519)
(k 9 18 0x6c238d8282a1d13c91238aa8a740789ab81e11c55446c041d0b026011d036022a7a0b8841505c0c1e26320d43ad63f0d43b22078742c1d3d01e7d13196300a012100aa26a04f00a8829ace801648b8053f95404fc170d4fd1c6c343503c2a19990682a7a026a236024a778035b05c36ae0d8d51ed4ef1ac0701b54f11c4aa2599441281ecca29e1086c26238af7203ad80946d43c0d808368e28928b6b5071508416251d00bb2ae4855c0b9ace82107928142e360b81eb957070d03e42078983e2e10814966a31aec352b82e0f5b660843402ca32625a8b50503a78160282c451880da8787a028ae0701cc406d454358053c1f1e8045544210088a610b1d026c63103c350b828567404c7e42c6ee00c5c0f9a85c148a16228fa2a1fa445c1c64ec19016191ebe98cec7e2883a8f3f1d82c1d9a9e83563188cbb8ca3112c2a0f9d0d80f01004c25987c033a77170d73a773505c020d1b050548f06876ae489845e1780a1f4b9d245dd8c5cf41da4877220786c6a7e029e8598605598ec1f02ab82a0f0d414053f95c47b5878bce86a1705cc676ee078142c6574e40701c741a0082e80908689413075703413571682e0b40c5e17be85a2e2a0e322d87a151081c3421122261606928b61684d5cf44f2d838e83d2d1a83a422b81e3a260b49e7d150719631223d06ae892ae15c345749193901c4885804745d249c9223e8f40a8f81e26ba0763193b6d))
(br 133
(k 9 15 0x470c8f4c60d034a219250f8ee2c8d82cc60d170c67a009284a150d54432ee02a4a023e8482a6ad25e1086a1f09074570e858346f0741a12153d1703a190a9a83a0d0575486875bc8a7a125e06a3b120d83a3d175b09e6a322d8645403d16242f22a5d6c388bdf471451909070127a008aa120e9644a6ade008b27e06c1606054d4652a8d5fddd1c2119068b8fa0d5fc8ad20a874fe19128b2353d772f232900d0c90965541d0c9a86a892a40d0e864d4b2063e15c34163b8c8b82a0a8788e0ad896fbc612c83c2a3503c092cd6ab868ad6b0ca591ad6868c80f4f0ee9e671a8a9640f2ca84c2278bace61570d012356302e3503ad198913c45890e6610d0069f76b6035cc21ac8b2f362895713c971a8a88de921aca38091ab18097d174f203173ccba6b5a02eb23c80d1a135aae32520e6212e1aba06be8c4294484887624523e13c04b2ce149ab781889b115c231fb5ae88957490046c5c090ded657173e82e322e8fc8f490103d7d0905d63149e834d48f23c46917d0680b4979c81d5919caa020751cd4510d48f1a9ca49140e8e4b206623e125ac160105246390e9f86f2291a380633a4842ba3122868b8b20a9a83906bf8394906b7809788f1d068c4551491ec247878545c192623e2a224b6c63a6a3f8d6491f8a53f0d6f09f920d31590741)
(br 135
(k 9 15 0xde1a82023e8c5dc019684f00898ce0e1e0d80226168063a2efe0741df41715c6b5103c044c0a53c3c1cc42c0d3180204804a48c0d50cd601058d6ee520082d74c40d2bb5a63310ee6921451f024014695cfbe23e8686a1a8ba26b9be8a81e7d2649932a6a284b18fa00a29d84bb98a914024030bbb1db1a784504d6c68120a826b55cc41c03a68861d03c1d8c4d01e12ba46004a10b0f10bf83e349ac8497437d1ac0f00ca40f4d09176635695d7484c44c0eb48541e3684d0c0087bf86d431a46b01c05cc862afa18d34013b452f1910cab210d2d643058c91e28864524611ca4c9510c98808da10805740145084ad1905988f9122c82acc55c0454a422c48e94215049bc8a1a9f58cad3e95cc4641c26bbc3cb210964a4a20fac60e004030784ae9185698caeba425684988c8980f032d28a3e8a808211d0384515c54048ca4448e864ae0641c0cb58eb1b68320cc795c00ae8e82a45074d2f25)
(k 9 16 0xa8b84c2d2f04e641b1846b151717b28151317a180e2f0627d1513250c20e26c745a26162ca7c0bcb41a179cbe848da17bf8a81a154515cb5069883f1277a685b13054bc4f08e12b20c51cae2a0e524a1c82afa13584c4060a0e4620a0ec62189a8a838d25e0384c5e86332e268ec1539135140ccba3c4a621a469010282d9c009c89424a09b46789050d672165a149b43d2d80a0b5d391644a4b8c82cc47c0c33a68594d490040c188021f4923d65346419d348247882ce921059c411c874b40dbc248f912570d13464c4143d03201458f0c4768f490de3167030b1705c7a09169040b565ac3d0b494041b5085bf83609224ae25024b297190165a19636d0b23e2d07305969e8259c195d4d20b78360f8483e2184a683276414509e3e2c859470c29eb6524a0496464c41c14935c44d01135240107c576b00944c4da16a62ae9a0c5ac2b989147c04918a26202524a0ec97316b08c4a0135aae62021a52e623e10c3ec6da0d2ba3e7f18a68c8526d0869e128087292269b465bc2d00c36cefe278d6fe2d311046d5b10544013b450b13074b2291c81cacb58396b0a80bf88e1487e72b6de1a4631d6d1a40e52038b4ed14631ac3b017f1b49a04804e5bc0701ced14641fc8ad6570102601232900eae038c83ac6da1bd5c01194d252f0f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000004000000000008104000000000000000000000000001, 0x100000000055d5448000000000000000000000000000) :=
(br 138
branch43
branch47)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch75 : ClosedState 0 238 (0x200000000000000000400000100008104000000000000000000000000001, 0x140000000055d5448000000000000000000000000000) :=
(br 139
(br 99
(k 7 13 0x2044631b50f102463100e9c541343c81268a9fa885b87390669a411c8ee0c4f548a283171450c3f419086d409687e4180a687958219cc38390f830b03706368ed02830f070161e151c8390f0541e5323a33d)
(br 148
(k 6 8 0x1441b0d1ec511b039881e1512462a27616d74e4311d9440398f581a390365b0d150c40306c14961aa2ba824d)
(br 85
(k 8 13 0x1cca6134416d8d2788e0d1b050422b0d93c052d47146be7a02205335d0f211336d2741ed4ed5745f6d4104462028f48c47816d5060435440fad862be044cc3788b68a28220af86806533d3903d86ccc760ada07b46be9a0344222721c926269f888512de280ada1a8306198ec72238ec72da1c87a24a3b687a0f68c92752b4d5f08c2f8d81622660f48c22721cc44ee740025e0623a494574474d310ac363b088928f24c141c111885605230d022467b021e4e883174123c208b8be0c041f91cecaf1ed74af41035b43f23a6888280e5348e8c392048c3423113d15)
(k 9 13 0x5607054ec4195876410710d1c173da3054511542a665f6d05a1e798117cf272158f60f6baa3522f0114415a885604a3472f8ba0868068d888ec490683623020038e1088c1a680111002421b028682e0d8681a022a821e81c82208ab05151107b1f05211841e56054ec154d034151181017150d4101733f016611ca192c2046d8414308580b111702c113d204146c369357d02561e0810d1b05044f4035045c86088341404540d94d842988a880515288a60561410c406c15043420868f446049b720de0e3d050a8312082876391b4b4111ca681a822a022b1e4550aa382a310543504052580d810f1540a3d151117738d0ac11288085600444e61c209d462c20f28c2100988a866056341e73a306ca30131514706c151c8081b1516889e8254220200b09f8c28e2a985442f91ec4b651c54103602044022a7e471542a0040ac283720a83c0b0d905856c110081e4b2b1093a310223f2399aa8d80253a3a0a8ae80842a82022583cac7c510aaa85119416c2360a3d810d23))))
(br 146
(k 9 15 0x62941958421519052061600d03b894c082802bd20cac1f2049c569b8ed020e4d190c492449341b03948180d1b063260f020a08c4e1b0044e72088ec27391f17c76149348c5c0c149d8383b29268987607022461b02161e0f8522d1384c0c2930848855911c38c086a15844db0c1f46aca39124d80cc3021a520aa62c87e40868668e17a046424432050629172b006178272f0f0d310c41e078687632ba031090f2c93c08470ca048923de9882e093b2907034922ea2455159481807290cc621b023622564921b90a2381c3e2b37594183e2b2903054b21cd4a0c1713942022ca0cae74bc264a41c2a138022a2f57456521b02820e4195d449ca0cae948185283174648341071c41186878499d8383466042c338bc0c0dcd99c14670f8bc2414869c90a07e0741472959534b)
(br 90
(k 9 15 0xf808360e674199c8d94c9e1c4101b892081b20ae99ad816576d5045d335112466be19aa519aca0812a7024e1a08d0d28998d855150cc5eb28208412a246aca9a381225c2406b60f954130205237011f0dc52470dcd9471923eb7124689e04243c891d81e069b83b372d9128e53b24290b32408690e3406c48528921ad8868e49a9c67024eb20e08416878f8b26f534702e108f8cc0c14afa48be37a3a98f608ca54c0f308d811ae8dac8365300246c213aca0c08686f5287d642cad8b28e522780d81012c88e5318604b6342d006b63b23a043c206969d1a19a964c936f5927070508612150247c5587d0212962e82424dd9c938a30112c5c2f01801a58b8be74e42a81a048416d0c1bccaea043caa26d62d029490842a2681977b01400898171784dcc2e888baad371f49124b20a1e9a0781407a684a05460269d1c0140a8cec052588d051e45ebc4682b081f2ac3e2e6e134684d68380a4d1ca4903a04111f0911d641bd277c8e42522050a963d842096142828b20925d0e42871a049624c835744306c0ac86b4b01ade1f0514652814321230445e2ecbe72110907b05c523cbf0e478165c849c81072d62f8be724e16a72223e921491a2f8143135319)
(br 76
(k 8 12 0xac1620c5c64110227e258115319492907e220446525357c12cfc3409c03170b02d4c44649a238647b158f56c2b06ca696193f12c5b0b1840b03298cae94918074b058aa2da582c340b0460d34cc19a8c0c5e1b05997e54cc6c598da99380213092130f270894d011249c54a67a04e13030f049274b9d1685f2120c3d34ac4b089290105202362586c8c672d8899d224a43c9c0c0a56c3c4c03e148908819382226a616478b41f054bc042f29c68020d089194623c2d4cbe4e02c9a1501045465f27131939)
(br 69
(br 160
(k 7 13 0xf40f12c3f23828f5441a06844643f1e82b0314c147b76520120a52149e87a29a5806091e85868172d424025204868447a33024611d4451058680e10a1e161a39a160db414d2c0f0b0d8133044048c8f48c05b6868020d20cda32299ed18b30a86999c906408285905530027e4703a8c148180eb2198fc03178860e53061a068072983114b41)
(k 9 15 0x2b01700879ea18433080d4c368a502921e1629807124bc080d14a9ac81483c0846810f48e52a6c20f604540b534660e01c223e26968189a9207c330b070b4167b021e0a01d6400a08a872810f0fc0e1bc485320868820f0252960cc820e106c65495255044296a68a40c5f06124240b0e2c210a1a9918020d234520e088a65229c689d7db40700f72520067b5305110a41e929a068f40d248a41c27518aa1484d68887a158247a1a299481604a58891c086db1254066da317c2a2917c9d24e46401958460706807dcd343c2753491908501a4878588e20c081ec094ac822409485a8fc7a47021ac208902aa2a03dc091822821aa6a240838b0a980c8c640024632238642c4447204346cc7448440d33070f050332a0307e824707206322081a110381290733a1983881111c858783908a981a331c8588e158bc3505452d74391589729013b9a68784703dcc9d4d24641b4720c8f5349c39b688e194d010f830045b6c57c49470da9232810f0a40916c282e4ea61626822aa2683f11330a4ba820e0d89c2d0b030640ca68be190b0f49006320c944342708e1b0ada0892411064f68534108681b0d59410221a06a38c37206c121a4708cf422a21088d613d848c94a9828320d144cc248493a0b2991948271903c2c19533908e510d00ca2224a872515d4900c4901dc88ea252822c8a60b154b2821a048162232248442a8244459412907814b67))
(k 9 16 0x26004140784814acfc8e04d7413811914c03ea4244cf48ca409a047a462889605292084b29813f20ccc444080902410a424ac5100ca6520aca604820a1485605414700129398300c110500c0a52028460401419c8cd182a1340e1e5620476198ed1c3c2c11cac0c04868467b021087b510358424b2a620812016108e663b0f0ec1f86a0ac838287e0a70246330a202821a0a2663b0b29814944ac35051c410ec3c23998527614a7e1a82b20e961d8e427009aca61e81e0216460386e7613a3a480e3582c1787d0212a6461a2883e134d09c811c8f8270f130b01a120e07c8c7639234811c8f8481f0b135311191743303a682b014051c47008c802273d00e82288263b195d02c070500e0d371e8c2f00a0b47330cdb44b11c080207410d00905530f41a17a3ae8960ec420253050ee0e8c0244e5500c19d838074b8129000a687c184093878cf0913a9858822082ccc410705d1906848854c00a081c3302962386441730b4332713c0442060b51a2785a5c2442a60a22064540a0141c0511c65341682a842b270b0f0399717938122d0504e1e16a640852810703c2c39179654d2d259c3301619533b0cc004131a3f473b064258147aa2195d066048c07410f4e68c2582d745312c1666064f6048c25a38834b0103a08680b02402061300a123d5300a0b09008f6048c210148e0d01411c80a0b28c5e967608e122700c190627ac94c0105410729102860501c368a40c00938984f02161e09ccc12198581c0380a080e0540504190b814b115ba7))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch85 : ClosedState 0 238 (0x200000000000000000400000000008104000000000000000000000000001, 0x140000001055d5448000000000000000000000000000) :=
(br 142
(br 139
(k 9 15 0x4d4428c849c3a518444c1b06c1e219904434450d9e92af8421087826360ac9c2746036a25b270e8682d91c9fac44006a5ec152f034a21e0088f32511b253304c1302c1301116d3b007271144f143159d14168cc9c5b130f9302b2d039b8b91b056270f9312c42070dbc998683b1993874331301c360585a070586ccc9c3b01ccc77ac4408998068aa7ef266360b454425e1b89e221e82d01a3bb044cc3c96041712cac7b1785c8440809f840978085e0e1bcac871f808b802364e00ea41510978a279018b8a5009fa046cdc258c206b619a8a04745f1f84c3a0421bd6b62aa88068a815e4194fc0e21af0337750042102801052d0143c9f8b8bc54514086938008352c5c4216c0c0d17051d06c2e26228208a0e0221042a2660ac42e60ac42be0046c87239599938025f198672627461088202af8cc5c41010823317108e85a1f8b504991f99939323f02e820226220025b460029e260141f025b5a498428e1688af8360d9f836219908451968d809992a689614434bc028b81f1131ca34d07c454404fc089d6dd2a08a68f2410ec45b4013f8029a0ccda7f0d792081a269f88a898a4d1b4a38e1ad142ef241054420f0fc3b6d2d8288e68159045c3400ddd187e028682e0222e64e0fd44517516ca26d111d0360f06dac2c7a07eeab61f9d546a20214404444c3f002361a00401053f753739)
(br 131
(k 9 14 0x317948069a09535dc4100a7e19393704a12153982601039343c19258820242168845c85206790720808241404d047c071280554412f43810134db904464012d6aa168120e4d010f25c08774702f0f02a6dc87207815b4644b0120e25ca9b4014d0f816f67047251b80117878022a5f044cee534825b855b714936e477193987027130561e5a09d3027251d13444139f806d643076f0945a0968d34270984415049280f1303c0b4a158494838082b2f0644c070d0884e008980e1a10c1c442732421bce2b792c08561305e13431117611810992a6998261d238b2130083802198665e812b0435900a58541c34050a5294b01c140445056c6d0862617cf64a0b94f0943109581a68a3770be5626720382b04873370de9412024307290b443508241c074d1102d2b03868020487337010729134012d29486a10711ad8145)
(br 133
(k 8 13 0x1f158188a850360b0068d2a1f030b74e752283949d802c370ab72a02c3629674a83606c1652b7ca1fc5b29670fb58a25b3303002b601a52550a51405a4bce485001a71c986430083ad8188e06c5e67853140129035b0fe66a21a1559c17bfa890a018bfac2f0194ad888aa02e7f8537186d30394ad8185bce9fcdc5b292f754112a2e1050cbc1e0bd0c0c3bcd8362f01ab201c82022edeaace00dcc7900d04340102c03416f1114a69848ec3c0701c2f11091d94a614103295b164ce2f0953a1e2540d6c2f4334805fcc50339b8380886038084948323f0039f8084948883482cac0e1a1f874440581c04a6b43482c0e02a301d0b01113b4581)
(br 135
(k 8 12 0x159cfe088da3900534ad140c8ec3c191da28323f8b9641900232ce1eda0e1b456268ceda161e369350c2b450242e429ec84135bf0c01670f076028ae626064e4823a9d80a06415ec0b03c040d0dc04159db654451c8456d114e43311c85368c33208864282a687221a6c38420b01c173f05670e43b1f15a2888054104c6e72eaee0445232032260051424a44380888a10f0a8268a4a9a0888635bf92834802de1e0e9092a699875154121ca3450241f80a28c9c9781b1100589a1b6801bb19a6829930bc45a43c1784a421b6906629930090129129b8090d8082c4408b489a0ddb70c36838129ae669010a43d370b6f0f6701cd9cdc04a33d2906e521a1f8647a1f034ac6d28534ca03935cc6d6901114581)
(k 9 14 0x421103178dcb617944a302fa1673f838c8329509442190889af812838c8b45e5884a32ce12bf8e60c89834222504c222180494bd6ccdb4128ac0f9f808fe11424a400d181c94bee445510260e03929425111190fc15908468d7c098ce0772510ac5b8723d181bfa226b686221699d0e28bf8013fca80c1113026d64334404bd6c94cd346d00580898020e52b6052020b037f0520e148444d141b83ba9d8114d1685ade134ad141921452428a64c29115b95051110b146335b288fc041beb78a00b6d18da4d111ec163775191313437870529ace13932022b04c6e16fe7502609998265194808664c6e268165222b60602727460099e0a5ac05a4a34d2b086267504c4464bce414894663e0cd34b4692f012d6169325e9b0bd349c2d26b482c111480e6e9b0cd346b16934bc046902202e608928165203fa4a00949b8133602f346b0f49c02122e494cd35bd9c3706b21a786e020e520e803464a09e271304a94a4440094844ec110ac1a11732ec224a66b6265364e01c37364d2b0ac259b14a2237670b04c4ad209834131108f6b0b49b477635a8ccc9405fc09e291e090709c4d1789c9856431a4f40ce120e3b9309a3383b99b809482d039b8682b0d82db42b05805fc136910c07011e94886014d114581)))))
(br 144
(br 139
(br 117
(k 8 12 0xd205c7c0d8f4102322208687523208f8118d8f20bb3a08682e22aa1e482920d8f010926e228ea45174102e0f77a48363c432286c37045cc5d541c3c9ec34421ed24ec7909dec2793878ea79078b83823010383a918de44ca1a360a1949c8f011226e9206cdc1b230d09c0d8089c1b17a52b41a912d0ca4e1b06c048c44f42d004362d7901c1a008e9b83687968023a168fe0f108d86888051e938a34d2d01e021d8fbb06c3a0e836a376068023a36a3f15e40d06ea4108daa88998aa194bc2f2d3d13c5a8f19898432f14534198796808051e968041e9687a02a21e842aa050d1b2325)
(br 137
(k 8 14 0x8c88661a09cb4664a0760d930c4dc2d110102e273b0db2226160e8863f23046d20b0d2b0b4020882c56130665a024e0b48c0b16888053c96a43b068664a034cc77260845a070d1d83b01132ba614f313700f2612a783f1d3b1888875089f8022988c88163d9088a2285958697a4a463e1246211a88747b21011140d6926959de09827de920d07002009f91834109b8e92c78270b0b4f602004270e96dd8399380c983894311d97f1a0344a472a2464dec11c8834510692968d8283608b78237604f262225034220d92d696800c9a48994676008560b0d868360d8054a4e5311014de004bc9cbd1b25233d)
(k 9 14 0x34947a104344903804d10d8f2a8d10d3d450951e0946cf54c0840d008baaa584647a08c4551e88a28e8666d2a8ac6d2a92822253d124162a734da022a83823113d4511416a60045696530222f2d0081c744b50446568a04494561584af64501211b47a0e2ca19a5dc9a23323062f24aaa361a1c45e96159ec5e420347a460de56210d4101a3d6d11451d690015502918020b1111e0523251c4fe11a288a560454c8a1608c6c1401155c4997f066460a4a06c9423113d2d0447a02d2c0a5293c8494742b0fc6c2d108423a33094255531791543a084364a0b06c1625550a6423e662206c94452b0844a22958f8331b05c8a1b2b08471108d92aa827ba85a4a360a0446cf48c1bc5c8f452b08a56258dc68aa07caa2e56052311e56029981ba906c142b8fb52723c378b82f33a5c68051f6a3a821aa22284501210f401412991e0e1b858b86214cf4171882d288c6c530146c160c6346e0e02d44953c2b038f4710dcac4a129e8d8253d0f4ce16a61c4040e3d4513c251b052d0b41288cf4793a9c4146c2192c8a2e368d8843a9c46c1504158bc8438d48846c1b10a2b488a1b08c5c1d48c6c142c3d3983c828d92a98680201c05144f050f4050701c1a82259142c5c25348170141211d61)))
(br 133
(br 125
(k 8 13 0x2083a164903e16620d82407875a4360206c3c411d2b3f002c2076163e8f0f002223b2207c21a794243a709610c4768f0c44918da8ba31a705fe9b089484878156ecea2a8880d2856823a0e0386c1b05d28841b01b372907058485615848210115b482b092a8d8061f07c561216462a88452aa8d8a5070d82c24c423508466207c2c421b0ca714b8f954cd38c795e88560ba530a08680b8187c2c045dcd20685919581f07cc43ad24210c441a6b0c5dc75088521a0de9d5a620e3590c270d0b0919)
(br 90
(k 8 13 0x2c8ab0b138b81e591f0654681e5e4ed253234b2532109d1a11964adab468b87927331b001034b908a1166f49c6ca11d410d01436092c8e2038906c12610783ea5154a564ec86ac9b8a70f10c1e9e2a86886b31a0143427a5c060a1ae4c660d5384878a53786a9d9293034cd649c1c028783e0503022168f15a3e0609d1a0e0a2e0bc9c1f1d043bdbb2356817279b81e4e8d07090f223bd00dac078fa35a4338b84606a6420342327090476aee13835a40691a984e21ab4dc1d64640f02c742103c24640b1781e242c87446848cd680b1d16464cc0b0336e6646a98d2532f0d791dc16049641cdc0b164ab6a2783409192ca9827592f2325)
(br 146
(k 8 14 0xec0e2086ae81f2c86ad8ce6555022022b0ac210d81e1603221043602158d2019c46d94b25309012d20140504170b0de686918b2208a94407cec661e159103c05152c83809070bc0e3f3b1321207331914c070dae87e6f410665617a12d253209791869383f2647e32ee6902e764c8c8342c0e03801d3f586a08020b0b6d2234036a5b4100c1e170b0d231d02b0900918ec0d9040444090e81676320041b3b0bb4f9b0993165042aab69482278035a12220e498aa220441f158bc25a42ad385c6c170b02f0908d3a99180e010e83600c7c5e034e01b7a08694802286b41c010394a04d09f8e8298495444342986de40d113300655111853214e6c56550d294a55495859770a37a3633a9cd8591b553f09006360b012325)
(k 9 16 0x1c406036410d12808665d8ca464a25d945e1a1224a8cec052c80f0909d66344b8484eb2ca00c2c7c1f6c09585dce20941a12a336006464a1a416e20581868d217a8820d48681808192c818380e210d806021911550360b298bcb33626c340d294120e5213612464a0d8841b048086445559c05048132e52824a6062080b2e20818e8035301a46250b610142200c5c842abb8061656178ee537100b551103091902e0e08655017141150020e0b0f00c00c34ac158bda4161c4350404190b50591959286905958bc3424032ca3434a08f81a592b07db0eec2719b0bc008bcb2d2e2058e2a10bc05a4109c43544b2088c81aaae8211dc170b1c54c242094c35666c00505361a291280b839f8073f0c86841038a809070541a1d413f011155676f0467e308e61e590705646071d8c85904c98362987c248c0f80c05040f0843350958164101030823a07591741f159184b7868711f1dcba0c91848971f19ce20f0900fe71f1581b9888b2118b2158220212cb339f8b2090d05667091d83878670901e120e0e81c02832e0821bca03a0901676b0230d90404fc410d1943e0f4e0652b60681e719905c422095c78537105132118cdac94070d86ac806375b23d2e129e4a29759437f))))
(br 129
(br 112
(k 9 15 0x1081123090f4019182444764e2483e34a649c444c03e640646070e20f0191848260911250b2088229212e62481604938889822118492b384a0b014030b171084e2903e7b17918684e2311128487a070942409058883e2f0f4148d740903c9cd20b676f07a461eb9846260f48c0df2646120269cf5cc340264c1c3d0b81eb7bd8491948463da3552120704c12664ab602c9c0588928d6430583144645463b1e4cdb4063d270bda44dfc271e8ec138882276119e85876421386550918685eb2938880d08d683d65232909450424e13c244c0519c251e4a10cd75a01c349c04b599e0b33130340290edc0bb1ad25790263b51938881304d58259921938098d0137a4a00c2f69a90bc244dac25f3c35d9c790859cf1319f4e4f084131e4b6a00c6b292343e12420f88646b4b58985e21087521f1301486b25e8d6261f0925ad0172cd283e5913b53b2331)
(k 8 15 0x8a1204868feb21e4222c988684b84b08970927948123100c1b2784ba86b28d26105efe4b87ccf79315943250247b3d02db8cb84862364a0248d070e2970925614f07b4b9184806691c40607c265cf6c226dc41f033daeb79fc1c4c33614a6dec2432949846dd42106c6f0f909181f13a348504216908d0f9086c8c090d92b098868071184d8d8692b0944b414861978d071e84111b79fc29752342123310d0fe2d3d0381a2331255905046250901c4a9e038064511062522e0886645270de752288918674f1940c9424340881c9c0881c113d45731fcea45038f44c308199c94b41104a5a061288a1a169d9322752098524c938222608c68384611251f04c671184ca7252d3d0f0b))
(br 131
(k 9 16 0x9a1e538a85a3d81c5514168a82407450d09c26a1049fc8a8600e1e6e3083d0c279650dfc084a40c5b01d850dbc0d328823f0386521a08694a29587b0d17e521896c241d30908775d1c56cfe2aca05f7e5201ca4242a80c5e3a42008c43113048021198412b6552d23c01310bc7a155741202469a1894e120e1e0b2012ad38386f0f83d673f80d68e8de1a0983e55092341ea94134e5a4d012315370625b092c80ec22a855c3310ccc20f8ac256c3d0c940bccb7eba2e8ccc41bf684631290ac337b735b16dfc593f8562f5b00c331e80cb2b67f1893a184e130745612808b6490cc944c0187caa2662d61b837550fd08cc622a90c4c2759070f234aa23c94ab139acc5dc01b5831592715430ad8180bd908ee0f9541c138a507013d2ab380e03868aa4a496f3f8466d1940701031ead8a8d6650f49c5187cb42d3d0f51e0f524dc1b8f8f6b4553107010c4478e7466f7b0121003433b918e21f5188cb4ad146406119a08689564423a01a82b20e039ec3e1187fd51238846331507aa8489a30bd81c0387cc22a87c5435040401054c2068e82484612b0821a3ca4882520e16884612b1c4c2124a0c86b3dac8ac821a1b92806aca0838c2123d8372939818f60720b880aeb783d231cc3cb208c04643f09a01a09ecfc3202378647e3a005041ca41528c7a5a01e61a732cf65212460c9bccc956c1d1ebd5120a80bf8021f0f609309085a41591987c3408e8c664232048cc6118484b22d6f2504eb25516c610cc6879192701073105)
(br 135
(br 125
(k 7 12 0x5e1a088421a3a8821aa20d2461a52149b9581887c2442e60298f5fb9bd9da73671cc0c04561ac3e42074224639969581a3108d52520460d6f730f8880b48269a5c4041f07452e214b9848d24d216519)
(k 9 15 0xa8e20300c5c80c043cdc9400412d20183c1c34710dc3c6903250540040d94244464289a425190314411691b1424a112a42226094041a111b0f0b07a461e81ca471079ec010dd4868108648c24941401068020b454bc9425088152537190252d088781e3616ce0185e251c40d7b0503643030b69094713d828a84311014692f710540af60344a02d0c44240c6409a18210d0e60222320520e021b0500c339b1c46e5a21889280e13008b422161e1c4060f0d148464a00888e67b0d8021e160943c2902c940cdc06c02d21e0e6d21a00884a5ec2302b00d4b4868a41b2571055d0041a05e1b15017b6e19689b361e024a1280f25010461a1112b48c836030a41b0d06e024a111e8785b3b78060f052361a14836d2098dc3c1c06909230eb881f297b07868520e0a08c6e1e0509a7b08da57466422c8661a36548d236198e84626c04dc3cb2124a17964039b86e23252c84c3c0380828772681d12c496abb23695d1accc8405218bfab10d64233581c1f0985a7b8886370f34c0c27b880af603c31448f27b880a006a422d21e358d237010042c0d740948c22d2079bb3848c988062c8843615251c4423880c54643885c0c01c32269e13c4c6c3c2c19036a2194e2361502c3c348c20868410d038a80e1e448c8e8188246c344f4d839485a03425ec19864243c1516812330d1b250575))
(br 115
(k 8 14 0x12827330d03466220dc6c1b3f8459c0d004d64a5a1989c2e1b2b0304a3b011989e031303425016f0669e2736812968081ad81284efc9c2b037f09c12968ac0dd43b0ac5c24c8898223b6d45a901c2208846020648c222603845bd7425045bc25331dad80e12856110d231260e193b750648d138385a6e0ec644a46113105a2b49838260680232224604774c4074464493071462349808c9da28f801068cc6cbf0183876038cc6c070100211868cc6cbf0183b7ae800b98380e521992ad82e0b8c81a3624e349301938397e4f0b40c94c4118681a560348c941d508b429508b6b40c84e1b12933107750524c2223076231b26c234d6f6724c76014374e06405bc8d6c1700c4dfc08969462634527467606423a26123453d)
(br 121
(k 8 14 0x663e5f8f64ee60b5ccf4360d928890701a25230380e6b3b591120e3b198d91a5fa6dec11928f8483607011361a1b2ec0d890706c9b09256f5d05a3e0d8682e13575646449c68a789002e7264e0e07c8c2d0b5bcdc94c40c9180e039be4c009e91b983dd2936120e01c04ec0f60336613f0dea3013d23290463719224938d22489498093839884ddf80eec2d189b8620c90c7e123d23255b02319b4934ac4d918288091c899e11c8868d94e190e84e569487624048cc624e00936123129930700f762f49e7e168bd9b1b0d232575)
(k 9 15 0x1cd9c734514a23015b0f653a6b389afe45490e65b6f09d14342f0f82204984763e068a409119504c765eb60bdac1264c4626d209a343e0e8a862694a0e49069fc4d0241c1483a4835140713448c789c9a07130029a128a865619c9a221e807116d0186b5a919897606a740395309189a07115b43037360f4bc099b6701d22174122646b613826072b17e2613c2b7e9b2f017f0b4421ea3c064e16cb5cc5d2d812ce3096cba11e0212cfcf3601806b686de5596427939ac4c5910984123e03e1336036f00d1e2d43e079b09013137250264c84938b64516c8a4e86229fc6e5b1bc8a3d0486800d487ca90913311bc625908da90f98898318d0908cad478c4466e024a04c12624d92873bf33ad809312d9150e75ac0cee64e259b14a3d0f83e12e68a1cc3e922529d1a590f989b8125931462110966c7c2c868f49c93198c412cd844247a02b61892ab623425150c1c1f098cee6089280973450099b6703f36621cd2514dc128c42404425cc7c091e83e3dc31640d1e84b99386e228f8f41889423117309015b7b0c4230f445cc4a049648f00929b84e0259c458f7306f1e4a22866623e92018126217a556c0945434d0ce3109dd42402508ccac75024c44c048ec3a84e69381e938ac12ce5b22b98920fba89c98423b048275916c24c62409ad88a1f3996f1459008f45b090d084265904988590189804a9092523142560f9521f271307e50899380e023a83d235b1f09116919))))))))
(br 146
(br 133
(k 9 16 0x26d642b32136b2467e12936552649c1c27137324a623b1906c0106d651c2c8f81cc4164341c64150781607193b370cc62298a6330502c36aa0d8bc1b1729acb382e331d916365314c34029ea2ba4290b6e338558b1b22c2c8553510911f938345c166e7202327875f1d810c8edd651c550476e8e3a06c2eaa0b8bd647717a787205cac3ab2060280c771dc5e03b75947074010f81c54ecdc06ac8148b299dc07ba114cf165301b081f1dd66740f964bd175f6eb62e9242f02e0baac581b0b829654c172f6714d3c3453458be23772484f5386aea3a8a08320f86cc369ac42cc369a094a3b01486820e1742c5b412ec8a5b96d04760e6e06076470106b48373b0710c2395ac83f5900c1d6ca2825e4389e20aca38821a165041c17cfd1c17ae8855d670d5153290163e0ac2c820a46c61410ac2c5c064ec0f389c8585261411f030ba322914e0d5d03ac229034100f0a89eb332078083e92079640e9c55292146e1ba483e652a8186809c4a9f334e0d194aa1f031931070e42926486322b56427ac89e2b4e4289c3404de914a413d383464c41c3914eb28e0dce4472b0d0a74f5913c541d04bc30c2807430e40e1a52255389)
(k 9 15 0xa594117749e1201b48335b44aca188903049a41f04a88587233a8a140486d841b592516207288694812213487b4293c45447b1481217853905c620759430500e018bc3107086f6924e1d1903e994929856159480e171d030b08603248f892031705253834324e620e0a066320cc65344c07064cc947b024572a2a42344c38736207030b1628e3f03912cb0305295b0942b0589834938c8acbc53bf05e8629858153d44031780b17a3945745d01900ae858192407c0c2c0311b5a0fd3ae8c839885d070ba491f34cba06167602616ba05a2524e4dc3c290e2eea20394494710ac770903a285442321483ca21347403179484c640a8385ea24a863f90c090300c640e8187809a18cbb839128863226a2160c82515078f6170394ca8671911c323aee0a042328a048045607858161d85a72323e06148e451411dc1407a18042c5c2505862322627a2400a2a341fc1ebb4e9e320c45232764107052049c8c979baa84d053498407128a84a209f89a10a0a38ec7405c4c0caa1385d7c139d8587e0a722187e0a0a985042d014744a828a80bd0f347c009f829cdb81e07b2c4a061282a6ad80087a3802620a8163a760183a0a0b89d0ed740c040a2a82208aa1f0105c020a2dc7c0ab63b393719a37390cc2b108680574470cc953443079141f2a859ba0f0b86c1407854cc624ca692de85326af954139850403504722e1b8545520868dae84a9a0ace0057791068dc0dc7e743755b739016531f02d541b06ccc720aba0879a8e4c85f1105254d4f518b))
(br 139
(k 8 15 0x56288087c9a46288022a760ec7c2b1551e027e720422f512b085ec51238032a81404fc052a8b8d9b4030375aa20146cfce40107c5e172b00cda53a3f288e12c0ace2285e3c379526f1701004bc0d457455028aa05790e40115033f02a173f07410d13406dc81aa2822e8baa2761b4ece5240063602b61e8361a8e04c6d44da03d7277230ea6928030701e1743d3c7c16bf816070681e02ba0600894156c0d9042c13c4d74040f808683e0d06c0495440a9455461050064f211f09e2a1b074701c0b0044c05058047c8e075d3b31)
(br 133
(k 9 14 0x2c94b3831212caab581931124e42c15868523a19c04567215aca08621d8525d249c82103316b03b1c819492439310b1c406228731e920e80497248b206de15a28683b8f4b8a2289c886b20662823e018ce031b08a761619c151e0e886b2390341052391b00a5567478532a14515742916cb222a8ae8e40d04341651d0e3900ace1157472061a14434b2398f41491243b0cbb84e24956061a361dca2b22c81815041d8793c3a190b31171244a009c9dc1585da7475908e8f594911e55018088e0195e7f593f4e9586a097801b50541e59a706807849665c06520a9650a2c8781e59038901f090f13c544921aca387901849649e3587c5c3645d643413c06ba122eacd38c832490541f27ac82ea7193100c0487862b2e6610121e1945293b08a17ad81800a940ca474454ba3d84551505ee29710c0c920adbc0bb79f8688610d3d1c4f3b31594107)
(br 135
(k 8 16 0x463b1c8f8320e115ec008020919230048c91b7a1c01451f0303c1c86cac010b031700ca23d0584632260541d80a28c97809890c8fe453b07290ba451f0b81c2d1748a3e2c838c8a21905ea2178cae918e42ea885d1705410d07c262f0382f1d142151d071901d34018bd44324d0bc8e17a883e269784c65748c942e808862e808c80f1b0b01442150651421058420e65c5a020b19031f0b8023b0baa24a0f9ac4d02d753c0f27d38420184918c8980a8fe491c0d8ba9e1e160128b5a4f1145d0f25c0c265901f367709a7190731)
(k 9 16 0x723b3f1e8b60a1d85948ba231c868940b02b84ba62128a40d12ae8320494895340f5cd14ec0b8c816195d03f3629e6ca74d26d7464242343ee632b2620e2a50e017304f3f23174e49a072b144761613c7c3b8f174fe32621189a62070049a6d730463119062b6510c4640574944c231c80d82b78320e0c918ba721a1740e16038b6163e05b380d808848c3f059c959481587d748c94133385d19438f86c052d19c012d0f9320f80ae8585a1f073103072231d9f91c0e3d9ac0e7a0ca2452390d00e4d1906b1307c05748c94bc0c8386cf60b016ba05bf9d8290c83852051b0a2052901e25ec1911e76512901c3312166205c6c1902bd8ba188f84c2ce4012520f12470c80a07e9d1e326221e3c05b903f1e32729a9208c0231004e46403272021c8642a4218acbd8b414292b09432128a8461481aba7206805042080988288a00432524615a08293f0c9c80222564720a0b4e464c40c06848c92386494c402c482a3272923e07846b6491e81e00949342ead989283d94918e4392e988c898720d08c720fca5340d412b08c7232064524d23252f09225096e534a10a8c8275911c244323b7804ad27a9cb23262410797)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000400000000008104000000000000000000000000001, 0x140000000055d5448000000000000000000000000000) :=
(br 140
branch75
branch85)

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, false), (166, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.Board238.result

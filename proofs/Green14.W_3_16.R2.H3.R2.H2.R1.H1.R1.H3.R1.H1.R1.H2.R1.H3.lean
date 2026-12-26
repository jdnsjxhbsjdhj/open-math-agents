import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 125 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at up to five more binary choices. After each pass
the checker retains only the unresolved boards. This adapts the compaction
argument of @bigdegenenergy for the 279-cell case to 238 cells.
Source https://github.com/lefttosolve2/open-math-agents/blob/f52030a916d7656d2509e415742eed565a74b1ee/proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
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
def choices : Nat := 0xe785807f7e7c7b7a79787572706f6e6d69670604e8ece4e60c07ede9840502eaebdd00091403e51bdc010ae10be20ee00d08e3dfd8dedbda1316d7d60f151711121a10d1d0cfd981c91d21181c2dd41fd3cc19d226d51e82cd22c827cac7282fc6cebf2533c520b72976c22c2ebbbeb4cbc324bc36c423733037b5c07dbd3432b6832b3d383e47664b748bb1396593adb25a772ab856c1a78ca64561ab3aae4d3598923fb968998887b38d64b031aaacba6b4ca4a542463b8652588e9759af6c536a9a3c91a29f57409d44485b4e62418a635f43a096a1609b895c509c548f5551a94971a84a9e905e5d94a34f95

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
      let off := Nat.shiftLeft 480 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
        joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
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
    trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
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
private theorem closed0 : ClosedState 0 238 (0x400220c000000000000000000000000000, 0x21c1010000000000000000000000000000) :=
(br 104
(br 93
(br 94
(k 6 10 0x2e5144c0353f614abfa8360579b456d1594899185b0d14a38b6bb062991948fd55c2b918b207e80fc9b291d98b607ea58050d0f8ae53e25c902957b0c2da5b657d1355)
(k 8 11 0x4a5b234dc5b16cbd4fc8ff7121b1bc3416caf93fdf09262bbbee240d4ff6de9e6e3e51a2c51916fb3a13f26fb3994e385329188944c8b6391618e3a8ca41c1166d6c1b1e063081a1b2b1946d449a84b6d1b0dade1a3e748aee61955c7c5186257b6570708415cea56849d4b07f644a8c0fc95b6b789948b98e07057162623c1fa03dc8525a1541fa2dbb7114607291726414ed956137db931065134f0848c17ada426afa06a1723212908ab600ede4e45210d15c1adcd58260d04c0adf44dec8c6d4f211b1f59))
(br 143
(br 83
(k 7 12 0x5842076ae24ab2b969a807fbdaf6de770842e12ed566e4772715c2c6c0b09dbc478594e0b01d85bcbc6f0b564840fa4eb267561a36a542f059a70c028bdbc38b78581f55fa5e8f90a2de38ca88a4376ef3610aad1237885b4a302709c1f20aa3131fc9567d1ddeeb42107fb77ab8901d511407f7428b5615fa3fb20b781143f6772f0bf84bfa03f25eafd951d37)
(br 95
(k 7 10 0x3a5a26de1aa3ade03a26cad2421a428bbabc08ef561ba0fdbb34908ab9f0cd447b1314427d619a351f20df2a255a299e4e69bb6f410e2388dbb9ae1a2aa2636160024513bb1db9e47d569067e297b84bfa15abf410c990fce053ac0a3fb611d95)
(k 8 12 0x13470845c211a6ee824e102daae0caaa272a160680586a3e9a5409e4c6c1957fa1071dd727a79aae5c89eac0bdce78e8f6098ede9368d82659ab94bb956570591fe9087e40380bc2132155868ca2ab784575b1f4cdf2ab7ab9966599826564252046ca815737c36b2b490e68b8de084356406d58bc2d228857f7ae2cf980bbb02f7cde2b98e566f0dacbd80fc9787d232b659561)))
(br 148
(br 83
(k 6 9 0x4f5b160100217b922cd5f41e8083d012d1dc025adc89c6c1565b460336e63b49c5a1a37b846f6d063464e95c26326a9a5b63ca313a3269318b28c16bbc697241ed0137)
(k 7 12 0x3a3b674423634876e4cd14874b48d0d33a620d8844b2908407b4dc1dcd20fd0ef573ee227c77335a5fc6fbb710427f05626aeee052c37ad2db46052ae4f0d26f1e0fd2ae7e3429d7896fa1dc1fa9f2844b25c5fe3f93b89b9a2fb41da3a3081aba58e21fec616d5777234296123c2763c64df26ed262820ac5372668a327fb6b4bb5187713312b296117))
(br 153
(k 8 12 0x19a468420280fc999ffdae7a1d770c4afd1be35a4dc27734745c0b2644e328af1b6a0609c0c56ab85ea85c311049c2cd5dc8ab2fc96a066fd96846a3ec252f030ca5f90ca5f947d84116abfe8c0416c68de1712be04eb20b01059b11a592d0132b1be0fd11a0ff1291afca85868af915f33638ce8de9bd70c42d8dd50de7a37cc67411c7f73a8fd2e48d71d5690e2de00756542c4aa746430e8cbf20973b8634ab6543f2afd1d375b)
(k 7 13 0x82c4c9c87230745a002aae61b01fe9e9787d015f0d0b02d0e0583deecc5dc06ea8597e43beaf6809bca81a144342c09809548d1784c349c4497f4130680d27ea8809bb780f404d437720d20257ea34349c4684dbbee27b61c0c4df31a3dcc5dc3bcaf6809bce80145a8ddab24da1c5a377721)))))
(br 96
(br 148
(br 144
(k 6 8 0x9cca0569f7a0fd4ed81f6f03f60da8e3edf6afe469bf40fbc4842709c3f265130120fc828ac1f5b2f59)
(br 165
(k 8 13 0x10d6eb5b40ac4c7f23255956f22f02befad5556cf35a060fd3c4f79007465e0ef2ab61bb6843373ca785aaaad813899ebc81d6a9816b360fb032ac4357cad586f45b04eaa062183f215d2e8d86b43a81743a3612b8b1ca96cd0af7a6a83ede4610436d07de695e38018cc97951a0cd0c562be3988c2090945c568b86fd07da195a7e2b40cbe8ca4b91f8b61ff2a684da1cfa96ec00d6db45b2c80cf4030ca6a555bd510cb6219285b57f90c03fc1fa72dd83edb66e8c2b420f2d5b8dd826fe00eb4ad41578d01)
(br 130
(k 7 11 0xc5c9af237ddcde6e1942be5a3290436da300df6060fb9da3bd007465e0f4431d9d0251d094f40c098194d556c1b40baaee1d1bd0cdeb42110db4e71789d4f0c9082e4373b6dd86e1905c07da1b6d195c78132b0b75a0995dd85683056da6e2d90c5703ada38b)
(br 137
(k 7 9 0x4cac7c6b86d650ca195d18572c848deb92ca389a1f3f15a7a043f1a3ad8b1643e1879e8cac5c8c20ef8334b0fcafbe2e2b92c57df0302e3f47d8ae3f79087364b4777354471dc0fd928bff6c61df5931)
(br 102
(k 7 11 0x2746e8608f414310efee818a1bbbf803171466282ae1b85c15b692c064adb5dc339d433f047a0a18877c47ce861df0dddd0dc40db1e86eefe2755a2e5aa0ab88b6109b6d377704dddb6916c24b410654e6fb6bba19fd7821df0ee86e20c5ddfc4ea0d5a2e3b92dbe82ae3086eee047d1b2a5ce831df4108fa307e91662ee867edfd)
(k 7 11 0x2bb6a08843692c51b6cd985040c4143f4b8f9d4313c25a7c787c746108f6d30d181fa309a7cd80fed909a2c20a1fcf83f0fd83e1318b7f52ddc2116c1b63f0d0425a063e750c108c8e9461f1b43e6213f33a01062561882c09b63c36864c43f16eebf9))))))
(br 118
(br 144
(k 7 12 0x1b61b61ffa3fc86a47893bbe1f912f6dd417d942fa3fccbbe661ff11c534d02b2910d3fc46f230522b173890c989e3e0bc5b2b5375510ca0ae777c1fa15fa5e07c1407f87e5bc8c0fcaa75d43aad83e8f1587e4523096c2bf60c9d75b52fd80adb45e4cafd3ab290ac85e20c9f21610d845615a985717262794d1f1a0bd320a2a8422f9183ecad5fa6fd)
(br 156
(k 6 9 0x875b03321470da9a1d931f03e7a0fc98086a80ad85b0135126ca05866afd4680cdb993a238e87e01116423ede32b742bf5943e7e197cee5dcdc30837f2d6a68c25b0b13a8b1b0e6fd)
(k 8 12 0x3f948990c1cc4d724e020eae2b9371bf63c03a8e9e3e13c0ff21010045300cdb988f2987c7428a38a20fab93851b53890b79b81f573c4a207ea383e07cac6b2ff628a621958b9081fd81f96d6f28c020600a19394847126ae289590c39bf4cc43ce84393010042b49a0c03361dd94015755730afd05381bbdd01fa51710dab6613f77370ae27d87143bd2a83f421a741fa2ba7ca3ea2b8fc4ddc21ab8fc51deac93948261483f4033b73b1e0adb4a2a6145462652ee6fd99)))
(br 143
(br 144
(k 5 9 0x4d6459a9005d1ed5bdfc13c612b57f8b86f13055104d64cc6f8d)
(br 140
(k 6 9 0x32a351c7e3082eb7ce15cfc9a5b5509fa0d55e2c245b2a98e120779c8dbd1443fa35716c04d62411b1ee204abc483fd83ec3a84d95540ca96afd045b4f43f61e77737)
(k 8 11 0x5905013211fac8a2f56d84c7edf521bc6f1becd1c616d170fca30f726268e37e76500b1628c4b34932b4a46e16e257f7d616db59a291b898309bbb88b29593f570fd260f53d26da084141d24c15ce9e8e52808172108ea60bec8e2e9a3b9b40fdd6b0948214b5295a3b9a23841574b0df2de1be4421be4e32a084f4c27eee6e661ea46046dafe26de0114fdfa91816260a45c27416f0cd07ec7893132395578d)))
(br 98
(br 106
(k 7 12 0x110175b9b3b96a274b7323cdfa00336e6189490e2dc79bf4cc8b0840141fee20fd4f80fd31d76daf6223b8d4009fecc2099b732ad16478ee26a66fd1133a533216e2c26ab9562f12274b66fd15fab33b88c791605e6dcc2bf42eca6fd131350e310523)
(br 76
(k 8 12 0x51571440dfb471e26ca4386f0620bbfe2518cab90e1739c37e9bfd5fa2255fb1eca460bbc451098c86e78e699a0fd2880fdb775c03f4df7deeecf10c91e23dec26a7766fd0b327dd182797fd9a37e83f6ec11376daaa5db9c3f616cdfa7fb0dab66ff0da879a26cb324791e0fd0999a6213615b6a1986ec8f389d4992b734c5bfb0210f346e1ba98613787e713a4ed38e637e83fb24cdfee9cd6d43308357123db4dd3c251888661bd2933)
(k 7 11 0x1cc5230e6998ae1495c8c66de15a642b09af25b898f0b7120864ca44d9415c38478a41faaa1952c5bdf219909b0e652313376530ae1c2b15fa6d5b8fab37e80df24731411b4877518ce89f91733026a8affd5c08a68944d57232ac8e1485f7c4e66de07307ea5d183aaac5d2c4c27ecdf5776ca1966465198ca6f937918658f1945c9b566fd43)))
(br 93
(k 7 12 0x68c81b520458445a2446771c10c8cc44f0d0218592e0c4f51c9fa90664a402fd48e1a30e394c1489178c532ab0b20a3d414ac621a0065eb637530ca5a99a884f56a1817122b5710c2e5312e64dfa522604c941bf45c7568a19081a37eab5d22c8cb120d15776a337e95ce88902857c81806235ae655864194650db4ad6c6f1bc845b4b378f)
(br 153
(br 78
(k 7 10 0x6e47c909bf43705c5dccd1813452ee655fa6fdab39418a19bc0149fa7a18b7f5dcdc570df27177cd022f2d19caafdab37e9981117cab89074235a6fd5b16ce557e50c22cd01102d7379e8740cd1c2bef83f55696138894f9b6d43378d)
(br 83
(br 95
(k 6 10 0x468df9d190ab37e87e55fa96044067bcff6973a0dbbe36a5e1a3a18432315fa6dab01f9ad15fa652b0afd3295c3f55f2374262779cff769fb1326fdeb12ae221b6837ed5f9884ff64fb354d59d4777)
(br 130
(k 7 10 0xc3a73ab15606be2bf4bc65176e62580c76ac9d050174d00766f38d9d05c9a79c6d5afc48ab77d819f5d5abf43207e5ae0b0b86665436d2b0135503f45f4c91c68990fd8ff6018bb0fd8451f60997d764fbe5354130355abad)
(k 7 11 0x166ac218091a59ab0020a00afb7f40ffae4015907d9fecfe35ddc2391a4613b5030caee5d9bf66eaf81cd8dd77009c6d6da81ea803430b5b98d2bd58baa8862a899554fddd91c0591aac11aac68ab652b892ec77eb2d75401a1913562ee62217821591302cca09ac958167a8ccb2625483fe118d5f0d)))
(k 6 9 0x18e0fb03a86088fee24da66836c490eacdfb5a6bb0ccd07f66fd0ca4fdb1968c25e68dfa66873a56098da06b340c840d13ae257cd2ec8d47114316409ac8684fd11c47d743114d79)))
(k 7 11 0x9937e8b21a0089d590d04e966e0694c539937e8020041fb590d1b84611cc9bf41f67fb0590d8b0466fd1133a470d1bc3f384225ce86f80c6a18430049f71aee037445d80cc85aa90e2984e031a138162ce889c3f2510d7f)))))))
(br 92
(br 144
(k 8 12 0x1b370506e5efa27415640e478afd050f3563e66108210847f2fa1a4becc2d1a798de0b5103f9130746e5f2e6610df40bd5fa0a2ac747cccec07d1b42fe2947d1ad23b07470e3560846aaa83ed1c0ac65daaa2ab78eb7f4b9c484042c0bec6aa68d505ed026fa3e420223dd426a6c150fdb3a39cfa09a5aa47ead6445348714b0b07b438c8cddae2861989a0e389b6342128476e216de6eb62d87c79b78e821136907e9413ef45e8f89b6a7453ab5909)
(br 156
(br 102
(k 5 6 0x1da8666284cddd1c03e9ff1b0da3643a7773f)
(br 95
(k 6 10 0x3b9d8deeb026d2aa0edbd15b42372d548a1613572660ed1d3782426999dd0aba2f9866070cf904ed42d6c33348486f27f8c56f00ff4f6293fdd6662f921)
(br 137
(k 6 8 0x8616026f20e0d8fa38bd4d0f8488628fa4869a0cd1c7c10a68024dceb0f683643047e9454d0b3f)
(br 81
(k 7 12 0x3b0147f9a72ac4a997b00e562bc57e9dab9da0f5a27166282f9012afa62114aae6bba4ccfe4c0f4fc140fdde0a4fd17f8a33d9275e47debbb5b6b40cd648449999fa38668dab1f234b61f15cec6d16c3e19abf5645cc6bc809daab80355430322633210b17c81605f88db4a0fb6a8a5703ac822b68597a4a4d19017ca1f333f01)
(k 7 10 0x770191a3fb00ed416c7f6c516c4cfc8d0b501030b17ca298a0afdd537ac802162605a79082363c2d6c00e6c033d0b32cc7036a8f5e45f20904dc70869a036612839f847430a725693f03fca255900209a38f88d7b17c85b250022c8fa6a29f8cb991281f07c03ae9a03453b0b7d55)))))
(br 152
(br 102
(k 5 8 0x275dd5fa2340cd31b50ddd041997a05ed4b17a7928c4ff016d043016d1b0ed4b439d773f)
(k 8 12 0x1f87ee7361f8d8ee4337016595b04d715909036167e1f92c1b01c247eb33e420596425ac848fc59164245aab96b2e5917c85b01559540b16416fa3682ddc6c527e8a1355c26ab94b2e2f90fc9a0fc6c6eafd77411307e161b8141215a011b0b3f7107e7b7741510658bee4d5a38808587b2f5f6b4051b6274612746ae7882c482c97ec15ec046c006f57c01a32905f210e66e296209c4417b096e222f9bebb871430b373b))
(br 136
(k 7 12 0x156021b077ab23d0db4dc20ab837ab9fb916a1216d9f60242f96fb59705f20b02cde840d9566e1bd2a580ee40f8d837cfa95971e348ee17fa182d65d3cae9fd10c47a1cd83e7a0917fb7b69ba08980617602e68f43cd)
(br 148
(k 8 12 0x5239dc83fcd09f3e06e3e9e13df67ee47638e6f2a593a394b63f5921056013f0846c00b994cf8051b149d87f9a4a398dfdb9029d3210fc0fd13ce6422ff9f23c21a38fd3f34299bb3452766600a2c557d1362ec055565cc5207da4dc59047595573005160053df4ed731b148dee44db98ad53458ee8b7d0029aed731b148da6e8214c05011b1b4dca3293b0fc3f97142ed434e8861b3f77cd13)
(k 6 9 0x1648546da47b88823f57e82607696b2faaa548ac28808761f1dcfc3b5953331441ed2f94518f999dab8d82f905f352728768aae5c8449be47d4436a087741515c898e2773b3337))))))
(br 84
(br 148
(br 102
(k 7 10 0x1b8d2349b86fd3482ff25ba94fda868e3b4dc4b76a1a0825e7a7474c712c52794743099dd650948d3a0cf7eb4298361170ca32a5b4809fe1fb6d1b3b4669904d2cdddc6b8cadac23684ff791b173f)
(br 95
(k 7 12 0x26bb417f9988215483cae2ed13c7d2c13ed361fb13504771dc5fe4b719912e8220c18866617682864b0fdde667ced2689a664610dc46921a7869eb4d0d0d31e2d93fb167583f7737f8096927d8d21e66ddd068c68ee9a25cb2bb8ca06eab48f80be67c7299a08bfc4cbb882d3d69a1bf41bf76c3f7d17fa641f65ed13)
(k 8 12 0x6947136e6827502657a30db2e39eedd8b81a9a0476a4a129dae67d1309a7ff0cd332e8b0ac17187b62c2da6c781a3e2612b216494b905332e2ca1942ff331dc20c58e2ee9fd3b74e641becd4df172537f839494dfb16265f46fd4f31c63bada86d173096d049e0b8dfa129aa6b9cf8a32989a351646c05f46fd0ae3c064acedad37e85653161288b6d751a5346aad8241761ed73131db8a098b8ee135ce0c07ec5cee13754cad227a637c5cb55925233f)))
(br 144
(br 93
(k 6 9 0x2c802f8a7efd436b442d1c3a958be4198f86559164dfe2cbdaa8986e05948663e0a44c370fba86e059487dedbf613b5eb24d817c9487db42d553c93014bc520dc163c16d64cc37051f4d)
(br 118
(k 7 12 0x478662ff4d27c0aea13e3c138b0976f3489abf419a78f8d58927ec02eb92fd63696d7fede6db55a534dc530b656057d0dc47f80d482e7507a0207e1f2ffb0b8a6eb6aa21a232f622b7c28ef87fd4537f8da1fb07fda914fe233a2cfb0647523fea427f0bc44d1fc998471fc89a2fb7d719700baa030dfa723bc88e6e15b68cb48b62788e9a6e6fd0b)
(k 7 10 0x1bfb4dc5314f7487371642c93efac513e89809a28e1601fb2a9fc4c053d3d50e3289cd858863684b79830b178f0cc04ea5bca96937026229a43f20ff0dc768ff51df45105fe2513a9144e102ea2267fb1641751eb08a519747330b1f)))
(br 98
(k 7 10 0x987ec6fd024331f20c4d2ceb13fc0cfac8c5513351c41ccff6ca3e9db32f61a8afd37eda89a5ac817cd384cdf06fddf4fecc851330dfa264ff037e8993fc37eefa281322c6513735515cd4549644cdfa962e194a24523d2e0cdf2290e4644a9d44cced4785e9f28ddcc82ecddb4591b7d1da8a23eee64dfa2e514ed5da8998da0fd8b6a73b43eaa7fb12dba3e87ed45721bf5326ff651377)
(k 6 9 0x1066c7117c8098d8f8662d52c4c5f223c1fa19918a616b32cb168f130959038a0a186fd2be437e93ec4c9bf505de3c09b7833891bc4c741316c8266ee3e2584c1bdc63c262b8dfa46662f937))))
(br 80
(k 8 14 0x209bc20cd9850c430c327dad5a44c025a44cc405f2da6f016544d1408e2617c9491e4d80ada1dc858419d4ae6817cd0463681b388be4041c11a0fb7e68ede3888e01fcc47719b0130a1d28f6751187521c8c9b479511dbfac0245f66d23ca9bd141b402fa2601404ed01a38468fe4548fe5a5320fd0eca17b164f5f4f146897690fca65d44c0985f2119d8091d7e541df6b7c0917f811809daf815b691d6dd4018f43550b0d)
(br 76
(br 136
(k 7 14 0xca0308c445f3721723e8e136e6028f0fa0d2838ad9880e23d950247ce90c5f3721ae3fdbb4f502014c4691a5cc4e54010041c9b8f434b114d2279ae2f90f8d84f43189a245139b6d06f13012b4098293c041c4f1f6141370433138ad8463491572263e0691901ae50c8c1874ee44c5f2160f31d794306d4337410da9d430021bf4da6e86820e1a65495571fcd)
(k 8 12 0x188386fd26c6e9422dd866e20ce3cdfa31017f915b6ec2655fb1e6fd1303357e9bf4331f5105e0e1160d32ae228a6fa66766e0968e0da0d286625a386615fa67421169466ae8217c9bdc8308be4aa12c5f26a275946ee5642255d44417589809a0ae45fe39d47accc1b5058417b93be45751015e283f42772ca961947631550c5c415fa76ae37e82aa18e29fd75b686e37e86d86ed06640e26e97720ccec173afb44c199d93617c9180d89fd173fd93fc3eb7f465550fa57db36518be44db56c0edf5546d1b1ce6657370ad0e6fd61453f))
(k 7 12 0x5589b795625898ea08309b44e540c22fb41130308bed05541fa236f69370120fe91c4c0be6aee4d315eac47d5cf86f5ca3eac4d0694002462f95f03e0909b6d1b8ffa91ab80fe8696d551a654b914ad32a8e3e07c29a36d0903fa11e98be44c2c1865495571fcd)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch54 : ClosedState 0 238 (0x100028c000000000000000000000000000, 0x27c7010000000000000000000000000000) :=
(br 140
(br 118
(br 106
(k 7 11 0x29213642f530f4c38e1212ec41a8f62362ee03d891f3504c441a1123e7a6163213903d211f3641f6d03f127d319ea7829a354e380890d486c2827998f813d8a675ed6a6290c299c76327)
(k 8 13 0x214d60d0570a6b01e17b441990e78bf614340cdad04092110e4b216389a43b3c96421b0a1ff7104f93b19c83927c7358996b71bb08a710c74d04116a4ee72420620fd34f6384b710d850614f3071c37d16d4459f39b1024099f58845610f61c2f5339211521a04e38a658e39cc297ec09263a945410124539212a5130b7631c9636b1d16c40958817a984914e48424c494c21c70c64989114bc3615ec442c4cc75494394ce4536b3b))
(br 138
(k 6 10 0x6e2616443bac8530a9f017b3b11340d5644126d0d9d8c2c8b18b215826943622767230aa616617ec1fb23d8a5801d9a09d6411b5d72b62ee58a2614e406e7d7753416b33)
(br 143
(br 106
(k 7 10 0xd4421e92522278a1119106ad96891358d938654b2081a91176105c410b9e8173d1d3087a29a091ec4e431d4c4417124444f0cdac6e2412c853c1aa59c833216b7d1b78a10ba98b8ec6548bca9490d09)
(br 162
(k 6 9 0xd40d1b1ff8487d2fecb43ed8c89161ade113324596d484666ee06820bea7a981a9214d8a3ff036a71e142f248215b4f198217503d3c2ea4e3968259ad88ba3edab75bc5b119165)
(k 7 11 0x770859421c3c82430a122ba06879dea466650b461913b81a6604e459685ec2c4b4910e4b5ec1377a901e4224aa46c03f1ec4bf70a03df41c96a46a42596ba84707ba87291a90e44cbf6246a46b137b651106591358d90a1e184843bc2cfa4465751971d8c06c9e1445049971cd6e2489dc1cc8b28730a220b44f526b0c2ca8591a1bb)))
(k 7 13 0x6994920590d2f63035262c1c81ed493ed662c945953cbc06c2966b4491aea4ad4c27a4a2c1061444312ed8352c78f7a16a441684b298e4493d8e63c8a0c28780d09e440d48d0845ec0dd4e46ec1b9ed4c090d51284bb7100c12a266246c41b8bf41e5aca0a2de0d88868514dc7855d))))
(br 91
(br 137
(br 73
(k 6 9 0x164018ad078b2d059a917c9a22507850d358a1191dc4e8cc29d807dd183b772b0060fb788252375a157f677ad0739)
(k 8 14 0x18bfc96c2326b14663230195b168e0e0e49418c5fe728200f5a633900c2d1cec0703bc58398d84642f6b2b516850d17c8308c859161a6b5d11645a083885a12c51cec0d35985742c8ec8c0bc1b9917c858361431834d6db160fbd70a7460394c46b103614ac073194cbc071c88b076b007855d02f078517c8683ec10a7312c61c94e8c071ad740d17c97d7cd8b25d1376276458be400f0db48b03ec5f632038c676720e60f161a08ebe060391873078b6b95))
(br 125
(k 7 12 0x6b5911d621605e1aca438588739410f12e224bd94140c9942c0b0d631520b11065f41a01d681a058cb183615f2075ab12cc168e0aa61206c2c10a3897470b02d8c18c242d54642c86c10acb995b58857f0565b425682f654287fc5095a15fdc4341c190d6361946e241985879581b3a8b6321639491ac393e888096b1b533b)
(br 145
(k 7 12 0x128bfcea4d84fb937b0d21b0bf4b1130b5d0341c328898cec0d8581b3204564036d84c5381825d4ee16d6116323602fb0b1b06e1963365e02c32122c9ac0c828588809a78123216fa032f60a650078317f9868e03b6848695ad80e2c52c2144c9fe58a595a643b2c575d45d4f0b036ba1a538775d656b37)
(k 7 11 0x26614d66d9acbc0c8583f878c86803868cb5807e1858cad623b849b09d3b8606618c8697ad86b652649b5b0505bc30d4ca480e1d56e641b9700f2d5b12e165092c9d7436b407ad85f200b7117f868d7361ac2d5574bd8457814222e86832a2c370d6cbca526c6593170342f01e08cf84ade3fb17399d0b22eb65616c3a160b6165f86a53787))))
(br 84
(br 118
(br 106
(k 7 9 0x33228f8d8336b44a2ca41b63867a8948da3e1b0a6394c6101adaa6563281f64240c2daca308f8683d5b01f64d41b4340cc2525a29861c733d4cac319a8353d308473530c3fe246117a48220d0476c5e4fd1f39)
(br 82
(k 6 11 0x68ec836da0d84c1d4518d2c8b078032f290f869e89d8733d4c491f3900d34cc633e1067c3123e09a99e83aea5ad4c241ea787c13536537)
(br 74
(k 6 8 0xa70607727fb5a9898121a184ac2b870bc172b5303a8a3e722781c7be0f4c4a1e6781fb390d85)
(br 66
(k 7 11 0x530cc7cd604869ae410cd2d760fa882551c700e45d70cc8b9e4fa0c4a9603ca4252b7b1a227feb8679e418952d44361403e1c0e878faec0f9b98c1d0f514f2ec6cfa853060e87a8e38296d19fbe67c28790a41a590b9e1d7b21403292147ccf01ddfa810b79f121ea21a5a0356cd60f56c12358deb87a3a14562095b4b0b)
(k 8 12 0x1780f331f350e6141d764449c8f9a8c2525a358492d07a3a1e9a998f81c8f866d66aa66e20f1c1a0347c0d0f3904bb211ac4f42c07ed2d5229c183e3aa9d89b86e3085e6e3e05e24fa37d90dcc203292d02ec6018685e588f9a80d0d8fc281af3001c1affc3744298d83f69616358a404713c225ed998f8d5539587c0b6b53370dc071bec8ad0d2c41eb6ad874d46e3e03f62e6799fe66f811f405cd73f7e243c068188b1761292db551)))))
(br 93
(br 143
(br 161
(k 7 11 0x4b1992437b0f484f29f483797f5d2371313f6042593f474f40342e040bf54c1d0de04bf206d5f20384fd0b81e10f4458139130e496545b073b2a78e44c929ff05939e70e54cf42c44cf46e0ffc1e4fd8135)
(br 168
(k 8 12 0x1c65490cade3d0b89e398386a2c81c4f47d8adb5246d7fa6aa045939c921a0ad25d4076b6d0e65fd15207596d18dce722e0392c593d8f4cade24b4b0abec6d1b5aa4a8e870bd8693d246c1d184db522e06ff3308fd893a53c179cf64c319e9943187f2b2319e86918d64f42e7c32918b20ed608d95d71459164119b8b2c67a1b845ece41a4dea4a97b6b1cc56be9ea78630b7553)
(br 189
(k 7 10 0x11459a2431a593f41d25c53d0b507250d4076d07b8c9fa2e0cc2c371d066b2408670ff0b8902c94c100d516d93491b00dda5b47fa814907ade1707612041bb3f57fa3dc98ebc6118149e633d53)
(k 8 12 0x25a886f3d712c8d50972a3581c52146a858b26a366187fc48e613cf43517931cc1e0704414c78a3998d4c9fa0385f9538b1bc0783c282c947301cd67581c3427a4aff46c07da048157d8dabd31f9c6d4957fb0837e6b4341e93f42524abfc738299492df94f0199e85f3b5c985932a28b5324c8940893f4929fbbb0fe1ad7f7527fd2649f631a8f58b351410dc1f14589e80ed6152fa7a9ec753f1))))
(br 145
(k 7 10 0x2f0d7262f3705ed67a5983617c61585117f93456f19eed85615c18590dad1bf880d57d92447252f0700d8b02978175a1bab4278e4f402e2f770407549b97b58110f75326da1a49fe8137016197bc12b0278d8eac6a36a18cd30d51dd088630b59e313)
(k 8 12 0x6283d940f25a7cfe59070350b190645e9e085dd4b03a88684b02bab2b185909f37c97b48986b49a7827ea4d3c5c9d1c4a236e61fccc1e5e0a2896406a7efd40d7183a368e4485e1bd6164bc4997a788c7549130ac2f1d0f650b2d604afa96078bd44b29e014bc341f646b0321ec62646c323e85913736b071241856664140e0bd940e270f0d8b0adb2224c7321827ff044945cc2577a608f46f34b093a0945f046961190fc7)))
(br 143
(br 83
(k 7 11 0x378ca4b026a9376f14c0feac46c178ff4138d8dd4cf42d4401cddbcee29d4c299b9e96207ec963fd1b0b01e8ff42c6c1dd4c774b3d37bbdd0ee6e12c5f6588d8a67a160f4dd22588f42fc4588d81fe859e85f844f3097b883b959ad94441707a1735153161a5a1e896364e0d4f4498a6278ff6b4f44bb11b0b59)
(br 73
(k 7 12 0x2c93f4e11144c03d6868a29f0a2b43467a88da8b592fe85927e88859291d2c65fd2ac8b08117f0ee9161196c544428d24ffb33b81a0fc6328cb52056530b8e6fa141c3c038349f0a37821fed4851103d93332283d599a87aee6e83fb520f5641c62959269e1538a1ff63a7db690a1e0f41c2c9e8076d1feed8a96d456f1339)
(br 68
(k 7 11 0x12c279681dbc0eb88584fd12c6c6d39591bc09fe1647ba0743f6221b9ec3f8f4cccba61243a6e390f42c8da43d9bb3e6b1b0a67a72b226304a4c11948a3a609494e04259c8721a968e81638b4da4dcf41eacb0412475a4dc6f84299a9626ec10d26e361689427a04dc590b0f4e44c39491d2f)
(k 8 14 0x298810ff72cf445448e102fd1d714ffa72a6291303fde1448223b82da44cf48711401f877d47745311a73706eee03dbaa2710bc106e1b97c08fa0517f43489a9cdcf4741eac5658217f4da4fe6246913539b8b2691a867a887ece236ac86c28dd5101f1206c5b884b6d592146e93fcf5a42c6c24b081ba8965dec4771c89ec7c1851846908e0896cb2a8a66a113912c33890ce9c076d8a2693313373d41))))
(br 148
(br 73
(k 7 13 0x10a1680d2d6f052730afe488ee2ff1a87214c29b25be616b79821fb030c5e9a643d37929682529390ad252971c2da829c1047c60694c2eea8807c5e087a1e83fc4fd538cf0d8b2d04bc11e9c73acfdb33ca7e3e1857100d3d034ffea745968e4637089faa745932e3138559)
(k 7 14 0x3287ec1c8065adefe00fd9687fc2dc414818b416149cac8960a6ee4b512ca7fc779506ea6fe1b82a2c591a8fa53259481831f1b64d40bdc53cdc388e464cb25e394c2a085a6c81fb0f0b3f8734b1cd4c13c2c6c6e0786a8ee9b2870050b533d14c29ee858180d2d1ad321716e203d530b1b02f05d90d595b))
(k 7 11 0x87116d245b1c530ac61f42d176509fe0b02e2c2c84f6f37036a2590bd9650233708fd3542ebc34f40d17870ee0d2d03d6ba90f5dcdc730ca8e32ddb88267106ba7373546f75446b178dd0ff4f5aa951b590b53055b)))))
(br 77
(br 161
(k 7 12 0x39050341c2584a458c014c437076b0146e8512c2790b0fbc30300a960fec2eb2e181f38592584616042437644880d050327186060ca58bad61248b0c58072721444376b0b60a1b83c881d1b8381e2701a0a3a2f939871746b21485330d17c92e216be8c8109ebc348102f97f11d7b580685190729)
(br 168
(k 7 11 0x68384c88c2a4403c8825858c1903705970dc1dac02abec0245dce9f5e13a1464376448939261935848450948b0c585d270de9c85110ddac3b2141437650dc1e4418ef502320297b26319adc75e7a17398712232143230a31999d866635d10a1a2f90dc4d3bb083d0e685bc0685270729)
(br 182
(k 8 15 0x2eb181401c9cc3221e13825ac071122bfd8a1963bd99244094642704022ab0a4fb0662ef43cbd03917308be4772602e1fb630122f911c500e58a14ff22e3e83d1263bd04b17da0614251c92c6f551df0a225fb095f42464af1c232f5823799017cd89cb046e1e0dc2f260be295c380757d876330ed940f8a0341c645d1cc38ba6101cbb22c7c6003a5a09b80e4ed61cc3984e2866171c03c286ec922214ece41ee0e83229a038ec5d03c8b088a853729)
(br 189
(k 8 13 0x1841e5c610f00e04e087807f8c831848ce18720da4a32122e578e0c81d2b0ce18488720ffaf215defe250f2f5acf437e45672c1178703442a443c30c89db28c248878341c1e9cc3825d2c25752205e4412c2c7c631c24320349f0cc70dcb6094f0d60f8a7a0241c0706414346f641858c6419c298f1c635d0723bb0b19d8370d17c922429b891253bb08fea31af5474d781fdd7c3eef401c88e42f9209766c0395270729)
(k 7 12 0x4a1e0e0483509851740e4e0be42937a722c2729031642662c2614443413252062f9032561226c5f20884809d900d4d17c9481c281717c83213838e01c4c948be4038be5749c15e2a1c526ed601700e5302829b0a2d942412d83828a583829a18d34ae938de440f00e1232066f4c503423cab18c95e38373b264562f98739)))))
(br 70
(br 161
(br 144
(br 118
(k 6 8 0x83f79f073ee1e096140287b497ec1a7d67cd616a145d1103da60dec1280cb4038551115ba289aeb46b8359)
(k 8 13 0x5b6a1b83bc201476040ddac14e47d03a38f86103ec140e039864426c15147a6e298717b06b07dc8ac90e0dc5cb8285ad8a97b2a4a3d63651fa4fd897a99f2a5ed14850548bf4ffb173fee22d943c13158063d2dc5b64146ca88383997103c2562a4dd8c1cbda48a20e3e12328030fa92a4418b67c2160ed53f52225fb1073e85064d6fa04e0a1f5207a840369657b0a65493ec49b30936c5ff12952b3838517ca612c2f6595441bc895222186122dd9037f5d))
(br 134
(k 7 11 0x165ec8c7c1f00b5b8b204c23e3602616a91f37970505f204cb80a560dc8ed212e6e26163086ed2118f72e17223eca1f42c5989849665904c2c7c176cc2c1bd7917662f95124403048b63e24545742d940dc4c2425488f8830b1b86f22bb52a64894db22bc3d04a9cb9b8b22980fd1f977d03fb0242f92597e47cb300dfd4dcc2447fe4bd98188c377f2907)
(br 104
(k 7 11 0x45b1805cb9363d872982ad861cb0172e1bb6d06044296ea53c1b33cc2825b1907049f15903917ea498eec20c0be80597a906f2ed1074b65f90741b209bc0936721556d86cc16d97944dadd4a78f8351d0060e4e0960f7612c4c2981a4a885832d9c093c9289375d)
(k 7 13 0xfa0e5306e0e16b2817c948cb092e0a45f6ba090fa0e535b04bd984c7d9412bea141c1b8f8a2baa69e298a6125d0a2fa29e8986098dfb859a8a997e4298051d0df08bf2270209ecd3c5b611f9f0b21c308bfc0f1ba78cfa10192e9e8e0e0794c5f20f49f3753090289b89be83c2d12852372303a349054c926e23ab4a90288b666ec72e03a0a492d0f9f1f39))))
(br 168
(br 134
(k 7 10 0x54891a90532828828686536414361c2a5ce4c73651f0255ae32a47d4d3c4381de296a7b73931f0509173246d47c3fecb81f0b7b6523025cdf64bd4d9a295259bd84a989344926c2c51f2961c2cdec2c709bd4a982958e6a1104832448ed5fc13daac84a02a385c419ff44f6a2bcb64af79f07d092b06c6e0a832e06fb20a2b3b07)
(br 144
(br 162
(k 6 9 0x142e17c8cb275b016b613fc0e4a0dc6c9a4892c2f58120b1381f7184c2fb90ad334c0b01e4b0befe209d2c4ff09c3f6d37b10be306a95d)
(br 186
(k 6 8 0x4889c3c8b124147c2f907c922b0229242c69943d54738f9242c9fd2e1217c95a283e4927cfe56245a48d110f5d)
(k 8 13 0x650f2c8177dc3e340efe18c0a3f2e2a444fe428d23fb0167a851b0ac1f2a428d24a13d62c95234ebb665d54308483909ef0fe970947e8548faca7ec2f94525c077f25d54235532e3e17ca2b3ec9f610acf983349640160c1c0ea7c6bf831c4acc7e5c65549a4b20380f0607d3c1f1afe127663f2f4fd00f25a9054d2c590eca1ed25901f1afe18c7e5cffb6a044bf67f0e195238f85f265adda8739e8f9242dac95a281e8d54892a98302b17ca160c42f8aa444bf62147d64052396c71b184cb91a077ff79f)))
(br 104
(k 7 11 0xc606c6f2e0f5b0524fb16d440dadda8a95118564273087f3d37974107144125a5949f23dbf856052f58e5c4ba9b64171856d953c05a881b1fc88af6c61c94596240b32d6c8218c92f631cba2cf8f829072ec0fea88580e65375d)
(br 159
(k 6 9 0x1f641b8fb08a604f184bdb224fa8a3e72078ac2895a9814d14a2132e5683f18ca6125cc22d8daff428829964c970ddf41b73531f0b)
(k 8 12 0x29430cb8ac6b91d2a765d2901e473b07574b62984f184e470228e962c4ee764a106764b6a5d06e26d8c265c5324812c6768b3e1633cac15be83f8c319d81ca40594832d89d85f30e162c60f1d88856209d9262b0dd8d16cc0f414a51eb1d88942c7e2400cd28e4ff0693708a3a58058f9865fc81f2772a08849284ff0dc229636c163e088480e8d3b25b509707f49e6c0f3503d473b93fc3b4b374107c920539523248f9b856521482fed688fd209863d95371f63459f39)))))
(br 175
(k 8 11 0x18e11c380586adb1c3c0c838340d870ba5684858321b9163e306b17c8ec926387b28513fae9ce7311a7fb190f0d13c249a87636fa1fe44d66e638a2161e14464341f64489fc371225a0b035107064379163b1948a5890696c6e05a2e9a0b9c822894dd2e386b03d3d947d078381205f222fa0fc70643764a703a17e153816bfd1b06f140719e301717d94e2fd4d205eea737292b)
(br 155
(k 7 12 0xbe47d27de70a1e0682f9650cabfb7898f0a1e0695263c28783e17c9121eca220781a2f905a1eca17f64a2d48d4d0bd8e6254882f9231145a91650382987c5327c8ffc1c35fc07c2f9b302cb522462458c30969483ac8b31f02c448fd9b183e17ca988306c285f207f83f678e02491054124576a54401c64259f06e8b667203b58c60fc73b)
(br 158
(k 7 14 0x194fa32c281691017cc58c86804be6731b3e0b4888ba902f98b738c86d08ca0b5953f61c834cb0a4587c22d7f2321a658d117b04e8f90884f47c9e6226ebcce2165a11a8f905f98c747cb8844942340e834203b8c8dd842e397a2301bee5a0e3fb1e207fb1f3a8807c94e485c78d3b)
(k 7 12 0x530c9222467d8ad75e361d9b81a04d0dad1fd85a9652a20831ff81c2f937537187d2c9441f64449b984652ff80fca1fd9402c4a8d980e1a3e9e0a2320ebd215524295a91171d9742f95129166a212d44519f39166a38e28868fb192205a4473c7d905a2e3b29014ca3f83b580be5647615b4217cac8d677668a284765ff251129f392d142c22ccf86173c78d1f23))))))
(br 63
(br 161
(br 99
(k 7 11 0xb9725c1d190a5ad041c8103763130dc154c24630138bf4dcac4c0f0999f130e2f91fcd63183e7c1a1a4dd222c5140ea2c8b3e437588c33769eb07816413b9a49c4c05a290404a9a95a4229a4dc765c3d0f46b5e1ef38742753251f)
(br 104
(k 7 10 0x5d30440cbd98f916074b48b6c85ae807fab6058d97e4bfa0442d621d811f65013c58186c3aba1b80b2be50237c23e05805c5819e822c7fa9616364386e9ff1d5b0506c058d8e8058d828ca2dd097e4bfa104216cc7e5c6e0421437640c0d93a5c0b251907)
(br 94
(br 169
(k 5 6 0x36409c10360e588161d162c46c02c5be926830d535b)
(k 8 15 0x370be4126195f0eb60cf923ac54d6c1f73962a6361d1b25b3655fe3fd0279e255f2014dc35c5ad8251b2c46e4e1b869ba470274513376b1b6f554b06c46eea3e1588705971ee3a013ee5fb0da98f8a604b62a28315b18561bc382cf8198f9b20b5e1ba9b583ed9599945b8b0b61d3d5284a360a1bc22d802c3ad916aff1fe802adc3d790f4b125fd06e090dc133f620f514743b8be477138f8899b2c4dd746e045b00d17c9e9620f5b8b1168917c9482d310b60a1a07d903))
(k 7 12 0x1b250c481242836123206ab78609c4a1237c2af9009350ead80e4e252943709692fe842938dc0803df7a18509528d85a355b294c3033ba5b57c8a6192fe84b488809027bcc3164b44eb7160d2ba4e195740e5a4086607c309d90300b60fb034703765649c1b12836356922db20600c35475911090d25fd07e06940889c04a5b497f44181376b))))
(br 175
(k 8 13 0x1e039ac6f14320484401d7fa3722c61ea245ea6c6c315e81a3a7a0693016376bc50d60e1af169c3287f07e2838df0864af641aebc377a730d60e63c10340fe40d260d61fc819881f1417662c370b46e1a09c1e443b26499191598a2b5799836196317c81903070b290053b0a45f2562657476ea0a664645b0a4de4414853c214c495b58718eae83a2f908bc3195b0d0dc2f9039cc380d079c822894dd28a409d9c7)
(br 99
(k 7 10 0x1ad4dc60a00d815fc8c80b0e291c6127d068a469355dcdd4cac2c43ca7820dd4cac3b2963007b19ef3808e7d8d5ff7a02c997a2248c34a29d76366c65208c5fa04f3ebf906e099f17e958c60f4abc26e0aa60dd4c233197f5ba128b33e5510a4b6a284f463773aa0ed8759f0d267d93ed5425b50cb1232baf58586b0a67c8c052b0593d9f6345c51f)
(br 104
(k 6 12 0x1b0fac8dd0a0ae1c3e160d28127062c0d8a147c2c6c3a349bb1859358d83c0f918283ec6ca2d48203f72e964e1946c8e250b07)
(br 134
(k 7 11 0x2f9034471423eda36b24e50942255d0d42236856228a00c342987d1c6c9d64240d2daa6561cc1ba74708ad2da3f4a1384ff3b92d041dcbfa9607a3eeedad26e0dc141b2a470acc240af656a6159480abd6080e5316398a4530ea941b6d07d856330ad4c3fe0744e8e538bec298db6c98237308cac2298b025f920784c58905371f0b)
(k 8 11 0x1f095bf23f90ec8906c94ac27f92c7ddc272587a4b6a3b8972b27f83e0718e5d2d74374c8c617c86ea65607fe7617c948371fe86e4e0882469376d1f450371f0507c36af630a23e01fb3e17b3195a9ba81229adb04030253fc8be4ba3652320f8950a14c24d914938184a01dba595103f1b2e4e5283a6ed2960f8a91f6906ad26e166a41e0fb190a2cd995848890e3706311994be0875024b2510be5ed4cac8b2900b26291f0b0d))))))
(br 56
(br 168
(br 134
(k 7 10 0xb3095921c5f2025642717ca98167642434b30264d5aa6104d366598b326ad3d297643d23a848a41771f3330469a501adaa2b484b28090121ff5681bb3424a2d684a1972c93829764e63629a14107)
(k 8 13 0x97634580778aee2f825205e120ccb81f64072cc4128bb8baca3ec29e0c656a63e83f8c216c4eca47d3183d3c1676266522c45f30e1ec4b3d2fd8457b2c4f6cc3328841613b771f8939076b2063a14d032fdf97c5674362770a0e91c630923f66765d6509c309da84b2820f22012b2220380fda865e34b24e05f2a2970880e17cd0928393fa28337f470be4352a83a8a366bc15bfa5d15ecf75109690d))
(k 8 11 0x32d9c88d21a13b5801a98b3970527071649e348d266d618e443c47fcbf60a40d645302d083a08034f07ce401ec86634ac8f83a650f3644e389283869120e69666651f1941159050941dac24129dc774292e0d4b2fd83f6245fe841c03069ac3640cb64595746b948ca0394c0d3c448794c3e72052065a0443c941b8e51c8ad21a06c1123b483e8301f649694536c848524ed62f9))
(br 118
(k 8 12 0x14968180a60c6e1444342bc03bb80c5fa3252068fb081e9bbb8375303a0809bfdaa841b59276b074209dcdd4c0d1dcc2b157d8b1cf0ea48f9c84703036962d7700d470303ec213ec91d16840d9983c4b19358d11b0d1ac6b132d75fd3ff8d63fb1852eec2d2285a45f11176c3fee21630ae238818962d375c5dd444720d66470c5dfacdb1c67c6296366a5144183d77b3eb2651429cc9066297761066296450ff85513fc34830c8361a2abaa58830d457b110b)
(br 93
(k 6 9 0xe4d49a18cf47414cf44b429a9c985041b939acc20b1b03eb2850743fb12cd4534d0b1100ac22291c0ea620c143d89d6f180e0d0270d851ac110d05ef10acad10b2ca05479bd903)
(k 8 13 0x7a028e86c2c8749c050b014b40c37319966780b967362196163fd0e427ee58292c7413c88d8f92e07f336b284e5dcb206c45b391851f12e42b3f6bca1db10b22611905a069e2585342d60e8245836ca45836ca5f922c459942c654b00e9fb228ca17360fb11cd94591697ae328060f375e12cee6e3bd2835e5b0861cb1d2c46c2c7df44d0ca16361e81a981a0f53406588446c2e14e3528161f610182217d82be40c2f8cc2429b8d86e0a6d6870b1103097ec2c44d9030d3d055d))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch121 : ClosedState 0 238 (0x100060c000000000000000000000000000, 0x27c7090000000000000000000000000000) :=
(br 139
(br 140
(br 98
(k 6 9 0x6213ddcdb9877616309c51b089dde64432691c421a0ac4e9a2058430eb89cd69ade068d615711cc1e462e1089e29617745)
(k 8 12 0x4d0ea2c284b06d88de0ab692e142e884258204983214503c347354a5c2b8bd8834ca086314c181f324e60b8dd8d322bd809411eec7042288af7620377c0d17213904f036d0790c06878e88a0786872f51173ddfa1247fe6f830752dec1d163e3be651829e0553db499398781896de5fb8511013ba9885639ba84e6366962789c733cc226223e6a7ac4909dd461314b83044c610b475253320d59))
(br 98
(br 144
(k 8 12 0x853101931511f53ca4193a885933acf94425319924c9324c180ba383edd4150170b820c8176507da39890a470948faa3490bd20c464bfa0542755bfe11d0b06160f859c18cc98a605424934de149459f20dc2348a65fd05755bfe2387cea8f90a661830b5106145128072887ec845c8649a0c2c0a8f833270bb6564f92706029261f6ff122c8bd76a87e42b054c20a2690cf1418bbc87b1ed7febfb03863e316304c17107efc42ff9aebfb03fa7287efc5ece50c7bc4dc183851921c1d63f2e22d397c79c395c4bf65183650f)
(br 152
(k 7 10 0xc30217045599d2ff861599f05c36a18a9a8dfd0882c05d50222e3085dd81632c255fc85c2d548511190f0617712808a33a02c643c313f944428c87f38a24287d1948db75032db3e1c445f1cb1283d01770b019bb07888290f064042d7c832b63)
(br 96
(k 6 9 0xde1c8b802c51e85c9d03f5e7a172feb18561fd3cc26208603e217f42ff9f51021d71721879481502a3fb04cea1894233069cda9a1e82e72092135)
(br 80
(k 7 13 0x3c04ea9485822863d8a321dec3c05f5845d1aec3fcd47c43f6319aa86e2032cb0bc105d0ddc0b9bc490643f573c18d441fe221e99dc9c18a18a97fc01054f1043f17b150102c1901870f09cd515311f41e0fca03e1c03b598c218a85c3e6ccf0a9a82b1511feea05f3cc1150f1183)
(k 8 10 0x190776b813188e210f9b086ee009ccc60f213502a8634908467518bb8887705c866c6902484d4850c5dc0487908886b1514984d214886aaee1fc7c460fa88c2ca4367a613c56fa04ee7b66b1fc1359625ac26aa86b4d351847feb36888f97fc1ad85bcc60084d936b35056da36b04163ff3a546495d8c88c1918d20bb08f1877128d26499cc7c8c6530415e14902c2e109a86a8c995a4464c349084e870bbb830f45)))))
(br 91
(br 137
(br 175
(k 6 12 0x9e66c33f416f22e0bec7917003021705957f9ffc018157cb0c852b9b07d86320e6c639d5113612bce18508fe66c9c3ebc12e18444212a740c242508838929881817212d006628d5915)
(k 8 13 0x518ff200a145401090064c24c3c641504a7f480f010041dcc03c657415932b344158bfc7f257f9934019edb42d1715f463151b504a1e07959ac2a12a14ef1596bfd08024c81fdcef097a40f2bc301f0a2ae201e4a2a2218bd55e26938099d2d0569a42b3e2289648d127d273264ac5fe3f904a56064ac35ec15abe6c2e3984a6863af1c41ddf6c065b5449e27c98930a89d4d091926c129fd21a4a2ba058161201310b30a01932b0c407c500f1a02e60fb))
(br 149
(k 7 11 0x2741412952541204ce839f5c1a6413acc6cd811090eeaa389b445e48d028267466042bc3e6c63094252a8782b6d630919c30943a83cff2164d60357f828731fe1f646c08fe4735e4081e7f915f601abfc14c369873278d12d7f8863990824e778d1283ee6d843146894213689b470961446248d096145afa045320c936064b0a2d0f15)
(k 8 12 0x34220f03c1c87cd816232605c1161234c303916c64a0e593c37b28868c87832164643424c4f4e5d190f17d8e65e406cc81a556349c49509a612bdb884a230a508c2e25a1e2a73986da1c4d21a4aa6c3c0d38816222f264185c18ce45e77147518811179301f606e1842888bec2441176d0222e0241f6ea1d83b07d83f4ee633a320844a22058160fb24ce6c5db9b610620c74e0c4a222160c5a1e17f5aadb0d152b)))
(br 84
(br 182
(k 7 14 0x16601f8505f887ec4b3ad882ed3b318cbb292eda61f063a869a6519d60c0b0db55109403a3265930f02981948068c3ea30a02ff510e8692c2dc412857662e1d05615173920c8a0d03a1e4b0a220a534288fe981cc25d5b43a84b8a581f234559)
(br 175
(k 7 10 0x45594d01e9a1d0b8ea13712529ab2120e8d9a3171c4224a051a759294d85034078a8b9c9461d4bfaa304497f45dd6d5444ea6ac829a30d43d030133c14e7818563a5fd712d03c0fbb0b48900e9e0c4b71056298337ca88553d690b)
(br 189
(k 7 12 0x1f51029036d26ac84d8532917a30307c1e0443c5c4a3a418cf0f09545c429228521ab29b0a228521a030f4742c0f869b20a8f47cd4d928ca40c14c19aeb20b8dacfd7714d2d0522cb544f08c9f69f2fef2a6825510b03c510589406ec14db42a56d902a6a029212394163ff83fc0564616bf878b8a9360d77c2b17154939)
(k 7 10 0x7ca4b40fd8343c0a40ca746148b6ee0c1185b462e06a2a5a3e017060596d185a3ea36a5480ff17fc1fb0187807ecb43eec0068c3f0a0b00229a31020901bb0747cb545c42505ce44503c96144429309c42915a6912148349fa151f59))))
(br 77
(br 175
(k 7 10 0x25829038d09903294d12c00e3515642403fb0325090962e03b1c1029814d03a1fb097841a84e0a5817c1048744426b881909c10749b464c83c4e62070a0990d2fe83f630424d52c4da70942ec51dec60d190a907bdb8862735928d44a40cb4190763435c10031ac10b9ffc00c6b040c8e8bd081981a7067f89979c81190f1539)
(k 8 12 0xc544517b100315132822f824c85c4a3a53852069b0a00fa1171d3902e82b10960acff28a0ca242a23830a1d382064a121cc731a019284c94aca6938257104be64b004565fd63093710f15868711704ae6065260894151d073c14b055b424d4b426b184a1331a8ab212025aa81928480ad8d2c5c07638213b042e720e8e293250110f1da30062a17074959fe464190309c103302066069c29034d85db))
(br 70
(k 7 11 0x1299eba060f23da7294d0f207852b31a07ae818529a4e539b23a094d67acf032d3bc259b03f3c06c1a582efdc3d7444241d07f230102ad21f1a722c9440f40cc2021f630784e2584494b20188a0d08d88da4b0892ae84806094ba076207974241480d1f3d6d01a3e29a74d852c46147e81f1a1739db)
(k 7 12 0x41025293d2d2645a0a564f31a3c928f2ba4e2bca67a2884e28969624a7a520525a253dd90a41e0d0534e899930d1408e192bc85819b2151d0c40198c9e342e0067a0207ec806f216721142c151d023ded1690f29626c042e1d0b2536401150309)))))))
(br 149
(br 145
(br 67
(br 99
(k 7 10 0x451b484369a62d6fb11dda40163fda3d507cf484dc0fc5fb060165f0605fb833d85a344c14349b806f2be1a0093ffabec348f8fc1fe0842d82266e00a0ff5527825e434d18d20fd783fc22fd6d63)
(br 171
(k 6 11 0xc1528a8a26b1b0fc16c105b36c10308359b59f82c6c410a837bb4ae60d821851682c0ca421085040f8da8b186fa73494e2d5b2087e771ac2a058ff7541f8ff43f77a72137)
(br 163
(k 7 11 0xdfb1e96835c0cd8f42c2585f6210b041b99bedacfd6c1503ff0b46b988d17e83fc8ffe7cbe096928d65830d0164fd3cb18486fb10fc969404aa3630aa503ed67e04226b61636044a296378a87ff1f9bd6cd24a9bd043fd8ebbe0b5bdc44b0b2137)
(br 195
(k 7 12 0x134906b1b7b00d4a1a5e0167a058d8174ae63e04cbc4184948512f16c2fd830d01c1ffb583f1304c242fd83734f30417e084f02b82e7061d97bfffbc06979cc7fe0586c12f2027e2650d02c27fcbf203a3f42582e6b6be579bfe27e89917eb681207f8c11317ea086e92c2c6c6d035163)
(k 7 10 0x3781f9986517ebfb98f83d6f0d8346537b9a79e239b2af807730343f01736092fc82fbc1735f07d8097317851c506dcc7c04c1809c5516315f207d812025ffe5f90c6a20fbe1498361440e6b07db7ec1797e4eff1fc3fbb07de1d7a782116c129706307c41c0b6b5f79)))))
(br 79
(br 163
(k 7 13 0xf63607fe832fd9ec3401c2c1fe1ea6c95cc138271fc81cff20fb3be6c2366c2de405b98161ab604ef2ba1cc9e374c4c2dae80f1a18c951bb61744ca51b01dcc6b0d5f6f102326f0f2f63605a6cf2c61e816692fd964a14082dec34bc16b889406abe44e390b21)
(k 8 13 0x1602405a78270597e57e6cffe3d7307b5f108586816016aa4da78599b5f4ff80b553d730b4dd1e84b86210b0d07c80842eb40b609322f5b5f0d02c02656b4fffc1633901f6016e7375e04f87c21cc9c17365b017375e9e034c35b034375e0f9027810f64f2a360ff32a5bc307dd690209f5c1741f64f2a362542c2927c30958d285749c1736bef21bcbc36558b7aa0b5dc16164841e6dcc4f0277705cd83ec4cb68bf58c4ff8c307dcd8540b7906d5927d729a3))
(br 97
(k 6 11 0x7c27fa875c37a701a7a1b1bc9fa0ba3fd428d9b86e104f407059b9fe40be7c7f23f2a088fc039bcaeb94e53b78d32a3fb0504a1a630d26f2a1b5a46e34a0c369cac45348343d6339)
(br 61
(br 140
(k 5 9 0xaf046a1a31ca663f661fa48518da4ac839210dc286d3c8d821e55b77)
(k 8 11 0xd84eb7422d86c1c5b09cdddc254ac244b28f5cda6e02cdce438eb87f7b0bff460ab6029460e0ddc5dcb516c96e217b603fda30dc7c1c710b66e391f77f1210d26e0e5a42425095a4349bbb81b1163fef600b1a4aea3483bf711770b95025111c8483493c68791b2dae9bb78811466e39d16d058164a4226158e41cbb9a4dc3dc2c941b514ac37056909031f0b68f86b37254213d214dfbc14f2361680a361684ff128d845ec18a3ec03fd1f63e12d181609aa82b98f7250d5b3f))
(k 7 12 0x4336c307f5f27bb842255a47f6085dce414f405929a46f05884727a1205256d2069c8822137a70c6a137ec7c1b5649c6fae1f8ee6e1b82fbc146c3494802762ba2fbaca958ee07c8408bb826d23fb3d0df6205908276f2084eee3fba705370164236b48174ddbcd3ae348fecf42427e829dc23e3fd6f34a14dc588970a6fae258114b85085bc0f8dc1f3f2177791b81)))))
(br 151
(br 79
(br 175
(k 7 11 0x1c8a439c310e045292a179605b2a16727a0a50e5ecff21cd7bfffbc295cd0c07f9fe429a307d8165d46c4cd8893514b2b961e9ce08c302d3fe2fd017877a0670c1ecff2c107d8deb87f904eba36299b79)
(k 8 15 0xd16bab044113ae87f909d744c84d868c7309c4c61438d0727f927d76be84390842425a50c181c50b4125236d2a3ec791294a2d750372a09c1af350436137d80f902927308993686dffe9042da169a8e4f443284b227961b68ceac1ab09c30b69e51f63044c16a596596bdcc30a1a8c308bf746da28c4c5bb8ba418a3e19f28b980f6dc68a2e16dd1c583b92a886913c101bad3b8d07f83916458ee270efee4a13a289ca84e4206c4ec36d051e59486c1fe739b1ddae4de1996952761430b))
(br 97
(k 7 11 0x1a8dd88e26f2504c5ed2588f4125bec4d2da726590c0f07cbb3e0fd7d0845b1129a8132b1077756922e86a1b9b1e86b82be221a81c9ea286c2f69951143619786270fd997ee4a7e161284b36278883e0450d97035e10c959665c093c0fe1b4a4808c09a45f2a1978627453f0b0c39b41658cb43250761)
(br 91
(k 8 15 0x6d17e189b4937fac1a3cc68930a438e5dc4a2203fccdd1948412d3a9122f49810dab236420c8ee87197364e2f0cc0865b5c1c2fc08137712b2fddaf0e28f2c9e6c12524a8776d1900fecabb92a9bcb29c309412191dc4a04e1b5c1c77271b0b1c5966d01c16058cbdb9946bb8cb37088bf75c5d04f46890fcbf6ee32e042c51ed8388909c8d763f901ce44597e1d7cd83fd408e2a1e92bcee6883ce9026dbbcdbad07cb05016a089e06bc690ee341c2d1394211250b9561)
(br 67
(k 7 13 0x426e1fa242460c480e3e720487c3fd02f54c18918312558f9c8122487c84210b81c5021016692fda5c182107ca8824c090839b889bb304f586490b28a1b93b760fd90c08480f97ec665faf0dd24e4bc4f078662551908f2109b8421216521c6141209fd83f6e2960f47d66141f1b564fc844af784a3bee84296a2108da253f070b1b)
(br 61
(k 7 9 0x1c84a480fa88fc841c21508369236c841dbc0db0243c2286244a260c8440db6909fb486e391ae6e3921771a44a1b077eb22b4986c1049280e01665060ff045cb27331b3f01cd79e8a4dc0f625b445d71c8487e34a58053d271b210b)
(k 7 11 0xac72084e4f4250e4f4240594b0c721f8c3149fb4e0e5879090884a433a384523040ff3f19d7017de0a128065b56484fc4e33fc420f9b4fc2f2c6c5782be128c1fe0e15a4b491a05bb71a2fdd082d6d1287d1a0e0affbda32f4ac77b69ca4b78cb17ca8fc2ccb3c93a1c9c4b2423ac4c752d4c9f83fc4fab00e5a0bf60ce1384e19feabfc4b288dfb7d611132b7761))))))
(br 157
(br 91
(br 89
(k 6 11 0x21a705b3e216f186de10d382db6b0dbc2da72fe8a7e113f0e6c3438a0875e12d17675412103fd6f32bb9b8cb3a69c59711dc4ade3fd07fd212e5d08d8722cb7ce2422511)
(k 8 13 0x52b5c5fa09c21058ff46c139069e94141b99fe2fd0234a1eeb5d2126260f98b1b096d0562201d3faeff0d4529588916364f903ff03ffa7e12b30c44c181e9cbc1993a0c8b5917c0f91968c1c6c08a3f6eff2c4223927cd29fe403c086e2cc9837d72f1b056220368e8527cd3d2828051b1cb0ebe6c22e9cbc331795e320683f8b3bfc57260de8cbe9f0cc30b24210842be13de539b8250ff8ff616a0f99f138b1b5b2341e0d01f265d197cd41b19964510d55908758fee0c1a8d1087eee1974c155ed3fa1b0a429962ba5251115))
(br 67
(k 8 11 0xdc0f9b8a816361b86f4a112c46e720d8fe2a42be266c44a0dc72117f12b784a0dbf9089839c35284add04a162107116dab236114e4a30688a7f708f908a9f9121137706821f81b21092c695641b82484542139ab17d122c82841830b6be049b8a84509591130405fabe8bb1a5104b66f4e01e042c5f0bec05a7fe6c03cd854dc5b6c8599b01cde042a0de042b5e120a9646c840cc553f21444fd1f9310712be37392f)
(br 61
(k 7 12 0xb62a0da17d20f9b8d8053f8ac1c1648416364f9464c4c91bf8f89f07bd82ce7cdf2392b830d29421092d9de2141cdc03ecf48df09f836271a4dc1a75c7f0511090123db6694942c8ad0622fede0851b6d7f12908fa109b81eca00f0613e5ecac34fc4c211122ab65681f28907eb615a31bab)
(k 7 12 0x1b958b16f22b68259b0224a308974c4cb107f64a6cc08399b0ef3fcafa4c15bcbcb1ab03fb385b494fe9c253087ebe1a44a61d30224a7e26abcb0140dfbc140f9784e7fb34e0da4ff226052cd9191b5644413ec84e453f0b1b))))
(br 163
(br 97
(br 98
(k 5 7 0x30e58830b6914e1171058d836508d4441fdb2c6b4e20f2dde7b87f6359b04e1fb3d0b25)
(br 91
(k 6 8 0xd4949e220aa4f47810304f1a08b8835110192cd8b108ee2834e082e30a226e2e85d09ebe560411a104a1a370761)
(k 8 14 0x8808bff89ee849420a8845740d8c2349ea285811614cae8761cc7ff32358ed326e3883b030d85cdafca84e3f9ad740d838d4946cae8035daf022ba25a1094d41bae8363d2507db06eba1d8234203067e93fcf47f6089a92afb78fe02af6317fc8ec1f21b3d342129a942129ab787ab305816721b9acac99760d8ef3fca8e9d12250e481031a8a81fc8683c8707d90e3ff21e24f411349bbfe451d38947a0bf4dceca31882fd44b782fd81d95f2f)))
(br 67
(br 113
(k 6 9 0x349b818af97e98122d29c226e2c47ce5bc5db889403e5963d390bf91fedbcdc7c843b9643887ee14445db88948447e9129f93943071431103e6e388946c841f393f)
(k 8 12 0x728e05b5ea81605848220b2c4e43f6084dc216a9ca383f1b807fa2484e47dac310581d780e470180f4fc16d7ab26096146b3f0581f8fa34ff61f92851330b6fd81212c28198fb59f86bd50185a3eebc6c931acdc5daf8bec253d0dc51b5a1d7c1ba7fd4e0580c6b373d57f8ff4048e43907c8129d17ec98899b0967405bfe69d7c6b1ace4dc1fe57c7ff1b02c6b37438067ff07cbf916cff212af8359fe4e64c47359bcbe4f6bc188486b0bf4cc626e3f8c41f202fdbb7117f25397e4870de9c867f90b5f812f))
(br 91
(br 81
(k 7 10 0x4564ee1e53fa6126cf2064f1a04564a7089f80d59211e5dcb50ee224fd4ec2b882285355e4945b15ebef21384e411fea14dc77a381841791432ad127615d00c832375c1dc693866d67fb20c77d7094eed61572cee85508cb9b0327130b)
(k 7 13 0x5380224fd1ed5655cf554eb603ce8034ff2f6562089e76042566d3a29c059fe40e6c279d5f27419a089e9cde04bc1bebc7ff10a23039611a72599b40818e20adc48daf8100f94fcb2c57424683ea8a86f2d108945d4084b42235cc1cbfa378844a578ad261e1dcffe1fe8952d1dc2e05ce6c05928d7a702b4fcd39cbb88807411688437dc72c41a7773761))
(k 7 11 0x590856c34b472128ff613154842c6e89e7464210c4275d05d78f2323646873e19d06c2eb98484a450b136111ade12908a83fd0c6041b0780b7b188683e42700e163fd1ec41bda7cff20f4942a0f90b67a2fdaf01bca0abd86bef09de4ff20a83e42fd815f2f))))
(br 169
(br 91
(k 8 12 0xbc9f965d78290b2b0f61a0a82b5e52be39814d0b0826ef666b986b6160340f94fc95edb1dc160fbcbad02c0221ff0b0fdb0164a1756d840f79138b0060b1b02ca40f130ccc516c7fa129e6543c3fe2d872133abf1a3b8d72dbbd180370c5fbae0930e553a1df0d6c31468aafb2803e43e2c0ff87606215f1b7166daf83f8b16d7f942c2daf82fd3145e121b5a654ff203ec0d691df2ae80f8b1cc7f0f5f8d02fdd70e636b603cacb37315a307)
(k 8 12 0x2b57a841b071de6135d98360e2e895bd2a266c9785630b28d9e551839f811cb025efe91b32c54690da540d9f8851b95cbc15f1460e19946e62c916e2420cd3f27345ceed8c109e25cc3046ccc13c0b983e5462894a0b8d8b131022a834229f97483e5165e1b6f61a6c9485a0685bbe6216a95c40da581a0fc35d1a45e9d162372a81c16505b2716825bc3be1a0674285e49c292d30c2e5634d93c81ff731fc3c5b2c869b2a329075f03))
(br 175
(br 97
(k 7 10 0x591ee7c38818e6ed0e166ec1b9a8ac0dd7ece28e5ac2243fe5e4491362397b0d1a40d9a69c1ae046c446b1e81b8808bfd89a704695d65006863eec86995094fc3f27c858462b6ce0821b887fc7603c0c2d06c9f26c9fe69dfd741a86fae1b978bf41fc0c031b07dcd80f0315a307)
(br 79
(k 8 11 0x3d8711bbb03ff379a81636d61ecb25e1a0af7ffc1bc97637c98363120e66f9832cec9485e150bcc11502a8fd57f8ff4218ac08079c9c5d42d312e8091b358e417d88ae0d7b282fe53940b6087fda4760a816c12937d87662879432f5d013b383020ec2c16bfe08710ff81efe3b5daf070862a26cbf2c10e4540783ec0ff01e4e2c83fc091be60ca4449c8aabfcffe0732a1bc52f4a4139c8a8ff43c887360fb04809410b412b22ec3c9f14431ce542d138bf3363c8bf4a44315818d)
(k 8 13 0xf1740ff4ebb5fe2de590e461d78e42208eff884e391dc4a23761a45b2d0a49e9c0dd7882718111598d186153fc81c8e217278604948422a7ff0d42dd3c3ec36290e454df607f2879b043362a05d3ffbbfc49bbfd6e9c9b2d8593a73865388416375e1379616388d7710b2105fa21e6ebe9e04cca70a9861502dd397e18555fe7ff06c2a3fd234ba11b36b38a1886ba75d2f08d7111158165)))
(k 7 13 0x73094d41646ba68a250c303766c8277f03f97fd34fb3130399b4f432ac5e018036d2c4d624729e0d69e6f131f836032fd96505e6a1a8fd57123903f0208fb7e4f51f66b120f6241a7207ff36869e4084a46b7898270b3f06c060bf4d4bf64cc2350c3ce61f8bc7c3f1c91a869e0f89e6f1302cfc7f2fd907)))))))
(br 145
(br 144
(br 155
(br 174
(k 7 15 0x2fdd5612a1296210df6165fd016f303c242d38c14539021e1254e424f213e4594909f67920c15d47fa5fb075aa1d786045ba71ff81d538e64c41829c26fb04d2f27cbd60525bc490f767623d9d23ff09a249fa2902424fb091243ff5981cf119892a24fb0597b47facc4e15b409bd8d23ca14ff047b1efd42f013d3064fb9319)
(k 7 10 0x7397dd40ff84fb2f17d66f626027df0afba8492f0ea4fbe10bc5fb06ca0fc2c4283859c19f8593e4330fe0c5f17e8f627261ec2dd76c4182fdc18582668b78e8b6788bf7d61ff9eedebf267580b87e4242c0ffc9f6beea1f817e97ecbc1960c9f6be05edde109134951))
(br 140
(k 5 7 0x264904fba90e67cbc54ac8263324bdd69821f965e58c3f0476c21088392159a94f)
(k 8 13 0xc1390e6b45b8b21401d8b5cb6b20d534fc00e7c7fe0e3cb3ede0247465ec141f82cbb061264202cff6c275a661295ade0ff405150e3b609c1bc839093cd69080ffccf6cea17fc40f067e9e01607163294ebe1f913c3a01f6122d0581ad816725683dae9d60d5ab60b47e934d27dd45410a6974a50b37052f6b0dcb2126120aa20954451d31300add831b803192f98d4405592f1e40a27d146cb60161494fe64330853c41a7834c1a787e4d40c978a9db03fd21834f03f204ac841a78b8c8510b035f7929)))
(br 134
(br 137
(k 7 10 0x15a4f3306c9a0909e661f9351bc05819082b4b40dfd17ae305151626cb40cd68c06f2a1b83ed7e641fd199820c5ffe22609d483f10d799a7bc80b0cc6fb34d4502e9af21c2db2617016a993e9092b)
(br 165
(k 7 9 0xa97e60c28c0ff8fff847c03ad3316426ab00a5f91e68cfe64790663eaba90fcabe536ccc7fe0268fb136060fb5b02837211f95a1fc814fe26f3069e07d9409a787e40ffc0cad04cea9e1f90654f350183ed6c16caf9e1353045b9b03a32f)
(br 95
(k 8 12 0x98a9ab1684cac519695222eecde6577132f03c9be474ef77320ec741d958f12f058133027aa1760dbcbb0a2de5a329bc4d3c396f8a24b039b3512d09b78694b0dea25aca5e109a4de349e40b05810429a0b1d1bc693c8160b021687e6921350429a0b1d6fd99d784213016643847fe0aa33328c05e105fa09f0c09461683ba20cf8604169c6502c14e4bcbfe1dc224b13194b45d16c13e10132fc82c082171a74b039516f2d2f7b)
(k 6 9 0x3fb300fc84b68984533e47fe1744dbc2b2d8c9783e74b05b40f4fc7ca3c13530437b0cbcd5aab62b4c1a33309c271f9980ec9d1aa44d3de41f183af4600cf414a75b7b1b))))
(br 99
(br 151
(k 6 10 0x163822b02f84facc9825e1b44d460be09580ff1e85c73d89a4d47e7c9e558a2f757d8693f5583fc1781fe578fe6ac172b1375)
(k 8 15 0x69908568d45084968d7530405cfff063a89958c82305e8fd6f84605d5f1236ec17e4bd466d82998f820ddcc804efa492a1634e095846109bc962d46f891a99bb020fbabec920ed3cffccc7d7f20a377bb9905be216dd821f111a341d2d331f2ff95605a47e216dd85a3490998f81f6f1a76a04908b754adec0e8423f179a8f87f569e1083f4702485a48d1d00a560f7a41dd5eb8137b12eaf543f207e7d32050bf9d76f9e9e6ec05e3e975e28db51abf965777537))
(br 94
(k 7 12 0xc60740e3e0a318c63fb2b1343a03790f252127c2f65618cacbb995f003b13500de40a5298cacbc1625883ec0de4a464bb158a20194b117b0258cac4c51176a23e29cdcc6565eeb2a0e879290b47d2c3c939be40dca49f2c5d47d2dc41a867c23ed2420dac6560d938662b0cca53c2b02ef2523208ccc12bc94833630cca4ac77118a36383999f3f)
(k 8 11 0x81370cc960c6b2f212370f2ee33759fd58b22c894fc33370a71d372d1f0a93bb6866f66e168dc12c6561e40a82a5fb112cb98f2c75655956ee049a828d8c28da592716d1841c104b0a9a0fe27364ef2522c813f566140f4cd649c7c088feacb3054b43507a6adfb331f3702609f29d493564296cf26d828fb9805d644de58c2cd49021d29a562cbcd48d4cc090122e1f2b0ccffd1284de429cd744f5a9a35129214f)))))
(br 137
(br 151
(br 159
(k 7 11 0x1b4f22e430a93305d7e8c5109887db04fbe18333bb211e422544cc843bb750e6a7e2f8f209511e61c4e861601627d828cdc29ac4816f2085e5bfe7a0d624ab2acf5e4866fb03d8533fc1f6ef2ec6fb0126a1fd93ee249b1375c5119d7899bb468bf40bbd795f03)
(k 8 11 0x2b1e8429a13af84307158368d37d848273f11ae28609ccc85e42f9dd0c7e2181eaf98705b2a3fdd0372a214b00313cb2550c9f15161f82404b7bc88b6d65842c179171e596060571607dca815d1d49160e2e3c80f951c5d7a182fe58ae5402f4716a24203c4d327e12a0907f722c9c714a8da2e1b5c46d1709c322c36c29e5162e4c86dc31b45e14f20fb02f862b09d7430b19))
(br 91
(br 169
(k 8 11 0x1e17c3c0589c3fe9e620167fb4f99034af04863020c5842ffabc261b436601f2a095786af803f0deca21a1dcc825f12f89cc42ccc0b584274185988796b35c5fbb058eb83ee8d442e640b1160f712d02ef2894cc28515f0be1ef64a1b52458845f030795f2e97e48be522cf346d63c8a70f15b8b2a2c8bc5b08be0943e2c36c29e75c0781effd1fe62e5436e18f28bd717017add106dc31725090b07)
(k 7 11 0x583ed3cc41dd3cc47b0da902c62054b35a2b0d332b41d92958d50b97f63fad0fcac342f15b583932330ac1c1583c8b95d183b582cc283eb48515857160e166c41585159986f388799158f1df1980c1c8d2644203334f2647913a5e060ed61aebc1f9019651a289ae1f937842b202dcc5fc9781838f20ae6cf22e018486b3d9470c9d59af330d5f))
(k 7 11 0x9e640f56838519783b59329e23f4c156e585931164a2668d890430a2885bc8684f0d0ac609e42d7c619d01e1a43520fcc20b991885fcb0f726563dbc869985610bc85a1584b58255f1448410b89dcfc2c093c82fc87e1f93ff80fcb69e45ff16c20e72a349e01eb15f793302ec2e55e57d4732016f25e622b4be2f83ef2c0b790b49d6105d185e21d9070319)))
(br 143
(br 151
(k 7 11 0x40861332104261173f18a6fec0956ac81027af179990803c15c4466611cc9f98a55d28790b48d84d221172c4b110e58abb1109e85e6e6a733e094fc2f3901bbb969faad8439de4cc85d40b02f3d39a52ac392f35156b20bc1d44593f0e4391737d872608b8b2511b0e6951ff0a5e9cd562685c367e308d4bde45170875e728857d9bab67cfc01fa620e2b2f050d)
(br 157
(k 8 12 0x390de0454360dc54851bd506cc2428a8e89e0d428b616391705421350d45c171b8d4173e14a3ff7380ff23b34ca783ff0145993e79c0545bdcf8f61e1a0373e160a9c90a1a0e70c21058d81a39153509f0fc9580d4545bd889933786c8c8b8717e13f045a70ce06940ccdc74528cc1f26a7215f660d6c4ce04289a90ba80fc87fe6b9eecec459851641403ff393307c814a90fc9a853cf95823d8d99c88e0b4a1a5e40b94662101ff333a867529e0dca50ba3f415589ac49c916294b36285a90dab)
(br 163
(br 97
(k 6 11 0x19acec53f27209a4607b31cc0ff1c99b590e1361e9c1146c4a0fb13c440d1381b234512d3b584e451adee7b250b1968ac27e159d4376b102d60d2fc8228686ed7aec20783a690d392f)
(br 85
(k 7 12 0x2ff80f661b99b582c99b59d425d986e7d3999a781b99b5926150d0a712f5d7b141b1ac467b261de7bce2a9fe205fd779e86637cc9b169c389e98494350f5345784840de04cc1bd39c8311fc8add41b0674e6ed6348a10e5a4cdec15590d2f)
(k 7 12 0x6b0dd3c49919c9e86b0b1b1be4fc9c8a81ce28374f11c16735e7a1442c6c3915db06e8b498162ca683fd3707fa11c49cd79e86f079b8e4543d068d61637c24203c39370721e1c9be284f6b01fce73267a2c8199193e4dac6c268684d0cc6c8c0ed6115a4e454fc0dc8dac1acfc16361ae04dcbf2068934d0662aa7376be10546b930df81153708eafb3d392f)))
(br 97
(k 8 11 0x7333986ca5999953c450341c6cde9cc129af8999f84f13c36a4bd185cc1aaca799d58338113dac1d3905f9815380e654f07b621d39352f2f40d0c37a667e2f434bd33ab01b4e610342b4f070352b525e1f9035890cd3ce43f99b58343082c35d982fc4cc12b58341cfc0fe9c276b30998336b0b3621b53563593c32a783e40fc82783f5f4e60dd72b00f026bd914e7a0697e41d35392fe7)
(k 7 14 0xb266d6022c29f91851fa088b9c80e4f9986ba78d8ca1e19bdaedc41cea994440d93f44f15590fa9e2c9fc1c1bb482ab267e219465692c9fc1c1a8a99f0909320d3290a3733ab2ec45591641c0d4b53c2d6b65057ae3c97e40d0fc8160dc3f34e3935332f)))))
(br 131
(br 134
(k 6 10 0xfccc118701bda96a88c1890cd45a41351694fd94ab07594ac07f4b7a1f8ca785fa52f1743f0b050bc26978e820ae97d29b81fd1e98051b014a52f35257d07)
(k 8 12 0x2b2481d3701e51712c96b280e4908e236503c1c44b2aad245c870b2fa0f0704daf79022270a05cd4b423b89bb28e8312341d2d0f6505f6f108255f2f7d04ad2510f07034f0acea1d4ecbc7e08e242110607fc6524fc3e1cc514484253f15f4a28908fd3c0765e3faf1b1447e1e320e16099151a15865194908d4f657d1574a52988aba50ba4c488856652ee1cc50c8bc0c438c91a223a55956568717d284dc3cf82f870fc5eca322fc4a48782f1d3739))
(br 141
(br 144
(k 8 12 0x49a19174a4f842bdb88ad2159214c16300fd7b4911a9ab1942ec1828ca7902c14cdac191823237daf9247963990caa50fcb9c32c98c80a8651ff0a0337b1d1979ad0b6a5394e546d685534d4c9a18c8b62b50d85262c38845ec2f97d95a7117ec7e1842c0ff13e5e66f7ca8d1165e920a1e5281d3fff3926be24d7d9430a967c6152ae828610b630675a0ffca58b13028268b4282a0aa22c88a03f417f7d5becec40be7c28c217e96e2c56b09ce2a0b3e09f605fa5fb2f830c12f835f65492b)
(br 158
(k 7 12 0xa51fc56922372c560a0840fd55c7f4db03f557966283e456c601ff843f336925605234c549630f3162b0142b639b12479051e58cd42507ed2124fc5f028a22173e0b823170fc90c0a085558c230282f438b18f0422cbd0cc6f2160740a0e90e4c41ef8171b1622c2321fa4d828d086179b09445841d12a4c83bb2112642118142b49bca18c6053f0b4f)
(k 7 11 0x85a60ca2b5918920b04dacac2ad245c5591a64492ba5156460bfbeee8599124ad0c02b59569224cc9ac48c13c9c81743081895ecf93e6c1e466049e22c2448c12c88cf2c29f56248920da2e925287ec24f90b9f2b63)))
(br 134
(k 5 8 0x1d49317650610b0de943424f9d4a19b3652b02d17730594a192b0fd465d0507)
(br 144
(k 7 12 0x2140c14089658c2cd4a4d5852b987e47317af83f0c4bc54148900b7b8d54d683185168c21606a505f8686320bc61c35106e611ff838ad0fce7a48782f310640b660c2da529bb1858ba064fcc41ca5114b62e2887fe01cfe0c22aff417ec3c65ec4c6107d583f7502fd7309f633060bfb07ebd87b57dc187804b0b185b3f833d40ba29f88145137b9fe10538becb2c35b432f492b)
(k 7 10 0x1458c8d0701c49632b17a0e05d964363790c4025b44d8cac18849651888958f2bd448925600e4e863632881c363110f61191dc0e2865a5642059897a1785c2fdaa492c201e32261656c63b86377eb18d2c3f21ab75))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch209 : ClosedState 0 238 (0x100020c400000000000000000000000000, 0x27c7490000000000000000000000000000) :=
(br 148
(br 144
(br 84
(k 7 11 0x29898a74e5b04c24d9148b81d298489b2703151064fb20d9427d85ffc1b8d48092b9fe53d4a9833587d41b583fec1d49073fca07a2e05c156fac1acf45c1782ad93e653f17f93e42c0fc5fab30107f0685458299fc180cf88301654905fa09de9f4ada90c63603fee68b01ffe502607bf855b3e1c26a56b845c158efe054008a9a861e717056b1f)
(br 92
(k 7 11 0x528984eb889a06be2a898065e121340107da183e32faf441f551303f527f00c5371312f150df913f4746f030ac8d01435b02fa731c7dfc0b249663ea235b9492358f8037164f97117f85cf8017ce2ff14cbc9fa632041be91b41b0feb4d0c1f6e23660cd57f55313f)
(k 8 12 0x328ef5e8ca8b603e7fd0267fd09a93d547adbc0bb0b48431fca20042e1fd4fea6d3817f83fa839f03e4f9510fd1a1f7f6f05513171b4247ed30a0b85b431f93b220c86a0297f67c27e84fd97f41f6ffea218fc920ffcda027c464c60c434e8861fe83fd048cc193b23be0c2863f170191b3a2ff0d63a01f480165490f806dd00d3b5e3331d37103ff12f9065fb0043f37d83a4dd108ff27c80bebee7fd9f1ac161fa907c2f7d43f9f47f8862f27d93e54436674151a1f7f6f2d)))
(br 137
(br 139
(k 7 12 0x11a4e0b11a061202c0c9a01fd48a0849849bb6de4693409db08de92340c257e744d1b29a0b09135c2473ff49fa23d3854847309a479f510844e53348151f365374c2129a145fe6627ccca70aa75466426a9969f93a9f288fc0676cbf3e8e0dbe621410bf5e07da3cd82f81a3ca8032d10856158c91bc205afa38493a1c57c0ca3211543)
(br 169
(k 7 12 0x1e47206c2c726a1c82b09d50e42b09e9530722682c878448a7d446674b8e741521db38ca65e0568db202d1de57c0c411f8060b4c5ac168e1388400cc5ac168f2a02cb40b5a8720b9f471084801af85b46d62a8628c8e863c4cd327e17e437f98807465a10c84107462ff6f2d6107f2e433904317fe89dc16a7d32da420193e428e160acbede6d97e74a3219117)
(k 8 12 0x5183b9d146a3b628af8bd8caf05c7e21e10876c3f1462e42a61f803f32d10a188e219082183990e68f1a05ca65f6f02e7a01a390820dbc5fe2e47432d0b05645908172d00616de21db057c2035f63017b60fa8c854e467c73146fe51a367d0c569d95a339f15b76a3516328c565f28c844c858569a7e4682b4686a6020b68cf2568625622cfe8c28c5fe42d308ba32122c0cb43f22649c421080cb57d0c17c882b210242e9a1781968f1ad27cac033cd1998560f2422e3fa399536b)))
(br 151
(br 149
(k 8 13 0x8d1b270056fe97e65dc48b78436d030064ed2488862fca6856afcfc6ce87d27da487024212276144ea6c89220bf27de9086142d10a1cd85a1e9089b226aa210924914d246365c4d62a948d21b09223600e145a1e9089b226b3e8200c243cc0978720f33f1a0614b1a0616de0e636740d9bec0bcb02c2d7d025a604842114adb4671a48a53bc6c0e34cb0b43470f43221d283e72176e286691974a0ff4bb8b5842687fa40d9bec1f3e9a604d48421eda7c77990b3f)
(k 7 14 0x45863c628ceb0b13178f8422b0f81b45c845ff3207d1e34047431097f45f8c3e5a11d5a3e7215832c0d5f62e428561205aff402d6d78d8158b97f5878c131f919f09128d84ae2c350840ba197f5841e417e45f60a3a8e1b40c2432c5f9474311c845c2f8c643c80ac202e060185bc8c8bf8d3c3168674f21b63262566d80fb066da1ff3f1fc7))
(br 165
(br 60
(k 7 12 0x651898e017f086161242463cd92e0a059bfcffa248ffb6a005fc0197412106218a7f6cc1381987cc01005fc0197210a6e55190b5e9c18562d55e4205f8c471f0b4f0febb210f82c042fc87c218a73605211761f2137f9ff41fb56b130028602602ff660b8d)
(br 67
(k 7 10 0x4f1c72217e8cbd0b6b8b08d470921ff4f0b29415056b12410f082c88f8865d80b27cb288d518ffe7d7c5da351f65daf82b46323c87c1082cfd3a3ff09f21f1fe378c0bfb27ccff091a910fc2c1fa0fb050108d629e87f4a021fc7)
(k 8 11 0x9e922643681c8cf8492b1912216d7162d810db49c42d6f22f53084133ba2e1d214f027b5eb00bc266d61aa420b223e3ca041eb78164206a5051712711a068e0590a18083e0147c1f0263ea73f220bf47161f0be0602887462a3f97805e11f536b2341085a341402c9f2ca2bc6c2b3e236bc2a610543051f09460fd07d82d28be07d8be8607eede407e7f842fd051e22fd1fd77c346a6021e6f45609f216bb2468d1a021fc79b)))
(br 172
(k 7 11 0x6020c20a2b02e16b6de206d51c1b45e146f125c4248644393cc2c1cc29dc0f92404498322c4c874c016be9fb21f00afe8b11afebe025a0f8cb015f05e023204cb605c874c5fe92043b201db5482490ec9c6021f37d80f909c82f2c1644d4134041fff328ca30127909464f02b589721085ac4c4f16a05693bb583e493cd3fa34a1442e203661c86c9cd9b4897030b8d55)
(k 7 13 0x3c8bd3c02ca84d33796b53002c0c1493233e15a0a332e017220ad71602a429e5284e3a3ca9b5a3442a0784532f911f07c07ce596c8b4304181fabf977eb441f205f18198bfe7f2c14108fd3a0a028840d4b7a268ee270b00a3ff3314c0b22a22987c278d7901))))))
(br 151
(br 138
(br 104
(k 6 10 0x7c41ef4281f27cd98c51f95130141f40809037609b29785e1305ffdb0983fc13cc8477abe384be534617c0634179498ce8022b45513b3b104c2680dd892ad15e8fd13b341ab)
(br 139
(k 5 7 0x3c899199f8f85f23012860274c3f9907fa88086610db694c2192b)
(k 8 11 0x13e4ac2b5315a8a1e9de54589997817ad239f8f88e990365e434b0f25e8a5205f0658cc948c858c20b8f8ef07c81fb1018162e7a28c5caca46108d326dd9948c8796fe8b11fe704147075147c24b302c5e667702d14a67ce4292193a4d88e6a8212508961ff4bbb08099910c2094b420fb6da31324e0f61504129a308048983e5b52485132be4f1a063e94c0ab968e238489b78360bf2d1d0c01be9eb133a665dc29a68a61deaa2699e91b453f0b01)))
(br 143
(br 98
(k 8 13 0x19a641183ec8ead450cb6d170336d0ffab67ce4ad0b32fe85365a31dd5a470b1327f872612d0241ab688e3882b73b56d811b02984cf995b42c0bb69ca2ba81b330cc859f1cc1f6da1cc6eb5561a0f54a6114ae60fb6d0254a8eabc7112198343fe19835d5a4a509066fa0691266d2538102107fcc836db3306c39b6d280b770d484ff62641fe538107d8ea0cf4c1a1ff690660d4cc0a9425441a54407fbed980bf72c0bd22ff58a2f351b41661a5136501)
(br 140
(k 7 10 0xbce6fa23ba83feba8110901130754bc70eb8e5a09fb660bc4c8834c41c9fec210349e04aa3090a362146ebe4461e381b8591411464d98626442d48ba95a1a2e0b86c0deb5091263e297f4c706a7ec4ce3ed98e0d3309a9)
(br 161
(k 6 10 0x423ae979074e491009a8459101266510141065c08cb816f0b0cce67c0f3964e1b8175026ca51014713e1a3a81a17e9c2573e26628ac610142c733e1c815d4b30d9795)
(br 168
(k 8 13 0x910684104424041a00c8a888991651961c9eda8093948a292211419f0342084f909010428b8247f3d64191510365c1e8491c0587a728fee05a444d27ec251491419f6f1841d058e51c1aabec35c503d0b810ea98481b4ad3357d868488e024bfa258f606c427f84e362c48486db42c6d0dd456d0930c892214e440b0a68fd4f87fc5391a7db695a115b645bce45c841707a399f00b621b4a05984e71581ae74abfd056722247f26591c50f47201456390b755395)
(k 7 11 0x8d02c47b101b30d08613d410901335480115f6126394d989f31d2c161266a238dd451b149fa4951017a33ebacb8ea0add4e7339f0573ead0033215c8e2a88e61167cad245dba8fa15d9cfcbc08120728e7a6a124ac4893f78c5e24548481b1e9a8093d11c6e1ff120cd1ce729ba88f8e06b0212024fddb21)))))
(br 98
(br 178
(k 8 13 0xa6871487fb025960517f83fb111d44d1dc2fac4c0470fdf5ed859990e052d0108b617109fcc01f6ee02ea2ccb444cb09fe01b1101e9eb770b32c1b22c5e243c9995a162980c090cc80b3316988662d01ff332900b47330493e8520947f8bfccc3fe19821c0afecb5d40445bc8f21c9485243c79d5687b07f8bf6298a6f607fabec07dab5120f901999f0b4209a514e41728c8a269b404d484134c9be00a69660089cf80214afe43fbf3450b97)
(br 168
(k 7 12 0x2ca970ee8a1080265036426b5e32bb834b2a5c06cc9feea009c6019f0059524390c3c69222ba8b802653082e35214d08445f49c62e09a13d21e5343702a68a1d253eb7710a88ea0fbd25345037d2ee21a380b2803ecbf21582d9855457d970b)
(k 7 10 0xe922c5e648b00317322486d980b3a926641fe0bf2162f05f84cc610750101feb3a3352111627f4d99320ff1e68afa172e18fb62ae0e8c1766224a4ccc459809c601a307200b8c84d4657775184c40345eb415a9c181ed7836323bc6d4fa41b3506c7a61a5010b05)))
(br 168
(k 8 12 0x468f29915858561082c1d4f4e6b4560f42cbde54c97065af811a844c0818bbaa34019a92e01a3a45bc554306fb531d65cca4217c609141bb4d04e41a11e4d634450b017d62cddfa1097ec210d514ffa4e8532f2cd1fa424fb37f8928d07a42176a298420bc849f2168d24bdb284236a48a69a3ad1c23c09085a8801ff5eeada17ec3ca9dd925344508f024216218af05e33089d45798d9f01)
(k 7 11 0xea15ce8520b18f3b1bb6459789d15e384597e42c719997eeca41252d0b8f57521243fe85978eb572e2f922b3198722b954e97805f03914b892910b3625b0e3d5988e32feabc16296cc1602158e335895482ba529802f2064a617c686035af8de39de106519244430b53e311a6a14d0c2c076c4d1533eea153d7ea32a38ca5f93a92f7616035235289312f05)))))
(br 139
(br 137
(k 8 12 0x13c1097c666419c693e51af0c8089d5f07ff2fed2ca985ab310660239d366433310430584e9a0249a05b6ab53189989a7707fae71354c844eb882cdd4d2799bb3f0845598a349c27cc85f3f99c68193a406bf3a349f8a985ab310907f6d534691a2d3c5441acff6be663fa7988a6710441101b88f659f9b6988331bea104cc4e21bb4315134c2048c24fd0a9081ab564d341a67d1c2a12613f1f)
(br 144
(k 7 11 0x12d0b7b5613a32532b297642113a2b1952af892a918d5de87c2407f8484a10c7d46afa95a18084ff64fb7aa884927dd4d58a8f24e95b6405a8accd933bd0429238844c45417fdc33e2242b66337f1f3f)
(br 165
(k 7 12 0x62f2d9037a393e42c03ed46ed1a3101294ac5f216ac02197c9a9ed79574a022bbd2adb208adf0602536de662d010a6f2d9106c256418cc04146120e945631bd3f047668d2943083fd6336660d41fe78a490811e04254a0893fa6b614b0474b0a54a9d581197fd14a50bf68a2d110117755f269a7aa5353f1f)
(br 179
(k 8 11 0xc2216ae941ed2828218cc097a26c0431d905a53f0126181001514c8d28a7e2897f685aba51f0029522c56da1234ea86d09031bc698df2345693f55d2812f2d26ac13f3068dcb0102dd54905a0a6256862a0ec658626cfc3f498f8029880831053747f1424f401086027e12eac7e3f4a10a940be3332ea01f2023e2f8d242889faacc4109f8ab03e4853f292121962d1931085cb49ab0866425a08841083e53f246af84257c8217f9bcb01431535)
(k 7 11 0x2dab470024fddd80143472445a45a10ac8d1253f7764726463437a2ad25423e121682dab490b51a462985a4656046128a91185ba5a2ac8cab2aebfeaf910fa423934fddd854d5a7e445df36d08aba511bb65f558488d9b08dad0d1c54611892421df05811a696b782d510b533e234af4348490c56cc3a968865399bb6d005b331176468a0c7c4239f062e24d052d193f)))))
(br 145
(br 144
(br 113
(k 7 10 0x1353c09d6801ab4f5b0640209a840c24b7836a696884447f174f430ca4d04dd474f509994109fbd41b444244e7d24ac430a74d2faf14e268197d49aa172645e0692023c286539791a1089fd3454d131d05)
(k 8 11 0x690889c0adb46cb63f9ec2b9f4d4517c01289952416422f93c8b2f05fa194dfe514f0feab5b115e57c0405fa033e511343a0b6bad14478a2cf93e7f2f01675249081e604046fb9f3fa2bd95849ee21e887210809e92a4302c2e42f202c8636022f656218ffd3405809e872211349fea10842de4fc489783f1798d6819931442fafeea6b409d497cc8164f926be5fd24405d8a47869c1946c2c64108b9c95821d506c5a2143015b05))
(br 137
(k 7 9 0x9e665197e6415a68559b49e8c0c19818995f17ebc04216b4315016723582d0c1cbb84da19785d1839770092f330b2b12262515f3b2a45e709e4db6d0b0422e7215851bc9f998bdac090f23702396a4a90aa5c84333f174f1f)
(br 81
(br 143
(k 7 13 0x1ac05ba9acfc910cdaeac6d488161e60485d479409b5acbf20ae044090c883ca3c08244cc09fa4415c085ba80a2b0155e02b999b5f080a073bff49fa0589924cc85224888b4207f84fb136b7d16c4090bc8f25b0fc3fe96d931e8f2e54897d7a787b07efa8fbe9156efae059efae0a0244556b61dc3faf817901)
(k 8 12 0x52807cab4be035e4ba2c189e662b5ac109fec06643ab68eea32bd245b4d1107b776d6b2044517210b6ee450b2b41580a48031a085e42b27f18b88610ad836a2bd958584898a205888f44f0082281b5805ec430160601efafe302e42f2033710bf18471110bcb58e921f1859d2749e805bdabfa45108a1cd9aaf2027e2469c0b498c842109f808453f170d68e13fc2e0b21435b051e54e0b07e8ad61e40c0cdd43256010b0ee960bc4d15adec9104ef2d63c80379ad10c03790501af3b))
(br 74
(br 172
(k 8 11 0x45e9ead0f61622a6959ee3d08ed6017902e2602e168e0143e3084916f0b50d6c1432898268a008020a5a7e0bd064b2285a429e084744d2d16ce32b09910adaf430c51b4210287c63f00bc2fe92134b5dc04650992c6d528fd15ac540ea2a34af55c881fa696ebcef4216c062c09123427740a687454ab055a3ed6ce75c3f054908cd61940a4f9569dd3c0901534915b01131f)
(br 165
(k 6 12 0x8316c1779022ebe05b4b60200bc848984d8f424b6020a0e91f616c6d03010c5ad1c5b05c25b5b6a190601054f151e41d0b91f60b875e4bf2075e75ce111a2e9e01051f)
(k 8 13 0x1d41c8b5ac020fb348422d0850dfc2d58899dd0fec9fbbb0025b4238cdf6e54704ff46a380b952374d140029256da27ed342e4226120089937d97ec3a93fc27fcfbc44c451ac025a2b5b666ecfc16c2d432f6b047d54311a8eef913426afa1c084d2d7704d2d2ff823438da101150da1213516044905f42132c52410f2aa6df25f91ff5c0a721f88424b6a34e5d481378132b6d6b1aa1274a683f7f0bf205095b011f)))
(k 8 11 0x845f3bb580fa7a5c84776b1303e152090877151dc183590fa8248490d589a5811fba04bc6b1b42cfc1d978d60b3f8309e0bfc8e02160167e9ad6268a058168f1a0d635484dfe0f917643be04caeac26444302de40a41800415e42c4cfc00829e47c019dc929e52d18060a1fc84d6862a0f802818a80a3f220557c0b1f750145e0dafa9a10a18a85b2fc8fb5803450ff403770067705af086269f886035b0500483fdbd6c7c2c2350c544ce880343f7055f019b73)))))
(br 142
(br 143
(k 8 12 0x267d4f2847b278988881e1026429e3602d140da79cc0356072d2857f518391a8ffc36fa5e0fc7261750bcab0d95b587369978c3560d82cc27e9fcf4a27804499d493892395009beb5ca9786ba906c2c278d8e82fb01616d781d0b1fea39e9c62e2a424b10b1b352108a160bf6ee0b170047206ebc8423baccc13450b353f0507eabc504c131b002bf888980bd9c208875b378b84d4fc08e45eb521fbad5c495600b269e7513036426165a940d8b81b21354f3f7349)
(br 138
(k 5 8 0xbe10d7dd40b050104317af8f20a026c8be51248a20a03126a08a7e43011b)
(br 113
(k 7 11 0x49912b02f015ac922b89110869e2f2cc92561b0e06a34294bc34c62c113583a0e9683a55a484c8826014c452a28b534bc4d3f0dd90ac73235f4cb01d788a9110e344d7c491894a06a4a344c4d13444c27e11f66a09a6a22be08823120d49430501)
(br 163
(k 8 12 0x2c3a058b8c235f1c5831af0592411d0c199d8d04cbfdc9d06d0f441ac98c41630a4c480808ce884d489023269d10a79c6062e2344694350061de375888109af58697ec85ed90e86c85979a80b889c8009aa396ce83d030ad0ed9718b88e008f436123645c174fc8011bef0027fb0b8023fd3d0b35211170605d3f362098083080d09681b2f0ea3a1ad80b6b0361c15b586a0adac5e278c350160fd86856d62e0228a9b4bb20688e86274fa35868c82deac98620baf3d114420b1b350c2e20451534470ba5013f)
(k 6 9 0x21c05a3a19b20d68a9a0b01a5004d97306a488d369247b0583da3a1c6af808a54f09a5fa50105e5f0109e2ee693b2469ec5e498b09)))))
(br 91
(k 7 10 0x27c440b08a3808a50447b88a38d8090ee30d412c44b58413fce22223938d80ad8281a06ff07c90a27b3030a1b31b16b085fdd090475bb04e1474b2e6c7504dfc63c68e22022a0da1c352cc5f791b013b)
(k 8 12 0xec640105005391f0cc321fccc14044c80464036126a020b3bb6006449903189b22746c0400b78033ab60a0a53b32006e65262011521c2ffa7404ed7c0253c344f13e942327828933f9b202d15efd67c0dd3491f0120a0e6120a2393e4051ed260dbc348a803050682f82818884f93509d302a04424d41408bda48110911c1a116fa57f1126a378d9d8081ae980b356f05002121f4f9713)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch256 : ClosedState 0 238 (0x100020c010000000000000000000000000, 0x27c7490400000000000000000000000000) :=
(br 139
(br 98
(br 101
(br 84
(k 7 10 0x6529c65cf7733c2a1489bcf150fdf02fb191480f29cfe90a47169878710d1493f451039a61eda36a083d330c8339603fc6607efb68a82a8c9be42668c661fbe65cf170e60699b6822320641d9475d38662afe0345432a20c90fe2789943434cadeccc193283d34c5f7e4c1587e4ca32d54d31119e5830fd7)
(k 7 10 0x551435410e2822235f2cd7036073c352506b0ecf45015d9d2e78a59f02b9ba5cf450d505b534450d494830d03483010343c0fd81e6a55e10aa56068783edb432c948a2a0ad9883456511690348a250b))
(br 97
(k 8 13 0x1f47b02b7a4a3881fb251be43fe0f59e9be60949b373e1e0a86807a3ec64eee007edfc373c241c43f61e024058c1a4e4a6e8531f0234fa28966caa579e9a0343f622acc1aaad2da18c7d320f01eaa19f3e8aa72506d556912a3efbc05d55a4513dc35d39f250ad340692f78631c4367ca22687a7f78477035a40d036f41551250fd869e7915349f2523b70078e2cb7d25154302345151173ccfb32d41a45656911)
(br 91
(k 6 10 0x3193a322995f30e01e5396149de9c14d3ce93852378cc8114f7f08730114a9a0841170ca3381cb083de933e807ec1f203e47fa95250f0de4a1ada068dff1251115)
(br 87
(k 8 12 0x5113e47f28d4414bf8a37f035943e3f20345c524f97121dec26fa434ccd449f252170a4ffb1bc67998784d8799e9bd87a6780a0343d97745c332885199c7e43ca5c53fbc204879e5811ba27af3d1460e13fc4a0cf3dec10eef88783ea301bbbe217775ec5e9993e544a43f66c827013d0450f179329c122cd546b02265a7bacf171906625071f4c612a64643ca48c451a8350173068ab512953)
(k 6 13 0x8233c5e4c172082e4a08c1a06aa8d45d0fdb4877a4f094d043d0b92b69ba250b0553a25384a68222749ba161be2a6a0be7a482e4105f3cdf151f2109)))))
(br 138
(br 91
(k 7 9 0x12c5404a6299190749f08f8a48a87825152cdecc5289329d196339470a49987958fa18c3111d3b302afe11c498c190f8d03312046949f190f2958e6452be8060543f63279d28781ff26c12fa2202bf79ba5632501)
(k 8 11 0x3e94a514686444c64c83258832060f93102a331a0648c2fd70c98783e918220891bf808ac25064cc2fe406343c3e8fa4659a8808ac2f93e4e4d8d0fdb6f2641211805f4990045612329f474442b630027a154981d311584a9993190f0135e07a0464078e8a8749fe424111dc30c7321964c3cbfe18e44090e889184631cc827dba4643c0206be318264d4062a208be0d8818cac67041e82abe1f1a123191a518a86511930f1de19d))
(br 162
(br 108
(k 8 13 0x1e5618e0c0460c9f25606a8c3cb1096b509eb5f111250903f69bb6de1b4ac02209482a0f1b4ac03cd8080f5f3b94b885631808a4f14c825f1830f37ca187a04948cb4303c7437823a6f6089686329b14fe97fc33c24a41a8e8a83a31b142a562e25474294d4fe8120a8ef7f08012ff8644d00714f41bf75344d092919686069321e3a2a1fb1a20085c9424b1034e24a865e864770c6d0a86904888085a5786a643c0edc330a52c410ff80f389acf8e207fe0ff54d889a01d8b78682df111ab)
(br 78
(k 8 13 0xcc6259983d150e76e0e1f67d81fa319be807fb1878070fda8259993e44cb6d064291dda928c0e0cd983e6601e8c3ede6f917f8b1251bdc4490f9be40f74922fa043663e489dc1c9941879be407b5a307cc60626f9150041c3e52662a64439999bc9131883214894d48bfc1fbb36306f4010cca4fa2a266a41c15666a6c13d1f04abe3b97c034d07f8332933ec1f7da909522dee2156661ff03ffe637a640f2d9f05ff23ba17c03b791693509f213e68c150f8f7910ff15983ea303346fa399321fe25fb07d220fed8ab1fa3a911)
(br 113
(k 7 10 0x4c9227b1109c91b506428cb487c53ca410afec4fb07c210c4ac3e4fb0d07c69e903e676a0cfa86f90e08423e349893eca7ac0d146062fa8ccc09f7334632520e739f439fcec40d7108f88e71fcbfbf1f33d84fb1ffa595243ea488c7c4cf88216e847c49f6128af11095c4bfe837da30f)
(k 7 11 0x760714a60220fdb481fb1cc8ec6dc67d8d5d28639916a4411b786f33eecc912fffa823b755afefac290f2dcb71f274a31900fd990710b2ff8862ffdb632924446699687838b831bd0b55610c88f80d0c4a6f4290862448d99225fff51a42925558857f63fd6182319d0c644a4298583ff3197e40414db8f83807efc4b4db16956fa2641a1fb05f8b895e5b8c82db7a5490e74a291f0f09))))
(br 170
(br 113
(br 74
(k 6 9 0x3108ca4379489f610c641f48ede94deefda10066282095ec6f2119536094198d7b4328cf16f0c90f09463146af81d91169143d077a41d938db70f)
(br 58
(k 6 9 0xc43c49a2923b637c804949be4ce74129b6950c1be41dd71909486068e99858f9a7c3c1b4b6e1384b62036c6948d4e80de9250905f62d0ac8db34a8b4e4776d436f)
(k 7 11 0x4c9fec334ca0922fa6a08764565b9fec050c4ac1c346f278cc6f17d8a333bd0cc21173780d6f432d291b25f3e93252821b6561a1bcaca41c1e806c1d7211941d032180601f883f2578c90f084a819892746be3a4248607ec7474885637a1d03b70f710a4910f12652368aa7a1e421f4026a3ae74210c6543f6550f1824252be46a44aa35031bd0329b769)))
(br 93
(k 8 11 0x9d2b10405b21bdc33a0370edc06b4bac0edb8673b424fb003b731f5003b7314ca0de882105bcca4252db8f8528088d55b7733646db89586821b50436bb600c436abf94c83200b9db9483886398920fd00656dc731cc7fa16e1f96ff914662e524697c11b717d1fb77f84a691996e8a3fd0b7018d0f602632a3241af42595234865f09c836f422f986f70710602825b93b8882007bc7a5f3911af0f)
(k 7 12 0x1622e25c3608bd28c72664a16f28329b48c6f08425edb8c14d0c57cd4339b1237aaae200955a430d82023221d288606220b78d017323446dbd286255190f28d5e379e45a2fd0a703b7bd291cc05158697a468c84a26d05c4bd69af0f16e9a21146de1928ccd0ca45c1c0e686c49a0e8d26d1cecaf10f0e5bc5c1a8a4cd04841e8e81fb0748e94820eb841d2317b71f)))
(br 186
(br 108
(k 7 12 0x19cc9a8252d264052bb10d019d731dbaaca6c1310c4560550d6f32268746796d8d5d48050d08763364c9a8562ac5fa66ca158960dab2ac0ff99a91953e03a065a2192a3e4195cd1f29ff319e3a03fabffb110c943416d88587b88160540dbc2aa7f41fb02a4a12078e84acf0a81dbb494a0a818252357c3dbc35da424d703d8c740a80a64008c8543c0edc548aac4dd1dab11)
(br 113
(br 58
(k 7 10 0x667d025a52311264492accddfa1a0286466094a61a1288d29891252a36640a15a66f42ae9624a514836657f64481b324fb2ad3237948ab4511f5a9043df10e96240cfa843a589296651f60636312126c6649d2192c3f4d704a86dfd2235545a0ea293ec1d219bccf087be6f251904a5a12ac7cccc9933c64b749a5930f)
(k 7 12 0x11c48a499348a424d589165549588fa8436f091b10fe8b1dd6f07efc428d4bc2030545d4922210920a1a0ff1121aca0cc8446a4e2471255f3d45589b769235ea27d46921fc80182aaac6266c49518c5d21094a651d93cf10cdfa90862177cf88df211725110f))
(k 7 9 0x568a69a9033529fbf5156c1310c5c2c1a9a102b4fdfa80215d493a63420a128128682e35148912b484a1892b1aaf915e923127d8aa450b110944eee8a525c32b2dc7401c591f657c8b719e9cf710f)))
(br 82
(br 119
(k 8 11 0xe010f999a8444915d488fb01c0cb3b50a74c03f53123406d4a3418d2f7c4817f60f9411f5136273c0a8754a7a07ed347c3c3983994f541988521f0c453075213e5fd18c2e3401c68150323697be240ab7fc46b7ff748b9e14a7a65ef2a4fa1fb1f0f3fe86a0d07c1f0d07cd4cc336502a927301c3e666201c940dbd0c624072927c63e12b294a30fd8fd48150323694a52c40acfc6b7fc91f5cf1a67a6503f69a3e1e1ff)
(k 7 10 0x3835526500a83fe1d279e1f0f0f5a90f2fd80e2b01f642b05766a4ca1973c4a1f3a0aea45d7a98818f7c481b9e4a85d716f250f0630618c4807a929194040541e342091a2bdf120c454e6109bb3a6519cf0131a08ae8092fece8153508ca92879ff44f8481998948525612878a8330113e66a92b23411cf0d4224a1f2a1ff5f))
(br 74
(br 202
(k 8 12 0x3984856a415de87c2b148a988621882831b12ac747c2c44b4a622b42003b7bd0f8b7a310c0454c5049912533522ac544cdb8c98ae83a0e6c654b7128032db112619b71d5d1a7ba094f6bcaf29072061da5043ae5f328c8481f90c4990afbf840edb9bf3b8610e08c822e1db90e9418db90c0d042d0b7d449d78050e008fe487f59b1563f94a8190ddd43e783a3e218875e9525150f)
(k 7 10 0xaea46215aac7c5588df48d067c4c40d48a345a4ea2d48a818c25b6a41f31410342ba90ac0eef864076eab315d0c51a296c64c9b3cce8150302b9e6e8f8ed5816a099e061200cb523620322adff11482f2124547c76dc16a082d894d8015f2515430f))
(k 8 12 0xd0f9f5741f034e6560e066ba070d01c07730ba07330d9b09e0e0387cccd67c5b998924f152dc7c4f0be526641b98398818948ae741894db8419bab03431291501b562b5d0399beedc86520658c52560e0e8250fddb8fd483c854c40c355381206910120691db02a06915f9d2444d0ea28824e0740cb6ac0fe9a60d46cd962417902a064a8600c0b9b893ccbe2fa247fe65cf0745ff7783f63e1623aba4179b70f))))))))
(br 145
(br 144
(br 148
(k 6 10 0x84ae7c17a1d493ea9690ac028089227c95c18c4fc02605c2f6c9f3c75a569783ff015105d17e978f22ea18e6b420d74130bf403e18d01050644f91067f904ade4f95d2b7f)
(br 113
(k 7 10 0xfd0d3c21178bfb07342f63f43ad006249cd68869e125ecac4c07e4061ffcc08d0bd8fd0eb41249f67200a1a781d9f1243f22e8099f28a4a1958bf41f93e4fe1288427c86afe863f010666410894d404475741d25a70115d7f032f05)
(k 8 13 0x82645e72f63db282f97efde7c444f97b488d9f075424688bdbf8bff152cf987c81610c461f3ee20dbca9dd20da7ad444c095450c5606a42a20ae7c255109447dfc42102b21510fdbd812847dd44016583016270109f27902cdcac14fc8304ff8da7a885237145b43f214404512943099170b25445e458bd82583e46c8313e5bd44fe56148520fc9a8032580a1841c7e41ff1c74e6d7b9f11f9f1008cc830b513f958bf41442c741fc6c43a7372b0ac834b01055d)))
(br 149
(br 91
(br 113
(k 7 9 0x4b86521aa6e9209736d112b8dd908e24b095b59b73176ad2f83ec36e1a6e8ca40c050c4958d47d804ded27c4418db515e1f896edb53c1c754a36d4920cc49b1246ff69fb87f3be5257d11)
(k 8 11 0xe20a6354210b8bf9448168cb80d88eb836790501c5736088dc8dd70dc14633b846d382d7cda081631005e57d1eeec94318dc163654ec6d208d32d66dc427d7b68d986270719b2704ff75cde1bb80795250b04a82227e0c371371b051b6cde1bb857eb8833636369462b9b291dc95097062ff89f5f36826f4e0d81bd706c1b07dcab68821fed41c63519b035d09404aaf911951a84a37c61088d97031f80e2112c2c941da586a0db3fcd7af41119b00fb031f8a17b02fdc0394e89283f32898492b3b116d09))
(br 67
(br 113
(k 6 10 0x11a6ebe042123e778e63ff5f07c81f01a941bd04064f9097d0421203732c41f2137052c4109486fb10a27a42fa72378bb1fe90819634a0a3e2bb2137a3)
(k 8 12 0x692586e0b108394ea5390e41b094514bb1953b02fd2f06edf466306f2a1bb78281bafca84a468943faf348b7871031b80a9a420e1ce8cdb28dfc1c7726a88a577094f4e47d044185db1ee8c89e12c2d82c6a2260f11363511f03e5f730717cc61e8f9c87789fa23c6104466c058e5bc427a34904af2137050906c1a60fac2c1b036161151c304b460b07d76420e1b86f461112e05af048a3bb3721413f))
(br 79
(k 7 10 0x108397414908a8b15d17c7d77052420e2bae2e8f536088a99fe09854213dad015e33d0896203cd895176bc1cf46cc7de0a088827a1f44401cf68ca454e40d8284d074100a3202c4d441b075d79)
(br 97
(k 6 8 0x588070295856057b1b00ebab126856da6e2ac7eda2088d95d70506f4e098146cc1952b1101236be8881f3d6339)
(k 8 13 0x1b26804d5f6e16f5104127e935be9cdc4d08d11109e9b82fb4d9221127e84211371bd7024294d1360a290be12099d87ee3057b1b254da26eb9b9589a2e86b92dbd74dc07f74fc846de41086cdc01cfc8534109b9ae9a0380e3e36da0424fd1b07e0725854840592d440e366e048429b4d04403b893484df5c14038ec2505828d8d7209d8d717e814fd341344cbe4a04c44d7217f1244911254da167e12561747e362685bc810888482fb7a55a409213739d5)))))
(br 159
(br 84
(k 8 12 0x7f558514b94f59be0d8e5bccbea28dd8a3513985637a894898378fbe81fccbb98387314cb8de1be8df425dd94a8855be9a95252153d626a7373301e66f765dcc1c69c263e03dafd7bb973707410ac723512e969f070a45607e4862b4d0e4f4289787d944c0d4dc7c142406dffa9702c4de40a19e37ae558d313dd790d71b810ad9e41c16d1703eda4387eaccf439b9a9f83f558da5d97f4aba3511117686e612c72051f53b3c86388e9b8034112f6628c0ea49fe1b40c86ee25b04391f812915)
(k 8 12 0x9a3a1225d145c4c328f856ac678e26d41090bb78329aae836090a3ba09351345dbc0925d750c2b3c8229743f236da6e8b820d47af74d46d1ba19f8586f148f81bb78a3563e821786ebe55894ab1d3d091a407d8ffe172188869df369b82e0485d0ca454e44885ee72e4b8b84d3289814240da19625e0a2838228bcd585e63e35d0a32f558884bcda1b9946559c8c34dd18774bbb43291503))
(br 169
(k 7 10 0x1301d0df4c61a8af040ac5d75e40497822fa05cfc3510db4258f8c1b50c038ed0d2c3fdd1715a861095a86da125215835090a82a29812f0da12de0a45cdd0ac1c0a121a9cc03291521911c6760354fc9297926562a0c454e3194ac4413f4f20a6afa6312283159b75a2e0bf42e766b9ec241445d0c56152424317a3152939)
(br 174
(br 99
(k 7 11 0x2978379294362bfb02b6269770843b50e9876667a3e0da8ab5130acec15c3f41346aee4c3bb515021351f28412979db7850918a8ef8df4443c9d80becd5b4046ac24f47d8c1d25c3d0756a0ea2cffc4c1da71f07b021d4117c179aa083e421d093546f35468de379ab54ff6043ab462b6d1537)
(k 8 13 0xbd7c39dd8f828b68fb18e66307f8404d686e3f02558923e6a1f90da558b8f8ec0e9a9cc568c368481f117d0da3ec6560f8060deec07025e1b90203096f0363e0dc1d0457f080c242a420a1246cc62e8fa765e07e0a933c80bc7c2318982e81b184e87bb2f97086120deec0e7e10c75766499549c2367d0bcf637ae8338111754fcdc0278cbfa09b6b19586f09cff6c03f3aa15b7856c6bfd0fcbf2260ce04bc373783ac61fb3fc0e9be886f00e267faa1df70d41d7d015cc0cc142b0fcca833dd3f3781e11f0b))
(k 7 13 0x62035d8e24223605bc4b814d1ebb885376422e0e91be61441bbbd73787421d51fc82bc3f3aed5814d0a2971455fc24b87fa264206eeeac5c7c2c542461583ec627567603e0e3187d447fa31d78be1f04c07216d0fc877fb685263e12b38c37810bd5fc2030525cad0c5dffae569e86ebe721218946de0d484df60846b2e510fc8033573042722668c0c03092915))))))
(br 148
(br 119
(br 137
(br 151
(k 7 11 0xc4310195683e4c5c43fe01ff33313f017460fe8c044613ec0fd1064fb5fa909f62305f9766637603e8c0f97843090bd6922b3a307ecb81fcb09bcb435d1b47a9b0db863d28d3fe51cdd787d043a41f286120be0fb431c41f221f084243a31751)
(k 8 11 0x39090f3c66be5996135f4d1c43d4d0d39612908a87fad178485c150d9bd289e4849a2e0bfc24640c0a85d775a0a25f947d81f205e2c0fb02ede0a827541f35a30c9ffaf0a80f8b17a31903ce626ebc2e15a32ec1beb9ddfd2e32c1f24bd99fd687e417048662a2b4cc6dd48ca895209754deff42078a9d13101637f83e42fb3bb28dfc59dd82e660aa746545c412e980d1bf4f2c4ae2773f5f43))
(br 151
(br 97
(k 6 9 0x2fe803270e6da01259b1b83f771cc6ed22504a123b9f8562ecff77e81c40494240106a024a389ba08d236929ffb817a5dd81ff1fa9)
(k 8 12 0x7cd242128e88dd137411aa46eb828e42402849f827c87cac19fe9d43ad870565f0ff83c218fc5f6e3ad491579c028250b0ffb483147faceec7f7a00e7c911f20ccb8d0f0620ff8fd5421f197f6b44d93fc6932f5e2e4e874414e848688581874864110cfc4e8193aaa391c2925613861c84ad14ea1807ff45a44e83f65c69a19faa8466a2e3201824107bcd435bb018e88221aef2c121ab2c745f6128867e0187401fa2ff32cdebd0d74392184e183c929c6ec01d7874c40f1f3d2f))
(br 95
(k 6 8 0x438e820b0d0c041dd92f0cb438705fcb1aa499686022a1c4d202349f8e225a376412f0dc43d4d0141a5)
(br 144
(k 7 12 0xf8e892db07ea51a218925ff1270d5a2481b884967c9420fa88cf969a91a6346e874bfec3019b26caad6b8d78b8921fa18cf092e8baca04a35710ff8bafe663a6c805011a765740cbcd92b4028607d440ed7b840200fcf39e8e8fbf8281f511fa48a80fc16f45fb2235a40fd260d1a7f2892808a9253491a5ff1fa5)
(k 8 12 0xfb498966fe0b83f604c84ffb2fa641a59161fc7f19050fc4fd4917ec922248a8f84d0932e4a82128a8cb253f0135002064304b2e028f8030501a508b01fa7f0119430329701030069701a55512f162f8150fd80c14040a8ea947cd5cc365a47404974745d032f003010fe2c2464030e806de48b493acb28c3f52422a4380200377ba06be25c0c2e0a0df206018a9764b87fdc22e9227c2df307f506966c0b10c9ade174f49d43235229a826983fa0b0753b22d21faa43fe5213502c24b94874c3f990d21ff8d550f)))))
(br 144
(br 98
(k 6 10 0x4a0b05fe25215100ff87f5441443fa869fd0df4a4a6d84e9fd0b04ff0fe827f87ec9485c437aa85fe25037ee0c637b6189ff554cb0d8bfcf3250b060b293fdc4304645cc61583cca92bff2183)
(br 162
(k 7 11 0x307c746d8d8025ec6095746f00c9456d421dd1bc01b78bfcf30e5bc1cb45eede07c5fced494b4ad1785fba01f917f6bdaba26907f743fe18f8c521f07f776ea413e5bcbe02d742a5e2b4bcbe07c85b60f978e35d5f3507c80fedb783e352105de30f9a9787e41f4e97c142713abe4d254371)
(k 8 11 0x1d4b018254b01afca8be639d00a87ec0c950c10e6d3e4b09092062a258cf5ff87f45c844fc193e419787807ea34051080fd2f09f607eafd487818af82face31d65fd2512552312f0938c5e0cffa006be639d1086352aff471afd78d96e8cea4be543fed200f441f2100103d10072be64a0f975bc0b4e4941b35e01058d6fa13dc14af80eb3f6bc665f520157e35a40c8085c2f0041d218bf41d21f0ae85e9c2f82a0a026d84abe0a97ec818521760866051f21717f)))
(br 149
(br 151
(br 79
(k 6 8 0x270642c5e0d42c94a51e49b43c35d09c3d6f13652354cbafbb3d213450d041cd680d836e2860f96d09)
(k 8 12 0x25430d23f2a10c94248d0f5b47088777363525411de821c8486fdb2ec76be4a8248227aa049ac88126586e5417f8f71b65929f81b95094fcd44d8dc6c1b5f0a23b13012a3b6de129fea83fc30a41ffbe1928374ae1803e6bf0c5337960e24fd5d138947b929f8da1858d51b1c43907a0b6fd52181fb35d1608484da745f65e1a8bbafd53d25c514bdd94a08e2130e3a66603fe64821de641f1962783a7ae1b77425410cbd313d7d501bd737d9a625cb353f21))
(br 97
(k 6 9 0x7d9b40a3484a6a128dbe92a512346f90ff82547c8561fff3094259b0572a373e1e15abc38a1af820a1f085d1b20f7829b81a92879c8aa1e9b43d350166dcc712a9bb361e1b03)
(br 91
(k 8 13 0x72a0ae1805ddb7816ca039b0a432e6c2f0c2aaff1e5a25d8799bd7330ec66689370fb017363fdbb6f1c40ebc27688e2d73305eba213442d94710381006168d01e11ca9fe41206e7f99504e28f35e3603ff9b09290e2062baa1940702018f3aa2f00c27ca0ccebc6c38818a828361530c36090ab78e2061b83cccca920ff4c8b3513b021508cd5cc05c683f23619a825f30942c421fb0f0843f6d4e85faf1cc145d95791b17c791f83ec1fc58acbe12658acbea3152919)
(br 79
(k 7 9 0x1509946d92f0a25222dc43c4aeca8c4c51be83cbc64719e82a3d350fe0acb89b985e1e2689c2ed7b54f46c142343f64128788d9f0ffb493e0788d0f9fdd1969d0ba1fb250f71bb014ba9f208536a6ca7d46e2fe4884afa293b5f)
(k 7 11 0x71128a80584878dc46d78d81e3705e9746d78df084d9120d2e42048597ffbc91408251537d8098fbf9989aca05805fb87baf5e361288457541ff87fdb47d8bfe321fb07f054857c4d3f0f0246f17669cb2115370fd221f87eefbb338426a2360cbde0a1783e402b0cbc13f3aabb19908a9b83fd50422a19096edbc2f27ebe83fb7af84210848de825e4ca5cbd833f0f3549)))))
(br 159
(k 7 10 0x217900a058d5e45c645d07e403792f6325c4881fb2f5e4cb18160e83e402a944315e107f8160fd0f870fc6f9105c171d211e45e060754b5e6e52a7cca0bdc6ec4fe989522d2059fbe94a37858e54381464844e8baa50ffb883237f84b7ad297030fd90427a06edfb1cb7e287e0a86f0f4fef0873972317026361f84c5d245d8ccca423aa51f)
(br 104
(k 8 12 0x1b0190e144a40d7c973640c7302fa63d1b1b87e414d93643f2514baecbe13e44626013b2065e9217aecd2196a38fcb88521f235103e421317cb88276c600c143d6307c1f07e8c141b0b9b22a920d9c62ec64236414e363db03e0a07f1baf3eeca489a3d63130871d24ea87f496f0d5b21b35a37160671b1afcf82a6302e056338e2c2fd9350ac3f8282a5e1fc8482177dd91b1aa821a84851210850412064e8719921172919)
(br 99
(k 6 10 0xf83e2748743361e03e2a921d3703d131f63017b2157650e1e3cb1809031042a14495ae1286708254b748ac43cbdb056eed913172919)
(br 169
(k 6 10 0x7915a1217e36300612218b94e892a38d0c24d96182194d6b652c5c9405ca5442615879dd172102fc60485ca50db414bba64d9087e61e973ce0c4377253f)
(k 8 13 0x36414e33680d8c1b50f8c1f1240a1e36b1cd8c66a1b47c43e3000e5e0f8c3ec6108943e6c085b58cd6bc5c6c929068d0f22c3ee6384da3e10c1f9590cbfbc2030fdb78d8c5f03faa0314e4ade92158dd019b45f8c1a97f43f6d1f635fe81e0292421f080c436d63e3003bd0524ec87b929f8fd78d803050096d1f630061e3743c1f733512a966f020ac7d36351712e568b01f9d53785fd0847edac63e00c143f49d91bc5))))))))
(br 142
(br 113
(br 149
(k 7 11 0x899702d2b10d45632162ba061740ddc112ecc4b70450e34690d8f9a8291a08ac69411182ef3509176c40c5d989740788c6a1af8245bc3c266a2972c04889ab487e2c644d46c3b87fc0fc5fb961a026f62ffb8577363f114317c2fa1a3ec5f07c9c6b738c7fe0a279760f5f890349)
(k 8 11 0x6608b82222614a3e9e022869210d261c17d281db788a4ec87e24e406f5f49022be9fb206248378df58b809a4ec81d8849d93653c764431224d41d27ec70a4898fc44f30269224c68887818819782fb102206120b16049cb371243d0e1c234469409d2d882b659220ff9a80a356588878e8fdb8929d0d41a97a4d881a8c91a0a1e2b8b718a5b10240352d8d48030dac414d4131dd90d))
(br 108
(k 8 12 0xeb642f871e41f8b86f64642c3b9a42b1ba50332b43af936928617c1fd798c836514b030360deab180c0cc085e19c30da18580807f58d31a1fd162fe0dccdc7cc77199ea0e97fd141d43c6858660589a5db82887fd6de3f814874687feb13ff943dc4b117fa3fc28c49fca93f8690147d80c5fa1edbc037117ca9b701f89b60fdb0d6e03e50f10efe3789837bdb487f875b80dc43e1fa1fd3c052b0fe135f24808698b17c0417b71c40c3d1fe1fd21c7f21ccf6413438920b5101274a22f8662c19d90fee30e1e5ff0d)
(br 98
(k 8 11 0x439c64b93fc4c6643a281f3302f0e260983e66169e00a63830b10833d55294bae5604c83451106c658263706c6430bc3044632101ac189b19d686170e026190eee0584422b19b822b688d2b481fd0170f870b4d3546a5d849d3231721b71242fff88c649831065605e9a4f941c3828430a292e50fd82b731457dc7c417ecbff27d80b495105293fcbf7ca60c983055f6a25fb4971830f0d)
(br 93
(br 143
(k 6 10 0x230e42c0bc84e4d54a54856390b630840d88644962de273d4405e26dcac2f05c84e52405044e4211cc4dd6044e3ce050f4f1d)
(k 8 11 0x83971072e289072e4fbeb12c2b1ca7ec364d6249763ebf50c7c613c7764418ff696529c80dd8971781602ede5f8d8cab016332f16126dc1a124e40d1261f23a9fb20452e44e18c8920bd25ece4350bd24910160c2d44044c249782f0377544562a46a321a84256939f160bc8907fd26dc46af8153c05398bc376401859863914586399b890be08a4e18e5fc392f010b7028cc581de52b0658caf10c0a931901e30f009c8a282b1b0b0ac0c9ace832510311013b))
(k 7 11 0x14a7218c7409d88c63b4b6e2458ca53901026a24b6784921390742489b7aacbb07a3a39051cd24853c4d0e89a11a1e223a18c761f7c22680f111dbb19e078ec982b390221e3b8a476e2e1c813d9718c83501d88e405ec8c81585a946c2240e441f0589d88058d4301953b)))))
(br 119
(br 113
(k 7 11 0xf4b80fc500dccc40f00d4a229749099a57300f1900ef4c44bd9cc82c585f17eb50c04167ddda1988c948232f81e44bfa4a1c3892044940f69a532c6bf3d1873d7022bfb1e9a828e8f8354917dde0a5a49c0ca30ee7a031a82d280a4b89f3a25dcc97608cf928be083a30f9b30bec252d3a413b5117f4301)
(br 108
(k 6 11 0x6303c04440c2c120526f99d4304b9492465373c018522e9a029b3017f0c73f2e8682268374ebfa1c380ccc90c0d798701e053d1f0090bec44641117631d)
(k 8 11 0x4b863a13ff98693d67857a7dda5e6c3d0df20fed29bcf89a0ed084d017f4b86a3f9bb4c88af43801e313e66ecfe864398c74441e8e8396903c7694a501d0f3d1483d0fa5ef4102c874d0441a07b158c745c7c07cba94922849d8c0098d042f874443d0c27868a5833114a029713002fe1fb212434a5012b52ec62089141a1017a14118c744463005fdc6d21e318f9c857cbc88c6220de5c022fd0c80cebb18170dd91d0e34a4e29404197b92e6fb63390509)))
(br 91
(k 7 10 0x1486eba439d8582a0561f8c088c89e120c8a949c9c614ae80f29150d0e2979f2ec6a1317e744404c45042502c52a51139091dd2a01e8a743fcec38269d01a0ae84a938d8c61b82d280883e5c6da1c73e0a1c84ce8c9d8ee03ff424a1d8e24a2edc52fa20603c14190ed241e1ff02092bf828b5255f13111501)
(br 168
(k 8 12 0x32290a58c02a493e44d9d284e03c5427950fe8820a93d982a18e6c364f3e061ae2ad237092051509110100b2a20da5742a0948a6f97025a40c090260c1df21fd7b12b78c65287ca888692e11166821a696547c03cc73e3a0de7c9cec00888926e12a0206a5271518c31cf8f825b50943fa208d29fd1043fb6620bde7c17c9fe066993f26a22021fda46f285167c0fd84b4234aabd86849c8725d4b8010c879d80124ac6760201d3d63c51f950b)
(br 175
(k 7 13 0x7b3f8780f7b21dfd74340c87854393fd8088a878ec0e43c5414d43f878ec0aa0c157b3f878150f3b5fc80543e7eec0f06bf81e767fb0301072bb1db2c4fa085e243d8c0321e1b164cc39c6c6073aa1d9ab18079d938e45d1d8c8691c938a8180ca80eae80444170e98ce4170e81a6ed043c1a809db1c88009c8483aba15039d)
(k 7 8 0xf053903c345fc80f03190e457bf999baaf0587828085084878912451f66b763b6300d2902404641a808281d0f1220ff3b630721d0a40c640d037650e010503b22092e8720727a0ff013b63e19d)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch333 : ClosedState 0 238 (0x100020c002000000000000000000000000, 0x27c7490410000000000000000000000000) :=
(br 136
(br 119
(br 143
(k 8 11 0x1041108fdc6fb47044579c270041c06f487a9a2a1cd1c410fe49c47071344e6915d7050f41e847ee8e15e7318e9450d20392f48498a7a1f96d0e6399e8a874162382277124035e2a4a0945473318140401c301e761ecba3a09a80abfafe43987f40439f793f203e54cf4701e3549151d450bdef07c97a3a6784edae6123180a1503d0404076492dccf71c03e4c14c60c64a7a0213f32615f202c9a38e807fd8cec9901e0afe27c9889ef3861150249f99309793471d4939)
(br 149
(k 8 12 0x1a4399bfe5c941b80c364e0143937d8c7ee4a8e7608b39fb8df64b2e09c1fdb30dce73efe0279f08d7bf878373786e4e0ddd5ddfc06fbefaf052503e64ed042d044c703f48b31dcebd1d044e1681baf1a6549dfc1199072163493e4892c700f8e4f910c73c7af0ec7f491071c0d07f2c60e25d258e0298c1c9f20380e1ff5d805077f00e0b2e0f414eebfdc94243992e117fc828354d378c73d08b480feb4bb84d112d01a029b87f4779b277f0ee4f3206802d7b9fb831dfe6c441a6fb2515)
(k 8 13 0xcf19974c81f9083af460e03f2a30f490a91ac4cba64832650499270925c25d1dcc1f60e15235890f0e6e3320d504d32e2a0a0930615061410a8182464270a8684773070f3241d248643e671c0c583333b990e60a3b08e1fcb983cb86164a24c41d8249c090b2083fc3d8c03ef40c0e1903486f384a781d0cc54347f0725c128a98e2807f64a2a623f83de87f071905003f2f60f314bc18480608b2a5c5451cb8fe1e370749d9)))
(br 91
(k 8 13 0x43ae8c70821ebb17263714c1fc6bdecb4987e38a84a06eeee2697f019631bc16541ccd929d88e11006111b82b081cc7f3ca81970c32e116f9e6de1e14c0c0dc1f20a3fb3b9b4108237819390e3493b6841a7370eee226eec02ebbce5d04054ab4b0ae8258fe504411112c11f7251a403fb92b6848a60788809bfa4b087fa61845360632ce4716106903e469b35537f84bbe06349dce92d224944414238117f12bea986a1106a3fbdbcbc71501)
(br 168
(br 70
(k 7 12 0x3430c5c38c2539725c721fd3c3764053192e0482509b52081d4931a29ccf81d02444e53c0f01ed2f601da5fd2e1a3e3643f941cf8921e2e9664f8399f0687a4b4bd864b48467eec271284f661386a4ab30fe8346ca48342682926cda42d4945445fc7f1284a1215073079f59a0cb804ec60ff0b0f146fe9218c9c4b41053b01)
(k 7 12 0x1fb03a1fb129065c0a9b26c8e84928d91fc1e4ff2fda0888c227c7d2e0fb643ce4228f80e2e090d0723e2a8459f11150e4242abfa7c968202d20308587f4ec611867c0b0feae8c234bf838081d828d3921c80e0ac2890163032630f32c65ae8322b12031618a891a8c796059f0b07a93690d0c5cb6301c140462b185347fa4c530105391f95))
(k 6 9 0xa2ecfe6601d2513afe71c8c7c0d07c2c0f96888c7dd08dd8ec3c138543c0c878883fb32dd8334100a0e4a0060e0a2099b88ba22fe09dee13d3895fc460f3b01))))
(br 142
(br 96
(br 91
(k 5 10 0x3f6af90901e6cee02150022984daf9a9bc7d07f4813fd0f480a68a8884b3bae817111561)
(k 8 13 0x3ec43a078129b010cf03092eec89a2a0397411cffa163091fcc0d5a8c961f37f0043923e42c1af742079fc9fd85ff76e20017b4d151acc23dd88f88edb7801a0a5fb02c3f64240113765742682a2cb1d90140454030881531808030913454035d0da100c3ac55344d0f110fde98011f075740b0e9349b6781849621a8e8c2114d156f0723e2e8240c0aa987c74608a839011fb1952f1ac18446ec54c70f2c4b1b500ebda5e3d08d6617108e0f511ad34258a872c71761111fab))
(br 76
(br 98
(k 7 11 0x23a60898fac1559816265b82c1b87f4ffa6ff0b775c902cdc9f68a1adc4155b4056fd636822aa35aee9a19ba110e21327f809eea88afac2b450b1ee0f6e228050162401afeb510a67d450a23e66e2d6363a81b8bfdc4cc1866f9b308aae9867aab9986c60160f27ac6b0faaac91a4decc1f0ff46b17ab374cbc3634561)
(k 8 13 0x2e6e91c11951f1848e953b0cc8e229444c111d6228e1ec444c5413f32a18edd4e95f30172aaa960ac03060be0d8fac170ea15b31d44c0aece9d9f32a8a776206edc6b1ba38369c9ac0e58db40654eb6986f2a5e589b415b6ca9767b47b71f1a6fa34d5404d4627ac4421b5adcdc55a41adf4dd4aba97805e1ff7d08e5eea032bca4d8d267cca9bc4711ccf2397ca8da1bfd1d0d2cc93786b7d004d6ff43a766059660226c045f2a6f0046e0dc05850cccd306bd351dd1ae846169135d))
(br 108
(k 8 11 0x39b8d08d86f22a6e3875a8a848a28b7a681fd38a8428b5b78dd399645610d91febe88a47050043a1b4b0dc37014cb4b612f006def752e5c4e541d08a289ac3fa361d3723b788a22a69921449feeb3ac35c48a367e16648de3f0fe897751542c4c1beb002f6309bc7e1fd1846195324fdd4550d85a2821b0aa80236184bc6143c94b0e20217d8de2a879e817d9cf096863f6d0165e17fe1fb7b02f19513f8e5330fc9470d69)
(br 72
(br 98
(br 82
(br 197
(k 6 9 0x18e0b182220d20ecc2b00b070e16069ff4dfe0f8877f131ac1a1ac8c4cffb6a0c24ff0d63f03665f02306089199f938e022d646164fb)
(k 8 13 0x281527c906fe2615854ffa08a5cc72302c1a0bff6a23064fb1463e3f97c0b830502afe26035fc26599189fb13fc1532606cd9f60a9bfcffa08e63919581ad7ae35ee83f9e1527dafe4cf0eaaa2a5082211ebb583f9e08c44549f6fa19f2da15b082c59837c4cfc91dfa460a9acffacfb33c111537fbfe41b8a9ac1505fa07959064186c382311157fc9bfc111fc14b31f2cd2e07f9fc4c15359ff6d40d07b74dd03c830dd78706c0b3708b582fd1ac7f3c1183c446d13fcdc549f6fff))
(k 7 8 0x35c14056f07c0a648ff6872c1af1db46ba110fae162e1aedc6b38d08536d00511d72b0efb6d3a445ac2c6cb305434d60bfe27d888d6e34208837d7870372cdffeff937f8a1d704fdb7df7716b0b4d))
(br 82
(k 7 11 0x1b2cf1cc0856010ddae54390390fe4bff8b2a1cacc66036eb66331fca3db8391af4c3918c7f36e8e00a6ed63183ce6544c6c8987a5e0e5d46b0687aef83050e43c1f35898ef0b098726d1f1fc815ca934da223d67edb8483ed992aeaaa5b9b8261c97adc447503d54098bd6ef6221ac4d6e6efff1d417551b982223f915)
(k 7 10 0x5e0f098720784ede5cc1057cc0f07cef9477b110e43995040bbe6cc7c2f6e7608815f5710eb2a07c04576e76961c5fcb3972044fe84b1f81b33b6f1636e076dd1c08b5ac43b2a11dc45880a7a5e23ac6de5c4b0f7632a12a4ff0e53f60a4bb7110926c04b05b19501131b2320a7622683012f096f7a118c390113b73b0b)))
(br 68
(br 82
(k 8 11 0xb73703ed6017647b1fb71b07f240dcb81f6b0fd8362888fb839a302a9a4bb68087216aa261aedc710f0980fc93f01ff2dc9fee20e1a07dc4950d837b77104fedbd99861aaada0a9de17aa838187d5100c1509552cc368493fed4474c4a88862c11b012223041a0e25c4c7c6ed52c6b068160693fc09858341c6306d9aa86ff11a0c964182aa305918511fb1b3111dea2950881f80c1868dad634ce24f90da1306b1b71beb)
(k 8 13 0x686387ef3db4eb50d3850beacf4c1ac9f21fbeb00087ec9f2831527f88a68069584d11f5809fe4f9b31fb538b587ec13fed4e342360397b9df9da837c846cc67d609e982206544222a1a3aeccd31109a2a1ade077cc11d30c5ee7107d2f01198a86d08a231d6e9f91d475830044c66da760f83bd711eb07c418ce3fe77e697620c96fcf58b8eb110b9f864f5ee823eede3ad2c2e07c77ee1df5b7d8809d91d6963e951b237f713c7ad9eb6f046dc743b0ec9fe0d030b))
(k 6 9 0x441b3f0b044720f04461871e3061e7e1a00f33b71f19f6608a1c5ab487869fe98b1b70f7625e0e9a40c70c2f5fdd0bd6c47c7d05f2aea1c5d6cc17833b4b))))))
(br 139
(br 148
(br 144
(k 5 8 0x394627f832f47ce503fb897f5a6a405870f07e0a1900531b70d2a10502e4a69093fbdd9)
(k 8 14 0x1430028602db8418288c94fc5fe2f43e0125db1fc34c186183774b0167e418ac46e554db92aa8094fe0edc3e04a7e1fb59fe0c04104bb771be7e4b076e00a7f077a238f8fe419f958fe024948c3f0ee72929fcf8eeff0603361fedc0fc260cfea92b2cc0555cc05a8e9fb050945c15431068200a7fca4a198864ae60b83f2505bd9b0fc430ff84a16aa1e2de0cb70f06d87fd064a620c7166cac73628f807fdc24a3fd0a36e961f955a428cda8c0904b16739bbb430163))
(br 94
(k 8 11 0x881ac434ae932767a0243b9b0103cba0084ec84b22894040d22ec833015d0a24a0d0255109331fdb6f0b4660ccac5c3fd9546499b4ca92a3e8c5336fe9fec0fe52a9d80fbe8883a1a43c77622581d0f7d11450d6229b26c1fe16be936668e319860618f0c159da5b69284db80a08b491422a68555fd9920ac3320627b1139b59964e4a1a43c75078d67509c3e0d14779900582f70d5accb272507f87b92b5be80107e497a6c828c969d787134c969dd04a6ad61dc14cb6927333f)
(br 82
(br 119
(k 7 11 0x4f8c41e5e8fc3e1a18dd414e7fee4aa21551cf725311fc829fdcaa7e4a1f834830f4567e8120fd862224a8fc1f937619264d98fa58d5090d05496a43f0f809270d12a3e115d43c54de8fca91f0d0fd84d4700654a73fc933)
(k 8 12 0xc7acf5dd902fe92888a8c95d6786655088aca8562eb081883df5546592888aa1875550886307d822c93fe88c08c187a28556d06d155fc83fe224a104ab660d15455a71962acf11250ea0f5533f241183f3c0f153588a299e1962a2b111569c943a83d55923590656c91145a7f8da07c8f3c3aaa8234511151af8467a28aa4a678cb2503d1454457d9fafa6480f0fdb25b4c95f333f))
(br 76
(k 7 11 0xfc1f1f828d5adc7c20b09fcdb98760ed0c1d87c3f71fd8127b18e25d0e2c2273fc90b195ab2c48217b70861588c48a8db6f142c286bb521934266358db767f11c46dc28a0ac6ac550865a222a056a2de008510171006850d7400b6dbc19d8896dc26d4d9629b2c94050cec4104454648bfc2335e98466b45613f7d)
(br 70
(k 8 13 0xf6c845492b0901e1a03c14b40d106cf6c25bdacc47d86d58f81a0fa5a223d86878a803495edc46c8f7b64a2218cfa118307c35457407e7c940e828782ac7ddfa5d9f00a4a069687d08c99f358c99f27208ab9f35d0801092e827ab1f71bb012f987834543e1043dc40b53f60aa19ab241f0da17f0d4c6005b2bae20a847db06a8f563e5992c1abb6aa227c3c0f633b104086e2daa7270e2da124a1933e6bdd208096dcf4d114f3c9613f33)
(k 6 8 0xa8762e808023b610ec550c2558854760ed8c710d09b708376035441d13906ed742a1390451b11fab))))))
(br 94
(br 98
(k 7 11 0x2287c1366c69376b010088da549b36370106ef48d88a9b36c1ef2b09411415bac3010f9bec2be49704d4128f8250fc87167f95848ee27fbac31f5b3fc04098f82889cd87c0418c0446260708a360492be95fb8451bc16d)
(br 70
(k 7 10 0x56b1ad522e8279453829b9789e0c6765d134244db4ac514b8d6028942b1ec15ac4c02ca805e59b2f3b01b9b2b03fb37055d025e53d057cb36120219bdc39a9152f6bb094563da5a8ed8da649c897a92c4da369bfbcf893bb4b8b17d514f3ac02bda8cdf61a8dca36df701131f)
(k 7 9 0x3041cb184fd1746b3b3705010147709cc67a6d391f0040d80869458ffbd8511dd9ba87b319d81f6d69772b29d8209bf71ff82808d63b25faa7376095af813809e8dc13874f470d383617e809bf781fdd3959820f87e437053509c1d877ac77273d392f)))
(br 148
(k 7 14 0x3b882772ff877330152a434b00aee5ff6b00bf44e5c2e8d9a69a1a928292e12b7835253fa304b7737430251ff8281ff97d1818086f251a44aaa723b8ee27c92906016cc0595011b03b4134a59bb5be801f736860510e8c040f828bb9b13c0a2a369ba187e1f92e3f6f2593e42d95086e23f77356b7307e2a02854bc5f1fc1434b580aff06020fe0cd67f2b0d)
(br 82
(k 8 12 0xfbdc2efbaf83e266f04a12fb8aa18369ad141b4e1dc946b45113f08a2a008a2971517e82a37051147c0d0ac36c980a8a5c3de4c3ea2976b1367e80095c9814015d00a0237077f722b580a02222a0e4bc6b131f1fc80a0369cfc1c8f8721d0e4391d5097ec3ff2d98297877010ac1b1b80cf8390fe8561afe648741b4732a3eeed62666054e41c978d60a9c89b7812888aa1d48089f80893fcf4496f1f8280aa8f95b50c041b81fef6f08aef113f050550dac1dc54f6226339bb)
(br 76
(k 7 13 0x6e0a03011c83e0f814bfe02b9b25ac390e62a0dca90daea4378fc0fc54d5ae0a1f9583f9b431b45101f67615a302a3ff05030a22bc31752c550289a562aa18a888096237d084458888a86fb1219d9c8156f0017115430dc711f0eabe053b4104c098dca8a92f09b7827f8082a4a37435d00a36433f6b7d)
(k 7 10 0xba56008f8b551d300fd0cfbd8392b0241654bc50898416b1c8f8eeac00575c47603456850c0d41406020ad440515bf86856068a8c6c91f18cece4c90392f1f0ab1ff8fa3ecd40d8fd983e0fd58eb582a1f41131cf8f854e401454bc341799256ba034b44f01a5e0a4a2a1b4acc9391f6ba96f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch368 : ClosedState 0 238 (0x100020c000000000000000000000000000, 0x27c7490412000000000000000000000000) :=
(br 94
(br 139
(br 98
(br 80
(k 7 11 0x4306b4e0a7a5ab9643022466a87ec244357cb59d214e58230d246833783ea84800e46532baa14829d50a5bc1c250fdc32f550c9c17d853c13d658013d1ee8a27fd2af2534e024a50c531e5820027ff239b2903f60f8bec534707fa0ff47c04f4d4833b81e1fb0e919e503b9ffc67a7051fe23853b38a1bc7c6f79051b22fb3781e6322fb07ff88a32905f6320e0df34e697d0f231739)
(br 72
(k 6 9 0x83474d17308530ba68231761870ca4611c187bbb991126a119499b580f3d01ebff830a41e467702fb230462fb11693909b1ef48a61194eaa680d056127)
(br 144
(k 6 8 0x28e434a3884217924db23d878299845e59399669470dfe05c3ca2bff210736438a3984ac37485c47123c186195c90f65)
(k 8 12 0x118123d3087812579e812016129dd80a3d044d7776165071dd4709bba47691aa094708fae391e41265dd1721085dc4703080b8938294347cb00161717714e3251df4a4096da9982091b5e45c845fe0f4c3ca2920c46d2046c94727dbcc348a48d4484149c90c6d38a9d85dfaccc185744438b080ec9550c2e25501fb712af593e582979608523dcb038eebc8bfc7127f8b90861dd22cf2da1c89c9b430631afc55fe0669c1f7d24361017799))))
(br 119
(br 93
(k 8 12 0x1941ff494c5a4233b062096a685ec1e98b4a6dcc24af55e2e4c88ef23258984612b03fe0eaa9b0f12427dde8013daf056aac205cac0bfa562e961dc501ef60383da42b3b1144a5e8b85f61fb15f21705ef42fb2fe8cb18c53d00c030101fb3681de8836b17d8c8633d0562fb4918d6a15b7de8935e24774961dc508b67f9b6f46b17d8c8b83fb1ccc32bd703c0d84444c88c07ffa40f931258c82504a662ff1e83e4be449222d07fee801bd3a47d2d44310fb58470303fed219832622301fee7761cc5f97d9ffc690ff84a694b510729)
(br 108
(k 8 11 0x9b29618b1cb174301445fa03aa52015abba7a09fa044ad275c0ccade4070ccac149165dd174d3240fed8b44266f4990167f88895cb03e2db40783b0d8a7a3588b0fe48bbd19c3170308bd2cb11d626a05fa2fb1e6f4c9329e64f0cc53d36cde3d326c4222e3a08857920af2422468cc3ffba05c7a9b710ac8d9911114f22fb0ee266ec45e7760c33044b6c46b889af9637daf9611044113d3dd553fa5ff114d711c31a42234a2dd8e29b09d541d11030f61)
(k 8 12 0x3ce6010306b351d0770c641e5342503bb006dd2351290253feb4852264843eec2907a88b81103fa43ac20d67a9a1eb14751c0af5c5115eea69ba4b35b081183f9e4c12b48c7238a3a2e3e0e83183c74af0319c31e82aa287b0843c30e23a4d3d47007ef2c5fa088d41f23d0306a323d1d006aa11619508cc32589623121acc40efa0763455450ca3b221e24664332b0aa8a910f63173b)))
(br 91
(br 138
(k 6 9 0x3c196330ca606b255dbea9cd80803c62ba022b5506fb2541f202319583ed841701e6301f2020fb61005017d5379)
(k 8 14 0x2eca209b01297134a38c34d808be3905101211a51c28af92839482e009441c2382d465ee84970c3de4246b13352561b4ac650117e9622ab082852308c3960376158e6022905c6105de45fe00c683a5a1e2c458958045fa1b40c3f0c35b0a5875ec002ef861779148995504b01770bcdb0ddb89620f0098441b78c6eef25d94806d8b7da89b0100919c326c5de42b01e6d8412de5dd6252e2a230c020494b68955561695d))
(br 84
(k 8 12 0x1a6bcf4a602389481e010674e25295100f79094a6ec1e6f76425266ec3d445c1d074333283da40d21e7a6776134a44d0e9ea886638dd8293351db471ba1d0f3481e8e87dd8332b2c52c6d0a43fc46f1cc3f85445c7c492382e0bee8743c00838749607d8c0f9e45c3c53bb760bec17da3896da459e9a2bed201a255ffafec25070ffe2b332d4e296094f4522c47a6eb6d48e3822fe20035e7a3c81fbc1170043ea61e80d120f4bfa9507a724bb52529e13649915de81c3d05cddbbc10f5f5109)
(br 70
(k 8 11 0xa6a13645c0f5103c2b5e83dec1493e5441280b647b9294dd8480440c04f40ce8422f605bba9a1681876ec29c1a8bcae8079e808116b07bc801cd8b81e7bb276548fa1e9f00115d08281d8d0f01ee20d6c28a0e8efd3925a11f08b6212ea444a919d0aebd8dd8307c9f607a87cc1f0757441a2a4425c6ec14c891c0d0020e663e58867ee2c7ae440a41ed494245892ccc2c7ac243403915d51db)
(k 7 12 0xd37614a88f26c9e8b8139e8006875d8a7bb2629d217190054de40c3aba012d794cf40c0401874f42fb207d015303793b07a0230dae8a1704495e5b20c4a37a0f019a41fec57864b252909))))))
(br 142
(br 98
(br 72
(k 7 11 0xe9028c30db3f5a46903d4d0db59023d349c829a8c3438e5a405349a8836195861dbb49cf4b181b6d25414610da464da39589eb34a846971849317d93e52a0ad7ae03cda378609fe0fe9bfd6a1bfc2b6d69391709b0e20c1460a7a8c56da4bb0c1b81609ab581a004f41f81351b88e6d693953)
(br 144
(k 7 11 0x28886aa3a8535b1ac6fadc427d96a5fb688d60b8dfe4fd89fe0d60a361717feb883170a60a3583c5c9ffbae2422a934d213eca242268a2d3ee04ff0bfbba2e9a05f5dba42e28e288a3ea3aa0cefd1c506389997eca20a05e1c02c38c35510bbec1f295042e247510fc9)
(br 48
(k 8 11 0x1de0ac6c9f24708935472304389350516b051b770720a530e50f24079ff4d1972cc084ffa6ff18d465d1c631ac53dd9310d1c1a58cd6448d2c6a24f90177131bc4307bae0a224383c871c82aa98610c453459aa8445ff9ab4a383611fa58c6b18ce4d443b1b254c84e739c309bfda58c87144050c875198d4c63002c64fb18d444c158058cec0d9a802863a8058c06f75d4d60153057783)
(k 7 11 0xd414cd40f175b0070ffa88d87f5748e007ee8b87fdc48429ee9ba0a6da03eaeea89084f5102fd4302faec30fe8191729ee87fdc5dc0df4841bb8d81f51c917a98771b0e25fb07d47245c12e2eaa4205c85ee26cba381cf4b18b62d8da983e2eee264ff))))
(br 91
(br 108
(k 8 11 0x191788e56134685e1785f2e9607064ea34d98b43d5f5ec34ac3d9585b2ed7161ade52e0e86b47076c56c1c52dacdcbc27be8a217e8eecc5a330f57d7b1eafaa21a56a6318561a056a6b629985dcdc38b0aec61ef1d445ad984670c34998f31a8e1f0e08ef61a06819978dfb838c30e289925ad61587d2b5328c0d2b19012320242fd515315b185882555e46e06dc4773603fad2468b5c56d7f0c753791c13f4c317fb8bb89518c5fa3582b0e58aad21a20a1fd1b4b01)
(br 138
(k 6 10 0xc34b7595936064c355895b0183002fa897521ca600844330f004158bedc07018363eb3ac3e8022633b132c791183f74b10e1e38c644b53018d47)
(br 148
(k 7 10 0x107a21701a4b715b0374b5b34bb92e0081ea22dcb82e8ff17f8c600dd863e197832d02f63130bcb42d0e32f2d97a106406fb81deb16c08b7865e718bb88351c7d6aa322dfac0d4b2f6947)
(k 8 12 0x610328e0651c070c23a48e8934f2252422fbf0c422d1987106ea309582f0d01a56966b8b1ac5e1b12d84042d12a8e2851cb47447069a717d86e5417774b53025f5b7d1e9c0d0346ecfd5338c5c0f6187050225b8b2ec2fb8305f61b2d9d64b16888083ac454d2c436245801d54a9d2952f17d8e3190041de32f8138c5c1c5e5c64f9002cfd9553471a418c7fd9737f8aaf612c4b83f70236297eb51471315437f5909c61d033163bda4070d1c1d2d0f09))))
(br 119
(br 151
(k 7 11 0x12d224b8349a8ec190696914724428e283f45607b8a2f1d470742be70ad241d1c8af145c7c158b82e07e8ad144a8e86e440307c41a5978ea39d89608c970613210d234a5c1869eb130e4061d8d471b41d0bd7c56728a369c60a0d95c88485e388eb66002d2974b1325e341fa0c9361e0c808090dc897af823a5be8471d912b5d)
(br 157
(k 7 10 0x19978dc08b24747c178bec0f9221ed2022321f1b8601b0ad90e288743c5b0e8612db89983b1b920e9bae8030e888178f8e80f24240fad82b146247c444deb922a21d23522221e418240ead8782b871476574511fc917)
(br 163
(k 7 12 0xd603af80e0203c595e116b7aa2fb26e0425c5e0e1f47135744d10ad9e8b19507bb2ba778a3ba2bc33de966b5b1b3511ce9090b632011473b27e9c3425fb23c4f427898891b920484bb195254d46c7c74191264fd057ba4bc50b72633b21464c11bd9c4bbf101cafb1ae4c9fa13e70727a24ce26a3a2bc51f0b7aedd057ca134b8b17)
(k 7 10 0x6c0e3b076a12fd9076570e023be88bff49fa06df4c923fe8e84078886c4c7c07458043b07da12fd905e6ec9871d5f0bb16038f22d83e42fd16e8f0c040965e77b238c5b110f00f715dc9871d03c1df18d164a39af64acc9324c203f22fde30f871719))))
(br 84
(br 93
(k 7 13 0x3a40d05471d0de58a3868b147eb3905ba213fc09c1f59065ade0366313831683f92976a1980fa58bd88f107868cf2775442d0535113031bda989a5ee88a0e80a5e5acfb9705c369ae880d551a8050d25e4a386a13c743c362594db4f5a4bb0751c6c86aec13ff743a8e0a05f042886ee87a3a1e069ae5da5e0c8e5a4b0771)
(k 8 12 0x18c0bff74f2da7180bb27a289b2d2069365ae202f365a1697883632589cba387a0d86e751d053182b04d45d44b89b5a98971324c6904c7414c67a1a86e38f39d6ea4f1d2f0724bb3144cc3dcb89a9a38724b0de8eb511ccfb97075c4b407b89ec44f0a89986d6905367d9ff4f72e0d83cc6a2262e3e05c12c5f66a12d7fe2e7fb0506aa6098283d3cf50707229f58981e5b2e258aaa60354c0c0d8980d4f03a8853139717dd14c0682b581bba0f207191701e03a88682f0f05c64b4175c0b8286a17074b715b))
(br 70
(br 175
(k 7 11 0x1221211d5455a13889105468780213079818d0f091eb52330786b790bc027b42baf67181fb20197e4a61b81e7a0e84801830044c6b915b05bb04fb2b0785613244d72d0f0905a1e0e00a56a606c5c6b03d95d510bc0bef8c0f5b1900e5ff16c0f890bf60f1383013b)
(br 168
(k 7 13 0x47eb2eee81f67d93eeec16facab220e49bd62daaa3cb81ac0301050c377ca38487c4542aa0ba84005ae84251435d0aebd807044251c0363e2e1a848a6b72224413060354c2e0b88d881f639747eb06cb6b1b524477dd03fb6abaa20c811051d60b2a17fd068a04954b1eb47013b)
(k 8 11 0x5a1e1143c2d228b696bae2009ac11c8ad92248c69220a46848781d2b00ae8d63f42f60387d7b81cb5ba7fd01d472d24777cc41a281d612d71bb22c390cba49201ab70e3906c915b6b053503be9e722c0974b1be9160a063db841a077b2358ff38f664f090e320d051fe81a7d738d9193eb9c3f2630cc87190682a58e8916b24472061d05b7b0d090740229ecd3c3eafec28d9ddb58f95219d081bb8bedd90fd13e4bb2ff8068e95faa8ae9c6013b532f)))
(br 63
(br 175
(k 7 11 0x1e43c03d6c0cbc5d175ac3b2b8730417d083b2fa71d03b1fe9f407692f031ecdfd0682f3b75046076b030f437c20187a2f120bb2204bc69630123b390f4bad6168381808ea6b0d46bd5011d40213090510d0ddacbc5150a9cac2b015d14e13013b53)
(k 8 12 0x7fab612d6e9c2fb08c8e698116c6c8b030320c832ffda10ee9f640add69c1ba5dd4147c748b6303a7a06d2c06648f4d23ab606ab7162b1f4e5bb055d00a0276458a34e39b58047d4c170bd4c730372f6b0bc054c7c3302d9a97cbc580dd6dacbd4c1ccf64606e4e5c1b536b1f03207731265e1b3505b834b05b190dbd8555b836b00622351b9ca9808280e530783f93091a092ec48bb07730e54c04730e4a201531f6313))
(k 7 11 0x103e441b8e80d631e40a020b43f640c1cd3839453508a72061d3b06ed2327ac1e3a3e8e1a4d69a1b00ad9071b23fd6b0302b6bf3837e70fc98c0a3e3a074f46e074f47f62b0dcd4f2a6ba0d83912c46c44b12f446c4b68b49a819032f6226a4d0f5a4259df626a36a622829f093cf444363a0d7c60a1c8efe3308283ec34808d205e3890220a03a0a8fde9bd90309)))))))
(br 91
(br 138
(k 7 10 0x9c0c1d0140bb0818991fc848cb18b72641f424679871d475975304436f100a03fc8cdf62b52409e5d4c15bfade14dbfa1b1c8364e063bb2c26d7c1c6c3b8381fec207227ad1311a9b1861b34a83c25369858c2535012c600c9e546c4b111901)
(br 108
(k 7 12 0x6c9c0532a90064e008c98809d7c043c0106a655209c5fe27f88e870e9aab5275ff802033cab70e1fd0f7b7118c520271303e89dec2362589f246202368c61fd16cc2aa077251c3da4079c31e49c3c662c2b48e962b7c4264e0557b0ff87e18c808020049c0c5b0da2e03791953027a24709fd1d70708301cb07f256a0deda52c471d1060fb20ccb01cff88a17b13276397)
(br 148
(k 7 10 0x6118f8ca92918c040ffbc68e1e54823fb92cf82af1a38295f250f0193180cfaa4471c6be4a1e1ff69036f1f307f2f32515a1483ec5cb65a1967fd13f60f38c5ff3ef3a100c37f83a2ff1fc935e6cfb029b7f50142963e3714797)
(k 7 10 0x2aea80c38cf8c5a49914d5a04d2ca1389380cf800d09398bd853190e80bfe85541b78b893cb8971246906a5c649e2c38bc8945a0bec71791a44b2a4e020716f276101ff7122da70e1c3c4708ef597190f2a6e31d38ce4258b714a3b48a125b59f0941bfd42f6ab2e261a51c9711da49471b18e85575a38632925390f09))))
(br 119
(br 138
(k 7 11 0x19878f97c079182fb8c3f0c04643e838723e0c80c04143915bce3a2b4743c8edea1c3901fce3cde8ed78b8bfd01c2fb41de80507011b09c0e1d00ff0bfeb41fce3cc3b0866ad438363099636064e0fe46acb11c4708c7f447e704bc8ee2803ad00fb230e40f7b265dd1427225ecee060907f865c4d683cc40f1a20ff995f1963)
(br 146
(k 7 9 0x373070c96f1f1d03e3a0b9c81d2430ae98a07f98aba3c848e84a1f393cc29398fe401025ccf41d8c8b009160a318b61d11ce43c1cb1828482ed912461637b1243f90c692f786318eae8c600b98022907f2c7c605fa9f0f8b0719)
(br 186
(k 7 10 0x720158c74242703226c6229c43b32ba1bc66922440ff271c8270ec63e01423491f0cc0733520c8740ca383607d9a41955a100272120a01b03692708b490040c0563bd195d310e41c9e58c740cc5a64030143ad8628eb18b61d870043a49a2e1c44458c9c6021849d8c0187695d13ed507e4669221ccc0ff631f0f)
(br 82
(k 7 11 0x5d0f9d41f07c044c318f83749070ff8018098c4c0a51df47a87f487cbdd1d9f60e7fd01ea41f17d8c4fead48708f0e3e8b3e18e1dc409c3f6aaeb04eaa45b504f6a2a9ca8e4587fb882fffdd1c438fa2cf87fc00f8c04293083bc60e0283f23e0257d8cffa1e1c8f55d0643c09458387fc490292209065743c07fe05f59f13fea1e0524a13060e7fd31)
(k 7 9 0xba66248380f5218c746314839882d4901d8c2d8089d0e07190c6f231e28e878ba20d8c02264cd48c43918e1c3c00a498c460fd483a00c6574c400802be1d1908eb672318f49b0e1e1ff11)))))
(br 70
(k 8 13 0x2009ea1aba03fa012020a008fd09988f6c09d741ff5a11336ea45d168aa462a9743fa1c8c63a45a1c03015b18c00b1898fd085b87138c619068e88b0d00afb88787182a389e3e004156c5b23812470fe8b647a105c0ea875c25167c5ff84f4204a2bdcb87d01fe251391a0c0400c9c043c6301fc632138f50fea87dc9707a2cf80ff0282ccffa09d15ed4c165c1ca48250c2aa4e0ff630f01133b)
(br 175
(k 7 10 0x1e7c07311b21200ad879281f921ca1c2e80aa4620098c3da4bf6009740ea901cc41e4640409630f0ff8010f0720a131e401390e8784802995483262138743d75ecd9036c60364f8a1903013b)
(k 7 11 0x1981ff631f09c630ff80cf8c655228781f0a43ec60c8390963019f10ec61e220f82982839092eb18081f9198a6c63f3e004641ec04cd8c3da407b0ca9ea80c1403e4720ff0724aa6c6020cd4c53631f3b112025314c06cb61953d50b6ef39a981808286ff1d80bae1d8e73e7a4f87dd4270a6051f0d472128a4588927015d7b6397)))))))
(br 136
(br 96
(br 74
(k 6 8 0x828718f760b8650424a11c97613f43fba1410f05262719ea5246049bc195fe1c53421e328cb420f1ab5e0f0ff8a1d537877e82b2bf8813fd0805c71fd82547d98efa4709bb0115)
(br 146
(k 6 9 0xba5b20401a1052020e0601c04e414b082a1a0a41c2915390244a0a7362907032ec39015858d0407840cc580a0a8c8088219175858c2087854630729b7)
(br 66
(k 8 12 0x4e0901a1d090f01a1e4b264749d275d0a41284e38ee022a15e022a2a6b427d0808385b4381f0c2a1d37c1d17f8b7e60d7bc9b4fc87f407e6b4075f0da10f0ff86a3700a826f91d40d8fdd480f03db80de21b4345ff03fd53f60ff0042a184dc140307772dc01e7d4c152080fbca4b735054290702a6233064661ebf909e1f90ff994368400d980f3e1289c0e1adefe0b8023087ae8016118ede6c054071c00e1db9a84153056dc016137bb)
(k 7 11 0x170039bf3410836fa21b40637ccf86a0781ca7cc004540e3fb0186b78120049c3aba0346a02097d4a45407f4150d090f02e0e258480af9b6c4ccfb1808de0ff85f019f0f9b08e1e12809add80200cf87880a1e7c3c0701c250f0541f363c41c5ff3e71bbc3fe52238251fdcf83fe6a09dbc5b052190703470022a070a432330f250d7fa1))))
(br 108
(br 92
(k 8 13 0x3183e2c7929196122d2e539e4a4343c878a71c509a4c40d870158c1db788b5f690f005ad0ad0cc833153c94db8061be6cc036891f268cfcb84eaaf99d8f65df98ec4b9be576e29600ecc7f7100f9f7f3b6f04b03951242da4b7e5ec550df2017dbdd987f555fc6dc9344034b61d73440a8180fed9dbbf9a29dc95f69017daad389f2909b2504050c2c7373a298a64ff2dca7d2360a818aaa5b08a615063e927e465841b6d9503a101)
(k 7 9 0x1feb78080ab08086ff0547f76ee20e8070127e66ec14db80e02fe0089fbb9971792dc7f0df24b97014100114e4b1d2c07f40aaa86f459202060a51c00aaa75fc25c66741d47c918c3d8db252c0fe838362915d1b769))
(br 99
(br 78
(k 7 11 0x19214cf844877194c150b81e43c3eeeca604496b68414631488e4d94976ef610f14c110b36f1fea872584ec110a1bb2523cdb545404290a78c47088a818966f8882925c5fe3f909b3b34cf8457c010798dd51c110a41d17f8fe4175f0c696df752509)
(br 82
(k 6 8 0x4a351fdc671afaa8297f0078c010070ca63d94928484e2524ca65fd094d469caad40feb1101e67ed7829bea3ea8d7a130c0e8c12e1b549561015515)
(k 7 13 0x7f71d08de9708fd03a11518c25d0e49d8659bfc2917a125c9f75897b538c14df62fd4d080107ef81f6a22120010f956f019cf94f98068794801cf94f992adf557b0526f901ff3306a1ff0107c8a63303fe032aff4200f7f6fb5142620fdf111525437cfb8c9b54b019afbf824099f37c86a96eba10016f01a85fc37da848884d81f08223fd83ec0e0320392117ff33b25)))
(k 7 10 0x2dcb6026ca470115254038552c345b166022b6e4e0936f160547f63f87f4971dd38921dbbb084405041d4390e1e18e3225c644d2c31db8e848c7550eb8e12638e8c30e763ce5c0df99d80febcf0c97420e01fe67fa12d41a1c6360253050a161870bf42021eb65b8a78e4a8a6065b0e2be7993fc53a11b013b2779))))
(br 98
(br 142
(k 6 9 0x438e46b2dc16fb8e67604642d1c8b81e6b0b41891959cb09960b53f2936d34c012d110bba62d7d078472b0d15)
(br 148
(k 8 11 0x27167968e079e6cb29251841581ff019f05c4a1ebff6332c0adb87167f85bcada4baa3084baad239802521c57638d08ffe5266418e2390c3ee279f4fe83fac6ee15819791589b9f065ac05cc2b104325db080b193e0c98a640ff81ff93e41ff9f28dac04a41ac098423290943fa104b4009992f987ef8732905c520a67c150ace43c1194b592f282717f8d65a005ac14f2f992dd83fd808e5250fe82df30cc0f2d9fa1a3004170a82fe60787f6dc01a70f21e0aa2cac15016d5d6f)
(k 7 11 0x208c86f6b83004721bc045494004d46f11152d00f0a8c98f4c12baa355541195091915250309be554220214808aa848a92ddb49963ade64a7238871a19d1b5e60fee74719b2527015055bfe3fd0d6539b0fe809e46d09410954e408042ada53af84e15b7690a42fd1d8139066c2a0229d044ef3762dcd439c9057733)))
(br 107
(k 7 13 0xc706a2ba0ac29010ac026f9511c6a5dc5da592610dd8782fd002ee4bbb0258bf67c1ef61be4014bbb710526f90a5bc0120c3b80b894a5a8ae81e31a59d99821078c8ec3081817e959be64f5998560f0db10ccbba10c202e2eebaca0083c627f01e650940f2dd53104b523fa6402ee0796ddd082b633b07)
(br 96
(k 7 10 0x46351bc445415174a107d25d509156fa90c2ba15184149a8abb8f37f021250f0916e4aba0483fb04a880d251ad08ab7998615d13a6a4e83c3436984044455940f005746f7f0250f01017a31894865310d7fa109442009321fb630ac34078a812150135063de00a88a1a37f297107)
(k 8 11 0x36b8ad42b12c9b5f2699b789a019b6843b0c602291fc802be960e4a03c254b15054010052c291507db69a2144a496dda406a883b27f8024a0080d2ccc658630125710edbc3180d0838c94b32401bb0c60632406ec0fd99dbba80a155f692708212848c81fd928b81218c970d36020399203809db08d2287cc0bd0bb839489f91a4ee3d544117521df0845c004ffaaa18606be1d955ddf407b482b6fdb51d485094f99dc51aec3d7c1c148a3296fff78950f033d2cb291ff81a292b33251539))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch428 : ClosedState 0 238 (0x80028c000000000000000000000000000, 0x37c7010000000000000000000000000000) :=
(br 140
(br 139
(br 153
(k 8 12 0x21506c48509face0823f99b0fd88b8116710411170ce979f634a12222b3b1118e8b12d4288a853f05ccf22116cc3dc5114d052cd27051b19b1fc851cd0cf0ba2336c428a4b359e6fd40f0a28fff7509368161e685a4291ffeea1249879a1f903c0f592b8118566b7e43defa3cf15d1a2e9649c67cd0513dc5234ae465a088af06270ea62b30b12061891a9b0f135ce3a9f6243495108899b0367143361b504fc2cf39b52a3e146542e8830b36060812d85416d891109)
(k 7 12 0xf2b11f2a917a5201ef714c55eba80b40e14a43e8c29629585ec1d2a498809bd0240892c26f69432d1948bda3013460e5ea4867092bc55124c5da302f95dd1852578a027154a924625e5f21ac279c358970907bd1703da59a86a11539b7844d8ae6a22a736abfef6941f248a70ee6dec987e0926a123e0fabc28ae85f23f0fbdb3b3403b587c1a85c24bda53f7dc54f))
(br 134
(k 7 11 0x184832d7a79e87e0acaf4f21091703e3b4a07d070915c8d3c095787e10848b8134a2948c210908ebc6c7c232bbd00e3e17d7413c68667e460a55d8da91f1f4b2199f83a7851652bc50cc235787046661883f160be48d5c1bb34c41c09a78aea22b87e2f923652f)
(br 104
(br 143
(k 7 11 0x3387d17b111e42673705f63693e3c4f1f4274fda4a3c11692af9e11953cbf0c0a26fca7a7ecb4b167175b05b4f034ce2f2604665e1810d465c34f2f2c42baff512471e3a2c43ae115d5fe0e87fe13d7fa3fd47d80f5f7a046afc24093ebcbc45a081c2c41fe9633a2df4655751491b)
(k 8 12 0x5e924288c2ce85ed7651330ad47db38f55b04e462100f359ecd5c8526d9eb608d5c11c4a8b3a4c7807fb386e09decb15167330dea2ca23c9e35748901ff665910f130a069eb360376acf9e47c49988b11b38cd9324d1e4f9cf21c854158fa820a6c28dc4900fdb38f6789573b23c9e23ebc23c0eb4a4159467c9e3f9d123c628bec8f9b6ff91e1b86f1401c7d98fe73c3b0aca33e0ee1516ae62a6cfaaf4ff519a6207fa813dc54285a5d652f07))
(br 144
(k 7 9 0x4a9c4f17a3c0d9c0790e7e59218510e291ff8ad3b02f7b719fb34b167ce1640d165e19ca4852b3b24cfa0bf6b456d9856b3d98883a425e3e006463a2243f217cf817ea7be912931bec4d0fc8b25f9adb38f57)
(br 154
(k 8 13 0xba242d6c407ea29dd98493b8b670923e0787d94248bc3c491f8b2d05a0f46a081f2db10ed9c310768a82370a025244f24c98a40930adffcf19a8fb17e526e719aef47d8676fcc98bf35a168cf0a1f9f5013b3a49190659b3898f00e8b11e6817bde47cd9b3e69388a4166c29165a5e062261c4f046bfd491b07fea29cfef4668e83a07e8b86c7e4c2b22c475a5227d3fa40f085bcd4f145949f2047c1f161247c3dc1a1c5f2465e24a146708707e9bd9d248c4387e96f61b99c8c1b93f67c67cdb38f21)
(k 7 11 0x43a491eb219df40f6519c1e16a5a96fa0ea20380f1e3d8cf5e23dec3383d78fe744856692650c7cd87d5119d643fbea126bd262bc5f20f5ee29ce33145263e242c9441c16ad85a12ca5e0f88c514491e7e0d837268f1f331641ba90131ea29228816e2a89640c1f8be49f05a1ffbea8a58493e5927cfe141c171452428a587eb38a12ecc0f2d39c59af132f65214f))))))
(br 136
(br 154
(br 104
(k 7 10 0x641967033d6868c84611867d4a41c0085c37263e14ece4100acf2a00436cf6b2601c14db01193b19c6e20bdd429a20a3fca938c1c1444ed953ca026387433e98cf67b54d1bcb48c16ae45c1f5bb38f)
(br 100
(k 7 10 0x41090762d6719c379e31d9d64a50dd17c1206959c39a3e0407fa0ed4250444170b53d4d33cbd0717b9b1e4e8209c6c03f1c78488f0c8020902afc08bd290c9a91e831131eb38e19e4eaa5ae981acdd1076703)
(br 92
(k 6 9 0x334cd63b681318848138e07e2c0fad95ace0a08ba3eae305b6fad1f090d4b0e38f090c444ca874359c89679680a4eb3d9c8f5bcd03)
(k 8 12 0x1725ce68b201504b959f51729659830b79a1db4ee4051060205e514a0ef83f420e691e260eb1c47c4c1864edd43704ae435ade69189e03c580e0a01c071c0500a3246c7007bda519a32a5e51480d39a203dc89d08f3e242f41c8c9d05f5cd31c321071202faaa9d504df00a332a0d4bfe0fbd07c1030645217313ca5ff08b13060998e76ea22ce1b74e1f36dfc1c230fe83e0fef8ce465ff0dece2da58fe23c716c8a23d9e0fbe07ea19c64038f064036dc7ca81903832222623b5752d))))
(br 168
(br 134
(k 7 11 0x62a9c8c09d14340e019194a732bd5a89c53105007175be9414053117f266e286f4e668191823ec244d138cc0b9808ca17a122e1baf03a4e174da11af09930fa0e321287d1f7709fa3a138020d0904576bc0f4a00f7a00a5802235e199d294069381a01451fc8b2fa656f4f)
(br 144
(k 7 13 0x14a4a028b202ce2d874076f2d03a32293074c0249c16d559a4f0f9b30e8ba25e3c24b5bc148081405097c3270119027b30fc9120fc87f20b1f2a066697413d08135e070521957f8bec3493d98767407f366070503dd98fe65d3c0740fdb3978f6f019013316401977306c9719052240203b272e0b1f2a9633a6c4a052e61e8fcf19e1e07bd8ec64114261564471d11)
(k 7 12 0x4781e73191fccb9940ce08b4193707d0701d05be947738c9c8f4eac8a903c78a45993fc6aaff1fe804ac89ecd3a95d502caf9fc271413c4c7c08966087f42de19288fc3e319030953ad3174a59b1dc94a91a937028306478761fd03f9c32530f8c64187a68a122d591101)))
(br 77
(k 8 11 0xe190275d3118a9e0ed63153c399498e38114f03fb4f1702436e6399481e07bd86f4e4f190d30cc34f02401fe6a138184c0e2853919cf9481c51901e625eb9948083349f14c43998e3845878c9cc3425844ff211f75ed503ff04e06be13038a4480efe52102bae60d0b6ea053b1901db01c3225c1e828241d3dac3153c1f1c1b05d33cfe6052a3200319950f290d023efbe0455279ffc240911fe3b1ac8e07141fc1c8cbd732901e1)
(k 8 11 0x521a059110f0d18b98c507224c41398b5817e70d051dcd205f23bc39309c3fd57813038a1884ee6521b82d5bc318a4673c11901076050ffea054f0b30a22f3d7409cff632060cd3878681a639198a0a03ff8a9e0e05b97ca7be8fa27e1c986400c2604092051f67b8a01806e65202029730c8687873c71740f2234b59183dd499b5a890301c0da9910f7525483f401938749a0ff164824d08dedcf1e3c1907c413b064343c0f122115d06d4c78b2548645f66a9488f1fd92ccb02e623e414b15fc1c696b2301db6f))))
(br 142
(br 108
(br 134
(k 7 11 0x289f92eea1e38a3e97a78383f4f3a84d3f230e2fa1f91f2a28269f91805a8ae47e47a603a5d98a2970b947ca78381b0b0dea26eb923910a3522e53ce72e07017ce9dc89a3fe8ee8a7e39cb9182f7329734102960fd771dc42de6e02260389eb79b8248417aa5c43dda85e06c875deee2fe06c14422f510b134b6213f0d)
(br 148
(k 7 10 0xf8fe562e52cbc950bc2c512175019909fe28fa03c1fecd5f026420348d797a78538e1fca42100ff5f3ea8896213f043c20287185af037f2f0d17c9e668426e3ddfcf7154a29334fa01879b65f0d2f01)
(br 141
(k 6 8 0x29c34fda40cc2c3c520b85e0a1a9a059239a02cf4179330c7a058ff4bc356c9105f625b0b002523d2137)
(k 8 11 0x9104b812f0d6381a248d25f2216e9c1796819732386134ef1217885d417c9fe423bc889829212f922266631c171203c84050b5f0ddd13c0b4bb1c04009f97ccc0366b73223b924044c9d026ee421ccbf61241fbf1125dc6cbdd47327817ea797804352d4411da67e020967ea273c70bc17dda5a79ea4f0529aa5c72331c9e6606f145e9d06c7fd5c9fca242ea0b81b2585b1df43f109c216fe1096c2f1b5f0d2b))))
(br 104
(k 8 11 0x7f3585c7f315ac6c00e54df360ff5c203009e978b26f03a5a0ddc898b24205b6afe5906c43725e05e5a8e16bb8179be6b78597d0bc14856c29170708e36118b862918df082eae1bb14731706b47db98b69201c14938a362613c74279bae46c408e80291f08dca86f1bd3ff36c30b52fc97f49e36b65e3e118cf4d0ea385c336c41b370503a1b2b1c67a170d82afca805837632b2629573b)
(br 100
(k 7 12 0x21c875721c5a0be60f1c0d90804acaf84389af9090e16ae07e0fd34d0e2642020ec3f1ccc4e80da5d8ca9d80f2b02d131d8182642b2120ec44830333cb2422f975164108225eb21e26c112f591304443948bc8426c08422ea5050448321133f0364d2b3b0d1c436c70582f90348e120b0e2955f09859472f2d03034fe09835641785d3c830d3f2107)
(br 96
(k 8 11 0x16c512c93c0f57036382f1f0b0750e3702e47d87ec178be40c05dcc3d4f59473505f252420512f17cab807daba87e0be73c3aae420487c2c076245f21f012424d3fc72309602108472fda597817112d82e427e0185e3a0b85fb2f5b15e2e7e0a0108e9fe4bc2411846fff2f5b0f0d0a2592105b2f0307f8a164f4bc853ca517cbc1e90c385e10878a544040a544844d3fc70a505871fd4a02290b696049080547032f0d07)
(k 7 11 0x4f1fb8ae41fa510a40a45f2a20243a780fd1f5452ecc238313c371f91944cc3e8a4042c9febcfad666ba8985e0bc2c14074b25fe27a8d635c9a787a932043a5e9a0a1a5ad82358bd644c240d53fe1ac0848690f2913c0a31dcc872cd7878b9f805010b86c5201496123f2f070d)))))
(br 134
(br 108
(br 148
(k 7 12 0x7a06190508cbc07c85f20f644277a9e009812b0094e0b8a25645ca00b069e23df2e49cbfe099d21bcf4164431003ca9e975e6e00d3ca517a9f8a1287ec1fe529723f770500c32ee4fe952f343791801c884e4a6d8025f769ee2970a501118fec5e8c52c24fc12829dbe80509694040b135fc2301f2028b3f1913cfe005f4a5053f2f0d)
(k 7 10 0x7d2e02c4e5292be806a5130102f905f2e6cd231bc04a890811a2d2824fdf71c1f144a517be808af4f294043428808a54f07a6ea5012947e62faee048021ba50a297133717c84222922314b8d9180297004636628a5e0c2f917d06d2a28908fc273e8625fb2f0d0b05))
(br 104
(k 7 11 0x4601a4e009b9e80d0b1b950026e12f526e8a232a435bc77210692345f88460099978b9b30bea41bc98bccc4c3106c4c2f23571f005330b0980d8591ab9d82fd12e76c4b2701636fa1649c2f0b0d0ae4eb9cd005a1008c80a1337887142bf892c31052f3707)
(br 144
(k 7 12 0xbc761304cb6059d85e1202c6477c8b83e9c6cd1c0b23a53f050be1fd2808264f9f8c80b7f2c8fcbc1c450b2964509102012f1f0261b0c80375ca8073a5eb60b2962600d64bc2481529f8294a0c809052f5913aa51916c9a5e7e0e4e1a424238fda41600f881d9313178f8362f02d1c2e0f42d6c00d787b26099029a5e12408b22e7e0a014043f19012b23f2f0721)
(k 7 9 0x3ea29a43d0b05f22b9b47c2b8847c2c6c07c9fed20163e0a8a05f3e60f90999bb3416714c4461782c4105be8d8230599838e298a59b8ee0fddc943f4bcd15e6e1644df43fcd0574bcd8b0ae3f7d172666ecd232107))))
(br 138
(br 104
(br 154
(k 8 11 0x58e99b621737c11a686f4406dd447a2aa0186f359c2c8cfeeea2c8388b0a8237c1fa85116cee3107d41c0a6e40ec3a2d0867aae883a31cd6723d308a66035b1412fd898cf71b383858c2a08038f12428a4abece3931b085e37b22e24659dd421d1684550ab4e0c86f3f459c8ed4118979a06e2616c4068e8f7ea1f16422918ec4858461591e4f9cf0270a4780a32ea4986cd127ec6a3247120d85107ec78f836118e88575dbe36795)
(k 7 10 0x118e8cd7f119d4a20e31caccc0583a6e7a173146c1411f28c4b222c284659116152406e16d477032874d85453319cb95aed8cea20e0560ff42b380de14bf76a1ba299885b1214dc38f0433021701907b51b67059513))
(br 108
(k 7 11 0x50060e0204e386883fb837ae0da585833b34fa0e0202c8f1c0506e2585d3838681bb38389a33e959f1c3eb390a53b38386edb78339b99a060e214cc2529d9c1c3674128384d16d2c1c340da964a124dc70098f5b0b3f)
(br 100
(k 7 12 0x27467024ce921052c4167b1570950b2ea239d67070b3335906762207bc49e31273d9c64093383ab81867bdab82baa812263601de259131d5ed9d2c128ae321644c1d9c9a061a1986f067967e11a51d48f070c81b383399835640d2b046fa0e122ba6e380e0186e547e438311b4b570b)
(k 8 12 0x5b0dc7f0fea2df464095bcbfe095bc773f7da5003e466f4dca405098cd7d02ce847e6e7b8d5c0c0b97fcfa2b81812978e3e8fb2a0c99652a9fcc029f43feaa027e719967eae160a57d3f2c828016542e9c26660950ba75f003fa8f9195ba7269f8b2260e08c651e047667d3f14a02260a1183edabd832374e88e7f4ebe1151c4ccc015a6260cce818aa01464668c8089a58020fe0ff2b290025f908df420cbf62607f4fc14669c1c0160d1483df083adb345be8d3ad23c8b1983070334ed302c19a7832357670d))))
(br 148
(k 7 13 0x2515c0943c062c129684e1396ab948198a128aeb52e96aa82d08d54643c57134c4035129c7344fe51032a2169fca30227e99784e0196ab8fc2c32d5c1702d51c745e28bcd436fa178122e330bc2e5a458872d07e88d5443e284f872f350d8787a2b9194e9e6e22c073e07f2d0351c700d0a8b572f51e144949f7f03012921)
(k 7 11 0x1fb383667550b0170e2d80c28ab8599968270b22d8eea21c2cce141480b1c299d10f127f13027330b2f5d07e160277d5510f266a3757027030106a062285ab9996809c8d5c22d98d5522606118fc2e14294a90301135d97)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch465 : ClosedState 0 238 (0x80060c000000000000000000000000000, 0x37c7090000000000000000000000000000) :=
(br 139
(br 140
(br 156
(k 6 8 0x608859c54115ec44270ab3e281f902757677501e07cea6d1c780613ea87439af074721cd78b872138e6046b1c8be2807e5ad3444925141de52bc1f9db7b8f73)
(k 8 11 0xae3389296b21215d54e41715ca4338bbddc8af3e0a435848b95ae812229c91a0ab384b67ef12cce4212c84608ab3bddc8de0529614a2ab81cf81200c3cf433e086b7301ebc245c97295d4f04b5909114e433ba873b33cab83c079080f57677bb90849a4104d45210f007721f9094842233e027bb677509c3d763c5c89d4e52112e401aa939720193c1e981fb2976e4121493a5803c0d5403096f3035929278d1a2cf092e50a1762424454e05927297302783752cdce3d4e1f68c594f15036731))
(br 136
(k 6 9 0x2d2901730048c039d8cec11c8764e4623cec13aa9148e776c2913aea4e8ba1e75731bd2609e07149d192301029bba90787a0a0a43c04a3f60dccc503e8c628a8291225739d315f)
(br 148
(k 7 10 0x4f210c60c0fc9287a1d1440fd28dbd7cb42e938845f1f9288f571fed43faf82974b5541190823219b084b95d1744390cdc1e98515f1f9ca8710e2a1951212509487578b86218f3a1c547f190620621ebc5c87150fe4632aa0f9bfe5f1945c090e8a9a968795205a567e573109c27087952cb92097407e909282fd03e47a5f2d5129)
(br 156
(k 8 11 0x42842ba10eca422708574550c40ebe9dc2827026557c42bb67a60589721090060b552715c4d0bfeaafa0e888439a9086b06b3970223a4d09b0642cb0a8a6087e21d872615578536cbe09e4d5cec3f2b98b381965019e19732858b29c86fcb81938b3b505e4c03056b7309c0a084fcaeca1bc06423f1cc279357977d550fc15570fc43c98555e5cc524d8ae6d63990e7a151ce4c4d01e2b29a87e19ec3930aab8ae213f65672d)
(k 6 10 0xc942a62146c55e8a98b6e7407ea5c8432a3cb40aec4b2ce7619f04150331570ec28819891e28b284b7397210ec0f49c0cc41ad7d95bc510a212ca97217d5d)))))
(br 97
(br 134
(k 7 12 0x55dc91a2c682ba79986f2381803471d232d1724612dfae84a2089575f403dc99fc8efc13f62627c4dcd5a2c68de1a82e342e6fed50352ba220468b1a1043b20d7838164655afe349c2f2f6fc2f052fcf600afdf57c6d779de3567af80500918de9ebfe9af5d1b08d4bb923504509380da5d5dc8018d415d37)
(br 99
(k 6 11 0x8d23124628d132711a4eb12d0abb927116140ea8e3a0747ec5951a5a17cb412594b6c66c8508c2655c691a8a4e2349d9e4681cf5625aaa1e1120fd3fdf9735604ec4711d8511)
(br 94
(k 7 12 0x21d74450d823e50ae0c1b49064cd74ec1b12d745a0e248cc4f4383e98076cf4e33e5819dee04ed148c9c4391a5c0e5aae1883533001250199989681b970066662ba0d9742505e06250f2d0708c2303fc9c16ba8a84f7d0729cbd1b2240c6636fc450cf9662073f)
(br 149
(k 7 11 0x2e82fb30dc1c5fa59aa43707bd20cb2072340cc6dfde817e2838fa485a1a59574691689c1d7c350b41c138d01b3389e98268d0dc1c673b6f5d0504ebea11644f02468b44a0e01c0a5701ebcb47d11831598546c49a8a922d5464c30630ab227af01d7c3c68ae440f7a0ae8320785138d8182b31102322b3b0ec8cbf1dae85d1774c4c59047524919bf8d11)
(k 8 11 0xf2d00eba24e5c306bcb4b95d6513d301f2e2e81e5acade01dcf09e717afa321759407fd5417968786c1ebefc0f5e88a5e4688d1189115f48d2287f382e8380e9645b301c4c5d097bdcf1b33afab0faaa368d80f6bcd50403898c74c208da5876418648c83ab458501c01ef6fc5e28c49a88b070f2d0121d1adc85e762082d6c4ed059c67107e67b1da29183b45ab851157)))))
(br 157
(br 73
(k 8 15 0x3f0fd9c552ad06145cb282365db0e6cabe1139e1211c2d5804fb2f96a3ae4cc8723651f41c3c84a1422b388a6697329fd5a78065f4b424ebe0c3a5796b2919160ff4c5afa0b62c3c1c1f8ca3fb907e8b5cf438548ead5c840321fb60e0364f06c64841cfc6a92e5a4603c641d5c2c07559571a32a4d0a37c687921ab16c2288fb79ab219b73087ab0390902328c57d545b01c13ab219b0f23421851139)
(br 67
(k 7 13 0x8a461f831832161cbc20c28ad582ce1c685b2da701013565103812e0f5f366e2081c253c09011940e010238316e1eac2307572f1747e2799f060fc4c0ed7a783c28d85a4bc282cc283aad5c5484071f876072f1063a5101daf33071b0660e08cce34204b6fdd40757150b)
(br 85
(k 7 12 0x37116141b839d2150dd5841c2b2837c9b83868bc83f43723ab5706c6e047abc2bf97024f209c2d585e1b6575210190781022eac28b43b672329c1d5c1fd82bd203819158db505e360d8af78072f0ac0df8462886ca73707210b23cab2f13fe46e18882f8101f6f2dc33739)
(k 8 10 0x12c1672300907eb059eac3b119745d0645d6f13066fe3493628146f1fadd38090a42df81b856517e1e2e5dcdc1c672c80e2309c2d5812191160e360208ccb0a195160fd21c2a47561b86c1d5c842303c6e0d867841c2313e420e7e0245409e35ec428a804c46efc06c45551147631e5272312c1d5c2c8903e6e5f90c8310890a6f27861b821370427ff9309042a1232ad142185cb8f114198d16c5634a172c3c8d111539))))
(br 163
(br 79
(br 148
(k 7 11 0x1087a4e2eb052c27304630a12e4fdec11eaee985a011acf5359ee28545e2e8c4271303b594b939285f2705c6831594b91efe5aaa02c17d75e45e4ec1d31b7d05e5a19cb8155f8d3147f198b0f)
(k 7 11 0x25c34c6c1fdb39da5c2c51399023049a6a7aca09cb87307a9a3aca136ccd6354dcb919689e2b988279a89cb889573b01557651d8228dabcb91810b392c1e8e964b594119095c272e19c9c40f7a7464edd61441809043b0841b13972705aca0d44e5c7302c970d93be80b5ae88f014e81b015f13c7304ed53d9324c36dad74fae71e1901138d))
(br 85
(k 7 11 0x5a11c282f0c998234d0f4469e7585651ca3213c3cd43607919974d0f9b83908349984cdc0cc84dc9c378d0933d0ac4811ccd94af074d0f91ea78d372d6b0623381b33853b036320e5e116145a03822c49dc2ea83b2367570472e0c84f0f350d89ea73707210b)
(k 7 11 0xbc3b4688223571111c462cc297457119740cd3d74470b2e12d3c017d0045f4f0f1ce9e01033814fc5179b839092e5105e470e2165d1a2a0df844182fe50ff1df0eb8baa3145e6e0f33070b02c137d00997e607145e6e108c53d0558aa3127a81fae605594de44859195e0e5a0580ede0393c97932049f8a7a058d8ca072f5d13c65238d6b)))
(br 169
(br 79
(br 148
(k 6 10 0x22c4f23dfd16ba47e584ed309c13e7e14bba61deba4e975e362785a018b0f146a25727c333b094252d510b29)
(k 8 12 0x3396b280eb3ab9d8075144e5c0be059c0a85949d81d6717c1302cfff2e525a6602ced2e15d1409ab9d98258d79dc3acb0a4b840d8a4d5467abb3b29691813bf1d80b1b033bf1ba9970ef0a1f554ce5acaba0082e8b4076e742d8b73a175cc463b95015f09f2e8f007f5549e55021191fa815f039aeca93d48b9bb1dbb80898527311f2ff1d08fd011fe43d91de96d7cb91cd758239a91827ff2551f021740fb950dbdf7a36290bbf8d))
(k 7 11 0xe554ceca1d302b319d7d94cc10823570b97043d20448ddc1f90afb2c28166b5d23e342d2372cba10bd27d4f1b07e161e5161fb0d9087879458594838ca3b0ce109d49a6eca1080fd90cb8ee14cc21168426b4d0ae760ff6af2e16461181636268a7210b37070ca268f09c5a169b811a7f51432969b9c8f2168ff6b9230bbf8d1d))
(br 175
(br 79
(br 149
(k 7 13 0x6b1b01dae5204ecef6188ec6b137d12b121aef46b137d3d09b23e634d6b78a119783c93c694abfcffe09dac37dbc80f950de28bf901c1f6175ad5fe5e09e340e523fd194ba1ad5c8c1fc8c5852916594d666025273d55078a4d31758296360f5e148ce2d2f0bc35e0ca80e03a345e292d0582d05e297e66c1f607f27fc5077de8b2f091746b231accc174274c292d07af81)
(k 8 13 0xd838ceae0632a0e0c6ac310757290168babb2819cc6ad5ca5cc650ca72621f5ac1c8b3290a19938f385671942723df3103393919d85a0e16ae5e4691af606e4d82ae04e8367042d7f2a599d5c391396636acc44682acf5604e143398d5ab8ba8d0f0d75e152acd615c5174bc8d9457098cc2f175542f468dbe82f2d468783a783a08cc55c2bbe99f9c3ede8ae350883c5702d0b555ffa8fd0783de9563903fcd6e75e7a0489b1fcd784b0713e346705b055ef46c1fcb41c07fa131a9e07f2d31075729bf))
(k 6 10 0x1061424d945c4a09f5726ae0b42ecaea4201765892d0b51a6ed603a9d76670365e0d6465e1797e69cbf8902b7e9e661616c7b5e2f06b17ab468897e61c985a0385acae20b2f3739))
(k 7 11 0xce76018e4132790b28060fb58393a87f46b470d45e13cd45c85941cdf84f031cb2806673b8533033b2988b249b297266429e1bb5889438f2854f212145c67089aa22cf90a682703f59c85113157ab0032d4f0070a4f96801968590e4f210f3513c0a243e28fd1952cbc398f370723c111b9c8131bc7b58b901d586a6b8dc6a08af2657bc393bf4f8d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch491 : ClosedState 0 238 (0x1080020c000000000000000000000000000, 0x37c7490000000000000000000000000000) :=
(br 97
(br 119
(br 113
(k 7 10 0x57e7030478a19c7074120ef26461f9023208b59f3c168e8cf166a337e2b8457f4983a6649b86f434175185f903ebc44ba444df608c9e298806039a80d07e70d22531c58b0501d4513074b40705aceae0457b9313112300b25931a90a220f3149)
(br 93
(k 7 12 0x64b587b260a0b80ac70318fde0f94984f63e78ede8ae2b81c27f87b02018e8e22b4f5fd160e1a0a023ae01f5c0a7b5e00a1a7a7ff4f05f924c0eb4cfbd1987a9f7fce4589e7ac707b260a0203b7e116822264dc8983c1fe01dc931bd063161e025c3111d085cf118b138304b92648e81e678b0749)
(br 88
(k 7 11 0x8c57138223a1a33d5c7f2b91800dabf95c341c2d1fc8c010d0f15e9e57afd2403f483e41042e6bd32601fd03fa9abf41350469cdc2b9979c321fef6fc3f81ff7a9232834147467ab8195705ddf60f9558b420928822e2316266388b5719df81d0d2b9160e0a49835bdaf02087f53fe45eb9a8c8359305013b)
(k 7 12 0x10062c0e5e611af8533c9cc4713481eb29706fb04a0bd274a2d24c4bd0d1722c0e9a91636fa18878854f09e2c1addcd185258d21fdaf130ae92626e820e63afc0f01034314d8fe41d074340703a6fb7b8fe5f4942592e48284ac7007254b2c828b87f010055c1e189ec3de88fe4073d86287ebe9284a777f05413b))))
(br 140
(br 139
(k 7 10 0x3f900337d8fe7bef41e0a946023df9f7b0a077d4252407ca35715492302e6a47cf71400c1f69f91f4f433824d476f53c030ba064fcc98890f6486bb911324df65cc99e8aa08a053428dbf220f7f299b8b7267cb04fda30222a7ff0062a0a8ff726bf90462203891d8f)
(k 7 10 0x2e8831e1733c2425e0d751e074923c8f0ac4b24112eaa38f151f1671e0253cb38fe711682648499a2a9206ae00f720e85c0ec2a083a135f1e24c2208a3dc8c9471d13a49c8230389a03b38f003dc9ea797e1182313094fbd172460eb24263ebc0131d651f0ca03b95d324253c59a2824cd038fe76b))
(br 147
(br 157
(k 7 11 0x3fde8efbd3b0f90a4191e32ce0dab91383091941d85048a8124987f4113830ec35bd192c808883b2edea3c1262706227d24f24240c190f803551bb241c27038759c2700c1d74011666c03a7e5b424748e82292c9874d4542c0ee6c2bd2669920c6d49f3be2d0541223261d39)
(br 169
(k 6 9 0x38ecba0ec235d930bbd2350124c03af5e10a0e8211a1402ce04c8d76f48500c78efaf01192f497f5134e3499c11448ee787f1d24c57118ebbfc0b8b3515)
(k 8 11 0x570167b123783e9e9685c9815fe0efeae1182083bfabb783f8194e23e40cdf607c8383dbfb5d48750555dfc0abfa4c8c2ed6f41c8232fcd6a24f4072127a161c8ec98ae23ec93354f0ce09074df6af0a0ae2a162784f0f4df66f93149b591de87a24c4c1a9ea4c7d3c2fc86b1f351cc49d2749e8823715e4cd6f406bc499ac0183fea63c091c83b47c81f8907f869980608a3fd167f116bda767067112083bc90307f926653f898071612ae216f43919d947c49e788fd0ca27ae353d094fe7)))
(br 154
(br 49
(k 8 11 0x449884e1a0a03a1a8b051904f96668e99a3be1490089e96828ee460ec2c78038b09a7a030503a7a9e0105911349e8c9089e8ec784e2c854452424224c414050f6b53c8b1908a3e3b02403853145a483bdb22d2404088226fb85044141104794063d04010151e190d01415196380a034e154dc2d1147744114748c9c2c08e2c636a4f08a3a161184620bf87f4121183a0fd454d06e6a4dc11167)
(br 42
(k 7 11 0x2e43b75118cf4d2d06e14695ce48110e968688186938a8851390a27af1b09c3c027271f723b02c131131c9090266f9da289c668181de713fa26230a82038038e03a0a1a49e38320e82803e6f524058fde63823db0157fd38228e9b80e458a992117d41fd231dd108c362ae59149c2c131d867c49fc642d1523041c13537c761463874ec6531c91167)
(br 56
(k 7 10 0x37cc088c614eeaa2c8d31e8a062aad20aad39aee27150c42a8686c9c34868d131b9c90391d130167a1d4d04d5514240477c1fa0d8dc9ccd77410311fd828041a01c3407c8037a6f9a72e42cf322c1372411167)
(k 8 12 0x1d85828129fce02d9c0d151907f1d88ef47c231d828053b0103d2d0b0ce17d228c0adf90d60a0fb938fdb05c2ae717e40ef843316019bf21d867864c16b40540c141b4f46e3e4982de81d8581c14640183f437d83fc16e3c984605ba41fa09c983ec4b89a167aaff8f0fc8063709fa4e01e783b6566888133b304720a81c7f4668988da419f360c678b85464c900c9c1fef6376fc803b3cd9161215e13340fd1062c05b3918320f83f42b6147c03e617d5920ff3bef49))))
(br 168
(br 70
(k 7 11 0x72f4bd490297a77849260a2e904640c67018ba018ca59644404669df766111687a3a720f8112d06e3f93ea0822ba9e044de3dac01004cc7d0ba9be91e808f659e70ca795227d8040765c1fa1ada4a90ffa5e4ece3c330764c930061f22d19c769c9324e1f22d0e818938f1528f930111050d)
(k 7 11 0x665c0e59af404f72bb66062e86409591747f494111010620f919ad2b9b307f93017856977ca49dc4409208e9c8930e8283e0123011af9301c1f2048ea781dcd1dc3a231ed609e5c0493ac809b303875a4668d267af81012020f0dd3cd4471d110d))
(k 7 10 0x3e1e0201f1c03e5fc7f0507809d80ff137a3ed60440a3e49c718b960fc997b5e03a4809180743f1cec1d83823520fd27cd60ba22f75326208745a671e568645d01f37a190109a6903c443fe0e9a4a903f445ec4d3b8f0d))))))
(br 88
(br 139
(br 154
(k 7 13 0x602764995f65e9260cbd071703157d938620e2bee0c0688caaf641112469a2fd04181c9f4846e61f90f5448283f466224154603b120aa9959311f2095052d8917eb9f29ea5e83f41e74c1fa3183498f0b4050d0aa06093f824afe4afb893f829885a014c45a92462a0c433bd32d27531e2f83d1e9e6680609591aa122fd7329)
(br 119
(k 5 7 0x2045d290140276055741e010fe320e460a87f0f730d)
(k 8 13 0x2045763c1a669ec8c1e7f08c0c88bf83ac1933b01b52118040e81596321afe01a1e52e60ca3ccd3c91fa4d05704df6cb0640298c78e8ea0d01262966088b9edce8121fc8c760e0c83217c107f4f29090d02e0bb0cffe6af7986299b03052020c4a42ee6121d950ec19aa7c5753b070a47f1d8f20b6541fe657c40c3c6434039498a62d18a98ceaf81f1ec548c165ec231e0e7771e1ceeca48c3c0302abb0ffd088f0397ed9b722476c4eb20a90b0603c9e3ff1cf14463f91131ab)))
(br 85
(br 169
(k 8 16 0x1c7ca49d6889199c676ae08ff1a6f3337af2ab89a498ccff36f1246ca1fcec1c7f0989326f28f5333fd6ab8680347f8f6892304c44ab9db28fe2b9d83a48fe57192052e6dc3d940f2b55c1d3c9d0344c44819926fb00de456a6918ad0d4b225b6ad05578f09177edaa4d6e17bea169262712ae4623d2c498445e81a3fc4d5de400fb93751319b9e7502def3589156503449199d81a33c23d1b72d157fbf)
(br 157
(k 7 12 0xff0c456ac15bf29c150b55ba803fe4c6d1e24efc31ab9105a79a600fa2374e01c4e3602c7a783a9d8b74423278129ca7b5214d13b410cf094fb908c1565cd910269edf083934f1709f064288c1ff1e15110cf0a337d8394ed157df7de8d840c4f18c33ffde8e3831bf2bf07fc9c79a2e3209a2cfcd15035708c230cf7fbf2d15b7)
(k 8 11 0x2a474e2d92636077a5e83fb94311fc8bded7861dfdec9a781d86806af7e0b606269e4481365214f37a42ce8571f934f1702bbfd6868a8798924d3c09afc349e1128ff8513b86f2ae071fce5ba74e6bd17a9e03a740dbdb7af09fa06922af4e2ba78914286dbc980d1fc81ab70c55ef45bded78768309fab77313c8357e3931b16e16ab9185ed380c73abec68c0b9c4ab9882e0c44c3307db8e127e85d5f9c574085c3fdb93f5cc3454068980625817aaa7f82be600e1566240344ed97649c48959303ad578f05)))
(br 79
(br 169
(br 154
(k 7 14 0x57c93e587665055b813853c8bf93bd22c7f949ef82a02f7a69868fd102e7826a1961a1e42a2c8b11df85be5012e4cfcd1d4b5944c325ed120276be0783cf280847c81f3ea4b5bdf899971f52078ea0f130097a8fbf0bd65a4f8d92f664878f103e40fdbd893b491540d15154790d1d938599a0f0f39a00fdbd55232ff802c19fc1f617efef48b2f805e103e5feb4345f2907)
(k 7 12 0xd2e5945e809d952073043b7703807cbd8237752021181e0e2900bef3c8d847e83e47f9c3015f9501c8f719cc47f1a2ce62645a54b6be0200bc2fe2a8965d7b3fd4879c307f9c34ff96c2995214592d175f0d9d022cf230fa0f8b0712236036e0bf2a5b130340e3044d2d6e3348f3feb48cd4b48a84237661dcaed482dc308c1dfc7f1fc1c663bd877a928f3bbf))
(br 175
(br 113
(k 5 7 0x493a86523b70df65559183db9d5e69ea293d5cc893d5cc2fe76ef4143d7357f273493157)
(br 137
(k 6 9 0x3fac8df61fe85c5713c42e191faaf065d879015727130ae03fdc29e2607fe02620f28fd270d0f0bdbf5707)
(k 8 14 0x5f90380f2a020049c0b6740564254ec049e0e120513c3c93964042d80ea81e44d5efc3289a7f38b2cf0ab13b55b011bdabda8afa77a93863983f9085590d188621607bd15dcc14215640eae9215c9e15cc5260c2b8293c2b82858136515cc525664c01ead3f145c2f55efc5ee88086ee09a8d2c120745044940a4f3e0c692055c6901449bd573fd868b4c0a8574689d8593809490082e15fbd26f40bde801ffdf7aae92afb0230195c5071b)))
(br 157
(k 7 13 0x6186c046eda81d95f7df7a368fbf031158900e629f5619f0b7a2bfd6a81027060ef4c3b09daacc98b8cd68de83bbd2704c0a18dec1868f7de97abfd071b3d4ab2283f40830a768ff1e4df6659183fc31831965ef197fc1e3c37c0e225eead548c6f8457b5aa30ca3991fa8220abd893115570078b17089652315b7)
(k 7 12 0x68022247849d4c780ca820c0e7ff40edc7807e1159d01d264aaf5263605964813b82e0ce3078f0aab5d14e85498c4b8c18c4abfc0d27cef882221cd5a1a0e7a2e3db31bd1557116931701c49caaf49c6c459177a730d15b7))))
(br 73
(k 8 12 0x8b155e9c63dbbfe4d5c09ab82fd48a09640d0731fde080b734d57158901d3a2589860e9a77955d3c3156e441206c9ba4098bb70891653eae4423edbad70716d642a3794fa602a623b5520c0c880998c185ab21511570b2156508c1edd2405c583062794d491af0582885578f0458a7455c2c3f85a2d0b6e0e10a5f35249dcb41dabc88118aab85816058d936dd9400b7bad0f1493d7c4b0ba1e22267a8c3a71e52f042d85134655591045d1550b570d19)
(br 157
(k 8 12 0x40848dc0916a326e9fd0642b82033822fb20d8a19110106c5f1906cf20a88df8152307be3448c9d82a62ae160557bb501c1f20a8aff8f17d815310b63277be5c904455c4781c231557ab910bab615b70e69ac10079b5f09045225904e0f0cc327fcc1122d737c3bd17e6fc10772208abe1ad8c98203fa85572bfc3111983a6679176b7e2bb7deaae4415c5f65f9a2af7a0e1636089732dc12fc31044b65aae16055af5ed555c8c0da0624c6444db71535)
(k 7 10 0x1c4b4e982412cd382ce3070dc9a104dc082ae1fd3795c1811915e0264ab85c85ab8c807f55c4b228218832bd8b2fb8c1c6c0444c3406f453bde136446534cbdf5d10b2301a190114d818973c15704d730db715))))))
(br 94
(br 119
(br 139
(k 6 9 0xec1d8083e754dd1700e7a03b745c2baa86446249c52a622a06064ec31151d04a96d7628d61acc4441e2e0883c54152909)
(br 157
(k 6 8 0x6aada04230c90f83324bdaf0731170b57e225940e46006aa2680cd7d4078b8b62a819a9425d1743c45fc1d0449a7103893115)
(k 8 13 0x17a02f7a0f167301c04e71d22c15d5049aa93ca9742a918a4546c08c7fa5a03a78e823070540e522e81d3c5c643d3482a37054f5345522c54b90bec592d3d5b1a23d5d1ad6c32988a8d859076b38a7a05ee8bdcc575ac1ce55749c6c329197a622a061d9cd26048d8169aad8ec6431151d0075d4f0d632072300e9607ac81aa2a68e9d815330540cb205947d9eb589a1b15c5311705)))
(br 147
(k 7 10 0x47854112e41f23600f7a360476ab6065277a311b15350ecbd1b148bd071cc16b9bdc7a4816cf96c1c2708f95b555539d81b6f53c6d74640c0186c2b7a0f862720fa7819a78f86677260189f62d8fe705abd8b78411d5f26b122a920259585539d9ea42868fe763288a474e3f85fe08ccaeff194463fd352d15191d)
(br 154
(br 138
(k 6 10 0x112aaeaca07f4a718fb80d44819655744118504d1baf05625dc1920506688c8e94e722aaca2806064558f030d1b823028e8016d6f684d195031b27)
(br 148
(k 6 10 0x9237148522db540792148b6d501e4aa988018a96c9c02e88d322065a4df0bd617fc0540f460c5ab4e48718a8193aa8696b72728190ddb2d)
(k 8 14 0x3a18964c91d1936ab60a1923a1208a469a1196992622f1e1145a460d1f062b52d150d10fe9a68a462ae48aa22869384e1952d0a4502a0aaa1a4296bbf68413868332a09cc4c91386da813868198e050d60a235500aaa1a2915a1ab9c9178f1ac555906c7400c46e78f1e06d063a39b25acb20a120682e0ac708d247c29195348f90bd039150bd84e346444eaa62007a2aa509549c346f75ad45550e8968afa992155d41d852d11592044742b0a2d8aa1f15270d0f)))
(k 8 14 0xb981f1e01c141fc1c6524013fb980371023520f7b8f5d0ba138bad742f663bf918324763f1c71878031e32064cdfc34054c4c50fe1e320e7303015055ccc40ca4006f20e1a2eb9e38539ec346206730f407868590331bd398b8bd8963d784600c6b17e731930d6622c83e282809c70f407c500e3b1b1914818087601e327692078ec8c01ae862818781419493b0113c7f5d0fb6a46125f4ec1c0f09c17050b21e1200dac4ebaf6164141d0913d7407c83a5a0efe0087f7b053b0d6f5f))))
(br 100
(br 139
(br 85
(k 6 8 0x661dc9831a302af4591040d5603cc6dd245403f68e06164c40881cfd58b210734411103578f05fe50831fb73ab719)
(br 87
(k 6 9 0x7641558ab3d2ac9b1ef0a77a409025c33a07f151f56048a51eaf02da0f6f41779013b73a149042eae0380e52112ae531f56060a40c0394918345d73b7)
(k 8 13 0xc6687a553abeb70c3106072d3a721e6aa7a47334550ef24f504296683bcb0af97863d00f981104f7be24cd15c37443b251503270345214853de0f9062cf27c9fc4a275648f336d8578f0fc8791e1a1a8462e527a104d42903054311753ca7bc350060420d08524a2e7abe23c0c2fd009676bc5c521e00cc63ce40c4a40c9c149eb1e06b21a8ae22019891e0b80c44c5359f417309)))
(br 79
(br 85
(k 6 10 0x651e096d462130506c1b2fe3ced1c0dabe4204463c37de01cc4e6c7f391e0a7a8213c0a67a48d805118f09034ae098c84157114836e0a04466e8a0ab82235b74915)
(br 93
(k 8 12 0x151c673158111e4e0e703a2d515a904157153502b16e30701a3629314362987d89d170a8d56fd815d5ef2947e8628ff5aa363bc7fa0ae27dfaa5239dcc54cf7199f162e4ff0541557f829efd50579cd40078cafb1b01432c5b98a81e078080f4f01e0ff01f70e602278b02be0ca263b27c8c3930abf815f5055fc6c01fbd7c20898ef0c1cc98b813831a41c6f24ef15cb7315f45878399b33c5c363a95e3c1a8ff46f5bcd882456fd8d1810448b367ff157349)
(k 7 11 0xb8691a45f740683ac91e6f96f7a0a4085c471b49414d334c50c8397e0c808c53d0d82af80d550f24d798d9da3833d5f363c336245233864a876072f51fabe7a2ad6b7a1d87fb9f0cca83fdca828da080e2b988a42b98b993a01cff3aa73034a49f65c78c8225555cc4070d050890f551a22af550312af9a1b491527)))
(br 85
(br 99
(k 6 11 0x177300fdfcf80ebfb704b7e3b04feabeb8fc99e83e2e4f93e3f907d5c3d6995d3bb6499073f7f1fce0ec24598f1e45d244e97e831e0b51c37410703795bf09837bf413b19)
(k 8 12 0x3223c268e170ace82a090640ce68a87a4f0916419d5414fe85ac093c24d1204df64082a0ef86504f99be822eae1885917104641c5e832868ca9ebfe73daf1aa01434cc3fa13f59e23261204fd050d083a2cf1042398a484149bf0fe9a831051044131491115b7009bb1109f7e03db89747eb0d15c096d5ec637e7611dccbf1113d7e3637177aa2b99822b26206cbfdbb53b4191))
(k 7 10 0xda8201090113b0223682ae054c6ae4417c1e2a136e105964e0f9de8212721045715091bc09105355e441ea6db81257015411046c26456e926a1c8820dc88836e3264ce420db828480ca0c0aac05b74d17))))
(br 96
(br 85
(k 6 9 0xb5067c4e56e5083fa07ba82a09271ac627f0701eea0156c2a0184938d607e8c4fe0e1fb0d00a2a0381573475bf99be048f51c1557c8825fa387f644d12dd39263d0335)
(k 7 14 0x4d02b6eb613ab7c5039d3fe1fd17f6dd6c088496e76bcf40aa9bb7734d018e29edbad8a8284a08a7407574d2756c953780e4b08ce8285588aba48b89a03d73354123ce64b17c2973359d09c7055a48bc78620d17ca44fad43aaa8a49d1c25177d070647387347de2829e8079d1727432498f5b13c2609f3924e3c5014922e0385c73c724c780f7301c170f5f290903))
(br 92
(k 7 11 0x2e4092740fe8789a778e47855720e71e12126dcaec715310aec715d7c3cec0d5415454c40a80612638e52056cc0e038c92a5b00e5212be11e75034501f7da103f98079d40d15e61fb1d0cd2a15c0c544f874e6ae5f09c70d)
(k 8 12 0x22a48b876389291e8a061287d038b75b0b87ec94341264c7c798f111d1577647068ab2b988ae0edfcfa0835a3899420f0da0ea7f51c3fe4157b035513110238189d73c79b08e066a2b88cf811470011cd5d24015f0355134145092fc0b81ceadc5bcb852ae006124e8bab876698a4241faaa0e67cd68e05557126fe3dcc074e4073a44db87baa2802db9d8121f007571ee65581c03092991b9)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch544 : ClosedState 0 238 (0x80020c000000000000000000000000000, 0x137c7490000000000000000000000000000) :=
(br 139
(br 97
(br 140
(br 153
(k 7 10 0xb206998753128afec0ff4b0ad7603fc67b703d965e95abfccc0e2e338ce1219cc6cc3319cc4a38afa036f427338359a04dc9068b66076242da328e4c8d5c5901a662eb36cef5467d0cda3b30b42fdbd8fdf4c4cd00c03815b992cd7b7101efa22269fcf86203fdeccda3336cc13deef546ef019beca3235785)
(k 8 12 0xbb3ea895803b38094b5101dd4c41f17c5c1f8523a303397fea47c151747ff075f03efac93d15a78561f47fe327bea4a9a31598822035885a4b47f43aef19cac3383e4571da309510cc069997e4330383fc0fa880967317d0627db35725cc9db1ec1d971fc85666fab243fa666b2457f8f85f314b8fe6d4972ba7dbc67089b4fe153ef41f708152d2ea7e45e8f8e83e0b92f0a16ab8a9197610a2b07461ca2d85157d192221fb252c09b7166ae19f0c12e585efbd310ceb7170137a0b6c4123e963388c1f65575149))
(br 119
(k 7 13 0x3309a32492306c28cd2d6b0051355c2ece0e09ace03928283e92bd9363c34ec06fdcb59e828714cee40e198695c78b99c1883834fc8f01b62ca0e9341c014fb271e015729c4a29cac5c1d4d673bc9)
(br 98
(k 8 12 0x94853302c6727046148c08d54944bcd08c0b8ac1385e5828fed0ace0e1ed4e0a3dc7864058fecaa039068a19a76726868460d034442306a686f01b0a7d6d05c2d341456667bea5e694e875486b4ae80fe80aaa8b8583128e5a5838fe5f17cac3be9f04170b190d67650090508b340e26b340b117d5d6b0b308a291845234d0459c215153422e792c571199efb4ece76118695d5c99832f9735a52c3b5cb3838bda70da161f195772c1597a2b57cc397a2bcf4d0dc9)
(br 154
(k 7 10 0x460681f49232d01a1e0682e22cf0a0459a5ad65e81c0d27163363d5bf3c3ea8c8c7e14ec13acd141a33d34d201c8c930d1db7832eeb3d340d6921c57636a2e02e0a1f2d04e620e14f9f6a1f77c054d813b67c9)
(k 7 11 0x695d0ced2460d31e2e11ae868115d04ebb92d619c5f6b30d2670e33914b35d230931710af62a321aca11accc98300e0a1702b0fae918bb922201d752d9c3ec786434ec54b481ff3f847760e08d740ed619f04054b4054d53f6ce0a1616996ce2e1681ea2baca01e8c671702301a30ac7f2393250342c0349c0c0fec2494254d85611cf675d3b5f)))))
(br 100
(br 140
(br 153
(k 8 11 0x3308bd964b373b982d07f85a6607fa9a4fb3bd0ce8cfa519f4088eeb81fc9f4440c3f67067e77503826edf984e87ec9dc6cd64c42c5b5bc58cd998030fc9926601f6607f87e4a1337b710df65981e6febe819662fd8843a1f91109ade2692c0f21333f9f27d060b29a1a48834c51fe0889f9a1277a9e01a68685933f9b34c6cc0d4f8494f1697a8fbef19cf224fa819bec0e89d34672d2357)
(br 165
(k 6 9 0x123e0789a4125e0d74591f3d22404e09f92ebd0cfea564b8bf5740c4bf6223f1f0e439af0f170ae05d1c06637a73847c8b3b7666211b343fda30f29)
(k 8 13 0x15c0ade82a290f2b07517e9eb461fc50a32d0271455248c39c3d7a560ce2afa19c5c2b7a92759ff60396826d040cce2a07915984604a4c1d19893626cce0f9e92f86507f83f7a7a174f46717930cfea3f0b20e87ec346b80c240f1d116681fd8b82418ef85c7ff1d063a2cf0367e71d2093d40c3ace0ee6a48a833cd97c5702338b9927b8a4185fa0b803338bfa8be18bed78a8ae15d6406637a339462f98f8ac45f5d0f294f)))
(br 138
(br 154
(k 8 12 0x1131fd2257c150e44808a3336d9f6f40280cf582304161d7a3aa4946054390e92142494aa751fe0f9bdaf1708c3341074072a0186a03b133879df1dc328c49bd2f46fa108cea92df900dd633b7af81d6180ef6545e4ca3438ea336d9f6f4a33aa48a81a018eaa309b3a6fbe90ea1f9112eadff324df67a2c99c07963aa8c4d3ff8b243b3c48e83f472a44896775310451d01ba84664bab7e43247406eb2b2637fc1be25429a1a5e947ca7d67338f)
(k 7 13 0x19c338398a476600cf64d8f158680b391744e0545c2c0c01ae80346120c9cb27206c4e40c58a4e7a094f404ef190309424154990e323b2abe01d050e04e084746118ea96119d51475258459c15e087b19750ddb06696030068c870cb3415a28cc54411c80c95d4250b8078a598940f3315315f9d0820ac5e74240cf1433020b4d3f))
(br 142
(br 144
(k 7 11 0x2242b3f4d1fc3fa78c87f2b0753c5fa2a158641f8c8332fb5d13c17084593f29731967e33ca7382ee619750f0fe2a385fca49e21dfc4d3f190711273094982fe0c38893d0af042b730bf830eafb0ac3b262e2b8fd0e2a4e80b4d3f1905)
(k 8 13 0xcf0f0933a69985719b3822090f0f96b34608c8ad741983c2a070441e150383f4b59a10817b71fa6aec38070a424ce6617c07212bf287570ce80709339095c1fa5a33e68d20cded2e420a4ccfd753c198754faf1510e5b8aba90e448a998287c4eafadc6d3f073116ece02fa2ce1507bd807f8baf6421edbc07f9ec876c43c482af6bed220c2e99f89084510c180f221499dbcb8cd758a8018441fa2aceae268840b10f58cc0ba249242ce084230e0a848b5df4d453f23))
(k 6 9 0xdeb7062660f5717a0f571f09fa893f025419f04e6603310340b868782ecd20cfb480d19e776c0b5f02e9b6efe18834fc05d35bc06675707))))
(br 94
(br 138
(k 7 12 0x19c1c1981ae8321a004628187414f42b1508cce0ec88f2ba2f2a0380e2e3384d8f0d2700a8891c499c47a6868451d01ca843b2d78a323249463c2b6b22ae0391e197d1ad744e4785d9cfc4d0e804c784a2ece0e3f83a35890131e0e8bb3c88d62701715891f48ad6066a80c4b17095db7)
(br 142
(br 113
(k 6 9 0xb9056fe0e8255c7e1a0ee2e39048755cb42dee40c310899c1a3a022636e1180d5c0d6f099106ad23786751b7035d)
(br 73
(k 7 14 0x142715d1cc2fb014f43759c3c2d0e99c1c035d6f5f174fe06b4ae40681bd60f0377429b5510dd335d9701ee7c40f03e243ca386907c1a75f210739b5780d2b93673241a1e1f570a2231883803e419c4a8eea6aedb85f25d1c464203da67103c8c0c83807c9fe43f048435920230ddd4d5d3f)
(k 7 10 0x1d03a2fd7d01a42649f975a4042b74724cff553435043d2ce3a0a50a1c02168f8de071681a07210913c0200dcdad0eba08d0ebb2637406ba096426a138a7a1ca1a1e0ac257434958692b230fe1229c5fa3201510247e2b310729)))
(k 8 11 0x1fc84cc0fcab8578f15c722e3e006d242ba3f00a9aa70e89a1d8f134060644fd03fd3754658ac8e9ca437add1c035d3d1fc3d08dbd7c069e80a23d157006620e91db8fc5c1c0aa881d152315c620a91c880b83fc8d7411ae888119083a441e915229a1e9152206bafa0ccb45723c3e472201fb36c5c1fe46134067a2f8bbeaeb98622b81d953d1f05a9a035d0c4571f18a620e0cc856e578f17c96b)))
(br 140
(k 8 13 0x682a422d1e414a88341ffd2018a44d0913106938b40d541956b465a6a19c9aca790520e0ce622a9e3389ca12d8f03e900f310693a441d019682a81988151ddf0f31e9ace1fbe707e722e4540c3107c7b8a0c6f4a432bd834279e952bfb0227a2be7311505273510895139dd84f66631e1296124a20d1519c1a738f3548931290ce33bddc8ce1f0d19c67849398d99262902583f59dd449738f7906731156557)
(k 7 9 0xe66702447db91eaece7639831150fb2857673b03f457307c213f2f8ce0f57652d330635e1961fb137a6bcec2d0f28ca91598948382101ca4fc1519c1cc415752c44a0069b1ece1d69c034d273b0d)))))
(br 142
(br 97
(br 108
(br 134
(k 6 9 0x130cd134b69bb81474471470d0b336e40c2f1ddd222be87e2e32098346f2d054d00f9010264f4b2f00405fa9e965ebe0beca20a2789e9ff0bc4f17b3fc5fa1f8ac5c5105191b)
(br 94
(k 7 11 0x2add06c5b42710b40abf80b12a2be12c6c030de8828b4879e91c153e836009df64f9168292dbc0547fafa0525e99780d868063777d83e4030c46d44032dbf00d15172284bc9017de4a38a7d725b686b48014bf5cac0bffeed30d071b3f)
(k 7 10 0x1bd764d89815440b43d76be748ce795615f9fd20f90b90926fa73d7c64f38bcf41c37b4c8a1e5ce68a80a12dbd9c0143faa23635c3f661fa8b48960152d443359296de0e06020de7e3667943a668b7b38d70bd987e6f516905e2887f50a67a8476ce362fca93fd7048a20ad2964da145a5997e17598388e3791c9fe4b5169030d)))
(br 116
(br 138
(k 6 10 0x3f010eb636e0aaaf623fb341a5858df8fc042f43857668357336dd140eb3d344d0118aa72b056afb03fd9e017447536dd9c4d0d)
(k 8 14 0x5a2281d0b85968280d1d1d546172242d7c3a86f39241fc2c340c4743604168584419c4534550512fd889685c081a349e8ce23a6ae1ac4d1d0d03425b897fd46dc142424db828e8859a424ce06956cd118c6ec1886bf801b75585f092f51470708c010c6044f47339783a4935d5845074b424516757024cf7e3e0593405a6817a6136dd148c713107c38db8de68070b00e16360aa0feecf4d0d3f))
(br 100
(k 8 14 0x7e2eb10ec6c3a19c137e18809131d99dd404898ec7e673046a5f3b8320bc38ce2a92ffd19dff646ae0fc640a9b6fdd41f828da26620d809e19a9159f043444668b40216868381b06838b8114fc93426ac81e6cda20d241a4fcf093342f0d08ad20901ae23a9e2a06334222a05a7a2b62088e822170181a111d09390235613ec67b5751622a67cd19c2fb08b341707535148c070d22a078319822cd13311341511cc41d0741534bc0511dd4094de70db7)
(br 96
(br 88
(k 6 9 0x5c6086867a686d0d38834fd83e4fd9dd7fa0787eac0a8be0a6a1701787f7a45534344474d0844e91aaf83a015d2de6a238469cbc01d2cd6fc05cee7494effd111523570b)
(k 8 13 0xfe1a17be858186a3a2ad345c0103ad6263587562de0edf8d7560ee4911ab58808a7acb3d345c7c1deac44239a8350b85918470cd98574b08d782f470b0db11a726ab1bc1a7429fb570fb425e221a088052f0d6b07f4f0d023d25e2ec8c1aae169a23b34470388c2c3111c23979a85868e8a88e1d43444034d4542c0d15c156f0b05fce178288d56229a0968e0597868e8034bf9c0e9782f78d627e56497364d84fccdbbc4c1e220b81c170fcf0309))
(k 8 13 0x2585c6b0e5a62e3e03ed7727e12d9b722a1d8170fa6ff193f00bfe6ff1b3f4f312fc7d19009dae42c0b08e7711a69db36dc137ac1f72249ce73958278adca48bdbd58ae3f08e0b4e15986474f438a793191703a5e074bc140ef981d4f158143fbce0a8ac238a9780ff4bc54640387f4471d05a711c19179188a68360546a9a2201fdc01caf9c158a8c807510d444143fa3a4fd1e9f04bf3acd3f7070327e34cff8554157440dfeab067e320a8a257f709f22bd9aa979186fa10fd54115f887233f45470b0d67)))))
(br 100
(br 85
(br 169
(k 7 10 0x720b2d08c130d171230e4d1344c49a1c2e543261d5c1113173b16e051d8b5d404e4d6e9ff0422fb3460410a4f559fe0ed1d3fe0a9a3ce456e2117670089d85c9846920b8980685a29c53c0b2d15)
(br 157
(k 7 10 0x765e0a1f057035b9787508d5d6e5e0a0d8fb3827e85f627c98d8af1308d5c03fcee2431b72f0902309c096e5bb386d9fa2badc5f6bfd0841083fd3d6f262e66871ab19bbeae062b8585a8d9d8268b220448c1131b715)
(br 181
(k 8 13 0xcecbf5b81307fa784818818287c0d071030503efcec3e8e5b86b123aa256e0a2df3c0fc901a0ff894f09af3d01416e8e7a9d35022219d674f0ce33d9fad3e4c891cadd5f62e05826bf310e47c07f84c09a78f8130d01ff12768e0bf657278f9a26791d3fe9ace27adc20534341fe1883c07f9dc481a1f00d02109ea68984978ae15cbc7540959d85703006ae9189312dcb72b007c8198895030b2f0d0b445388687103cd4f15)
(k 8 12 0x93daf0a82b277e0b83c05c48b125e7a78ab980e3b870eb15089913b0663b03153fd9880d3b01a0ff03e24242ae20ee241b15f2b71a662066a2a165e08e241311f084093ebc5e1c150555c0de105c911095e4c5715890f4d319c864c68aba74553dcc3a9185fb0d046ea0d81244ce090a8315704266690486abe41d858e3237518c0c480d98ba846ae268624d1b0d03034eb31b72f05))))
(br 79
(br 169
(k 7 11 0x268b46781f29512e26f24202968b962d704414b52682c5c609a9dc172a76619249a25e08b25f023292789d48796789a49161660cea260e2ece4e8141b953475c4b90a5838a7febc4925d3c5f3c0104ec45b86ba05c5581df35c71811138c5d2f95115825d01c5d37f83e422228aeabbece08c0bd148c1af76a0bc353c689182c59fb025e570d550b15)
(br 163
(k 7 12 0x6c9d1705747e8bb38e30aace03d9d1fb524917591240b4379c5c794a84f676493a1a49172542cf3804b4f6bc38c0fb57ccae292ae707af295cb0341e248dafb8cbc1c4ea291c815b85d5522ceb382c3315c8c1a15c8c1aaff0aee60d01b5e33b10342cce4f9df062ea17b8c8c05978ce0be70d1115)
(br 157
(k 7 11 0x360e22c1d9cba0e407c838b567c32f0760e3606c1c6083b392ebb5f361c8599b1c85735cf0e604bcb7023376a2cc9e18cf1322c67f783e41c6c241dac81c3b19c1f065b83e78e45c0779667be1184c441138223260789e2a98c48558dc483fbd7c7f2acde0f8973090ea7631115be228891858315708a5dab4f6715)
(k 7 10 0x15d9e2bb3c24750f03426008620b0631207f84979d9c82e0f024ce76b23153cc50261a13e53ebc0413c0df75d07f8bb9a5e0e19aaf166287601b3fc8ff42c8d54330cc9561824ff23fd0ae3fd1b312f0c1452eb7ec5def067be0988d88ba161148d9a02f6a36625d674f15))))
(br 73
(br 169
(k 7 13 0x16a10aa8433a390221a19eaacf220fc357602aaa7e46160ff745dcf211b3a40e48dd96e8e2dc0777d8bec4e9bfc1fc9b8c564b838bec9f279232c835215be7a684fd177a49110898671ed2c340d0b00d07dd0352c86d4b11159c659f90c380bfa1a22ce212dc1)
(k 7 11 0xae01fe086c180dc175878112b5e2c656049a43a59644099c7f61b158901a47593061c338fec362a9e2752c9ac5b72ac7210e4642ea0aa1c9f90375e0abdf495e1c83fdcd3c099d873860edd557760420fd09bae087260a4e1c154446c722a46ae05f693090acc517d8b2cf934db749))
(k 8 15 0x558e419e9ace09217500e28640916e12ce2a0255c4b2101f211888582a081b50fcb684c88d8210d8499c33ce8ba36320133ca54046ebc4fc516e036f22d2fc9343604bc26b044b10ce8bec9d2689b830265a2c6c641c268178210ce98302322f042ba7b0e0bec1684424f56458e582be0889a53a121b1504736a585d21cf1b037c5a9b8b02c3af9b21c43a69786c144d0bc4f1b071f06c91cf06fd97c0b0d642d07090d2121b154935))))
(br 94
(br 85
(br 116
(k 7 9 0xbc241e0721c4b2f03c3307b700a5e02db9884484978b61e1fcbc1c35c43d07a2e5f6f0b62e0f9eab8de8129f447a38a396cbcb41b1e82e8e1474441a8eeb39ba238487846511f21)
(br 104
(k 8 12 0x3b117d6246e5cb380a02f8868620651cb4470d7d0621f19cecbc351636a222a3387c68844bc311b3b0960f8622def35b1088afb8117dc5a5f021b99e54d1b7477500cda8c50e76ae0ab443e03febb677a8833b332f051f468db8d21987645370ed72ce3fd2f054705a2a3b0ecdc1502aae173b1b0d305b915ced9c3fa46168767d063a3ee3627ae42f1fc5f5e76ce3717d7e14e151fef38760a692f0d07)
(k 8 12 0x268282e3d3e86c178f51cdc028646e17a70d070c47b964bcec421ddb82fb94f14421b91f4ec6429cecae5e1708e2c838752f3b7d0ed5c640ec428e1d4ec0f025e1700e0323978af38be10ab873bd5ffbcdf038840c833d8cc72abfa9187ba1088ed1cbc14359c1ef396c1e6f97e8e2a0bd448702bf83824d3c7d1c5ff28781e1a3e95c1517a5c27a399829183e68944057f0d0a25f2f7d073500187f4cdf4b5750ae1fd23021052ff48c0fa202aae6a174aad8072f033d2170420a0eb2b947672d)))
(br 79
(br 163
(k 7 12 0x372619210d0842167c925c010d8640d1681a625fde2bf9c458fe4642f8697a3e40d64a44cfba538b7147143b2f47810bb2ac101b2ba237ee0e0681a2e0b92236122445a2e488b4f56c649683d0d91c88af5f1786aeb58189161b2b4e1d85ab67a5b8670706908bac8046062c55570d0ae112308d140448edee6440c6dc06c597ef867b7515d15)
(br 169
(k 6 12 0x5a67036c8beddae8035d64564ec1488e5b7d1fe8293ecaf48bad206916420b6425f95f5b8b838570d15c07b93f5570d1f49557235501a23935ba296f73225b845be8ff481692f5d15)
(k 7 12 0xbb1920b969c9643c05eeb22b276055753115c2b8ff46c8cbc6f4f05887be836d25eba2a084ba1a910543d0f75ca19b0ad78ba1086b4d22d2172fc84f010b74e4d8a8afb0ad780ff5bdc68e50a9cf604bdf40aa7827c08a816c2a5f96f0ecff23fda72fe70716474a04bc01f3375e691b0b83819d46dd742cfa4d25e18db8552357911549)))
(br 73
(br 163
(k 8 13 0x1983f4bb35ae8d6461acbf265c48248df4a78c189955f0c540b5834bf22c9ae24070d436664986a784611b58734999a780e33b6035ac11ba834bf24f21e257c843302321196764846e519ae8aa05f6ab92118154d475d06c27c9b0460b896407ebd48cffa32421a7e03cd4c16708107e912322a46374f5408a91c883f2105506461a21e0428a1f743d4b8924c67255c3d324ce4fd1549e09fa560aa2b23d38a3602b8a7a8b5b19326288d6590ae29e851151938a3fb2b4db7)
(br 157
(k 6 9 0x3e2a460aa815b8a91c89722dcd51c4381ea36eea438548d743f13c843f5b81927edadebd9c2d4385aa21e0e0380fb74701c8c5b96e96ba2dbbc9)
(k 7 12 0x1c346b1ce0f76ba158f2c15c8794e23c583908423c85f6176d417d8ff56c458390811e88bec07c19557f8662316dd29e22c1c84bf2be3448c76c90ec420e748ace94f0d117dee8562a9a27adaedb81a2e644d135968a823913b57015235505214a3a88ce464202a46aa087c13cd390f160e421a03c34e221c9011f48a8da560bec6a6d4f1b374450d74c55344b5b5d3f)))
(br 67
(br 163
(br 81
(k 6 10 0x69743f12c856c25b5484f41745744153d0f56c5f6034640c7bc7ed13fcb041c489183fcd39ec35ae5438476c5076716ee23590e48b7670696e66ba0461fdb79151)
(k 8 12 0x1240cfb934109bfc951feadd389289124042419d54bb4e08e9d2421338b63fd134915b690dc9a118913745b5add385a2db3e08c8bec6b5384336718483f9b4d07ecf820d74e6e1ba68d6125e1b93467c1198109eb7e705b87225ac9e422ddbe285a5f1921222ed56d5c0d1777cf20496cb4845d2696edebc0862424b65080adc2d0b6bc7fa01a1312b7e708b6b09812f3d05b620b57d9c0881adf62690939c1f8bed362285f62d4fc96e7a6fb26c7b261f8168ce248d5dcd342d01abadeb75b15))
(k 7 12 0x1363141c7c1b150ec0cdcae8762d2e9983f921961baf671bb241c5121ca2ba0545b195d3306724c93246c1d7f696024579cc900e5b8ad985b4b16e454575a416a882a16c54b48c1fc957))
(k 6 9 0x174852c2e90b48c93495d6c6404e48d2ba01724ac2ee4a581f9bfebc212e4bf29604b48141c6c6719d6c911b15)))))
(br 104
(br 85
(k 7 13 0x310c44510ba87ec1df98268a0b908092137c2e8e5a0b83ee7726a1141789908488805f304f4947e8f832189f4310513c7c2bba9d979722bbe0145f600fa433c06e9e72fd8660453828645f65e06ae455345bf988e42b91767)
(k 7 10 0xb9df0753ddf09009d35b8a807eb0ff4f534043beb64d671bece07face154d0efc3409796267150935492241f13c7226e6109729a027d72612ce06adcb74d0429e120a01c846b5ca68e4645c008ffd7e1700e4f171722a9a325c8ec0ab98154d0845d9c4c0eebf9c1d242d1722a9a16a556e21170503))
(br 96
(k 7 11 0x7888090fd9083d2107a42660d7beb6310443d214d0d050ce260f1d4343ac38381e2104336729203cee23912d66a4200f4f4735908389317fc3f603b586828b82e491344f248bb38be0b8af56921e2845c5b1e85c3414170c9244e8b81a7a0a0e060e2b607dd51ce40ba39080ea701c0c0bd1812238b99909a84721671f442310332d83b88260f45750d1d)
(k 7 10 0x5350905c17d3125443c5208e2e4213c84241449e2e4372ce00ea69785c142424c64498cb58b9f8c3171ce3a0b8284b38682117388312f017352dd9ee79c741f055cc5715c0784c5edee59c2b978e62391273b9eb19c2fb072afb9b0f172149ab))))))
(br 106
(br 148
(br 138
(k 8 13 0x12a16130327550b7a516b2aa10355250b7bd7382803574905f14570285707ed0a92062dcb717d828e978061fdb9ee0bc3fe833af29ef6a0ff2c09350645c471281aa85be83a0c8b82e090ec8adc791783a5b93ff1ec3250751e15d24d10fdba6042c719e41467aba48b81d7b38332dcaf1605e178a1798af8194871a72a8a7670fc944e23c14190bc14ccbf29a13744ce1469c942d40f9a72681938aa251a6060183e49a4fca0afa2ce5f8fc9457029393e42c13b890a0982958ce5384c9c7104e4fb55255f750d)
(k 8 11 0x1302d229f099a9083eb88583a3905e943f0fe95c40185aa9280487ec740184d293802cf9d4252fdef8ea0b874bf3a200f9c0305272d024175f00b791705c0c640fa0fd3fa697e4171f0bf6277505210d18afa290d42d0f14b88f14f1705bce084b4488b79df4d41721485915b99647a681f3b38e82baa9685a1f4a244c445a8ab827c898d78425b968122d910c42111c0cb5541681ff8b90a892262cefa2890af5b71160fd570f49ab))
(br 140
(k 8 14 0x1763b27076de519f43c5c03f59c0aef9889e73438b80bc98062ace7589c0f86a3fe14677907b210f034fadb6707d17673bb3e71d034ee2f83f165a045165a1d86c2d2847c19086a032ec7e225a498231e089730355088623b3d5ccd4564403204062a03f45d9c8f1079467395045a623b023223b47fc283b930d4bc05d9c0e3de40f19c6707edc9763f09d9cc46700fd67913bb316c3ea88f803673b19ce52d0f8b49)
(k 7 10 0x1b66ae61a8b9049a89c884b2299c5f9a99c52660609a8b0a42898b111426d4b30285ba84e2145c4c4100d541300d56d5d59c53220761421414d417864479382b38ea683a3e2a8035567033d39785e0a7903270b0d3b)))
(br 138
(k 8 15 0x4cd33b89c07fc6c3a3fed66960d12be858920699c7409b6a8e713b93e45ab391ed86e26877f337338e93c8882171924f4a06824a389726d425cd1d391544725497cc82324249a2448d92ce324249a6717fed92267148e21a0351c0d7101a8e48b391edda8710d3381a671a6de412699c166f902ccecf977c9e63382d9f202d5472e4f9904df22ff01a7fdb8a5c47034948ed5f40d096da4ddd05823a681ade0b23b50df24fe9dc67c915d8a3123f325d92824e10406ca928e81a3cd6b2a4a4e67cd03)
(k 8 14 0x6d3d7613c5e62ae21c5ce21a8dd763367c62afce3a3365c2d571c86698fa86f1e16b379ede94017208196abf284cb705a51c1d79ca2d7d57314915c188f74d08c6c14d4069f8df024907e1a322e388b4742c06f1faa92479169224a68b80c5d53e0fe92d061c0fc85e661a3a188d37e1a534690bba84a621b4b6e02c122e1c49694036d5fc20cf9a20f31063a2cdbb035fdc44b3bab8e9c85acd12da22a8b45cceae68b35c40142cea1a4f9fdc482cd6903c9)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch608 : ClosedState 0 238 (0x1002020c000000000000000000000000000, 0x3fc7010000000000000000000000000000) :=
(br 91
(br 96
(br 113
(k 8 12 0x12e0fb1908d24675300b1924ea808017f124e27f2fe825308ba7554ce0094c53170170ab513f7553a235a23c02e60d71e01735505d9c870e4d71e74809951ff56d49a0222be275cc00b08e405e1d843c0d6333b1e01735505d9c610817b8f11b44390ebb6130127eea86187170096b8f9d1105194e64f96bb65a9f63f6460db4d578bf74249110d0fe0fb277bc6500dd8017dad1a222508463f646c27786d1168a986102a145eb44d0179b4d653c49713d1470b63)
(br 153
(br 175
(k 7 11 0x10e390997307e84081b396df56404ad17aad0ff868093387fc39a5846ec397b01a9022b20d26464721e12ace0600c221ff3d8690a070fa2ff470b104e472dd964db00e1ff7d37f82211fcd9c724113bd80cf8520440c11014113a0475437d9ca8fb9b013ff9856c1847f60594fdaac0bc803aaac81ce819c4c08b5590347176b)
(br 168
(k 7 11 0x68e4b3186bc0437d8c22706d783f91ca99242edff66fb5987fe1f9ad032020133fd7b668a5ac7346019d40b2f203b3328b83212164b86b1872ad3a89707da4d362ee24f622cd6b035a3e5cd559a7696c398c848880703670105)
(k 8 12 0x12607f879cc97190024ffe021ff2c99b2e3346204dad5010f61a026a5ac07fea4391fface7c3f2530cd710c4443fe25444ceb2335a03d64025f67c2c03ff3f5a970d63097088c858e4a903f4899b1048e2220e6b586b1389ff527703808a0ea811a903ce8bec03f43fe973dc08675919ded8404143ac38e40b3b905ac4b0e806b6258b872221ff2b41e37a081239208884e39a17b19a8267335c419d840684771dcc446237601c0cea0aa2f5a16089c8aded01c1404076b59db)))
(br 148
(k 7 12 0x72154cebe0233b5d7a03424051600d1c1a071019d09551dc2c81a382cdba7fc133acf0232318c73e0c61ff5683d5464d60194f5e10f6baefe1a2e3a8fe1a0081e0a6f80e2c2cd6a1cd763458baa84b0300417fbfd08035b807cceab2cec23386279918780fcafab4354c2f6dc5b918cb1862b90c436cc7cc8d646d8ff22e090d69f23af7fad29)
(k 8 12 0x2c9aca40c9495aa6016da951105f1119810354c0400a98a4474e841810119630eb760ea7fb01410eb7630823d1b77f870a76e276044ea3f57c5b490159671300cc5c98e6116680b0811bd888039aa639853011113a32c6124386453b707faf81298b2876101670511c0b5916a22a117223520185f759d09f9815088acb3853590230561875b3c42f8223302530a4118739276de140975410f))))
(br 100
(br 144
(k 7 11 0x1d00bd17f1bd5c75078e218eb6d5fd1c1c175394e2215d551e4e29ed400f774441aa93ab83b38e2318e847ceaa9c8481b0781ea68f0e49b1267c9c057c0cd4c7b8f02e925347bbf6d453939c40380817074905ff7b8fb59fad09236190a7491b278b3b038c09fdeed41c40d4c923fb092063f95ed5541c87e61c1b154441fd9c40b0380e499b55036315)
(br 138
(k 8 12 0xa93a4a3c0c855242b7d432822b5136a2b1e0557c0f05871108eaa08f2b02ce20864a7920cb6a8e1048fd95271b0795f9b05f6322089b1ffab49d4c2aac856cf816bc1c79271ba70df29f27c368f07f8999f1909d8f0cc0c38925ad684dc4b2af8a888082a265c51222138d82a1e161045f60d5115f010452454710997fd88da827c141f61bc8f3ebf9216bab3b9a4c91f2f72641fa4cf288a089d13b2fde57688c3c780501404eb92cd14fde3ad180127e828b513ad115339)
(br 102
(k 5 8 0x40aa49d098790e13fc32878f57411121c226a813d511176add516babde6d9d8f39)
(br 156
(k 6 10 0x37815256059f449d0a93832b3ec544409c6d9c0384eaf6add09d640c0d99f62843fe5ff15110102e4389c238ba75669d9c136e04424770ca5ff111539)
(k 8 12 0x16e6ff073180a0906604111b2bc7fb150100e0204a0464838bdbc580fb71c80067ffca1e728a88c39922fce8d13945fe5ff7aab87fb26c22ae0611c1fa7b23e41ec92640fd0afbfca22731e094aa0fe889ba2525c1b3fcfa38649daeb3e7f0121d5c44008882fd88cf9ff6ed40305502a708808c62980802630925c1fd2b83dbe889709b01b3570315ca767b7097054fe8958f9b148958fc9392713)))))
(br 102
(k 7 12 0xaade0e402812ad0889d96c0c4662c6fd09c8bb6100b7619379d811a18f014104e9b5ad6c7919436aabcb58bc790e011c9dbb861010034e25405851eb61ca550a776198101a715b422314c04e44113aab42c2764e1d8872080a3b2701a715c7629348aa691a51fb52029175e0dd558b175f8120c2319490823287104059d27a16167)
(br 94
(k 8 13 0x3e8280847279f192fe322ced80f6e2589ceeae478060e06c549dc4018482af64bf9803098f1940e0386d6ddc3289f6323903e48d223ad803471527553cc0a82a5fb11025a52eaa2d897eb12d54272438bf8575f47ad806136aa06c62a4e1a096aab61c92c240648f6b551708ffd134a3838061d05c1904dca7d34cfa383e48071777b912c8e068f7b57d0712c2a027d9be46ff25c1f422ff06ed5f5655408bd80601e88018880b2c487208802aa2afaee6596c24808034700e86b5161a1175a01a11b273b)
(br 99
(br 92
(k 6 12 0xc4710d052e602835fa82aa8a592028a5933e2f82fb05061950bec155452c9138f41002821671e620331e62e6aa1fd54345424809c401508530514c95610141c93b)
(k 8 11 0x1b77c4424a11bf3a128e26411d3045b6845da5cc401a7f4da769601cb90057e3e7c010a7e20a62298131e2980ee961013bdf41284622751ee43507792c282ee4d8740ec784ec78bec5561a10073ffcd992c2028200507d80f07dafcdc794c3b4068584ec0891850efaa80a740fa890107daf80228556240107d82cd8a8ada90645403d69480635aaf93ff8565433f40788a7feb5b54c09ff66da26ce6c91ff9b64fd0501917db68aa0ec98776bb62e6d44eb4c908f6d32ad5f8f0925))
(br 106
(br 88
(k 8 13 0x760155fcaae889e040d85d1fa81490bf240a3ed1e1197ca4958b07088689d8c554688d81d6050744dfe0f9204355551c6de40ddc9058c41111e66203a08a1530d9ae44cdc09dd38090e03a872c03ed804075701c490122c920757553101c03ba80fbaa15526403ad01d5cea658934e03e6765085707eaa9d4db1d94e020e82c22f4571b5f248ae0e1aa018b071544d042a918359d0879f81470f0633cc0a38ae25b2aa89dc97a0641eb47987033021b010460f5f17e847507533bb7)
(k 7 11 0x2a1d504444108f7da1550a155152d9040441756123c008a91e0e467105c1b5bb96b00407f5041c2b5e42dbc8080b1636776e358cb32d5d8454f30ab5ad614207f31b5b063575511e01ab99602aac22a6212e84eab71e40456db95aa64911c0611cb67fba7011b3b27))
(k 8 11 0x12c030e35297154ed2c34298750e760ec6c1edc94019a5540d05394c04c4146d6c2981adc1a08e0206b7002aa80818a60175406036f422480355014b1b3b27003da8d9da1c47d489276aa10201b987111541b06fcc06d7cec1b0d552705ae2af9e6fa76799a372ae0ae9be650895b525b4aa8683818ea268074df301ed213bfaa8681035ebe020141d4c6cec299d8b69d87b9b767)))))))
(br 119
(br 88
(br 67
(k 7 10 0x36129182979df036020f83ccb6a0ec3a38031b550b28e21c45742aac88a791d07917d8ec3dc8320b236aa0a2f83a0aa6761605307d816040c03e54ccf174d08e028bed4c5d4388c110d171d851240b87c5f62783e54c050460ab23609a8e460148c3fa023054ffa9d0a14744a9120fb02c085d951b0391)
(br 107
(k 7 16 0x2741b24ea80b336be038a09d8b36050264ec63631948189e8713c17ec3b16044f1b1d01541644d1423e44d5604ff2dfb26af80e059d828192a5b15e05adafa6ea83b25450afcd818bb024e360d8b62782a299f723aa6092534d0d19e9aba4504d533b0b0a42d4749fad7630917)
(br 83
(k 5 6 0x14c06298e81d3b03a2f72b20d806ba00c5ee42c53d0b74060e80523d5532d)
(k 8 13 0x48b8a76109ec62e3a1db54d114f544907722a74e3a14c533b1d9500b531b05aa6489fcc50c591e1531f3b06420d081e8aa69e3bd222c64362562d840f14e0f9104c2ced4c0c17009ac8fc989e32488f113f085fa460b7a53d4c741709ca707c880ef08791a9819261700d242309e8ff27e80742136361d70510206318e813e9fd8113451d879a38edcac81701d8c9206112330e4908d8c76442d5fc035727088b28e23dc8618b5d07c01193b0bcb))))
(br 94
(br 108
(k 8 12 0xdb1f48078c50ea6b602807c829898c6f544d30c7ab66298c0735828d9a869092d8974f188b632960293c3087c5836962de1852135e524c7ae0e1e4a69ed622d6e1c5c01f2031624a24bd07b186d2d88c5988c6610c62e6119007c8cc5e18c222cc78631b08c94fdc1cd618dcc618b1d938181e050c5b50f5301b030506a11790140d2423f98bd197b0a60a3f963310361ee49983e03decfea6de748a66ac69e1e96c15c6512220449a321e6379871d)
(k 8 13 0x6b201cb8066904e06b262035534f1d1f21c87b915cfe1a5dc4aaa22f2cd70571071708e1e01383e54f5472aa3fa1fe2764b882803050640793720e87a071cd161e065ab606cc4d708e9f720da7929190647f07633117002eb98839ac0c28cf2c69e3a1208e1e3e187262ce280af806078896517870b78602322c8550dac89c0c2446d64d40d8b98a131d1f06c06020a09d5e362b40e16cff2020a0d99be87500c351d47450f533b))
(br 100
(k 7 11 0x14e6c87353dc729ac38e88a4d131681cb883c34d12d01a9a2e1344d3509a33933e324749a2713410713402eb87a5339314a631a240a2e6a3a3e01a948b8c8cf174903f20ba1de54d3409fae220a2398ca723868d78700f87d7455388bc8174f318c631c38c69e0f9044634f0513a2e3d89351d5d064630c7af4607f6820a2e318140c631d09)
(k 7 11 0x1f3508ab6118f888e9c88e1a86c11d08e8f875448d847654c879d81dd08b8021f0fa0a766a4a1cdd43aa6cc3350f5b16c351d1f13e573a879da2dc857f99887c1b5b00206008740041401cad6bca98d9d9382703014741d1f01d0403fa0eba87ec3c11a98530f03115b2d))))
(br 154
(br 115
(br 108
(k 7 11 0x1a40e8fec1730876840f1cb1e020772348049d01d844cbf8ed098a0c81c040d9c2300815b42463b22cf9a00d3614318015f4b1902fb111d19c1cd6120352c3787f623f3e847a3b222853a65b3e059c631d610b30dad0c28173010327)
(br 100
(k 6 9 0x4e9c82606821145c0eed40d05340f8bed3a0117c1a509d8363b41910d4351943889862f948114ac0c781b385f62c08db1e1d902b50ca088141591107c038f3909)
(k 8 13 0x5ce081272cd2e441396685f095910e3e2cd52da6680c781a0ee69def83f411fbe82f6cd23c4c2cc483b9a76ea75a840ec0d6473721ce6918555f3441c3a88984240503f443afaa5d48721ea48c04905848f0307c10034f9ace2e58422b381b346683e52824783424e49c2701f727630811ee90e7703722e17d559a010073b050099a19e3b9bee551391d08078f20c11af8caa83b8f23c06e40d9c0edd4675083f5544ffb853a2db07154b3e5274191)))
(br 88
(br 67
(br 79
(k 6 10 0x1e404894901c14524a8240a3302008b692291122279122139e5b19c33bd824ae889e49cf1b0140c624b60a9200802320c624162cef02c4191896315)
(k 8 12 0x5fdd32e08cd01a70ba01166740fae8a8482c8558c150509054155d34c5c761402c38290164f7420c280a67c282487795d0f19c111002150902fb0aae8e8360ddce88194028b49c3b55b374c94381c3c1161c14096383c10b015d32f46c0f87e41989c1490091b149160ff024650413f43e12b204934558c208a80e19c134da28508c2a076987f46c14233bca723089479f6a50a174c0a8c8bfa4f630e7096283fc0e0a1cdb523151f1d91))
(br 85
(br 107
(k 5 7 0x30e1412223448c0e1871e8b0a5688bba4e065c8ec0e05fe4cee88ae86fcb11e2fb45270b)
(k 8 14 0x2448cca1439f224282446d40c812854f91214122261d3033aa9d0c2934e1078a15495e8328f07d82a3fd223d86540aa481ec2bab6b5b1e06378072a0364fd4529e444503272548203fa4fda729c8a160a81e88150c93f444415399a01a864655875c1417e5d23e08d471e3211e461f8905791ebf7d1a488a0324448dad6918610b08e45958c13ac84567ca873440889842cd308d941521d86841da4861ad8f039105cb00cb95966865b50b5b))
(br 79
(k 8 12 0x7910582208c080f91d349ad04eb50b6309316165825e8442ed52abeb6134631e47a498a0fc8a4d15682e81dd494f0b28a07a7423e0515bf69e4d09a2e5e8d8044f291348513a2ae63ed57c2905d7a3209da6810b09e8a4d5f8f637901c4ecad680e7701e840403c7864d30b1700fde490f3062482d664c6c066555482c22f4a10598aa9045b14fdfa69d5d15089918f0c8ad09c7813077e63fec4c7c18649c8b0c95a738f0732c5d02d55be63ef158105)
(k 7 11 0x6c175c1b791e72c1137ad8d73c8d8f29a246bc3c9385e589a1b308ee0b016c3de0a0158491a10c322ee00b02c2179608127cb0b79e9632d419025874c09087afa709fa33821bc458127e88fd40cab082824e68de16c39605816de9d5b00e9e012ba32220388a5d190b7917))))
(br 100
(br 85
(k 7 10 0xc61774d3c0300d2408c7af88fdb0afb8fad631a692630447a3e6b121753c08b1da8926307d3cd68c0d8d5148f0310644478c8ba8f1505cba62a0c388828111702c47b18c6320298e1c4575e41111e8a1e8fca8221202ffa7f4f734df114139)
(k 7 12 0x73aa4780a0d1d8a83b3fd8360a149ca0818174907683226b85c26cd6d5040d34208880ed0464445c1aa084135116301cc60d86d630fc9a95a0235b1ebe7223dce17b311f67023502a35056041f7de0a8c62607c5d682818483909063550300c2403819bc07b5170d015491b0e42e0e57c540cec02a060a7a1b40d0e00a89b50315115d0b))
(br 94
(br 49
(k 8 11 0x451383a139c8a831819a803b9050220fe898c633fcda06aa8a344ab7392125c87b3b00a760fd01a3165f55500eaa0650e5983aa86813d7b9c90ec45eb996e5dc076d44c6d0347323e44d8c30a59645f6aa1dbba28b8360d98524184675cde2e138243603f6b9176163314637f6580f4f31bc811b90220ff0f79adbc4918c1f60a8feb828e8798f0111904454041407c7a780155444562c1d0049c448e61f9551563035d)
(br 42
(k 8 12 0x311d8553b750ec1c00c4c242e0360b8da06aa0fe84898aa093b75450b6aa0d06a048baadce4801aa834762a034bfe1d01ad938051b186b95b0da36c7aa2686c1524ad9a83ca68886b5c82ad8b8493bee2449a732422de29d129230d25bfc421cf44e0a66028f29218622f31e3213879194c8335a22c63a054141cd6d7c150501059aaad822f2be05444163c029e49c151100cafe1855556d241d07b34c4c3f2222a2763035d)
(k 7 12 0x195572400fcd6c9c3477139d8221ea28b6648e8551503275d077139d8a8017d40d54031d86d03f54503403b9c9090076e869dfccf50c724eeaa3ba28b87b02eaaf73110ec6d537f8880fec060fd28407e2221e4641dd506bd71103e517f80630bb8078cf28297937d88cc8c28700c037b6b18435c643c447514378c68a3a1159f2a103275dd3)))
(k 7 10 0x136c30ead82a89888df07e9d504240e9c8763453f6465503b9055416103b0741092743a688ec0c05ffd1f7072aa086fa7f28fb1546e045ee644630d1911b1d00a0298aa8e663092d892893b0327)))))
(br 77
(br 115
(br 149
(k 7 12 0xba67048ce09951644eb6be19e6cb66fb6a8b60442657db8426b4090508fd1c9fe44d875f3d0093ffd7b545791f64f01159035f0981c50bf931a8c243184c08070917d80517d813adc4813478626013824ffebf95bc3004567140c26057c642f98e842c84504ce3389d74140c55427eb3ac84e13b4827817480e4fd675d0961)
(k 7 10 0x42878c4a3231722e11807170f0d37c2e635a1150aba2f83b9846072468a855f334226071433223347441c50c9c82822f2a64653e1c5d2582701d3c6d1909027e9384acb0830d0bf81c1e02994196bd46461fc21043c41070617fa15ddb9163))
(br 100
(k 7 12 0x48d45d0e8b1900c8e9cc3804143688c1b220c8a40d8c0082e81bcc7a8d163200c3fb074e63c0ce5b1e06020a1a83a1a01c340c6d0548c1b22c7b607402220a58c47828088b1925d8c340c23c140c05478e9c89805c7f6791d00888798f00cb3e1bc808678763de4340c1d83a0a3fb06c05090e9ac8801ab381098f030766683fb11418f1d395f)
(br 106
(k 8 13 0x1d0e321a81c942c21e3b0e0a118eb3e1a84807f91878879f07630f24781875463224422671d1a8060719c763c27038ce6a020a0da015d47f65ac21044e670d424c46d03b1fb1fd96c8b1ed8088e8049e320d6631201c0c3b1e0ab43660719cd404140163c020620ae403b681d051fd96b0b18981b011e430c7828b8ce33872231e3a08c263b207145b0bf50232610117223f4b45c339fe4169428947d8b8fec1400e5a7ff01045ad6c6718681013596bc81e1102554e63c0c0462f231e5c9a82d0379635f)
(k 7 11 0x2f2a3190ea65c8c7803a063cc206020a11e07790d2859a2d65b082abdd0861a1cb00cd6458c13cd4644d0381d913c84191350f630c6cb611430e2b4658e44020bc21e58c23c0c14c6020458c34a1019428f1d0a11dcdcb61130c2150063c0c30cb40d6c014241503913504430e3c64b90703795f))))
(br 70
(br 168
(br 94
(k 8 12 0x9dea110cb63b57f4baa8557d00adb7f071dd1fe2140fb67d250ab6a04555f7d426877443dd667c7b4fcbbe84fb04542f6ca8e5a5a80213cf802d603fbb61ac3fa03fbb7eb6a35e888bd84e27f44448323fc01db0549ed5fd740ac29a2ba0759c030e8a9384e13cf8ba1e59c9dee842a8a90a0909c18415559f62af60aa144f3f2e00c9d65140640c0b2f61ff7d53010f24fca9998392507514aa4721dd621c9516143c27228641568df4fe3e878095a0f0d493b)
(k 8 12 0x64e08a4ac382cd01f1e03d4c3eb1845853c1e84f86190309c82c2021744e117b09c73077f0030927970d2d07425c1cb51c760e852cd2741082452509390b404968883ba702444343e917b41902845f5ed2d284779ac2ce2289c0fa681509110c3ed093b4f24e06023b5341b1106a1f909e240713f68186822818489f3b6cd0403cb8ec0c9ce61427044b407968112d4f610b41540c9d3fa0ec9d2c3096888085a3527f4961139114732d6b59))
(br 175
(br 106
(k 6 8 0x48838e60a4297d9f07214739f0f2d0241c84a28c2018c22e0e019dac2125a46058e45991809450f013b)
(br 115
(k 6 9 0x3f8c8683fc891c380708c3e458ca95e87b0d0ce0e0386cf837d88c36a6b41903a1a0661184231ff476443b390f8f09b27030f5341c9e807026185f632121ead8a7396101)
(k 8 11 0x66ad844047056c3402eb82eb6c20175c348d85da11d1fcaa4109359108e348786a13bc808340c4feb9409230126a1b2219ea6068ec0c9c2063c0c1d878354c24e614114b627715d01e221951d0b42006a400da9143d7407aa96aba16e3c390fa105ba18f16c3c5b5d710d7b21c07278015b875d0b6ba070a6ca1e1afe14c040d4f9f63c038275b0f7122a02fe9247998ba0e61594017d0f3b0b)))
(br 115
(k 7 11 0x73b185cc0491398073fd686b18022ec38721361404ec2986d675a1a1e1693e7200e825a5d9119a08aed481c0403eb449d6d487fca97b1675a761b1e0783a760e8267c033083992a2654e404a903a1ed21ce8fb548f8afad077f2b4ec34072eb583a071439a556707f871d5d9123)
(k 8 11 0x4782d45048b8742d3085a22023372cb61a1183a50b1e58cb8f0748e8c43ae8878923059129c790ec140c26a25b44d350d1fc460486c880369d4c20d681938061d8354c24e61448c284e30a143c07a3e7c1cb442879d876078b67c099112404d646b23f80f1663c1e7cf53b82b0af603a038f7111e01a91140fe80fe8cda8887bd863877f5d16aba2143c275d7105d4fa48cc1f5a4fb1d087a9eeb41573637f0d0b))))
(br 63
(br 175
(k 8 11 0xb65a01424018296c883b9123c14b6c20b43b1e044ea9f0f533907927030746a13bc8686a074ec16440540c0406939021203cf4763c019388e036b4f4740fecec550d0953398500c02005fffde008ffc4398c3403018906a872263e4423c0fbc6a020a05b1e060061ea61a1a80c056c0073bb50ed549c5a0612d4c50a284e7bb511e4eaa2d030d796700d1d1cc380c8ec8b18030f020c4b38b40c67b38ec88090f398f00ce1b39363d27030e439112040c24136067ff09d0e018c8071f863d2d5b01ed)
(k 7 12 0xf55a79270303b12790d14c3e138243d238e829c80705014646306c091130827a9038182808a665b186b381d05014641682b583e088d414e56430c44b41214c7f21903bade1968ce4f12064780b78632060208c7c481211630d0042d802064e09056b03b1e3b09c3a09050244e1d1f39ed))
(br 94
(br 90
(k 6 10 0xc907447b581ae8770d9a87467074d6ba06fa2e8079ab386b115d7db501d09c9002220081aee8994014720612268c3351d4745)
(br 72
(k 8 13 0x90740193809ad7426a390a125d0351d473444707f64f3e6b5d7ba104d635d174ffa0a81d090ac289c1d04e061d635d7b136bb3e138ffa002ba4ef6238e44f3f432e07803472e8318aaeed8158523889155d0f9f13e3a0e848d6bafe1553f62a815030ec28480d58e7c74391ac540d1c0c878e91518d1e3b3e47b5aebd88803f69f470903c4e47150301fb1ea233e8e3ab20d8d47d0301aa6660e80ea9a3fa8021ca9be83a5321c66143c23854041c8bf4340119493b)
(k 7 11 0x33845fd2e12ac8970944554343bb283249012020aaa07a550f7d33a14250d82a3d0327b53b39c7fd21c870131055a33e5bec1b27003a2d60776c2ff6880097eed43c6dc7b588bd84e0de88da013945fe35e8888ce1106c07a36afe1345c631b09c15d103975d)))
(k 7 13 0x1f41a8f1436602064e00c9425611aee7041dcd1dc274707504088187424e43f9720f3f81a783b79048c39a02049ec0904705fc3ca49d86b3811451da9a1101109450457408a282289b53b03010064e044259a0668408a2a39d8e9cc280fea622128a33dc84e4f6104fa2938cf72060db02044cfd532b5362a0a08f6818484ec2020753e11453901d09456b59))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch667 : ClosedState 0 238 (0x2020c000000000000000000000000000, 0x13fc7010000000000000000000000000000) :=
(br 142
(br 100
(br 138
(br 144
(k 8 14 0x9200c863205fa2619498b22414cbdd5f42997b9dfc89738b10b2f13bf05e922483f41ec3f2e70b39c75fc5881f34e126c5ec07cb7c3a9a32560eb5d7e4580e862c40c074307caa871752c45e16ed07290ec42cbc1f23c83686016865e0ed7a7fc0597eb85e390bca6573614cac5cff34e03a2e58a385887da11e1e8e0c8ba4bd80b0fffc40b7b1303a16038740c07d85f5e14cacff20adec2b231ba865e2fda74d5f)
(br 149
(k 6 11 0x65319d25da338cefb9202aaa123ea189a26f2a2877cd134889208e49beb2ceea016962197a1d7c338ffc0b2f050700583ec3ff02ce4f206ed10e2286be04c24df670599)
(br 154
(k 7 11 0x7476cad88deb10a9644cd88b2cf6a05362669933f98672687675140c115d7941193aeaffb671ea3e0548dd44c3521887b11879a3a2e0ad7c244567991104c379174cee0d829b517b13310e2e2d6c456642c05ec48c96256c4223dcc8220b750124d194389aa84d090882d1403a36290945254ab623aa543a8183d89858e848882621c9f2467567b591)
(k 8 11 0x7851170494998522f21cc83699258968a0862b121fbebbba9460985524470b1142607421a3a56c69c0b1333890388acea192a1a826228e3aea721461e95130ac096d8a4d40185b06052a5e26ce85ebf17e8f9b506c122fcd4749a8a015b63b4ad7e742481874bc8c1f07c3d7e27122480b13bf0b20abf03ad70517eaab2254148ebd9c0303a472a074ae757f120e954223be5140ea2ac8119d230f7591))))
(br 141
(k 7 12 0x8c39009689a10dc474d21a028058841f66a23a750c64992b813911da261b12190475f0bea26367f89b3a876f1e2e164223a084741415f6ea56068c76e6a17e4c9d08445d50c5c0d09b742f89ab82ed29a09a44423186e0b38e2087b42117c11da1a0ac6aa76e1142e1a161a82fda429a5b8ea33710e29a1112d4f3a1a867e01762a6035c42e0b4315)
(br 135
(k 8 12 0x6d9d0aa136d1b0da3649d50448a859b4920fa9cae05c4828d821058982157c8164fd1ce36216d5504c215505093502157056921b820269257da4c8409b04cf23215701e0983a4868d8d71a97f40d6d028b7672de74098b6ec2d232119091705a051702e0ace06a05d8db6d42cbd8b36a8a2605c1f2230686d170589aa81a5a1204cceea288342c540c0bf40a9204d2cb22e1683c2a52cb22e0b13091c42b09869f819b701975510376a713f0d0743)
(k 7 12 0xf8b2c64722016352101848162e1f81d4409c8918c8136301f33710166610c5c1c8544770091155a9064c60e476e0999b1e03e6642a218c7c8d5c0fe3fed072b01fa6a18385107e503c091f83c651f26003838f170a7514d3fed5f0d))))
(br 115
(br 104
(k 7 11 0x4e2409d9887131357e243eafab948b57f0b564050362697721081d63149688e21b917070e7c228a244c056c3662eae3e1644c07734cccd1377038059d2b9185f23184afa608ac2e92b9d170534d0b14c97725cce816165d6e6fd1c0279aee1dc15665723b1953b)
(k 7 11 0x80141b997e261491b582e1c97c567e0d4be41813a6167e12cfc1dac1709ff1e85ad9ba0bfe2266a4b3491e7b9c56c2cfe1c340530f5b05cfc85d461ad8083f908feb71e086177f5f070dab612d6d0cfc341ec837d10af8fe17070229a213f0d292d))
(br 94
(br 116
(k 7 10 0x134cedc1f2116a8863b72b80e32622f87f432f838681882a58993116834acb3168861aa21d4326223821aff8878683c5906074b65ace05a0a2fcb41aa6b61e1683ab61097c4490ab88910a8912636e2f1e0b544b73106838c614c9706029985325c18cc854419b8988a6630d3f87)
(br 104
(br 138
(k 7 11 0x3a664b1469205f147115dc050700d47f1053470df50141c00cd57c532b01c0ec4ba82c09783d8c86832261144c45817700b5e418785559022aaee838901b01aaac80884c6c24cfef6aeaae06c141b530517559038186a0d0388e6891e0c4759751dbf0b22614c05f1134700ddc1651c3c79a3b3ba80539c0b5ece2907b7)
(k 7 11 0x1e5b838b8c812288fa980c9452c0e26c60381a34c4df40140c3a268e07090a20a03476fc55ac0a99ddc5f89855d4cb0145c5cb38e83c38360902a37aa089ef63152c436dc8d8620a126a0aec62b9a8c77e01e0414242f18c340889a28ef05b915038b))
(br 96
(k 8 12 0x10c1fb1e0f0b6b2ce35864a4089f5540185413025e0e60fd6b03d6c35aa848550c00d556c59671ac5c86641503c2aaa6703c21bb85d8e1c3cb1806158b81ff0a83d541507b3c580604de46d12d1d0c5ca464020b98f5f4301fa27c8280162c4c5c595c85f91657c1fa5c80317fb8f2a1aa80acbe86e61317296b070eaaa3aa381e0793fb471150bd807a19d4faaa3e88609989ec440f714719ce242438bfe7418c7363850e1dc40a84f98317b5077f05fd4da388e220f0b137c86f91147151f42e78b880f17b507510d)
(br 88
(k 8 12 0x52b8236e0555d0e07e8ee27723d4ea5e62014647d3a978b20f0160c2a83f4fb62065f6d40cbee9ab81f6e766e973a65921029831310601497a6320113b905e20f2c3cabfc0fb173f1931006320c8145f6015547f0a60c6409c1baa38179a826060a02760e0180e6a2b0eaa614d6d7c1e44cd43a81fa3ae191c4f2d8e1c238b6063203a496200c2401aa8d8ab1c581f8caa83afa5fba805f4e4fb5f83073b0d)
(k 7 9 0x135cc4caac581f0e4380110c3f4ecc66a20c81917631fc6b0ccba3802dfb998c19298308325c9f2e60a8701133742ffe0c8735e99f8568b438787b1efd5ac2fa3c3c785f51027ca3a88c67fa623804870f7104f97f83070d)))))
(br 104
(k 7 11 0xd4760b57b8eb39d9b5d404ee4ce76920759c1301424049a8a8560f162903629b900c5fbaefb39d98836534581b531be8a350d99c74ec7c47d1828c8d8c7c0e5204396ce18cc526c30e0551bb74edc80edb85505952311cb7f31a32a9d5575673b17)
(k 7 11 0x5b87cea0ea1321b5188027b96fbe7610e461317214310e425aa1edee4433ccc4020fdb80562eaac20bdb9dba83b380781e2c118b81ca47232338072feb18b323289c43c2d879c80297fd9c0e82879b6c6c2ea0c6ea860217c0a4605f23178f09d182e73756b2d)))))
(br 115
(br 134
(br 108
(br 148
(k 7 11 0x911184e0a1884c26fc0914c092fbf02ca609d4c0c6f2b4560ffefd2c246c01138d3030b69e021609eec251f8ffcde05fe36030b09557d017423782c24276042403610160602e044baf091bbf0bc2b81b0a6c05cc091d84e1c5f4a616fe2b47feb31185493b7809f8680b7f0c27e272329)
(br 154
(k 7 11 0x1489c67c3e6c884e0a6ce451466dc89e6430a284e065c824d4cd1d132cc05448270fda0d7ccdb3130bf8a0120ecdf52c34c8a9a005f56cfc14898015514be93b78ad45418a940805df006cf4c44017314cc801d32286c2dc3c48610173314fe52266288afe4d896b6020bec04d3d4c37ddfb68d31101097d0b)
(k 7 11 0x8002aac27efaee3085b3080afdf434c06cc015a9144cbf99111d37e36162d89c121fbb842166263f9b04425341309e2602dfbe93609afc24340c0052df40044d3c356c2889ede09f6fab3d3130d49156819795e1b4f4247d05bf1b0b53)))
(br 104
(k 6 8 0x84710b1642117b89385211bedc821b9172fc1b7317e06528210e955f02c4666bb899980b0d08ca41c0596626df07e81c14d0829a1b923573b)
(k 8 11 0x5f826008ffd0602c0c7e17a0c26fc27d64948df41186c240ea37062bc4cbc26fc0c286309283f44abe89aa80b98170b23ff5f5f818ad1e9f9194866199d85693e506233b08c218082e4fbe8abb6122ff02c476a7e0e07e16660176afe059f839086932379a44e8d82bc6efc148d642454acc4c7715a537a662ab34141ec042c661a7e023257d068776591949f81a17df8a67409be881130befdcc188186646523f8e23ff1186a382523082262191a6dcc1e6de46a93f0d010727)))
(br 104
(br 154
(k 7 12 0x8fad0f6cf969972b28a0a124ccef83f42b438cd76c4438ad7407d31d40f1e3aac47c6795c5083991321d748f0fba81c0466a65540b338f732ba66964110b00d9dd40e0a2082c20bd96404c9f36ba6ce0ad0e511315666c61410e3b9b4203b9b43620eae50a439849a668ed0a28870380f4243aada8cf77e98f71da1cd05dac81aa9b61fdd16723)
(br 147
(k 6 9 0x3614595da98ea006ea36006ea37e2b23a9a2997b66dd82833f8a39742cb3c290a1a33893051d753319c5201a141ffa159dd4850d07)
(k 7 12 0x3363c0e63ccec43de282f0e67c78072b1b1df1e06ce2c8236721c2ecc00ac90a0091fa4f9215fecc142141fe0203fc648536c23cd67b3490520d451623f8ebbe6998826b9359c33daed9441c2b038144299d896acd0390e07604642e1b056795132bd5a8701d3fc8b98a2fd2b0118b94d690a292b0701fdb0e28c23d84d7f2e119013f4e4f444c0e2864761c143e203676101059d)))
(br 100
(br 94
(k 6 9 0xdf2289a1b9900c2c4ac0eae36ba135bc03bf154397d0cf7d0d1c2d4f494299c8238606158d848c32187a124a4d3f)
(br 99
(k 6 10 0xa49dcd2bbcc14aba56648f19b2a26bf27e74350d50414cdd0ab9989d8100db54386683371e334234ea61580c15cdce912bd2b75d374e52862d5ec5aa28986a114109)
(k 8 12 0x27fa1c92ea218f6ce6086ec6645faf97e6a2081524198c8b3331166565ec0a5662401c5ca6b48c0c951ed5ca6066650c19255360881c154cd74da7082a2590416989a66050c9a0394c1929e18074708c08480382a98b11bfd66049dc367030103ffa701ff9581e9c6c4a8c81c0c073d80e4513090446bd39594e5391838e204a0e24f887ec25711ffa5d2d0c070acff2299245fa034d0d)))
(br 108
(k 8 12 0x8461a298cc0692800ceb0b383896b1186bf0310696c2158997b1893474459d5c24039dc0407258680e08a96faeec27e0380fd80eab960288829d74d029b6a5848530d015b3f0061a03aa836750098a1efc0f0fc3f62883533a60f476c41587802517da30b10f1d2dc386f16332223086d1401c32b162b70e014440fd933a75a0f266c475ec45378362906a581d4509fa04916244500d3a5b3e4670252cdfee228fc6f229ee98d31db183570b)
(k 8 12 0x3d80be92f663ea98470b3305604d693e405ba81257062691838eac10eb7e1609d65a9d85641404316042c3d85aa853acefbe8877bf8856f602d1565d55c1fe8b60feabcfc277be0c07c9868fb3016081868aa81a84170906f0983c10461fd3f6103f1900eb4131f808ffcad3e855571d6fc0cd33ded4035509830b0729c53e7a2824cf0300f4e2b41fd0701064b32b453f00fe85fa07f4ff2474f9a34d1c01007a78601c052c7fe15d86561d7b15c0907830b0d67)))))
(br 106
(br 138
(br 148
(br 88
(br 172
(k 6 9 0x128020600a2c750537c5517f31245575b561007caabadb81d6fc0eb405011975bce2dc3fe11c0eb4025e024470355830b)
(k 8 12 0x922e1060b7ec20920aae05db9788f00cc4574917244415ddb9281701ebafcf223e585d6886298142c3cd681524044310c2b8181353b779ad002865b805e57c3080c24b77942df833f720f942388e2393e8da8990601ee91c039d00b79130155057505f03e50c5632083cb6e1ac89282b50c6585226200d4c2ca42452430f98fcc4ad0b5702edc298142c17f984610c1fa5ebe920216ef22496ea6875a10d553243f2af802610bb14012f3154c140bc0c95bf7eea5ff))
(k 6 9 0x7113fc0beb10c949c076143b988da82077e11f21289ba92438939882c8825390e24a05a0c4a818036b05a192aa93be80946c06a61882c0b2543270be06048c4090b539129))
(br 145
(k 6 10 0x1b018671d2fdb8751b4bebf57030a4e61420a297e262a89c3f9751b43a89dfa8817d71d01d75bf006ea6f829bfaf5ece4284c05876ddd4b7230f18a8a17d97ea2232991)
(k 7 11 0x7b14e92be2d54fbefa02d15ee02def7dd400e042ddc14e929f96f8451d0185b38a42fa18df671d006ce92464e2050c10424d4e44908d0208ec5245c0e1409ed46c1e8487fb058d8671b49350561215e3702920d828b87705d6a2c1559c2c14139d42d7c09c32f6261460467b57511a48180a7510a8a0fc49a8688f9fec68959245c1636013a22edf671d91)))
(k 8 14 0x4cc48c0c414241544ee456443b8a4b409855f45322a627443ad3106ddf8298c88058b04a277e420955411cc6e4b9359107a8b2502a0297df9a845f288c264aaa42fa09813212fc8c413168d42fc8c4145c45aa8692505a1fb2b8585d7c2d0b44c154dfe262d27c8c4140c239882509717f8fe4be4c9563c2c99751321001c7a2f957c8f23c5c2a1f913ba2272fcbe458038f45afcd88147b7e5552d437314e4206d1fdc5a189f47032d29d3f760994373478b8580977c4e5a8600c2d09ad53312907))
(br 138
(br 145
(br 144
(br 147
(k 6 9 0xaf846c060e80c035507c8151ff807ccf9f46dbea7c7fe7f2fa7049d6a3fcffce260039347c938e21291e8e95b53914e3a2a098cc75f12b7b)
(k 8 11 0xffc03cda549a1d07c825cf3901ff2f3f84d2f0103d24ef0ffdd50c511c8e1811c87e4ce0381bc8267b1ede424d884a818769c265e3880b0325476d5ece409f3866f62c5554e252c5379406d9fe1717e855245f739edd50eb417c046c3f4d1cf627097dbc5f3f2c6545c17dd65474b10be2fd3bfca7e11b0b17b570266ff03e4bc76044ff384ef6538940bf69d37945f17fa2e1500f3639037e2022fd49032e23303a8e11f175432b))
(br 104
(k 6 9 0x4ce159b7665222878c1268981c017967ccc39568ac670782c0978722b19c2329b501e8a0715bcea31311e9ab87887998873309ab8ce0f75bf)
(br 99
(k 7 10 0x7406ea3241ccd10725d4018af020ecabaa2f28ea2569df439464eb920e4a016debe0eac55c7502f4c208492a1d980bc1473cfdf879a8a421ba95f34ccb12c5b43b93ac43a3e08bac0f074cd142c6f018060f9395ee9f92513)
(k 8 11 0x47ca324eeea0f91d983ead2b4ac462299dd44c58a180ef207df8c50960e64a3e44f9c150cbdd6818350904a261591840eba5894ceea8615b546a1aa68eab301dbe13a6b3851dab69ae9a26874e3241f27901c07feea0f94304a462bc8c1de57c7510c5e09cb8382818082a1d2582a194500a021595ca497098ee96257d07087353d8780ed8d782b7b27c8d85184948c82b1b1345e7b2957330742711445ec3ba5894bf0fe43519457d1be5f9df28af6970f750b))))
(br 144
(k 7 10 0x131b4900c3256a49796a5d25f389221a3e40307c8275f4d0865547c83a2886b6a060f9003435f15a697801da8066a5507c9379dc437a489a323a9240c258c92a3aa5a6c0cbc09d540d3e4be7c907f9a710cbe2b4d23)
(k 7 12 0x961beb74cbf2fc5fe5f8a9b42c0064f913bf911243cafa1897031bec140421846060202c888611846020606a4f9d311c8d7b38ee230bb1b431240fb05d235f7902818089a1b3897e008ffc009a97bba5c2cbf397d00b43570ac1602eee250b4312d32063252127cc26a182f0503010e2ea13a48de032539c9)))
(k 7 12 0x278e4163f0e47c398702cc14984a1c34288595c2cd044c4d0061f472d2ed05440f9691db81b46c0616c15302baf97e5345695a4f9572885a18684303058a214506bc5204a26822750cb466dc0d9f8a707c84a260b96a886c58710d0964d41134343f2bf02802c289be494b45aa7545c51c13aeaa2e21766f95125411d398707)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch711 : ClosedState 0 238 (0x400020c000000000000000000000000000, 0x3fe7010000000000000000000000000000) :=
(br 118
(br 108
(br 137
(br 91
(k 8 13 0x5104183e5449f762794466644f146cc9706ef28b027b35f017b09cb400a882fbd80be80217d8f7664fa6261aa82777917d060332ae12809b9f687395190102b6d0fc84a37895b53a32120ac3f2398cbc83214fce1f928c64ac09c4f4c4ef3a0cb55e2c1c4e848774f7913c142824fda048cb980c689d6d12601130e6db328d11f1a6eee0a2e21a420d45cd18391ebf3a388f76db9772d65)
(k 8 13 0x990996d1596b283b13e546560e45a25962b02441b085bcab807270da9b8204e268d4104c010d213715dd23509036b7a6e084f15afe04426eee266ec95027a464bf1e57eafaa16608de36ab82d52dae26e56d210917531847369aff045c8b412ae21171844d79084242c1953704251084b7e388a2b8213d04eae8a9a0aefe7a2cd5d146c2c1781f29a8e29e82b950101a42264274251776537ed))
(br 95
(br 145
(k 7 12 0x12420888bdd3b40506948126825abda9dad5955b0ed814ad080149ffdb2a7a360f2970629d2c4c710d210b1444e990248179190440d21d72fc5a239381243aa02d28e2470348594748b1581bed2f0653db90e879051bbf001d55b0ca4fd1d355da38b28dca84b132177003bcab367cbdaba58834b1683867cbd9dc1d0a36a42414b074b44c7f16afe11138d07b71210d6f)
(br 149
(k 8 11 0x46836de2655d1b765c8df255650d58f811dc16211b03b9074606ec7765610500bc35b0ae3c760987f8d41102825b2d37c88f9d23c0587f56f0c0b1b551908430c6a084b9d07b1a8202425d79ec090b794e5b184442c0c92b8b0203fb059d6111a8fd076beaf3ffb5461813d77ed25400b6b027b72096051fddce58134b02c7fa10cd721828fe402afd9d08d88354cc80e1563f94f39c0c6807f76b027a40a5556c21b4b41a5)
(br 135
(k 6 8 0x6f25eeccb025e178ae07274832e32108693a810333a32d3978eec25a860bfb54bb9172979600eb9db4b41a5)
(k 8 14 0x427a2f0afaa2bb785aca468842d57034bc147432d980a1a8da500f668d06f689e1d10c6504f68d81ea7829969408d3d1d5f898f04f13ed00d3d21a953c3f20b60414bc0654ffc786c754a0da3c8647d2abe6240fec7486a52957fa11ecabe20d28659547a1c4c081b4352b686a13f474015bc21651d03b1bdb5e05a3aca5e768246c05a54fe700b420900b421dcb5944106a34774e89bca18f274a78d521024097932a5898122045bc3654b2d1d06c9e41a519bf))))
(br 144
(br 94
(k 8 12 0x459da03012f006ab7f6a2a46de989e891c533a80147fd482b6180bae02fae21a60fb2a808616d9f74c4c3b406041f584174cbc45ec0b6ad00df884d10bfc8b6d00a1b8d48fa33ecffa0011347fe89f5ec41e8a64178fedf5c4165c03e4040ff0063e8f804bc3e80a1afc145f00a5f06a676258bf3b406d46f9d115b7e7680b88b61f10c045b04cf6fc14258981b0cad979537e419075217dec83a971215351)
(k 7 10 0x430102fb00e99a2de4305a501c131587da19305152f608a5c4e2c4b899529f7e28837f68097afd4c24d10020b2e00aa451657112e53009bf69e4d09211bf52528862ffdb3284ff2a77cca2a4076decd1005c42b04efc02ca2a4043e09fa3a3881df8284a5b11cde2cc95c40d4d4429432e352294d4bf1d05972d))
(br 165
(br 60
(k 8 11 0x265ccc8a637e393a17b9c110c9d1706ab6409df33a06218022fd3f33a064a122b93a06ed5b50c0f6fcad535b01d8e09aad4de423e6fe745a89773520f6e6342bdaae4133b63685ec0ffb5207139701032705c00c785d0c0bada580e9901957170199d8b4375f317e256b54d6cc7c101c1e97f440f2f9dfce9525495e647714d3c3bdca3e44c0bf44c9915c9ecc1c040cb405cac3e0bbcb6816b683876df94db44c3fe024acf21f933b45b3693c5b0353ad04fb99006991300f941c131a6268d7b7d010b)
(br 74
(k 7 11 0x2040ac70c80818069a0bdc83a22be821a92504fd1d00d3fe3be49fb04c2bbd97ed2ed6e4246f2d43d1d3043e6a1b40404f6d2d1b6a4d81b90bf3d1d07c030d88d1345b080c08f655d4d0a0d28015717e369527f44c7113ff0214d7e1f917e9a79342f5f95c1fdb6fc7d0113b50b)
(br 53
(br 145
(k 6 11 0x2fd562f9577e3ff20cab1ff801c6c0c9c5a81858241f6f25597e7a6eaad6cbcab1f06c51848f22fe3d78137b04eec1f6062ae8c2705f68bea31e98a0fe4df29ff035b01)
(k 7 12 0x1c5a55df83d938b55c2d9edc8082f8b23c1b2ed8472c7c09be4810d8655dc097e5460fb010072d615f87e50c4307d010303da90147ddf815cdf2038bf20fb0301037cd480dfaf8c1bf0fcd280ebf0834a3e00fb810316c2c81091a6812193845130b615280f68426084681b08068f927411568a252ae35341e45e4c9355a342383614f081010315c2c0309c5c7))
(k 8 12 0x7f20647c8e22512d045799306353c0f7dee4dd0959f625cdfe4fb4fa7fc21b680d047f2be5ed44c36d2817da3e5f895408f6857c34c4cdf2609841f60a408f6b520a4d5e0a0da7dbf01c8fb3ff407db7f4144c650c01e09b694040f6d52c4a17804854a12ad32543f6d77903270f43d5b0b294776d01e0a989355ab85f2e07024365b0374b82558fe0e04cb594befc218b82f838e2ac245584ad80189c1aacab1ff9565f822d42de54c5f8bcb4097b4bc6dbf03d4bb9aba51f35))))
(br 172
(br 74
(k 7 9 0x1615c8030edf80602418071c24010ef7e2ff0ff7f1a0476aae0040e545a8ddfa2801610ff7f1ac708c11dadc8ec1f3b405ed5f4c2c2b8f869dcc08954500773a616020f44a5adca79721d41bfa5)
(k 8 14 0x15c7b05011320a57c731c2f014f01c0913ab8168a0040c00819392824fb4055c2840c9c172e2716012da05807c84f0db4645e860255c0092a4cf401618c8e52501f3324b899781df82285f68ae2fa509e0a1dc86320125ff510593057a7013bcc08fe5469e28f4cec0d4abe02058940347c847c81a080b992b4031a17d8953c092182c010310d4aed6d13bf1b005972f13d838e276f49d2fbf0b5450b17b4ada471f35))
(br 81
(br 147
(k 7 12 0x19e791d14b7abe209de1d13190ebca46a3e4a541097754b033525ccf92f771a9e0ea944b00087ed3fe1e89ff6db54b032716c1fc808593eb9007ec9e5cdfe9f1532ef1514ff92e37fae55409643272e5707fd07baa0f94b51b50913af)
(k 8 12 0xe82817da0f6474202c8d169404dee8c8d1e64c141e859962bd3c46f24ebe49996265464c141909407d918edec23af5f4301436a1d7997134a020bc1c2be2ba8f24b128f2ad2054fba56b6801bc96c14044d442e52c85563a8941d1a00807f2f336064e3b4f44b6980242ca1232e089a7857750ae9600b6a2fd0064ec1a304ecf934c3c8041f6976a0f90db6ad3b913510574bab0ab754b831dcad009daa597d9dc9fe178138213bc8f25b014b131ca6f132a4b913ab8d4f7b53))
(br 74
(k 8 11 0x18e6a035c97e010038b8e120e85e9ff0060e80d5ed52a7a0cb4d2a2e4183f8993c0c06042c009eb04b905c692a1b6b40301bf1324c97eee6aea409da9047bf59ee9609e9dcabd2855c7956a60604a0206c2b9055ed8bfc576ddaa58844a122ad140980a8584558f8e85737c54eddad5a59bfa77225a50468a04ed436ad48d155c5aa5817dd2802068b2a15c8c611e54c030113d30b7b)
(k 6 11 0xf81d5bbf2aef41d096b616c18707c1f879303e8b05c53d1829308d8b7b0e2e058ca050910c7a1d016061c65bf2f21d7e04a1d7f9e6e9b57f82236fcaeab1fa5))))))))
(br 96
(br 144
(br 98
(k 5 7 0x4a7a15095bc01d3754dea62d89a56ada98b8238b8964c250cae2258b7543)
(br 106
(k 6 10 0x1e8ad215310ca4551a6664217d9452534d12c98df07e93e0e03b7e8a471a528420a3e05b5f95194854c04e88d1052fd82def82cc9e67165bf75)
(k 8 13 0x1c167c00af9997e17f886a77d1fe548529be44f6f17f83ed801fb1abe6660c1b2865210867c2fd1ffbe788021f47f90d48354741417e238419bf05df22ca64b46edbabd833930f8a60b04a6a018e8bf050b930ff890e5300c2c0322c5c17261f14c3681858ca0076ccdea00cd43a0c85f8c987dc484238582e0be788b0307d8dfba002068e6f9930f9185ff897ef71084a2c27d84d954dd544330cc45a1d487e4292fe349303f4eb52325f9545105fa8347f9080cc5afc2c3e4645816bdbf750597)))
(br 137
(br 148
(k 7 14 0x865c8339b4cac95c0d7e3c015f95c106b257035f02441d181a9cd8091701fe97034b1ce86bf194a92c95c0d7e65cc578b17e07ff7ebe064cafc1957e6c2f81ccb9947168647807fa5d2dcf1c1fa10d8f1e17c9f617eed5cc72a65cc17d650c395cd64ff8f1e2ff9f057165f8fe5fabaf8187fbf530b90be5468fe97a34313)
(k 8 10 0x15c0c4c190869f8e2f8cb8fbe0fd051c731d340217f278eda064e2a64c2ff0af8e51a3d941fa14c6d19b91955c4c0c8084ec9a8c1f663e281a8bb8da2b0e63ffb6912a35f033d403270ac0dc3f29ea33521530250132a38058c93f4651721102064e86662fc991dd471e266f4098ffe3efd7c0c27b78fe99bf5304e81c7a657c9913a0103a9bfc72748f0cb1dcc8f5f01fa122fb28657700d2e592701438d))
(br 95
(k 7 12 0x1cf47c841e8f82a2077cbefc0701771041ccd6bc0e42102a25ff0eb02e613582260e196e635dd4c040bb87f77dd51a461d41d1aca039c477538eec31a023a81e2d0c3b8281c97195c6345fba8dea710a68396f1c6fe354c0ced5fc19b895d9429d1faae461cb14caa6144cc328aa7c1c0a8dedda75711c3d6f9723051f1d)
(br 165
(br 60
(k 7 11 0x982a0fd07b7e9e04c1fa04bac78018993808498541fa0a0102bea3b89a9cc865431831e2f034587c0ffe38b2650ad037504fb018d2725e644c8b328ae020083280afa1802a736018066575172064e9606404568040d4e67941c0502a2eca070f847c6818994319010c14e83ec036a05274578f3045c573d93c723)
(br 67
(k 7 12 0x722a0fd14c8e934f008054f00802f53aa99980a83f414023aa9cc81765036cf64d3c147c02004f41fc50c1573d93c7231172e0fa2c1fa2b9186ff1166ffdf4f97ec052993e03320983e0fd6518f8a150854c418bfdbe6fdc94a990bfc03df9707d649f6094060247b326c1fa5230043ec765e507)
(k 7 10 0x1e3e34044681c041449b281c2f0da7ff15bf0b9778d119323280f941c2e5de340e0a02860f46d2501df97e051f15f1a230864a0e034a0089c009099881779902e2bea05c55d49713a64010bfe7c36d1afc015be50753)))
(k 7 11 0x43296fd3c0285d4a9e0a20a4202660cabf0ebf3145115c7992fc0547c779c00818471f1da50468adedf80b8a87f42f1d52c38aec14680af80b02abf828d8711c21151f0510e0107e4d8a7a518b8421d15c723)))))
(br 92
(br 95
(k 7 12 0xe5077ca0e135daa64ba8cb9ed1db72962682c3b1d52877b9edeb071dceaa51542c0caa8aa03da52877bfedeb2313077e2a91735210826293b970714a3e466610d4a82149d89ded52dccc8867f10da46907aa65fd381dd3fb40437f6802862ff6d1341102ee284ef7fdaa5b98d)
(br 137
(k 7 11 0x9623cce7c25c1f601d69da0216264213ab24a39494673e13b9016be16a0616a605a19d8162fca6c721bc8bf2194d8ef20fb6d076cfe28ed6674ed0580cc80b5a84b802f6061742411300c03bf006bebf59b98d)
(br 81
(br 145
(k 6 9 0xcc8417d68044c26bc9d8bf138d07900a7898eeac23a689e42412885bad234044dcc450bc022600d5a9e012080044ead3c79bfb98d7b)
(k 8 12 0xedb300a26172eab232f420d9876b0d789d683827f69da0b1323023bd03e476b6aac4ea49d05990773213eb49476de8bc05d68477a5597d79da0b7313071e40a4102406a53cdc80b7b5085fb553ac89d17de565545b099ecab72471b7e14faef23c99fe109e51c1436f3816946d0ab8d1b5148d64369185f68f82e57de6346d19736be32e6c7a0a1609a644a136beb2418d046aa6988c842d0c3a6fc87365f8bfe9af6da501))
(br 60
(k 8 11 0x128f77210c7682c1d1a077e06634414305e0fda021e4d54cadd69da05bb56c234f4be0e0602a62601c4c3e2181917d98b03da0204de5b34503dc5018dc7230992f1267abe058cdf88d3d264462546af8f632025c85e40b9a2c03848be3d03bf130060bce676fc3e1a424b6235ec593d030123ed13a24c8de46411ce9780b1312c5805918c88d198107b930c91e180a18760085f47c80347c9ec98064e8060714791923c77d)
(k 7 12 0x1da530085925df4063556008ae16a163b9f80b0f6a940b278b23f4dc723235423b4027223406944ca2822c84a2ccf801430054c4c1c26b971c8c84ed16d2c26e38b6a7aa09ab38e0fd87b5dc9d11b6a186347f6021e9c89af2061e9040103a5b9)))))
(br 84
(br 144
(br 94
(br 98
(k 6 7 0x294583915144cc1980b9f541449f48f22e54998930113427554c451169c4d2d841a9829b9e86da98096c013d09ed)
(br 146
(k 7 9 0x8bdf37f8cc5116cf15fc92dc40133191d401ef84b47fe8bd87a78e8b48320cbd819015fbe803df1ecdfe41817ff8bde8bfe41fef7c0664fc745459f603fc4397ffe2a27d20d0e6891cb6328ff7105)
(k 8 11 0x7903fdd45fba8178557f37e0aedfa02fa0a09e055314efdd49303f45ff3a8ed0107a8fd0543f29e8ff17fd48961512c7fe7387faed0142a1e8ffd3c008bfca63b41f60af74e4d00fb6d0c833e30e389dabff03ded0147f88c14bc83ded01332b52620cbf204ea64d1fe75530060fb0f95ead93036b613f4f7b416d54420d527b6a4190620cf43f20ff00dc1fe9e8ff83530e2d327d83813c65e45fe0ff7062a8bffb514faee22ff3d003a75ff81b45ffaebff71d1a93fe8008c81723f4cd1de44d239b8e22305ff523aa9b69da33028e2a9533d5169)))
(br 98
(k 7 11 0x13d07c6c0fbe8aac875d52a41ac99d535a54c5f15a66116d6a42907d51544ff156a5a40e62404019317e81092fc890980a2cf4bc520053d4cd7b4278f8570e291e50e0ac4d0f16323c857da3c8d419bcd4c98ca12f6cb63379755317)
(br 99
(k 7 10 0x2faa409bca983db8828d20e3e29ea209ac8ad7902bda9ba805016d49e328144cbc1a6be745ad79e8264f4bfd8404a92a5540060c1fe9e348444d4c2bd940a5e0d4f4061fb40f407b43d24c2a1e979a97e2f1d051f)
(k 7 11 0xa87f400b2a2d8413ffb56c014592833290a534538c89319bf75790af4f5304c41a9a7ba869534d2a47515a02bf27557b44c533a85b531f407b53c1a6a43d1d03a9a6ac848d51d1950d1634a982ffc44e2089c5bc7503fc26d2a69a004545e07d9733051d1f08da21eb78962684fd4f510747a0e84bdb89520283a12f622008ca53350e82784d4c241301a969ed37))))
(br 148
(k 8 14 0x148e629331161607d3dcc522ffb4dd2cb937d647d3b4dfe7e4a0bfc0068b7159e5250a40021ffe517fb9c18521ba785917f9a5ccce7c26b98dc013986f4c3b4dc7ccc8cad0084a7687fcaf7e05bb4ae0a82c584612846af7e095645a8174c2e2df410db42a16ed3b40dd68062a17160f216106f2daead22cb449727df2a982f8fe4fa07a360caab4832fa5f9067942cc514cd7b405cc27f84b695314dd4eb4d0d3d634a58584b3f5cf69b84fb2e47fca1a5fd2f461b916653fed2913)
(k 7 8 0xe4530466bda7e21ce47e2ba5f28ea22d5c1fa29aa67c43ab86a3d88e391c186e1bdd83e0fa1c3ff720e6a62e7e0fcdd0e0ffb47c8cccbf0080266268089fa2f6d48120b9f87e0488bd89ae6195dc9aed375313)))
(br 80
(br 144
(br 148
(k 7 9 0x4d0bfe944fb09f6b25282cec0596454b49f9ff460c68d1035927d8b276aa27cfa7fe61f8ec7bb78027e1ff14a1ff2c916093fe513426b7d28ec093fdb36c1ff0aa4d72a1ace880103002061ff05fe2187fe9443596971)
(k 8 12 0x379e6860b1e67133029f8863f1142c5282801ca85a2ef8438f2fd320a0495a0a37f87ee20153c438f7ba95507e803235ec6d01a793426dbe947f4e1fd0de00a181d05bfa514a47053ff301dd3165be940020fb35051ece3527e2fc2c6f5fd2ef8950b1da0a7e8e8a0ed09bf21a78860093deea4a101b04353f09f63b0641177c87e2af6160aaafa02efc1beea4950aa167ea6121f8163f5303fb0b17a3fba7798f6a702b7a9ee2548d41ea38542d56fc14549f94e0a82a5e2b550b8b75))
(k 6 13 0x454a08a94bf0aa022949f247f9a52e55bf7d45130aad2529050e7fd914757b1a4005ed55f44c52d683f409be81f4efc026aa06b33a1540d4a1487d13010b43b9))
(br 76
(br 136
(k 8 11 0x348c239047c8d20fdbf050fbee76a3e404dcd1184728a1b800beb44ddee845d9fcdda44d0400f444406fb62ff33e555a48c0306a8a6939003da0a5a4caa7821c803821954c1fdf69b8231144c0c111a9c86dcf3b46f074efc299a84413d95ec0fce3e08ca6f5647a7c55230ed55c76d088017305cd476f585c44e45ff69bce8161a8c39b5506c7ff5f0a7a43af24783602293743b9)
(k 7 11 0x2988a467e4ca849971304a6a1131da57299b9da088634d0c712681af80383f60c2301fb667d5507c2e1049e7a328bc983e3d0be29a9324c9fb04471c131946f5e228ea26e61944c9b457b53b9))
(br 90
(k 7 9 0x399f4768091808e3918298f006aa11235f002aa273a0060513552a53202a65548e0fd1eb529913d1c992a5ec02bd89aabe83d93006f6324994b126a0f487a58937c8909bbe40b08e0ffa5b57b1123bf0e406a507206aa2953c0089b98258fd2c49a8f7056daa7edec4c0127c1f91f89a511ab)
(k 8 11 0x5fa74754a04d542adf918482d8032a72be14e0a2949f69efb7e2aa7cc1b510e4fb79caf84483ee9443cf9cdf9197e971fc2f809ff43fe87f48c0a7eb6a12aa26d21fc1901bd918030f6068efa24e245286c9f67d7f06c03a101fd8a8e8020622f6477e022f77e07b03017d0a6bf4ff5551ec1ed7d4ba6023f80fe88bddf9189858115dd59420e9a83a22720f623574a2fe5c11268a10939551da9e2963ca5011114a0239b781d8f11bbab1341))))))))
(br 106
(br 136
(k 7 11 0xc2062361386d691d4c29188b61a0354c05247e6298a554c51c9c06a9806555f94c1cc0c8ca51cb41c0ea283a5a5b00291c9a28b80b4f13e1a89a7dc84a5b0e9683604437cf4a39836278ec98283b8e468e3e0d90e8604686aa62298e34a1a31c8c1cc7d7e87149185a286aada98b77e638222d8751c3fa462986a29d2a696c0d1d3d00fd03bea469fb0cc1d2347452d15)
(br 96
(k 8 12 0x3a2ac456c729181debf55d932262a219f811610e91c10c8d1c22291508f0291a6852c27f8e5583f0acd82a663cd5b98a40ff75a0a7a83a262a1d6a4fc354c52a3afc3e294df3160637e1f050b63d0545886f209d1c0d4e6c14d34867e12a7420e6d4d023d034710c55541506f9097ec4ea6ea31073928a828f8680aabe38139881a982509b734083ec17e8c629ff550347432907)
(br 92
(k 7 11 0x4587c6c52765b08cfc0c4feb40663676f35605f60a15226d0d6829f82f09f33a11ffa683aea761aa61f8a71c1f92801899084a2189aab9855250a6da45f58029da9999164b5e08e26422998b98d84622d0c29a6819d89d25023433b3331290755307d92a09694cb38a19f8a6b75a9d0d07)
(k 7 11 0x14c65471f1d8aa1b15b90143f72a287eaa0763f0bfeb42a0aea02e15a5eb1d407f45ffca2db4b88053f17ca68b4355072501e47ee44d4d8e1f8861d51fa0f20aeb527ea61a028098bbca984d73119161bfcd327dbe847534c81ff13edf5cc4c2c22c945cb6198940dc589a3a183e028b81a8b01a2ef2a6c73f0721))))
(br 97
(br 145
(br 116
(k 6 11 0x450fec4c62ef72690623ff0c41402988b8383666b482651188b89e512288a1a4df60753cd21ff499e828a2ca8e3e1788a2582e8b8aae189424e0635b424725073b)
(k 7 12 0xfa11ee482f69e1a466260d15036061ee3c76328fdc91e0ed15d41b1fcd04f07c2ae6833e1a5043ea7dc8986905318d7707d311511aea1dbe8e20edd51a0a3ac583afe0e1a4a23aacbf0283e3f1dbe91af6361041c073b371a476459f8693819b999a3940c7281cdb365c1d1c2ae6dcc1283e6a08cd770eb668a3a84d4700e1a4a3fb01c0d393a9e82807258b152d))
(br 139
(k 7 11 0x4613d58231f0828a2f51c942634b92e4188ac48231f738d03d1d1c494540165d1c239e8fb9969a82b859181447d5cb6ac18de86223150fc6888018396e69721fd815943263fbb9c508b729a1998825310159a029888d1c1c49c78ab1d34ca84600e7a0a13572fa46e68e3e20d5c03246054725073bc9)
(br 136
(br 143
(k 7 12 0x1ea9327c3a39324ab499a87e411cd64c153c5f8129af487e40a8a3681426f4450472a326545f613f42fb11439099b1733606e49726a7a11413360fb17f2a1e9ac9a38393d05a7a03ed14d45415cc1aa244762829187f5c91b9972250d514ab410485ce483fe93390441de5fa7b726a8e9e0112d93232084f6d09002dbfb26260a2347bfe7)
(k 7 12 0x69073573f82a083de70c8460d08ee72e07f75a0ea392828bfd0441b6485c987a1b42e4c1ec7fe0283ee6c9b01444f6bdcc044764c644c27dc8e61d2d08cc9d703f2af15c1fef657ba8980317f8d20b0ea381b0705b692de8483a028881a82928682fc83f21207a4a6a0ae61141d09328884145371915))
(k 4 5 0x27f38f8b91fcd016121143369cd1fc9))))
(br 94
(br 136
(br 108
(k 8 12 0x4989b96463ca78ca3bb2c3f21e4c4174f15cbdb923194308e15232787a5b1946c3153c93236f13d9474147c5b13cbe191d0646e294387073151b1f4e610662e639cff4640c054df6e66b8d46e32d798465278df38891cc6e0fb17f9ae39b7e47f21bb28c8edf8bfa90063e8c98828019e82b984535148473514dc852ae2255c1f02bce0af622478e027077e5f8150373990fa0a1fc143f20fe7bd5053c8c85b0ab988e1cd5454140cc4135e4ffe0443a277b6f1f49713045371d7f654f53)
(k 8 12 0xedf8ca0fc8cc54398289ea63e02af6eb34c4c44032d4f742345ec44941f270aa1dbf6385f83b8ef7422fdec44540895c140fc8cf1c7d148c0c9d6a609050a814f6c143fe6484ee6fe0e0ad37dea80d4c04c64a58e1201754062a0c8e78e3985f031fc655ca439bfa983aa988a60c443131904c0a1dbf08f7b8e1203b2623bbb28648bc99262309a3998fdc83d1f21d7e2a10c541f0a853bf130c4468ef62211c1d150563837828aa98236f198fb983e36807194311f1c244315292d))
(br 139
(br 116
(k 6 8 0x795c8666219918712398976972d070234716a682d471d1f10e568f00cb411c0f7c37c9fa7a0220aaef3d61e80e57794b835d)
(k 8 13 0x14c1a69193211b9847232927029074701c239188819c7919060e521208e463a11024a454b4dd0c51c031502d07fa38062a4600c5664770a2050648e0f4c7972a589a8a11794bf18c1819830accaabe89a1d0754c02a680cf4269bd7603839b08bca2d07e0f06aae6228038900c03097b2d0572ef76260e64570072fd04918f218848afca96454cbe8880bfa706a2fa0f376a33209bea320c9894619931f5d615d3514572d7323295d))
(br 108
(k 8 11 0x774f0a69eea05c0b2e36814fc8c71032f64612ecf922e85edf45103827faa9a1dd455172a69efa97ca15c8c5310ca7168f43a5819c93e8430ff8fb26da03e6ac923470324607c8df4574ecc1795e2d7e25d1c1507f68e960bc54bf93d310e32bf893500aa6bf2fc546c2bc985747c98770dc9e9a1806d3f4d0d4ca447255dc3a0ef0e8b430e89725cd56c364abba9a58973ba997e3a8a6e2600b16350d81ef457d0ca4541d1dc7717fa18b62dc387b778f533799)
(k 5 8 0x1f4972320c37f9b8980c867d62f1e1f08fa6460875175c7c18438f051474f1f3321c9))))
(br 139
(br 96
(k 6 9 0x29990ba46de1482414bb9f998ba3f175055c81308a66a298716f55e5096df41003df1fca3e684bef9bc97e541c914cbd146de12e6520e048d422118bd0973298d)
(k 8 13 0xcf24c94113e3141070e6daab091d992410849d4ca0897e52eccd1c1cdf3687572a5e49de687366b68b30719a39f86f570a46f7d070c4770824edeae0c8ac37bec183823a30ac6596cc21cad1eca328caeaab571047307c8395243a3d94270a9b427ab57062320ff855560f6601caef21a9fc1a584e0187629df070fadfb910b2819791b47f06157799000eccdfe45deb68541c9408ddde40c686ec2957278d5d))
(k 7 11 0xf460180e46549cc26b449d4882775d4f09e23bc995757c170a8072d090126205de4ca094f2e4dd51bb91ae8c8235f0529e2b99437235f0f252329b8caec397205f629d559fb422ce6c7f66e1de6cb4037c417d8e218a09bd08286ecdb98340c2d790700525391ccb4540d4c8d55d80cb93bbc877371549e8414c4053281b275c86e948b87d839b1bcfa651b77794f5d53))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch780 : ClosedState 0 238 (0x20c000000000000000000000000000, 0x7fe7010000000000000000000000000000) :=
(br 136
(br 97
(br 113
(k 8 13 0x4cf380d037305ace3981d1867811b862d38ff481a74a0546aa0629c451767348e201646f6134503d702fc24c81f23f95681f260380f5a99e70161f8a2cc0dcc7f60a01f99567b980a29c16b54c088750fc9bcab3c66fc3f8ec08d48029900b27cdababf969288216bf882ae2085fd4511673512e3f903e4c1059e9c0f030115c33ba8083518cc82e283e918086a67750cf9e0b73c8995610f19c7)
(br 148
(br 78
(k 7 12 0xae35338024fe9f41d65cfea64b8cb98964bd981ebfd6abd789837078c9880097fd9c1937014530cbabe9d81e338ab674363bfe405feee677fc87d07c8fa25428d2ceff9b7ffb849af125f425c5fe3f91e88eeee63e83e4620fd095ad370de144a1a614572b4ec3face8f915a197d00aa6197308602abaf139f)
(k 7 11 0x12a137f1cd5c7115c0107caa8677f19d1f20083e69c3fb4827db48677fb555130d00b2a0eb2ace0335a0a1bba83e55419eb79c034e688fadd0ce1ba2aa0d87db3251d59ed44cec03f20b5a184e22e0784a486e0f193119c25e6d1c0c47252d))
(br 138
(k 7 12 0x16b21fdf41dcdc372a16c7270511d7e267748e0a264149909c16feb79c04d18082708e0a6a13a188222f600af7325695b5eaece027c7017526415f4353389c3f143d402af5e00813b5c2c0fe75ddc16b417d8c76795757b07f930fe41446fa05ae463c0a089c61670f19)
(br 143
(k 6 8 0x16419c8f9c5905d7004672af3d2424b3ce79507f9392ab37e05bbace24a38ceb903f28917ea0836255935)
(k 8 13 0x11d563d4c5894755cf807f964d44c4ca19a61463a3e45745188ea2627f552497b2720413bdd4886923508968ad570cb569206ba193e4ffa20892a08fe4e022e41b065fab532822b55c09a0835fc9c14b912473249a8497bc717e86a0bfb278e321d67c550461556f68231e540d5718482d24e1ece24802af6733df4094652c5780802928286075494107f89212b3ebe0c0119bf0641633c9d244291d050c27031835fe882b9730ce7e3878258315b32265cc930619412a492c7270509)))))
(br 91
(br 148
(br 169
(k 7 12 0x1ce05a20a0fe4313e8d89f7d57b383f96b8c2ee6e0ecc726b42d37e4760db5fd508c6c5fa3270f5c1b1f70d6cc900c739d816186c255404970c436d6d54b57f60b8465e98aaaf8781926ff41373b75)
(br 145
(k 7 11 0x1e2fd1fcea1f903f22084c5d80d6d17ecd9683edcc23ba82fb09907deecd97fa1e2069c1cf47bf543bfe9f5c7f1d9b6251cf46ec6720accd82d2ecd9256c057c3542f4f917d8f3591b8b65b3605a8f2e3f90530c2dd385dae5f5fe81b57d841d50bd3e44129d6d7fa2fb0ce374ffb0c671b0826e670ec6236af919c413767e8fe4d5105aaa7d701b861b5b01ad)
(k 7 10 0x18b1c0d37ec41d7052f61c4daf4c524d701e93360c9d705ad1e43ef6bc051363384c0abc0441731b0053ff90e2e02d7de8264e96cb402c0a0b9851878ffc2c988b55f605ff107f8aeaab6175fe82d6f05fcc6777af4961)))
(br 108
(k 8 12 0x1841279192620fe4af2e0260404c90044c1f6e724c4571941979461690b7b0f55c3191333a25e04cfa23981981351859cb46f81fec2618ff4ea60b7af86326e827992cae0ae0f919299b849ad0d0a75a5dab41fd26b57aefff3264fe38f28556bbcb4bd83c8bf465943e1c010c402f69d17b0e0357c0418e4a4800d7eb83f8095d54710b5b19c30ece214366fe823f94e76060040fe87aa993860087bc90fa7695303c9b0fc8644b0332c2dd6aac69bda7676127)
(br 138
(k 6 9 0x82705530af5eb3185dc64674c95c1b2779094960d93858aa11e040f55670006846cff60fb0a11bad2645b0d87b8f294206c8c04610f552759)
(k 8 13 0x264fe3ae49642709e6c97c9156661414e64c20fb3f96831b92081a3c8bfc4127f93879d529d842ac99fd3208bc8aa993fd384edd43cda996856988c85a8237d4c710b032c2065fd4cb49c471bec25a0686c9d64156c3094cdc192d049590dad0b664653f8ff5aab21c8cae082bf361929c165fd7e6d4c15d7d646c044c3cdc93a112d01b550d27061550d044b572b2168ae15e9d1fa171301f601f68f9f70dc4e7d043d9cc905a32960b818a3ff446498ed8c881112d4109))))
(br 94
(br 79
(br 113
(k 7 15 0x29804088297a11b5002222601f4fdb513ec592ba3e49904e595aca84433daa849f2fe5732bdaa918368909955237d05511450539555270f3b12a45130f400a289822cc9a88ace0088bdda80a3fb0617344ab87a8904e65f52057f97f0fe81fd82b1d843cad3994d8e23e41665557402d686c0cd6c484b82aabe8aa8503fa3088ae8c755270f31)
(k 8 11 0x62324c43c2d8089849a26108c45127d079d818888aeab5a08b24040443fab6610f5d0cfd1ffe5464aee18620bfc3dbac206d7bb53cd565465ca91432e543fa76ce364e08e5a1e0044c455c8b43d9c3509c6c5700862afd6ccb38199531ddf1213cc9843ced64730d8555d188b55f603d7476078ec1f2174044cc90ff7a1e622d1902e3886ddf60f90b787660ed545d1318ca9323d2d5307))
(br 139
(k 5 8 0x172581e11c31919c54240ba1e0fba150ce2a0635f7a4905cbdcb190fe961)
(br 145
(k 7 14 0x1dc9c165754257559cd26a5f8170fcb683107351b19cb20c964cebe2c85fd0fece22a0a3987f677d8267101eb25a169947b17e5641f607f90fa7c86c1f2be5a89c3b1b02a93bdae992115998b88b219fa3f904a1fd83fa9ff0dc98ea2fb2795044aa5a0baa0a815d50d90e15bfdb380f8765046ea03e40407fe1fd02bf90f92790f19355b)
(k 7 10 0x3ca4cbf010905f6b632032b786114d22a22526e7150b4f56c48838b523038ceaab20aeaa462a360a6a5e8675b59114bd01ebae2b61b1516c1843cc41c03e4cc917dadc3a48496503a1d2e184f2622f56c14bd30c38783daae8a5c3b03e41c4997d6e1c6d2f72c2257cd705115b03cc9077931ad1917))))
(br 100
(k 7 13 0x4e861a084caaa6c3c1a2a4e0059900cda093a324a80559a718eb336a6125653a07f6839e2e06868b4d395574679a8462a87e3a29320026abe0067f1d5d04559c0c022691505351a54ed509f056735533717e322fd2401efe0464a32f468c0a6f5c14540c970899c1e0577b0367069ea990f15c7055cf32505b40515ba2cf19d71709)
(br 106
(k 8 12 0x2982ac548c533b5501c76820601c0c5e829a8d80630cd56c005353b7d37c83e3b4b2506c1be7a0a6ab72216c5c01af84cde829a8db3dc84133f4800fb0f5fa101fe921fc341d4c0a98a7a0a6ab601c14c3ed46a7a24b0ad8068443d4cc2ce065a3682fbc805af01a5a920b75c3bf3071c40f2d5f5b53d50cec38e09b07c8c21bbda101d8f2a76308a61a125840f539b5b01f263ca8aac203bef55071b6706c0df318e1e559fc63ca879185ee3879d80a2f8798aa80f5f508550fc745150327)
(br 96
(k 6 9 0x4103008e3808480b3a320321f2a518990fdde904cabee8381b0845991329f95b1ab9e3755fd2c38e2a6a8d407e78182203c7ff359b19f5208dd8cfb516a0ff117fd55b53)
(k 8 12 0x142aa36a6005a17f34932ab57031a437c8c7f33b3481fdd6aae840d84a73558e00d081a9ae80a33c571c055f8980abf00401b09739e1f8eaa0cf13491700e1730aae3bc84831c066d042ace88212320839f8e156bd7b230aeaa28c040b4eba2b8033e82062a02baa03c1f2119b41077bf4e5c80f3b08d3ada986eabe6f4952388c3fa3b81c20f784ceea3f4d414cb345de47e9aaf8180f9531b91041538a9a9be02d3805a7083be6b020469c03a7f407d782352075d95d55337)))))))
(br 142
(br 100
(br 91
(k 7 11 0xa406e88499b470338625b8ce8b8a56f81089a7e45fa0549034ddcd26c845d9c05f2d540d713f0ea134b1f4ce99069581319070be07dcd9862fd2740f96f8bc3ae8f30ceba0f9175ed545d10898969d3109)
(k 8 13 0x14867258ba4a740645e589a45414d4052c69daa0c854178adf86915053553371021345038340988c2f0d15b129ccd1f0468a25bcf345d9e9467ab84467eb8b871a56a8c36d0aa7fae2ed20b82e264263ce848211703507898c81d74205de0782c4b3c5d07f608d7c326b1237e054e0a5f6208cbaaa710222623450b1500391dabcc25df5741f203c441a5d7b550220af7828ef55bf12692da260c97e5e1b464a4c4240aa8f9cd228a8052f29b7d2402eb8992743c147f6cb172c56a344540fcf695d6703))
(br 97
(k 6 10 0xac545cf39247c22d38a7150232be724d581c7c070b056921560cb90af9ca62b321585693560c2aa3249071767)
(br 94
(br 104
(k 7 10 0x645b0b907c846a23bcecab2a360a6a2e5aab61a8aa289aad8da98ce6a88e386d091556ca20bc1eb96707747c978324487805952f234c9dac8ce5d07052157571c6408a28ea07ccaa82853557796c1a8cc484519faab021b052f1503)
(k 8 14 0x438433713124b910ac8dc345148c5bb915052423b076716621c38544c03b8cc85ed318514961845c99432b038176125c2fd322a640c55f45b0322a062581c22f796c55f413038b62a152a7d60ba1c3879a8931304c3c79232981304c24650ca405414d412d6f554c3bcc80a0bf0d6d2d0cdc1845cac370702eb6618716c2d825df60f902f73661a8812f03df15675d10fae00d770c871082b050ac1cc4014ac7f61c5d5542481dd61d74071080ca1958ea92bb66961bc87dd32e85759c5321c0e6e0f99c9))
(k 7 12 0x92191ce1917064ec492642b2ad8533ba2ecf9a0aab9dd1705c0e1db352f24fc54b9d8a5602e56eb0e0ac49d9baa58560f67195d0149245c04d24356d0c0f029878ba4869f908c287628c210a1a7e415a1aac0a50c1e8c9905101ed43c850c09d5dca48b80eb91f6716c1f679159))))
(br 139
(br 140
(k 7 10 0x9e8c540c188ab08338b8ce33808a8195e19ef4022a130a2e8419bc519c4b038a757675d610839a0cf9a85bd629582aa095256ba922e86388ea33bda485718e78ac33dd808a8717307a5)
(br 138
(k 7 12 0xc42640c9d755c06555759a3a8687557de856c23a8154ccd19c907032c20166d4c4a1d41ea6158577a19615d2ec0e0641c72c198aea56994b02bbb794117670257d271dc824c8b83e80cc8a701072567a503cce11f34e48a4c14356411be8185f43abea5aaf281503995d044990f00c22132213296597b1871430939f4b20755670b)
(k 6 10 0x6ba154621e968182d0f6107006b4a5c1c0e1402e692b5d215065c3745d5e16b9b087505fa1ebe7307f20aa61059fe062baaa4e9683175414ff84b3120c5d7d4117190743)))
(br 145
(k 7 8 0x753b544b87e40a6a09cce0e060752d04cfd065c288bb345a00fb75510fcc5041d0c05be90c5502cdc0120dd59c1c598ea0e4a1a154951b0b06c47220624e52094175ace0e0a35a2f2845fb93250d593b)
(br 148
(k 8 13 0x620be422e2094e412884c845b4631430b694670175f43611de95242a92853220c57c31f3015541b06d2852094c46d0c9c30a1855030b023f9dd8d1a720a7cae0cffa707cf9d1a18bb39d8a32939d0eaf2b4e628f38625d5f29430628601f368667af4919a0604e8fd1f3ac5ae21741a50060a870873bce00cc5240fd0d25360195a877b5e0a2be0fca19486a169ff6168da82ea18a5d550c8133986822fcdf218aa93b022a9070c240c6687e7584d45050ccf02fb416d0d76d4143091719c985)
(k 6 9 0x1de64338581b0b990693816058d8d14c85e461607220ce76860b9462b1fa5082f6082677ba91260b45faf22b7b7d1f49ab))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x20c000000000000000000000000000, 0x27c7010000000000000000000000000000) :=
(br 132
(br 115
branch54
(br 118
branch121
(br 106
branch209
(br 100
branch256
(br 97
branch333
branch368)))))
(br 131
(br 115
branch428
(br 118
branch465
(br 136
branch491
branch544)))
(br 125
(br 136
branch608
branch667)
(br 134
branch711
branch780))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,false)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b2 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, false), (129, false)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b2 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := OMA.Board238.result

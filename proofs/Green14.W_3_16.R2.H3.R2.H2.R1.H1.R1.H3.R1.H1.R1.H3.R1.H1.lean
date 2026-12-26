import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 127 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis. The same
initial lists occur under another reduction in PR #348690. The search
here starts with less information and certifies the larger cases.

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
def choices : Nat := 0xede7827e7d7c79787673706f6e6a640005e60603010a04070d020ceae9e5e1e8e4ece3dd090bdf080fdbebd6e2e0111514d7171b0ed1d5d91621ded31913da1d12d2c9261f10cd27dc20cb18376d1a66c122d82bc5286bcf448536ccd4671ed0be3dbb2d81ca1c60682429b792c6afce31c8c0c788b6bf25328023adbd2c309c2f4ec3c22a7f33b88394a0bcb4754b7739ac2e639b9847b58a7a3846a68e6959b97b4dc435ae8665575b715e3440b284b0ab3baa994a8ba43a3f8789975690493e428f965a8da5533ca943915cb15f9fa1ba545061558ca76c9d58724c416293a8b34fa2a3489a529e455d749551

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
private theorem branch0 : ClosedState 0 238 (0x8100c080000000000000000000000000, 0x2072410400000000000000000000000000) :=
(br 101
(br 149
(br 89
(br 123
(k 7 10 0x18ec90d2921bf6ef361698a88089b6bff23214d9c9839503c0f47fdffa6483c3fa64abfc3645fe2ff908a328e5fe2ff03cbfe232b4a66823a9b9078a9e176e493978220ff34e464d813670a08812693fc822ea4e0d2320fd82213663137a1)
(br 83
(k 6 8 0x33924e10fff27cb3846e4a519c9f2e20a23fd1113e471046941514a3fd110df91feb6d9f4c249c338965f4a12e95020fb01)
(br 147
(k 7 10 0x20457eb6c240cd9c640bb36900b02ed93e4b3697fe8273138cd319a0abf4113382ce23969fe6705211c46c939c784421384c198289f94510b1169e701fe1a78456a7fdb6433604fc7c269048054ff90f28118053ff3607ff4942167fd)
(k 7 11 0xce96284dc67d905023426e854ed0b67270a2d2348272f0f4ab42bff1a544c44c19b3851c1b39f42603e4e01b90cf720b92529726609fccceb637c209c09d04966e46ee01ed0e727c9a41f0bc9ddf940f0b11b3))))
(br 94
(k 7 10 0x533508ae203ec8a6e338ce8f90cc13b3878fa13b38ae9842e26a120ff4120124e8aef907c1f490ff88e0fb4d036992f2480fa3a68d279a39a869f35b272642ce656d7f6b10aa4747c84207d9276c4e841aa09a43a0fa3e9fbcb06b667fd3301)
(br 84
(k 6 10 0x4b9345e098623b4216c0b4a02e388b188c8168452e381d31a13b08352c5d0a483eccb09d351414bc3969fb2944ed227ec442693cb8cb31014cb5b27db01)
(br 104
(k 5 6 0x7fc0fb4703b1da114ca111713118ed62304222084451c1b71a18b)
(k 7 12 0x13f7963fe8d697528460094694d62c70d48bfe19bb8d46493fc223509fe6b015b0ec0782bb8a1390aad81e057243f66b4a08847d96e66221e1d96ea40508e0a02331db5cb966269d876b303c0f35cb450b607bb888ef2e1ff467cf3533d3271021e00f9827c801f3c7d93118e23528781f01b07dec87d071fcd431622c8c0fe3f9816118dd0a98a1338483fe1df35a3d452771)))))
(br 104
(br 165
(k 7 10 0x509342f06f6f42ba0647408d1e78e95094a5b0f370cf6b5d34c1f623261780673e0d4ccf0660cd62342e26203a3262470845302dc6860c2f00cc983ec440bc1f622e342d63be48e2c10974d45301f6a5094d85)
(br 145
(k 6 11 0x14a1e178d61ba17104608d0c594d1c8b00ff676387b4250926ce1d9ac4601f273b4a229ff12ca14719cfec70f6864f5d344ed0d994a508789ba13d1d0b)
(br 161
(k 7 10 0x42d58bc45918de841b43eac188eac495b3a120ca68522e851c641fe0c71a52f14c19e0cd6fe118db8d0dc80e91e383ff3f9782b3d021531df2bb313dafcd08130e98a881e7f19e4d19a1670b08d3a532ce1408d98f4bc07ff0f94fd807ec1e233a0ff5199)
(k 6 10 0x1163a4d71631bb0c5741785fd201f4afece173a588af4ecd942491252d269a3393a62261421f363a16092baa611c581fb327a4c72160c0fa5119d9951))))
(br 94
(br 169
(k 6 10 0xdd7d4506a00fb1fe8494d35acb111511d442229963a0f166267623560040587aed9833b305837628a58a88b33fe80a014d08cb275473ba1)
(br 159
(k 7 11 0xe223a1285342845f228694bff865088454240481307426e3a89e511304e5fba0ccba9e1782d1426b88468e7742a6199c45282ddff75f9e66166a04974dc9926439e0dffee35e02cbc50bbed75de742d83be999c9849ba02c9e5e660fddd79ce092eebc45779d2711)
(br 154
(br 142
(k 6 8 0x1ee756700b195db3064f213599d9660486e0fb0f35f97fea7fc2f06ec477ee4e8792d3fe53c1bafcd7a287aa7a6c2c133b51)
(k 7 10 0x288ec28ee80200ddb3bf85e3b04544210883b01679519d521119cffe36d9ca71513a5e2322ff4a19cedda07776a28fb0237633b4c761217864afd0234a12022cdce59bb88ce94817bfe699605444bf74ce8a4e09c02ce0bd9cecdd33a284b0b028cb11275133))
(k 7 11 0x2cc17e4b38dd2f13a598486cbd9cec33e49482609d4f74b1099629ace09f756222a200b2fcd110165e17e5ee99d14049a43f228e18d209da553c3ba114d48441b889c0b352947f0770641e7d284a68125d3736c2752a68093b3fe80b386e0e77ffd7b8ce801aba508a0266045a95cbcc76ac04d683e960533a26ddaf2f27116d))))
(br 89
(br 169
(k 6 8 0x22e90f14b7274879181d1d914449eac2d02399c707c9fa44cd28164626aecd203f63ff4cbb9388a89061de9c8cb302d140882a6544dc692cc240899a2812691a40f77115127a1)
(br 159
(k 7 9 0x5795e27ce01fe32ee7480f276e94a27e92f1ffa1d20c112729a6d09d89a03b56228209cbf740b0449c7153a145014c30e216a74205f4805f38e80b9b0ff5dc189388a3103ec1418862724e09cbcee0a0b934d1151)
(br 154
(k 7 11 0x55d08d22ef9ecc178644b3904d2812dd274d6705e5287773d793d5888132fe90ef4a59967ce7727672904111ab0741b79a100b77a08ed341c858eb3a28059b877c34204c2d9c03e49c09938a54d7f050ce2614bcb3fd35c27269a1d0b00fb07f82fe531991151)
(k 7 10 0x4c75d24e04c74bc07ecb91d27670dc2626d9ecc670cf522f3b0e727a904c2d046dabc7fd2779cd8e948059b87c4fd220cc9a513a6b380fd82d8f4a05f9932188e9388a88a52ac9c440282f24d91934a9a1d276745))))
(br 84
(k 7 11 0x22e9026670fd8511174e3d28179df4906cf92012ce8a0259c049c1781f617ae888649d978baa3d20a69eba2992e0957e84d9304c1906a507d974ec59966b93b7f0d8a5135bf65d110b45a13d174106944eb1510024e008997888021d97f480768ff090127670a227cd79744513e62c3b229884507d8f4388160a0fb8ba522c57eda99183df12bf457f58ec0402402220b054527a10f)
(k 7 11 0x84431daf64c4023ba967995b58223e0adad4a6a2c4ac8e2c19cbe042869cd37646a628544191e8ce12761e9049233924f328aad04a4ab1c215dd2f015560ba13bbb077ee023a6135e1ba05d3a13d4527))))))
(br 105
(br 89
(br 123
(k 6 10 0xa1b327c95659d09bc2403e5fa4850121d6d374c9e93d832f0248334835dbe9976f3b05783cb4c685cc2f1f4b31e84fba5e22a145)
(br 158
(k 6 10 0x6943893b8e662285cc932e10a5e767309cdd2f45ad08a5ef3e53ccabe90b927ab25291245a1d293cbde3ffd2f9891d3860fefffe5111d0235e1a44f911e71351)
(br 88
(k 7 9 0x2846c849434a4a41bcc4db7bb8883b1b51f639799284923ef8e86cc0f56c3c0781fca38bfee84c45425e598ab424bb786e9785eab061be5cd4ec3bcd80f9b022770f7b6f07a2a5587a1e3fd0327aee5e522a86a553951e9)
(k 7 10 0x6f25e8417d68d21237cb9d8250884a282d59aa49f250cbb98f3250466bd2798bc44a4a10dca167d8a881e125b4874d08e897b1748bdbc442317885ad24841ed8894b78c8521d3a624832f045d2dea1b97115a29390a149975684fdb6924a42494bff4741d336523a23ec2fad0bca6ccffa148a1090d8901))))
(br 131
(br 114
(k 7 13 0x550f25c31dc474ec31450498c8a8e9268a08e4dbd3e2ca50094b05122bb825fe4cd4452a9bd7927160928a9e030a1bcf2568be40fd88c98124f0120d16f30df16e2075db696f0813bdb0935310de05424753c2a8e907567634875775fd9e702e63dcd46955519727)
(br 139
(k 7 10 0x1ce5c39cbf19175a00f77118b027c85f26a3742c5c9a783a64dffa748a8462dc41a9d8ff60754f7727c86b791c45f23889eee2327166e8ab06f307fec9b8c59026d849a988e22e4bfeea1a916355fc81ed7d21cc756d771de2c73f3119727)
(k 7 11 0xdd0688d4b160462c9c7304e1fb1109fa40c8444c22d3c77a43cdce500445934f1ad44374bcec8a1239809279473f744f21115e62f116d09622c982794a513a782671ee84e22a21e074a2faab4985)))
(br 155
(br 77
(k 7 11 0xbc9c00aabf43c9cbfa445a783b273da1371cc8b22fb4045dd0ca13710ca137ed934f02316e228556148d7a52434a3edcc148678ce7de148117f1c6efd29efff276f0cc9300942e3161fee44f55508da7314906e33bab05219e3398e33514972e72f90a49efff6f2725)
(k 7 9 0x410fc8410fcb0d241bcc8994509e305efff20f28de3e888276fe90de4e2ac9e2d124a520de224e24dbcd41bade6b0aba1bc9449b8d0c4813e5e5ffa178548512bc8be442978937f6f118b4f0dc66430523fd39400f9833112f0f6853e4c004bc44332538c774fa10985af))
(br 161
(k 7 10 0x142866e004cc940e8a1371ac99e8a21967e84a00444bc1da109851bc250a12f853d13dbe4c251e912856f092122c03c9ca3d21177e1d3da1372ac27a109f9c13d0946fc9443458e9934f02f908c5b88111ba1cc81fb7483fa5f49486e3ffdc62c17fd0209e935276f97)
(k 6 9 0x553da13a47cdc00999283f948ff42922848370b51850bc14978a3d21ed09b902330a54206a177ea24e4a0bc51e93708b19738ebccbf5125e597)))))
(br 97
(br 149
(br 81
(k 6 9 0x5aa7ec5384ed852a7eed46fb214ddb51f694d422c28fc99e6b32cc2a59a15bfea7ef2c240d06b67db35b597)
(br 88
(br 89
(k 6 11 0x4fd867e727c8f327c9dc441d074ffa088bc36d9d2879f1d9cbbb848ee12db5938f925f7c0eace5f9cd99fd825d4cbb649fee1034ee499dc0b5fdf980993851169)
(br 69
(k 7 10 0x155286e87c29a6b637d86fb230541583acf9fa66b260af942a2f01e1517c90e944f13c642308d3ecda5dc3793f627edb766df901fd1e69677e8ca780ff05f2b7194fd9ba0d4b4f3dd4f0d56e1a8be78ecddc1ad986aeeedbf97)
(k 6 10 0x1ce4f96dafc35d4a0da65c0232667ef1d984f9bf0465ddc459bec1bc7efddc7705177695503b696fa90ee220e8e5756f6905ff75bff397250cfd0d3e62fedbf85)))
(br 116
(k 7 11 0x87fa5ed4c46f0462c7c1085647170a19612620ae845a81f36fe72e03da40ff3166148d0cc90d80fdf98130a3a648b759f39703f74a0754427b77a4d3c96f1928ff2df4fcc3cd434cb8731f0e6cfd4b87bb81bc5f3160df99080db4f9cb9297e0e77e6987e90c280cacda5dc2b0ac1f6a51e60dbb8cb4908cb2b970912eb20907d79c19281242d27987c35e9119d0d)
(br 158
(k 7 11 0x8b0832135852d41d046eedfde72a7748b3a084d43cc84d54c29484f327cb9aa189435091525123046874207ee7ce740490afc10d39a48c73afccfd43f484126b0b6e16a872e4e9188535164770891ce885118b2d4c504798d6d48b854f06bb5970ce69432308d069720f4c15a5350993)
(k 7 11 0x1fbf0481f856c80d9af8ce76a529ac265d0c0fc2824852b8b04fb2a83e872e06ddc8c595483cd4b30bde63a22b7ecce80d1a84807fdd309853510a2316679bc121a421b68ff1ada83a338eed2de1a4efce50b7eed4365c1a73cee1201fd6f771a5ca358ddacb8f33ce5ed4a50915264e984c29a87390c288c6b16059f3b53531934f)))))
(br 161
(br 89
(k 6 9 0x2145a34d48bc2404b786b6b2e5aa5ca20e8636b6e0eaecb509930b12e31a11ca12970d4c5bc1d37a88284a6725cbb851102208cbb686297a942b482f6d10aa9696f044d27fd0927)
(br 94
(k 7 10 0xa20046b26120080fb1e979bc4b0f4de4ea20dd2f110bc27ed91b49387fd65808486a1bda40497889387fd6580c9d783a0bc15bc1a86a165aa7a586a0d05090278c824462c27da8b5d309359321)
(br 99
(k 6 9 0x4bffd9e6a6206683c8edc2c03dbcd414c4846da4c04b3809a81e0d7429f2603e852c17fc57420a8636d9c33abf467db010d97)
(k 7 11 0x12c4b868286799fa0ff98823275e096d967a91acb9381ae5d0c9e9622c6a279590a5c140c76e94a900fcd2f2b0ac3d73d3ea5a6bc3519ea65c9c24d9298346f3124c960120c1cdbc6f0969a927af002192b2de0a1a5f954bf0c9e339b495fa096fa9279725))))
(br 141
(k 7 11 0x39c7427bf1d2091282b79d217ba4e43a5b4742c0788ba4f31e64a11d5748e80f9feba5bc167409c2ca105bf0056dbf1304e1dda4141fe1dc9c7c1549efe5c941a4144e74b44b9883e0f0503c354b0128bdd0502411af2785cb)
(br 145
(k 6 9 0xdeb5311681d0504fba5e08b7f2ce8259d06b3a37f2c987fd394348d23ffe94178e4ddc26cc2f1bc0e9084a088b1fead4009a98813f2879bc07c2d392621a509ddcb)
(k 7 10 0xeb52b16f2844a1e49c0150c1b436b2e5a04f2e4a2bc7c71a79c64f2edf66154ee0a8525c0d7746cc6d72c396a49f2396c450a3eece5c1b18ab5ca50ab5ca96164b9c213e4623bcb92b48f30fd889396603f64be6a1059d)))))
(br 89
(br 149
(br 88
(br 72
(k 6 9 0x2f31c3f6378de1fb17bb80487edbc0f2f2908c4b1e97c280fd8786f1d83f61ece1c90c21474e41fbc3a11427a5f5209f3ce5b8bfc0fba96e1fb1bc3cbfe1a50dcc69168d3ce260bf3)
(br 63
(k 7 11 0x2588b92799e792efd06d0d1a84a5f7cf37112f425cf9f38339e72e0aea3cf67241d4c86cfec1e7520db536f072e0ffa1e6a960dfe6ce38d0ba839a919b6edd550aa3a6ff30d27f9e60b1c554699e677253cea76cb6434b1e6698783f6a9db3747f95b06a25548481fbd983c906a12711445bf3d975e1)
(k 7 10 0x37a665c6f0be95dc13e52e3fd1ff46f77291c46f119c454e6aa798df3fb00ff3ed1297fc3b48ddc7727cb3ec80945425d497d2ed8a513e5356c9997010a42f1fe85e2a2a474ee4d6716c1fe89acf06378deee5216c7fa0155370521e14aa4770923fd4d677ff8770d19f6c942f1a86f7729004cf53c34a27ecde0ff5b73204b665ff1df617c8ff44967779709)))
(br 142
(br 94
(k 6 7 0xb93b0e80a07cc871050fcef84699029da07d80e483b0eed80ff29937323222848584b0248dc44d0114a4608c7fb3645991b)
(k 7 11 0x1b49034841d07f91427eecc370df240a9b8587ec229b8040b110914e0211a98dfb815e908c2c1feaffa321b9320fcef94a161fb0841bd28997713e48c7fa3736015592312c6dd26e08ce937010fbd22fec6e6435542308c340748c2c5f606e640d87f41b3b0b3477216875207e4711b1736e530bf3))
(br 160
(k 7 11 0x2caac902a55994504c1638c74142a988db691dc3fa0c65cefdf3732a207c3fa6ef49ba3274dc88a06ee8286cbba0e0459115de9439ec9b2460d550e655d9077a5935222803ec9ff5fd868bfba5218b996f036690108c0fc19c2231fc9062327ddcb887337ec922b9e30d969132d05f3)
(br 169
(k 6 10 0x6cba4ce29565f437828552128cc814d8954dc0141cb918050fdd2d18a228aa815005a46c3a01515323efb0a0ea640114ecca919670f)
(br 70
(br 196
(k 6 10 0xbc4c87ec548851f1174cc97d18ce0287ec108fb64bc67e90f01ba30b64414a93ffc4a1790cce481e7d0861e9322a223ee92fb9)
(k 7 12 0x2c5e85b904bba264991f05b687ec1730722369cb647d525f4674822a203f45cd4b49c59c6cee978782f04bb2518fa5dc80fc1b38581afbe98a348fbc18cf720a0028a31e11288bd91a90cce482a0a87cbc0abe90a5f72012da8a80dc9220a45a15533392aff))
(k 7 10 0x3643e799e772e212a8c1a0fc285513f32442b920a748376f2a4be8c1a0fc2876369b82a5f933202a64a2671dcbc3506a421bc1cce48a9990a92f99a305a0a38cbff2f990f1f45e0ddbcce829bb9230265b8ddc9722e78f9c5a06cd43f6e0be66e8a654affcbc1a82953339216c6c59cd84c04718d966135ff81f5573b90718dd9bbad417cd5fe4f9))))))
(br 141
(br 123
(k 7 12 0x7b6809879781e25c5e625289d15b43f6223f83f64a3741fe3698f481fb508491881feda220ff43687ec1a86d883fcbb0debc58abe52ed2624a5a5d8aff690462cef5d017bfee888ef0b25453b1c20d85a498e5881fb3b6f143629207ec06302a5c70fda081fbcd6d11006b7ec771fea4d89540ff76c77a40fd9550a093621a277f03f6b1a300fdc181fba56d03f60d11ae8d2ab8e126c4850ba1259b)
(br 116
(br 167
(k 5 8 0x125363484a62264d831691328450bf924da2203ec624a9b3fd)
(k 7 12 0x1e61e22671bba4111e7aa4ae91d1ec67976f052878885d4ffb3858ce5e9a2ecc42ff99c18bf888ce1ff114ce163397a7fc0bcc5a4044c4cf269a26228e9421fffd250bac45ec50b3cbb79d87a6707fd4ff84b5e3a0736d776715e57bff47fdeb2bc0f1a6de7f32e4a83ddc44c750f4b78fe4503feaf3b867d308b6fb1f03eeee7fa0953fa0ff4cf766fd094ce528bcee03d14a57f0b11934d9b))
(br 158
(br 185
(k 7 10 0x1d36e74939ca03f63692ce03ec509bba6dc37271fe8bb9fe8bb3137e817888ff43faecdface96089381e83f28a22395159e4d3459348b24ff749863c65f21ffb99a4940a493ea729247feee1db953fecf1220ba5423e811276d251d)
(k 6 10 0x3cc3698f490a97124893122c19284d1b474c48a2248924d74d09124bb8ffc91115b53ff12175344d9c09625146d26a24c4316fd968ba453384e3ff1eace1ffc487407bf9545267133b))
(k 6 10 0x25531649b1d25dbc4472b7b3811cde383d9ba1e90ce1e5e077116d044de6c1b77c94896fd968131103d9cbc55e904ad267074ee1be0cee522203d9a22672f3746a55e93927))))
(br 145
(br 85
(k 6 10 0xfdca8760c7d37e38df4a02c5b567d18f060bea49f34441321f4a272f0097f6f3bdd02c5a1384e1f93b3e9285e13814ec44dd91f65a266a4a90bef347a7fb0bca93be3a1)
(br 69
(k 7 10 0x139790a2737ee8ef07f6643a4a0e83bc7422d76c9a779356a1de32d4a59c50c482550a3ec036a5a0b176bff1d0816c0646ac942adb4ffe246943f21798f575a1c82f3902bf87fa199e30175652236608807d280f1127dd2f264068889415f44901417066483f74a2767e5)
(k 7 11 0x83b6351101d3b59d592811dd03a4d928282332fa01fb41116f20ca302f2694c9276703f62f3e80fdcc81407d289cbf740766c5a0a4a03f64e1fec41fb0505b38ff79472813d58050d7d1f07a4e5f9a2aecc6f728fb67268222138276d395c82c598b404771682be928aba9059076209137c1bfd8f28b1bb3b6729)))
(br 135
(k 6 11 0x2d8acc6f0ee4f92d78c2d7bc6d77052d6e55ff36449ba7fb26c2ece5c6d05ac4a4c95c80b890270fd85bb8ffc3a126e417660e9be7fa3b89a3a6fde5)
(k 7 10 0x31063336222264c499e5210c439c9f29619b2e4e7a11ec8886d03e49c3b58dc84891938592d595218b94840ea580b27c83a620160dbb2fb22203f647d93ae409c443f6b30525f31325ab15986e59d884cae8ff43d088ff92c92d9cdcb826718f41f32059524e2a829d81654938140fdb34b1e3378e3af3d999b31a1)))))
(br 85
(br 149
(br 88
(k 7 11 0x95b38ed82b71930ad342ffb6c15e4b4cb8970bff4a5f9bec94a13a8f5c42ff8ac4da5090ff8371a4965c0df3f6cd209f2e29a1a4bfe7116cde5dbf625c7a75710ffb981baff43fa1bec6b924d02a87f43d7fa0de4e5a29b69301)
(br 99
(k 6 10 0x53cc29cd806549f207ddb01c91526f1787801678fa426b931fd0043e9a81f36432b4a1cc8a1593ce9396f79b886e0a1b80e386e1c45f752f30040a932ba1)
(k 7 10 0x1e6e279a698e11965064cc3fe84712b1cee3e6420d6a91101ba9a10b930574245132420a124b83b22d2c99ba18010ff850b883ee5c26517244f91c417db5e381116e22764517d8995b83ec8a6f432604434a600694d409874445b88c98bec79e3a94088beca742e22fecfff09218b)))
(k 7 11 0x398b70b142e2a637939d86fef0f4dee65d11299732d0e312138e80a7793b79dcb85d3d09cec2fb09c95340bee2c06a4a4e76120ec860a06a0f9730090ff9a9d93b7e596a0fc9ba5e31ca5b927b8827bfee82b783d8903d232bb5a10251d027d49293b79dd7942388beca102daa68c7831384e38b785f648daee8c752c598ea5b50d3af091541fb6f2725cb45))
(br 81
(br 149
(k 6 8 0x45f780be976c3fb6a0d9047fd1430a8b99932159224e959c7b9b90a0fba100ff598d83e275087f4bd345504e0ff1b083de07fe4972dd3743f65aa14271b10e48789d81a3f8eaa1fdcb)
(k 7 9 0x11212168290eb3f485214a6cf8c0ee661426bc1da794242d98a1855a9d84a6808d2c284a4e2d4c985dd3b094ff605f9a2238c570ab5dd09cfa1bad554953c1be68a5855aee9229b07fc09932529cb))
(br 161
(k 7 10 0x1a3260cdc990ac670ff8560fb03057426e0538f322fb4313c2503fc6f4f7ff97e15a7f681627fc9edecf12748fff2641fe1ac1f69e561b8e7a15283ec462c368a60c561965525490bf83250cf06de53760961f276df87fc670ac1ff030adc42fda4da4cafca60c4cbdcbfe733525056e66edfb27)
(k 7 10 0x1d31603f6de4e22494b41dcdc9a269be2c0b89e55d22c4e4589eec4d45a25744ff414d7393c42cb46eb784e4b96219431602d050943458aa691b70c564e1ff03490a50538a68ce6e09206370505f7328626dca171207ec252d658cebf0943fe1361ededfb032773))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch77 : ClosedState 0 238 (0x8000100c080000000000000000000000000, 0x20f2410400000000000000000000000000) :=
(br 113
(br 88
(br 136
(br 122
(k 6 10 0x94121e890bc1991f6061ece097c41b467643c5c83f64bdcc34ca6bc0b6733b9e253112c4b2e2749f239c9f2621b59e5f640189b4ce597091d)
(k 7 10 0x2f85f756b068223e0e6223e2fc0c1d6cc94232e25e0c4f90484f907fefc7d04cc9702fc597bb3742da1a5cbfe1285e1ee7b20947c170d0962f0f8ba184b2f7e03327c8ffc75e11f01fb9d06cf9ca2f07ecea3a83f776919711290132972d186208948ce4e88827943f6048751131031d))
(br 128
(br 122
(k 7 9 0x14d78e8bb172f09f3120f68c118ee38bf422201e7141047924a2a16e4b2e07f28a57c72cb87b9328e5ca4f6fcb70d43cb7578e81d030ce661d3b07d8648be74c2315a508c4fd8be43c67f24ff0afd27f9a83a7fbb79709)
(k 7 11 0x660d1501e665f897bf33797704a0da3508afbf1b8b737d89f206dd888a84b88d180d973712f3f3a0893fdacceb272e4a3fd01e660dfc4dd0f0d12c0d054be1e6e1ac20bcaff5d75f7e2e53f681119777290240f096fca40e8486834dde5efc06d281e9bd3093335))
(k 7 12 0x4b825017fd579cee2e6e07ec465ca4154b92e1142454522e86048120489e7882d60bddc2f851133006971512e3a0fd827ce787f110915055ddb4024eccc03c9351926a170cc2f119d8500c2e00c3c019c4e5b25f7e0bc3c3b3896c1f61de745f078bcce94245c9d876be2041a761fb01f60eee52c73ad2f1ccd9ad0f97a967)))
(br 144
(k 7 11 0x76b1325e4da0e93a17b10122e860766a12513385013a542dc8648485e146e848e5091705d2e86024d4c6e4cf2c44a7452ce8b3126a37972946264a854ccfa41aa747cab12ed63e8605c5fcfab83f686521df313a89f301ddbf4cea27240eeae8409f343103922e6de854c077949f21a848521d0c935093bab3243a89f385a9)
(br 151
(br 135
(k 6 8 0x79ca01a3f62a1515d24c2fe500fbbfddf2660672a3e5587a0818b8a23c8f8790d5a9b81ef3037640786883e696514397)
(br 136
(k 6 8 0x119507842ca8bd0ee55244821756ecb9ca47a0988e8b317a7c5c0ba1cb8c4a92d79d765a9bec4add8929)
(k 7 11 0x14d04432995053123a10e5c6cbf94cc4ec286265c51ee84231018a8897f2ba168414c84c444b5912432e3a1a08463025c9b5ba6a01c9862b50a21ad36e671e0e8348e86998350ee5a9923fd813559970108e8ff5641feda8a2d21b1206fba96483e0414adccc0e93ec297f5b9c6a48c17db8e24742018426208474310fb70d53e9)))
(br 74
(k 7 11 0x3fa4088232fe6527982ff3973a434748547ba68450f486d85ab0831d9d0771fcea4095da5cf34b949e63a67427ee767f2890d3ce5c7442c7829a094f4d08691a5bf21a20fcf64d906c494c106ae4c670985a9193a4e913bd32e52798318f11f07d21a3a60c448c9c629db79971d23dd342214bc1ef30342353e910a142634ea67611876578389aba9b9)
(br 92
(k 5 7 0x5c1a6e87e581703e5dac5487ec80f953dd5b38176b01b3a17d93f8856dabf3)
(br 94
(k 6 9 0xd42e220feb18f830ba84340483e6a178be58350ecff6120b9573a559a81b39981700da412ceaba9)
(br 89
(k 7 10 0x9f1e924673b04514376c5246ef499cec1db3b9cb80de954811b36ebed68a91cfc59c1cb38ff4732a59c54b3b7ec078ea3ec9f211e505c4f92844f8ba8507b42c835f552a1db27c49671d0e6ee4509f2348682e6ace66062ac1d0d7d74811d9f329)
(k 7 11 0x2c794e703394061e07494018a7a43d6c74a9c3c3a6a19c67e903fdb547d8dde9f117f81cf95a4846e9d8923be36757e876290ed63c6f32e022dafa10c78f8970d0347cdc14c18345f9ffa1febc9cc59be81a35e9b59789))))))))
(br 89
(br 123
(br 149
(br 147
(br 179
(k 6 9 0x9fdb34cb9467fb2941dfa1e9e2f2fb27c01a42fff170349e63cdb48ff40ff5a442cfed84a484ff83ec03e5c2aa06b84ac51dbd4b48aa28ddfb520b63569272a71fd4c79bcf31)
(k 7 11 0x4f47d80fb9b1a4e587cf3837ec843109cf03fd4f1528527d90a810684cdb481fe93e40424fb491fe92614c9f63fd9b17124354f007da48690c5bffc21031413d53c449f218822313d5bf69ed3ce9ff0822aa5eb67c27fc9f21dfe9ff410264f9249fed3c490f627420980d0949c70069aa4b48d3269706fd4909b99bdb))
(br 87
(k 7 11 0x6486d28fa3e09978ee970f95a5f360c81a03fa8fb0f7701f601e9ffdb27ccbec035f47cb92f0ee8fb0f1fea79061b6bfb4913e4260f07ede94c9015495fd9d80fb0bfb07d87f43c151f0d2101fd0f34a43b60648ff694ffa49790460ad287f61fa2943fa0fb7745)
(br 77
(k 7 12 0x1521fb324d47fbde096568d41ff591feb7f462fff06a9ff09fbc06d4d084e09ea604441895b3fde062f2ef90c47fa322ed20b7b96fdcd83fd01fdb907b7ed3c6fdab5db3fb60680fadee5bf7365081fda90ff4a10548bfd3fe796fe83fb726ca843dbf69e0f2dfd77e81779ed9f77)
(br 177
(k 7 12 0x3bc9f202ccfc3ff3c4de7bff7bc0f27fb4645c45116540d1f1140d210f4f97201f6dfd1026e13e43fd417c81e6a9ff4f079a587e80f88d2c9a290fd045116fec9cfbff41f2867c2a4653c8a285e50b3edfded770a587ea29b2ed9f13e445068eca1366a43ced9f21db)
(k 7 10 0xad0ca844f913c4f91e40d4fa177152321f2167c5c2f05e3fd9b00d691fe8929b5689ff0fe84a29b21febb41bf21a3fd690da2a01a4e1f955099f1b34a231421e9f0d210ec10e4cf84e2ae94ab27b943036c4c901b3f0afa4f81aee098361457427fbdb)))))
(br 161
(k 6 10 0x6e8ffd2e278929bb151085091d025d61a039b6098e84a182c88edcbcf84f0f426a4152be1d3fd849444c4f03a5e1251dd0af77f9de77abfcdfb528b0745)
(br 173
(k 6 10 0x3a431b11042f074eb622207a3cf10ed88bc5dcc7d226a41d2f1138e09f6210ba095e26460744c0e038b86d89620ac3c5f521fb45)
(k 7 11 0x1620bdf4e91d4f00ef6a5cbd3c4bd883b520753caf649fec1dad2f31731d6773fd80d4ff9880fdd082f434b84435c31d4f1ba07457b626ad091ffa77dd809af1d314505e3a17904ef17dd82f90bc6474c4890bc44270745e3fd0bd633e2f2ee631c44e674a48dd7f03f6dd74e38e8b14903a1fb4fa1519b))))
(br 116
(br 132
(k 7 10 0xbc0ccb8c4556e8aa32b34f0ffe06e185ef2533e01b8e8f374c71d6d1fd8f63366391f367bb35128cab6d178cf1e5883b1e2fe5046cd141d1c9b2ea11fb2e91d0d0350a29c35d4aa3e04cea0223f06dbe6a1ab03)
(br 128
(k 7 10 0x1d417b4b80d07fdec27a58265cec03ef6531627877c32916516353b979f03ab30d04e3f8694367b61384b5fc8687fdec50a7fc06d0cdbb83394bb963ca0c76cce50a6fbc0f93edffe772ea20d43d6203ede840f58a8407a594cb8460a5e4234b160d3b9350f01e223e660ee8d42374ac39790f0d03)
(br 135
(k 7 10 0x7e601d18e83b51a11e63aa11b63a509da09e62958ec942a23cc743ad59481cb8a2288a2ff0617075a5dfced46843fd8962b3f1284eca4107b32ee651b940c743414cd9b20d4783f7ca3ce5c0dd91b6779741730133ba1510ece51d0343)
(br 134
(k 6 9 0xee8a55818061442b030f05931cf00c84ed04ccaf1d845210bf280ddb4fa6c4db9947cb0f9031d1cc3acd8264ff5100d5fe87e4232b03a1)
(k 7 10 0x2ccab1562e3e060aa09031f1782ac5c0c3c0b9e4e6b203f7064b82e07ca223e826604e6c0f3a83f62fe53856e0effe74ff956322e09e0c0f55a184e1a0f9031d0bc4b9ce9fafddd85e8a2216737560ccbc4c179587c2f45e51713e1d130860f92283a9f17ab0329)))))
(br 88
(br 128
(br 157
(k 7 12 0x4ba8882031dd44444bd185e97b725c961a076ddba5bb75040c7b0340f99b51090517b0d0974a13f7465f520548be7bd673f973a7eca9af2cc3da3ef95de5c1c0f136031fea84441fe94a0f40adf6c07fa0f9034fd806b377979f)
(k 6 10 0x4b848d5521a8091c88c22af433e074d54497208046df6d5e84351d024093cbb9a66a66118112f02fb769cf2e52ce433edc45042799c0f0a83e41503e5472dffb709a903))
(br 135
(k 7 11 0x3cf94f3731d07b681e07dd87ba10a43dfc03b6ae4290f2ecb9224a4257d14ec97077528a510fd92e03948f3a91fc290fd9732f0fe9e6c905cca15103d87d08bdfc2e53662af6d2e1505e41db1725e0f97a90df9090bc351787c273c07dc9b352d2663bc5e1fd0ec712581c3eaca40f01797df9f28150f01f217b9ab1d03)
(br 136
(k 7 12 0x13e1a09fe223e012223e08a5c1b60c447d04cce70f808cd822073e1f1ba1e5e86448073e1a6e8b3e5071660e2ceae7c5e5ca46e978171362eeff67d8d2035a73c1f239d3c6931024316943063b6e76e85c47840c74070263a0443d79132f45074ae0997b982e6c9b2b74f0f0cd2e732f1a46ffdb8096907c8d931171d03a9)
(k 5 8 0x6db70309bb72e5140e9512018e89fb5b80efe0480c2907453b))))
(br 74
(br 122
(k 6 8 0x1e64f3384b9dd580f6d0b983d92ff3732c41e448bfcc44ab98e03dc9dd5a28d92f1587641f9a7841e955dc8a1b70754a972305fb2abf33903)
(k 7 11 0x17c2a5c01c5ec4347312e9e026724fb3df51a106dbd80e162c00cb70bbf4212efeab3b00f168a06a5c528be5b211d5804d3c295c581dcc780d7b178f65097a5e7ca10593707fe85ec0bf066f432ea20543415c70aca58b0f09fb0ae2b6e6e09fb3fec586d081f4877e8f83e1a01cb80e44f4fff395655e78c8b811e1c7031df3))
(br 144
(k 7 10 0x10a42db916a606b4a0e8a76278db0905e736642834770907292c406d49da280f29396c5459c40a980957caa409970d035163d0ec0dd70345f1666526992e6a25e947e7c3a8f67742a3d21d472bd94d995c73a9f3)
(br 60
(br 165
(k 7 11 0x2e5a4030ee48c91592e111ec35fece84429987ca12cca43c2303f66a4bc788685e662b8bca401ef5e7330ac5c0c741fdb4747f0f033b9bfec97d4f981f3cc4c0c570183e7f3ff888a90f9786ec5a2ab83e3a8eb2b9206f25999206cefa0f90637a12a46e1f15233b70f8101e3f4a1991f201d49648c4b869973b3304544668de840d51ff33390f030de9)
(br 149
(br 135
(k 6 10 0x36444dcb83c5e0c8e8410f0ecbfc5c0f0eab2a9e5076d3572a327c476558ea480d690d32e09ffb66cb480fef38bbbfddf203fa6ecfe40d6fced84876559142e1e825581e826eec81ebfd7333)
(k 7 10 0x549524f903a1aa9076ac5c0ca1f29b1d33f303c23ab1361fbbd24b834f303e1fddd55a1a849f33cfff03d5613db9b11f6390ee6e1f23b1e07d561144da4dfa198266fd0e83eab1107cbfe1f90343f6a1e3de22ed8985edadd797d))
(k 7 12 0xe93b9d32e1e63c3384b94ccec2108a943b17998173504426b45511e263a47aa59f9433dd857160e8a03553e62ccbfa2f1d81c19e567731662f7d0d7f107d88bc2fe5067622f3b05e6766ce528a9332303c6d079986f48a9830bc5c2f33f329)))
(br 136
(k 6 8 0xb313332885e57451f67cdf0194ff8b8f95c3e9a83f205c74ac10dd45c7f941f5dfa4133c903)
(k 7 11 0x2841791e786619818068a1222992068201e1301e22ff6742a20bc542cc5e2aa985c50159f0354e480a88c28f84f8c978788bc55148b9f577f7d2e4115325cdc549aa860ca91983e08a9e3952330f8114454e48a9e10f3501e223e04454110f37a50cc6e8b0cd1645a3e43d521dc549420f903dbe75bac8228b14f9e8b335323e9))))))))
(br 105
(br 131
(br 132
(k 6 9 0xb301d1445a56948b492accc0c0338cf3ba0ffe66a8b22c7c02a820e6a09f2c7118b85934f0340182434cc01cb8c50c63818460cc0fcddc11378b05)
(br 162
(br 88
(k 7 11 0x115dc1c2a95a0f2e1a214ee0e01e4c9201fd26a01e4e14ec0df6320fe9073c2081e1fd3507c64bb9adc90a551917c8440c24cc25d3c9f213d467f57e9bed0a0456c27c8c9b79337d86fb973725cdb0ca7ed76e203d3c5bdc822330f0324c930745778b)
(k 6 10 0x4283e2160c0df78e06320c694070fa292463c19d34a0772046feaa11f4a7c5b887b130c9831ff8978ba506b0285333b0c457eeb9e415c855fbc69215c63abc2c58c7570d4f5f))
(k 7 10 0x3ba793e455bb81813ed84989ba2a9cd56072e5581e0d4b1a6ee4e0e4b85ff08848063bcb85ff08848283caf9d8324b13b9879dd17cec8a00eef2ee67fb0855f3b25d0a3ce5dddcf8c770442407ddc13ba0ef8ce7569602255c1bbcb80ef8eacbfe11092703b933)))
(br 143
(br 132
(k 7 10 0x290530a071baf3160622c4427c974778b790c40744863b67fb30c8501f745504429c8f2ffd0d45f21b9ba0785118b934f0d42793e62c621376e9e295d1169e2162c0c840c5e62c312081137176162d3e4d8c18a18860d890340d499b8112903f72f303778b05)
(k 7 10 0xb64f421386221022018a93c9b8837dd289c09c540e4cdc4f03fe93ee94bbc5801c29dde45ff00d8b032141bec0c35c4543a56cdc0190868c60543a18f1b6062784e06ee01336030d1d50b1609efc038b7729f3))
(br 149
(br 77
(br 123
(k 6 10 0xa517c868509fec1abb87f4a41c053069fb06848590d371429fb0a6e5dd0c0ea85541d350efea79095b919ab0194fdb6e0c811fe9eaee1f906435db0154fdfaae41eee1fd2927)
(br 128
(k 6 9 0x664b4f14b160a3701482d2c58f8dd333680ac08be40a8797fc3a6a13f662ad8b02a38cf24fd07f43c1f216c1cab4bb92927)
(k 7 11 0x6e3e1d4171c6ba1286ac8b032c60c9d53de7246383c0d1169ff4919dc87f41982b9c7817fca5d4276d0cc3499868ee3197fd0c19dc8f2524e3e87711349984e790ff42252bfb0660bb1a58860a044a49e443fa0ee0a13dc998334b2fec75cc17c9cc6d2797fc2cd194e830db9374754f7dc9f3)))
(br 65
(k 7 12 0x821d170b625868bc280fb2647341ed43038851a89ba406e4aafccc97480d193a9066be63244187f593e6e935934f083e62dd024d92c35f47df30fe936f3ab6303509be8e6c9f30d053311ec67102a50bebcc3fa095f724a51af48be4351fe8fa1ddf43fae9118b)
(br 59
(k 7 11 0xd6144e01f602bff499ed41264a50c7d027291fe888b81207d9ffa2d8442197fc99110929070142e7480ff9b25d2129e053506a12bf0240a47c6acfdbfe92733011c9a7be8e205114965c82be84e790ff423e61fd5584e27d867e9981f64fdbb6e40a775e4198320fb27150fe98b)
(k 6 11 0x1182a054ffacf2ff844d4cc2442a190a2702b560fea1a0df8353321988717fe822719fc827350275be937389887d1f4442b660c6f2748a8be4e91119bf8b))))
(br 155
(br 77
(k 7 10 0x45b88a2c638d26c94f02e9e509476e52ab64b1be8be01717fdc8461e6b162043e8b4f2857cdc13ee4d51628d5b022f87ae4a49fa461a78138ffdfc07c90250c1aa790dcee4fa0229617f62e4e1fd29f3)
(k 7 11 0x116e210e84142581c3fa1fd3c070894a18250d42e3e9e039cc0fcb0d3d044f559499f9942078290f27330a415148789b29898be903f202e504240e6a6608c5c9a781f5fe9469675227a4f3ab057d))
(k 7 11 0xee910a3509116e70cc65ec5e0f1e078c60d4cc15cc1d14316e206fc7422ea2c1d8c21d082bf81a0893811091ba186a5d1753f60f32389166a13f7061f09e5f838b37004dcdb9b7025683e96074fd948db298b06de9db848521d813527e997)))))
(br 97
(br 131
(br 116
(k 6 9 0xdd229cc8b3240f0feaacaa120607d14458347c0df406a8a5cb3228f803211b6136676820c4dde3972acec458ff4f273374447c5e3c95655e18481743b514431ab110f29)
(br 88
(k 7 11 0x4b0d7e727c88d780711446bcb39714a35cf14b9e54a9846bcc6041ca1e0fce1c65251af00ca3162885117c867ea5db83cbd980e07e4f8c07af457719e770338ca4a50eea2290ec54443f8a807bb72719457ecc528be4a52ff87607dd79881115007ca1e67835cfdb3740715022dfbe377a50eeaf111f4509)
(k 7 10 0x1e64ee82b5538e6c0bc5d56cca4170f209718790acc0ce5179070f909f21fecd8762fb3730ec5e17b2546551f3743d14c7078ea557301210abf4340dc910c3c07853b1e5ca1aabf41304f964c4980d2157e8480de903f94e415fbc61316762a2a9666bf28313fdee88b1ea13ae4231e33b04c3be30ec09e3317280fef288b3be30745b95f)))
(br 149
(br 53
(br 165
(k 7 12 0x13d4878839263a141f0fe86fb02f0a3e26c97d07c351d02983f4d2ea3e348221f3749fa821e1fd02527f1056821e2f07527d83f6354ff864741e4d408ba8bf08ff28e30f0bee4fa05c4fb7b87a0e4f98235306997a9459383bc90247a9ee1fdb9391de2c050854c77dd410f35e9)
(k 7 10 0x67439710c5c238b08c7487b58fb0a6a2aee4ab4126c74292081e458fd59363be6e9035211d22c7df414670ec1c534588bb395064ecab18acc1729b387a09461f49f70225c76621db3dc8c79717f9835b9208951633a587f1b18453b16e1203f8ecc63d20d424e30232e83664512f0263e6205cf2e798ac463ccff72e1ff43b5ba94151fcf35096727))
(br 77
(br 88
(k 6 11 0x2ff8ee40494aa409351a40f050ddbf291f00fb717c8bfe6aefd22a57e120d3cf523581670d24ff048ee0e049ce5fdbb888d26e82e6de9fed22fff3ba851c1f187414111f25f3)
(k 7 10 0x16464c0ec98877f303ead0c21048bebcf1e48a969e90d0340690f4d04a279a85f6dc205dcd40f79a181f7d06b6bd23981e79a7ff2458d48d7a59c2cf8df4a3078350f0feb259d8c7939cb6649af98a9690d6d7a40787f40fe903f259d3c352c47817abf34317ef2731f4e96d02e3ec9f3690d05))
(br 65
(br 116
(k 6 10 0x71dc85539aac3d04e70c8e9165c9041c879041c87d0a781e3a1bd20122e0d1f11fa60b8347d04e70d50fd4ff9ca67e8c8ef98799a9d21a3a45809910d1f7d)
(k 7 11 0x413e8a5118bfc118bfc3c358108c37a45c9d83eac408fe48413ea7841f30823e1e1fd01e6a06d4f48b93b07d5db8fa518ef8c3b3743d0406477cc0de907c068fee83e26fa6c80f0e9ac29e6861cc793fe90fd0fe8786b3dc841c91426683fa3493ec3c37a4a1178850d1f7d0323a3947437fc3fae5410ff34f4b))
(k 7 10 0x6bd24e12c5ca61a52c3408f98094fe92705fa082f9855df82c7a18afd259d2295c82802f6df8152709d323c04a7acfa694d43c270c98b8529807f48893ad91e73432f03406dcbe8ed1722c7576a0882a2069f52efd8c8b1ccfa07f4868280938ca46309f3ca837e034244093e412376e42acfdbfe9271f))))
(br 155
(br 77
(k 7 10 0x5ff1f30d6961e6a0290feb38a31e1e17dcc2dd045ca7cd0cf311f634f59e2bf6e1cd9c1a96a8fbe901edaa9327c59c5fe324da07face1e1dabfd3fad2c341c6135235288a3815c9c61e53d2048522883f6a317c8149cdfdbc0b3811770957f60380f027887c95cce329f327)
(k 7 12 0x28c78f374b9ca44147a8879ca79b989ee3292f0b98501435f4399a89445c9804afec341403ee2c122893e4bfb27110a45fcc3f86827cdf194f48f8a93505e1fa3ef18ec398ec1c73e5148350721a7a585ba99521bd2f35f0522e03ddd0c79ba47c510f0d05052761521276289dc1f0929e90048ffc447c072ff327af))
(br 161
(br 77
(k 7 11 0x10c2527b9e304f72fe1b7ea19b93189c27ab0b14b0d0d4078481217cc0d493bfb3815024a4ba17d2ea43404834bf18c094840b49297e13524e2bf57e0352ed417c1f6e2bf6049c02ed8236757e86849af4874abf4d4fe6d039bfac8696a0935058f)
(k 7 10 0x6306a62be0697c0d0357f8c4b12c35b20e42896077301e2f4b49bfa7b38a601f3c97020a75f0da900a1b164a14b526a0ffa9e050df6a95f0d09e91166d38e6cc40bd5facf190706a0d092d456620b1e1148fb1cc03b4a2dc9386a1298af8623500da9b75f25852350a66213c3c945f16e62d213524fd28faf))
(k 5 7 0x7894163c6de90325e2082141058f730bc070bc6fb2503fd37d87c5fcc410383fd09e929)))))
(br 93
(br 149
(br 77
(k 7 12 0xb6171e7e25487f391e13ea4bfe2a6dc548be64c32751100f27a915b309c4f173661fff149264995483ec9e09ea556ce7619dbf62865fa0fb1520fb4f0a94f07db8848945a49fb6fd9e63b876bfb48d483ec9dcc4950837d86b8853fd041f623f1d428fb99076daf36321)
(br 87
(k 7 10 0x370449e1436ee262763589c2f173be4138883ed164c08f5ff8c87d996603ecdd243c81fd87ebbe40be5c41f68aee06664634c81a0fb01ae2034566694ec38e382ac6a12841163a7364a10d07d82b710446b334a1e1893f6452f21)
(k 7 11 0x7d9e4c64c0ff9660fb01e9e4f97708a4e31d141dd3edc0bc99dd1654dc03fb662e54a281101fdd317b31322e8aee1534a6a10d5fa623186908781131067d3fc341f631213b87f8670a9719332c3fe62760a5a92714a7fd295df2625880f17d490ddf258c3fc5e4c03fa2eef9774529)))
(br 157
(br 131
(k 7 10 0x762ad98e63b22cc51793450af5d971e2af269e12c3c3cd164c3b1e656b9b30ffc582b0f2c73159dc87fc34bb0ed73664f97711672e2aecc935d9161ff313b0c5ccaf01e2fbbe51d8378b934527)
(br 77
(k 7 11 0xfa9133ae9fb41bb19d74e65b9e66a3cd2ebc08ad52ce2799f43d93f4dda08812c49fbc613caa4d9899932a55e1ff1575376138be7383fe4fd21062fbaf43e4ba026a463d28beeee653f6508a2b93180fe35fe9b31aeafd04e9fb0515fa513abf7bc718b977ff78635cc4ebabf6cc2864c3fe1c4e47183bbe7673b)
(k 7 9 0x38c0def6bc488941bb3842f87ff8c38d4c4ae9ca3ec9a2817d988a5312a7a4ec7d0c6a5143ec48fa2fb114bc2e978ba49a2c4d4bbab80fa9114bc548782f87ff8d743ec9a2d993203971a5ab054a54fd8a5794599a93baf)))
(br 145
(k 7 10 0x5489c49f1b96e4a92e407938af2e580d155884893d7843ca57fd49d8adb965952cb0cb0d1558824afd695ff5242766fd21fe13ae5dd9620d4a9e03ea49d5c57211f4ee2789d5c7d1be5f2a09724f13867938ae58379309d0fd5df28bbe506e2f91c6264ecce511306226a49e4d5ddc99265e4a9152e3724f5720d8e02a76355fa5cb218b)
(k 7 12 0x2bd2e7d47d83ec483ddc7983f2223193f0e5d06cd96133072ea13b13c5fb357b2c772a46fda5d795232ccba5f107bb85987fdcadfbaf7fe8ffcf303b21638f65a088f54908a947d864893ccbddecc2858e3de6ae0637286159925f3b07d4e5dd96258bcea40957c84638f2c55254ec9459cecad1babb1e5cb64a2cef3b30174b910a80f1d89fa66fd0174b0d91a9cb9773))))
(br 85
(br 149
(br 65
(k 7 12 0x15aa5c45f614a83521d0165cd43b142a937eed8afd67a9c0d0f41039a9710a3e7a9991d530cf41630410f090505c068e84cca18e214c5c38c823b17dabf58c0d050352ea5719fc87488a785f61421e823ffc820fb03695c73c27ec0d248d682afd01f6e0d7ffa7fcb731c340561aafd27ec752452abf40f71325720f174119998b)
(br 77
(k 6 9 0x3ce4d56993cc24d5fa23524e13217c8c8a932db01f3232231640bc4271d1524e64c583ed2471807df1d4a3eac1a9381ff13fe0fb8be93b0140bcca18826d65bcc03ec44d2bfa92773)
(br 53
(k 7 9 0x9ff18e1f9e9558e88b2d938b6a655a18780aede950c998b3706fb3a5c62ca2116aeefe9412a4a92721817d8884ee3160fb10c3a5c56c8f598b13c4127a9d4bbe4eca900fb113493932db265c652078dd050c38978dc2e02fb38b5878df1ccb278b45)
(k 6 8 0x3be4418b028370ff8828b07d9384107d8f337e81e82e64f9037e9d942821e07fc118b711521ff03b17cd483ec9c2407fe2c04ed9f43b290503b090b60fb69a91482d8a83ec1ff8b27cb))))
(k 7 13 0x3a5767d0444ae9b1038c59024fd32e7602243050e72e4e539606927af134798ef3013b979d4b882f7d050ede64eae012867d01384dca19f43ba937eed8376e50c3ba937edd837529a8099d9adb81e09b7c6fb15710f26fd04b520974c262bb64e3e81ba7918115b1bec9c564e2c04cf39307fe2dc41ba1828a50903ff16a92729cb45))
(br 88
(k 6 8 0x74dd80c7f03ec35e93b1d317423a9ec5b57cd8e79619c9fe498cfb7063a4899b65c1dd81e1ff3b29)
(k 7 11 0x1664f941d88e9c72981064c8c187363ed6705347d241b5868bb2ed884f6717eec338f8cfb2ba73b32849e287a57cb10ecc9dc480fb5d89224f18ff4a15f16682509d966375d118b19c77b339459bbb1a646b284bfe03e95e6220fb4119c06cb4904cc186d8a85cc078297c0d993b43))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch164 : ClosedState 0 238 (0x200000100c080000000000000000000000000, 0x820f2410400000000000000000000000000) :=
(br 131
(br 97
(br 144
(br 147
(k 5 7 0x71a356a01ed6719af28b80ff0734603f4541fca12077c6ad0967)
(br 167
(k 6 9 0xfe8480b0784a58a509b506a628d2943e00eb848b81dc2b5872dcc2d493e1a11fe3b9a82694099fcd0bd3eaff0705e2e179b63e9f0913)
(k 7 12 0x32614dd5387807e82cff61383fc69404cd4243247fb3b04f3cd6167c4f86aa44f803791f9fccbe404d48bc026a4d67c13519e413551fed27c5e5904fe2324d67ea448ee81fd031f07e8e5a333807ef29ca77ba1f72006762f04e7f3c85179083e2e1547e5f207c07a5e51474a1fd27c3f920fd324852f05df5090362caa3e00f2401c08244e7fb4dd64835c903bf50927e50f15)))
(br 134
(k 7 10 0x3e9a83c1df306afa2b850233b84a1a2cd90700d5b57c088c850690b5e03f650b1a1fa707c72abf48b036b3501b90fe151594eaf018514a2e2c91a18b21502a0e030f350360203b994e9f150d05)
(br 99
(k 6 10 0x1f5f0a431703cd4539a8695e799a802616bc5c0f354b0b07395436e56c03c2d780901a441f4e0276e94d40473abc0490abc5e14032945d0c15055a6550f3505)
(br 94
(br 116
(k 5 7 0x49f52424c047c0cdd3245405ca77406020a8732e724d74c272f070f)
(br 158
(k 5 9 0x2e3500f3f8a3744792f307f23152f910ec3e9203e829fc92a81825d18ce47922f0f)
(k 7 13 0x123e615aa93e376447df4a9248c915030150935374ffe57918780180aa9c9381079326120717054ce1135046b71603e23161dfba0fd35848eecf8fe910fa90447cd459548c907e878b81d4f9a8123e1a960451c1134c1f2ff99cd4246e87d7938359301f5ecfd02f6b9119c3c24af07e4407e87c3c5c3ec6a480f3508e1ff498f8931f8b0c9a95b1a835471fe70301b9)))
(k 7 12 0x7c259a869ecad864e9a59a83f4011fb906787c9a8b9a51f0b0abde06ee8280a0169c3c03c2cd40b4a00393262e7251c7c0dfa0887f49c541739a15273567054153b19223350fa7054270587ec2b38456365cb38efb9058ae4972fb4a0280a87f4d4bfe0d7840417fc4e01359304e32454bfe1135779f096c9010bfe117703501b98d1f0903)))))
(br 122
(br 105
(k 6 10 0x528185b0d294d49479928fe12d29a8352506fb917111cc771e70d0711c06e3a957d0c5f011db930134e2c036486abeaff123bac924c3dfc094903d5e43c785)
(br 93
(br 154
(k 7 11 0x4ea58b324a4648b8e1c9270879a0a5ef76bc0b9685be493e982eee94821d38ba53507e9ba0d23e4dd01e384208fba432157e986b274a17c2409671c40c4a4e760e29527054e3dda5b957)
(k 7 10 0x139bf49401fb37e8be2a3827770d45cb40e7740c17af00c5a01949a82fb1297f142fe295fc69427000d2cc8bef24716482da722c0f1c090df615a2dc41f64e00f9c4580c84dfa31dc48b04909585a2693a55f3b))
(br 85
(k 7 9 0x19385c8d2504a4e24d5ebfe34a0032707daa9920694c878e0272a2f912b9b6e4ebe761e392c75f093c779c594cf327251d046170426ad3a58b2dd0c0d45f3427848aa5204c5818463525270f)
(k 7 10 0x23e40fb08d2607d879ba3aa5006d2a60182dd2818481e2e578d2a537d929381fe80a87dc84c3ec3b0b60fb3493a960436d178e170f9100647ce38064e16c823a2e6488dbe4b0a444088487937e9040f6e964e1407f84e2f908e82145d7c741d3fdc981785528723a0ce03b9270f5b8d))))
(br 132
(br 81
(br 70
(k 7 11 0x6e0d03a140d0841c00c922ab60a82ab60266c4203b94785062098f12e140d258b130358bb91b814ad81f03478501a4a0956c3f0b163fd07c07d6f6c0ffa3c284212c7c1f60e56c13b9e38b090d4258b3105206af2d4841e44371a87c1f015290544a7fb57f84b1fd5b8593)
(k 7 11 0x17df18381f0db5085dd47d8620fb10a07d9fe408436159fbc608c6b0a1206daa3e40247c340adc91b3fb374dd15918507cffa4290b3242a7a3e5242d69d3e1d0d4281a6e428221a3f8e3256d6a1b8341c0d0e8be2c324dc5eb62bcdc5e26324d6b7270a7989375ad95e230a1b91e261bec8ba7910d1f17))
(br 116
(k 5 8 0x1671e3c37b5310798d9dc345c1a7751e1a857f27c0d37c707)
(br 123
(k 5 5 0x57c281bc5819880d910886a1ac294a2fb1507)
(k 7 11 0x687faf8500e2c1f23e2e1c0dc9b063f8bc2a2e345a928175b27cd4341c1b9640d43fb06a58b030499294c5c38238b20c9a648bc2c686e6b15e6e4a0d07473752214b768caa1280c00d1591258b8709a17858d02f5e5282667ea345f142f1bab83a38859f0dc1c42d290affc61fc1c8517d81fb6d10b1a3103928b9163106eae350703934f))))
(br 147
(br 114
(k 7 10 0xb509c1a135e11c7fa9311c470be4542272ae57c262c04c2927173e0b605c9c28b91c3cdc4bf2a9b0462f27171a03c4ebe139ffccb50d02435172644e3ccd40d8f719502b72274ccd805f7cbae7917938b31)
(k 7 10 0xc911a2eaada2345e3c728a87f852abcdb4789e206813ae73cb46188931a38e8c71c5e4f28aaf826de555ec6bf8b8c795f0022eabca1fba0689e4d81f0213a6de624c2e984a6805794257e344f148441fe93681090d0167))
(br 92
(br 93
(k 7 11 0x2f8bf8e0f0be014276cdfa4107fa2b3ba3868be0d43c5c9c1709efec7cd17e943b8283bc75f0d0bfcc0ec257c9cb417d802b58ba9403f74c9c3c138483752bbe5dc0ca434c9c3c48afa3cfe2d554be25c787b596a03cd43757552f815051fd2c15478f0db9)
(br 85
(k 6 11 0x2e09c242703db37e8ed3509d5cff613c582e2f95de67ff0244e1727d9e604c1f6030060a270937eed817deedd9320b93c5dc82fb00a270901e0a2717cd09cc75f132d02fb170121ff0329)
(k 7 10 0x5c1f6458ff53c04d7c9c1a8ba38481507d7c245f12c0fb17c245f342f84899680f1700f5b17c7c5c1f611c8b214f1fe8e322d3c0bc29bf52c33c281f135f27044374d01eb6350f8ba384dc81f33f45ca45112c2400c7fa6e2f8b42715094d0226e0e127ed08e3e3fd11858b9f)))
(br 87
(br 162
(br 88
(k 7 10 0x374bc75839bb686a3c813caae648bb35ba1e01eae0f903fa761b87ec010c40e6e1becb62e1260e2f90084e481837d86adc37dd188c070fd928e204b9da66fb10e0987eb6c7c830624a9fb01ddcd45681dc4221d86f926fb935f)
(br 70
(k 7 10 0x418ac0b0444aae6e21494355fad06f1e1bec262b4f86fb3c9b4c57c345f001033542908790c40cd42fc68047c5f2409e17c9bada3aed1a0480371049aa148437d8446e1c4dc6a2f911e6e05c5f26ba617e54362f2b7707)
(k 7 10 0x169906e4fe994cd57c129b8bd5a178bec0de4dce2f92460e25e074fc189f1fe80212920dc7c1f8e24cb65e1f03e12324bcc91f938716c1c5e1403fac93b5f3f8760f17c444a922781bb98f0fe381f012ec37e707170d)))
(br 167
(k 7 12 0x1e9e5289d7c1226fd6b97ec51875ff50445b0fc68f25f02c35270d57fd43cabbfe41ddc139792a03cbe940f2703c0fd83cdfb5f94f03677e8ec1cac252a8429e020ec1f1dcad28251f0940e764e0781f0fd04cf1f53bc75f090161312afa491a0d0c51a2fb03869831cd87c879a879b92a85ebf1e468fc3f48708f1a020ef1a3ebe0fb09e278ff404010d57cc4e507e717)
(k 7 9 0x3c13c99d803ce0464c17d8081f8c05f64b262984634bb0777017d839591a5d1101e251f0969404241f0bec1f13cbc0fdc885fc64a17b6811d321cd46ee48f878b8798d126f26209de409e4de4c43fe0b827ec249c2e3ea50103)))
(br 157
(k 6 9 0xb805ddc1fe9eba0ba154a2a9b855b507fa9b14fbb221e2151c9fb2149fbe7031f010036a6200e9c5b3700403470bf383fd294240fbb00a0ff5d7707)
(br 93
(k 7 12 0x4f37d9bf7ca2e21fe35e1ffca2ed25a15fab537d856e376159c4b68e1933e12691c5fc37de3906713241e0481ad8d49f6c052d87f2d87f9e2e39b0b47117d5fa99bbe51044107d81bb82d5f11e760287bfb1c2d1deec7747a521)
(k 7 10 0x554f1c42527092142f86a830309279f2ec172d05c3fd4f05c4e1f16d1c21279da25089fef6c242704fce42ed9fec04ab87fa5931e151c09f6c24c7ed410301124061aadc12ddb885d2501b531)))))))))
(br 135
(br 101
(br 147
(k 7 12 0x2c01ff42160d402766602e86a57c02e6ec43c02f3a9ff079ea9fee75340109f9c3ccff60fb4d5b10a3b0126edd49ce09c1217cf03fdf28bf3a7fc1a6944f3a02fba513b7e4276ca53dc0fb048a99d4b274d1119b680d8ecf742b6738029ff338f)
(k 7 10 0x1f690301250b998032977045521a67f24eed99802548a93fd9a4ce7408aa405d287cccff60160103e170a7fb334ff8bf38987d370f9427ddb0370f0ae1e23422147df414adfd9d0fa9414d))
(br 113
(br 147
(k 7 10 0xb55d8b9e734936740b0a54ffb6c98848e4e9623fd4d4f0ece34f2d79472cead53fe13c343d816fe26491724910a9676df9e338c7f3fda7ceed90a270764e8507d885a12489f4c0b04e3c519aa1447593ba54d09)
(k 7 11 0x13c2e09b52689d5d0b9388684da86e0e21a136a06e26429d885a5214dd3c2534ff7b600d219bf426d40ed441f69b7635d3ff850b9522300fb52848de140545f21d87fc248537434d07fa21818a18505c171f36e950c26d51c09e1fe09cef6c2417365de8ef20134a6ca3edb9c4c13ff726a0424785798186a134e0ff4db09a5b533))
(br 89
(br 149
(k 6 8 0x27fdda09e4c408249fb42a694ffd934ffa082709e5f726027fc9f194bbbc86e491f4db410db0fe81fe12534a33b5)
(br 173
(br 147
(k 7 12 0x9c49b7e6959e11e121aa98911ef6a906d93d787cf399e17ea79c13e784813e7cfe4692eca521b7e805b6a3cbf9e0db9e232fb3ad52cfd17e71fea7fc3693fe3e82e96420b22e9ffcf1fe8924187fb12a509f3c09d1f21a226549b09a4c188f2489d2abf4247988aa4f3529524eda8f934d)
(k 7 13 0x16a09c7d1f4d13007fc4cbe421aa6249a9ff0ff6207791624335ea6256a7fb07f1558868270920ec406dca180d09a98937edd90fd0254340d37eb6c4eb84c2c6253fe52934b121aa6275eec2436a69e42604eda9ff3ca26ee4c139b8fa3fda8239c4c028faff062bd2da94a58962121a0275f090da98929))
(br 143
(k 6 8 0x7103804d0f1a7da8765a83dd80f38dc89c390b1ea092489a7a089b779c627123b85f60bb529)
(br 161
(k 7 14 0xbe3a17c77b450eda24665c84cb97f016ffea3f98a55ebdccd8e83a9e778bfd0687f0febfdf72852dbf23a2857fb6bb621684768fe3aafd0d4d3fd848bbb5072241989d0a883daf8e81dbbe70a90989ef009cf131ecd70bb51b47b5f1ddb29)
(k 7 13 0x9a6944814074e3721f1e0660da086626977205b1049b7f5356a821137283763d81fe131d198584a86bf86c448693fe2a1ff5c9ff0e8580282c75341fe6e9ae1692005b6abf4753458a3ce5720e90c6617b6267fb0fa0a778ffaeb509d8912d7098742ca4bb00b620b4102e2544588d87729b507)))))
(br 97
(k 5 7 0x4712ed41c1d0966b6a1207c5c5f2123847529ab9ce763b503)
(br 93
(k 7 11 0x2d6ec24d48d9d737e8b577f9b3c73ff470ef9770720dd0c6ddd1c0dd1dded40c04806d477035126fdbb2a48601f52b1797710af264f58f21e4210a245adceb83bd7498284e78c87ac4cdfa2e75c262e59fa06e540de67fe8e0486e2650da9132626c9bb5d7772957)
(k 7 10 0x891d092d40c472264c03ec9229130ad07ca4275c139483e12268e125430a37b5db5735c9223a244d5a1fec3fded82fb474f0220ea3849d8490256a223a3ea4eef9452a4c7913f6a08fa7947034d))))))
(br 132
(br 123
(br 149
(br 89
(k 7 11 0x9f61b85175080fde49b40dd08ab11a58509f15490da7fb0dfbc4c0d868930aa17937eed83bbff78c2a0b86d11037729b368abbd98a91100e178527ea4543fa05e4c21db285da1bc3f5dde5044f13c44429790a3e2a14a7207f5ef6c370347fbc4c14a13362a1785b15e33b65f2036603ea5771fe895771083e07e46947fa07c5e4f8c375294a430fd798b)
(k 6 11 0x69847230a0a90fecf9620fb110346a2a0e01704d7342b70a0fc58088662214149fd06e0bd6294d400ad8d6141fa0f2605e2c04c59882fb0721))
(k 7 10 0x209e81d3d2f0620749b129405ba5a9110903c2b680e86a481d17813530adbca01717c8881a8be614541c0522f230a2841bc88bc28087a295b4a41ebc1712527ca50855a4cd8a3a56d110903f6011b454a78b079db3))
(br 113
(br 165
(k 7 10 0xbc03e700cae89e31c691253243345f3818a89858f1928e811ce8239d1108e2c1d459b92845f7e48c98b7703791ba12e78747ff11224dd24c9a22018947fa26508ef183686dc807e603e0fd03c9794b05c07ecefe31166e2a26123922ef206089150d8b17d804f8c44933bc4c541fe8373267dde4de62c7f24854027163fd57e3892547)
(k 7 12 0xe81a45a3ec372307c03259d1303b66d205f71655a867444892cca51a07fa212745cffa1c6533a3300d1752c88ce2ddc8b4d03793b4066e8a406ce818ff407c0c349a136a08f2b89f1849221285db4a404c5c683e3305411c994a3fd798b0347))
(br 143
(br 81
(br 151
(k 6 9 0xf1e428bec4d1880f36136164c1f62388e6fd224ff6cfd00e210d00e2742854903e8e38e1442c9ae62c8e263c9bfa9a060ff29521b5)
(br 142
(k 6 8 0x17d8475b372244d44cd85aad9b817dce86caafec1100e1427bc8bee4c2f01c631e1c612071518a4936f10313)
(k 7 11 0xa5770a8e0df64a1a374951f60421b1210a3a780be46d42fbdd225aa37253fe8038a884899d0d224f2489cc280f9fe6144744a7a3e412e49ff5246e8bc923763fb9a07f966eeaebfc28155bc91ba1b5e40c3fe2f1bb226d7f16a45dbfc0c11f4e062a1b2a00f9150364a4dcd294a4ec48b54ed3a7c1290a762434894fc294a0d2d4df621454447c071281ff470b139151137c7)))
(br 116
(k 6 7 0x372184b1209a6f0b1a224dd6a6223c340d3708837a14288921225dc345403f7428537b507)
(br 151
(k 6 8 0x3374d08f1601a6c68138b0421a0b51cdc5477238881a239b886d41c211356aafd02fbe31162679039331)
(k 7 13 0x8f1e614148180337e8068229ef156221224fda4cffa06f316098bd5a6ef282252ff3a0887fd798d02f130becee220feee1b6a0e2147c0683f4b52d07470139d1fe84ee7b8c4c4407faee07faee5a3b5de2e75e4db05f6e305f62bae2773c4d44f19221fec72062a260a19f030ffb3b16f32606fae2235c5a6e2a214bc851f8d474f))))
(k 6 9 0x273a0ec6837074687a9a1d3ff8889a0745eb3118d63142259d1436628674bffc60cf9d138f0273a8d1b5c7664ad2286746d251105))))
(br 134
(br 141
(k 6 11 0x518e831c660a034cd7e74b4798298c773c068e8625f02999289fe98d5e21ce968be63b1070231b5304697f5ee8ce316926c58c599cc278e0a026760ac3fa5b4607e413c57b5fa1)
(br 113
(k 7 13 0x2b1608d4e842d424340980d1f17c86e0c51aff06cfb1508d4e2c03e6bb50915542061a0e9e62d2c0d8555a074978c248b02e2a131a0544c0db5126528ff62de40d1ee407497940ea24341d330742a798b3102b16099982a299787a47431a08b79b915036303ec779826848995607ee44c0e1429dcd0c58855301f13b935335f)
(br 142
(k 7 12 0xf638c7050f2b5299c817b59ce288d7971bf847392bb93d0e4057f6382b0117fe0fda258c9f0362417345af18e2e307018075fe8ac9f01e018b5fe81e57b65fb1c60f1205f8bde05f61afe13feb25613722a0acec6e08cee2c26de4ec03135b1166ee26281e1507e82b2a0a93616cabf9d87a7ff305a7a01cb4532f3b08ef22d0339b91b)
(k 7 10 0x1286fb21006621b9b41d8c1d80c47449098e47cbb838284202838791b03b905624809c862009e40c7907b901c0755630074a15c298e3901084e31c9e40c0ddc6941ee43c818213b8694f0a0ec62b1616a4211c3ddc1c06838a8c7030770d072d05134212940e7401c9814c4637998e630d0d60351c5f2b7951ac1b5b39a507b943))))
(br 136
(br 143
(br 142
(k 7 11 0xf38e1c7e29e27bcee81327f882f23cd1b1e44d85a42937118823431c436762402f346c29ce87183e2c2dc978160d138943cc9c2cf9e8723d0f3733e1e48c79a71e24a3887f22d392f1b03)
(k 7 11 0x62601bc8263e04baf225e01c96240181ed4038502603279d00c7f3d214064fb6d5813cfc280d4703da896279d91b9432441f07ed56612c4e385c8fa7c4d124e521bbc78e3d315921c6797f4f318ba03ba4a0723d03b91fcc7ba5e428f2061fd8e9e63259fa9))
(br 113
(br 149
(k 7 9 0x2a4453e5f0d81bb30112f0d899fed6c19da952d222ea417299f351e4791c4b40ff691723601352269e5e0bf1629130a5e67e748b0693fe91ce377793311c798b2d40687fd1d0cb4791de2c2e1544c337947291f)
(br 114
(k 6 10 0xc72f8e84289c76bc8513e282fe38e83a96279d6d0a96d270fd80a6e6748e0bb898f6448a853cc70a5e5a811392711baa6db905d8ca15fb3)
(k 7 11 0x2d176926a242616376a4bc2d14da8096781f3307c9c444ca9dd0b4b329548b81d0905ca6d4736e8660eee8160773c960927131124c33310e626522f3ada13e72262d3c41f0bb533e261605fc472948b42d562e7842d9da1b35f)))
(k 6 9 0x4e239e3b3b56027233a252f09a8d8501f2a9689ce8580b110380a174442e74a128674f403fe857c028e84e86eed08be633325b3)))
(br 123
(br 149
(k 6 9 0x1dc118840435071070a04bb42e473a2a0a5db9d0a5919d2302e0bc1916933b0b72864293e274bd3e7fb079db45ce9ddc83b790833ada0ec8ee726a45b028a99f22c3c431b9da1)
(k 7 12 0x2696a41fb1521d85036923da10b03b0a5e12804e8fde7b520e2a41c849ff9521d3fd94404c24443507426a4941386d9bf2eff271bf6eea4158b079d3b09b2945838862a4a40be14478c04930242e520f5e01e2c07f6d5111251d0438509a19db3))
(k 7 10 0xbe149f2cc245797c68859f214bf345c11e38d4369c8b90b2385251730a5ce48183d23024e28591913730a0183bb93dafa1d0850c4a7c8c3d248932a0524a47c621cf83949002124a778e2948ca103a48a1231cc28793b4f81dc82544c857903b92f57)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch234 : ClosedState 0 238 (0x100c080000000000000000000000000, 0x20820f2410400000000000000000000000000) :=
(br 136
(br 141
(br 147
(br 116
(k 7 10 0x4e006eb2707da080183ed065c1392cf825b300e5c8b8d3301fcac905a299b3967c15a18d21a368883fc2f06dab07f819fff3c09c782d136d037c20981ff9e04c9f2cfb03d518e0625c0c4b8187e5a4032b559d)
(br 151
(k 3 4 0x4dc63d8f)
(br 165
(k 6 9 0x7f2505b419d0f0cc3aa856e74f47500f8747de7878b0c261d5fe2042f85a30a68d2711f6661e1d44c85388dd0ad847df8a6c4ec28e5132ff87e49d2b5503)
(k 7 12 0x1130e67b8674bb0948b0387029b33fd9066b3a22284831a1fe0e754c4e8f41eae2995aaff1b4ad57729ffc3313e9dad03fcffe19abfc1f243a3ec0c04ce6743a95ce4089cce9e88fb2b87870ceb4826225301e5ff349c44ff085638b4e7ce83e451c3a3ec0d6c00983e4dfb3ad22b035527))))
(br 142
(br 149
(k 6 11 0x36c625e7d0e0ff04ec591c1f60ff4ba7c159ce5d3edfd4d03c04937c419a1dd43d1f600ae6d60918e1c1ff6618c38ceb48d90e16e34cc4f458d2e3339d0f0b70a9d9f13)
(k 7 12 0x2e8ffc273a07fe3d09ce8790e27624b57c18c8e34638701439c4af87797632d8f15f3e4481ff3a51b540283fcf407f49cc605e325014c71e4e81ff9683ff7505a521d78c13bff6747ffe223d3ae60ff9721c0d9d8909c1b3ebe0280a8fb26c0fee383fc2e9c6d202b8ce899e2c30153afe9e218c387130f60a4b9587f411815c5fc3de14ac85050b750fb3))
(br 132
(k 6 9 0x8704ccc1f19d2c033f8b296160affb36d04c0c1674057c31b03ab00e443380c03d5590073f56338d46d111f0b8516647c300d9c00e7d5d8c013697503c701b3e1f6d0525)
(br 157
(br 155
(k 6 11 0x154a3e325f209019938fa7c478c25ddc12664a02f115b270293c5d0b9d6d01c050d2dca602f180b2a4f916e164e8299825e32a89d3fe8e2eeb64e1e03fa5a7b0784a13555f)
(k 7 9 0x4ea1c870c67f926f3c349d435721c9f21ab82f8d4395d1c8789d717c3387894bc43c28759f44ce89d43c4a7c344fdafc08bba767e2d5c7fe058bc1799f789d0b8721c12058be74b4914a93a0bf9f3a864f90319d0695ff9e5b275713))
(br 167
(br 97
(k 6 9 0x11e0ea4fd05318191e5981b48bf1ff812bb8ffece5c278ffc26058255f8f0b6c6438981df8b60d7840c5f110144e4b663e0891e47ee966063e2773d4c05252f)
(k 7 10 0x31d981a3c1f603e0fb5f01f60600607fa383ee141f098713c710fa68be07f8980b3697c4403d6a7d9ce8be2080a3bb1b9c79130a3f82c1f19f6e0682e0c7fe06e3af8771106c131fcf05006aa0fad8136d1e226063103ebe9e17c4d12dfbcf279d43))
(k 6 10 0x6c646a1c4c0952c252797077036300c9c03051f075776306b0a9d2798d2c550456c9c2de18ac9d11050fb3))))))
(br 131
(br 149
(br 97
(br 157
(k 6 10 0x55b53878b91726a42adf3d5813ca3a00871c195fe9fb173c36667090ef16e7171f172ce03c0b8366b384831e71797)
(br 163
(k 5 6 0x6abf3e06b0b3e02e147df4310330a099f38ccdab1fb9)
(br 181
(k 7 11 0x17eac5fc907b1c05cdfae74619c5c12364f83e0f47f916170365fc407a3fc05cf83c845f08c2fc49fe1a81a1f07a3fc0470b3f724211837c65fb9a1092e0e0853593214bcf849cf87f4b31d09e509c057d0d9e3970267ee4271d310da0bb90d6a4058ca3fc4598b811b333848f9023684cf873a31d83)
(k 7 10 0xb907f40266c6c6423c6f1cf123c6e8d040b03fb8e0f82ee7470606c73b90e8c82ef262136367d27c731fb91913f0a4b8bbc8ce4d99c7c1b2ac170a07f4267d073403e9c3f3607a5cc40d48614cf20bbc010177c3fa133fca0f874b30e81fe50ddcc788b044047c00f28ec281e0648474b315fa432f6a8fb))))
(br 105
(k 6 9 0x94d4351ba6a4b528b0f82ff88fb9690943214428097c2387f41ffba10c24df62fc7e389fd6ea140901232620c7941fe1ccc445c985ff09e5ad1d27)
(k 7 11 0x1168516c571d2715a47dc59095a0cd4b98a61c4461415f2a97147cc581d5b1c44403ef643f162e1a6a43a4e02008e28fb117862e009c71c3ea3b488e8b148789e2111e1b8e171cc024f2e0e388c79709f7227cb1c751f611645d480d912d948dd39a42904f2613c0a3ecc71ff42e07d9a66c74046d84e5b1acbd48712709c6c27251d7331)))
(br 157
(br 114
(k 6 7 0x29ae9cc0ce383e2e0200b4e1e2f0e7061713cb8390a1c6540e8ce382206808bc581564e2c7c55972787)
(k 7 11 0x968724dca662f48839dc9765c1c45c7383979110e1c18cb80d976d0623a2f1933b509d0a0b7160208b98b839e98032a4f91380a2581536ba010974f07eb98b838851304ee2b5dd0961a430aaf20269eb603162f0e3380a0e112e8ce2bf9ccfaf9e5525caacfb507c49f391c641f1579cabef0506a855d0b17330f))
(br 153
(br 97
(k 6 9 0x2aa7c1c9f1301e6a0787d545d7c9f06a079fcd03cbc0f20954dd13e43b9a83cff2c288fb2f84207058f0040f17838211b3101bb92a9a8aa5f0280fb72a60d2d0c010d97b5)
(k 7 9 0x3c0fb0692e962e04f9770509c07aaaf8b8057f01eaa1b1ffda8389f8525c0d07b5b90278197189c64b83ec40cbda8ffc25c64967c1712fd55a18cbc68e82709f9c640f5b123c6128d8c907e9baae1e0e17c94070049f2c7859fa9))
(k 7 11 0x1f400afd48420ffc04740ae1a5ca1d4874247d18eaf523a8ec282144d7cc757a90be122a8c8e92cf807cb57ecc0f998b4fa2611fba8fb04f91ffb3f46d07827d309e5467ba3247a54fe129381e0ce6fd27c8355f33dd1ff848e8be0782f2a0fab90cb4fa338c7d303e0407d95fe3ff12f6a8fb251d4f2d53e478fa5c139eaafd09dc611338492809dd8f0db06e3278049771b51d4187))))
(br 143
(br 113
(br 157
(br 114
(k 7 9 0x27cce893778b17efc89274350a17e74758b57f9fe46d27c3aea2d2757f3ff09fa92ec4674758b57fe7850a3c2926718ff422018b0049f3ab61c74f3a13cbd3f0a053a3b3f4653b163e13f7427be86b52a1e3895d)
(k 7 14 0xf845e793a843c0ec58337e38c740da7310371074076e4b6024f91d7454c883d426b13e0249c588b3f78c4722dbf2008024988c5b3f464192ea2408c9c5bb93e4f8081c29220f04c19708e8184fad9743e84730bb16bf9e04eda5f1f2dc5fbb2a41bbb3e233a5f8827d0be6ffceabfcff23e81adff00eaee417c287ca1895d0d44f9dcfb5))
(br 149
(k 7 10 0x3c879a6135f8f83e0f1d40fdab7fc63abb94318e3efa10ae38e5ab188622c641f631d38784f913d8c13272f116c73f520361e2f1905e9e788656a70f181b8636274213ee4190f186189c9686fb468ce3831e5502423c71cc4b49e8fb05aea13dc42773b3cc7c431116aff39cc78c6d47d8aff79c3131d)
(k 7 13 0xffc178f21f535a8d284c40277fe91ddc01b50263ab53b84b133bc64f908f1d131422747d8275b5c93e42389aef187d1fad092240f9d479883a0eabf4a70747c2635040f8744418ea6461463b0ea5426d05e89a991b51533a0486875118b03a22a90462f3c1d04e2d9fa216856cc731cc752a15d25013a689218638b22e7ea4751d5f4f)))
(br 149
(br 105
(k 7 9 0x1345c907b427db1901e4e27d08311bec671c74310df69a086153b161e7c4e53933c9b363a2609dbb3abf09ddc260066c321720f9b76ece8e9480708c8248bea8453164a4580493bf8563)
(br 89
(k 7 12 0x3652ca1011b3524e1439e321302752a101127a904e84b5165e09c3ccfc718eeaab044e3437263819a1b947d82731ad071216fe8c44c741f62e4745b5c8b51b57f93e4458d8771c0de79e426056ea708dad84f93158568fb26c6227723b434e10caff27c80271c700bfe3fdcf1d11271f)
(k 7 13 0x31da942674d879b27303742025e16a0273db2d48416bb6e25b0103fe8096908a1410b5cf4c09d089a5a0fb0f11f62d6a5160250b9978ad04938e24118ebe5a8a18be703edc51f642044ffa09f9d048b08bc7e72147d80836e63a620c55a3a3ea2c1d4121074a104e3a2218c5ea83a0e8881d718bb918c0f04c76856c040748fb11a1738d)))
(br 153
(k 7 12 0x23c019a9dd67e948089ad793e614a900512524a548741d03247d96877b53ca1365222e52c4f3686078811d07d83b3f524f907f13a08889fa90eee87a9fa1310ce863767ea40ccd8ae84448ffca1192a4749f60be4a671ff83742cff299d36482639283a1e88d0c68778913e7959cead50c37d84416869126fdd30bd1e08879596638c4cdd081e2fcf93ef2b331c1e2fb5a907)
(br 157
(k 7 11 0xb65aae82609c28c76b223d26ca15d00506aed0d38796ab326d74b5012840dd08bfe74bc01166eebb1207c949d2d1421e1f0b02567e8240459c5ce97c681dcd4b943a90938c2eb3f464cf0912c0901af0224e0dd27c9ad4afbbc285ea9075133622c14be2777250091feb0c224e011ba1e5e0081a33c24d4c72bfc457ea4b90b9d9f)
(k 7 10 0x8e4d0be841f7d0042f9d1d3d5c6c30741d47db68e32870cf431d4c8c289d15fe4f93193a1a31c250cc731c2d4af845be9bec5e0ffbca0c86abf9e4598d9fb520c66fb7d2244d8ba95d12b521337684142cfd8be3635b259f)))))
(br 113
(br 149
(k 7 12 0xc6691784306b48bc07ed8c63698799a2fd0d1f6ad11d8c7d04cc470b5910118d0c0bb19988e21b641a66d2360c70a4313a38c607d819636908fdc0bf13310da6821e086271947274cc11c67ba32b53fd97d483301a66d23609eea0b1702ccc7df4a30cc3c4f5c8012708e9e67468fb09e27cca809238c9a69a4e0ff1d)
(br 165
(k 7 13 0x430fa11ff94282275ce31dacb87c31d0879987fd3481e8fb1d01f421607a84fa2f8e87ec43039190fa11b474bc01e4e12be01ab3f43fab9972725034470693435b18170606ee47f9339743b509c196d884b5e76fe81e0f90bc33ba178e42f25035b5011b1fe8031a04e5eb63509850271ff9076b2e199b20fb6e9b21e5e1d9da9)
(k 7 11 0x3f605b180f0fd8e92e4187c3ada0cc7cb956cb928e20913e426388ffe0947d952338d5687d980fdbe817c2b1d4809a90264f99d04e1204e4f9139d2504d13a95f1de52144a0133fd97dc83ff0b05f535a0ef293e4198b8942dd48ce16341d1dc7fe4e87835b90db728205e3372376a13aadb3b9259773)))
(br 149
(br 97
(br 77
(k 6 10 0x6d81e078d82e163202c26fc69033cee63a0360fe809c836325f1b4abb716b22750d0943673a3b9ad3bcf21d004be0b05ee6cca41724cb935b563)
(br 89
(k 5 7 0xd9690b1a54655dc8e8b96feacc279ce8c742f01b734f6a8fb1cf661d29)
(k 7 12 0x6b4014106a4e1707c0169bf19069e71704b6ea61a938d20f9ff42913ff5a01bf14b3ec2a3ef9c06cc1a4046c00ad8126b563a5a874472142c640b2fc8ef20785f723213f9c323bea0e91cbf5a3a8ff67d0645f720f8321e82c642053661d090248c0e819a747b520d9a126a0ffb661d5a8081d192cd8c2aeb6cc20a98c97f416652f54153e71793)))
(br 89
(k 7 10 0x816dab0abb91d0751f65592f521d07f8088ef3a9c55dccb949567d548b5972957f93e4769fecedcf0ff6f24d04f97151957723a2689b521365fe3a0ff1ea3fd8e84187cd9948b83fd81e07fe7807f9fede49b521792ee7b32904407f80ff4d5b1d429abb90823673087468fb0e6221fec64111fed341fe29cf1d27)
(k 6 8 0x25cfa4b94809cc42be897b31344b80d9ba806d8c1f68233520b63988c28b82df28084b1773271d8d)))
(br 153
(k 7 12 0xd45cd69281c0c8583319170b75236a082f3316ea46e1433003660097c295ac953258d0372e072a5d48d9785e19b59105e05eba3ff0b9b13c643c1fe6c2ff8ffc263a04ea4131d14813a907fe131d07fe1326c74a5bfe548339b0ffc263a5fdd90322d8ffc263a05948d803ec75124f94683a07764963ff14cba0b69526487ec4f6480c99eca597813a112e9e2733b3259d)
(br 157
(k 7 12 0x9b5d26e5c2acd41ab697cdf649f1da926e71733b339c07d9d383ff5a8e30f2acfad95ffa6ece5cb50e85d4b80be34ba7ec2effd25c9fbb50bf73cf66673a4b80f03c75d6a403ddc7fe130b1533a5092826ef0f2f0bc27cef183e8fc283f3ada1987d2ebe02e1f330fe82e0bdf92eeeba1b4e4c94f5b0fb38d)
(k 6 9 0x821e5b4b84bd992be88218c9d1ff87eda5ea48510854ad8797c04a90b3eb54ad83eca95c952b64f99d1d03ff0b01fb19738987436446747fd0d2e70ffe742f8517b333))))))))
(br 142
(br 135
(br 113
(br 101
(k 6 9 0x82e24d041e726ad844061403ec9417dad81ddf80fb5d251119a98750bc1f61201e129e374a5b9093b5f27)
(br 141
(k 5 6 0x1f36a6ba0591e0ff0d966133b166d26e90c6923090f85)
(br 165
(k 7 10 0x4a1a12e74a6ba058d317fe743c095f01e965300f4b9743b52740d49a99724e4b5214a8233c2476740e8690ca76aae6e83a58879c9622f252c416360ccddbfc8786ea583ec47690d21f64b11ae8485ecd03426325f04ba7066d24672dd0fed85)
(k 7 10 0x1fba5130e8131b04c7524a916b720e869bad7138509d5cec9d17c1d929384a1b524e9741d9297c5999a4d4abfe5c135984db50264a0f9d1d0a30bec942dcc0f2163c1607d98b30583ce55d241dae80f4b138f1269286d4cb9660fb4a72262163c162da76cc07874e55d245d09d5c06a189ea40ee98cc1d491344db52741a3bea3888e4dd713853b09e3))))
(br 141
(k 7 12 0x920a1a43c2c9a27827fddfd434bb8ffc2e24227d40a42e241ba3cad1f5e5c25fd624336d8a44e74ec4483ddc2241f6565d0ea56c60ef8ca65c1bf6c505959fdd403e6c2cfe9e2f8fe335d42c3ca405bf833692b17ca44e76cc4fd81ffa78ec638f2cd7d747ac78f6052f676be22139989814ba8589e0b5f8169b360cc4cec4f0c323750b274b63313b30f8d)
(br 101
(br 161
(k 7 12 0x4ed7e47fbbb01f68297b9023da1d4b80138dcdd8c89a0161404f8c46744d046773ce40c93f65d0b03a223313095f037d617d84666978f0bc560cb5f3c4eca8dc4edbb34ac5fb3fd6e50423ecbad74d0dd7e4ba68cacc3313090f002460582fb5b3700aba088dd7fa008dc1f70a074273a1755fa2ece84188c2e75ffbee358bec2e898229a0fb5325)
(br 157
(k 6 9 0x113ec5713ecba1754c1dc4674df8c941e49f6137785acd7cdb3b805bb8ffc2ebbbc97e7fdef274235d2d89d112d9bd98165b570f)
(k 7 11 0x3bda325184e3c11bdb0d721e0c81b8c80c780fd82e6cae0bec0e15ba8c878d86302e485f64a2baccb3b7007ded898c8162c5676f7208c0b111c56e74662633f52fb5d251d55277f8164abe06e179387ee740fdba827623c87ffde4e8339d7f09d985b1d4b9ba3707d92eba33190f4f)))
(br 97
(k 6 10 0x1044a16c3ca459886161593cb82e99e3fd4b8cacd2d3c0745f970d09816251ff2721f66533a0be121a1764c93290339eb5099d04fd84a184a2b2739d7e35856318be1ffa94bb50d973b)
(br 93
(k 7 10 0x5d9d0840ffddd6b3b761c674afb65a8eca371926ce5c12ddc0fdda8c8b5193b02ebb8c87ffbaae3601fae0bee256a5ace9d8924dae81252ce57c1d9c87cb82ff1bb8260bd2c3ce4fb3b660dc6c390f03ff39495729)
(k 7 10 0x7786c26a266d2c9b250745bed8749f207f68491d01fb0f2b93e42f0ff61ffe6f68d9b605c1f63a3bacc1ffed9363a4f91fd5257ed254f032a9b101a4aa9225766c337bc0efa9da595cb80e8592912dd5729))))))
(br 123
(br 134
(br 149
(k 7 10 0x10c0d36fa43486a946e7427d241c9f01b0ddb499d7712e46530420e8998a750cac1241f629c34841c14a6fb0d21310081b230681b4909cd84b0d2100d0947d84ece762c9f27ddc06ef81e560681b3606cf8dcec291611c06142f1588d4c0c4741b06ee41e24bd53f682b60aedd4a5283ed3b1697378d)
(k 7 11 0x777b325d662bc09835fc565a62588ad660686ebb372f3a14abb3608cddec03ff5d1937978d730c7b16ea480ff7301a4139cb9124286815b7ec1fe31139d2d1172e0683c2d139db32750a11a98f69b2762c5d97378d51))
(br 128
(br 149
(br 89
(k 7 12 0x1394ee4195981b954f0f25d9e0922c847fd25cc4557d0ac83a9c70d1360fe83fd10a7de4dfa027dbff48ddca9db411eca23a92548a92729dc93e779df8e3c9ffd3c3c971a4129e769178e420e9ff437d46d8e80d97ec59521fef6c3a2cc8c5991cbf62c7f27d13)
(k 6 8 0x14cc40d07021070d12e0a0143d6c9c24028394c9f4b93b88978b14a1f1a01eb616cc41f71a92038a71a021dc3c71279f37))
(k 5 8 0x276cc13d980f9d31c6a78254af050f07b30de34a402c7fe1d9b124b39d5f51))
(br 132
(k 6 10 0xdc5213b3e8db34901b23e677344f848550d9d4311a09ceac89d130fd8690db267434dc2dcfa34ab167b406d1f2db1527eac4c1d036b6db9f0d9d8503)
(k 7 9 0x5980f03e7ecc272ce1634a49d2cc3c2725512e44edcb269c9d232349d1330c3c8d26c11adcfcedcc28238501f6e24fbb80a6300a7e5cb91443c1d15422a92d139d271250a4f8be4fc2bb676e445822232d9d134303))))
(br 141
(br 134
(k 7 12 0x11a140dc2a991a61c58268b431661adcc6b0fdacbf987161a2c83f207bf9ae1409ba86e7591b343dba560a2ccb3e90d21fd404ce4ea1c87e4cff6b8501fe1b86fea271a14f740ec6faab22260cd6a746752b5f03f20cecc06560365ce3b322d0b0efe44acc06112ee7b0f3601feba0ddfc3c3dbbfc7b7f138d63)
(br 128
(br 104
(k 6 8 0x2a813930bfa45cab8a788b23649f411d594cac2c0301fab63de2892eac64592a220526e2b9d0d5f)
(k 7 10 0x890ec742625cbfe2729805cd388683b2cddfaba4b9673a1a1327624dcf43883fc2081ff163a0ea349f629954372b0d13e8d3722dc4536a8dce2069c71cfb3a26061add4e2532cc2a912572e761db884bb55d4057bb39d0d0530be5ed464e11b3a3f90b5c60c3ab9d7f1a471d65edc3b0f675b39d0d375f))
(k 6 11 0xc09818fe7ff1100c8593c300d8c1d1e8943db304c0c143c43a222fb00c92018ba7ff1104d8ff4227a03591073a4bc66e01abc5d0511306699d850b)))
(br 134
(br 149
(k 7 13 0xe9d81b1306c3c1b0a8c3150d898360da3827161e02724a8312d3904e2c1a43a388b313c81b1339011906c7a0266fd20808428747150f4e320a6c74ec15004367d137903a9208fa60f098e8f4b409fa7633fcf5acffe35855f4e6e41ee38e90d07986262a1b834359e9c83c4bfcac56e41403f0c2bb91563)
(k 7 10 0x29800c2f1848a71a0754cc4094681d0131988075fd81231bf18c12439887177079b9f490042ff8078c179b8bfe0131054f20e2178c8b0698c380779d7e022fb06e5e17dc590a53478d3b01c47d8081e0a27d741ec64f80e0a860298c050174c639b070d73))
(br 132
(br 149
(k 7 11 0x641bed0c52928f295593704a7500e8d011e67c54dedc9f6055570a2dc54055937b905fd0bed0c00ce9262d80cfc284aade6c54f1250949d592757fe27565bfe726e260bec0101c969c3100a74dc5c80674623a008a7c3038dd0ac6059f0d)
(k 7 11 0x430623a8917d9120fd81d17d9c93a03c2cfa482fb5b86eba224945c85cf19c8e888bee1c1cc284591ae8c933ec5402113721c34967d3c0bed0b4a8900acdeec29781b124558c009293692720f5fc3f66e17eba6f1a0df6c52505e2222404345f70e4e91600c2889019d259f29))
(br 128
(br 149
(k 7 12 0x14e0376f52e2370dc044e41f6e24e0981917d8134fdb8c98862c1d24cded410a39dcf210926d41c27046022fb09a8201458c65f81f69204c1f6762980ad9bc682dd6c2424edc45c49e7c1313f64f0dcc46413037e2b91d3b13e412e47525e407919c40f270b7151e43c9f67ff06c3a8bc7399d)
(k 6 10 0x1e3b17512c613c4c1e9d18c530636e759180892c6761183917f89853750891edc475d4f17dc68521c6dc46119d04f8b04c44f423ec2bc60b56d2405290f379f))
(k 6 7 0x539c87607730463d01246930b3e024012e893238929858706411a99876e4fb0e386261c48c361c69cec859fb903)))))))
(br 148
(br 135
(br 97
(br 149
(br 157
(k 5 7 0x4bb1bbe7fe2e417def207fbad77dc902db0eb0326c7664b82c41b9cb)
(br 181
(k 7 11 0x1bec24011a89ce70b83f61413dc959b400da85c28dbfbce008b81e005bfbce1707ec284b498b958c6a318d65b57f6033da354b015cb092709fb1901f7366031a2c50e24cac47499aa34bfa2e36ee4fa03ee506141091c64b9b32579)
(k 7 10 0x55e4006165477e8dbc43403f5ba3772064822a3bee41abc8044e2b0a2b0f058bc81fa365597dc8bf210847c175acb86b180b8332f34c606be9de4ff9ee3362469ba4ff80fdefb513b0a39958854fd8dfdcf8d1925d0ff03e372c1ff7bd96f3720ff)))
(br 113
(k 6 10 0x20d2cd405d178111a7c9a98092afd13a92f32f721e6ccda9e961a4b93a6a8d270d42be4d57c354704209106345c4e94f629e1a29c24d52c01fa61f09352785)
(k 7 10 0x971720113cb80f3c8596a036d5fc631782f8c06a5a4c5e5ca6ccb5428044e5100ff9a96e149725c04176a53961ce26ef06fb04c2f3c644ef08ffa364042f8517b34f21465a5996022e9d7310a094e87fd498bd980185cb298d)))
(br 132
(k 7 10 0x4ec89669209d0be32502e44276045f617674953e34011e2bff0532f9598ae32920e0eb720b4b01a9140a480ce818ba15c06973a006973a07fc5242c036351003573702a9e01fb255d0b13c347c0760d041d4f099ba08e453ca50dc8c2d2c57019d87)
(br 82
(br 157
(k 5 8 0xbe93672e008180573cb072cc2fb2cc5c97c91057779039d)
(k 7 10 0x2f2f3a4e818030531a8800c5eb4238bd1dc83ff0f29647174f24403791cb22fe129444b9b8db6b1c3849970942528fb53c5916a926b2e6e892e527d184c38e812cbf281c20464f2921dfa360249d043ca0a4ce8186d9725f4c31cb88220bbe463d3031b0f2853713c7fa58cb8851b1243c0c9456a480d720b8953c1f0de14040327098715))
(k 7 11 0x246eb8c2524371b4324901215353c39c6859370f8b213e4d6743501e6f1a4f0e4e8599d351b887371721d8c2c85e748c2740c0fff9406a28208c4492ec82b98359d0518f928c83eda6f0f076220c01278d364b50100fd03e56cd245ae5b98380e0786cd3bbbcd981fd297bc12abf4bff07f492f20b972e3efb3039d2997))))
(br 131
(br 149
(br 97
(k 7 12 0x558a5357d02b9e0a7744f938a8c82c11dc86a14adf7c60b5627c044680dc84616fa01fe82a21203e0b5607c1fa506dc83e16fa2e08ee4a20e7236e9acf805ee9a8fbec281a569dfe128b2167c3b0f881799f1509c1a03fc1fd718483f160db47c6dd9fb95f)
(k 7 10 0x279fdbbf485e79f13f621038ad3b0f22e926215c679bed7cde7e2c311166276294c41a03cb8094807f8c9d49563a1f239d98760ff0709d3222d7cec997329d2606ca60404c40d4580235859fa90842141f6218d0378b9931490155c82e2cdd0b3e4080db8ca6cc0ff0714a520a6957fe45a498821859f017d))
(br 79
(k 7 11 0xff0a7917d2bdff202068da0ff1b6cd04b92e82da9f9d1d16031a0ea445d490345d0b03404354282da8624715647720b024c079f5c745e0a1e660dc9cbe1384e635217ea41c17f614af0c8081a079a9557ccdcc199041fe0859f1601f71692623e97c3305f6fb736619b983e83fc62326987c23ab3edc8aa7d0b2987)
(br 93
(k 7 12 0xbe0df62a858b2941a106be6b0b522aed4e301b3e3202a42330a2ada84e15fa6b4a1c73e6b0a1160fb4f90a5c34257ccc00ada5a024357cccfaa22e49f1053fc619852e4622f90ab6d4cc2aa7d7ea5ccb71cc3f606878155bca81437910055e1dc12660ff5987c283e8c808017d9917d81a6e9b61f6979c64041605b529)
(br 128
(k 7 11 0x1554a0cd4050cd4434198673e92117e2669f3b28938871d5482a4d67d2413cf9525d093b15544ce040d1662c290645424c38e8789f3b052cf9dc58a81524cf8930e3abe6e107170e29c68bec53012be1a017c613e4a633e51d87b5)
(br 65
(k 6 11 0x9f209850130a0c6d40d02614068480d0949dd0b927ea4d4cf0d09135f333b03442d4c680a069540d9f5f3373116b507614041984be56e9ca823b0b72076142c3321485751d5f87)
(k 7 11 0x3994451f507d89f3303b9f8b3727e142fb192a42705a76515f33090667621c7c519f06652024a5443c9f3993e87e528afc290e2fb0762933b50664e17d8352999da916530b60200524d491a50ccfaba3e27e2c57f2944cc3c8da985e1dd))))))
(br 123
(br 132
(k 7 10 0xf673a076353c01fb17d83d990b1a52038150746a48858d12f6631070104c0bbcbc459f1d6cb91a07ede4dc312048157f9c221a577e9ea8203504158b491b9d02a6a05c355202af30248869ace811eb6a64c1ac1835150d9d859f03)
(br 138
(k 7 12 0x11a05c0307ee0cd4460ed44740ec242e28929390602fb3b00e7e0d4a6a1733e064e0e532e5983b9709634a4a202aefd9d14e0ad28d81527dab4521e8212a07e8c69d66360f490198d57f8857e76071621442896ce34ec256b4260e2141c85258d2909c0185085660e22d7fe25c5d0492621ff4920bfd42d0b69fe2642124b52e633a294d408eb41fb359d023ad9d859f03a9)
(k 6 9 0x56a78ea7cec150979d27a9030a91d469d81dcbd9827979f469481d8a8682949f62a77160a81a5c8370c9527df8d481af817dc72e76520de5c030db10b4493b1d51)))
(br 141
(br 132
(k 6 10 0x1875132143341b34951f0c119284f92eb8c49f29425b7311fef198e12bf9ae8e01dbe19121d09b48581285f293e46a49693e248598722ae0cf0c9a130363)
(k 7 13 0x7fa4fa1d7cdc2fb0bf07f91a264a04c1a03556057c068981aaa8d252d330be1a02c5ff2fcb8375c17d8be03fc5a4a661282571968ff4772ff97e5c750d1ff8a64e998344ca405ce8ea3ab182cdc372980aa33f8692d880b5914cf44902db6740b17d84909c3f2d23f84e330be318cfe0b53251d))
(br 132
(br 149
(k 6 9 0xd90948c0aa498c34318a86edcd4f8d284f25058822bfde5d4470c4954f0125492f20c4058c54dc26a48030a06c383ca7a5ce8f819f500b07ca4bc922070f82cc58a9b8012185639f)
(k 7 10 0x1607ed381583004b6543187fd260bee56240117ff4e02a2fb63956e8d83e15214043c804dc2502e147c013c8ea7c6803a4c28076318ca411c28498ac19b801a91bec353c967c4f3877442068dc148a808153716fc64616224349107faf271826479515009b86ea51f4f2587))
(k 6 11 0x4ea50694e9503776a403cf2b5074e8a8159d8b1e45e4e9164131f107d4818534f09e5ffce89e3181a09720ffc3c2677171a01d7c2fca8d3a5dd9d06fb274e85f3b378b9f))))))
(br 135
(br 113
(br 122
(k 7 10 0x5ee42b4bd4c948c19897b9b5b10d04ba5da99852a086ed50c3c39388032f11bb21e2e2f83c949c06da85e008ef289217f293e41286ea5808da3887ebbfc9e660081e4f941030baa6136ec0617018d85)
(br 147
(k 6 8 0x36a78aff077ce2bf536344d4bf28c801e513e406ac8471935974903c4b8683397357f026a5cb86b684f985b5)
(br 152
(k 7 10 0x478b591478537903b925cf26cb680379145b68c3ac9b6b2e517f0d10c1a99c0866432301f6790ccd45a85d3ca2ba1a1e0b8bb17094041783f4175ac883eda195d11007d9746c7fa1a21834470f9a81903173385)
(k 6 10 0x11eab0343f6218795636a14bc10928070a0c827ce1a90a8de7b31709e97353f81ada01c2da99dc80b95fa47358511c9c42e98db9e86097b40dbc818821b970d15))))
(br 101
(br 154
(k 6 10 0x1447fe08d4cd700e561504258de040f2e4b832e63a1cc5c08c9496fe0b00c6c040771775058cb98ec9ea4170e83a1a44ffa78bd9f3842b98c85c1092e14b30103bf33)
(k 7 12 0xb9988f05e4a1981dca9918a919819522a52cec66be4e0034b00c94a3364880d04e72eefceec40093ec16c049f70201906e44f1dca575f45d80802bfb7176025fdbd684d012fedc0181b905c4c59948ed76a437e474009d82f660b89f3827d86b72060b969b70317bf3385))
(br 97
(k 7 12 0x464f0381d4b47854eba7ffce0374ce72bf52c66d65cb907a3c2e24f9c230694dad981af496a8127dd184e0ba18470bd29adc8a51702e87525a8b1738cacc5cd43c6c8651c00fb7850fe8a319fa1f623ca6ee78d3fe0367987ec28cdf80f3513ff85e721466d48404e9672512fc571f020f81f6e7238b81a118368c0d1587205a084ba91b350fb59703)
(k 6 9 0x28c01b1f460f9bb114806aec0d5d29b30a429b50ba52ee16b36034d524a6cc24ad4a4ee5c7701b0a03485dd1c3b90855627d972cc7601290307))))
(br 123
(br 101
(k 6 11 0x1d875520bec4aa24583c2907753024ebe2dc9c1d588788b22cd41da50f11928462fb05ca480d4c2d58461d8066b0f118760191c5d883998cba2c763c231746a09f6b90301857d)
(k 7 11 0x478381741ff4a3729b3054faab01e839dc7cf85a0b65f2eee3519709e4281e1f62c1f69201b3047a487bc9b4841c45cb8a921f6a5c0d1c79c5b16426209c1e00c2d58079abc8017d858f9f03))
(br 141
(br 132
(k 6 9 0xb4076d8f1282d4d5987f8f234948c01e3e5c8f4d0da31d23d01f180f81e182197fdac0bfeba6fd3c71e4687c971c22e7c0c33772684d495184ab70237eba4fb8d85)
(k 7 13 0x2d094be521e866077744db10d257f02fb0344a665a1b89c87598fe4870d29097371286d8d182d6d05f6234cc978c1d475630e7a03c72cc0f552cdfc4389a249f438680db34383fbb86cb9990a00f3c19bbb58ae77070d432d1d32e0e55b6b0f8d023ece29b867b0e3a268067f8503fa7f1fca6460184bf48947fbc6532f86d18e921d4cf40612f37d225e3c709ff030fb18f))
(br 132
(k 7 9 0x251bbb8686a9317766ef0a0bc8462060037fc8081adb974047c03ed24030880974de1634052890392bf8684d0981e380e4f22492192901889e30393c1122d7f6e33f4040c84026b6218be300fb8b0393859f)
(k 7 12 0x1f6e223b90b527c966520385870525f81c2cf81b1043c34410dd481df389c5962458ee3c90868a8891fcdc15770d290703c0f030012317dc5c6f48109ddcc1c038c5041f9f030426200e218926a497e3ca681cf8790981c3803cfa488de33b027f8c671c3403c283e1b722e4658e17fe338633cc4a5079b0f03158b104420348477730701e5ff021bf03859f438f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x100c080000000000000000000000000, 0x2072410400000000000000000000000000) :=
(br 127
branch0
(br 139
branch77
(br 145
branch164
branch234)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch345 : ClosedState 0 238 (0x1200100c000400000000000000000000000, 0x72410480000000000000000000000000) :=
(br 92
(br 170
(br 113
(br 164
(k 3 4 0x18c2107c455c1d03)
(br 188
(k 5 7 0x7405ad35aa10b5f06c525705b56258db18176555bd)
(k 7 11 0x36c6068055c10868aa02ca06822590104431f0a58b818c65b05202ca66ab81a5d8085fa11703a7d8510db185234c471c1eae154a427fb4f1d940395fc11fe98889a156f40446b216042026904b584fe85f2026904ad8e133e98883fea7f41bb75d8c60d8996ac8197ec0f318c6348a55594089498c1eae05a32391d05eac1fa3e43f5905a4218f5cd321175b1b2ec2117550395)))
(br 35
(k 7 12 0x27f98e4c631778aaa1ff02b57213286b4d03e02ae18c8595ffe0c6b6c1082c6ff9bd18d943fe5a022d626ace0954045ac0126ace08d6aafff011bd32e08b2aa1ff17b820a0cb7a5f2fd5f04aa156f43ff8a160c6550119de93e2d87fdc101570012b5905f4c176b657712c5927f8b3c2198962cb480b389f5909f27c93e98886207fc24ca9f6b3f)
(br 61
(k 7 11 0x1342d3f0ffa48bf02d9d36ec119fb28224d0b6f428968744d4107d82acdde8596b4dbb10988775b11eb22ca7f46c16818212be5acff2558e48903ed64fd2c4d3b853b5898acfc245e9dc6b3f651ac6b27f48f592fd8272a06aa0203a7eae058bf60fdae3d967c0f058554915406f42680216af93bab8ee890745d945f9ac221ff24c0407405ad9424efc1f677213fc1)
(br 165
(k 7 10 0x15dca050b13402d652ad62b212d0177a2f9559447449829a5a1ff0027f9608036e005945c0ffb94559b8f024653301e362ca582404b5dc085a4bfd0d0474c19f844d1345fe42360c5a49a162b59052ae188ca036e3297a025a0b24262018f6b3f)
(br 191
(k 6 8 0x7a3aca2a8142c0b134425aaf91357a2f82eaaca1ff224214d4f97a2ab2998214d19a242117c1771657a2fa840a161e83caa24ccc763c0d653f)
(br 9
(k 7 12 0x2ec012bed859bb4d17a65028593e072653a4c1700b58b29a420624204a68185f0965004bf2398de87fc3508806b60d01a1211d308c212baf404214d5909a129f27c05addc5b126b2003c32669a703402d6498d34e9fde303a670fff8cbf07cdb8131b08eb2560682602d71e084ca1201246d266012d3f)
(k 6 10 0x2b9e83c1619b386997ed8a2223e105be1bf04926429fd023a65f8fdb85a818d8ae3c3f0fc84ca08884c45f8f812bf2b008e9aaf5c08e99c9fb4998508487fcbf21012d)))))))
(br 154
(br 138
(k 6 9 0x1e8366d5b0f90e325a2f8e51f0d6620b4e5a4644f2c168febc52823a663b597ec643e160a45c5a8fc80ed68d231f72fd8365b951905af66d1f03)
(br 150
(k 5 8 0x4e1f1702e4a9ec9c643e5e104841d178f23c39138f80d25f797617871903)
(br 186
(br 72
(k 6 9 0xa2622de7c9c2b0620fb17f6f3e0b76e2d193327d317662013042c6583f49dac2d9985c09011f)
(k 7 10 0x27f96b0d31e946b52b3ec2153a94871a49c1a464781431b3ecbf62702409011f5b4fe818d280d19478bb48060b66848b77fa611c04b773df84e0b170560217050ce02182165a07cdfab84e10a68271582c651e2fa60060a572b0d002560020a572fe858f68f0132d010042f82163f96b4b))
(br 54
(k 6 9 0x45ec9c1605b9aae0b5f1b4f60f95a4ecfd19d42029fe754a100a562b9387cb43fa1ac4cf102f355f04bfa02ebc01938065617b042c64cb01b34030ff85bcd2f1ff7)
(k 7 11 0xd79a08875a5b493e22d6f70fb06c8c0dad862159cc5f342f0642ccd17f436aece4f87b1fc8d8184d9ccb7342d7b034ac6b0897dee4e04d89b49356f343996b0412d636dff012d6018162e961382c440b5a412d606c82420317c5d2c2b9382c447f2cf9d3)))))
(br 138
(br 158
(br 98
(k 4 6 0x70a9d4a0c7c202b3aa0d4bfe5955)
(k 7 12 0x60186cdacfb2a8db82508bda12fe84de5efaf071f29ec4cfd0e01fe3c97ee84525dbe81862189e87edb5e1b7040300db754d4ff61575cd2318c62e31e095504496b88ad2636717baa01fe5a7f438a28404a187155825080c0187afddd9aa008a4fc63c1e309b39130d2bece2bce41cda7175684b421d8c35e2d0ea84bd335aa843a5ab57ce663c11719))
(k 6 9 0x6318f1cda001192f8be38138bb9875b72c1e80fabed6ce4b4aa1ac32b60fe4d45a9eea8d80fcb54d4271f6d03))
(br 98
(k 7 12 0x170b4446aace380259c2eb62f916c4404b584e23a600d6c5fade98015b4fe8091700889c801824039f5b0159a3002222c8ff25797f4a1f405659f7aa160480400595048400a39351e5f934471349f2037606002f9a3d5415bed04ff0d04c51eaa098d6fac040bffdaeb41091755)
(br 82
(k 7 11 0x147420ce734267d94267d9ff4bfd00c1701c786ab3ec0d544b00ce685a44787e5429a360b6723657842010badaa9960281d195801e38d867d89a13fcff2a739c731412f155c0672374223f5450b280dec328b607aa36aa2a9640331554b3a60195457cac88f5900d940ba7aa15e4ff699778a7f932c018482a59c87bcb1a59406cf9a36b)
(br 186
(br 58
(br 158
(k 7 12 0x1a412024ff205da42babe4270694c115cc120b7f4c1bb2298260af9684870815a704930ff20aaf0917026d2278d8215789af5ff6029617ebc6090a1c5560dd87e2be09684b04e0a2a69c212c4f047096adcfc09f0aec8aaa02b224c043105e4c3157c127c62013f11)
(k 6 9 0x3d01829314f46c6506c7a1f83f55c078f4201b140bb280ded542ae585517650b61957d8020a06018144ff1a413a600cffe960f908a13cb0aaa11765c500c0ff85c2d313d8fa3))
(k 7 12 0xaa23ccb434607a071e2bc042bc07859f60029fde1b5003930126a5d08d800f1e8403a33118f4201d1809582d0118cae7fd1eeaf3129c2fc6cfd8255e101006550b4ff848da41547fc2462dc8abfb156ecc11f9578404032248422632609602ce21306ec0964f967c14508a3f12f059c570047ec1e1212d4d0b))
(k 7 10 0x5338ca55194d24d8f2100c2681c7b3ec5098946a1012b29405af2843f31aa88f3fa34d02636a10068a8f5524ce104cbfa961cc371eaf9a3016b24c0324c84a50f3c2bdaf6b31003e16909f2a110c982282de976ed936b01003e16900503e110c99194250f38bdc14507a19e157804a2b386201a1052d4d0b)))))))
(br 132
(br 158
(br 98
(k 5 9 0xc2e20847df17fd9f60aeda03411ee7833c6a8ae98a7b5535)
(br 138
(k 6 11 0x8d1340c63082c7c38a0422ed6084c14900a588d34210fc0400a588d37845d88c63110126846dfa08bc98c84b11aa87b435e0651ac60f635541b06d9f60981fe3fd8673c7b550335)
(br 74
(k 7 11 0xd4c55d3282bb6a08f436cf9011576d02e32f63395d438ab20183217a8382793dc555154033fd867632a8f606320d5ac2eb06ef8422af221422e96356d85d4d3845c460b9aa3807e10b8018bf09a801e12324c4d5917f5a492fc1fe2e9777aa1c28e03dda68475df08b95e47386ec8c1705f840b407076c03e684934d09207ff08bdda58af03988ae2d011139)
(k 7 12 0x23a6a58446d0c7c2318c8140157bd05c0c08809f82e6daf24deeaf11802009685cc10af7a5167bb4b4d05d5e0bbc28e9a19c06021702fa60ba385117ace5bcf769a960024d03e123d559))))
(br 149
(br 150
(k 4 6 0x7dec7a12c6b560ff8898321fc7)
(k 7 13 0x148d503f56ce100446f63203ddf3849f60fd16a7baac66a3607c04d6c8404e47eda358222506a4356da148f7240123f3c22bb68014d16dec06b4829182d756ecd55b71558da050d4b00e3dd503238abff3c1fd1ac7f235d8f54346a8cd599e0d2d5aa195a43fa8e0059f624da4022f95b25351b9112c1903f7841c8644c194b7b0fc395706c642305c7a1))
(k 7 12 0x284208d8c141916300493920e81b639101b2563bd6d31c0b8892d07354f64a36c60b497241e8eb268c3d80811f5ea9ec5c7b0d5dc1d559462948f4496f80fceab5846378e354cf91285ff8ac7033949c8cfaae2072d66d810278a6d4b0b4d4343d4d8ce5a4a366285ad525c99157)))
(br 142
(br 140
(br 154
(k 6 10 0x8968113ffbc9ec550014b029690e3f4fcd1e49f865613cbfa0f46467cbc9e29f862abd9382b97f4bfe0f4ffe0ffc0a194fcd0b)
(k 7 11 0x362aa8ae8c09a965fd6685aa597f68cf42c138d85fd6686c278f4bfa08d1c6d642c2c85eab8803fcbfa7a03fd3113d67c8239a314138fe70cf68c194f4060b470bb0266358108bffac8c1f998523d478167c85b1745fe4e0c8027147c9069c930be42eebc5ffd6a7231fc8da98266b1547a0c80857064056c0c85a0fd3d474f0ba4657a9c462e148425b2316d1fda701651b25))
(br 116
(br 158
(k 6 10 0x23a6a5834a3b074c9c136ef4dd44b1ecd64e230f00ffa6eb89b9a2304fd0c47f3ef4e33d5e3f3117ad76680802bb08b839a1687fd352c467201ff4dd7137341704c8e634e23d559)
(k 7 12 0x62806818987e46518a7a5a337543d07c819026998a96d62b0d0e6ca0325a300375c0c24a230dc405a9ff312b593dd50f44d8b57d94034ad827aae354f41fa38e819c8ae1ac840c971c0467e571e0e71c09c3104927aae013863a061e1443f3d07e263a3585667ce987c787a29650334b0cce44c108b8047403484ac71273d0375))
(br 108
(br 95
(k 6 9 0x18c381e021981800f0bab280cc0f9dd41f22b80133035308c6203bda02b62fc25f380819981ebae2889683175564a74606c0c53164c4f5d417ed5f20e4ffe11e10f8f)
(k 7 10 0x55650061c1704c040c018b803e1014bf7341eb280c0e018b8e65502e3af0df818087fc032ab4813c3e1e3c18a781e02ae5382e3157c81a5fad808181c9e8d8893d753843aeb879010ff8557969c5c7652110e398021e5b1e0c53c4e0780ab8291e8d87aeac765af))
(br 76
(br 188
(k 7 9 0x39808ae7e2c89594890fd1c2c1fab95e10bb8e63d3f6531c573294c389c9fe05a361dc72a813636ee4acae6093c2751b298e149ab0b6907a1ee38291e9c8dab8aa270a4e63d1b650e439df8f13665bb0243dcf470b71)
(k 7 11 0xaa3d8db280f1b8f14f8e12a9c6d5c8d0f466a399a661e3fdd7866bfe453932ca38455c2c94da4299c2b28ee2321607203ce69c0f7b1b8f01287f0938251904a03d74e51cbf634872e34e36ae1d6ac3f0b6025fb07e1f9cb49c69c072b6023f6901a72e2f6361c4079c8940fab2fd81f3c20b756d2717b2703c3))
(k 7 12 0xe25217e1c013f28cea7a06cfdce3c34c9c7e7a148f46d5c1e5540d669246ca4a30db98710e20e5a139fba9eb29565f135242705dd311f777822bb851d34139f9b6bb15c0be567851d343ffae1e83f206d65d41726d5e68491b2f82f93e9ba8c14d08d5b481fc9d7045ee0846ac04da487eb1704fe80937076c5fe082d5df3c2cfb3853fa2e04f9ebc14dbb10e2d171139710b)))))
(br 82
(br 108
(br 137
(k 6 10 0x84210281b015b031c44b5b07092022d87c0cc50f83aa838849751237efc05ac221be4b6fd9963fd73b88c9cb1dd1d6c1c3d2441dbbc72175)
(k 7 11 0x2713256c712917c110744b05215796e8c1701dec108cc4c2e32aa0f474c10eaf852c90a41314f383e42eaaeb960390e07d9c4b652298bf603828780f2d884044490b147403e58ae252eaae002af902bb83d8e8083a1fec1ffd1052101c75042af95f029983614ba84b7b02d18525fb7e429e534aa80ad80a2dba8051b0f176f6205d41f2aa008147431d17103))
(br 76
(k 7 12 0x14ea31d5478a06535257b0061f860fc855bd1363c22154d497177c12b2a3c6f818e2003cfdf75633500369752999fbf4f860fd5c8f23c4c0b58ef463c702dbd635feba908876525c50fc253b84233030cf827ed24d051b01e0fd16e0fd5d04a1e33895749bca096444396bab18c65ba9c27fa58799c10eeac60f2d250e7a2650369c9)
(br 60
(br 148
(br 170
(br 25
(k 6 8 0x143c524f17401792d93e6a13f05379432c383b960304a1b0f2d690db0e030919503e47fed52d63)
(k 7 12 0x198787947d9481e3581cb6359f948338389f6a6a4ff0820396878ce5b1f9487ff5c06a42872d0f10e3adad2628d52dad0db8abb03e407c968ffc0ffdb4c12d956306dc12108421ef0b47e9e0a196bb0fd03ed4e1681e4a55695b0bad616838c619e09a48443a78b9aabfc60b18b632b940363352903ad2da0ff))
(k 6 9 0x6650286a07e417544b460286329329a8349685f2b616cb71494cb00ad25a39b2eac882b8148478efa44d49fe250f))
(br 58
(k 6 10 0xea3d87a8ca30fc80375134721e364881fc9eba8ae122cac61fabba8eb1e360eb2a6a21cd59438bac7aa81d4d0e6ffb210aaca0aa1ffd3cb35a3c5)
(br 48
(k 6 10 0x11e18cae031fc81d03a7e8398fe8c10767ccaba8690b76ebb63754787e433268350ffae8ca2b96a89650ff8ae06d5546319aaaaeacaee2ab5cd3960e154d4555b25c5)
(k 7 10 0x13fd1e0af0e031fcba875032bc881e0786d630780dd47f23381c656926c88289a34a449a262a8dfd168c1bd1e8fe58dd4eb053ec3f9bd756387171342f554c6ca2acd8b43fe0f8a2e827fb54cf99116ccf90f6d0abaa268ae8f21130ab0e2f8acfb))))
(br 116
(br 56
(k 7 12 0x2135ea8d80307e9b63ab80d1c0192aff46c0392e4c881fbb48835c5195ac3ebe0e98c09cbf497e839ac0c6c65279225392ea128060e73f2c2f93074c1c16929222597e84b921774dada46964842c96b530f)
(k 7 11 0x34c03d7faa65d81c256917cad833d741f4c2be7541e109740eea1081c7765aed1a9b59a62528cea0e128770727f87e409012ce256906a2f91dc424ff0d74c1f241c878c903f32a0f27f802b217f174dd42bc953fa27f82fe8e7174e8dac0719c242f90670775d31f81))
(k 7 11 0x1b038711b16c3f3be1f2bd8a388f888b610e3a2947df0b59632dd77f14873890e714f05ab6810743ceac636319c47cd413fcb2af9065af751655f214dd6de9c2e8c9226f95fa57c8076eeac6488aaeaca6a07cae9a3a9b416ba9b41f20273d5f2b612d7827d1dadd43e04a0207475b0d60231095a6be9c654380f962f8eaca066a2f9c9)))))
(br 72
(br 140
(k 6 10 0x2d1e058fe40b1f12827bd02e343c0b128163e1595e19270f879683e2887c2c1589c643e1e520581049c9e0fdaf0f40613e58c89f13804bfe3e1fa265)
(br 108
(k 6 9 0x33cbf6b6521d031c55600cf4a2289ee7a3aeb8e0e81ec65d4772c1f3d81d18c10fc763c1f98804011d570fda21d030f)
(br 76
(k 5 8 0x1644a02e9d4cdf0262975ab04bc216eadec9f0c51928160580d58016c6667f9e2553c5)
(br 164
(br 60
(k 6 9 0x388595e5b0d339a7eb8d584a24eadc4042ff4e225c51c42c058947f3566a1c83f900672d23bc64ae1e1ffcdff0fe41d690fd1ac6eba62527)
(br 44
(k 7 11 0x9e2ac9f4c7a07c2d44272518c8ff1455faf1291440b4539447312100d9a0198f8a0996398f40f44ab02b93e5c49ce4ab02d5617156b60bb8939ce78b208e4fa6e27a1387e62a38211eea62189291e348713498ef97faeb8a004e4011fc8013903ab0ea023e1f87eea075473f39032bcd207aac4a6201f672cf71cb271d)
(k 7 11 0x4a8ff148a22514845e518a0abf4250f9a42731f100f443ae2871f11f9384a208955fa49ab0f11383f2eaab5f03314171f8f03f2727826beeaae3a558277571114ae820581609f616cf9533a9e8273f51c1)))
(k 6 8 0x11e9118c631966a1974c9cf57dd407e3a72d61cd94968c60af98c5f3195e72d60b9826b5602f9c11acb40443e0887c12d17710b)))))
(br 62
(br 137
(br 182
(k 6 10 0x250132c5c561291e28258b9297aa802e10aae20e1705eaa4a52036aad5710f82f552573)
(k 7 12 0x31d1b03dc5250daa8e201c6d92a60052cd623aff2496440be989425230aa5201c9cf4ac19702aa1b29c97505702119383a9964a9eaa07507fa48ebae06649d47765aa92948a61f73011239202938ea254b0d2b2252317f706314c0c1a81df82f251ff81297b18c8dc8856064bc6d540a47aaa164f46c2c8946c8f1408ee20e4e148095ba84601828065f463f9))
(br 117
(br 131
(k 7 10 0x62e65f8c4cc2f855012b756b3244f55154c90f0acf5d455879cc2b55132117c13c04ad545fc9071461e93c72ea3ac911e3d14958ab1edc4ac642315a7aa8913a958eb9215938ea64d59a80eba8dfba67103fdc0ff14b5f17)
(k 7 11 0x795f21a4b5dc7e01fabd60ffc634ffbb8027e06ff8dbab1837fd8dd724028daac0bf59c0a75c90f2dbd1dc7719004be0512face5772d056ab7a2f82e0b898ad541f0e1e9ac3108c56426b133f8f0f4da07a3613b6b89921fca9c884dd311863012b0f456be6d01ffc8949b725d4208339cf093b689b131dc1c14168eb23e217cd6ea004b59c0edffc90f57))
(br 127
(br 149
(k 7 11 0x192009fec25052a896619b53fe02e4878012b36b25d408c564215eb8d9863a8e86c3c2b552fd8554ff9475a004add4029884e668ff0c48d4ddd84e661544d1b710177c075c23d68561b6b41b4b0139062e2011907503c651f6411b630e61ba305211fc82b0ace5c41f017552b7107c55750ace4c919df0103c1b7527f1)
(k 6 11 0xf13b8025a9a8d0274102e4f221e2a9ea0b84882912d087943d34bc55154ead664954004a63229a78eba81955132115410f38c83a0a03c743ac883d553c5c05db474235525cb))
(br 97
(br 167
(br 182
(k 5 7 0x1cd1801f09c8f8940194ba803039386791c90f)
(br 212
(k 6 9 0xd9c94c6480c6ce16dab01735c040cac31de820ebb181e4ba875004be2f970e48bc14f5c6c1f4089ce41469230f)
(br 202
(k 6 10 0x9c8f019594603878281e5e09d9c2e1a839460fafe82b0d40f3c0e028b93f51fe0940417d7a1d962eafd04f8602eea06565180e1e0a0797eb80362ff4b690f8be562e3521)
(k 7 10 0x8c01a38bc25053101c4a12abf40183c27ce4fd7010040a014ffa3249f6d34e095a48ccb0ebaf0e1d4acffa072f406d2962e298db560144ebf9668da07eb16ac02e492c892207c1435210151febf906a0e0d41d4c0fff251fe1fcd05fc907e9920a1f250f12d8601959960d57fae0792eadff))))
(br 147
(k 6 8 0x4d878fc350d4842f1e3a86b8c5d79c03f9417bc5f2c7688fc2020d297ce2e029a802691a4140f0bf40f69c32303)
(k 7 11 0x29c9c784a0f18e3e1c07b68c6550797de8c61ce2ef2ee1e80139790052fd8da8f5d1c631087efc0c5501432e6109ee597a1e417190f80e4e1e5e1d5562618afde41e8db5626127ce87177947f84701e0436f3e21dde4170c73c090bf389853350084e4624f9d0e2e8ebfd7030aa2981e78aa390c431392702838320517cb29)))
(k 6 11 0x4d8793e03e1c8d174109642ea02e018deb1f8570e271e07236260083fc31312802ce1e1f802318775570217118ba8624b9605fb860024fc234a5b6869010503)))))
(br 42
(br 182
(br 117
(k 7 12 0xb64a68aa18a2e96162b39067570b0a401d3c2656aa1149c3ff82e2af0e2a5859c82bde97c2c03a449c1155c2f842685c2d2db4910511eaa563f97109c572b6480e0a1e02e4d4b15ac9be02938073132c5cadc4550db0e2dc93575)
(br 97
(k 6 11 0x17ea9ebcbf0aebe0470e7d282b0f3840cfda96ba2f95d787d645c12ae8e10fae8560712d7c084b4a4e087d97fc2f24038280b1716807be16c8e4878036d05fcf07f40f242d057535)
(k 7 10 0xac02d184e6ff8e43f5410a69f856aa01c9c2a92b240a6a02d541a8fe48e25e2e02b7107129380525350aa5e6ae48ba3b2865019a8ba9a10894c48d1c46acfb03cc901b3f43fa4fe780f2f15aa9751c8d0ce1e5e0b91ace1602fef1755651351a0568232753103bbd1)))
(br 192
(k 7 10 0xcb10e9617ea683f2b3104f7e258b827bf0ab922a978ba3b284e1d6044e621759ce69a0284e2ea58597e25843de2ecb762345c9a1098853cb32aea3e8800e04149625ae93853d7ac82f1225eafd10d7c0825af2048694c4538ad64021ed5daf594b1733)
(br 117
(k 7 12 0x1adc22e05b9a17e85a689cdf06993708b85b8857156f4beea6a15c2c57271a41205b89a81609f2170b710bf7500e5322ae19d5c2c9c31efaac477135e100bbfec17e10b4d05de10ba6938360b85b8887751ca870bab354b6d1c4059bee29a96268da7507b893805a081636a60e98dd4d41401e4e0e01eeae121039897acb17712b)
(br 97
(k 6 9 0x4b02fdaf0bbc216a96ba2baf0f8bac81632af5d4238ba5ffe1017aa10aea5b680e3c97dd42e9082175538d813eb86dd45d07cf530535)
(k 7 10 0x3873c7eda2b1341fa9c6828aa1fe838aa9ada8b517139797e0744828ac155d4d42729d4cbcbf07f4295d0515a3b2831711749c0182c03751cc3c14d465197549fcf0ad540d4154c218d5d470e69a8d04b676d09aa20a1618c1ece5e3996a2b17aab282f4d4682b753103bbd1)))))
(br 182
(br 32
(br 97
(k 5 9 0xb2025a71f59408083e2fd96ba0bbcb4e3eb22e0fa949cc91385ff1f35)
(br 117
(k 6 10 0x15805d2c2d340b648ac875436a9f2456eab209c390b6d0ea8f552b7117f02a50842b1333f580085e3c01572b710f)
(k 7 11 0x6217063461c87ea8e27e55071734b1397e388b87117d567e839bc8bae83e2f0e20256aa094bc561547f251d948d0972c256506201190c402ea649a8182d73c4c1d178d026aa2a8ee5994350f82fd67d83facf2a81a381ab385a3414aab286a67e91a0c874e6639e5503bbd1)))
(k 7 12 0xaa0244908b571070ba552925192060711446aa949286207c3f54025c49fe119c4e4fc8f01aa8ea388d2101d8d4d6719494750c455011903006aa0181f036ffdb807c60096855038d4702c00b3c684aca07f5431cf0ad540eef4411826abb3f587912311089ace32cac1c2299c0e2f915a384d670ee560f76e3820aa6aeb0f084945293870a1f65ffc9351f33))
(k 7 11 0x1897e4089c7c1fe4aa02258b90827bf20425a729c7c55210107c0a2a978ba3b2816014c4550103002422a8fb28622c89c0401e48bcc9054ddb04e0200604840f8085e348133ecaa65aea6a3e8802c143fee501097ca17e8b856053104f7e1ad2dda027e0536b14ab296160a9b8213a9c009285e4c008199cfc04baeb34e1cab34e2e271f14a6214ebab24b172133)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch429 : ClosedState 0 238 (0x2000040200100c000400000000000000000000000, 0x10072410480000000000000000000000000) :=
(br 91
(br 92
(br 69
(k 7 11 0x8a37ea38a4bf412fc2296b09a4456b08ac326ca2ff4eb694981ff00b59f897dc1b9c23e60d7f6df09623fe0c3fe4188f94bcd3fe8bfb738ffb2615f21a0ffc0431e70057f6d60467e01259691412cb4ffa0ff84f7f478f5d72796f68ffda4845702a1e5a3d4b75cbb1912d2a3a842979a1ac3fe0ff47fd3490c18ffc613357cf407fd765ad113cbe3357daccd6147454d)
(k 7 10 0x2087fb36328f7607ab22c86a3824c8f9ab27b4a5edf988962106dabf5ac34eb1789ab55eca8d79a968e0683f6fc8c8ca2ffb67f69249a1ed46d87f26d61561d1ef5645ec991c426d97fda0fc9feafd692301))
(br 67
(br 65
(k 7 11 0x1baf858708ff574db0cfb23fcb68c1c0a65ff77c8052ff8ff574190767ea48bf29ae85517d93431758961ff6b01bd2944947892a6ba0bddf20ede1b82b0ff82c2fb17a98492b0dd140de5f7de498f0cf25f63fdeb23535d05f639d845fa3490582b5fa5073d)
(br 83
(k 7 10 0x654512ed2d7d5fa23c57fddbc8025adf915443862cfd1904bc5390b59144074b5f490675d1fe84905acdd86704ffe7d74b01bd00b45bb05917edd98824f3dd8382a5f0dd4d74f467479d602248923d0cfdfcefe35c787a25ba97cb43fe738dfe717c3fe626bb3dd8160f7064c055f4509)
(k 7 10 0x37a068061c0701e6209930240eca14d76f40d39f26470ee23481cba1ec986b092eb6cbf22c9b28d62d5acc4bb5dbd09f921274a32570ec21a4e2623486235a487fc1269d847114e5ac2d2309c5ad26ef909004f5f6918931e535d3f)))
(br 82
(k 7 11 0xaa4b4969013f2fc34a584b085f1ac0ffdda0c0ffa58284a68361a412922580b597e6b4088cfbbee20149612d7dac8308d2da425817bc20d5f230a5b28c20a9256122ecca7149071d605a7fd4b6b090566bdbbd0121)
(br 117
(k 6 9 0x5bd2fd945fdea1dc46d80906ed7389324edf306fe2f8f63c24fc4b09381db41b8803fe26afd6923dce4593a508b26bb23002c1bfa3c3fe4083d0583450961605bb094d)
(k 7 12 0x3d615d06e455d00a6822ae9e9080c832fe4512ce25a421fc425a02a2a684803b89883d169153424710382a0a8821a42f46df2fe451c4b42485f60c4b02414020ce120a012101cde80908230503302029afa1b6ba12646bb7ec215afceb2304611aa86bcd4bbd012165bb)))))
(br 163
(br 144
(k 7 11 0xe4ea0332393f4b407fa29c8581a62247390bc53702d07c85af6c7391d4277b31d0663804c7096931cc4e4bfa3a8943da29ea5a738a866380c93f4348c83e4e68c07c861872feb15d4ac6b945d48d0b534940131cce478c9091e00969f8ce3383ec22abfad667490b46534c51985119478d3905)
(br 158
(k 5 8 0x31c22bd8bfa8616be807c9f5aef624e3a88005f7d6f433c685ea6325599c3d048d79)
(br 116
(k 5 9 0x58b380f7b63a88fe468deffee083bd37b5865ed625fd73)
(br 179
(k 7 13 0xac552fe8638a2f39c03bf1cc08d0c66feaa0cdfc6cbc1b182d2aab52befcc404004dfa0096b04ba2886cc155ed0861fd2899b48a60f06caa2ff9f5fcbc0f17a5f6490812be701055158dfbcedf943313f12b62510cf7a589f87f4124fc1f21fcd93606362f5fd1aaa4a9f45fa1541b2a87e50c2ad886cacc403fafeaa057d87e40f914cb24fdb17f1b2f470ba4a8ab8a8e4623978727f7d71)
(br 186
(br 74
(k 5 7 0xfa9bc921568f8e11ec40693fc065406fa9bc938a46155257a115ec0f9037d)
(br 81
(k 7 10 0x11e07da96b7a22a481f40d155409fafa95031b06c1b9539daa49c527f83e8183d541588afa0636df9d7006360d9683cc404d58036b00c2554b16717bea490b5de5fb9ce757d9587fb03e65408cdfa0f97d031b69)
(k 7 10 0x6d8e2b0f78e5fd157142107fc7d2c4af5c032ab48ba83144c5ae03662567d47f81ff0ba092bd72c4a2550db4f6f798e2b62a4801b49982acb40d1edf90bf2bd71ada7b424049bf422012d6df92b31433f)))
(k 6 10 0xc0dd6837e27f76f78e61fc8cf61e2a9563606020d83cfe0dc7a18360d958aa5fd490bc2abfd88e6f61cda414c8dce3cab3a819246c030f52fea1bd81e5e4e0f9))))))
(br 139
(br 73
(k 7 11 0xa7db312bcb651b099829d2c9fa2ff29f243f230d0737b5880a539fe48686e03f6924661192c36df2fe57ad413d783805bd31bb05605318f03f95b11b817d82fbf1c707eb223b12b07f0f923b44afea32f53)
(br 82
(k 7 11 0x6521d1c247e084ffa47072bd7e07e8870933c1ff21d70fc5427b9cfe9607943db210504f77ff68a2867ed2660420a71bb14802dde387fe15a4afe43fa31fc3cbb00a8ff21b7f1c057f17c3f4fe856a2bf90be8e051fd193f4289ff453a3e4a73fee48561c77dbf3031fb31)
(k 7 11 0xdc240e2bc1dda043767f613308e12439f8420f5a5f8873130862e2308b271318fcef87e30998be57ac94ce263de02747093f0841c34ed843763a8eadfb0568cbf947314927ec0821849f86e0e1382f7f0fd4c4e46660be0417b7652aff3fdfec08b7ec6f93f4ffa6b14d767f90458e6fa39acbb3fcb7e43fb5b7c05258195310f)))
(br 99
(br 127
(k 6 9 0x6d80b9c61bb1245d3d004e204b0ed830bfa7afe4d9438ae819314724c06340b01ebf849742d2c2e91816fa2f7110c45db1f407d9180fb4bbb014d)
(br 67
(k 7 13 0xc51fedf0a67e0fda585248d010c32fb6f8093f4900d68020fcc46e166bc049faba2d8024317c84b21ddb08cf461f80ffdda3ec4b21f5afe4870561ff61388875e53478f618724ffec53ebfc7ec30a3f6c00c3d78ba7f5a1a10e465fd08c872a2b1787815157543c9ca48f7140b2f0040161295c401af0fe856be0578bff35ac040d874345)
(br 175
(k 6 11 0xcc1f9487f820056d76c107d801af33f50a41180dd95e666b8ceb5741fd8bbee24380fbaf010c9bb4d5f0a4fcc119976b4af006f40187174ffd434579bf43ca6abc7fec10afdaf3345)
(br 187
(k 6 10 0x7d150d836bff208ba7f5d9055401185945d2990cdb3f809f87f42ed34244d3280784a6a58867e0fb1c47e62035944b08dc6ed74f46909a037e5e934c402c6eecaf295d79)
(br 199
(br 43
(k 6 10 0x3053402218deff229404010fc46fc5fe1361cdb0880297c87fa2fb3ddb0892013f8109abd610061c7e1a16d4d1a6524c9b76335d)
(k 7 10 0x4305602bfda283f492ec06045f328fc3f0a808688637002462ff134db3280a289a3f2ed86057f6304ca7a32ab84d4b00b38296797c8023d0fc361fa08129eae20b3ebb7e4870050c0900b08023cb7e6bccc1352c56b217e8224d0fc3402460fc9a0d1bacb7e41982b0129adac97601f602b646bfb5d))
(k 6 9 0x6700c4ffa4ab98a2f7915c7b5a328b64dbb19ae87e58b383f27fd241b03570e23fc51fc7fb121bbf41febd69e8c2195fdede434c7588bc0cd7fe29797b0f))))))
(br 83
(br 179
(br 127
(k 7 11 0x338e26209e2a07b6d9dfc278a877fb6dfd9cb42407d8a62cbac9fe8e067ecbe66d1f04c1083eace1202d1c5e02c5414c6ec530480b3dc1212ecbb1536d9c2f535d01f60319c9e27dbec672d0901)
(br 73
(k 6 9 0x14fb47fe7a94c2f8f4107fe1a35c6fd20df8f225b38dfa33a0b7e40d07f88237e8f40ff1ffdd8460599cc9bd27e89e016bf2fb3d0ffcbd339bf6b41ffbc7f01950f47)
(br 82
(k 6 7 0x3f08414bb0bb9b051ff988436fc8490250cb41fe17c6fd490250c7fe0fb12c231bf77df2a5dac8c7094347)
(br 154
(k 5 11 0x608952d21800854b486c1db0bd824341edf52ac9b05178ffc35bd88c5e052ac2d7f9547)
(k 7 11 0x5bea1683fc7b9e8ffc010dfa0549fea5a1ff84a18a600919ea7f05c10540924c5fafedb03759393f8590915612544a84a19af93568e768015fde08015dff762580ac85501953140abe8e0ffc014e4ff623ce498a055f4727e82080dd8e7bb6dad80a18406ec057350556b65580abb61c1edf581)))))
(br 187
(br 69
(k 7 9 0x2f855d7494506dae0782b768f41570947fc8782ac1bb13d174439058610b0297fc09d0c1f222858be44501524163719a1b45a5c1175ea8f0169207fa2af9e8017d57c362283c050d15d70bfa1283cbfea9e01416cf96b8e422a180bed0c2860fbf55f3d2d)
(k 7 12 0x22aebc81f7ea2351e3da2bca4816188a97cf425808fe7b1cc05e09ee687abe0a05be87bd6d189eea5e8b27aff923c807f9bf48213f47d41f61f4e47b1157f6f29220de8075f02f0475793d97fb580e55fa2fb0fe3fd42e917340b169e7d6f410c1f2ae05bca480b79016babb038a9cc3f1142f04f46c289929e5a086beb2533d87))
(br 171
(k 6 11 0x10577d4558781fe19a5a7a16a2a388652b7e417ddc0834179841403da0ff776bbea7a8212efaa0800776df995ed08bdabfb77ecbfdac8102d257ace11404068198a8a720b1b)
(br 195
(br 175
(k 6 10 0x87c9082b6bb2ecbbedc13b40907d86977d402507b48d4702420fa81dd9777e3d2ef06b4870f756668a8485fbb3fd82f8481caf854241f7ea5a1f7b40ff97f6124e4beeff47c145)
(br 67
(k 6 8 0x26c1a0f1e20fd1266d1411734241bbd15a826d95a8a3606ae1043c20878499a0fbd0cd45f700a4302a0abe8b3692ce0151b45cd0368be217c364f97d8ff6c1ad3d)
(k 7 10 0x6db0410e09e8ce124344d8487969ff4608d80b27ed9761266a1f236823a924109ff704f4c1182be920ffb823607a0b381236d6e042fad80109434505f09b7e8690e010be137e00a281784ad8012284a1afec013241a0043c8a8612df9ed000a184878be1a7fd2df5)))
(k 7 11 0x60913cf58717c41105fdea2a125a05fbbbf22b06bfa60c382a16af8be8a229a27fd3448a8f82120ff1043dc2f34294ffa3ea3e0bf8724197fb599a24fb88fb392080ff5f01fe1dfe0ff3fe80ff01ff7603fd151f042407fc39e8ba0721e7fd0901fe2080ba3ea0fb67)))))
(br 75
(br 179
(k 7 11 0x4e6612b5c5e150bfb435d86fc9bf6bda4043f308c2d6938d07e6913a391a139982157a580d68690107e020fb09ccfd604014040fd2c041f62995e02579399fa85e07d8c47fe5e8851a219fa387866311c462d61b7da2bfd41f602311bf207f99b4868bd6114c8406eaf9930b0dfacc31a0580469493f5d)
(br 187
(k 7 9 0x7dd9e8255e0786b050d2ede857af05a16abed8571b21490aa30d7f5ac07bd82d7fe56817ea377a021ac2490cb49c240b41f692bd0111e1ea9a4ae9f8ba0781e81690555ffab9e5767f65683c3f5d3d8d)
(br 171
(k 6 9 0x29b59084f5e0300fdb346bcf493030140ffbd31034ca479081a6687818af6fc9740ffbd010d61e0067f63d5d8d)
(k 7 12 0xba40974243f09c24061ac84f4ccd100f47db5704e7b5e620f576340fd4d1e8e307342a07ebfbf500d1d0400187cd6a381802019ffa8dab8148682a1e92018049213f434150f470662080c083fe808cc37d4b4ad15a667fd05a1e0268c2b1bad4702f96908367e67ea7a1497a00834295d3ff52343d3f4bfc135a0ffd7))))
(br 67
(br 179
(br 154
(k 6 9 0x49fa0b0b5fc58918474f92b03f370fc8fbc349180866348086ba73143950bf1a0c402af9007ac843d3f050aafe1cef64e7f152f)
(br 127
(k 4 6 0x5f75e14cf40642622e8bb2a938d)
(br 181
(k 7 11 0x2352fb6f87e921ad64594b1a42b56020240ab0c39f8bbaf070152ac3abc1fe6710e377a03da1a61cd70a90ed202070d15e02299fa3446f78393fd895406544685c988d6fc99c0b3d5f5d)
(k 7 9 0x21c29f6925747389ffae2a8a9b627f9b6c2d2021fded021a604cfa76fe4988c2009083831df0cc01bc98f78093f024c52457ac94c6757886ac04531f634ce0c6ed1e53bd5d0970e5d04ffd70ac54db13fcdb61690110e5a28de988420e1a4fd))))
(br 171
(k 6 8 0x23136c0eca0ac045f0721184be298d15e8a57836420e03f6c5f05d7836426202cc42f0f17d1634f400c68344abdb343c1b4503)
(br 187
(k 7 10 0x2a87ab88709e1e7e5a4782a1eae121f9de8a056be15d703f0907e8a43fa5a0e46c455ff87598514420e1fd5749174492e81127e8681b51451443cc45d00deba2aaa581afa037a03c24535d0235d538d05d5daffc07fcfc243c0917f2368a62468364222d28af5f0b073d)
(br 145
(k 6 11 0xf50c8c02de9de7ac224892420e0281bcd3d2b804c3a490e8fb0db573dcd2d0d77a15c383fcc40550c6c218219c8da5836ab7a1ff036ae2192cab7bb65e908088707f84903fd7fe1b3d8d)
(br 154
(k 5 8 0x2adacae249e8824967004496701ea1a3ec927e12292d)
(k 7 10 0x2bdf408c221c90841c2f50f7d8a2b03fa4383ff24040f45ff8a43e49f8108d808cd1b00dd55cce0c77c0194f7882020a4e400bbe407db0fea496810a9b3ae8422e9f8c4ce06c0d5c084ac4f87312f4ae25c389256021083968693f400437ec3e46c3f11bce049fb7e41fe060a6361fd338cc211f79c06f42119a3477c98236093f3dad))))))
(k 7 11 0x680602068043286b446cbd672111b3fb1e91f7aba06cb51a1a2024200c6a4821f5031740538838c6f5a41b148cb7a03c1c0f313daf07dbb0166e22ba2bc13da7e0841f65d072bc7e0bcd123af05333abf6bd749c07f85935fac09ea07faeb4584050fdbf25783fda21a6603c0f06968ffc0ff07f0baf1c41e958290992058dd131cf))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch481 : ClosedState 0 238 (0x40200100c000400000000000000000000000, 0x20000010072410480000000000000000000000000) :=
(br 137
(br 181
(br 153
(k 7 11 0x15da83ff992f43ae4daa645a9bd3d8e3081475c9a3afeb5807f9daf31a05de4ccb501ff3202bff07fe2f734bd1d76c0de46c27ae9e28d00ccad45507b010d1b093ed2e8b95e187b6341ff8f7e322f5e4794d8429e323a93f464f6f89)
(br 158
(k 6 11 0x19baa0aa24fc15d62929e0bf44721b48d8eabe3aabc54dc3aaf8ae754f1d4572405e1f2bdaf589785703fd146a929121e7d786f4be5a06cf2d24d83646e21549c5)
(br 160
(k 6 9 0x8d03278013b45c65321575c55bf0307f866ea832729eae2f8340df8d1c643f0dd14095f8902a0638c5472bf325a2f48d499b12407eb5464eac205e6c322fb0bd01372d79)
(br 152
(k 5 11 0x49550a603fc040acfd7a0ffbf1c68e3235f46d40c11b8aacc97f491b0c257b501fe57474f)
(br 162
(k 7 12 0x2f194f24800a7925d4438010b9297899a5614f18524645e8090f903fcaf4f253d524b7240083f57eb52d7449f07e015a2bfbdbd70199264b43ae49edbc71468026fdaffc331abae03b64d85e93479fec1b8fe41beb8081a86ea36f20075d36210841a16f9dbe6fedbf1903)
(k 6 12 0x5ec522924061bfc4f157224c9004bc0f9e74c837fe55ec5e7905fda0081a2bb7cabfd1dfc3da188c1b9521f25ec917190c23f0fc9fe2497f37b446066dfb4b0cc7fa449bc850e3f69754f55))))))
(br 127
(k 7 12 0x349dc00ed8c30f993551476b629e321e4b4046f6329eaa0b00be6bcbba656ae64a0a85fda30d89ef6315d42c0bf46c0075c6c9ef60bfaab47629208d4719b101fe05e3f919a35539801051ec367517e120a5a518c8a818153a8ea16058d8ea7f0ac1ff627205854750c2eaab9a0738a8a3167cdc0b5d1b7937c5d0159f6df7f0bff9939ad42c0b8290dac0b2f00c162f1ba33d)
(br 145
(br 171
(k 7 9 0x15c799a0a2b9478aaa3c71417e28a99a054bf168c168bf146cf4390abaa39c501b47de6904b4478391f121991f13c60157d1e2e0be8e0e478d60a2e00beeba0283c4a4cd8158f7bc7)
(k 7 13 0x2cba0201fe661253c0405808ffd1c638b806643dcf5245b1205ac402c6cf40b3346d8e5a58a1ccd588498a2d1b07f8570b588ffd1c02adfd492c53d5c62a49e2c51b3db5124f73d31c6e5b120183daf6285cc9c808c1658a78575d1d320ff31cb5ec78a5f2058ff8a9ff3d0862f3c41fd24e29eda80ff01593170bd12ba9f0c217af073d99a3))
(br 91
(br 92
(k 7 10 0x12c21590d0b849acad5df2460735993371628e1a24c55bb3d1a43dac59f6fede460c793796f24cf6fe7c1fa48be58aa93c4f0a94b780c256ef9194f5702cb41add734b17f0c8cdef1cfa8193ff796a5fa38ff9e848161255c5747969f80deb1d656935937092ae178bb937b795501)
(br 82
(k 6 9 0x46a70129ebf4fb083d8ffd7f22302b88c927c88f2d2b809f8121ec38d2348487b0fde15a1c28cf5dfe28dbc6f1ff07770aaf23996809623c826fcc75898eaa32028de79c9a34921)
(br 57
(k 6 9 0x4f93f4e1e4ac4602d2893239f0935d04ef8eb0ffa583d9323bf61016151ccbf119eb3ef5457005e4233d55014930f5ac5d7e1a5e41287236f21)
(k 7 13 0x1620a399e40bc9805eb5d4f124f37ec23f0322a550584f7f0590609efeaff23297b0567a029482d7c4f0feea493db1032eaf13c853490b5bfb46950193cbbd25bf6ff92086fc531f9b84beb0acd3371555b09c49fa07ef70ca48365a10492429f3d14daa64baa7f783d3f0b47a42165fc191561a30556f49064a45af608dc45d611258e0b38c927a42f31ff47))))
(br 82
(br 226
(k 7 10 0x3d0ae28ea560289b1505d232973c5027e8c8a832e60a32fea54645feaafef662811ba9c9589273154727aff6226454398329eebde0658afef102a5fb018a727e96babc82a3998a2a0fd315e47555a3c9)
(br 217
(k 7 12 0x2e9bfa28ccc3be3aeb78f200b480e424c80b1eba6388f7937f46efcffa3b886d683171d405a303d393fba92439b7d1d88862b132dfd3fe85c6c0bcc8525a1ad0c0adef60f91e479811e4fe19ed17ef24f92bd6a3cb7e7d40b5d5e424bcbf9323abc87f4ffa3c5e44f2a82fb79a36fc9124191fdd53c5f8d9e946518d9edcc4f073a67b623ff)
(br 208
(k 7 12 0x710bfc4705f22ff1a57fa6e2c4e6d28601d7fa0a378309cebafe402e3ca958431b28cff6220ce71d9f6149c487431cc14610141c292671c04aeec0db7cb1871cda50c5f05037de184a4e4ac1f206ca41b27d88ffc1846c0ceb8e64f6975ef3c461757918af207e42a0fda3c9)
(k 6 9 0x17ddc1c03323f8c92fe9c44f6975ef1d407c8a89f6209ed25627b3ec11e280e57778e720a9d475066ef1c7f788156175c9790e44f050f38e58816ec3f27f2c41529c57b))))
(br 73
(br 199
(k 7 10 0x994f032e6065cc119f9eba96a1fcca499a4cbaa7f789e03fc643f27da807f94846225b9902b53c76f39075550a948296f4f7b0a63f94ccc2e420b9bf63b9bf6520ff016d63a948ee17bbf49901c60f58bbb9276b5f9194f79)
(br 217
(k 7 10 0xeeb50dc5c0bb083243dadb0c26e2b03326b12f18456589783f4049b8ada45312918882fbf0249f8ffe64076f27124e6589cc7fe02178145d6c0668d3c1705dcc4dd1b7bc87f7951a54562f3d33)
(k 7 10 0x589cc52398c81dc1d1ca4278b8c802bd9493c7ff320a8493aaa8322a5202a52f6a3730121787f4c919a31541c8dfa3252f69ede13fbc279b9cab849648ab1c370b38e5fe0c3938e05fb8ee63202e32e62da48d8932ddf8471900a0e2d8b83f45bed4f2979)))
(br 199
(k 6 10 0x2640400cc9bc4fb5013326f27c899156ec04ffa5a9bccfbc612c44b198c82ac79909eaf6a020957fa63959b9c830889c41c2f088a56133af2d414aecffa33770179)
(k 7 12 0x2bbf03fbfa3273ace2c2045dc5bbf0b41f60b60fd79169985b25ed03fa2d8c82179ed2fc5b07d97fdadfd5fd9322ec6c0fe94bc8223cddb7f4ffa2feec3902ad8ffc3253ebc03213af0412aaca562648aad8a32515cf3d6aa8e02538a70ffad94e2aeb11ca3c90ffd4c5b2537))))))))
(br 143
(br 186
(br 168
(br 60
(k 7 13 0xe20f7143418a8a22b7e75d9a0090c13c1696b07a4fb7e75cb1690d07f90d3eb8b099a1f93401eb0ff26113fc07895edb117fadb4868b10d0525a9e86e284ff7d712316c8f018f4628093fc9f6fceb8297505e69c5642fd)
(br 86
(k 6 9 0x6e2282d1321e243d4547069598a231b9be2fb7d00301448022ca3a287f400ac9b8b27f05987032d3f43)
(br 73
(k 6 9 0x8e0b370e382164056cdf008a67e1a248f424858927b5a124fd0e261625fb15fe0f9c326e543c87454723)
(k 7 12 0x629013bf033b4860d3f5ff871310580907d81a027e920ff68e0b4510ce1008dfeb4719fd640f09f91c38712cc08a747138a75b012b0d6a50fe803ec5fe3fc808024eb600d380d2d80aca1847a7045030580ac9b90e4d24e24278d0ce3fc868dd820945fe0d17e9fded5b0123db))))
(br 160
(br 165
(k 6 12 0x4927e4c61059084719004941b0e0dc1ba3ea8e8f127e8351252c1024c65a58443829fd35487c1e7e314eb1c3532286aed928872b3d2d)
(br 171
(k 6 9 0x3bd25361bf5140b754160a05a184937e88a3d77ecbfdac069880f310fb76bb3632016ec5d80868169080a197e168de174bfa337736454789)
(k 7 12 0x7eba71cd87b0e0adc2521d0712321e28acf5d40c8470706ea80fe94e29d4542b0acfbaaaa04c9c389fef14f47d137aaf10fc83f3fd87e8f8a0fd1c9c752424822a383754ea060af543c54248683d1243a7fc87cb0818cdb481331110dc076c740fc4714112393812072b3d2d)))
(br 152
(k 6 8 0x4398a82260ac821e5a3780c0057fefe32aa21dfc47f70d045315b5c41c32d02dd4f42b058ba0143da8872b08287ad0b3d4f)
(br 180
(br 154
(k 6 7 0x35504f46aa3d0474f10e887273d4905fa9f02d9cd505fd410b3d7904e01f3aeff3601baa5621c920f9271915)
(k 7 11 0x92031240fc25259c15a4a7948e2270261ff04cc4acf421c4e3c92102ff8a3fa3ff1203a938bea20899e82b13e282b07c9d415fe26478b0e066f489499b2909ca727e83401004ac43ed9389818a97a6689f5af55d0213d0c936499092a382d3743890f40321c5ff8a8c8435908859eb3717f93f405271742a21fb42ff2ea390c8c1e88504c18783130b))
(k 7 10 0x18a8197f06424b0948a87f90c46bac8a8ba7f906779690a8bfc9fa178a032523d750020a27e80a755d0f6247902b053d2d451504f13d1cbf66e0de248a860591587ca2b5cc14f050b0640aeabc80f935c0f91505607ca182b87c82c0f923672d0fcd)))))
(br 181
(br 165
(k 7 12 0x45af006a384ed808ba7e0c847456fe802269a17447074501c8a0166fd472c41682baff967e80e1651d82bb36136048a05e9a114100bf54d7fe4537e83d535aa0a3ae83a5aa080c98691e8e8a6ba05fa8e090167b829a04b04fc61389120a0bf44961470703a456d848090847131ce3211c244c0416227da82c106907d86804196147b50041a0c92493b5478987)
(br 158
(k 6 7 0x2fc531de41748c970c3f4d98e2080f0c84743c9ffcc567c8f22089e19e853384b24a8e3ab081e97ae8dd822fd1b)
(br 116
(k 4 7 0x66b0cf43c1f5241e251d114c3493dc7)
(br 179
(k 6 9 0x9aa855c77921cf45884d9c3f0077e3044cfc057fe01fa63b09fa48422d43ff0f58b39da0d2250d826087f6109473f873044207d976ba09adfb184851c1c21cbadfb10a3c48921d3f9b1b)
(k 7 10 0x19a5a3ce383d2d0361e3d05e362fd07c9380f0303d240784804b458bc50586308c58f951b1307a5a8fb1547a0d30e5d0d04c069c239246c1251c6c3c1b06c00fb405563fe260d83ff0863fe927a460f93f)))))
(br 171
(br 116
(k 6 8 0x3fe1898587dd530c971c0568b9a0cf92141c33d0f2542266c338faa01692192504c311b81d14f7143f878c56d99d1c3d8945cd15)
(k 7 11 0x2f17e8783dcd453241a450348b8e179874e339187809920851c47f51f271c77eae864e38628ae4c7ed1c3424cc49b210f5751c0312006021c402374f2a3355586224254707e8d9185e2fd0f190eb926ae38cdf1228cdf10cbfaaa782333f7b404b8b1a62bff69bb0423ef0c12f6919822fd0f08d066399fa8e092028e6f121258449127245fa239182fd0fe4938e4683147bba75d0b))
(br 191
(k 7 11 0x3d0b0c8ce334fe0f902d14f407f48232aa9223ec2103d598715584c4ce321c5040f1d047867a16ea0bc5fa1099c11c5f6926781e8f0e623207853078966127ea3ae858d8238bf46c1382f590bf12246cc76686d4c7f202d8fe26491f8f87aa0ba17e235724130bc305fa07e8d92852490db348f1ee183249c9754f)
(k 5 7 0x1e8219c0fbb4101e3a025a0b71d3cc305336fe025125a0260f93dc54115)))))
(br 149
(br 116
(br 101
(k 6 9 0x47013445b01df1e40b47c81347caffc170cdff6057451f2320264a03b6d211c042e0e01eb62fd38afc17e87b062e11e641fa0c080b584777039c30f05c556c077127)
(br 95
(k 5 8 0xf20524421209c8d7e05f77cbbfce6d21a661697e3203d7f63a3e898ed35ad9926b0d9901)
(br 65
(k 7 10 0x124c4490101ebc9586998690d1a4c4131f47404238983cbfc0105d766df19cccc0373cc41700f95de786999580d470719019e7e88c9bc3a12096d21a071f4ef3d074245c691ff4de473112c860fe81e4e474ffa06bb9fe4135b016b)
(br 59
(k 6 9 0x12c5c1a6fc9fa22eba18450961330242e13b88387399066fc8a0f6392d51ada3fc6883fc7945490b7ea6d82b5be70d079327945d701)
(k 7 10 0xbb88380b7d2fcf4593097eb613b88a9888e05de6fc3c9bf6bff05c1ff6b1e4920a9e75f6e64044ca28d14103da2e638a29886b170122e860b88a12c26616d7fe29048f204cf3b6aff10c3fa0f77b094bf6c4d6d1fe02ba3b6710db45991ff57e8605e646bbf5bd70193)))))
(br 134
(br 108
(k 6 11 0x33bf21c2651855145d321141e8610842260d8262a8a815b01004460082a221bc1f200f099c08a317c361d003b6672fb67c85fe5f8568e46fb404ff6260f3f)
(k 7 13 0x47c8f61a2a4a85fb163e18034775901f54327eef85e58b1c3f2d603426e783fbbe4c80d693f17f8660f164a61989807c9c94c3fb453811a40983e45436548c1d2046481391a4fcc30cf91c87ebcc83406e1801d703486551cdc08f4626cf904c7b80b0eb454bc3300925b4899fa64266b65435964049673ea249140e43c04640d9979431b))
(br 152
(br 186
(k 7 12 0x3485a48c6c0ff9d7011b07175ab1c40b6f48fae0236462a8fc6b82dd7291b2a80a1ca8331304b23009ad93f4ff2099197ec6ca30ebae26aa0217ed7cac03f97b8313058f42d0669fa7f89d58b237408263890e0ff003b6affd7231bc3)
(k 7 13 0xa30fe42d0f1b30c2d10c4deeac03c8c6c7518423a9918dd683655a307c8349991b2ff17f8662ad6956f65ff03d2307d81a622fd4cccff6156d20715675f71cfd4ff6360add556aa02258c40ee203f2aa0fe4ad7514c3c6c4d83dec4d90d92375b568e3201fec9cf04cfc3d370b0563d388fe413e27dec7f2270787562b49fa81755f))
(br 170
(br 148
(k 6 8 0xe64cbd44acc97c35e41185bda2a0a86801738ae88951505bc80c8db98a79926655862a0fdad)
(br 180
(k 7 12 0x1c25b0a70113ad802204056c0996a6444fcac06dd809b7d6ce4b406efcc80227f472369908e020d9f17f9322c8bfcab0fc9f9917fadca94659cd11fe518e5ac9d0c069f84e20784ff5c385641a721c2b20d39ad1538813ab10e023861cfce2363b51fe4eaff1e4389cab604710f11c561adfb23)
(k 7 10 0x9d6c1a668b20546c8eb40348c6cd1cd391a2b209d7fe034549fa09d5ad855d386c4c1e8ff7b4316c7b032aa13434fc01268bff55b4ad8e23f084064c6c8c04eadec164e4047e991b164136b5582ebb166646e4d0e544ad68861481fef5d7fe2602721332776e151843a7c8f4205678454e71c7905901e1810784caa80e8e685a3305a4fd5b01f2330e56c4c53adc08e7210d5f2b)))
(br 179
(br 35
(br 113
(k 6 8 0x360681e0d23c307e260f06958470d1544e8c1b01a47862f7b07e360abd407ffbe4836152fad)
(br 97
(k 5 7 0xad7cbf272fc127e0d8d7ad15004423f0d05ef61e8fb18fead1068562f0f41)
(k 7 11 0xa67b1568f5c0787c83d04e89887e074681a4ce89891a0341c7d8dd716c2f0f068bfb46e898dd8d1713442f0f4721410fc0e31324fb1a0c5347d8dbb0ac9605df5c40747214935c3a056b6041d16878f6211f868620745c8fae17f6188bec4c7fb0e9faffc0d003e4556e04538a86e48aafa0695a488e16fb7d42b0d30c562f0f4101)))
(br 53
(k 7 10 0x5cccbf21c1fe020a5e417ac8968c137b4045333f503fed0111cceb6042ffc042923c387e2133130f62a0560fd0622ef63a360c5cc52470a67e66260bec17da0884e60c43abff0c504042133790f051ddcd82aefd1a09882a4101002622133d1)
(br 62
(br 154
(k 5 8 0x238681a5fb7b43156f605f286085a48c6e540a939787b0393fe4e08f54f7561bc3)
(k 7 12 0xbcf25f8cc1fa367a3275c876d978a8a3150aa5213fe722bea043ca83f4f46d46134ff25f15ad8130cf6539ec7a362f83907c9e8f6ab4628c1f2618bf6a728c1f20fd04fddf0dbd8a86856df0ccf46181f27bdf07bdf7d7115d10619f41f2722a09a5f5a9510ead169f41f272360fd36660f4a4ab0f4603983c35f1ee3f930c5a7d391b20c7321157b13))
(k 7 12 0x665fd9bc791f71c528ef5025f13df571c43a38cc6c0ae1833169f41f2366a82f1ce4c30cc6e8c4c0d8bec4091fb8f7230bf5e44315b0ce43c331082a0b0d859d5c3df388ab460041fe06e34c4a30049a2b1b21efd12fcd715524e6423f0fccc06c546b40e3be82e59c98d002423f87ad))))
(br 62
(br 206
(k 7 12 0x1681a52129e9ec4ce887e64cc86872326afd4991f4e434a43f3c6644c959c9e8d87b02367d83e59f21a158273d2f53a30e546f50041b649f8462b64cc86873ccd1e8892a3450bf622a676c6f871338627e64db39d71b1b609991cea8390bf733864c979681b799b07d71eba3ecbe03647ae6d8260e65eeb45412aac6c072b5d72fd8d9b815272f0f)
(k 7 11 0xa4291e84d54951867a1482343159f44c1f272362f8992fd8ab6dccead68c32fda1c131246c1f2722a0e434a6d510c5605d7e56a62284c544a8d8560aa1e19ef921a0f90540acc958f1133f2fa303a2af5055548ad126415619f43f20a8e46c34132bfd0fcaac2f05fb7ae4e2a0544e0f90f507c808027f321aeafb431ae02fa723609cafb435f137b))
(k 7 12 0x3cdf86b1102ef28602331be1c28e65e433f50044733ad810198d91ca806d4c1f27e992f02fb7b1ee545e05d7fd613672991b696fc97e03ff8c2e4fccf6a187b1ed7fe0276cf87e66fa2602c1fe4d0f66407f85f4600a6cbff0cc3faf6268a001afeb5d18013909a6201251bd1)))))))
(br 152
(br 119
(br 116
(k 5 7 0x8ac30d60209aea08f7751c4fe82e6064675d4d0341c02d65245a62a2268c40e333d)
(br 158
(k 5 7 0x1cc64261c9e82d510b27ff1c9ebf81989098a21b0f291cca243026d22f33f5)
(br 95
(br 186
(k 6 8 0xff614ae801430559fec4da48ccc568267fb3d1fdeaad2d0c4a61c2d0016b2ebbf43fe11b88112b3141)
(br 200
(k 6 9 0x28a48a25afe750a61a01288a601ef07e8220129ca8690107bdaba0f54e4c41248537f73211cc531b0362b533dad0a70e23aea89180127f80693fdfd542353a3)
(k 7 12 0x146079480ff21c7f5d6f490044d44c3968009761fe099083d1393ef092fe40975d5441ed68ba1cc4e4c2aa490f78ba01f967da9f78751bada7c919de21d45de463f94c5b4f2a06c4c528f168aa218dc4636fef60d8497f55a319)))
(k 6 10 0x5a8a21cff60d96898362d0b5775d0b4048dc428989ec5116f58a33117d8825e168aa2618944a61c05f6ce0d954bc209029fd1b2a988985ee6020bbbe2d0045f6462f7119))))
(br 113
(br 186
(k 7 10 0x1120b28f029a24c8f4e2e0d04c3083ff2a30c0eb9a52c2fe8238e0680d3f2de1c196a044fcf44b0f954301a8e0085bae1ff0325a620c8234f90269ff1687fc0051cb5a45fe00161e16b0f4471c11d3ca35f17832b01347c3007140107e8962ca38560b3f8312c07da251c5fa23c0cb3879681e0351c590b194f6923)
(br 166
(k 5 7 0x2c64be0d8b6560d82c8c7f2a6047131b164021484d1d5465fc4317cac4fc975)
(k 7 13 0x4f324b27e1e81fa1eca85fa9a058ac0d43610ea0b4b01e9e078ca381a83349f918262a826368e16924248f434c21246c7a460f902636047da3f9219e8c9f8a23f8bb26419f9e858c34930cb4eabe02c0b1fca980fd016a64617e87846d7064308c96b4baa7d695655a58364f2f124238c97cb44f2f898aa3f2fb7a19560b6ac64164f237b)))
(br 101
(br 179
(k 6 11 0x5b1f87a0bf575a23ac0e48e20051c01d14d03f1b2a89855ad7334545a4239f85fa00b488ee2ba460bab20bfa17a6223249a76b49fad9b80f57c8bad10f43ddc5b3f05)
(k 7 10 0x1300a26be1541b7b13490267202dac0b1bad3d01fe27ce4058786ebe0fb02c9a2e49139b05d0f3d0ba7a248f5dc7fe0f4fc8ed14d00ff730ba7e7b6a2f8e76a06cdc0a92174fc2911198929f473d13ef0361cbb8fd6da201e0e07b5a388a22a388e01d14dd70e692399e8ffc1b0146ebe49132d))
(br 95
(br 167
(k 7 9 0xe43c8323c48667fd0bfc4906632493fd9ea398c8897349211eabe19c243c92084c406af83ccc666da4209cc04c4a498844a487fc12e250c840417fd44c0c59fa7fb2fc8406b48c66c64cdac24ac84212014d)
(br 185
(k 6 9 0x230f0cec12f9bc4ce47304c3c1cc448226de0d94525fc491983ad1d448d754c7337811ce4ad3c159caf843391b138f)
(br 179
(k 7 12 0xc4cdac23c794d740983ec305a44c1387f8080d0c59fad60df0ff1369330721a3ad2c8e3327f5fc0dbfc782b591c2eeeb23535d3fd89e09e731e09a9a095a7b14482de92026661fd249a775d44f78a67b86dfeb47f7b732113c608988eba2a8f40b23a799affc1c89a087553145fc44b48bc8c17bfb08137f7b7393)
(br 53
(k 6 8 0x1f212b513083463a948555ff93ee626de1c8161e5a8e71236268ba14e25fc7f0f07cba8fe2999a7c7f73133d)
(br 65
(k 6 8 0xf03ff6d91d244c6d9068c73131543f93fefb6e62ea0a4b791204a68531b44ae88909016feb2536b3d)
(k 7 11 0x1bc4c0ff44d25a436d244c249676c53296f14cf57400b59345a8669f6f131bc7313496908cfe0f48d4c17a583ddb238f5d87f8720bfc4d12199cc0798a4b58497f4794d745f0555ff9cc4dbc31575bc1b2a89a489a29ae9e9fec1ced40dfa737f613da4898497f2f9463fb083e5bc185342429ac98574f6bf61ff))))))
(br 167
(k 7 12 0xe2220109b0f2283a393f7e3ff0361e26c253e4d9caf8987fc999cc73290cfd40173c8e633639867ea33cce6da4310148e6623809586605ccf3cee2066d1c1c641188a8e014f1241e0a028dc86be01f6b609039455b11424030ff0e2027fb17c0243ea01ebfe414ffe7f90373c00a18015947377f10c69b5a241400a0fb81710e20a1a01f6b63747070ce1e491a6b6375f099b4d)
(k 7 12 0x471b2a8ff60df1812554f3d47a3d818ae8064c60e3909c89a084714f4484d129ae81e608c1689c9ec3cc15f2137c470b5d139b0211729e8821d15100a9eef0dfa4127bd89a4817e802462f05f78ba02e0d687f137b73))))))
(br 134
(br 154
(k 7 12 0x1c40fd4d053585a0c8b404a648c050d38bd8a83705415ece5fc29f88540bec8c579682e6932050061c02919fe1958370e48dec0f7ea9b07c8a72a461f9b87e8611c4fad871f958c87b2fea5438ca81a6e08d1cac3943db19f2394b2d1b)
(br 153
(br 119
(k 7 12 0x1862f2d4179ec6c64041b0198d83f466b4a20ebea0fe335a0fd1b2322425e2837861af61bcdfa24ceaa60f9a33f1da82db2249b765f85a0ff36c3dba834b4fc06641af571c06e980233597508901991505)
(k 7 11 0x15231bbd8c7d5035eddc4317d8365e3d8f6320086332363d56c050386a6968366281437d1f0ba81a3ab7bd8f61b05f59a31ec3624b4066360fd31cdb53e46c8c750a82d68363f87f231b3fdb347f17fbd8c8051ace12b597506f991eaffc0d890feb2536ba30b611846421acf9086b2fe3dba8df79f840976657fe1ecdc46320d8364640a0c47860a82ad87e2f032260105338d))
(br 147
(k 7 11 0x7fc32047fc375039238721dd487190ff863f95968d8870e49fa1fa1f0dd41fe8c727e26cfd0eea4c8e4b46c00fb479b3f0393aad9fec2f8bcdc683923877b1302b9b3f4382b27eb14a3c300da3316b4fc6c64394a90e43a7fc4dd6ede28fe1375b8a24bfed89f67ea1d3ff86086b40fe56b51f2365a1d6726fb89187e46c988a9a6e6f89923c5057b15)
(k 6 8 0xbbe3ab58057b1e46a97f53cbe6a85414b51413c6fc4052d002968a81682c0bae282d150667e87752b5f3d))))
(br 158
(br 116
(br 119
(k 6 10 0xba830dc590104c26aca28a5751c0f4482a8a07fc139301430baf2618f42a26662fc6e0f43e942e898ce8ab29a02eed1304d14bab2098e6ba4537211ac2eac9b859cd4b61c1)
(br 101
(k 6 9 0x790dc0292268426e7ba22289a92271184f9e2c9f84e1291aea381717e8358bd3ac82e92809186b0f2733)
(br 95
(k 5 7 0x8c80143991240f392ca6c359c854b232fe08e92120105f390f332d)
(k 7 10 0x663a68cc869330c60c0f3ffe7833d12286959345e4331fefd44568cd9283f5403a380f3fd00e8eafd3710c04e6e8b3c2c92bd4013fd80f099bd50862c9e51c0469a588ab2126e2ed74e62e8130104d761feff90ce12e3ec04735d3fd98239b06ec892e9e78c2cb084c5c7335525fc840483ec7f3045c840f03f06ecbb5d9b194d))))
(br 71
(br 73
(k 6 9 0xf6341ebedd81ee2898e64f338fc64cf2109c75a991abf4cca71344e9617fc532f0bf4e2461b817ea6a591a46afd12d1a09a294c8411a3e5c22fb47)
(br 127
(k 6 8 0xdc040f1e4cfe738864f63426dbfa4dcce684e4b0f664c50ccfff3c0e50f341192e18a27fc9d5314c5cd0c84e7a0f372d)
(br 145
(k 6 10 0x10c0b7350c51de97ea88e3111cb4dc0dfa83dcf0f4be1c1e97c69fec1d0f4254b1184e4b11896661ea3cfff3c4d8cc875baa0b57a224737c5)
(br 154
(k 5 8 0x7b11879438b7543fbc8e4dc0de9ce4f619bb48cfe1f208c233f043de6f862f19)
(k 7 11 0x323a054fc9e7a0b495c6278c9867afe10f9e109b8194f1e9f888028613c643a67ea1684f195eea8426ef22b5465e7d0bc1fe44e5e665ea1ea89b430ff67a11c1f633193f0640c8f6ff957e80a7cdc2117a8623844dc7e021f83d3f11870bc0c97ea8233d3f33ed07a5e7d047bd2f80a7cdc0cda45e327e2ff13)))))
(br 170
(br 44
(k 7 10 0x11d75823261892526190c67ea198ff6990cd4c640f0cfd4b407e385a16a8e6b1587367e649aa089fa18299ff683f478914d748e1c08f0c4c1e1b81680ac8dd0c4b1be0c4838dd94c8c0b94f048e6ec95dbd)
(k 7 11 0x98333fd969f8270e44de80f68b49c471c51c59e19844ff0c8c871fe435c483cbd33f4133fd8f70fea2cbf9fa19821acfd8312d1c907b0e148f4277a03da4e21e8e37b8a38912dfbc3231645923a69b8131fe46f7a165fc2cbfa68d60f93f430d1194f0e8f25ec494e4c980b8c5669c03da48909f692fff6a38d2227e468ff))
(br 179
(br 53
(k 7 11 0x18889c10c575c4011ba18893d3984c84c92240b998c74f4713d530f04178995a7f3d5d871124de88821208d0c11a19fe4075401372ec0f26f4484ed01c113c397a9e50423a788e2736735d4d00ff0983c07fa6f47547d0857e46ba6882be5669444de3421d7f6260cc4fd4520050c16784415fdae88cc95a119ca8d4c11ae83c37138d026669ed3d7f64d9cd34adc97f3f)
(br 44
(k 7 9 0x4ba0cc475d6167e86626584e2bb3605d7484317a8baf57fc8475d67e8c101210fb7621988a3c713ce5766d3401004ff603cccb41748ccd4c33f47fb4daecc9f851979ef86267685fa390f05dcdea8fd1d831208d4c21175d87)
(k 7 10 0x10e2599842004ff63450468c3e52485341307833692ce8c6856faa1817f70461e8967da3c3ea82610a695b0e43e184210a6bee081e2344d04023484c1e661fc248e048128e26087da461e89873f)))
(br 188
(br 53
(k 6 10 0x99ef7813252f95af50dc568daebc9e871899297e6c5f114267bdf1a17c4c07fa8c33ad2b5ea7fb06febfd184fbcf61c4505df57379066ba89229e8663ca08333def0547aff913bd)
(k 7 11 0x262d0e66d24098ba21f5ef3d3f0add52519c679b09a495a084cfd4f61c26f0c5a1a4fa721c8a8bfc67054fd83da260a51c3f4312f0624490e66c33f5450f5ea09cd8b21f8e30e212330f782e109931fb5911936c2f21e4a4797a9244c7a72046b27225a35dbd))
(k 5 8 0x4d7c137a9e813253246ebe05f5a360cc6fd4371acad1b5d793d8d04ca30980fff53d87))))))
(br 140
(br 179
(br 113
(k 6 8 0x552b43c150bffad164120af6d1aa89836a32ec3f33ad3d01e9e02741af157b04e67c9e9fc01f282263d15a329)
(br 95
(k 7 11 0x398ba0543ccc0903ccc6b010a7c201e8332535b5d87fbfe409ccfd813b44ccc09c3fc041cd6e64a3535d3fd814d07b422475d06b2daa89899db7308226520203e47304dbc1efe06c473d235333930544f36c1b33737f1cd4c0f2d21)
(k 7 10 0x293987b150f1922a0f1685ff82a2ba355130843fda4c82ba027de8e667a5d8a39b5d09c208987a1e8e6652038b60209f3ccdcef44f1e8e71766cf537f45d17414f5509b5d00938264f7f0f0ef5d5b734d)))
(br 116
(k 6 9 0x1e07815c5779ec6862b0c54f41e734157b2709bcdaf2b19f2157f0f2d044e2948a879004b45724790945a7b150fbd)
(br 188
(k 6 10 0x2d1149445bd2b4c21e8568c185471a873d116f51f64e0a45b73bd02abf8541f226de146a61507c9e9f85e89aa9cc0576c360df7c68e65a037e2895dbd3d99)
(br 71
(k 7 11 0x5181ef6132e636c907f781513c3c9d33361281b250a9e85633ec0f97f02af64e1e5a03c9993266341ea3ec1ffa7c3f781b2707a37337a0364e39ccdebd8369927cd84a3d1fc9b4cbc9ec3cb61f2668523d3780a89de815876f07c93853169e9f804c06f5cc468d8e65a7b327fb)
(k 6 8 0x7a0f07a4e1ea7c384e3983e66f41509c3cfc1e9384e4dccde8a3533d87a5a7e0f6640f5bc9e1c04c0664997bbd026fe28cf54c290522adef67f267fb)))))
(br 116
(k 5 8 0x17e1ff4926eec15450e6e20e07e1ae62243f0d19e1fee67fb03c89730ff808e63d33)
(k 7 11 0x56bd4a328cfc1f215a7f024547da646386ca4e451948ad15c90ac3c568a8f443158790e53ce320f48c1e944fca429c93143f3983d0c01004013f1107e0f3100a19583f4c86e4a3fc0f63b0c4394a3802861c83f4730f3c64cf85d40db981a02b0d3923e70dd4131b2905f8041fa86361e3c8f4ab810e6025183f2590a9f80200bfe4cfd990dc95b)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch595 : ClosedState 0 238 (0x1000200100c000400000000000000000000000, 0x410072410480000000000000000000000000) :=
(br 82
(br 170
(br 60
(br 151
(k 7 12 0x1d6c01caa8cd4bf610d67e5fb0c7e45b03fe420b97a434e09fed2071095d840417f406e1c643f362651d0a72d2110f2ab67390f12489095d84945b1622dcfe48c2be78572dd5a73ff84a030b67f258a1f610abe447c99e2ff5b590859e2d96a6a376e05a8f9cf6a81903488dd3ca859333282dbd3280c3ff460d41d841fae8ba69332f4ca03070577)
(br 63
(br 86
(k 7 9 0xb117f81d17faa82d3b05bb6e71b42fed88bfe45df61d8ca1d55b7003a2076420a6f9ab28016d1d124517fe8744f2dc7707d8c91813be0cc8d893fc11c276c4f2c58b6e4210d383684ef8d8cbaa05aca0e3305d3)
(k 7 11 0x16b2c847e0b644aa1624ff0c5ad17fad96f4e427ff2306a16ad8bfc3558a3e487d89e6a4ff10e43c3ed340ff9a7b66a1ff5da128ff59eb62f90841d32d556edc1d92a441de5aad3ca83527f832e59a96c5f216eb6de8c87d9963fa70036577f8caee1d3505))
(br 173
(k 7 12 0x25f804ffa12aedb8651ffd3c32a7aabf89a9f1defc009ff4664376074d4215b006420a2e0ed55c63687f429368d83fc07fd21775f9984207cffaee020861e24438253cbe9adfb1843a135e42e8bfc3fe29d1f2198bfddc61145dc21c5d6c17fb0f6f78524fe8528fb17eb7da021bfeda3ab2589dc148ff47fd01910c30e4a4fb)
(br 195
(br 30
(k 7 13 0x8e1ff6db08570ff995dd3e11f6cee7e0381f820f809086a0028e09db612c4caee018a47702d8b380051c0709db0addd840ca9f6a126a60a6f3866012e9f8230f17b827602847db0133db6518ffcaec4863fe239621df3a69be0287fc26adcb5df09e7351eb620fc04ce52ee0ff)
(br 41
(k 6 9 0x8fb006611b652f8fe2686fc80a396865092e88e3284f39625895b04863fe148ec2bb127da785213caddfe19ca5244a358ee8f90105)
(k 7 12 0x30a1c00edcf89a00bbdf86b593f0062f95180f6e1aa9d468f914fda30bb9bffa665a9c0a0022ff77db4d86441db09285f02a9cec338c996c5649f6009b6c2774389a01bbdf8b10367066be30958cb6a03e08b76101c2eb603ce00974fe3fe0cab291b10cb22032907eca760ff)))
(k 7 10 0x23e44f77e98065f5929cc205910f2ca292513d4e328792d4f950fcbe5fb28ae510b4ed3d844f03ecab181197568c03308845201fd2d497f2fc02042e65fd7713495e4163fe06d94cf5f194ae3c96a783ff006f20accc0eeff77128ee020aaff19cbe30884b557fa7d942ebc83ff3cabfc0367050ca14abb097a5a9edfb)))))
(br 116
(br 56
(k 7 11 0xee5d35197a642579324cc88953fa02578fc6083f2fef7806444a9fd077073557e9b4818d79a642d60a396420e1ffcde250ffd4cb79695332c65a3e4ba65b5908420bfc1bc7629327ff6b3f59)
(k 7 11 0xd32a2fec3ef4c0bba6cf99517f433e72d3fa0660f94ae58bfd4c4d0eebb6e46488cf47f97f4d610809219112aff41ffd8a2ff0db6b6126abe5644d01f60d4b73c1c0ff43f07db4aff4af01c1217f83dbfe169240603825ff60b4ffe2ff0fcb593fc36c1cd4074d32ebc071340e12038045fe33c1c5169f16117c825312bc4266108921dd9facf913507d381))
(br 46
(k 7 13 0x2d80e6fdf8a201dd36b1703caa980e7700fbe535b0d39553176fdae1f62380eb62f93500701e546c6903aeef94c39da6b4af1968eaf955387dd38cfaf02f5f4e03af411d8c54b253b10123e69bf5b37002b612bb8024200859213f5d084ba30da88761194862412ad962bd21010053e1746ca2ce2eb0817f93fca658815b13fd8ab7a9fd213f6923)
(br 32
(k 7 14 0x5f93e4d6025346b0267847e7df5b0aab60bec35df827c8be424d77c5b042560ee7f169ffc84b66e8ff16ccf3517cc0d180933c0209bce0fb35848be60584611de1f6099bfed33ad984ac43a6802ef021327fd5b3759073a38be4040c5ad1c6daec3ec0119e7ff1df7dacba2ff5904721072e83fd1f37a7)
(br 144
(k 6 9 0x1224cbc95455156442181650a2a60bec7e00d78be428969bab82fb5382fb27d8a7408be46f8a2046e8ff204674f1fb59035c11b4772c3565a303becffb810476957a71519fa571d06b4eca2f961)
(br 200
(br 56
(k 7 10 0x15185548fbe2660406dae06554ce700f33021f8d6335e80d7817dca8016b03c08037a03b0a38be49907fc1283a640c7e2ff48ff5eac4039693397a67ff17fa0b455628f92640c90a3e9ca9b89f2995447f8c28f9256923)
(br 76
(k 6 8 0x1a4fff0d79c5783edb68ff0214fe8a80fb27faff406d9e9fd152bfe154fc029fd47c8cecf128be56c4d0876747351dc693f61df)
(k 7 10 0x11cd64bf42fb36d9e6e4c91cd56c2ff6bc153682a370fdffc9967854aa2ff5b1320e23a673cd60411c5f20be4dd6c1556cac4711c5f26bbe2aac45615595622ff01d62588aaca2ff15a3fcd11546aca2f981a306bbe1941887fdb68e09a120147e707ed201af0628e6a2f98161)))
(k 7 10 0x4709ff46613581d588d68cdf61810615717d861df3bb6cdb47f817db5d7c0817fa3e4dd6401b570c5ea797f417d832deccc3ec1fa15c541517c89e5689919791527e8bfac203e068f90b3be32d574e1f61df68e00dad4c1901ac8bfc031980ffab80c04168c82a06ca2f995a7)))))))
(br 114
(br 86
(k 7 9 0xfeaf12b5b70af8a57c85fe93fc17f8be41604696a836c3fcec69fb9b4168c3b00eca0a149955dfc629b55c07348d22be28bfc09d305914b0022a11c540c10bf85421e73b025eab2bf9ce211557a7)
(br 149
(k 6 9 0x33a7054ec038aab8538ab48a715070515c4b3b4d09907e8146ca708f4f2a03e48c20f9da4810705152540fd0a70102a1fd4a99b4821d70705915b)
(br 167
(k 7 9 0x10e6500435dfb29d887891a4d6025383ab82582eab3c1183e4024560414ed3400ab8538087666d2518edad946587af00ada03ff02b7004bd0719d390e466a8ef3fb01d3c03d380f0681e7051518a96629198a57cd386507fc00a5bbb4934470705915b)
(k 6 10 0x651755c13c2a57d18cb28ca00a32c62aafaa0a701089a72163155705452760b95c910334e2ab616e4612b8a38f94320f979a715af6587))))
(br 149
(br 162
(br 86
(k 6 9 0x1fbea65a499091be1223838470700ad2671f9773540fe80baa8a588171c32864650fe83f43501c17575c1df883ea39d80fd3cb78c823e758813be1fd07ca48e7810762f9a701)
(br 30
(k 7 12 0x8e6a1674c665b838419519848f21bc278c57f87f40bfaa8c663f2ee0175407f43f202eaa28b10290e39624883f403fa859118c83f7575c06e4fdd70d847aa324a87f4355b87e47e20f94910242022641fa07c80848d8c1fb620620fd9935c3)
(br 212
(k 7 10 0x1e4ad1b07e9ca3298d065427d899790fa32c60fd1e4832a12baa82198c82807416582093ec641fd630cca707798ffbb9aa0fe93e17104872cf13793e1fd790129fed1347e4223838b73527e9c5eb52408c843fa08c84fc6f8160410a386c1799a70d247ed235b01)
(k 7 12 0xfa2684f68b7090717c7f9e208cc47071bfce37091e41fd21c640521fb4f523418fcbb81656c9a129fed08e623f2690815db81424a7470701432ad9ba9c21d6c5f26a2e920a7d726427d8c9b68229f5dbf3ea43a3f685c3ba383ad84681064829fa72101))))
(br 154
(k 6 8 0x122ce2441fa4c962332a0972bae568641f20a366186a0569962a302a98d8a733ec1fb22d614c9502b7fc6c9911a8c0b224ff)
(k 7 11 0x14845b02bca9b3fc0fc8dfd11bd506df11e70ccc7900a0f941354ad6183f744cad63c87e05411cc5683f46f4407eb287e59f23680fda701fb461e83d2fdeb8280fc827dd397ec1431c4fb2fd828fb3fc350f55f26d017dade8994db4612cd48c0fc81693eca4bf60acf91b46a368b43d7d32a58022d00744caaf905682005df44736505d591)))
(br 135
(k 7 12 0x54cfb0541f27e0fd1a8a74f1f0f22a320a82811704b5344b3f0960f014546ca37ada07ede1043f2da21c3f232fe0b414a329b3fc2905a020a168c90ec6ff220c8a651c8a78787d0fc7d01192783f0105ad0649107ebde8cc62b6209eff907f6c48903fea25216ac40ff9492207e9232ad605f32a1fa1c8c9fe1e1246c4941064367d791557)
(br 93
(br 86
(k 6 10 0x9fe1f90aefa6555027a5abbe9964432ac49fe1aaaecaaa0cf0557c85f302a732c6bd8ab962ca9722fe1dc126a21f7be17cd39be0097caf9004146a4ff8115)
(br 131
(k 7 9 0xff8358fcef8ca32a28150521770b61f554c808a7dc1923ae1020aee0100405ed2fd8aa09462a9a8652fc7e77ca70668cc71ce8c04c1a9c5415dc9925884043f20b4140f6441704524882173a365ef)
(br 167
(k 7 12 0x5ebbedc1fa2f6dd4f2a26828ca0843f2bd18d969c31b28929a0b220d6dc0a0be48105410140205f2a7950f2ae6505412fd832ca98c145390808993b490fc8a89a651020d5fc5f200a5c894c21042ee6a4ff2f4cad6aff102328be467ca5c894c356984fb5319645ac329a865359127ff7812e05dcd57a5e8773565210920a9a1f9a3)
(k 5 7 0x1354610d380a909d95c150023322ca0a0284a8a82ab84b0644f9521056577))))
(br 86
(br 162
(k 7 11 0x6f03f6927f85f2936e46092129a01f6048360901eb27f8cf27f802bfd17cb4c08016905f217facd387e008486a17f88c6c00e58ca6a1a6f42b5f013ce0232a49d862090ac055d543f1aa05f77c2e825bcda2e8df04aec7fddc6fdf85da75906aca0509492045d0be45ddfa70141)
(br 178
(k 7 11 0xda76b1194573d24aa82b772c52435a580c88b11b0240cad24ff810533ec6d006c52e440cf9c6476570afaa3d432493b07cb2aaf781967da77c10b582197eb4a59aa0eb69024bb15901bd506d960f93b00f949b1075b49fe03483e4d4659465570ca92189241f2025cbf41f2d2cbaa76aa2045f20656927fc08299f63680d33fae7e376297221f9)
(k 6 8 0x1ce76af0da7682b2096daffb0d87e451be8ae3a53abcaeca51a9c360e8493b65f10fc876329246c651dd19b505543998cb45765056ee490d69602821a95c4b05ef91)))
(br 79
(br 191
(k 7 9 0x1ca6dcb0d32aca328d56558d38ee1ee589e5a0b22588bf607e821cb0be4b12c5ae9e544f32c84579692397ca0a1e0856caf27f8530fc8d2d66a01d2119cb0ca5a32e5b485d4d06b964232c85af952c0125a0adab10420b96354bfa2a83e410b493fc58b487e407e81f2b16b6583a3)
(k 6 8 0x4d2d01551a782ac70f620d68c2d0061c7c4914fd6eeba1630746d6ca17eee1da30aa33ae00f299e328ba331ff264ca920115cb))
(br 58
(k 5 7 0x15cf5fc162a6fe0a1e9105f605064e5650f4ec1f200f96f7fb1a3)
(k 7 11 0x5696107e26d67ca984d83590db46aa07ec4466582c882a6514c2be4dc56c4049baff4592583517fa9ae883534d01448a5eba0c89204045483312b0fc82b8325a9c26a58556458c497fa589582aba4d2302a7e65015d577054fd5c268ae58297ec2b0556448e282a43bfd882fb16496ba4d9501d83e7ac6a2b1fb2315daacb0f8129a0a20d7fa02804ac25ac906a69a2c86a96bb464ff)))))))))
(br 132
(br 114
(br 158
(k 6 9 0x1fc7ff2fdb141a714ec1de28bfd845900ec205a4fbe118715651c70d1c19b800ade4caf4993745120ae8f6ebb5de123)
(k 7 11 0xc211c155b012d09faa03e58a5a0ebd567d9188113c4bd5e162a3b0c889e2d8ec0405b6e0fd811ea30c4f091b18aab9221505415190106cd1384af96ac08a80fd68c8b1818a316eb70205467dc8f0918086922977849628c27fc8f09c3ab02c228f540aeaf081f2c53765))
(br 138
(k 7 12 0x2e7fc809240fc92a0e7608c04350705f611735dead31968b80d4bfe23fe06441fa05470e38551c64153bd5616507fee1fbf80132f78b82fd0707e653bc1fec79161b100163b105c02b606c1fa6a46995322d8ec0402ab60213e6ac7860fdb7ad1c235f503f1b0042a619dc7e7841d808bec5681fe27d8d86327e66df0cd41fa2b6441900107edbb1e1d8c0879154503)
(br 162
(br 66
(k 7 9 0x6518a6e17ed5f2c2189340b589198ab13704d3d0b171e2d557c85d47371aaaf9816141124169cb02023f05deb39026886193811344d812fdabe427db543c81fb5a460029aaf95bc0f08f118e540127dfa8ca5685b86c60fdb103)
(br 50
(k 6 9 0x2e2be69584011626617fd1d8604629ea7fb19500c030107e8162fd309b8063b0013b03d11857403e42f96fdf8ce0ef7c0c0400e4e0cb66fc206caef5030aec2ba4db123)
(br 98
(k 4 7 0x4198a07e8060f4925a039535b7)
(br 42
(k 6 9 0x2dcc200c0fdb730b18cf46185aa3208a6a0732308c2820365490af9018bf4c51b823b48be4af900c1f26ac34a0ba2e97fdbe8213ec0f903350062eb093f58a17694bf62fd0b)
(k 7 10 0xc27082ffb083e457ca0cb7626e001934c81db80e2388aaf908fe36e062fd0b68c0314b266647613500c1fa4fd6c4030b00c1600206d27fb1b70c23c81b487903934512216007d40f4405b38b177249e2910b615d23)))))
(k 7 11 0x6fd613b05fbcdc70ec348085c82cb4638d12d16130da6609e857892ea4a0892ce61b440c2c4d0575d011a2169ace1b8380bee4d5eca1185ac45cc11127a6f9320d3405d79df622e0bb7a490b675905fe082674b0b3ffa54910ba83350d6942c5fa19714590b0b52233acd8d1b5bf86ab7003010ce9a0180c7ec2c7098b1fb0b37591f))))
(br 97
(br 152
(br 154
(k 7 11 0x33829ca8db467b8a72a2fd14c8d1c4b06e5467231b68c04641729a543507e82e2fd10fef4621c5c8d3c2ff82ea30bf47f177accf5fe91a985807010032ffad8b8523f8bfa05e9c6dac03235305)
(br 127
(k 5 8 0x192455648aac6d150fcb091ace489b5d4048ef3c3d6bdf89315b503)
(br 145
(k 4 6 0x17221f245fc3282e44da5681fab50315)
(br 73
(k 6 10 0x46338086787350f4dec22f40e1fb38080e6a164bc3d0b28e1c5c7529c6f59156127d8164b0613d210f75c3085804651c3fbf0cf0f6b5a2f464a319d46441fb988276de4fd)
(k 7 14 0xfc338ffc0319bf00c8ba7c380ed43a05119297501f22aab0b2023a96584308bfc3e003cf1f9880565d5571fd0e153a33083e4010527d807cdf811dfddff5ec221d3c1d6300d94d40360812b63f01ad81)))))
(br 162
(br 127
(k 7 10 0x2c2dbc8280973d7e0a42761787a171a0fe0a2e046161e82c98dff11e93b0e584e0297e4eefb196dbbe6b98c04e5afc14cb5f93f38180bf5864473fb81fa060c22ea9805dde471bc843af7eb52565)
(br 145
(k 7 10 0xbd2f4b403d702ccb6a12816ea92b28e85a2b41fa0632da8768c0701c16fb81eb82507fda9d82d2f1d80bbb83527fa9d1d7c013b828185fcd18b2f948b34e5e3252b4e55b0365790aa17e816822e08facb2aff85ff2c90e09eb0254ba79a416100ada2aaf83802df1cbee005bfca0fdd702fd477903cb)
(br 154
(k 7 12 0x50da02e5e68b876bd001138c876be3b804155ff960e004bd9c2f95e4e762bc1401bd2d1e48e5388c041fcb65414bc941e48d460f935c6bf38c808467e08c1f215fe46f10d707e9e48d7f60bf5bf20bf6051c07ca548fb6f2704ac7ff5c1b0480800ad93ec979c0372a1907c84a4fb47df0503)
(br 73
(k 7 12 0xcbdf5b00b0212d3808e1a52d85fa05271960e6a014d452c98069c5c52e982fae24c5fe05216103f0b3d2d58cbb0f4431a015b54f7c0d48d9f60b0424a0a05816bfe1185ff35b7cbf96a194fad00ac2230bfe6a12a7f43bbb042331a0464bee0eb2123affbf80e670eb212325795377e8791909ef2160e50678c95bc0b92a7bcb28ee10465cc53962981cc2764fd)
(br 64
(k 7 12 0x1a8b60200d3825311a8068cc2308616904af326061864c0f96be16c94145fe8b60d407e1a512e9d18b62fd028efb2975d849c378c80c19cb0d68c128f2dedf27a38c2ca309f8254f14c4bce12ad8083e42ce5861cbc50069d7c9fa1a97c25050fc9c6100806be008288ebf5793bc86a010957c0a278dad)
(k 7 11 0x5f8af35830c24e6080d290e086fc46a60426b062fc9cc101a500726348249c8dbfabfb0024a0729434efb9fc404f3ebb083fc612fc145ed288c0457e7afc9c7fe014d43f0080169498587a0a467fd0d2425ea78c1a70103bce4f0517))))))
(br 182
(br 154
(k 7 12 0x6aebdf29c0a02a3fc0b8cf5c885f028033509c8c9fe05c1417232ffa3fdd6118d40879cd4bfe08c67ad4e0c23014462e00a5ff47f9a8758c8148d4ddf63a9e43f1b45a33ee5f04632028f82fd02a3fe4417551ee17cd185fa05535b03b2a17e817a75505fb22013ec9fbee33e69a8bf42c675f06a0e4e0d4cb910705d3)
(br 170
(k 7 9 0x52ff8308094e2f5a3680f45640297fc679448d4ddf65385f21445f228d1a980232e882ebab2b612c5caf5f8072d01a1cd604185b414cba2108c205f2fb429e5995dddfe184146165ef5dd3)
(k 7 11 0x6c7e650c8a707abaaf941fb841056d0b0af9610bb5e2eaa08c5c0963326009dabe58402ff619302abe565fc0504e4605832d846273441754354185fa052bad15b0567c82fd046421aa2b460c2c10915a24600c8427ff39a867af0d1218300e04d74c0fd4fb6d67c8038280babeebf9354270ba820acf9e15ba35304b070b696ce025380341a1f7a7466a4183d2aad9669ca335171f)))
(br 192
(br 52
(br 127
(k 5 8 0x16fc3ac96bd7e4e109880a6703c0cd40b14660859fcf414556517)
(k 7 12 0xf415ac84b62703fe90a991867af0ffa426a2bc6a961a5940b1d9307f3dcb0e828b8272303ff2d02d04d408d2c2cbe2e182579ffe94b62e4a8bf9a30761de6858bf4d5bf21e189466a6fe8af312acd41fe0d526160968d7c49d78a66aca05828b8038ffcd4328380ad265c98bf68ce070ca0e0156da4cb02c764c5dbf28a14a0610abc1c5b0b6bc94c417f247fc88f8d3a3533581))
(br 62
(k 7 10 0x36805d5017055d1f0042fd11402462e8292c8813aea040307fe3f63e0e89f82d74083b4132ae81dd32ca2ead185a272f994238105fa235d19516ac09c014707eb2c5e5a25a8c4f138bf5b4658385a4a763bf5c8211f619472d030f)
(br 32
(k 7 13 0x8505821846a1202c0c3a65d714a6b820b9086a0ff5d8203021082ed7411b41f0bc15dad065613b03a4a0ed1879257f05014650bf6acd5140b184b200a827a916b7f196ac05e4c8494018086a2e3fa202c7c950bf4642705ff17e9ac3ec00d38539d98c083e4e7ff0f)
(k 7 13 0x12d462bcc296160280baa3860402f781a82f787755ae8ca70456b05350b5305d38604d7466a3e259c2345852c01e88daba81059109c2702c0852a28d3a2c297461ac9d4e1385517614b0b2501f248af836c765ab29c423b04781312945c4f5e09c5f2911b4170fb350f))))
(br 62
(br 212
(k 7 11 0x8fbd56d1a2daaa27f4960a7945333e49e5f2d051e407e8417905031b13db43ce504f55412f1045206007442517eb688a31e886b89f677ebc8283ff1c6efd27fe541fa1e5b2203cb42d204a5a2060aa325f0fcb75)
(k 7 10 0x6a9b42cb6aa902a70bf4d12e82801a705c147c811184e2fdab14e17918052c1683f45241b68292c89a214808522e05b5a060fd05d3b4ffe2e96b21291ba86235808368c8ba58d4c3246547507ed389e2e938bf41283e44e4605b2a2507e86c07fe5a0fd06596539a0759f21b6d050f))
(k 7 12 0x52d171b6ac659102153230a7aa6a0759f6cf608b8580b9782e16034102cda3a2b4d4351ff84f05172d0488be6540705356fc87807f86533d78847fe6a017de3a2ae58aaf22e0166a0ff17c0b651fc145eff60fe0b4a0747d6405356fca28028795e4a6205f322530143cd60401938f20a03cb5fc4f06417052d910531966918f20a161a85fa596dd1))))))
(br 117
(br 135
(k 7 12 0x1a228c485841151220b620251407fb445989ef163ef46790b2d004890b04d21e3b13f05ca34d1bc023f02c9e9b630e05fa750f878051b0bf45426c38fc17ea782d492282b68450527d88f2d70bf416a6a885de84391afcfc3c97a9fd1b01eee3cdea58ad1d09013d404809ff479474d57)
(br 93
(k 7 10 0x3289aae029942682abbb81adb806f4238025fb5b58ab8f2171bcd5945f6108f2ca0d4142fd5717417ed2de858ee1dc054d09f7a658981350b8020a83f448fb8568c2fda52d0ec350bab6dc0056cc401210f00417ed282127c956626b021947fa2d9886573215dcb)
(br 79
(br 170
(k 6 9 0x53065ad02acabe41ab2e986e2308d34410d8a711f6a3e44adba9f4cd4540dde9942151842c70f6243831bc8dde87987650c4022feb57c1565cb5b)
(k 7 9 0x2d8c66a0a8284ff82af37ada1a98c2c16d682ac60abcb28b293029a22ae0fdc329682c54d45517c0a7ab7961e8b4351469e37b1d8c389e1179e4c6f211e45d6f776515a1690f5bce0ff1943b64d74d6fc32e28d13d0521cb410b6f1589960845facb227bb4d6216a602bc405fa166a6582c181b65b17f0dab6b1abef))
(k 7 11 0x1a66a17ccadb8cb01a70cb010041fb4edff29ca7530a3c6136b524deb22fe554e17f68cd6c403eefc5f8789323813710e3729a398812194aecb47770102c572383f02f6faabf4b1119640aee028c42b82f6848b14f0283ff23b442cf5340e83cdc048461fda02827444f719dd7aba9a5e82ddea5ab6dc0ed885e8fffb48eb61e04e88081e04e88b7875d317521))))
(br 127
(br 62
(br 101
(k 6 8 0x17d88242208026232ac5145c208aac59c26a08f40041faea107bc3c6c992646f98a0c180200a299ca50b947c263e2211503)
(br 81
(k 7 10 0xbc03fbcbd621ff30ff10a69684a213b016a296a9e2f220b49e2a4aca02484368c443de2f960d84b2206c3c1b7528c5f94bd75c092115df14c40b986c3c07e9b647bc3d45424750780b5641faf5d7151bb103)
(k 7 12 0xabb1d8cb052100d1534005f54d2f0840c05cb410b4990365a284f6913ed42aca2e0a7912f2645f601505df962e14c2e672f65a6ae81296d785e9a0e7de2f9652bbc992502b4a0a9283f4637782a76521686c7375094bf1355f2cbdf15f50331)))
(br 52
(k 7 12 0x17e5608c2a164a7643121622a06015040b014b4068ace9a05814672bc1f60290a09de2c534b415030172d14af1a485945c03f22cd06495945e7c02a68930b029d82d4d0e7df962e06e3b0baf25094997319e3b4d1348e422a06621884d5306aa531150309c454d6701e028bf47a8a03fa6b248a4c2a6e829f178d)
(br 57
(br 152
(k 5 6 0x11a4fe79ca33a7e3430c8b2ae84d5a8f71519033b)
(br 162
(k 7 9 0x5a0f484ec310303d213b01bbec0ee949361a704a0b02357f1351a9f0471acfb017ca2d102a53103cf195544d4684a01d2989df39ca2d4681e90b09d8234d186342cca06acfbd50c6639e06233e2213b03df)
(k 7 11 0x264910305f220a0a64594029a8c34e234bb6a674b0b00d56004149455058afd12c84ec3e03a02160a8f93bcfe1b7bf844de7194a70b1f04e160a1fd12c204909d9ffc17e80bd76129c7c6b8f89416455f2308ec0b9d52c7517dac83c02c88f85548803231df58780bc51f0d421235377d82fb02d4c05e2a447c050b99c061e3487465ef75d3f1)))
(br 47
(br 152
(k 6 9 0x197ae44541d8cd5bbc2d000b08ccfc6995d409a6e025a22c6b380fe8d8361e2b4642fd1e80901d71503)
(br 162
(k 7 13 0x6e1d8193b2f0072e4c119bae8025682188162d658197f05da5008ca7b2c882085814b4764f817e20c90e5b68760ec3b5ff85a240b21413d61234014696b3810859d829d875c4202ca4a3bec07f499109d808a547c8067c4ee974cc77c228090fe8f519413b31e703)
(k 7 13 0x370313b3d7f5583c36d18162d2cbadfd56c202e359c3b03b0ff80b2928190f0328c37338f84d658ca64cb560640c3c3b3280c974c26946c21ae07ec981585fc4d29c05d56452c8bac3c3e0425ff758787ddf6155843e0280cce1e07fcd202414cbde1d75d3f1)))
(br 152
(k 5 8 0xca1b6ac2a28aafbd844fc6995d42ffd745ace03c6c013681601f71503)
(br 162
(k 7 12 0x2f18c2c4f85c684691ac20c90a099cbc23586b42cb402cf5041042cf584ec0dc5c0cbf801194f619127c21578092b28820850420aaf38b82fd1079d22209eb0e58628d235df600a341df8885b77c4133ec310fe819313be703)
(br 182
(k 7 10 0x2ab09d8760b2a817db0bf893610ed35d56440c89223beb0f0d4ce031f05ff09f10918cf5878812ff8f86aa6efb1b4aa3de9c2c355327cba3e0289f19173380c3c195dfa1ff32ccbde1d75d3)
(k 7 12 0x134259f0174e620187429a080e9e34ab1a8ce2d4d092ac55059fd1f23cab43b2d87d845014f89a93313ff9560584afe8f90ff4a26989ffd1fe6586b1aafd0eccb121840b936500d375c15808350ff8bd2c6e42af9))))))))
(br 137
(br 62
(br 73
(k 6 9 0x6a2109e75247dc5f91a9c540494f515a9c770a315f12f65938104338a2a75cb350716478f59382ff14c5317fd1814d47502a8c7298e1c252f594b2649e0aa28256921a717)
(br 145
(k 6 10 0x11c11c6c42265e7b4540c4c8ec23d3bc8a9280812352bc04af00ffa37727c9464880a56028e0e5883a4c8768c41cb1a43509487ed37ee98072691791517)
(br 64
(k 6 11 0x1621541223a080908bf8d0422a08f5a27dbbe46c47093dced1599010317e6e029d491f70a809283fed7842123b47fdaff509f20869d1c0427c9567fd3507)
(k 7 10 0x2a120e6a2c5d4070d409a703128a80e2654c351503a30128ca70dba8bf990d85a069798721a725151708e023ab584701210877508f4e2a024a2bfc3fe826fc750f30e2a9e14e5f61d21c94bf53f4af1a79d1c041fe2e1e5ce2090815795aa78b8373f02a0ff21c429e2e121297e060b6fc5e34049081d07f83a9e2e01fe36730b44cebbc8a81887757b847a7152501edad))))
(br 67
(br 162
(br 91
(k 5 9 0x438477e18ddc19490dd7ede82125df21b2a8554c875b7dfa0a4ae823eb09610dc216107)
(br 145
(k 6 12 0x421fd01032341a4becba747c813d62c575640584058b6b45a80715e4941d076b42dcb01fd2d791700ffcb0dc01810ae1fd617907)
(br 73
(k 6 8 0x9b703549bf8d16e9e1fe8b37e02c21d6534f0ff57e024a042c34e04ffeb6115e9e2177e8c24fb8107)
(br 64
(k 6 9 0xc269d1801a75f29c0312d188cc20f9005c221002f24a12b08e10107b70d461128b276024fb00401ed1080200acb091a0125ad)
(k 7 10 0x184d305e0dbe6a0086a421b92821231b88749059a8b8108b842034e0258e92469291b080237a0846372535cd707e80137790321c093f2bc4fdb1080893bf1fc6b0817a1d3c49b08e8c817e83f4cfd0c29e1d372d124de1264232af377917edad)))))
(br 152
(k 6 8 0xfe83460fd2407eb7ba848f68f807e8e85bb0d6abbaa7845569df22fe18e44ad03751b0c61dc700ff09f6c7c61fda8d8c2493bab)
(br 182
(k 6 8 0x1b05d57cb0aa82e09feaf9610a75561597f05c0ea615a06be551f0bfe27f88961590bfe4ca9bbec2ee38aa5217dde49613bd375)
(k 7 11 0x162e00bad177fb70d605122a817e85a980ff81645460b1f28c370843e962ef0859283b1b3171eac6bbadfc1f0701c66bf87756c3123f8940605816896fce6946017b495562fd02cbeb435049ab613b4557c8058b9a80b9a93ec2531c162f5b6e01cdc6b028983f7))))
(br 162
(k 7 12 0x1645c356f0d453a3e584ec46df80443aa825210960dbc5c46df819550103a24c65bc8421af17edad01c21bf0c2e7252a80c08f2090382530aa809aa3caa8ba283b84afc20b7cfb0859610f2aa3bcd154e630dfba89223feee490c2af9a56f41218908b5e439a8a72f072bc9437ec1fe44a286a23bf615d)
(br 152
(k 5 7 0x410bf43ab78e83bd7645fcad2eba8d848b1ae861193bab)
(k 7 11 0x2acaa2f8e03f12aa162a85ca3531466a1a8b8f9461cabe96164a4898b8f5600974015a8437e108bd686a8a0356b0fc8bf8c73bab8957c912449180b07350df0e016ab5b6e154862455451783f702eabe585540b9184b57cb0889610b82f06b2fe05c5faa60181c5d2a8b8f8060bac38eb24094ddf64380c2a8b84badb705e24bf5d61d375f1)))))
(br 152
(k 7 9 0x646c54197f77b084d468b8feab05a9e3dd4c2ca3004a72a321e42820646d27dc086b8546526b403f30f461f90ec217ecbff7f0c55c66248d0a66242698bfe4aa9b587ba88a03e0937190101e32638767)
(k 7 13 0x1f82d458d07e4fb24ca2fe03cc422c681f0e2fd04492c38c8613115baa2fd41d311a8a4684b0f6e43c4c1fb82e673082e61551ff88198902587897911a4b5a2a160b514f108a55150fcb08a61705c5fa8203cc40643cc4bf603cc7c4ad1575cb14cce2515aea36861a88cba87810e321ed21098ba97ed6c0b2543c188cba8fe756110e1ecfe2658ce25791557))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch701 : ClosedState 0 238 (0x40000200100c000400000000000000000000000, 0x10410072410480000000000000000000000000) :=
(br 152
(br 135
(br 76
(br 108
(k 4 6 0x1a4e2323492ce29e6304733533f)
(br 113
(k 6 10 0x2a17f52a7225587d60d2d4021cb1aff495008727e0ab1b3edfc0bf415194709ed22b464540423b4854fc07fec17fc83e41afa8cb18d800504ec5a722546c953b63ab0a666430b)
(k 7 10 0x54193912a2f190ed8dfc2d018cc8a1f87fb64b9b1b004722ff9c41c8efdc194bf4ffe63530b05a660fc8463339b06495393bab0eb3f214684ff38982d14b014d30c4ddf11b36ee18eacbc3ad4ccc7f26c6c34fc3b05ea666110b5d)))
(br 96
(k 5 7 0x178dc9e1bb1ca82f11d2d346f0221d8d560b83)
(br 166
(k 6 10 0x110e56c390d1029a15868df4c2b530bc5607cbc112b910ace51fe4a8f12fe9585e2b530a92a6d0ff2832b39b701346fd4b1f39950a427ecd9781fa5b1b68111717cc61a56bf9)
(br 56
(k 7 10 0x544ff0d3830b2442a3e6e14c20fac88597848c19b9585e2b0ac867f91fc48a795c183f443e78344196b0d0c1c49fa1c4b60c5cace406888c60492c04bc319a8962e07cd6120b7395fc8fa580a1829aff46c151f3795)
(k 7 11 0x3ffbf85fc08473c3f2389f612260882d3c6faae0481089561f71836d20d0c2f9c434ac1d471890575a3a4fb06ec6fe0d97c9fa7f93c436b1bfc181a4082e1c41dfc3f06da4189fa8600ffafe4221a6fb893f47109fa169ffc211117ec360cace4ab0f8637f0fb680d3905fb391b558fe1b634b05c4b012f0966601ff394b01430fc5d438d802c10eea23aa597fc09151f3795b7)))))
(br 149
(br 147
(k 7 11 0x5ff06c379f4701b2330cad0f9b8082566eb46c6d095ad1b9b133f473900d8dfd4d455ca97fc044d26dbcfc230547c860d836ae0dcdca8af868e320ba340d234422e6617fc6bb856d1c0414cf10cfc0104fb392fd936f77a9064fbc3370b)
(br 168
(k 7 12 0x23826238c80908fcdc712b07e2380934842d80803e6561cffb48c03802d28e084214dbb838c8258083e44c140858c6410ad842e13f01abf210fe8985311da406b4e19181529ca8d2460a2bd73305b0b9fe455a7f48f8469cab5a1863b51253626199253632228029a0dd3445698d002929b21d7d1)
(k 7 11 0x2ba18c6190642427e8c60fd4107e71cf0474cbb09392b0de72630021a320cc6431bb8c786820dcffb27d80e328739cf146051904fb194105b435fc8bf9003db4e22721217f346b79f1f062820e4c34131cf0158ca0bd8e52c19098325a121c82c2f007d7cf4fe1b19980b8069ce4395386a010bafe5ec392343ab)))
(br 163
(br 138
(br 186
(k 6 10 0xc4cf0bc69341fc081117d8112105f68ff71830fd3696da03fdfb70fd1fe1700889581147f811311ac069d0c61858890bf6e2422fb0026947f9c422cf3f23)
(k 7 10 0x38e18bec962040911c32f0fc04e18a6fe5f4e059ee1fce181905e1c7ec9b1fd8c192f0fe19e78458cfe548c6317e82df527dfc43104ac1fca6c4fb2f06c27da0e18c8cff17f49b1fc9366bbfca86a110bc56e20ad0436964fb6305f2a578435fca6a360d7c433dc4fbc30b7b))
(br 144
(k 7 11 0x5a720a6981dc1bd8f63f92ffb58f63a86b8bfc7f20147f32af65ff3dc1bcabd8a80ca58280a0b4bf66f02002c3a75b9b89b4b0595391f0724fd0445ff2984fb17f40a17ef0ce60c2c1cabf93927e826eb7de8c0127fae5a177b21dae9b39832b)
(br 147
(k 7 10 0x9f470fef65ff0b42b836a7dcd909f8289f108952ffcd9fa1d3c21008e32d8d26cfc23e79ea3d21876307b2fe9b878f791af65fd0f52fe9be197fcc3530b15c0090b841797f8bfcef38cb441573ac2117d8429f3f33e1e6d1c43e098605219f8d37597f469824bfa226ba0c465fb370b39)
(k 7 9 0x9f0fe0f933ef3f07f87190830e208cb944f8c889f8a8f605fb8412ff94f0c254bfe53c34f28c0a07f2f65602bf8a9781602eb70c9f43827fcbf78682721364213f4d64fb392192a10e574ca64d89f67382366783642208437f9b631cabff25fe822d004c3418730c11439b391557))))
(br 170
(br 174
(k 5 8 0x3f059b8ac0fd3d81b5702216a24603736075105)
(k 7 12 0x281d0b8d91822560177c232b710710527e8f80ad6074bfa1b31c27a1c6e550c1b34b04be0a0297d8e560ae9cf606e6c15bffa63d814372b01f83e70dfcc7118142c232b47f8a20225fd37158a32b4e17f5cc65fcbd902219b828f96e4082b597fc02e9cdc561b8af3fc8372a0fd471e9c140d9bc19e78e8330b43866473f512107e477f0c351b70b112353))
(br 177
(br 72
(br 165
(k 5 8 0x723a0651d5e761227a2d2f0d76e13ecb40b39298e9f96a159783f3151bd)
(br 158
(k 5 6 0x11978620cb195d4461bd8e6ac430ff0c2ffb4ca61f371d)
(br 151
(k 6 9 0x5ec30917b27d85fb39056547c0f794fcae56728ec5afe0578e57d93ec72158bc1fa0a896cf3b95ab)
(k 7 11 0x1bc6fab076dea2038ae1ff00f561f6d00b6dcc55e0cbdc72b02d451d010741d17f83ff0dc189d9bf5bc3fe0c5bef45709ff3d6f084751cfce41d0637a3b83b892a15bd8ab8d35d36aeee0840ace6dcc6ac5f64a9ee9ff2b97a38ba068bfc311184635dbca91a2d7b2ff829c9ae99e437a0c4cc18d582ff2b0f90893315d473f19))))
(br 65
(k 7 12 0xf9be18ac0246a9835c3157862a2b05c158a20ad77e01787066a33e4c2f61fb9eba288f46a1b0fe1f7c8d4ccc02f0c7425b5d581fe4052cac6b2ff81cf580ba7c20023eb6bf915430d63a9113c37a89c95827ea7f5a60f86ecfb1597ec2d002c6ae61b793fc54318d60afe118d90656a61a3195c57318ae9ffbf0164f451e95d34472558cf531a88721c93ec1b95571901787636fc1)
(k 6 10 0x8e627618de88e77004bb7a4dc103b8acdab86827958e83a18aecba3229b04b53401004ce340658eacdf0e0c68a2a2fc62c75619847d7454fbd17)))
(k 7 12 0x26ec7c4516e6dac5b12402cb57d1424ba9a27c667a0b4e4be1b8593e323b1a007f75cb5153ef426af5ec577717c15572d13e5a408ffcaf03baf192f0331a10abbba38213b6f1126f04190df5e7637de998f62bbb84d5f2d002530dd47023ff0851a2d0f55d1c1d9eda876de221bc2398806bcec6fbd33ef07))))))
(br 140
(br 127
(br 149
(k 5 6 0x7c7616a8c64518ed3fef715132761093fef71955)
(br 135
(k 6 9 0x14f31809a42820209d6d9e675e5a008a689009082d8bf42534ec47d82c95518f9eab53b8d)
(br 163
(k 6 9 0xb8022f9265ec15a30a23dcb05c7b1a0a0041398a6ccc310851c31cf1266201af9fcb08427a0a6d74029a321089541065444416d79ac618c90a18108b495913119f73b)
(k 7 11 0x3c93e55290ba9a0bef2d3c1ebc88a9a14c680caa8ef45094f1ee589e72884f4270167a6201047ee5f8ffc84ec058a3c319510ec8fb09c64167a02c3f46234fcb1320fd04e0b3d3b28c7e3447342285a5d8c98975341f02c69ca9b03262764c8ec7b518fc688832168a601194d00bb66b8d0f70b3d02216121592a3ffdd89a0095968b7f753193b2141))))
(br 97
(br 162
(k 7 11 0x27f91811c9a795e0211829284a11aff54c0036e82a6562dc47d919f8b6b73dafd58b611044047c0fa3ec9e1eebc641bd06bc1cbf088520a04fb4d9541f3467b19131b6f28700ef20c89f39bc0c56e7867adca808d7cad188d042fd6727)
(br 177
(br 88
(k 6 10 0x20c7f2432fc565796d4f3c792a97ee6060eebc1c08f6d5e861fadb389e14ebc64af5f83f40fe4d5eafd788cf2d47fbd9865787e7acf91dfe03f47f323464a99f641a4d1fe532311)
(k 7 11 0x44562048506d6418442ac464d0c8c09016232610abc1c02d295e2aedcfc44ac4324c0baf11024845290c222ff836b3110e562f64c8749db92d3c16d68f413168f55b6e4b631dea313ec643e160517103aef1126bf18ddcfc440fca84446860c6afdab15fad71f5b01))
(br 167
(k 7 13 0x3205084171f10262171382b810b87a4f0611cc46b1708ff3d2711af08c12d798819af1757f81f7710827a509e0c3d2788d79fff3c026bc7fe1e8c80cce07c0abe73133f0f402519381e98908090946646bdbfe08e4223d78fcc43f2bc4407dc4b0888d0cec3d82579e7778cd41bdb581eac1112c047ccb0ffc261ea39229e3da449e79e7275b)
(k 7 9 0x2a8de559307a26033f0013f21fb9d87a3f05187561e9960e4eb6088222e0896c047c790fc9e7a27de46f27de7bc5c3b071463ff3cb38512af38329e065fc8def730f4aade05c8737e94c640a3f913af))))
(br 167
(k 7 11 0x2ff4c5fe9e8d6953d9284e6b017f53e54bfeab4b29ccd7b12cb72a568b69a464a0211e0c4f054046ba7950642ff465047a16c047e271509c2b1291ff9abef602bcd67caf856088f8ad1847f9391848b6112ac8c2b889380fe85ff372d808f8ae57988ab13016b9f)
(k 7 13 0x34cd3951106217d35594a3e2dc449c7f2105ec5f0f64fd15cb74f95011f009d71134c234608db93ad80109367d80db9289c4fb3eeac8c230dcfc5788988cb1d898feae03e4b961ac644c00a1e4c3584804ec3ebf9f71b4fe05e0d12f6005568d2c11d58bec07f9c053e154053e3f932dcebcdfa0059cd64f92a5b93988e33f848073e0222096032a4abfd29))))
(br 144
(br 158
(k 7 10 0x7b9d8263a17edef820e4bf60e4bf6221ec1f15c4ce4bf7826e418523f06a260b47e27063f97899b0414004478c6729014b40454ea32fe86697f49414b4ec3914802899c969b85b9c889d407c85d460b828a52102e96d61d95c44e44c19a963e573967c143)
(br 143
(k 7 12 0x2540a2b01f203829480055f63e2b0cd37e97eedce40a1ca5fb03e0f9c339029482feba87b9aa709414bf03e0f9130bf64a00b39c96a180fd0ac0525f10563ffd3ba8e84d968385f8ace4b59c1866e005866e433926c147c1f22675c1)
(k 7 10 0x126b3e086f090a4268496b58950c0847c56f60863e9a5a0a44cfc14c1017c17b075823e6e1980f823a8ea3ad6068070d0245ccc4d83e08f828150041f4b2d3045a2f9a0841f2f7064f62a03e960ece6ac1f25a260027b471f1387b5b1d0ec5fb0280a96ab2d2543cb)))
(br 134
(br 117
(br 163
(br 116
(k 5 7 0x32ccb064827ea21d05a06484fd04760d836623f9b57)
(br 165
(k 4 4 0x32f0c72e18e8cd2b55)
(br 179
(k 7 10 0x2fb4105fb0e42aff196422ac39885590a08ae2b360c6ac3155010877b2b1ec464395e18bf17c8872b0ad1fe720bf756f617eb6b884626c6ce408ded0400a7fc2fb39ab00dc341511047223553f)
(k 7 11 0x1693fef11545a3b235184951046adec550a987e20f90f656155243ada05cac46658130f07860e954042323fc3a0ae045323c30bdabdb0dc030e30c3fe55e684936364200357b60eaac2444c36b3f39))))
(br 170
(k 5 7 0xcd2b12a051d1bd30a256028da9847d856332a1ec0d1b212355)
(k 7 11 0x13c00aba4779579b0df7a0ddbd579608ef336ae425587ea232d3d56005bd4d2d4517003021113402962b958408aab8283e683100de82dab0f55cfc473b8315d00de88e9a0e1145d6fbd13e1c5c2d05a7e8fb05c1b555e4047e72379363f57050b4aa6f4f0ecf23d03ff239dd59441e4f70cda3c8dab8ae876f192141)))
(br 147
(br 168
(k 6 11 0x55b0a81ba9e984229b89aceaf7204465fb5b26c11d6818aa3821131340c26a66540aea6b0d08c2d2080c3fc88cbf6752100a062e02ff5b956b43)
(br 164
(k 6 9 0x1c83299ab07287dc18f8ac4d07356418f9023321959081f3903e73020fc188a09d4211880a639b02ff14d1c84a3113f13)
(k 7 12 0x113faacab950441a08883112fd8f9b8660a04e1c662640c013f112b033464f0068ca4a8c534f21126ee17d95c1ca7a8cfc4504028ad4dd40166e34ae0128f361cab9f87e2784637394706c3898391fa48722618807d4399b358a315004ffd08f075a723e4c958093880532b63f2644c9915ab03c3)))
(br 97
(br 177
(k 7 11 0xad54a20316aaa6f1d616909d8536f2adea1d1d3c00d1cb426021ec44da006041ed1fe36db98889581aedcc4450c7b10edc298a9ed9a72467e2550c16d681f34f610fca03f5395fcab9bc36303f135107e63190314cc32b6f05)
(k 6 9 0x658389f9a057ae27d8d81810ce44cfcc756658c607558076365a2e687eab10d544cab0d87e0da6c8f0c06e6cabbe8608cfcac1b050315))
(k 7 11 0xb66e0509a361f0141c2e821b81457c31330c3e03e401951b8146c0c0336888460d8287b130df231b030147b130f636068e0f904605410140eecbf6088ee1f8880d3f21410039601a32427e260377c63379dfb760247d1c6318c9f26186cf263df37a081845410981f1555e382b9a3c9041c90ab873560665422809c86b0105031b2d43))))
(br 138
(br 92
(br 176
(k 7 11 0x43963a2d0960f96872191d8965a237a0f8fc761682022765a0ec1f20b4ece437e8b421c10a8ce580f90b85898763dcafb2ff49f009bf72f44cb1d00227cdfa4f961dde96928f7793789f0dfb8de4fb1866b45406f9347bb0c45c6410dd85c7c7404abec7921c79ed195b0db5a13a59a8795b2bec8ad71f2d03)
(k 6 10 0x941f3867603e436062d8b62d808c89db40d83e40fda70293bc303f4011df3fcad8084f9046946588ad93b68c60b044c4c36380d39c81604ab60fd0640ca50b1b017bfc8187e3b0bc323))
(br 164
(k 7 13 0x1063f90f24b96106f66a3d8f818cf468fce44d92e583e06221c85fc18186583f4b457ea0c541f26985788f0a3fcafd04411cb83392702208abf4436e7e0882fd3520c7c2ccc8d13632721083911cd09f37eb8c644c4f9882c11012bc9c972f4414736f5960fc2da08cdeb2c658c8be65416ef42489e58c87c113b16ccb1147f9c80088c996c3e3b027118347f80b4119632262f97bc1)
(k 7 11 0x2c0fd1a8f6763d99a1262fa2f632198f63206345ecee541483e427c4c7dec0e44f041713e88c8f633031ee1507c9a2157b3b0e4d507f04bf61a276c17bf70b04fe8898c8ec330304de8898c8191d03054edec1de89aa5fb1a45fb110b23c30f7ce1f02b8609bd9d81f33032b)))
(br 164
(k 7 10 0x84fd5c57018be40ccabd81fcad8545fa03b0dc1bd28cd13b030191d032dffc1b7304e55cac0745cc1070326fd21906cf064dfba24b9601f055c0a998ea3a259d7440c9c68b88062a3880f917ec4ff0d3900aa086de80757f3aa8fb4c8e212e1c12bf939037b1eeb6318c672750da31f)
(br 176
(k 7 12 0x20c1afe2720c1a5fd344d1273709d9a108044e4a87960d4343aad83207caed321a362d938f7d107c34d10697ecdc15f695191b03af717ed2a1902eafb39011f074f21727430ec520c8e82e861f89ccc19032421a75d12b03)
(k 7 10 0xc740ac640c542702ff9391a180e6dc4d5c33032bf109c560ac0f4408d5caf042fc9eb4f137e8172723fdaa720187c688b62a07aa75a305ccb250949c8d0f3421947a2076575464075e655d41d0a85fa04375191d06b4375c195571b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch758 : ClosedState 0 238 (0x40000000200100c000400000000000000000000000, 0x410410072410480000000000000000000000000) :=
(br 152
(br 170
(br 196
(k 7 11 0x3f0328127d8d70fc8681846c6718e41b43f2e3190dcd621ef9c9f8436f0de0dc7db5dc6d433963511253c1108ca2a601a0fd01a72da1f9df003f51c3f20ad632824eb87e465fc740190d0fcef9ada437da48f3c6b1ac046bb58155)
(k 7 11 0x154ffe32630e71c28874643fc82ff0b46e7f95935cd296be4fd07e06032a2b2be01e3d3ec2589fa7f934c0fdc702c6f6bb947cdc1912d7c21da464aa2ff639582aef87e44b2b02de2a607e4567b85ac9197f413f7dc5fd29813fc3604d600d073c0d35848810dedc7d2c3f20e84fd37e057ce414042729659318f872ad145671c23784a60ddf0b21445fe1a1f97f0141b87e375139631f816d))
(br 162
(br 149
(k 7 12 0x394014156bdcd7219266c391550c530510c9fbbe0130d2307c8653187e4c237c350c0e98c34d7d10991ca89b192f16cd726c0dd76923051b0139512a6e1f9eb10c0bee0e50c06564bc3f2aa3e0e81df7b7228b61109fa04c1a18982305154074410af81255010820983050d2b)
(br 135
(k 5 7 0xe53f03e12029caf81dad1d8395f9b191dc1787c0424827d91)
(br 163
(k 6 11 0x637f4d841637fcc7803e7965f2de03fe37f0555783e51c7e862b53e7d7f2a809782aa1c38867ede3200bee21aa8f887832b5f)
(k 7 12 0xb46547e77c37b28b5dc7d010f69b630bdbc5f2d07d5fec08562ff5f4442b1bdf77c5b91a3e406c9fe370fa4ff1baff5bf02048dfbe7bb6cdc8fac06e54238bff14dc17fa183656b2c21f90c60fd0c7c71e2a8c80fccd82d07cbf85f1f905e2b07e823eb7f019111407fb2a484937d84227e04327eef83f403fd25fd9443636f41))))
(br 178
(br 135
(k 7 10 0x2c630e83f51bd190ecc60501a1ff1451cfa7ede104fc71a890463593ff8834484cfc73228298c3f207ff0fe4352c09b452e54068bfc26d8c7d2c0b021645c3ae56043f594d21c0a3f0d83396d0142d3f10e4763034fc0a8ff0146f3fef1120d3f0287e68c6a1d8ddc3eb18d1632f0191)
(br 163
(k 5 9 0x7ede07e5cc478a61f49fa2bec7f2b2325e3610e0bf78f14e4de6d1d0dfa8fe81fd06fd3f6f1955)
(br 177
(k 7 10 0x6318c731e01f2452d1545527e96a8a0ff0ea48449681fea21d6d0008690f5872d62283fc512d1f47d01639121c05811180d07e4c27e31b28590fc8c1618111c7ee242981ac229a041a227e1858273eb298fa1aca4fd05eca14c842f113fad6f)
(br 191
(k 6 10 0x1a1b195cc03fc0d6f65550b41d008c82c0a0326f37eaa892367315adee30d22fb191d651706c1cb6872323a0e40d37e85ecade3787fb1d195561)
(k 7 11 0x2d064040a1cdbd94370148a47230867e48b284717fb482ae880833829a96258914b2f06c141fef92cadac224fccade178aa43158365e8e3223f257da8b6ac84d6d09647194a8a2da860098cac0a1a328ca321f595bc512d06c379b77ceea2c60e1f9)))))
(br 186
(br 58
(k 7 12 0x37b086777e8aa272a0087e4d008744c0ea68059c6f61810ce32c717caa5fd0740d818550d81bbf43467890745537e80636272a86074cabd044524a9966c5f6320ced381c50cf02372205d95bdf4171020f917ccff950d948064aafcd81b03087dc08faffb828063780c31a08027600d7c7f374f93ff8cf8a174fcaa5fd154a38e37c866217c0c43871717c03050d832b)
(br 98
(br 72
(k 5 8 0x98862b2443ffae1bc190e0187fc162f9487edbca04fb6d1d0272a6d5f2d20c563751)
(k 7 10 0xde8219c03071907ff5c6081c24194d096121a2dcdc2b5917830955f288c85682c60fdb419c3fe45090317c4d06b381a079e2f806aa09f61ff22b69085b13e0cdc5f94430148736228ce0490f298db410ef810efa1ac8b2018dfa05950076fceb843ca4fd4b010b9a62b37cdf5b430260c5d0fc6d15a09085a0e134b400b69fb381dcb4149fa19e9f6da1ae0abf2a06961abf9))
(br 82
(br 108
(k 6 9 0x2d80dad81bb88317af1060159023b77fd8ffb0056c5fe964202e86ee41d789602c190afe42790abc442f84802326f5780215404840c018761)
(k 7 12 0x2a81ca9368626c64defa13c64fa17c14fb3616c221bc084d5f83192088fe87fcc193ed2b1f9e56d01966c645fd7d0fc4d816d17f82d27fd3682013ee3f2ce1ff6de513caa21cd83f674490c07836d1995df0fc8c205fede070fc80e1347587bc1d13c500c9101948ef910776905039b1b))
(k 7 13 0x20c6fc1828ad0211057065b02c44dc01858ac5137194c50068e1f95feca8263adc322ce4a818d9183a1bd87bc0caa898de6d6710c6f7d023a5f58d1191bf50e54431360c4107d85f61748d16a6caa5b687e44b10c3f20321f900aa898de6d67c5df1a2063440c8c00e6c5fe8626c6714fa3662832fa160c8c6821b2782fe69f24fd5f0fc8267512b59))))
(br 98
(br 226
(k 7 12 0x12cac0a158914b050ff85f012f1361f912c232215aa80fe958143fe2f10c07f57cac431588612d7cac0a1ffd70821f9046458c5eafb17f86e050143702eb87fc0ea5922da056309111372f81082636d01d2784a687587e4dc562eb21b7dc6505c643f2aa1786e0ffb4a222024dd5f28ff05c090d059183)
(br 202
(br 198
(k 7 11 0x52da0cdc35a3fc440356dd60357c0ccebf94b1da15f6be5a17cb73c06484b42febf681817f7945e4fd066559c0a2cebf90345fe4fd006be147959e56dd2c338689fa57c806caa58a227ea1ef81493f52a961bcf9445fe0a4053e513fcaddffc065ae422f84a7c094fd683a26f5d7f3c4c1d3981800a5eb8434d516759)
(k 6 9 0xbfb03338476719d0d342e2182fe809ee9a96d613c5b3e51110d40086bbc35c357c0c02ebb3a59ac6717c0c15f7aece5a511191))
(k 7 9 0x8c883f0ea08be5a510fc85f2f17cdc3feb1e44371787e42fe823222595a41594887e4addfe4a98b22179af8a278d7375f950fc948c55907f95b0dd1fe1144c47172b40d643f200fae214b1a8862ebf955)))
(br 90
(k 7 11 0x56b00abe16064742dc1af9581d0b0744c0b6717e80b11c7e56cea215a540bad8dcff2098661948b38ad330ac340c8c6c2c96f8417831181f903f2166b0dc47231b19c6f0773da682510fc463656eff17c670641977c87e522820b59d440fe8cf223475c2606365213c2fd2886e2f00c15043f220cbdac1d13c018298f3da68233a8959023380c8c6c1facff)
(br 108
(k 5 7 0x67145ec512d0beef433a3867474f31c3804c857f5c48828d8365f5503)
(br 58
(k 6 9 0x2aca8320beef4610d41d95f4090266da605dbe4b0fc80636aa13fdbe0aa02361563fa5f57d8bfc2f92c3f306b28605)
(k 7 11 0x27cf9f43f23796a05da43f232aa0015fca5ca83f1a40d2cff21a469210321c06ce1352d848c48ae81c591649fe0fd061692303f26e778640686aa2ff1b036fa33a18fa09e286d64018c286360387ec38aaa3e9362d26c9e55afd83277f3aec5a6fd0b73e546290cfb366d0b7616fe8ca8aaa2ff032aa361f9df)))))))))
(br 132
(br 158
(k 6 8 0xca4c196b026b2fe250d6369ace5fc190999d6430ce4644d46b3994958c1c8f5ac13628275e3d10465649f0dc330dedeb634ca4d251d)
(br 140
(k 7 11 0x4133b1867632ab580107148370dc464ff0fc84d3b02c8b184667daa8c61bd5409c9b18bfc1bcec064844e4d8caacfb59001099114809c98ed6419134ee458c12d7a0302aad6fe0c5197f5515)
(k 7 10 0x37d24497f1545074cf91143a4a0e85fe25c50c39b6722bfb68da094feda0fe1a2a6d6f632ade9aa07e5dfa2c8349f61ac3961ef0e50474911fcf514c718a2d3dbf9e8457b08af7be335edfc7b1b26dd60377d5fe13ef37158c54039877c07e78461436b03f26b0640efef63d86b7fcd3ac396b1aab6350d07c55565)))
(br 140
(br 92
(k 7 11 0x114ca001cd6b57c82f441bd55ac4d0550115a0908a2225792acd4b05b0acbf8b537268065f1702f95b19c44a3e56e429609b44443f217d34032799c264b6b57c05646544807c948980301d1551f0f4410b283124d85b07c8c89aa87a9b3c93203f2f6aa3c46de4118db0edeb43f004ac27f8fe4c149be4c6411f242571e0ca949a3e26060993679034515)
(br 127
(k 6 8 0x1456405f28ffaa64682b3d17008f8597f00d4fc457c822fe16d8c1b035312c6e1be9857e8b804447c7f24c9043d550c4ca05063320ba04460a65e70315)
(br 137
(k 6 9 0x3d995308a7a3e059fc0b1480d4fc45914f4c2a9045c370707c0e0c395154c3d1f5b1fc840bb93fc40aa8aac21f9002aa823b80406de7b6b40093ecd30f93f60479450315)
(k 7 14 0x28ac84541532048a290cf927411f0138faf8991406442d713ed7416d4dbf214c85744d8caa01d8c7a8a822e8af09d6d4c0fc9647c4ca47f22c816032042652a7e21e80e439ea2827133b8055413a38f2260982d07e8015febca7fc0e0c954f35bce0b88e4f0e6f0315))))
(br 144
(br 92
(br 82
(k 7 11 0x696d03f23e2b000f6cb4ca720f9195edac0420a963e2595857be4fbc4210bad9645fe4fd1ac6b17c87561129af7f1c2523cce250943f3be02466024b44c1f234c0c1fc89b3fdac16c5b7b05032b83)
(br 91
(k 6 14 0xb75086b564358999c4aafb0c22559001ad590be461df6bc71ac1f0b5ac141f35c7839f71d402894eaaf902bec24ed829a3f4bf72d1485825b58b8d6c2cb9a3380589a685dac2a2583)
(br 145
(k 7 12 0x15e3b0b01f20282d09fb9d85b589a668dfa2e00ac954c715f66d11000a593f4141683e55f66d5fc85b9a723e03fa3b2d01de68f83e416ca4a003d37b2701f27b012f79a3e0502dcb17098a523e41f205e0c05d77b032b15)
(br 163
(br 28
(k 6 8 0x462059d45c6938c847fe00de412abed06da3a3bfc256d04a629f9b2d21c2fb5784abfd0294816f7c1f2068f15)
(k 7 13 0x37c3e0f9075d4004152c16abed642c37d1fe0fcdfa1282abf44b7b9d75cb42b151acea1509ad63f839a12854ea6d0765a1ace7042c9c0bb585417258330c0a12c18160a8b6b4129882e68cb6d0593db9c68f04d1feff71cc3a819c61fbfe42fdcda5a05e1c255fe814a40ac1f2068f15ed))
(k 7 11 0x62011bf40b61b58bfd02ba854009d8166d37e814942fead416da4230e2e045841f351ac3e2e66018077e6102a0656023587cea073cada1e5d71c7a129b4f2165a0eccc75638eaaa5fd03cdfe68f876552557db2807eabec032b15edad)))))
(br 116
(br 82
(k 7 11 0x4c9bad8c7657b8036518ecb36019eca59fed62664413f57f2b60383aa4b5c3fe01f285426042917f47a1dbc4ea72358521ffd719eb60190f298d2c7c30854ec1d1081821c112c043d0f4541c0101e0c5b4b33cb2b)
(k 7 10 0x45468155b0137cf76b0f9be6b0dc7d1c1f264041f1702b020eb6ca1a96c5312c18cd4b07cb6d3813b44a1aa9c1fb8d37502c97c43507e0454cc7506feed312c1ca58086bafe47f26eb63e3383b9e07e04e42b3d15c1))
(br 108
(k 7 10 0x8765896832055f209c55ec2d887dde2da663382ac20987517871fc78d61756dd43e2b426f62b978207dceb6150e82a1d211d403b9d6c1f3abb8ea4382008e876af408af837b15cb0d)
(k 7 11 0x4c132d0679e9aa98eb0407cb7c2659f267fbdb5a3c34058d4f63a07ddf2058220887fc7c2407cfc44cea38216c344e11e278206709abe57f20f900c29137b0d1f953707c0305a59be1a8584a4f06058270587f306260d29075130306a061a02569030d5fe88a3a84c0c9cc304f947c22c1835833306e8a4183e3f913110b1d0645fe869d4e51fc16d))))
(br 150
(br 164
(k 5 9 0x4011f1589c2258ca231a2deb2f04013bd3207a268812f2e2a2826d1031d)
(br 137
(br 188
(k 6 10 0x95a654361a02a8fa6114856c0b71fd25bd8bfc3e1a6e0b2b62e37cee1a4a46335ac0cb4b94ea358b63f9a2e04f4fe6e8abf4230464bd1cd212543)
(br 92
(k 7 10 0xdfa324b5b9a1149461c7d53a87f06b08cd3bf6b5d41906b4495ec3fbd80307c8d80cc9b081dc9b09aaeaefd891fc2cea8f9bef6354424a1fc8de8ca8d104ad35a3207f448a06496b7341d83f2c20c8348a063c83f120b2023fa20f8791fe51da2e6ea825931380636688ff12006d2361a32309a24a76f6afb)
(k 6 10 0xd45fe4afef601f2d2251b0d0150af6101cbf4346c1f20d4fe095a46c35ee54f7036f61a3a8d4068d83e4688a85b1b0d7b9537)))
(k 7 13 0x8a3dc251545bd0543a0ce2825347550c8b9a118dc3700eb6562a097448a8601dfc2e118ac12a68ba2e074b4f114047e0ecc86bde5819150190fc84c8a2a0fe8e68d10a8d83e40c8a8348a0066745ec2d87c35a20191a868d83e42649fa0c81f2bb4c8d86bd918191b098991bd143951321fc8540dd51b1a20f91a215d53aa1e6868ad8a83e9501f65def8c87701990d7b2b03)))
(br 147
(k 7 12 0x3f8982689bf8697f4370070657eeb20ea5fd7f029a67bac95b3e40875cfe262a329cc8200a873fd90fdfe22606856fb8aeb81cb5a18149f606362b4cc99731fc2d7309f6c6827b9fdd44093ec930ac446603f6dc1581ad0681803153f806f22786229cc454110f1227dba8a62fe8c6cf9022f18739136d)
(br 149
(k 6 9 0xd41c142215a0dc37918ec31f15b9a560989f2df1b154308e7a0283e2b3d0da0835218f805131b0627e1182809ebf380958a9999a068d81b0d95021791b0565)
(k 7 11 0x897509e0a64050fc5405c16f03608918ea865fd07b75212241c14530de6e2a06c5fbc15cd1a59aeb8aca30c9f6159fd44069f91213432d0a80865fd3d7520e3b35958c2041c14cb015cd632d430f431ad5979a00af6fe9b131518c14ef44d960a8266042f6871da781c8544ef417041e8387b6a2082a63cd796545))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch808 : ClosedState 0 238 (0x40000000000200100c000400000000000000000000000, 0x400410410072410480000000000000000000000000) :=
(br 152
(br 170
(br 116
(k 7 11 0x344d1bb08d028ee2268dd6e3392c34196ec8fbee2339a2066d25e83c092c35449fe1f90161dc7e43be463283f0d51a75307b3d651cc7ade07eda9a18895494d6b0ba9a2e9fb0892194681a7ebd215159)
(br 151
(k 6 12 0x2ac6c067010e8dc0fca1d6ca8d8c92ac363b782b2fd84327dca9cb867a0361f9610f4951b596d)
(k 7 10 0x1b6ac36c0b78736fad0bf1149224f4231990dbd44592a87b861603d231bbd97ec1b0d707c9f9ecf65594511ef1c1b1fe471448348c088348ea234bd9b97ec34ab4a2c2da0d8b20f8881f1dc5feb28e06d9c34dcad165346bafec614d4b15436510375b776e0d83e50c1eae87bca01f236d20e9761a6dd1eac61df71239519)))
(br 135
(br 174
(k 7 11 0xe240820c9fa3e1a22fa389580b0df0d441fe43b836307e8e22b39a70ac0352d5f62ff0ac6e358da1a967f9000868bfdb46e04404be0584010343b470b4760232168892d30cec3fa1d8643b393fc83b5d293f0827d150d83e9c809db182999845742c8c4b206ec818320c1f8bfc3f0382469029ba21366c7612cfd7426a895c1c29010d05)
(k 7 11 0x761d9ffa83f199db789600906e272da368130b296da72118de08169b4e52c2d1d848882d9b06cef4464178288e37178ba17ebe8037a321d9c487630243b7d3f6f05fa1fe40370c027302fa0e2227207fbe1139590bf60c209683ff0ef121ca6a7fd140ecfdf58c15b45428888cc30547978c5101c918aaeb46d42fb190b))
(br 163
(br 158
(k 5 7 0x3e8fbc62a8c82fd9f5552417ec4657df2801f3067ed7ad573d)
(br 138
(br 151
(k 5 8 0x7e4d8bec1f9990e3c7a17b5c0ec1f61917d8bcc410dad9e0fb3fbd)
(k 7 11 0xb63c616d2f5a23ec185636be88d1c18908fa0222e244821c1418477c9208421dbc11f4440c4eebc31bd1ad350c041b45fe3e8d83b07f81fd9b9517d8862b612f40fe9d97a38c808c09bf446248640f995182471912cdfac20224fd04604dfa248648c0cbeca86f37e86584ec1109782361f464926fd7b10c430ff93e8e0c80222fa10e54d730918d8fb020ccac6d7dcf393f))
(br 150
(k 7 12 0x492357d9ac3dcf95308de10d5f66b15f6c20848c19f7d60d6135a1caa49bf40cc0461432f02fd308bec0aff37ea18cc049f07f4bff472f024abecdfb2a613fef09b8283068aff4f8093621cdfa4faffd5fe8e0f7212357d8a7119bf654c11986fd3fd85e8ec27f5a3207f8a047b63321e2fac785ac081a6fd3f6f0ac2fb0679e7e7a05582015ff85fb1d63f99511f163c21d1c7ebff6f1939)
(k 7 11 0x646c318e87e41b10e4b11218e28a43808ac8061d5fe8d471d3913e926f3d81f21f886012f03f431ee9f57d8097bd8c85e034fa92ae0a26d7a32209e80ae347a287a3a3880d8720856c237c1f2227ede7210dc60bf63d143d1d6315))))
(br 177
(br 72
(br 158
(k 5 6 0x2fd6a1d07449adb716b228a3e8bca2c30bfd53235d)
(k 7 11 0xf5aebf1be5495a72ad84462b8763ff5fad4735681276516f37e82aab0e85a06e192cb77d16f8e832b711446d1d1bca322009dfc36f151742381ab3f391ca7a3b072de2a07424fa077d43927d9e83f487034248d94f50777ede3d0f41da1f0dbc541697ed861c86eb3022181fb8e16eb20d87238f1f4c7a70bc56c2174348c7d019163))
(br 86
(k 7 10 0x1c9695d562b81f2050ae861656b2a4813ff12b565150afb40b2aa84315398aeacf41bf4fc496518c433fab0727e1dafd8c490350d9455bc1b1d74eafb028c65e18cbc4b2248cad1c0508c5fe207acdceb0de051c0148facd7db823688c5e177ac14cc008bfcda23204960a10e2ff4b2b0d91)
(br 93
(k 7 9 0x1126f1f5946f1bd965405fd72a4d8bc1facb4e3058c5fa158dc71831f42d37810daee5ec487117db7db8e238e08bf475a38cc2d47cdc369ce42380d83036053416869bee3122a034845715f5d1c814d0429b65899105)
(br 65
(br 151
(k 6 8 0xbeac2bea0e82b567a1137e218ff907cc38ab784367d83a031e304dc05531120f90b29c93230191)
(br 186
(k 6 9 0xffcde0f4b5ac20534df8237914ac246f0ec380a9e8ffc3a394f4760ac6e7e2ade4fb1bc7a21dbd9f6329581aa6075b47dbd0189)
(k 7 10 0x89144b4ae07712863986b790225ca81b4e1d8b4ae3d0ec2ade460f912236152498e490746fbc6f3b65124152307410e27bc3dad59054452e8867d895fc815ad7797ec8cffe0cc8cc3225f60c5fa16178f43d5701239c4f7b785e3d2255c543d0b05)))
(k 6 8 0x1143a0ed680ff4f9141dad650dead9105b5a2a0a168ca7a6f14c74e4e724cbaee23c6823911e8e7776f87115340b6af5c156fbd63)))))
(br 93
(br 191
(k 7 13 0x7f8b4069b52c0d2b2248afa3e87656cff0de76aff1f635c457107821106b891a378bced1c64268695c2d2f0504707f8567b561ef5c5e1d925a4492bed020c8df5aa87a4d8be9c248f5dc14207ac145ec322ca2a9222e9dc649a893fc81137245f71c186a64fbb72286b7d89830b)
(k 7 10 0x115b4b4115b4b4045715e4414248edbd941db28637a572b4ae26c7fea20e5f6acb4642d30c2fd05b8677510ff2811b911225b5646864058fc819cf0331ff7d77008ab1857291e8ec020acfbbe4fbb89fed2349bbe4fbba3804641cca6a3220a0f4e42900deb76bb9ebd83276caaff))
(br 86
(br 191
(br 138
(k 5 7 0x2b7109bda7100ff179da38c85e19fa83d115d10e24fc1eb3ec68caa18bcad2b65)
(k 7 11 0x1e90c3d35fb87a1efbac8e45706c7432e38e6363bb50cb8ede17ec33608af94f40cb2812239a2022ff11a181bf594acbf61acd2cb2a92aa258574e1748c1784a387f940e89022b118655d08c4d81ed37c12049623205a4235d33eb01f8045fed2da23204694b0507f9652b0d07f91bc5a1b812f12c22424baca7f92b6b91))
(k 7 11 0x746cde0ad471d37e834caa18ad941da18bf61a4e2472a32920bcb4de2550c32abecad241931ce5b6ac2aa183a562f0479537178aa5618e7d0dbc11c742fd8c856cb5a0bf415248111f29b956d151cc054906cec3b8472d2f193ac15441b0323602a8bb83fc85e37811b016391))
(k 6 9 0x3d0b07a16052d1cc65344507744660e86444d12293f9e3488d551e34451c40adf7a03a0c8dbbfd9f60d87a920f91a40ff0747bca490742f191bbb05f4e229132646059165)))))))
(br 150
(br 132
(k 7 12 0x23930f8162be089202d615f041d01090160597fde41e9d8a8d5bd2480c492a6a0015ffca89a2fd2f0090c9fab82c2ac8e540ca38bf4bc8405583beef0eab8b5ef2f0c75717e83272179e260d726afbd01917e9785823930f87b37e81f791198a197bd5cd0f78e07f54f417deca2e077bd24abcd80aabe282c1de282d1fe721266c0dbd0779ead47fbd8711506aaf822fd07)
(br 140
(k 7 11 0x2a27eae8c2004469e4b5a03986248304a322b761345cc241c8e88968178823178323c656f08cc2322a6605f79a0985c24d126fd56db9291889257b16e4a128d6263f9013012509a263f9590b713449291ca8576f0ec25b70b723251505f61513126cb12d1196143)
(br 176
(br 92
(k 7 11 0x1aca03d0d65956b00b3566e585ff23fc25c9f5834696b0472623fdaf346b75651719ab26695ff7a0cb1d9a66f58afb3ab35ac2c3f334ea8ff0ec3d7502e238919930d68ff10d7b2b0827b797f96ca1323b9605415ed34ca9be46ca1a10e3a17120072c3303d9335e6f68013b6965d125)
(k 7 12 0x9fa0f5951f2a758ca4a19494548983025b2b48bfc023ff7cbfad2eacac237cdf19f72ac2ca2599f6dfcb250d2302c1565054238aa0d97442503a158f0ca42762ff0f869b860b45c7c4cd150258f91fe0f96038966b75650d2b))
(br 184
(br 92
(k 7 11 0x956412ac8376f2a3903d93652bb0982184dfa30eab2fa8aed5094e6dfb0ec591557dc7ec129d65961032d782ae03382b216705ae3c4c3b02f2c09656dc02c9405643b1aa4a3d9357b0b2e884a017f8580929ffc0599617fcca936f859ffc948c210b9c81ac2ebcae11b1cf16a9ffced5f602ebcae5fb15c153bc56145)
(k 6 9 0x4502f44388bf425096ec253360918afc43ac4aca0f90b72565096bff8a239b8c2232b153052a40b44dc03e4e417232b83))
(k 7 10 0x2fe886ae3a8dc152bc34ac3fc8df5bb491a1b2b082a11e434e2b3acc22586961dfa70193ab2b09a918683083e48f7517f819571fc8ee3f15aca576123439502a5386e281a6e7885f60ec34c38a560b80b57d8165fb2501913c5390f4320b02c3a1d83f2cbaa1d82cbfa02ebc09e582c6477f8ab97ec0697f6320c9d8129bf4555c190bc56143c7)))))
(br 140
(br 158
(k 7 13 0x48854225a527063e90edc942193f45ee19197a0ccca7d252fe8732fe85461899f8fa6e1f70f55b60c4f195a222398dfa860bf6220bed0f0f356423046837611998bf42504a464768812a7f48ccc5466ac80ac99d9743b65251104b5e57164fc398c9da1b0814f3d042fd48883f10a929986709ac9d663910dcf723257d05)
(k 7 13 0x3442543095f415f30217dac84a46053d811d6994950d8c094af9f1330ca11d792a1b98052b9284325cd2909efa09f75e013af3f2d337310da230c108895ab20fd3d92beb182617512c6963e838718ca8d594b692248804010fc8386507c932da4a29264820c9bc943d92888822287e26f6099963f19ad05fa253b332649f1ee644cad4104432c98cfbaf2325437315))
(br 138
(br 151
(k 6 10 0xc121ba83ee08a9d4d4150196112c4a1982096242c8d89a1836c77dbd3b03dc541017c5931ae68417d218d841931de38960f6250dd5944310f1c38918ac1343158f)
(k 7 10 0x4368b6e583d8db283cd7b280b91b2c7e380b6f404e5326386d94ed14204671c094ea9b19d16d1d46d4c8fc4c2b1e0a861209d4f71d94741132d0c0950c0464330ec963d02782a2220bfd12867e2199a2a10cf4439fc76573))
(br 134
(br 162
(k 7 9 0xc132ccc868a27d144443b19968a0b58c2696b2d145c61b198e6d4511411ec314fcf55c1b63859050f704050d7b450e42496e183183ee1d1a3d7b1d1301a0a7309f570d27d958c069b8ca561c51c71c119902370d054507)
(k 7 10 0x630cb734511504cc4107e42115910e827227811219c9ea297a0172dbc069f81905032267e42032b27e22a2e782165d4453a8888a750e49973ef171ec3f990423f67acb18711fc8448672263a144b4ca0286d4f01a264d05c10360aca8a0d60b822181595cc08a28134500a8a826600aa2e604c15170410dcc6f412127c4399110f28a73176559c7))
(br 158
(br 143
(k 7 11 0x47eda4943cbbcffe1a8280ff26fd11011b9c8c320db5043725adb701c5fac888269fe714dace23846224aba07b877e20e44820e00afc2ca6afeec07836706a0a41ac8837fdb1c8c962436c188ced6398e8e1b4860c5fa049836d0afb6dc75ff84a19eb2bf91644a2ffc527e8836dc33906b17f84a4fdc508f0c0041f6bffc70513)
(k 7 10 0x12912ce1f8980c9f8983e1dd76342ea3823c3bb4d251059491628618fac814390169fa7f941b6b3b1819a084cf4411649b39671347e26da134643e09a327ffcf08f5424d64853e6537251d))
(br 162
(k 7 10 0x19c378be4320382feb9a4d8b5049b169ec9594129d802169ec5c4d8b4442e82029ec1c772565450f27a1149e0ec61d9123b1243272521341ccd4887fc0292835b720c250d050777639b0927612a0e0a7a0880a0e6d134ee3bfa864958cb43184c846d1d81ac622673f57)
(k 6 9 0x76563037eb0757050c6453b0d5770025fb1a403aa5a0aae4a0b42fb570bf4570839b67630501f9b630196933b185a8a0a31b541bb184f635918c14004dd8c45c7392d57256d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch849 : ClosedState 0 238 (0x200100c000400000000000000000000000, 0x400400410410072410480000000000000000000000000) :=
(br 160
(br 132
(br 138
(br 152
(k 7 10 0x104481205ff695610fc80b5b8cb122e067b4911ff6730211c4b0f785f87584058fc449f76e18c61190fdbc4574431848e24654d8cac230b7f41759584113fe30e40e1ce996c0a08c22d578162be4d30e65584653408476725a7b85de8b7230881ddbca9820c83ec19af39813f13)
(k 7 11 0x1641944c0b683e21b54897b3b6305fb046ba81e121b181db0c8a280e1150c81318743b45e161d50e7191dc48745d0c2323b89552bc768af6ca0827608fdc43119c89aa8da448c8e8913d6f4ec2e888f85d2fd84fb03a08e39b1319630b))
(br 158
(br 114
(k 6 8 0x5d056303213eede3474191ee1f90743272074dc9f76e13030dc0109f622484e4dd643491aba22c21758c236fc8921ad692357)
(k 7 15 0x224235d06baab0c0d67540300dec00cbfe6e0a02ea8f817ea085f887846f8cb0b487c016b03043116b03606b21b4ffe27e8192080cfa83fec44ffe19ffc0d867849fa061afd492588187e6b6dc57308c651415d0b1650d6cac21c55c1fbc48925950624b75288ff110191774f845fa831844fe7db88b882baffdb4920326fd010eb0c0d6400d9fe2fe8bf460aca18e2af116b1339))
(br 162
(br 98
(k 6 8 0x446e0d0300fd37b7022aa808182e130028e066e2c4062e1140c0445641705dc41a43026035904c065ff3705)
(br 168
(k 6 9 0xc91431eb84c0e41cefc083f784640675fd536037d7540375c8c1fa0a0618c8111a9f273c243006b22c9b85db3edbe4a03230557)
(k 7 10 0xac6ca04dec04defac1a0a06137220fd0bf7aaae08d8c004df6c0040ce427ac111b86d887083f47881fbc27206a4dec64064038fcf89e28672ae067c40183f41fc8cbe3eaf63785a2095c640ce6c4115ec0c09818282d0e44c7b630318c49656fb1394197c4e5241ff6c3aaf2ae1f9df)))
(k 7 10 0xae630dc3703052520401b48c203bb08eae008192825570182918d9aa308d8e23908830f7a94e45facff6b1630646914450100d621a2206802bf90061a992280d20fb40d7f26ef6034244fe85d472ff9b828f803d500c23013c9c832b0ea90600dd9c92a1a1f90f6723fef543080ce3aa7090cf62440cf76272cff6b0228180ac88feb55ec5939371f55))))
(br 152
(br 170
(br 116
(k 6 10 0x10404ef87c57ae060fcf6dee65385a3e2b3d19e720fc0d29e7998e21fafec0504408182ec1bb26848151f159e8e86e36bb6b5025d07c566b0d51)
(br 108
(k 6 9 0x233083a09ad0742197f6adec5307bc65febdab5942fe87a7ff1184128c7e4911e97f5845fda445120ddbdb180d03194f417ac776175d37c4616aed6626ac895139)
(br 92
(k 6 8 0x35868a234ead862439089ab1442d84bfa5db8d6e08b8c013fc8dce6557fa0a8c1ab8fe83203391241c8e9cc64bfa6dad)
(k 7 12 0x2927d874e77c2b4267223560e41f9df058ba175951c3fc1ab37c110b7fd81d6305fd0de8e723a1c8a8bd390fcef83d634383d650f4641113fcb271395fd934712b58c6165164e27377572a460bfa956518cf61c97f43b4457f72a608bfb1159182c660afeedc7c24a454428e08a2225fd0b37))))
(br 138
(br 163
(k 7 9 0x34c44e4643918c0b7b1bcda7387060ff04089fe18113908e32636108417de08cc09113f952307619af0211d9c88de807d85f782330c39e227e56024441fb48b58447f45eb49c808aa1627cdfa7fda1088c3f618943)
(k 7 13 0x418c25609163c38315871394932a46045ff6560ff232efc4a1b087e42b02317d82c6402c66b6dcba10d96245cad0cad2c5388332a460c8fce3652b0644d894361ef011609cc0ab40c87a989360512c60bc38317e1bce49f76e318c6de195d184c159892b04312408c3132608ae887b70227161811848ec1893042ffb08020ac988aeca918831648c2e1fe43fdf61894341))
(br 162
(br 108
(k 7 9 0x788ca0fd064cac21e828260309f637e2a0807ee1b14f58c098c80fea28186507e87f27a00b9e060caa8636f0ca0dd80320c1c8bd82220b782632209e82284888181f91bd041bd045a1a077608e4fd113880cab898ca820359e139)
(br 98
(k 6 9 0x369c09fe728e91002224d59306dcdc26ac85c2205d8c9a26065656e082025ac33903430079e06576067216e2e0d033d00c039b4105)
(k 7 11 0x4329bc1fa820cffb76310ccff13f4e44c7fd80326a3ca8ca008758c0dc503654dc094fa199e090bf4a600f3c37090d050fc8827b00ce41ccaa189e2ff849130e40d1c0e556550c0bf52417e83a12060a1f9066227aca68e6108a083d630f4e44c3084504391343c5df)))
(br 186
(k 7 9 0x197d417ff82263251013c3031d0afde22a08051f1043f914fbcacf406e223e0b4151910042fe8580687e47cdc0b8f8265fd02e323dc5430e23eda1d603c1afe434f5b08696e6f886ffb0325fdd3616b077830044507df0d712b55)
(k 7 11 0xa6b07a0a57222b69c2fd0a34e6e244bfa08e1919220a160c35927d946541bbdaa84f370ac023ea5fd47f69cddec8d0380c2e0b223e03f21a11a99ac0ddec3f23e053ef3d2b00d57c9b8112b01a8fed39bbd8a20a3f222789a6b158d603584adc7bd54115ecdc511b829c4098bf4a2a6163f9)))))
(br 138
(br 92
(br 91
(k 7 10 0x8406595ec5c4d0620d9f80ba85a6f8090157cba9048400de92ac8934108f9df2cba84ff24cbfe2e0592918630b021bb650be17ceea32914632f85f09e72d3b1ee2921c742c3d17f761719659361)
(k 7 11 0x1820ea725a7632aa82a4fb2b983a658990afb6b2d590b3902dbd630ebd8067042f8c2e076af0b5f2d610397be0aa80b2d0f705fd19392d0b615fed131346619a38092d01157dbcb28b8942d4782a1c96de898310c4441c89a6406f4470aa020917654145))
(br 108
(k 6 9 0x1870444113dcec225dc1161632dbd0111c93801b7299f82abe6613804b73f05c727b854257f072cd30f5a603f45f6c5f70ea7a319128a822a0f6c3a6091165)
(k 7 11 0x7b3305c3e2dcc42e422fa6e088e2702733d3f70a41fa8e08744419f28131fc8cd83a6148264557e83f51c102c74445f20999622088579885c457c05f273dbd78893998bf81009db989088e0c1b68338f1d43a0e8c68276a24cd4517c5653b40e97edec0bb2b069c8953e18658995833854a318769c30a28635d195169f1432b1902651d951123)))
(br 134
(br 137
(k 7 11 0x4a8238bbe084341700e54546c1501baa0f78a0e03150a7210d254edc2eabfd3dcc507ea547cdc056df7c07e77c15a57d8081ac8f9ffc150883e2e0fd18caa5b821bb0d039543006c08a838070d0fc80fbe01dcc24c5c3bcd83bca280d99031b0431bd50350243756b05)
(br 117
(k 6 11 0x8e58266fd1ac1545cc1b02ab71ecdcda8e1dc9a78573c8f626420362a5a9a0a8a219be46aa015ac2a37cd60aea1f5f)
(k 7 11 0x8c2306c16ec018a20359d501700d387e42f80b55647c2546c0c3582afba8570b80c6c155640400acf0884996988ef801a70449503591f154303e0c9d44fb1b030149e8a3aaf8018d9ac14154050c7c29b587c7f20360a066283f2c6ea8201b6e460198d265b8fa1813450343f204d14030266dea1f9df0d7ad031b051533)))
(br 150
(br 92
(br 145
(k 6 8 0xcb0181c899d95f043a18407aa249ec20abec2d8a72ca00c39f100ded5f6164f63e5fb194cd57c515)
(k 7 13 0x55840a81894195ace44a1561bb00ccb3201bac4a1f170541525b7019cb1042caec2990d6c22e1870457154c82a2fda358571d2515c57c515b71308c2112ac8aeb70257e1291dd85d86245bab87c32d85aa25e700e642ecfb2653476354721ca08329c9d872ae1f96115c941f03bb0d))
(br 108
(k 7 10 0x657102eddb2b8f8865c5003eb930fbd865c53ddd84761e1151b46115eef1401bd8a83b17d807652b8be193bc5305b4410065200d7f3975fb184388f819bf42657f39603cf7b390ca0e0f8181795578be403230e265df61d50d)
(k 7 11 0x250360c2284a0e7c7841f831347068e80bacea80d8339c13041b0d01b0a81f9f1dfa709dee5425182ae0bb28a8195bfaae3202aaec225df0dc52304a161f0540a9c8fb28f61b51fe629d61f9a7390d37)))
(br 162
(k 7 10 0x14e610b2a71f07e97ecc10680d5feab9971407e40d83f13a830e08ce94c106ab80ecb8a56072c2b2a52bec5937c698893b08577507e97ec0de3761790615fe899cab87209a955e5babb0e5e2a18c22fd932750d128ea3918475390912ef94e6081a9a12996ee040974e0487bf8a0369c0d3053604cf09a4f9391e9b8f800aca18cc0730b282e19e7a664403b28aff03bb2b05)
(br 170
(br 137
(k 6 9 0x3ca1c01fa3f4f2234809113bc50c3120d2ff40fc90e3f34d84bfac5ad431641a06e282d59448b21a86560d21a660e81d16cdbbfcbf3091243ae122257f60fdd9e82180b585c0d079905)
(k 7 11 0x1b4e1dc0829120ee249fa1d83fa6ff84fd3906aff43ff81fd2fd8bfa07eafc6dff079db1e585a49fb5a1ac094d3b054302dad0b57fa6e02f96b2563dc2c0989b5a5aae861ac21594302eb26e0dc1f0dcba705c109c113682261c5372b50c0310c1fa612b01a660a2be5a633014d3f7017c51c629b8890e0055c076e56c4a1afec1ba38345906a1a685637b050c0305bb1d))
(k 7 12 0x369c9741c818683e369ce08018f82b280a14407debb34a60a3f908305330cff2d43250223360b698a182278bee6e34a0cf105e0ccc371eeb307820a0994a11d7668b7112504c30804df0908969d8120485d9a13d3c16b0520ffe4a0c857cb584b0969d81127c83222fbf79b8224255f2d361013ee050d24fdad13c15943390b))))))))
(br 184
(br 132
(br 150
(k 7 13 0x16ec2ae10ded941deab141e4ef541e754edec6d1b47f38a176c27633c61d53b7b0ffb390240db43f2e20e1010323204c223eb1b41141d345fa0191b8876bd0bf607c9ec0c9fa1842fd5732e28aef8019c9db15ac008a8eb60602960765e03ed375fcbd89a21f7be57c93fa0201377cc88e8a06028601826da04f9396d37e9e4228062e722a6eb23e018bcb57b0104fce44ef41f036dab)
(br 162
(br 149
(k 7 11 0x9ff56918c223eb01c076d115edc4e12186579f1046710a51961d33907c8327914bd93f432a1887e25695ac2da1b9aa460a361ed8c1ecc58d6c7b19ab00222370569cef808dedc710dfa36d680823ad8ec56ad93e4050c3293e4dd64592184f937051f)
(k 7 9 0x7e26628da721f9d948ae23417f579650c27139279ea1e8d86e3e0a4491239797ab29da28253b04a768a4dde9be008f83e0fb07c08b085fbbe0eae07de5120b8f7260b8ff394a0880b88021ec3f21b61df6563))
(k 6 10 0x3b23632500045f60fd410320fd62b28460963f9e7612f63005f6c6f20fd5b0f42632075604c01f22672568028a0fd5b03901111f036d)))
(br 150
(br 127
(br 149
(k 7 9 0x8464ea0aa68560bb504707d85f769a368bc6d5b178d02eb72d64d0c350bb28049adf939982b390ec3b2947d8437569311ec2c92db4562656423a28fa1ef8059cac8f621ac8ff784657c85415db134461f08c4b2b695b7101)
(br 137
(k 7 11 0x43015229e926240c93c16920210cf492ea422782fd1d48e441510c8baa7a07cdc86922e0af4c2b150564b2c82ed6ea86c20bf405c1835279506a1abbec541a45ffea3feade29193e07d6c04dc9f16a2ebf330d62493bd9aa161b014325)
(k 7 10 0x8c99510bfa6289514ec78b688c6f1a04d64c23b3c4b5d38d2f0058fe6b4f4752909b196d130311903226422346585b4693992a884602e16b3aa0a5ec7c290012c985b4644eacbc1c858c501086c20878a3b09230b2518a3b090c22a25356d45cb)))
(br 117
(br 92
(k 6 9 0x242c4ec21945c44848b7bf0ba5b0ba87c451144c2283ed85645b9c8448c912ea12c2114ad7501596b)
(br 108
(k 6 11 0x1749dd4966b3846ddf71611ee0c5bb88961f0bac2e3a7e203f13ab32ce2736e0b82ee246b65b803e9efb0801712315)
(k 7 11 0x22abb0861d3f11bfe17e82eb2b6102af91a469711ae9b080b593c403ef82c55c45fa166ac2cabe7c4591577a57611846a8587d67c74c37f2eb417451642fd135b4b05fa26ac88a16534ab3113211c41c167deac5e0db4139641b13b8aae5415049de809082645175bc523)))
(br 137
(br 145
(k 7 10 0x6a4a2fdf105fab62ac4b0602c9423928a8cb2e9a4956f148c1fc817ee1287c17ee28a84a1fc8f62ab66e2d82123308a9580083ec61005ace43e08cc3aa4a1602357da38180b332508c5c59611543)
(br 181
(k 7 12 0x1ee01fe77e204bd78a30958a832b53c42af21de599830b486175edd305817ee01fed1708c953fc412e28dc562a8e5b84e461287b4f171964a6e3b45c1ae59291e2815032b004e58ba78ecbd6c16dd62a03fc948ff7b17e415a80ac80b24d056a4a462d6ec5780cc9d62ec221c5c04c9b08326305de486242525487c57501721c515b743)
(k 7 11 0x2b04fb7ede51c611ff948792903894c20ff02a0206f2b6e17e88d6c0116c8ccfd41d41f28d4c86d1c370c22a565b4908c2b1506ec3a6118ac5eb64fd04e5e2b1182b37ec1ff7605fa0e3d8b88c562f5bf55d0840e69b08565f9480b0fe60c2ac77618c847b118b84909614389)))
(br 97
(k 7 10 0xba0b10dac4547ef8d67208ff76a2bd802b23e0563f9d302e0c1300421df6d5bab0861621ed443012f250bc750beecf107cfa8560b97812ad9793f574118b85e17e8ec2f8d08cba0bf6dc5c1fe1785ea262265209eb41387e4168a01b148c00caa04eb232b0ed1e658191e6fa1c0edc47e587fe2bec1f22602f975a439e9964faf454315)
(k 7 12 0x5e8586c4bfce4751b130fc030143996309da3c19043b0abec2cf4d50dbc81f691e3aabc482575ca8b5ed10ac857d81baccb2523057eb2ff932b2c2260845b177b024571a67ff57d85827090127bd60bfc971584090ec01572523134df0115adf01ed0c40189809081b3840fb0b4761594515)))))
(br 144
(br 117
(br 158
(k 7 10 0x2ca58ea1ecb2223e1eb1454dc08b59ec25a1f7a67514ba62ac2228498c87cae726fd03961db0f47fd3b56e26435ab2861a696861152da63dd360c34c7f287d89a1ac87e04f4d0deeea698dc010129ace2690a18f827fcf4bfe2685fe1e9b83d4d83591505)
(k 6 8 0x558520173f5ca215814e64404cb55c21ac8560a65a8b982b95e78260a7aea2940b9e10c0a3e0a74cace40fc395a86051c4171c584246e087bec217592b3d15))
(br 137
(k 7 10 0xb6575fb3dab1cc30958171f05299104fad730bff7917503ea00bef120293ed24f5d42ce283e1ed155f62b48af78a86008840e37eec86c256128f4048f4dc7c073095828a8117b15a5fb0c2750f932d3592fd889b80ff1ffc25612f2240fa296e591d586b4dc57d80575c5ec21233ad3b430b)
(br 97
(k 7 11 0x7c04e8ff5b2b0123f92fab0e67b81898562f459102163ad01a97f415cc1c8efd407fbbfc0c4dd41de58cf1965db8219c9f857dfb9d8980a02e7839093b450b0618981c88ba6195ea22616522281604a7c4caf4537e8595b8f82eb4d334d84b38a1156c08efb08df391eacabecd316edc17678df7b3905cf564ac0b018567a1abbec9e40b3c7225e70515)
(k 7 12 0x1d95a6101f9090525164570447cdc57d86b011842469b09ffc14ece42c087d58c12c044c141c8028987c8131fc3630e586175aea03b01051312e24a407d6cbf6228266fd037ef6faa6eb5ec00672129937e810a684806b5643ac18f3e9abecec4f3ae1cdc7691f21275d29a6224e2b04be20041f6b26988efb08b202ff5b25010ad12268dc3e2b45090515))))
(br 138
(br 127
(k 6 9 0xf9750d5b49dcc0f444363b8ac558c08f1456eae6ca18c1fa14b697808aec699605714ffa11fab98c52308c0488b09783096a696a1ffc6b6a282a9b08c112f65354235d8d630b)
(br 117
(k 6 9 0xda09bae583901ff0e0fdeb6a287b30c2c3d72c1fa03e48af6da82618ac04f2c9c133f6d05a8b98ea158a82aca0b63)
(br 137
(k 6 11 0x631cc2cb6110c72a00f5e61d145c54228088e2918e600206821ec9cc27a2a561498c174448caf610b2f)
(k 7 12 0x5f95bbf0606da0bd063f90c6133397ec7e0f8d5744409a2fb8583a898350f89b6819cc17ad82b117563026c62384d142cb40b1b40332db444750e5b7de046d17851110b5d075cb05a88721cf3bbc0c4ca41595a17e8167bbee60560f9271f8da1606013c30323087d7032b6315))))
(br 140
(k 7 12 0x3e20446a6366608c941192b28a7a322118ae6e15c24ec3e01f64b2529012db977d58cbd65a283f1fc80a3e18c453ffe79ee433b252d0324a1303f9530449574a4cc2787e43d0b49907fb99ffc2e8368a4a4606d5e24d0cec95859402eb3aa02a987d1421ea88665014231a3f963d10b)
(k 7 10 0x3e22998721d545cf0403feb402fd5d0848713ea0885eb5958c0d8280a071092b39113b2b40e028ad949f4363450142ff5eb48a561181465a28020dfaa6c4caccc451d44c090f9a670ac8d93e4352dc8ced0366226012025fb4559df430315))))))
(br 138
(br 132
(br 152
(k 7 11 0x26011104c01489682d80818dc08221ac19360cbda972a1ea2e2231994166b06bf97b04163150d811130a86b811b95037021682c44e6dc3282c6505e99aa045fa3042c1b65134490106f93b72e8920222269c2ba2e82002329a0581601f5bd09b9e113f1302649dfb183490db8b9340e9ffc1c8981195b75b0bff133f010359)
(k 7 10 0x20816929058d94593d978020f626290103f56cbb3d9a8184105a82cac6089066a61ac85fa08802006dc1fab61f9503150643a7687f6e060198a3ff8e55f62ff02fb2186ce4a517e9ecff203ef6311115e2e10a6ac8c17b35830b))
(br 140
(br 152
(k 7 11 0x1ff9d89ace03137bc4a8c97cef2f8586ca41962410c0fdc2d9b19170977e1dc480802e0d650d36b4912bfc03f404408c88a0922ce30e040d8c418585f0ce7a070c0244411a717c32b3872a17e8031eb180ba5a18446441a1986ed115f7b13)
(k 6 10 0x1ebd8ca198fe431968a5a201fa02cab600c4af6863605e0c430ec3bc383044ce1499494ffeb2198bf42c32d6817ec88267a8a09af826451d83c80b294e5943ad0315))
(br 92
(br 176
(k 6 11 0x19400ad8d42d3b030cac603251ccc603750743b655f05c3a12e88267e3288ba276024449317c45493517c10b01960d5f69503f703f5a2093c624969d4842fe52c5e24268b8afb2d13b1)
(k 7 11 0x2e47c96c036b1b1d42bed6c6ce48704a244aa584bb1449161c05417275a16aca7f91b091706ad21f848bfd69a5444c4128b15b3917ab117f83f49fa16c4b47c9aec654069c211d4b1390dfa1b02d6200ce46d5f62ff0c6619cd8ca812e185ac60cc4151ca54618581763069a094b1392b4360fd02d620941fa36afb17f8478be40317f8d82ffb1950159))
(br 108
(k 6 9 0x4ee663032634115013c13ac78ea1d60e580107655f059753906222717b16e220c8e5645fd01f89bdacabec5fe1d41fa1d4bf6727f9038bd899897a871783b1)
(k 7 11 0x1eb28d8f6160edec7b7517ac636b60ecea13f42dec443b57f32a338bf47683905eec40ebd8c61db2c330307e8a8061905fb59d50d419d13b17f042c2d1d9ee00edc43989c9485b88fa8b71129711902ca096fa8032d07e82fb2963031198180fd393b0ce8f3b090ce7d7c03608067b81f929193b0bb1c3)))))
(br 134
(br 152
(k 6 8 0x8367da0ac958593ff8b386106f66d598fd8f809bd8f6dffd3298fe404e0cac026d6872a3620c1fa4089e0bfc4e0fd70c3b8b41c15af83e3a1b136d39)
(k 7 11 0x1d84d8a03f3060d1fc8652b3900a4fd014c5028ec0baaf8c6430f6871307e262c8ea56be7784d14f407e26b22fbdb3e417e8fe4eae7821ec7a8a046042195750e501af0853408b1822730e198f41238adc0a10c1b2a835921144f639113f131d6d))
(br 152
(br 170
(br 196
(br 116
(k 7 12 0x19ffca70bfc96533913c5fd1c93f417f80d81538bfe1345fe970fb01a7f95303457d3a9aff41652fd46f145266cdbbe1f902bda2d035447c25fa7f90a3c627e99fe2ff5901d03a75303100abfc433f03df1b)
(k 7 10 0x33edce228ac97fa2898c51591f02d869c4e48d0bfd663fa362dc3443bfe47a0307ba653c102ab62dac8035fed3868d81716868699c88ac85b1560db8f9b8634f07c544f0a85a570fc84f3909eae1f96b0547eb43934c9fa015012da719c2b6e3e0e85a9e034e4543f2bfd0d74e0ab4cff21af7c16da6df4c007c67fbe0c60642b6b22ff1b43))
(br 64
(k 6 11 0x441b0f868591f2fd84bdf07147f8664f944456497be72035840d391b1647db40cd6430999c43f3be0184b018bfcffe7b80b4353d645ff3ff83099bfef7c3f2d6198ce150d1f05)
(br 208
(k 7 11 0x69d38aeb2161f068390b110162202ce70408b0922722ff2fe8c2569c95a392b472ae2ff430fc0fd34ce45f590a23206afb0857911452417eb472b224b097f45fe1c5a75a7b2f5225f391245119a7cafe4aca701f47c869c52c8d1648606d66ec1f0d86cd8360fd0dea21b293fc807cefb914b0d0743617fbce153b7ce73cd772a583f5d12484c2a2b22ff05)
(k 6 9 0xf8bf60f83e5fd0d07ffa734d84ad3943043b0b18e46db45687e405d3b7ce42d0a74e16568e47cbfa14e9c31fa8d7361f905fe164643b4e1618fd5363e7ff1942ca5ef803a7531b05))))
(br 162
(br 181
(br 206
(k 5 7 0x209f42d05face3fe47a4941c519c3ec0818ce3e81b08d95e1e90e3f6f412b)
(k 7 14 0x104410506c8217f8168990564ff2c20dd1f217e85e051b03267618bc6595b710ce417ecf4147c9f1786143179fe417898924302b0c0e0c2c3905a57db09fe4028e44e0cafdc00b082fd10e723e318db3820f9564e40a18ed46c0db40e8be260f86c0c0b31416fa018dcfe65f21f5247ddf064938a2b0051d03248d83eabec0c2da4492d9b))
(br 151
(k 7 11 0xa29d851f202b471161d3016620105fa00f0c1f69ff00cf406d8a0fd41655916401fa360b4e069b84315b08b25d3882abecff20ff9034162817fa9f0c7c2183d5917fb08a7055fc8dca817e88271053eef87ddf0bff147d1b2dc0cfa986823d051f810748620ef8324fe80e130e53fe5a00d57392fde18f8619c898862fdb0d04ac1ea093657190b83)
(k 7 11 0x4105bbe9213626dff03f46c1e8983e83ab8137d03491f03f201f27e8237816ce0ff0be9101eba2836328bf417e8385a17e86c0d24ece520805a3edace16ad40f940341451bc6f2fb383fc618dfcf051f01f9057b89ff2be18160f82c140bc330cacbf7062091f9e500c7c9b1b950565fb0410de521c1f9845afa8232ae4fd1339)))
(br 174
(br 186
(k 7 11 0x538f8967d1b1ac29b5d3959ee04b616b7d1b02888a3fcdc0a3f021693c17ee9c113e9821f889ba3fc71048ce960a3e168effed08a5aee57060d267db4d2d8406977db08bfd2ce253050414f2fd85213c012d1147fbe85b5fc828f8ed4105aeece564fd)
(k 7 11 0x2b0bf48305056e2418221b87e23067147f8e2168058c9ebf97b0ee3f4f1e83f213fb57f20a41831afe41ba38fce28ff837b12c0d831820e1b8359e04163f63e0284b6112c14d60ff2830502ff4b612b0d0832f6b15b880fd1ff066e1e958560bc06bf94b7b05a961b85b17f91f2964fd0961b060a3e3f9))
(br 186
(k 7 12 0x28029ffc07f97f5ad0c193041761f6b253112fd837eaca1857ab69ce54b30b843957f041725999fe56414b7088322b46c2606b2fa4fd10e4f570e9862cbe8bec10d9f948717f43073d6414591cb0e3bcfc3135f0ae8210ebfee57133d03ded116882e0a09be8263bc30383)
(k 7 12 0x30964ff23083f241ac97856944bf7060ccff2830503d4101d385fa0440f6b51fe4383dad28a3fe9cbf7066e0dcff22cc182b3fd4c7bbd81d28bd814bfe07e44f0507aed03339ffd64051253630d8c5feab217fc8d08a120f74635342eb3071fb1f)))))
(br 144
(br 162
(br 108
(k 5 7 0x183ae0e4a425321e8387aea033e53af6e58873d5713)
(br 88
(k 6 9 0x1b4c5178869912b683721b69c806094ce0c6e2f95b71e266c10ccbc5d93fba60274c8f91da47c84a7f5be5ff1dab7d3114361)
(br 158
(k 6 11 0x5c5015b40e704dc590768fb27d3225ed6107e37d301913d357d9c8722ff4327e80a111b9fe4094b2860969cbcffe067f7590ceb25fb4308ace1bdbb69c84a04c1f9f7590583)
(k 7 11 0xfd072bf92fd805368be44500eb76e6e1ba3e412b941aa04941f20a06b3c02c1807fbfe65495b77c3f204d4e4ab0e986e432540be666041434430e235954082ef895cb12b6e1eac9b80fd08703f56c94b2afb430024a40a9cccbc7701e6465899d4f432f9c03e5efad81a35950bfe06afc02b7024a0a2ffc5))))
(br 170
(k 6 10 0x6d1ee164fd1965b8ffc61f1d327016593ff9ec34edc9d0c3d2b1027a0aca3682610ce40a164fd0dc5600deced61131b4044979eda4361b7270dc56050ac05c56d811d)
(k 7 14 0x154c0fc4c2b6757018680a2887f21a1acece7040e41cec2b00c14a59401f9c16d7b12c0a2327bc16d83590dc13f474442bcdfa6256f28498474d5f62ff430ca0626b38371d042d29303f22297ed37044e0c027ef820a608d36fb0adc9c2640ab22660a685e0d0dac15f058706e27202622057116d1d32c19c8154c2ec690c0727b116d02e78e81fe584bc014365250b)))
(br 140
(br 162
(k 7 10 0x149e405898a50c09a180ff3b094860c99d6b98410c9d87a05e7c27bf651bcfb02f21980af22616c76051b294055b29487a6712708732650dc2795b716fee0883f4659559003eec3051fad030cc6d1297fe161b42c0b3d2640eb4652183e4a07d9409f9c04140de4a5184da1f919494d1033b45)
(k 7 11 0x688fa4a0f83f9006f63fa206ec63efada1f4ff20f22ec3413384e0c3d07a3f9d171009b0cf433beb6c1c7ec7d051f3c42ba5be8c2196aa183e8ffeb23eb08889fa2ff06561113e86e49b0a19fe4194fa5fd0df0c32b9bdc21dbe19ffd64170583250b))
(br 158
(br 52
(k 6 8 0x2fb1a8324906e4a3a1e4e40fdc69818b737028f894318c736424919acb699e12504260281ac89a198e837ed031f7b)
(k 7 11 0x943b928e8d5250924a1ff188555c1f8250ac987eb7b4268d73cef37d103e7e1e51c366f6e066281f6d077163f624caec615db48d2be292b08ae1d6182a2592b68284957618966f92d65b4e41f0e84a19175255c3f1b8193f45fe6280fb6ac9c83a07e44b2c92b68280bdb9c806f70a87e94221355c07fab47405715046d676359a7e8089b9dc74ae0f86c1e7b47dec0c9fa7f9))
(k 7 11 0x148115c17144b0ae7302360d92801033d814018882d037b02b18f8657926d8a0d8ce7e0db09c948ca8a11acebd6d1aa3616936838aca185b40b495b44896ca8f80fd20754da365b984b22465405810dc557630ae16ef2ca6b2a00a1a3cefb687e407ea0c0500aafb3fc87205836d10c6a4184f93705951f0144f916c4f916f7d0c03e5bf2a6a0b272da35811b0315)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200100c000400000000000000000000000, 0x72410480000000000000000000000000) :=
(br 136
branch345
(br 142
(br 161
branch429
branch481)
(br 148
branch595
(br 154
branch701
(br 166
branch758
(br 178
branch808
branch849))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x10000000040184000000400000000000000000000, 0x10000531018010010100000100000000000000) :=
(br 64
(br 93
(br 84
(k 7 12 0x6fb1c85fae082526fb510df636cfe6fb47c8162f5fcdf7d6fa11f21ff00ff9667b4127f9bef3c1fe4428f9db17c2885e68d26207fcbf3d6121587c0fafb647d3be4035997cdf6d977d86fb17f34ff2526c8df60dfea2561f4707d9d0013fea8cb85b646fb2fca7ec2b0f87f27f9beccf2be42f9d9021db17c80137f8873d1c770e6c7b66dde9888f079bedb25f95b)
(br 62
(k 7 13 0x1c837cb587ecc33e82f808912f94e78bfd2e148c624df643f40fcf7b8060fed470cfa0e44c5e9c9bfd7dac289f4541fb2b27f8bfed08e2fc93f79e17e6ec3fd37d83fb0a25f9bd2b124c612eda87e87f48f634fd85d7a33c5fe0ff65cbf2d62f913f605ff9e27ec041bfcdf227ef945f28e13f66ff6b3b5b66207fb2e5f9d9)
(br 161
(k 7 12 0x5ca47fa1e4a43a43b247cc85ef78179a52a21785e72189af3c2f4df66ff2f51faa21c8bea21fb0ff8bd510c7bc4c9449febfed0a21fb17a6252169a479441f2fec8f2fc91e6ca8b5fb91e5ea880b4723cbf21449f66d47b5fb8be48f2f5470c1bfc0b29510dffb2be9fb11e8247e781f05afa8998456b13f22b912f407f7dd7c2c05a7e57a3586fb17caf9c8a2457f7d)
(br 172
(k 6 9 0x79f41fd8292753c3bde1337c87ec8f23c8f3ef788f7d414703c0574f663cbf28a367844ff132910b6c8be44fc89f9130169f9417d2f)
(br 183
(br 40
(k 6 8 0xbe27e45da0dea8851478ad04515f331441fd8be4392895829515f4fd81615c885413fc2c5f6b159c8458f7f7d)
(br 51
(k 6 9 0xcb042e77a14ce81615043c2eb7f02bae5ea88ee21d90fda3e4159797c5e94a880fc9be4479be75cbd510fd8d61be45ea09497e5f43fe30afc426608e3fb37f82f1a7588fd76cbfec3f3a9fb)
(br 7
(k 6 11 0xfd9325102f9bb7d26837cafa74d91fda7ed1c06fb17ec9ff769317c8bd7d47e88a37c9443f65f92cd260fec8237fc180ffbbb2d7b76626986ff39a885137fa69320dfe3fb514fd8cc22c78890be57ce48f7f7d6b)
(k 7 12 0xcd11fa0be5ffa03fdbb75a0a3e5f4774d07fd8be43f21f514a39a9fb4706fb4caf9887d1904c0fc93ec22c79b2be5fb17c8fa1bfd7aa28fd0df25ea887ecbf20dfe2fb9a8828859bfd340dfe3fb514fd8cc8f23dfc5f397d6b))))
(k 7 9 0x36bd80f7b11eccdf23a0fec3ea0c7a281047f61673b347af817e72c2fc9aef7dc5f27e427f8bfb4fedeb9a35445100fcd99c8f64947a2820deb9a8a7f43fc7874bd46a8be80b4fe8e61c8593fcb2be7f9))))))
(br 98
(k 7 10 0x17d1fa17eec3bb209d47fe7a3e404d780b31cfeb3701d6f8d024df2025328b9a2ec2f1dd9234dd045cbf13f25fd90310ffe7862426e2634cac331be4766f47e85f39947dc9e0adf8463b11d6cde3bb24b86890e79880ea7ef3e7427ec84bf04e786f9178d3703)
(br 97
(k 6 8 0x499bfd7c2c8f2087fa25d3fa4b89afb58610b0de821fe97dad1fa5f90dfe1e8181fd8096f9fe9bfc7fa1bcdfe25da40c6f1fe82f1fd8d2defff4119e060bf2af6f099d2b)
(k 7 10 0x6ff38b78011730a281b849bfcdf203a6f93700c483114404bf2184018e51f6d60191806626f98947e9326c94837d9b9fe447ecb5837caf9b2a21b2b79e260b6022fd6c9bb2a26ff0d15bd9033105f93702e4c9fdbc37f80c3f68f92686f0309d99d8d))))
(br 40
(br 84
(br 68
(k 7 14 0x8d1881377d8627222bfbe869eb5d800f5bfbea3e41f00f161441c075ff86f98937f801ce4bc1682dd290851fae617e428eda24520efa1ff0571207fc0dff6e62eecf07f60a2161d4fe90f585e948bf25e2f4a4c6ec1c249903f910333cdfe6f9062eecf077ac289646f94fc8bd7d73bb0753006289bfcdf21fd8039928c688b0beeecc1bfcbf22fbbca5451e0e9fb)
(br 50
(k 7 12 0x72102103b987fca6d203976ba1fb4bf80fca7f437fccffcd0f0428220a55b4072e882d2afb144513ff9b4144dfe5f90a41d5f79a03a545d00d066c1d2f898de47e803b1094fe85f944825b43f2722885d0846947ca0a893f58ae11bc17e40e82a39afe160df3120853f62cc62ee8a97842a2120e560a484119a29fb2f37e68679be4de5ffed91fa1f91f)
(k 7 11 0xacdfe05f967f8587f8403b847dc43f0040a4ffbc2148c55f2ee0e01e3cbf20fc213b83bf8bfc24544090fc8fe41fc91fe2f907e144dfe5f947f807510186ff6f7f03ba893fcbbe1075367f8584fd85167f8bbe11509072b59)))
(br 68
(br 134
(k 5 9 0x37cbb85cfd1fa0dfe6f95309fa0488a228fe5f4840a2457f2fcbe82fc849bff2c290787f29f907)
(br 144
(k 7 11 0xe4298fe7c41cb154fac188391a167129f902c241d4d9fe298013b0dfe163e80e6ff3fd988067d01cdfe29d783fbbb4901fb4887e4248531f901cffe16721fffc41fde2d983f907e43906f937ff8c7e478839e26ff3ff805a0bc4dff8aa29fd03137f8a20fe20241c1fb17c916009f16b97e8f16b4fe8389f9468620ea6cff59)
(k 7 13 0x4fc839cbe83a03f9bd27e50447c8be407e4413ffa7f46d441581b7b741fc80164fd1c8be5040b4fc83a8916defa15857a227e5f4019c87f27147e97c88736f288f607c8e7bc7b0a21672821444c1d0317c8620fd9140591fa8214cff45446c6fdd22451072b0f)))
(br 52
(k 7 13 0x3c51e39078ee46cc83f1737ca9865f8af84c8cff0be5457fc47f2012a60bf2e22f95f390df22fa8878386f28e68e41fcb343c17e4a607910de3fd20e6b3fc0fc829a8a0e6f58da03878be4038fe46f6d7d0626f917e447ea645f98b1453246aea986f9084c43fb3025441d7c2c071f1622a0fed7aa20cd9fede0aa3e41fc857841d007090302a0e3fb2f03e620499b7c8851070f2b)
(k 7 10 0xe0f0079a9fd01c2a00f7a02094fe8bd0127fad847cf15f3b1601ef4af9d010df220fc809414ee6a7f7ac4ea1fa662f5441c37998bdbb198ac8ac86ff085f44eac804031bfd4c47aca3f46c05514a28f91be44eb6d2b23))))
(br 32
(br 84
(br 50
(k 7 13 0x1325d03869f70782fc849ec51cd0a20e7ff00c7ff6d0bf20c4241c6f6880ea39bee7237acc019be7440851fa1fd0b3090729517f0b06f98916c2fc8c4241cac18e883997bb8096f7fe8a26f0fe9bfc27c8848d1441d6ca410858520e6bfb2f37fe69c80e3117e417988bf2b62315d911a0bb1a9d6fcfdd0de4f911a13c202574099dcf0316c3109071f)
(br 62
(k 7 11 0x1fd9ff5dc2fc85f9074fd823c7838bfc3146804c8944dfe6f90620ff804dfe5f90522f90a63c620e6fb01205785441cac5fd80fc2237844f91fe85f90fec42092342fc8394a273f6446b3c8d0a4c7b40c67ec81ff31071f)
(br 66
(k 6 10 0xc41c2c27dbc45e0395b6418c6827ec5f2a23b98b641c2c7f20388c2883958a86798c686eb7edb79e210df22fc9bfcfc4503fb290bf24fdc7a8829511dc249fb2f077f)
(k 7 12 0x5f90b07eefb2018f8317701618bbe7818566ffb70241ff43fe01c3fe4f9db0a6efb0a6a24ffcf00937f81d7f2dd25c3bca5441ddf60520ea24ff4fd8038493e40bf2127fd6c9df6ee0480e2911a2447f20e2f937fa884583bbee3c8dd14fdf080197bc59fe4c80f1e68b842c7f24481cac22c0c6937fb784f901c0731770905fa28f01d453f6ff6e6fb))))
(br 68
(br 134
(k 6 9 0x23f4008dfe47ebb9f9be45f905227da8cdfe0a5b29fd0df24883f4cfff71fc8114a3ee52b60191425fc5e80dba521fb07)
(k 7 11 0xc5bcd10e916316f04129071dc123b8253fa8fd510b13f27700c6ff038491f207f7a3c25e07f65a1d1bcc4189be7443111fa8223f744379be45f9158ea88788b4fc87f60123f93785f28203f90717c9bfc0705f26ff2951004510700eee0584a081f8b2985e5ead8ec1ca4c41fd805a9b3fc05f0827d9bfcbf63f904fb1d1487ed3f26e81c5b378e8de6ff09d95f))
(br 52
(br 69
(k 6 11 0xf1735f06f95305f95f0767f91a17e41f644fe8dfba911f1325e1987958d918975720e6ca5c4218b652e18909ffc0fddc84959afae8a6336f37f9b20cf465c420c5dd742cc4fd91f76f030b)
(k 7 9 0x1757e00ecff0b15ac97e19ac80b8b2880b0ffb97d05755fa269a516084c41c3e1186ff690921d3f5906f93dc4c3f6b7b29f914c118be16a62b690be162bbf13f233e5cafd03a282887ed3f21fc7ae87e3fbd977))
(k 7 12 0x70bf44b2179bfac01d443f6da0485f9eb0f01fdecf586c9f909b22f5446cdfeb202f3cb6062afdcf3676c9d6c9ff5ad3fa0365fa21994d445107f61fb07f60fec6cbf67845b75836198587f864406cb797aa27ff4fe85b583159b788fd15afd45fc13f27fb21be40786144dfe28819587edb4d907f37ca65ac01fb5937c9f8bf3b38603fb0541fb59d93f23f447ecc88fd03f6b25f91b8f23))))
(br 24
(br 144
(br 68
(br 102
(k 5 8 0x13d6628781f90fd8e744b585f22cd1f22f107f61f91dc12d7a63f9)
(k 7 11 0xfecd90fc7f637765bc74410bf2265186218ac9663f0629f93b17c8fe4348c42ce41df429c687c8f0e4b3cf0fe83eb60b97f647b748f0391288177a760e5201f3221bc63ee161c29f977c812623642ddfc402cff642fcc583fdf882c9a0255fa1fd9be54c0b06f917cc79066220d3f209d9071fc82fd81f322c3062261fc966cffc50f0a21d0fef642fcc5812124df2afd53364621dc1216a20e726ff))
(k 7 14 0xe6f0dfe622fc812710ff141e0cd9fea67881c50409491263f22f96d391443f60c50437fa8e28033104ecc2d8485f9715167f83b58b29710abc048391fe2f90fca617e4a607eb2a20fc2cff05f98b08fd5d530fcba0fd6160a31a523787f63a025cc8b03ae8ba2fec1c7f66ffd9))
(k 7 10 0x2899845510701e0fec3f228858bd1c7dd447c1c0fc81e16a601e0e6f90093303e68450771512b831f40ac0e440f95b89be41f308dfe1581a891803f087b8be4f66f91fcac8450ffea273d608c2fca280e066f90b64507512b08c1d0c40d6c1881f585b073acb62303511f37))
(br 52
(k 7 10 0x18df8be4a60120485f9517117c8387e1ff58bf04b3fd6d4dac31027ac0fda3f42cdcc6f94fc9dc73095337d80947e83107f5d64ff013d62f90706fb1fc8fa04aeecc3f5118b3fc0bb6631f767f85d3f39eb530b052c527d83bb99bffc43f0b037fbcfb837ffbb7fc0fec743f20e8a49f61fb00e89024b71bc23f90a45f90b63a7e0245f26ff39d9)
(k 7 13 0x5b81feb3ca37bf087e73b2367847d6c91367c4f11ac0beb07f66c9bff854d9fe6c91e59816a28f3700723e42cdffb3c2144dedc074585c07090627e02947c9085c68522d82fcc5a7ecdfe0e6e2f91fc84fd02e07fa821fd0767f8070fb3fd6c03e3167f8393ffac02eb66e7e04fd0b77c84c621887fa7e3e84c825f91c44fd9b824dfe0e2f93903fb8b00ca41fdb64743f66fb))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x40184000000400000000000000000000, 0x10010000431018010010000000000000000000000) :=
(br 154
(br 128
(br 97
(k 7 12 0x20700896b5eb94c1b51a48fed1417fa0c17e4e416b583a5f903bdc08a713fc2240a7f4044ed38d54ebc62be1c8a30620e8206125f87407f5cc3a020a45f9bb2ec122a049883b8ab81aae5dd4c298b0a5060ec0bd857948494cbb04c598b780de6a283b0205f9b90ae379b4e81070523b16275ac03fdde9d4c1d1ee0420ab9460e94afec626fb9118f)
(br 101
(k 6 11 0x62275cc04bb04ff5f811363c1c2041d7f62297e4cd17e4da0572fcc083ad8ae125a1895c075f730a5bcdc07e83fcb34de129d06fb29379bd782937310de57290089fe4264c7b6b1d8f53)
(k 7 10 0xe9be416af8528a1cc1681849be438b99340aa0849157309572b0392d811888b291d28c6220824a48133c490931735737f838ae0ff8b40eb783a0ff8ae5a0e6f92c4324d379962d07452fc82e3702b4617e746e1ff7313a0fec5a9f98b6f02a228b4d074afb111e6f903a66d8b58fed5fe4e8c89daf73533f)))
(br 168
(br 172
(k 6 9 0x3bcbf26f910421a7f5bb9610cac43071fd80b55fecda70883c7a280f903f42e0841c0cd05960e8b1e0e2420e6f957)
(br 184
(k 7 12 0x5e99b988fd2688656070e61fb10c6a16be3fb0b42fc81d140a83abe584ecc8181994e9c6b110745264451483abc783fb279ab360e79e37fa3e4350cc0fe5ac7fa238a0ac451c11fae6ba99a7d11341153998a762cdb98a8160d42d7ca4035e8d33511aba3f114d016ee5753003074fc80e01abf4075771330613fca5823f6974c966a67806575d11094151)
(br 196
(br 40
(k 6 9 0x8a019ac7f22fc807032bfca42fc85f90ff87ec8d0512b57f83137f987bc2b4147e827f9a83127f9bec57fa44b32d11070911e510703f600fd62237d83f4296d044d66a6f953)
(k 7 12 0x1595ea6d66a2393aefb2dc9d6b057ebbef85a79e4e9fd789d930d32fdcf0679f6e4e9c412d662148bf215cc4520497e41fa17e4d6da0241c51332beb1103fb07e97ca5388a627fdb9461994a58039499b59a8bfc2883f4be00fd83e99be4071fd8d61514a8853a203fe17e4fc3f47fb58da0395dbdd80e0929a8c52048ccbf3d62216e8fd2347f28e344828a57a30066b11fa96cfd0a2a79e526abf9))
(br 208
(br 40
(k 6 9 0x15c23f41bee6c1d054428a3f40c5f0a40ff511c4516884abb9837cab8cfd11fa3983bb86ff0732937d8384a8a98a2158fec1fc83f93115c1ffa21bfc27621fb)
(k 7 11 0xfd8cec43307ec9614a985eab998aee60ae0ffd10fdbfd38a607f8577311fa1fbd10e6ae0cddd450403ab8eea2526a4785f95105f9510e7768fd0033583fc5f95133412cc0314e9cbd1addc1222a3620a3221fd23ca2478bd915157f825a8c887f59fa29a3c730dfea63351cf2908d5357144335715ca546bfb08b0fd9fa388d01fd1fc99ab83f6d7a2bf9))
(k 7 12 0x2283fb039ac7f22fc80701c7f6ee1441d3f29d045d115c568c5f94fdb99161fc93a5f905f92b02257f80dbaee688ba3f43fe23f4568f90fd85f946837d8626a2b57f837de887ecd118b9a3f42b87fd1a3ff8aeaff0ae82157308b668f2d07092c427e4df62bf576bba226746346ff00fe42744df60c755fc8d3547e8a23981fe289bfd045ab10753)))))
(br 144
(br 158
(br 52
(k 7 9 0x338b04337c8869a6ff531344d090df22e1163fb4d0c4df2260fec3137c9bfd1fa10c626f910c20e282f939b31fd804a3f50562588414fcd6b0a61ff1980923f66d056262206ec409bef3c5e9fe457cf09295107)
(br 220
(k 7 10 0x9fe690fec29cd05262024ff2811fd8bf90a74e7f90128fd0624ff338157f85b9a0e066a22cd347f65201c7f65a2614c9fd1bf58a21701b83a89487634392d8137f807432489af60dc4d47e908d66ff0127f93ad4f9a109ce041d44408cc435307047e8bfcd5029a3fb41)
(k 7 10 0x6204874d6720e8823f97b37d85313f21487f4c45303a183329a0a8d392f343323f46b06fbcf2fd99a8fd13fe75c899a37d813d67ff30dd68f927f83c08727b12c1fe41c964ff01dae54057cf2927f83c08d622caea2822290cb423f534a70729cd35)))
(br 68
(k 6 9 0x4893fe041c31c5020c883c0a7f43f0ae51758c4dfea618874953d9497631112ec049bfcc54c1c07314f6e657144df28fd83)
(k 7 11 0x39c58f4a204c3f49570628fd3d8530717e7ac0bb3fc318303227d9bfd5f67e76822495d663a5785f9b301c075fca0d9a865a04c070fdac544b300e1d149c87ed63060385f206f9399dbd9ffc40e1876b1cd026666f10596e6f63f91e40fd3fa024c8d42f907c30fdb3fc28888d45383051071983f8347e9d88fd57410af5eb32d0af5eb31dc56b)))
(br 152
(br 108
(k 6 7 0xe4689cf284b4d1987f4ae00ce45701c0c24218b8233a1fb37c85722838074501f5d341fb09f6453351)
(k 7 11 0xa30737c8ae5100ea3ae9a2895ccc01d3fb861fb083392652c574c88a893f47b123025fd03a5712242a303860067fd11fa4d2137c806a2963d80e53390a66f92fe8a697062b8124d30c247460ce54cdf21ffc1ac7f3ae5fd2042fc97f64401c260c03c893467027211a0f03860bfa538fe4e418d5fe83239aa29fd0b))
(br 176
(br 64
(k 7 12 0xc42d2937c80497e4df23a0730907cb1345f937ca2815239043ff5d838121b85c888f5e83a691a0a816520e1fe80337d8ac17e41ffa3e66c0733e40723f47f3ae16820bf2313737cb980bf2e2568f90ff4cd444688d4e9bfcbf26e5d8740300f353a86274ec820e9bfc6903332b6f)
(br 72
(k 7 12 0xe66f90126f91d11f9a1be4a607c54513f201d3f219c7bb866e20a4713ff83b3cba12a26f00483c89be429838126f91d01d1e039be514530370717c9ca444d14d22bf99500e1ff23429070902f907533fc83a07f8c41d8394c1a886f91326f1a4597e5bcdf600c2447e8411be5cc1c1360dc4cd441776f72cd9d1447603336f2b)
(k 6 9 0xb42d91399be427ec075b049be4740483a3c0737ca28ee30ca617c83a7e4149bec162b0901d8a1341c6656e2a212cac4ca9c684e8bfc4bcd2b336f)))
(br 184
(br 72
(k 6 9 0xe65119f2821a3aee62ba0829b7fc7ff41517f0a2fe67ce2862198b49901d9fe531e4c866afa3ba2b8663ac066662de1cc1c0333512b)
(br 56
(k 6 8 0x22c8fd29ee857d10a86f992be1837570ae662bb7e1b3edfc23ccc1c8fd15d4c3126453418f2674775ac3ff8de5fd066a26fc30b)
(k 7 10 0xd605d352c21b7819a58e35ff4123a89586f8325896258bfdfc076b15ee8512b3880727fad85717f8a2162895a58335323ca20ed786039322883e18014b0ae020a74c1c8fdc36b0415107258512fc81cdc3797f46f37b902fc9b91fade1486682a386162b80b331760e03b4fe98a3e4cdb5441bfcc4439d0865103336f2b81)))
(br 80
(br 208
(k 7 14 0xff20c1e2858661342d1fa96038886f1d07f917ca084fb6ff807fa89bcbfa1aa4ff813ff9596e29b58189ac9fe0e47e9a6096521fb27f95c0837e280eee37dcd814bf87ec0c47e85819988b652a211fa82de5fb0a20ed66117f8d10fd95c37f8163fb511457f60df28fd4704e87ef4c1c01c763d4dac5108b37fa89482b031d0cc8fd416f5fce184cb5c782eae27e413eca4c51e436fdd)
(k 4 6 0xbfc01b9bf8297f00ed60391faff0386dd))
(k 5 8 0x811cc3a0ef780f5c03398491dc53903a7f9dd057910ae0fdc53fc916310df293726fb))))))))
(br 166
(br 144
(br 52
(br 78
(k 6 10 0xae131a0077722427c5ccdfe0bf20e2fe3473070feddc08afa0f1a2e0aea6078d09d50a6de2691ab6531701cb653093908f9077080ec7c681c3fb7700f1a2e038bf215d4c0f1a123f9)
(k 7 11 0x17692299f4c429989c8e2af47899048be47753311fc84b8c41df418839c962af2c4c47f21f903f578e2623f947e83dbe98838338f0e647e8cddcc54d9fe3891212af4780e2922c090737f989bec01cff25d378480e2e012668fd07f7175e01c3fa23f4bf2e8df6a6ee15cba6f49006cf91bc7f2f6126205d4d0c2c11e3fb0499c583f90fa09113107e9))
(br 184
(br 186
(k 6 10 0x2d14b4fa016afb2f291cc29d383e6e0f88948520b49af01fdb79bfc01d3f74e0bc3fab65329d91624fb1f5bc2f07f60fef5c5e7fb208d64fb293100745cb43)
(br 194
(k 7 13 0x74948c852452d0674e530b1cdec3e82653ae14a78760387f62f294504fd31125bd8a723e4a6522bedf49f7b21cca674bef596c6a75809ebd911052163b15c761485a78bc39cd8fa9e6fea353205b654cff61f46dd24fba7310ec0b6f00e03a98587f2d0c031f46a520ce9c7d4be905f9ad0a41fdeb914b4637dd98f)
(k 7 10 0x1be9c23f43331a72587f42c4de9c9692430bc872211fa66b101c375b48948eb15c1f252b12d82243914fe99601ca63c1101e9c03999ab58410feb2c296f0b016de399bca457dbeeca9b3fc11046bc249f444c43d9321fd297b88fd4fe8f8b13d9b8f73731005171fd2cf9)))
(br 40
(k 7 12 0x330e957da29f80678a5514999b6303e0b57d9786607ca62c588d82c6fb5307cdc3307e2c416e8dfea60f9ba4816353a43e220f9bbdd78533e8dbd222039f4df61f41c8fd350536b113680b7d3595052b1a70886eda4fd06b9b0714cdd08fd1493f4ff7aa23f43f34e199f4a60077b7fd8fe4077de9110070fcf587cdd5f66212aa6cff1bec7d148667dd51b1f42288998667d07e98f)
(br 196
(k 7 11 0x2918c6e3ef4a48eb70d882d1fd9489f9630fe8886a37dc7803fbe157c8fe4df609fb1fc96996a62bedf4476400eafb7d372be457a3d4cd45fe3655f21f45ff6e478fbb3c20fdac3eb5989d61694cfba7b222169d672478f6263f937d91e0fec5337fec9b2da96bf9)
(br 28
(k 7 11 0xd93a7ac8629d388b3eb3e47598b675409f7abb2963657f286da07e03b6bef596e33f656d7f20f87f68f07f623754dfe27e43fb053ebd537fafe7652c1bff649d1881be75764dfebf9433a4d447c88f96f0071f17c817390b757656cfa01d9fe61858073907eb617f62fd7abb2a74eafb)
(br 192
(k 6 11 0x6785f3b2b63583fb00c621fd948dffb22214ce927d98a3c6b09f63fb14cdfe02d4ca7669c058523fb02cdffb26abc40b7d0d9d547c9241fd13eca4c415c1ca63cdf63e94faa0081d24371f14e6ffd943)
(k 7 11 0xc5ac03d91114c2969f49ac530e80653b34e3650c18a3dac24d1fed3277acef64441d87f6074ec166ffd93643e37fa1a58e647e8cc479bcec163a13eec403a2ccc1f6cb780bd95329a757d814eb9d2facf9027da5ec8d94b43d56d)))))))
(br 152
(br 140
(k 6 9 0xd8123a63fcb88f88abec070580e458fec7e0c07f723061981f2fe8fec0c42466061fde688825b3e43eabd2787341fdc880c4862422126e7f92b)
(br 143
(k 6 9 0x826f91f84137c968075b2982a310565d33d109033bb15688e69931711a31a0a90c1c99265ccc4dc0c07399141603bd)
(br 135
(k 6 11 0x4689f92283fb1d1f3d803e909fd911dc8311ddb8807f6034fde682fca0abc8d3fa6e3e2a4e81ccdc7c573a060ad16f50c29c68560ba762c22f356c9d23371fd1)
(k 7 13 0xda0b1589d4919f2396d03e5ad70390fc96d98fec16c896ca61a227d843ae3e35c7cae466415688fec218a7a3ae3a16837add13466c430df441fee6066f900aa0969d33a920300e9fd3887f23db3fc36e9007f59f3779a5601d253f2fa0d9a2162b1cc2a23f6bc1f15e8e6826958f83e01344accc0ee203804e688d3fa3e6e3fb45))))
(br 128
(br 134
(k 6 10 0x1df4dec60b4dfe14811290733007091b948fe34039487e7a6f9570545a0d4223fb0441ccc0c268b41c073307a19a78091a6e0a53c3b87f47663210ecc69f9077d45)
(k 7 10 0x66b3235cdbc2fe34dd5db4030d91bb9c69160c9b9f95e41988e6318b336f2bcd93dacca5142c4915c54fa15837ddc81f091bc5c3784abe60f651f21f58cae0fb6716148498d33e60f65bdb4155d8c46f11bd6fa0f82b1a18cd8ac26b69fd0e66c84fb17fb7948defa4fd37dd))
(br 80
(k 7 11 0x571b031076b0336f27e95b684166bf95e2cc9fa6fb25a0e4407c82b0300f968a06266432b6f0cc0eaf9a9fddd01c2be890d2cd60cdbc47ee893a8627e4330384847ec1886962effb1ec21a5e6a7f5b42c330fad6018d87d450533e93f4df63a9f90063634c7f20aeeecff536b33078f)
(br 72
(br 134
(k 7 11 0x5300367fa9b5837ccce89b6af5932eea7b22355c4e81cc83d571b22a8a031ec74df27e1ad5ccc0dab80c091becd63a0d83a1b37d9fe4153dc3f937d8f71fc8a7d5eb0fbaa0a88bee3f9d3d9b91aa9fd0a68ff1ff7c20637f47fbe94fac27f4cff53d3d90637d7f6bcd07)
(br 140
(k 7 10 0xd8a00e441f7107cdd5ce1024dcac4888f846f119bbf80601cdf61fe407831f0670656e20387d726ef62e47f23e1388d84e9fe4ac01e88f856118fabc2b007223fa207f741fd9193afbb3c200c07831f0a48a5d8c40cadc4d1709a268bff5812e12b37cd)
(k 7 10 0x4fca295c69a0c5613f5b22b67c8e82fc86cc6eba6dcdbc168cc0e527357cd6d1aac56d03fb29ea86fd90fb6c1ae41bec912b3fcae41f215e446c68b95147d01fd2939b7b681f4894d9c39a4b7818d1378480e2e3757cddd)))
(br 56
(br 184
(k 7 12 0x2f55c01c651414ce6ce4cb7ea818031700cdd5f741373ae6c60380e2d2749f95eb9b3892d11fda286ebd572e5bc2c03b380209f9d97d0a676360e8a036a60e0646835a080999b265a983abc786cbe9b267c85f760cd900e8a0b37066d9d5dd57d88f014580e1191ade0a635f787642fc81c6f0b0465a1bfdbc8d7dd9377f2f)
(k 6 11 0x2e53fa162f001f5a993fa162f5fc8e6b9dd08b7219c7f2460073a4fc91eaf085ee2356e4571aba60e6613f43babeaa985f9238f))
(k 6 10 0x1abba25978ae078f7f01c03c7818198fe4330cf87544b21e685a3d148d02c0c6a85de8776aa981e3d5d3fa6e85734517542290da2979a160cc6fb47c9aa1f52d5ed1cde12f2b)))))))
(br 172
(br 152
(k 7 12 0x43671780f8fecbcbd572909f92f33b199abd0365e927487c049180e8e92159d24629b30169ca7f46e561b431fda283902cdcf448d686d7313ec169167c86db30f9c8923f91d07127e47f29206c7f2231fda2808c0838da56046446c3f66f9)
(br 128
(br 156
(k 6 9 0x27e43a4519f259bfb788d6f0bf21d228a6de9215ca45427e4451fd949b27b36525bd1f3aa2b807cb7fc0fd6306ff08634a41ff43323e484a55c9d0fec9f963d58f)
(k 7 10 0x6f17f4478395c1ccea3c7431a78523ad53f875c6b99cb7be8ae1f41c070a4cd5c23198ec78a892730fec9f90a46f91e87f63a27e408d24cc7f68a59a04da19e9c7b8adcf342b811fc9661591a332fec0883f707440c6b9be8adb59f215baee649d56f0b))
(br 72
(br 146
(k 7 12 0x2357692319126407ef6e8f85e9ab3a9fdeb2dda6eb6d13a8ff6986607eb812b2f5aa07c7f7020fec7d290fc3fb37cb691a0df3d67f1fb20276722374fe3c75b686607812b01fdaeecf8413811f1baded507f66f8103f9d37c9bdb437ca3429078fd9f703fbaf11a8a1481f87f675151b7647ee829bd0a63c1c14b98fef67340bf85146f91cc8b7a4880ae6a28df3c23fb19a8a0541fe6f98f1b)
(br 140
(k 7 11 0x13aaf0a45757840a41fa2a14bfc782288a726e8f7b1cc8a13f7052734918e44399bbd87329f77f2ccc6e10a5c4453fc78d9bec31847f839493ec08d2674de1fdea89d8d2f41e043f074fe3e8ac6c7ec852076341fd83f780578436468a0660f021278503aa205ccdca47b2cc8129f76f4106c2cca47f7ee262280781290c693220f51427e7ad06c64fbcd1f)
(k 7 10 0x769f90fd667a8a0cef55c15f359f27589f9632bbf85403ae7d73a4e8381ce6b79995b68ae149144d13634077ac8cff64563c3795f645701f2de15c07cb795a7f644b32cc7c4537815f7d566ecf08fe039581ffaebdbc7cdc31838991d2b8577d15d98fdd)))
(br 64
(br 184
(k 7 12 0x30c0b8e60e726e5e15c03b19163c541f07f73a0fa9fb290730d5f203fa57098a89fd09f9077d737719c451f4a41e5c3f60ddcc730073957c91f26ec3290e60e0a7541fb8d7d2fd915837571bc621cfdd27546f15a8a67411bcaf2209f967630cf7a4fc87f68a339b26ff6f731fc8e65707f6d504fcb9b39363fb1fca28a81fd0a807674fe853861fb0b)
(br 192
(br 158
(k 7 12 0x1d18a7e43fb0671b97e4744fc8623fb0fd9be43cb983ebdb683fb1fcb5467151d19f227f87d07bd5707f63683fb57f8383fb2cdae12d937f84c3f65233826a383a7e467bd1b20e5fd8671683a3866463fb4503fb1f4e80907e5ccd91d37f89943676f)
(k 7 12 0xded94795a2a049392908f93bec3ea3e4dc4fc93fca5fc1c0701fd94838be401c246fcf29371f2742fc9141fd8ff1e520fb25e03117c838f80723e45f207f60fa6560622fc9be41fda3ca423d3fe0ab694f783839bba5cdf26ff2f44f641f06f91f07c4c8937f88f2fc81747c8eeb623e46fb17908da8f4fd9483ecf080e378863fb4c9f4ac9fe1fb))
(k 6 9 0x39be8d515be8e83d3663d14541bfc4e8fe4430de359f2cee604fcbeb3e4df21b98417c8bfa1f919d9f2de3a0f4bf2cb1cd9c46b3b7a28586fb6c80e00eb62f923e47c4ff372f)))
(br 56
(br 184
(br 158
(k 6 9 0xde3f907f61fb01c07ec7f6867fb1bc1fd87ec3999d14454fc845676f1fc87f4229b88af71146c19a2eeea82fc8e60ece3f90e65fd6e81fd93fa8a361fb490d932c1c7f68a5718c1fb6715)
(k 7 10 0x3f6fa379a61fb1f08b1e09f9d58f23d5f74730bf21f4855c9f613ec298fd50a4e4bc4fc829077701cbc4fc87f617e5bd3fa17e63c3f7b21163c2b93ed1fba00399ac93ec01df4a63f54725e3989f90fed8c075e93f2038fed1e8a1fb1b))
(k 7 11 0x2fcb389f90fecdf21fb19c0e1503f66201c3f64302c54bf603f693ba4681be43f60397a4ce86cb99786f90fd8fec0a6edb2929f9e1d538805ca774297f0cdc22aae039fc03f08aa280701f85140701f84df21fb8f))
(k 6 10 0xfed3fa8baa160fda950c27e42a57355142c159be42fcb397a4fc8987ec5923f4bc8c0fee440fd8e21fd3103fb70eaa442f3104fceaf097a4fcc8dda481fb388130fdc8d98452f3f837ca3f43f71e6fb))))))
(br 146
(br 168
(k 7 12 0x289aa0fecfcdf223ce6031308daacd3363d14431228fb39523c86048863fb37f919be4b43d27e401d26749f9cd478766f905d7a4fc898079d27e58df40fa380fec1ffc3aa6d1328fd8f0766f90066f9310fe436a3d7f212c2221a3e644da8f3fc83fc9fa092da3688fc36ff1103e8fb0fe4620183fcff32a05c1f4707e752c6b350c43fd239321f9d1d67e1fd91111fad92ba64671fa7cdd1)
(br 80
(k 6 8 0x39a3bb9a11fba27d8f09fe04ef51fee00686332b06f92907c3810f4076b0527d492b0df2d112ed60b7d00f3a289be4a49fa2b8d69a07cd6d)
(br 72
(k 7 10 0xef4a8d111f083b79398e523025e1be4fa6c924b4d90fe89de03296d1a20f81ce65129816efb899274bf2021dd5c9fd530a49d7d0706f29490e18b2fd11f01fd17968a239144725e07f774a4dd374fc3fa2276343f2343fb76dd11fd6e1077dd9cd)
(br 64
(k 7 11 0x1680fa8ece8803d90163fb073983fb51290ec1fd968766c96b780fef3c2c019bfa8e312441fe77a23780c51d5132072253861441c13bd06cabfc1ca63df40fa3f4d101ca7640feca580e1981c9fe147845147cec80f9ceca5978d9319688fd0ce3fb3a20bca20e28ec94e188fd08e4ff0528eb20e066b20223a7431ce93fc1dac5905e342939a349f907d97dcd)
(k 6 9 0x382907d9f725827e4f4c65a07cec27e47cf417a201cbc7a03a894e18de29264afa3ba4c829bd27e447ec783861c78394dac5ea74bf28fd97d)))))
(br 156
(br 184
(k 7 12 0x1052433d1104524ce8a580657430ae914b358ce23f5bd3fa6a179bc3377d8541bddc6f9d33eb02f5d94a48540feccf47840af0852338af58f89fd02eae14b793fbd60bc5f914b982f2494b786f6d17bef0ec89d632b892de2b81994a4b7bfec3d94b44570a5bcffe68e29f53fad6222b93a4fc9982f9d1145e3fb0bd3f2e608a5f919978ae7a4fcbe8453b02c3fa2089b3700c5f1fb29496fa7)
(k 7 10 0xae14a283f0c57f26edfd2148da1bca4fa6fd213f2960be644d418f486b2213a52c6573a46adeda1bcf62214ede63d26ebf927e837d888921bcbfbc237b6f4813370bc576d1b114496f0fadedbd34fd00636125bfa4359115c0c4ffb11e91ab7b68dc9fa7f9))
(br 158
(br 128
(k 4 6 0x13f2fa07f492b36f0ce5215031667b2945)
(br 80
(k 6 8 0xd64ea58a213ccdbf0c051cd7fda5e1c886ff7037cc8818332b0cd1fadf8613f28a0fe40cdef7021029f951018d635dbfc0be41e049fa13fb026b066de9d4bcd6d)
(br 64
(br 176
(k 6 10 0x1e88d14b39b2469b9bfdcc0c46898a3e5ccdf26f0311c2637c8fa33a7e426db20efa73bd290dc3ff3e83737f94b7a8839e6e8827b79cf34a44d198bdcd731545)
(br 184
(k 6 9 0x73630dd5c19eb83706e7ff4feebb9a88721b2a2527ff6f0159163007a2ae0fec14eb9983fd23c8a8851296fc300e82319bfc06ee6729202fd969cb987f43351290569a33d12f)
(k 7 11 0x3442644df200c4cbd3bc7f652a22446606ae1696651296f05e93cc40737eb94a88266f577d02317e45514ad1980e0393fc1fdecc7f403b66f7541f41ef439838fec1185f2efb23fc5103fbad090a20efa8f95fc839a3e4fa0e4ff37290e66ff6f2f)))
(k 5 8 0x66144cc8f96cfb92c1ccbf2072937144513316851296fc3))))
(br 162
(br 140
(k 6 11 0x11a291e37290eb37230526e08a0e3fb066620656114190194d688a5a73d981f723c0189914ef00ea2320329817b01103e45fb238f1b)
(k 7 11 0x13f20e1d8c63d8110706e0ecf9cd296d51234e90fd1a7a6e0ce6ef55c0cf9a767a8a1f41c05f97d7b0d94a88516300e6601c679a1b9b06f2ca55c09e6866f6168d867d20605f9d91b34e1107cd017e41d9bb3022041c45ec17e48fd6c918fa2dcd1b458f))
(br 164
(k 7 12 0xdf203fa2204c3fe0998c0bd831bd1b0565e8dc1e044711bd7b2239a06e7e6f90cc088378de9ebd516b2ca55c2932ccf90a75c2f734a66d4426cccac4da7ec9042fca6c9d46bdb3b7b986e2787fb730cfa5bc0727e59c1b00f020cddc7e239aa2c606c97e7343ff85f967cbd8338d1ed5fe3652a20df27a0ce4c070ff8665a23f4350883e594ab83e83ec87d07367344435839a80e37e9638f)
(k 7 11 0xd9230e60217e62c9923c8f6b075908cbd47beece69d64e87c1fdeca47851e18fac7d04c0c07298f00ce627e58c1fd8077d3b29e1cd111a25fd0c65fd1111873bd0fec0e07f659cea595a3e40fec04730187f60e77a1fdf88fe403d5a7e8290c6fa29bb492f5441995e8e6f0852148fa37dac852220f1e7f9)))))))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,true),(133,false)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,true),(94,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,false),(56,false),(80,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, true), (133, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, true), (94, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, false), (80, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, false)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b2 b3 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := OMA.Board238.result

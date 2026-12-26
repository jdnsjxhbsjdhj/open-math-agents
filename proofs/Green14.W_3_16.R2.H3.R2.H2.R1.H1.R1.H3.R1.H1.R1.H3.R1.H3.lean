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
def choices : Nat := 0xece682817e7d7c797873706f6e6d6a66640705000b02e4e7dde9e8e10309ed01e0dbe5e30804da0615dc14e20c0e0aebd1ea1017d90f0dde16d6dfd876111d1268131bc9d3d0d7d4d21e20191c262128cfd5cdc77b1a301f22c6187fcabe2932cccebb27c537c0c824cb2fb72bc2c37725c1b52dbc2cbf8333c4363867b47423398680b6722e2ab9bd313db08753aea0a785638fad3eb88b4b927ab1574ea888348d4247604aaf593a44ba406135b2b3aa7184418a979b463f9fa9655aa57569a6ab589e559199a39c6c5c98905b545f894c6b455eac3b93a43c489a4f498e9496a28c5056519d43a15d4d625295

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
private theorem branch0 : ClosedState 0 238 (0x200180c400000000000000000000000000, 0x72010000000000000000000000000000) :=
(br 97
(br 68
(k 7 11 0x12b3cd5415aa85657aaa793a2b6943256023cd54e11971731c456007556cf31869efaaa3184c645c0a9d83c21af0641127436ec1155c31641e0762b7e559d011d0562a2861403eb05ff169a02854040653f21600d3f20197ca8cfbf033d2565084614544c6c1107b5e1907d1737d8230b3e276bd558c1b15e1fe2154bc432a260c81b1185031f)
(br 76
(br 73
(k 6 12 0x4a22c28ccb717805d367cd23e5be18bf45be1bf97fc130269fd8f04fd40685e1ed83b030984544179bfc8b810f4ff96908a1b42295141738c089e76398ea6ff12a6fb550deb63)
(k 7 11 0x36620c46c9f7ce0bc08a28a98dfa7ec1b0ea1fe9d8a4222a0fb18c2a118501329593ad26113ac279547ca44ccc1ea683d12818447c1e7de163e2636d6026fe514d8d9632f4218fac4e2540cd3f22ff4ad3f535440d89f600456fcc40df381f630899a68360f844cc31228a92a7ec3a9984407088a83ec01fd63e0ccf45e8ac6118581))
(br 60
(k 7 10 0x109e81e842710458ce86c3684955b92a1a139799889da24dd433272b22d4245c98270d06e2c44c406e191633034440474544ee4847ab5ed0fcc0bce20a86758d6ea365607c1f600f594217b5ba8e8180450d3f236330428ddb988a88515a103a5668945ea2f1b1b44e95336b13)
(br 140
(k 6 9 0x22c0ec6067c44c450af978c08027a4b424f86c254bff3ec616336216322c46840ff88111f9513850338b530537578ce9e24197a193)
(br 148
(k 6 9 0x20d08a13d1ad0c0c3527fc1a50ee867e22601aeaa726508334518c584e86a7ff0c8b023e342261a8631608bb7119f0327632eddc64e0411a10115)
(br 52
(k 7 10 0x712ab98662a87986fe8a34a18276327483421d64c4ea600724a6064a83b8137e827815300b73810293b421a002451beefc6c63438b153101a2a0d45481a5750540a0681bd742020287b4227d83da1692853a73a5272b)
(k 6 9 0x2862e140d27212867412b99140d014d48b69431509d2609f01751507ae64f02022022a0a50821a1850030200828e7422a4e9543573028159da127f12b)))))))
(br 117
(br 91
(br 86
(k 6 10 0x18bd467b60c79bea532118286198847c1b18c845fcfc41f8fbd86616388890d063b652364315)
(k 7 10 0x31ca27a944841cc0fb55054519dbb310bb151d05463f102a9ff29317b8b15c172b8a27f8201f022e2b45fac29a6c3f0d55f103e93f67c5e2e443b0589a5583ed170205c1632167cc6da9beaaf8c48f8111d2045c114899b821f87f1291813d80f2c8e82aa84ca943c845d8a888fea28a0781e6a18ed82a33110bc3))
(br 99
(k 7 12 0x355118c43c12108be618d54c463148e4c11d7b8b051a518fad84d228829daaa895a6741fd79d6f686758d5cc9c02f9e03d4a43d61a039db1819a7c0840aaacad447c087909f9123c624398b91530fc860a243d723823e00eac19c8e09121a070540b648760fb068d9a9220d05c1789d15313)
(br 85
(k 6 11 0x13a2c1d62c7faab7108962589393b16ae3996acff013b4cde78ff457cf381f273f0d63112360689b274543695d64c0af324e563f13eea1f1d33)
(br 83
(k 7 12 0x1381b151398f88035cc9cac27319b0340d433f0ae15c31d0502a0dc486922b51446c519d4d09d1541f7020c3028b8ea22a82a1aeb872622d54211113b021bf4855c172749d4c8faa8215d43f60bed5f3364a5a8ad14358c07edd40f9faaa44ab072a38e3190ab83a0e41f636220e4443fcf03a854ebac9805e1ed9864275990d33)
(k 6 9 0x9cb5571143a7e0a0689a13b935622c7fe592f2ffcf838b9964bc1b42c60fc0ed597fe7c1d1c8d8d61097807d858559f0dda9c6ac1286e1caf90d2933)))))
(br 137
(br 81
(k 7 10 0x3086c6319ac866a11a86c350dbe8dd3a8298c290d9983fc340f8c89e09b09493a7d350893f1e8f91226376e0f4c401aeca41c4351fe399487e0383ec1727e8dd2ba8b2351549e5209eeafa225d5646c7d041d2283afe0f8523f4310475642a87f8a3e288341fb11d3303a0d3301ff033d0ce3e82367fb)
(k 7 12 0x3006360ea24544cd1429422ed0c9e740b133d04db60981e3e06821387e3e08626a23a86a08631f0983e13030c63f620d24f07f8ac47c861ca2939e90810b48279bea0541d8b136107c262290a2aea821e6533a0843c363fca287a808063e1e9db13d07))
(br 142
(br 77
(k 7 10 0x10ec5a674128843c34e0836754c22c66499c452123d3c454e91eb202206ac4f18c863c21530fb707d4f2ac080ecd87a2a093a14a424f0f8104f170fb109f160e58c1fe9fec84391b453d)
(br 81
(k 7 11 0x571133e3fdb180e8393d172ffcf8ff61089e5b128c9dd9f07d94999122f108893d208da743919f63b6a060f466524e2a82c1fcf8ff64f90294d5500ce889c30fd133e10eab4a1290eab3e536a3c624449fa081ce08a76c7fb331b0d)
(br 85
(k 7 13 0x3d31891e53313a6a05e558d5c1e8e8fc3d39224c610a5cf5d4211303041688bf5763a3f3c6245aaa9563f6727f86089b3ecf189db2243f57c84cdb1fed13e24227466c6ea1a07e860861d5c4598e781f322c8421e7fb6309d31cf1adb8ea1fed12427a3327)
(k 7 13 0x4edc068993aae7a07e3616079141606821987fb164660fb6d83f990d630e58209cc6890d3f0e4139f8681db8393fd862f6198521fe607c091216450728a0603d8c8a03ecce17620aa17124482f9e1cccb1869e81e09b861e44be832f6aa1874a170f811221e8a61b94c157c83f63307d44dc387b50fdb6631870e3d890b4121))))
(br 152
(br 77
(k 6 10 0xde08427a3866c2e820eb9b1c90bf8739b2b630e6c6109c22b56cd9e9383a3920872c61827a63398b072c63d277b294498e885979fc10f6841e0ff67ab71b01)
(k 7 9 0x2dc1107d808821e9083f21076d4470c4b99f60153029828226c7f39213d752dc7a068fc0d6307fa1fc08c61b6e03e6c1edfe64e4f4843d508ff6221e804330427a33a547d83fdcb8cc314db3ec07a687e39a5551436a0f01635327))
(k 6 9 0x13cc474432707b92db0125410a18823a2a2630c2c0582db99a276184e7a420710cdb1353224053f0f4f6130f404ac15cd9e657029fa19ca0fdd5ec34db8083f9fc31d1903))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch23 : ClosedState 0 238 (0x200100c400000000000000000000000000, 0x72810000000000000000000000000000) :=
(br 94
(br 137
(br 84
(k 7 10 0x2a4e436e1746a068150d6128908990221754104504c7cbfa1ff0c2f5133a8688a6880aba289fed0c028cbb93888519502f029d43fe42be2281fb3fe85e1783ed4475212707f454fc82e0a25585ea7503febf9210cf78a3fc1ff75410d09)
(br 76
(k 6 11 0x35ac0d57353d418010fd8ea1a220fa223e09bf822e60f95ee61149dfcffa04c23020adef45136b5fcc28204bc04454440c190213979d444bfa1149c3eb1817a2b3888f8d23d1321)
(br 132
(k 6 10 0xd2c41b29254ea06cdfe5f0a122fc3c37c9cc64045b08b4aaf0b2bf93981404649c1106d11db37f84a81daf0bf71b144da955b2915e1a29fb455fc8c88ae64e05b455fc9bfd16738513)
(br 140
(k 6 11 0xd09024855c1f0240d8f8259f6fa43165765b15c6404445d089ca3fc9152a17d843e2678111b1f29db16e3d35214240dc28a444341039eda95298313)
(k 7 10 0xbb03ed0c58a1ae8244a84908ea154f6864e2a08613621ecaa3ddda1938367d339d27b2aa18f888b1092541784908512983104573c79484344c6d588821b1fefc48b3c6c55c1304c2889a7ff5421208f8837b3c5e77f6252222280886a08ba2ef88a5edd4068d60c0d1641f69d0bd44440429075f71120868a2218313151d)))))
(br 131
(br 97
(k 7 11 0x329a0c8bf5a20bbf8d8423a1c84e09e06554c391384ac0ea89ca44c2b0259be12bcadcd3a04c5fe146046474555439298193513899e8048e89d4c0ea14644e260b6024d15cd8e62beefcca4011d1543)
(k 7 10 0x5d1444f28a983fd9e94d3aba4e528276e2a8352228abe0828aaac41b824202fa251210691b5709c9e1b55ab5d2fe821909386a264584c0d21bae087e1f875ec2602757f14d958fd354c1d4340cb4a1b699e292706b572b911fc2b0e8ff441d6321095f))
(br 143
(br 117
(br 83
(k 6 9 0x4ebcdb19f73e3e08734116b27ed141f01aea2a9084514fc2aba893910907e8a26560facfb1b34bb8c22f016877621b3ec2b9bf2afd169861fb551d)
(k 7 9 0x279bb7560a815270f9790922068844c7e0844c2884c84fcbc09c52ee26084bc1a7eea1205ff21a51356ea2348ab6e165683f64d874efd60986baa980d0ff8a51300ffab27f804cffa0ffab0b40e494a1c8d962270947ca44e9628b85bf772f11))
(br 132
(br 162
(k 7 10 0x16622fa611842c67004411080222bff002229f917c83d1156885132b9504c137d09c1461704dff220bec47e5d817ddafe40a024e22130e014057997e4fe1757ff5e2f90f32727e14bf217aedfc66b5883775e121d71)
(k 7 12 0x3c148bf4061c447ddb044338044775b600446ec34092982b110bf4088775457a218424534d7f0d1aa162bdb1b0025c447cca41fc0b5e2fd36fcc6c271c4bf206111299d02652852fccf800b897e41407939340f0a26f971097f2b014138284e38a1e162cbf20e24f4a5de1bfa280883fdf4b13d38811b1023babb0d611dbf))
(br 142
(k 7 10 0x520fb119f0ba2229f30643d1a58426809a5f67c5c0f47fe15d8cffa423a156bc7ee911443aab4867cc9c60e492ac1db0fd3a1fa4505d425016aa1d1fa0a754c17b187e399f0e42fd0e76c6c250aa25c3215853fa3585e1fa52223c45c52609824a721f84fd3963210d)
(k 6 10 0x26113901138b3f5fc2f00823760a265fc87075cf099b2fc97e27ed365f927d8bf9f3553f304618fec5301111b65610256a6ba1f8fe562911272d))))
(br 149
(br 97
(k 7 11 0x1300fb02948d40545868a8271a8282444170ac2e55b8856aba204e052b2ec7454a4151162b0a0ace86ba8a60a41fe2213829e8ea1f49c1a09ce4d44c4da181ca683afbd6ea09fdc724d9593a3a1a2a4984eed8e8a8ee4ea61c8ee4e1e8393d0af890a26149dc9f541c8290a43d34f774148521e7a1fb085130aeedb90a391450a4e5e0ff1181)
(br 127
(k 7 10 0x2048115b70fcdb2a86867dbbc8851773fd81727f82fb6af82056a21ff0130fd81f61ffab0142d8be4f67f901a2658837c75419488341fec17259cbc45d59eec951036770fd8f185c9db23d861a1c85c1bff2472ef6382134459bf41fb17cd5b0422d146ff97d877bb050d7511)
(br 132
(br 81
(k 7 10 0x40948e40ffa1645c140c280dffbb0b825d9353a6ec2b45d4344501e5f927405af2b730f862fbc087a2efdc9f2595fc80975730b2ea4d28828c938649480b2997017e85a6c3cf887450cfb17d8dfe3a94cf84d7521ebcadcc14ce9149d2b0a476fc513a4269ff4b2bf9399920a4e789146f9204133e738519b1)
(k 6 9 0x5d0faea12028d475093f085db9110bd21a274a3223d144ff66b8233ec514e89a51190da67d89e05cdc40fee04ff63d53))
(k 7 13 0xd153204e428aec14fc9b029580ff65d2b81530a65d0ff8567a0ff70a5e223076cc1530fcbb3d5d04a3230c67044434b407e6aea3de103a6fc983ea4f92c82e207d43640ac8139bef0a0445c5d07d82e22f0c2a680467c1f63fe91ef8431465f45c953a1a27c445306b938218a322273c20222fd19458117d18d16c13d9f0c73e0d66c1107f8cab8b80d111db11f))))
(br 152
(br 95
(k 7 11 0x26b0c4d6180ef38bfe2fd14d16c1bb318fd88c309bb8ba335aeecc63e1a0d54c0bc0fb951dcd44c7711851d613eaf9256b1ac858c42ab5ac4ce60c3854e6c23ed341090a9ae6222b7cce626ee1bfc2e83ed350a376b604421a8844421633927)
(br 83
(br 179
(k 7 11 0x721a86c429a81785750e76c439a08968681a10bd21a120690464dd834a561edc2889b642ee2441a16309b6166dc887e1ced98c34846d8d8d4c377112fe902488387370c2c376c431354a2176c1357c8586ba891770270a7e489c908720cfb4d7377115f)
(k 7 9 0x36e442208644bfa1860461edc889a22be0b87234ed8d2c61a308d2e2ee288551f690866b862a90d357c671a47cbfc319d34bfa1607ebe8617f4ee6393fa27f887b6bf2203feb1350e70a671868fdbf77110ce823090c3fcd3b84810e6f6f34430b350fc6777110dbb))
(br 71
(k 7 12 0x1061f9a7bd0e298fc83d14304ca7221d4254a04ae83933e4949bd104e160c3443a68ffac90b4bc4d2ccb4d43f1745d6fc8feceafa220221ff530460d16106faa6121590c41a19a87ec8121a4413e884f92235620d0eb427027024288c1db85310c25a410b1dbab46eb3eccf130a62fca10a12260fc24222eaf97d0d0b)
(k 6 9 0x8329824833454dac1287e866a1fb20eb431c18632153244918518c8424221a187363930c560c23561f922db06bb986348d27e3e5fd41))))
(br 140
(br 95
(k 6 10 0x55352e872c62edd827c442c112b55cbfe2fd15c22c6215a4c525bbb10265d9fd6dc42ef7a6c6ddc8b084e4975308b8514a688817b5846140e536041f6b291383)
(br 83
(k 7 9 0x4a0d495f4251a42c57c90a97409abe86826be8d8cfb1fc6c34859f56dc5dcbb3e8aa2a86a440fcdab85871b11c4348faa858c35897fc0d6330f6df4840d4942c0db7e41b57c84a6afa225fd)
(k 7 11 0x12a945fe098c8088821187d928bfca5192fe8411a4358420f7b8c22fa035a5547c088d8e108adb8bb818d36ab4a2ff0221221e18c8c3192fe9062bf180d1abe88869831cac61aaa3e0446cc2ee088d2ae15c945d690d3b80f928897f410f954c0f9489962291183bb95)))
(br 95
(k 5 9 0xd42c5fa02cd4bb76631f0cf0884c73e6e11f270564e1344ca4319281f63213983)
(br 83
(k 6 9 0x1aed84466ca87ef616474724d9fbe83a163e25ce47e4d8fcd40f9c8fc44bfa1281517fa187c97057c47504cd95841c315eec090f858e816618bfc13f53776861f3f5f)
(k 7 11 0x2639f3708323a708fcab1d5f17f463044e4cf5d94410dad3f647eabca41139f3104747c1d07694348e8c8bfa20ce4511a4e4692476ca253e61d1f04430cfd0c9c19e5287e6e10953a1a3e2e83e225fd10c3ee11c8277314a6cac0573c94a29d1d83bb95)))))))))
(br 99
(br 143
(br 117
(k 7 11 0x13fd021a40ca81381ab29853b3062aab21021a531314c243f6c04f6eac23fe05b61a3082757921ff49109d0c2ce889fe1a1ff60a985804b0b265466fa85e1f8622702c21a7660891bf00c74240b48b054d4415704c17b8b182d234a290c2b77270c27e30b180fdf60584a74a14da5443f3b1f00d09faff93f289780d3f950921)
(br 73
(br 137
(k 6 9 0xe554770f19f604e6fa83f0d0fc9c0d9507f5e1d27f80def2cacc0781bdfaa27692f6107d441100d090f033d)
(br 132
(k 7 10 0x3907a3a20a988baf0bc7a72388eaffc6919f622710e4f41f74a1a4c4e20490438e0a062c7f60167fd113e8826271a5db2fc618447aa7fc3e38712f224f49c3c3f30e545e3d0bf6c40be85ee23d890d)
(k 7 10 0x3f63cf0bc1cede0f584f848d85e47d8b21a38d28e82fdb076941e9c86a280900ffcdc32f0a414ea8499e29273d0f03023b633d927fd26d281282cf7543c18607ac5218cf5a49c07ec9a72530314c4a0fd7fafa11263a5612f0fb8603abfd7d34b0ca827633d0d1f)))
(br 81
(br 132
(k 7 11 0xae1c0c3910a27b61fa252aab0d1621ff4a8c985639e81a7e42aca61ff3905328df9585381638c9381314e243fe1a05f205f30f4a29ac9f43fe09d4e076cdfa00107de09127a7264993622963818fa5929802a202e7c67058c84295e5ff87195fe8b70f6c0187fc7d950df501a560080ff1f695c4ab591904e7ac30b3388c8093f7e0ff0f2f)
(k 7 10 0x536186812e1889b1194fc8a2892f030340cc498fea074dfe5e062243f870743f2e448c8197fe7c04c03e4fe247c2bfd84ec341f0982ffc484818d89101004bc2187ecf427086dfb1384a129781e186fd019e96825745127e1a05bba7a069793922649e84a5e063e0784eaa0aa6fd270bc4ff0d613b29))
(br 85
(k 7 11 0x618100cf61ce200cf489027910ff9225b8e448f4349fece0683c0ff91215696047a205dfa634493fc347c0f03fe3d13fc35dc2c0096fce3c887fd4400fd98eec8818860e40c3903f662ef221ff1dc86275dc690fec77671dc2f7647042d0f61eee03fcb2770b067c869687c7177a581db)
(k 6 10 0x1223b138214efd65461ed885f53b2f0d132547727324761a7e245df048948b041dd6b595a6d87e39ea326240b17e4fd3bf53d089cd19f0f6c3d224df9613b2f0d03)))))
(br 131
(br 93
(k 7 12 0xda183a36f8c47954c2523dc902ec22547fa7a420e1e00d97988994862870613dcc3a04c5c031d23d541700c6d84a4058429e2e084a62e3722275a445c88da1af885130740c0d8181d03350fd8dd0303c18038dfa361e3e8e83d078b213b)
(br 86
(k 7 11 0x741d838953b5f1026b0605fdcf00e0fb3101f781d19f662fa1e959682b31554fc8d8abdb00ca2079d9a80fb254a581c9070897d3d94a0410b1e53020e0a5aa3f910e3e560cbc8b09e0ec1aac08831d1166b311b290621d35039d8296b0c62c31148be360c60c760ff814315)
(k 7 11 0x395fc1315885a7307ebe3b20cf11ff58d452f6864e0a90617f7043b14a440cd4690180e8ac0831154383530ec47ee94e0c2b0c4568627ec2b810ae26749c07a0d8c6d87a9c582add00f442feb183ec1c0483086c67f9710c12a54f60e5a2fe80706560ed0c3b1d21047c195808a623cae0cb431568725a4a05b06aa03fcec74348c8d25a3b4315d7)))
(br 137
(br 171
(br 145
(k 5 7 0x5888220f81109b1f300454bc04884f31f6995)
(br 165
(k 6 11 0x7821811d09d7f3743fd9503aff029e21aa93ed0e52154542118c1c7e4c458228b891f20c81113d47f6b15eff020e263e87f2a0fdec0a950912903dd07091b)
(k 7 12 0x83108275b1102506154a4ee4b8346c443fe02df55a1081b06d32a045f4aa044423a1641836550742fd0b110ff80897fafae208809021555047f868482a42d25e0481e770246c440883ec034d9022a005c4be0c4281f689458f8db9717eb912db1784a083ee83fc36c6d6c710086c641cbdaa80bf76c77891b24cee048d8c845e7c3a4c8b1b55f5cd)))
(br 159
(k 7 11 0x4593a19cc2290eb8ee7306a2a21043aedd07f839213d457f0b60e014066c0767d841048383fc1f61044fa81868d404fa93fa07db241c1376295076307c0c84f43c01c3fd605c726a27120fd3f673449084ac19ea0e09fe4fb01fd4392f35138b10441911168901a5f0b2a2604fd338294a240c030841c1a7e123601f6304b08f41c028683e0fbd878180701159d)
(br 139
(k 7 11 0x1ae6681a89bf8e84ecd431525442ca848173b8c843af0f8125f98510c43873b8180f83ff75041c2247c64ee13a19a87826812560c0322427da7e42a266a01e6107d99c7c6122fd44c1c2fe614821e60e1e3503091b)
(br 147
(k 5 10 0xa56145670d50c22b3bf8aa391843734553a020abfc7f2b60eb0912ce2618864315b011b)
(k 7 12 0x114377e22807fcd40e2636ce2781e320208ac24fbf114228f80ff9a81c4c6d9c7fe026ce0c554b602364f0224bc7fe36ce0ddfb0f7803fc3c04668c99a0f6145089611f07f21fc1d844c45a243fe2dabfc046df418aa836b603dd28daa86407f8797827111093a1b0ee3ff0841fe1e127b7e4e807f9780e7a1e0241867d8a8fc840d8fe44407f96ccd192f01e1fd0041fe17fa9fdcd077d71)))))
(br 149
(br 77
(br 57
(k 6 9 0x1162660a3c59116ce0da7c7eeaaf1c1125ff8f8102a0a97fc36c0b047fb1e862261c8937e9375a112f73b1f222769403cd7153)
(br 97
(k 6 10 0x8a632f224c7de055a2632f02a52350521ffd10358f353fa1a7ac434f1130271113ce1b4aa63478d1689ab00c2227a99029b1a28581150ac2b0fe964be3c0484a2a389787822360ffdd)
(br 81
(k 6 12 0x157c6117d41f61ee38e2c7718593883ec07d89f1d7f7ba02854360f40ff710358f1e1e057568f911e56da20522dd8545834dfa23dd207fac8eafec06898f440d5bd4fc5fba22af8c1ac789)
(k 7 10 0x11222cd8862a560a95a5fdeeb451236154bfb3a01bde2c87fc590b21bdfea1e2a80f5917f45fa891b0348a0f150bfa0bfa2a04cd9585fd1b27f858894d8da7443150369d2fef44c7634fe82d2763d54864ff4f))))
(br 59
(br 81
(k 7 11 0x3a550a23200e24a24197fe7c1f16948f6288ebbac817f58e838f37e82fed782d2fddc1f31e8fd0e83f114163c34ac851f9571203fca41f0e53f26a0287e9f9064197b8511ef63eee00c1a268b114267c3c048182a04c1ffbb060140cdd83590f48301c7968018be63cfa4796916d1449443fa5fd1b)
(k 6 9 0xc3f0c376c2fe83407ec0c0a95ff861bb611f234a2fea89a811fbaf607be948982a1b47f2261a00fb23fc6ff2903ab83))
(br 83
(k 6 9 0x36e471c00e449fedb350c70302d9b2b0b6749c9fe3883bb8a7ef34678f8163138bbaceda98db13ce8721c9ea5fddb1b11)
(k 7 12 0x1bede39e620ff9d6cb6dbe8a8345f5560c0376c2aea81ff062a266a06e9406a6ddd1fe4f06d6799f4a1a5a1f02d913138bbed817c9ec254e8e8ac1a986d3f14f6d620a938148747f25306c7fa4493a3a0ff1583110890d1b14d3c0e5dc3c894b9383bfa87872891b224fa059d03113d))))
(br 95
(br 152
(k 7 10 0x2c4390701d0921428427206072071b670133616007d72b675fdee808969583fb6687e581e013921e0e0e8d29305f3c3c39cd21632441a4b8241c97a5c444206021ef9b090232e21d70705a4ff179d72e21277f)
(k 6 9 0x1d3b9924f08969583e07242e14e8f938210909dc440aac3c7c1af9b2e9e112d07550850a088161a3482c0b278c1c93cd0a42d2fa0e3e0b6730f15b88220b1b7717))
(br 161
(br 77
(k 7 12 0x10c78218f67db34458a89871ada506c7c1fa18358a8986121091d11f0244cb88ff30f1f5518c1e072fa22360da8302027f4ff908c2bec0a7e46c4c0fdbf6859b109129b10b0b741b668ee2c879fffd4245c3885c3afe38c4847ed8f88a5622bfcb8c243074860e90dff3c20e8d286ce03f1e1d5955211c6e202232560c928e832454315d7)
(br 83
(k 7 10 0x218bfa0ebb847ed908f8210dbb8225fd0257c5c204841b112fe80fdc58db91535f5506afa69187b617f5b6031dc9dfc8421b3ec2755186cfb09d55fc8121e68a9c62193fc3993b3ec26563d44d4a3f94534db1f1b45)
(k 7 11 0x130760cee044847c20d0d3421c30fc436327e87e1f93f71413825fc216367d822f5034222a268a1c8125f3f20c44069fe42204437d44c5c1501a1e3e0fe427fb25b61abe099c2095ccc4131d158355)))
(br 83
(br 173
(k 6 8 0x3626c30d4110717f413934857d5451108e31ed4f6cc3219114d4a7105f2ff98d34860409ed81c77271145)
(k 7 11 0x1133ec111c484bc0f90e2826c0d4cb4ac4f05fdd76187c8417f604130f83888b800d4f6c439a7586c66ed8076314f6c853fe8614d3c0fc5fa66b1b0817f4dfe2fcd7121810a7b630cbfe29ed90c88777f0ef1e212b013851c838d88a299a7f0f86a5a0d829a7ac8f992db08968380e6da048435112fe9b64889b8b81215f55))
(k 7 10 0x722fea28af4302a5a4352a2938861b605163a05306d64190a360ac8685832f81170e4ce1de060c223382b618310b0623de14e0695144c154b76c2204471832f590a7b61110422832f02717da980a8336561568253db10c2d2194861ad0ac1d252d81830b4445453075842f7121d7))))))))
(br 104
(br 93
(br 73
(br 137
(k 7 10 0x1f5d40d3d09b3fdad81a360f4343c3fd9a4fa1f6fca2850a2ad95434be9d45eb2027ea1ff09cbca13d0f1b74206898df885b07c3d1445075642f0bddf6038687dfd88821562c1e5e07f25e3d0db5)
(k 7 11 0x1623e7709a039fef342718c3409f452a0e7fb7d4503fdbbaffc345cafa3e1a022ee7fb284c61a7a0681aef2a3488afa4107de11ffdde8a7fb070b086fa29d8853b195ed027e1e2434acca8bc7a1a3e0fdac0d1113bb87d768343fe14fb4cd0d9507f2512f5fb5))
(br 143
(k 7 12 0x349f25f429b158aa7e48821f3f0724951130f83b637e42f318fe1c44343f0559b31cf14938f8116128942871824efe48a84bf68a06962223a016221e509427f8521fa514a11d7b21c8730c2cc43f48cf8f85086888dbb82f0f0be940fec4ff2f1114d0fb66a887fd1b61ad216be0c46c4516476fc63964bc1a41553b)
(br 59
(k 6 8 0x1da19aab763e2fcfcfab13b04bda77324df91e8a248f7a96ed14ac20a28f461ed142dd7d13722a11fa29d8d822338441c113d768450ee8a5f9852c48a62413b0f)
(br 52
(k 6 9 0x1cc0ce5fb43732710cc1bb0fa8a1621877b57c45006fce6ee01e245f0fabe77531541e44073b9f8d8953f04e7a13fe554c956e992e33fd90a18f2494340b41070f)
(k 7 10 0x6f68a6113d3b442d685ca91625428da4ac29fec7d748591faf428293fd964c429250d07f93ffa08383b8ff6620c684149889eebe83f1f10a225f770b21407278ad3b5fa145112073f01c5791fa52850d1310bb60709482850d91f51b)))))
(br 95
(br 73
(k 6 10 0x6b9ae0609e63a501ba89926cd8e49d146307fb455793b5cec50f39ac078eeb83fd885734d3da293bb8860189c4177ee8826a3ec44114f8903a170f1133e69b5631f)
(k 7 10 0x97488344f8201845752708b27f938813449fe4f361e018d82764b383e176aa607c3c0f968bed4429fec5e1c86fd77970bd4277b5271136a1fefd40bec728a1dcad6c372e35e157e3a89d14bc0c44d73b914631387fa350440389082c717ea1e228864f01f6220260803d16b448f8d88b63428ead70308aead7419707))
(br 91
(br 77
(k 6 10 0x4503a2a48854c17ff817cdb1c5a2817da2bdba86310ac8f50b1d878893b1b1f0c12f433958c4c56aec4bcde0807fcbee8585e3b1646aad0b81d7)
(br 137
(k 5 7 0x131b22c4597f66c51db0b2aa18c4d843f21d8dd434842f00c7c75d711)
(k 7 12 0xd24204fd6b26f8d140c4d8b813d539a2bb8630d1a97f424c8564360157d53db089688a0e8db1b17084228afa06cd43fd84f6c0d9a8b2433616ee2281a56055af9b8b1c40fd785869097f406d14d40f04910184ff04d85f67dafcb381373b1b4e0ed868136da2434c3b1ac83edb1aeb21aee4203a060d2f11b5)))
(br 90
(br 81
(k 6 8 0x5ec9c30d0056a2d4bd64014d01c44ca8bc0cbff3e0069fb37f8135f05ebf0a2e02f0a215ff10063b13420981e027fb)
(k 7 13 0x4e019b452b00c5fd9731cc755016a0ff690bdd04f3f6c15750d5f07e4e1f917360e05c34bfa0e80bc5beaa8357c0b045aac0835f7356a3e43821149c768689f0b954d8792a4083f99f513303364e458ed6727f983b61b6a1824e26f041d147103bdab50d5f18234868583f0db51f2153))
(k 7 10 0x1bac96d8683af3871d7f57701fd7f52fe9088a214459b2b1146c040bd7122363e0e1083fdcb085f40ac5aa81f390862e44450847d8634ba86af8d7071ae0e03aae88011b66cc2ee6b83c08d1f10562c5ac588b5f0b27f9a21fced82aea6b8b5891f210d53)))))
(br 84
(br 93
(br 143
(br 82
(k 7 11 0x6bed0343b43ca7eb220f81aee7a8ec487fc2119c42110d19a1ec328c8800a3f400c3c2bb800bddf8ec49787727c83e0f97dd8564a00ff59c3794da9f94da98da67104beb401769da429b04157f966ec7d012f1d75)
(br 117
(k 6 8 0x4503ddc18abe47fd1d24c0dc31828b3e4a4301e5e3a82c761549c7559e51d4163b870d690faea3bad)
(k 7 11 0x37e6b618e291191d41ff618eaaff638ea69c134576023a8ea0208e08178088855a50fa4f96775592b43498c5d5f200557942c60e48b2420bc044442c489576eb0e3e07fcaff638d20da1ac9d868f3188f9c609a54428ffcbc3c052e826d35a8a3f9a2044bf20beedfefcac03e1ce392009c5f464891f7727)))
(br 73
(k 6 8 0x17fe114ff61ff114340d9503f945254aff2c868387a83878691d21aff68590e87fb0f77d83fdac86826228781b57f89c8f590d693b)
(br 59
(k 7 11 0x1f4945d7c3e3487413a1f8a54ec0d768063b87c3408a28141c040d01ff1a86839de21ad9bf28a0c437c52a763603bb430d9f24f561888050d5d0100e361d082266fca2bc4219880d5d6fdca9d8783186a280717334ba51266940d718744a5bef45bb17fb43b9fe4770504e7fb45012b)
(br 52
(k 7 10 0x122754a9d8005bf61a7621a2838c50b07fb074503076ad008cbb81ea1a77221ff3ac3b3d42c341c0593fcba0ff606b4988c56956b7ecee543c0b0140c678fb9a4ac28baf838bf8581905017703fd8344e0e160e8fe1dc10341eec0681c0dc10501452b)
(k 7 11 0x1121aed0ff84e5f0761a3fd950021a670521a3fd0700411771d4ad34ca9d81db384fd117503034430353fb1e06886ff90590d3b4feb08850d7507fb050ee547f20e2b4eda221c66240ff80bda768edd40c0857dad3b214bfefe01e1a7f9d10060a958907f51b)))))
(br 91
(k 7 11 0x3b80c34868d2b65fd0bfa0faf83a97f4befa03e4a2f95bec08692fe97c2c5c7197f4430eaf8ea1a85857761a8b8230e449128aedd427f8891f7505e4483ec4a3ec1211d4752f110d017bb87e25d40ed40dad8421a22576b49708435ec2be434ea042ea1ad21a97eb47c210857c0ff66959210d133b)
(br 98
(k 7 11 0x37518e22c2979384eed210872a11654d427d59924e0fc617c0e26d5fb7d0a86ba8b510af90f0c2e868752b01aea7fb070101aba06af9dc2ecb8842b5a8e777fbf8ff605e56155dbb0d4527c105e0e0339c358644aec314511fa4a05f76ba1ee5c2a7fb432707f21fedd41fec178cbbe393875f532403a3f6fc27452f031e2524b8bf9c15114bcff617e88ea2f890d0111)
(br 90
(k 7 12 0x324b50d1f01a4a5fd0aa4a074855c2d495326921075322502b36d2ea1abe0033656971360ecfed141f812107c100d1f08a439727950108687bac7c35cb9da424e0e408be37ec36d40f9149c0e1fec0e5c21c7e41f2fbea7c85d54c0b202321a0192e1f09838026b25e1a028ff9f0ec15010ea5e3a80838ea067fb11)
(k 7 10 0x2fe80c1fc903560ec300e1e4e02c81010f00781011b182ba11b51f0344201c0402c365407fb810157c838f81ad14ff60e509bf639d648435d54c17f4215fc32d47c738693406da8fb4839c3695d4ac0d08a150d5d08a561b0701c193)))))
(br 74
(br 149
(br 93
(br 52
(k 7 11 0x6c0f45ecf8e08519050867a17920e1e17e6fd8bec6ff851430a0e094621e0641542564e8a0c81ef3ab85719b121ce37d07170336245e10336a3e8d8ba5121eed64c47c06e84ad03c7037420b9f55c34ec0a2314e9395df87c360156a17ec2fb2b2700ca66ff1977)
(br 59
(k 6 9 0x2e88a761a070330a2fb1700f0a648ac0ca40646cb51f03890520658c28278b09c15df9481837fd88fa0f56dac2e484f8e0bed125a93817dd88a5c9b5850d77)
(k 7 11 0x8561bb868c106bb9383bed047042983c0d34189d87cc126bb82777b51dc14dfb3a29983b60f8ad0b33bb8685360ed8293d071dc19890d1b1ec05e1e7ed44d771dce81de38765d0d0ff8033b1f4ce3b22426eea255d743433e4839ba0ac3fa7fb113d0ff5)))
(br 95
(k 7 12 0x4322826bd88bb8af18bb8225a5e065dc5093a2cd86fd9a89b57035f5570725d4f241d80fd401d58f5570dc95d09c0e00d34851bf49a5a0b59cff7ea31c1fb032f110f05d17eb445d0bf5a289192186875324bc440c85055c9eb3acd8ea14c5fa838d99200f2574307c5dc14dddec524e0311b502d3b571d42d3b176fa9e0e3a93d4c50d8962528922542449497e1f7727119d)
(k 6 10 0x20556324155dc1351364ea617916279b0701937e525e22060a80d2b27088ee01f182745037365a770d5d0c99b2707c10519221435749d07c193)))
(br 154
(br 140
(k 7 11 0x28b2161245069d761ab986825fd08386146955e49982cb36c42fa2f8ffe680547ec64190be86c40d56cdc281e8a12be304240d4106c2f14a085905c386c25bf607ad75c9d16405e681e8ac30eaa06c1bc96d885f4718d8590e1906885095fb5571f)
(br 76
(k 5 6 0x2d4bc7cb515c3421071ae2225f242d6067a01cf42a0a9ae1f21c193)
(br 164
(k 6 9 0x9c4fd7382fceb8c86c50da84eaa048d8719896eb9489e02ba802a8514f49c0cd685d3d2dd700e1e5f14228665bfa4e8a13360ba33ae0f75ca1452724c825fd10445095ff1)
(k 7 10 0x3e04f6807284a185012165d273d0f4515c1a144a1bb27c938a61b2d5961fea079080d2fe89c54af0278c16abc0f55f65a2fdd70f2916b5e0485436b507ebc34272083676906d4254c0b4f40341d7043cdb5090f9b31))))
(br 144
(br 140
(k 5 7 0x76af0f17cbf64da2876310250a8a366b80d9be4241887eb9d81b095f19)
(br 60
(k 6 8 0xec9c1dbd818559d748f85a02af9588bbb01c0df9b7ecbf0feb84871ddeba2d041b05b96bb7b0531)
(br 52
(k 7 10 0xf0ae1e76451140ae7fb093b0ba77ae1f7e0f4825f86fd93c38487aa982350c9161fbb035164beba092ff37ec0f0c87f5c241dabf4049de282ee58c87f5d5cc427154ea820c9960ba4eaf767a4ba0eb8552703c1b5f57092b)
(k 6 9 0x1d4120ad7850be320481ab831051144599bf35c7fb05f0aba324eaa938ba5f15c0a4e04e7aed3507c153b5d3b5442e90ed36a34ce82b7e1fbb31f1))))
(br 150
(k 6 10 0xea7d4dbb81c4f453d03c1584aff684129825dc095fb50267a099ed8af30bc5c1377411058af3017a0be8cbb8616fd8459b4117093b)
(k 7 11 0x4b897e7bb507a1e01c2c03879d85fb106bed5c4645f3b8be05f9ed0f4f19170e13d384ec3c3bb4da80b8580985018f3dd413b0f3a48710567ccf30587da8c8f84e4da0854071ea12762fddc7209d4e5c392f1163e35f86fe6cf43c5f865ded47f7482f097883d7f00e320a6fd8bee140902419273d9b2b45)))))
(br 69
(br 149
(br 136
(k 7 11 0x76fdda2d2fda410fb6fc2d732b07494448891244d8818272162444f45d07cba7aae3d5cea61a785878326fa04842c4888ee89273d37443090305a37fae9da1203974072fc9cecf55dec2d30e4cc300d0ca118ac42f27118315022ed0700c4d11831a4fa0c5a7b4ec7d0113d2b4d77036620188fdd7b2b2d05)
(br 150
(k 7 13 0x771880a7b4d03fd9ebb85813772b05c1f45fa624a1c7d3ee560b8720166c726209bbd782e4a07fb670fe85fd691695fa8c1931c912261ee258a310b8ad5f9c64478383fd9c9e9160d2fc0c141f4167a9a4487a1c978545fa5b06221489aa2148af367fb0d232452b08a26571743)
(br 157
(k 7 10 0x68dd2d1fecf407031627aa6017b4b10ffa0406a7f457ab07284a60397476ae7b3603a4c110501c275d1d8ae0d132985fd934cf92d0e439d500fe9bf49d9cff6227bea0380e03054984e0efb43fe5581ff75ee839ba56e1c0c18a80881828260dfb5d86abae844f40392827a109b7ecc303091d22615054c4152507daf1889b7ec4303832f)
(k 7 12 0x2d31c1050ee4ce11cc9c2ac0e190e0c21818f4c10501b820cf3c9803050060b1228514068b40d3fd98abc149c05572f24cae17f431770c8583d27018a13d934515c060ff68a0c49ddcdb2dc1059b0ba5a2fe8c12d182294303051564c272a87b2d1109b962d23e4d21db9662bb136b65a4fb4383152b))))
(br 144
(br 80
(k 6 7 0x3d735c067887704146b8bf4d703dd82609ba95a0e161763a26766b875e353084278113ed83)
(br 88
(k 7 10 0x17c94aa2f87c4ae3974ec6c1d0b7b4553b9d136166b82f767a8583813aa8f81cf40997ee118939e85dd709a08529d00fbace1e9740f3641093b0f0096b83879da064bd37ae5a5f2b)
(k 7 9 0x60c28a414838445fc1971e2291105be3824e03bb44e418244f36038edb1830bc27e8389d6bb1090bc420a52060b83f9788625f1ecb4a427212b04e7a1e909e20c7c49c4087612fa525e1e065da3b1d08a2f0a2083e4fd291b13)))
(k 7 13 0x1ae106dd44826fe5a560f8943c0f59883308d8ba1efa2e418a56909d9dd404c5fb0766056ceea09c1826bafa508a19b073c32ea60dfe1e2f13cd453d01fec273d459b2b114541fec1c3bf0c09e1453d0f0b01d570f60c64be03216832507b06361fda39d420341074545fb48f661027891cd78c8f87800cdf2c2d65f05c3d97ecd567af191b3b)))
(br 64
(br 139
(br 93
(k 7 12 0x320207aea06129da019142cbf2410673d457d070fa8aed0ff6038bec04bcac3d4a8c93d070f52a068820d05047f83ecee541fd41e9740450ae8a12ebd4352a7a765e1e0680c3b915d5362f97d089b4505e772a0ba24141c6c02fb19db4a815ebbb938982e77a1019f31fd15dc775f81a3d1907aeefe252b03b5)
(br 97
(k 7 10 0x712e7b4220434431d43417959ed58128797a5ce58c254edac45a17a8451e8951b3b6b0320f1fc5f92b81272f13005fa8a72773b1fe86b2f26c1bfdf4bf742b05290e1ab4a81c3c771b1dc17ea286b5fd863452fcad89450a2bf959e8188a6102b4501713b50c433b15)
(k 6 10 0x30c089836f5c4e1eae3d43c360f5c90fd73a819e893751dc4c0f02c554223fcdd3b0ef6e5f5d041c570ea060a8ea0676820564eae130146bb509cd7ea1384eeb3697033d5d)))
(br 140
(k 6 10 0x14978483b041cdae01e1718460d8c066af5c1206c1c427601c257d5c1b3982fb47ec645b4513)
(br 164
(k 7 12 0x1135ce68a4e04af863158302407cbd833ae2f805c903c71edda174b4018222abb060202abb07afba01aba5a5fef012dfb069d741150b7ae6fd9cc4ce903db357dad82a28bec007745727d9076641b59885b39898beae4e02b5c47e9afc7666bb580f015ab7ec0ca42b8684aafad55c240139206636fd9cc03048120eae021745f91908703455bd79b)
(br 172
(k 7 11 0x3982527c9862aae3485d411506109690ed755f5c0ed05062a01f060784b9a2c4c0d2c55f2cf2c45d10e793ab822b107ac921270e6d306c7e20996aafd01cbe831515c1b5aabf4071d80b062af60791600acad41f964197e13ed0f2ff00a5e150fcacad41f77ae0f81b83ed5a8d234acc0b6b8f016bcd70f3bf329)
(k 5 8 0x9b6a1e0121e4e760fbd82a5f13cecd70f1281517ead8630f45e1)))))
(k 7 13 0x7c262b8ea0a83a176339e84ed041c1384cf43acec55057430f6804612d47f23d6d82f8fe6840e0524a64c7e5f48206eb4a00fbf1581808821591477bf03b56728574072fc2745a105f91fc9bf603a089806a3f2fa5aa08ee1f7e0676122244c2a09b2b270a80187f9cb192897318a8093b074102943d7067b477010892bd73d04fd874240d8ec4df8521d433b0383))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200100c400000000000000000000000000, 0x72010000000000000000000000000000) :=
(br 119
branch0
branch23)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch142 : ClosedState 0 238 (0x940c000000000000000000000000000, 0x72010400000000000000000000000000) :=
(br 89
(br 137
(br 139
(br 165
(k 7 9 0x1d2b202008d50119d90042c80ad8b87b2cb153c17fa625e49011f07fd22e91e321e85f0852bf858045ea4478590303ae8c8595d0b808da163a3d821591746424c51f018f291c17a45b17011b)
(k 7 12 0x1082e3fb0959805646aa3d641d334f017052e9180bd4ac848fa08df4ce6f908d66b24f011b5b1260f84cf504339a81c131e0051c0d80bb828091fd81d4ff703a46333dc6c0e91ac80ae8c84941108753ff8f66a029efd6cc5d06c0cda330bc33172305c8425a42a6bc3313f71405528b81c9c0ffd036603bde666a07130cc3d0f47f603f67a8f921090b))
(br 127
(k 6 9 0xe88c2a8f8b60dce63d14351041ba3b5cc9946d9c19e5953660723f2a22a6c108bb0e3e720af1e6e318f8b97b2b481716c146c3903fc05cbce5bd9418828745b173301)
(br 145
(k 7 11 0xfb089235998082e0dc170959430158a1f97872aace248ccde35858e597afec0b978661b9ff5acdfa0fdac80e387e2db490ca334c982e3395c4c1266420b8bf21503fa8f37cf8ba174323c35998de7c550567067966305c6fd1984b480171c3fa66014ba1fd1b31c2e9c87e439204cec45d1b590123)
(k 7 11 0x3fe0cbd437499fe506a6ff87ec3d1ff86f3e013651f490dc763dac7724c75b4e509a4cfc81048c5810e41f640122ab2de860d81b2d87d86042f1987c175b0969147268f24c108e83e967d405acce7c550cc040da3ad82b39181d6383b320ebdb381b330cd2eb6184cc748c331b6ce3a262659c690d59ce4671d102b22100e7a36498f1f41))))
(br 127
(br 141
(k 7 10 0x9a04dfd9a1605a2d6837070212f3fc5075141f84d1f39e10eaa819656cc0bfccc8f650b271b8b929c62593c6c931b91c48bfa580af18c6cbca4139456738d9a358143f0a6d666a7f8f18d8ae67330c64a22897a4274b1345c631d6501)
(br 149
(k 7 11 0x14c6de32b0644666028d8ca3a0324a56095d59a067a4ac37c6548ae0bdad2e46360a0e83d48dad56360a3e87494ceb44f82857051b0722693ebfd3ffe38d2da57650abdd07d95cf70d6fb5a9123331708e789ff18771ccf81b392527c636917651f)
(k 7 11 0xe89b7b98272512c37e909db41293abb48b8de03fe3286cd5bc7d5a0193589b7b98ae0dc3ff9b2bb48b80ffbdcd40f5a16ba298f766569eeaaa9378fa7805230f8566e096162e158561ff0ab781195b7e3fb8177ba584c1a47f8c2b8999b79a8a92a8662f9aa602672de718acdeee118332cca9284b592b17005ef45016b219a9adb351)))
(br 139
(br 152
(br 149
(k 6 10 0xacc93901c0a83f4e38490c818721c9382a854d87747d87ec0d740ace268f8b2ef3e8497d014bbdf4a02ace595ddb04fe9786df425150723)
(k 7 13 0xcd1b626a60901c1216638167ff0fa0e08c3ff1076c0f9ab53ff823cd07c3ff05c1f6077d1fda980e133d8a613e3d2d9a78166687f6a610a6c24170b21597e552460b66a206abfa7e68071ff882ff66b6208159c109aa669387ec7fe66b389225ea9cce3277f0b99))
(br 132
(k 7 11 0x5ab082c02a582c174644c0297e461354bb55112c77c99cac0709a3601a58460e8fb6b16a964e2581d072692fa461258ce57aa15857ee2e0b591b416158474a158382833e30a5b5e96d1f456057a5648c591f0030fdb8d1f62c8fecb5a5675d1901)
(k 7 11 0x14a07051739808ba10d76a44fd91b296058b5675d1d0113c2d5d4e657d48582ba90d8280a3a8c640d84f6ac254cc99a01f8c975d13407617d171843df7b54f0c26217e464191aa1707d98e0ec25e065742c8ced87b4b6a0b87e07e300e6a0187fd746c2549011f)))
(br 132
(br 145
(br 149
(k 7 12 0x13e46561b13e17f8cc57c619d8e66024ea35673bd344becbc276b59e347d87fc6919cde6f90cf6a5fb48c81fb0cc3646b2348fef6cc907fdd631c5907de083fe03fa07d967041ff6ff9bf4c731f6cc7eb3fe8ebc61665c0517e53e662e8a91d280aa9ae8da734737)
(k 6 9 0x10b7a4f9648dbc0b258b891c51744c05cd1c66a092cb787229e686e5e13b5671c79a5914ed429ac8bb482609da813f704b78fe119b51c0b85172b))
(k 7 12 0x1fe30591b6703a1f67e35d14c1baa84c36c4d9d0576d40d8f85d591d0cc6e9a36866461665c25e0565a4650d8c8f92e873d836337a1fa7c0d9956a3e2c8eaeb381b1acceec31cf65c2a6e9aa631cef5ff9d3760712cb2ce199942359f71d0973f1b184ba67591f0564627d9c67cd23ec3fe1d7acc5439140ad1f78a87736bbb4de301))
(br 134
(br 149
(k 6 10 0xdf341cd886662b20fe86e9a0fc8f7a27d256a3e092479fdb03e8fb528ded40a9ff6ed9cbb194dd354c3f07c1c1512ccc0c151986b234947e3)
(k 7 13 0x6771aead41529b768e2d84e9a8a16d3e2487e4a1ea6d4a99b8396511ec2f7233143f9f88492659f214498fa95314c24dd87223cd0732f188e126ec1d047d3c5e84d75410278d1c1bf8c25146e208424932a985d8be52a722f734fdd609e31f99))
(k 7 11 0x5845250479304a4fc68acf3211e949a0ab656d250e48e3e04e721d1f23b388e23dd82e15c5f65fb3691cdd354c250387c3687fd761f47e3011b41b4af8ce5334701095abe48260ab68e801c902a9717da985c151d5d324a68e6e2c40401471f51))))))
(br 94
(br 93
(br 137
(k 7 11 0x2aa18154d8b6523620867052943310b2111b12ac612b7376012a82a19f802de82aad1a6e40a32a2016f40282b8b7232021b7708c6296c6c0372008b6375a1541626058af3f8a07e5fb055b511705515032b32aa21efb43c1343008160bfa466b40650cd41321671d)
(k 7 12 0xb9016083bda0443bda1e139daa21cfb43e8c0eb44b60689949622a0a80e1432b887430615c43a2fbe10849b588a8035d8519182170c1b101b9852e4a212e44050d01290a4067e2212c5ced5117a1e0359402ed83cbc1f21727fd0797dd8964f9012777))
(br 101
(br 127
(k 6 9 0x761d0ce552d0b45533844a77202ee0843c13898582676e60980eb989df81a9385928265c80b255727690224a050117)
(k 7 12 0x2e654e31112c2ea600b654a0d20153272e734016c85ed82a3497202a6ba07ae4135cd5d7202221a0989c0d90cc4131d0f01b013904c022f72760e2ce2205caa5aa6af04e220b49d4d2c029746736fdce373563383438eddce08b18534454036c6e41f61741fc82b8833724e222e6c4b9155301042ce17485c401b9042e20cdc9380b05c05c401b90d1377))
(br 105
(br 137
(k 7 11 0xd92183f4311272e43b85cad3fb9ab006d883ec1bf45e8107fb549ee444040bfaad1ff87ec1757002ee104fb029517b9131a4b15b14455b959154557fe8be400a88bfade1440407d82a35a3e544d4056fd455b8e0b802ef73de068736201f62c67ee43f60335a0258dcb5ea98e16ee4066cbc05efc73df97e6b16a20b8ef690fd869178bb99523)
(k 7 12 0x19c048cbd2bb24e0041e009ed687a00b849633b206118236117046e60d42c5e54bfa28984130f0ce0fdd6804d9c7f2a2220256826a201ae2b9151724e22326e54c060409908c24625da9c6b901927b9110ce5a14572b21a14564051687f6cfb646025e08dbd6a1be5c24b0988cadb32a039a688822077202133d77))
(br 85
(k 7 11 0xb50bfb8216f68174f08eaa17c102635473d0174f471ecb7b6e43bda83a0f057de33a59682e0997a465616b3bbf6a882d112889fe13c225ced939729136c541f9189b7362ee1f87451770b856088b8a2ef725fd0d7722c44e0fb3591a3c0833d8a380cf4ab0b45fd5c9739bb63c447b6031ad1d9c5cbb9725fd51c101)
(br 81
(br 133
(br 72
(k 6 7 0x350b0b7b43ba88c54fd900a7e86760bf543bb38efaaa24084fdd8ea80fe9781fd87eb3d583b2f2c42a1ff206ac1716232efba0ff01)
(k 7 11 0x2051c28aac3fe238afb4ab81b111cef2fee080f26bb8728e2683672067a1e816eca3bd8bd771deac473d1dc8f0f907a922f545dd9c2f46ddc77ab11cf41fe031622d1c03430b85a0a9823d0b0177132c48e0bfaa2ab2f7685a11d3e3c4f1f406ac054a8b1d581513b23))
(br 137
(k 7 12 0x3ad90b416e38db381707a188663a8b3938ae4303f2117f4d41ece26144ce1459f2cd405ef7c79f6ad3c8f21a8c0fb8cebd2540a4333a8d9918f52f03a3f1dc171c3c08e7c6c2e5fd03227cd885405c3fa11ac93fc2381055101)
(k 6 10 0x1730276a03f9670b0b82ab53357e0a5e638bd8507d84f0413b883f1fd8148e0405dc518e8361e129680291df8258fecd42db3670fc33a582747bd050177ed)))
(k 7 10 0x36cb4512fe80811c642d444f044703f07d8084cecf400836c2760d202813bab1dec1017680515005df02953b5123016ee0a8a492208e9924e5180ffb3ae5044c1f93ac43f03ec1555810d551f700beab4a8dcca87e03ed84278b8775167b92f233b21))))))
(br 134
(br 101
(br 85
(k 7 13 0xf164a01c25e7983164e5a7b8d29a6e77a10720e1c9bb18039c8f9de4c073b8a8068dd8c5c270f84e0bb19ba486e318f9c82d6100bbc2810b1cf825968968a77a18b0725a771591)
(k 7 10 0x9519160f947178e02a4d222f0d7102527723258d4605ec9076351b881fc101cf47507c1c0ecc4bc9d8ee4e43b2642a12055de4cc60a8373bd08542409073162fc8fb1b881209d3cec01e3d26279cb18fdc9082a072023ec61a88a1f99a3e3))
(br 105
(k 7 12 0x25908183b590b9338f8ed64fc0f4a40c373f21045ad3b15ae2ee2a120a8711577304761a0a8961f8fda81a09825cab41ed6da81b8c1b9f86e1dc6e7e565e0eeb24e2149c279b9598e07d87f2b27f2e01cee3b3f01803822a460a4d84f23002321a5a33d2e7e3e019ad1523209d80e03d6803d68586f2f67210fd04b5054054c2b0ecad0159237793)
(br 133
(k 7 10 0x74108b1101117ca0e4613c1c0c9896ce507116b6ea02a60051c234d958271108a460f2e1162c68a5c1eb4e50fe5c34541407c2d2307970120e3f08a3dc64ec1c8c540139a8a76114ec7c864c0180e47f853cad0487d173484472b00c8f889c8a5750e47c0b62fd1fc9c80839165347493d)
(br 137
(k 7 10 0x7050b61f079301415178487e04c981f6b3d216704f21029184609bd027c49089ee707930184ffb1f9235073d1f410827a059231915519460c91c9842010071c3e7a0e34804054509ad)
(k 7 11 0xce7a3bc989a01c8e47262a5e99d260947d7aad0253f31097a59cf6d40259167373d08bf7569348c45adb3818cc797a50ea91f47491b6ce2b4143aa38e20fc62a1249ab424a587d04239760fb1f03e820023e928e178d68e2f8c6d03fd1fdd8047ca313524dc0176f182d79cb5d421518fc9a982a0977645bf0dc9c0294854373f43a30999)))))
(br 139
(br 137
(br 105
(k 7 12 0xc638184eae0e06c0c06e5c2a7e4ff0541c8c05f65e1e0fc341c1966815ef0541c03ec040e5eb2472604d5c63da86c1ac1f63e0fc584ceb0a2d5d4fc0cf4191a55c1fd89180c97918a8430fea55c070870ea92f6d0f0bc0c978be41fa18186ff153365eae3612225d4b51326c750d16aea067e0680c308fcdc8815752341)
(k 7 11 0x1d45f236460a2b904f4412e48c450e9725cd2ba8822440ee47c2483f6d46267a42064548ab0919526d2084f1b28cfe1b2c8c8177d6123051460871dedd4450195c040f308f9e838320cd180e3f178788a1873c323a184fc16064be3ea56403d14b9118d8381e118d808612d8d8b8292a0be546a3f90ff1c63c8818b207b3ee4e70980f948507213d09))
(br 149
(br 93
(k 6 8 0x1440ca39dc072f2b1d43baeed85de3071507c1f5901c646c6d81fe36835c6ba0e0380ca67a0acaea213834e3075d2f0f)
(k 7 11 0xb375051e802a352b750515c1b033db90702b06c56ee4603c1d5c15118360e060a0bc8c0bd5c3c3f0d054228aa3fc8c1e4c03ab81d851f819eae806549f82ff64918c923812e814a4702923a8aa3f184711cfc5422cb8541e4cdb0191f9724d287e470fc0d9c2d6d81f97074f3d53))
(br 143
(k 6 10 0x1aab8a727623e03089b6cd505d4611c23e1e7a0601ff03cbc84a72602ca5617507fd0425a9584130f3d775d)
(k 7 11 0x2649975278615d07cef7201fcd0f5da90ce038279a1eba33acc5f87e68030f2f12413399119d6621e68f65e1dc0e156c03158bc0701cb9240721efb9453d02e121467721093d0108bb0ae83b90a8dfc77519584ba8775d0f46697f41f3217f47d0f1faed48ba03f9e3244847fe07bf8480be42575c41ed28822109b945070b))))
(br 144
(br 137
(br 79
(k 5 8 0xfc9537d8d83a2a415d05416c0e242aa337d9122ccb80db915224b7462f905)
(br 84
(k 6 11 0x24401c3e6c0c0a9572f0f0d0130f912137092a409030090f03b93d009e51b5195c140941)
(k 7 12 0xd092bca41b05f6cb12008131e2e49b90254415cde241b87f141389e1026ca921e014f357025b72c093cd5c340e85c25441e8240ce90982eb6af725498c4fe9bc4cb94788f0f6f1b848267a430a098267a0901f575d2241400ab817aeab8481434421e0540a12a20540a122b9edc83d134135)))
(k 7 11 0x2080f07518a253370902fb138532205c861424158780b0f109ab28980ba44dc24056121e0e05522126eba005348918802561e05c56020f91655700e370905c16f1858561ecac61f8b43f1f0b8150518924015b4440fe444096d0b1240c3c0ae4594311582968299e8624f9b10067a657d1f010247a0512429e90ad1fa01cdc88265301c2805012345b9))
(br 149
(br 79
(br 108
(k 4 7 0xed05d4c458d83d83e62c7c5b45b947)
(br 80
(k 6 10 0x9304803cbc981d97458157412ee01c8f260900f26095d7302f5d513b0241a1ea720e01c8ee6a7260681a0a095db9)
(k 7 10 0x112e41c140fd44775c82888455103b6c76121dae574bc39c99720a0326a0a1151cee120ddcceebb361ac0a220351c11770919ceeb95d2f2b0f5299ba380e1d96432ba120b22f9049c6baee44a6c4b844bfa11d6c474bd7a88be4ec0ecd41f2238471107cc58e5113d4d4340888ebfd8b08e22fa355bb9051b)))
(br 69
(k 7 12 0x2a4b9031100f8197f5d54c07ec0fd8899d4cdc0ed5f9c3b879380d0f0ce2aa66e120ed0d3b0f00612035dc0fe9d88a880f7702236ae228bf111b03b905073471a2760e1cc1e8e0161fd1fc839cdc8047d56a5a398443d1c19d3444dc238c9276d4cf457768ae076da26398ed5c343c0f85db4172a42e76ae5fd65014534705401dcd1f9c0f2709e3)
(br 74
(k 7 12 0x30370471326e43b0f0708a0a62c6c0c441403f90739022360772078b903f511524b1038e66f2ea67a07c4c1c46e0ec61c41c1a2672e30db2fee083bb9034bfa248783ab84505c7ee4449585dcc22dc85c08ba4e42e3e5fd0857b1f2f4b90fa119c55dd4d941d8798a0ed7feb2111b057015d55107b69bb99592c228f8ec5c1501a1e06531385c9e8bc360653117709)
(k 7 11 0x1dc15823d035c61d49e5fd991d8248fe4f6e41c769bb8c2fe9dc14055d0033dc701544370297f4ec072c91b033d02dc8880f0d1721ab23b86ce30b35f91df743405c70f9b1dc111b2e5642e86877ba0779f6205c70f2f0a8481f47498491f06fb3d1bb906e37da018113d977753))))
(br 154
(k 7 11 0xcac614517a4963e15d74990d42d945c289b8b42fda06575a5195347d1f170240f411254c1f3945b90edd58711714750482884cd8655717d9b95805b297f45c22b18652fea8d34b5195147ce5cc37ae8055d1706e0f320de6437144110b26ea3521e13da1f47c3e8f8bdc9f8735d05c6f730dfb544691680f66edb923)
(k 7 11 0xc6092e8425d24cbb6616f6dc83649908b21505414242884a5c45548a8820b864246d74ec6f0142c5d5106ea60cba9375109ed09749f396a22ba08c1545dc028886c0297f4028dbb8bdc84910dc8eeb53b41f3db95302f720d83e42d483eefb0f32c215947e8ed0dcd8bc421a76123780a2eb9009591f0bfa51157e655f087d480bc34279c815ff823b94f1b3b5d693f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch196 : ClosedState 0 238 (0x8140c000000000000000000000000000, 0x7a010400000000000000000000000000) :=
(br 139
(br 137
(br 105
(k 7 10 0x1bdacb216433350141f2c1b074360f907f7dc1e320cf2c559c2198d0fe87b487f0fb7874361781c1d411bc3a1b47cb581b070feb0831593146297988d84100ce78407a08ccc5146131c7fe0b0cfdc07591d4f)
(k 7 12 0x950c22e6614a3269b305d84148c09ceace0b46125bcd237892d227e3e583a1aaa5a49f663787821c7f607f9be4c41bf485c6c0cf48e84f371f614101f8cd186c8c3f05fae8266836de0db2d848e4c1c358d84f7f02fee360f41026320d85f2820387c26160d827fb8f838063e4c0d8b86f2313f5c1c1366217231b0105002623da6c7200a3a28463a17338d))
(br 88
(br 105
(k 7 11 0x282e07d484cd4b380bfc06ffd0fe9343df4270985c03a583c2bae171a184c50f250941b051701c0797a09320bc9c3e36a4dc549087bb5c8a0833fc843c3ff4844640c38812135612f1ac07c85c26c712ca24f81f707c681b6b27884612786c1426dad9c1e4f8d076f)
(k 7 11 0x28c0a0d904dc038d72128f68064c28f6891810b8099a98da27265aca137a6504170042799a90a96b231b0519a130421625beccd48038bc953f5c4dd483c02f88d80c9805010b99c68338d0051b8d010cc051bed0c38d05175f))
(br 165
(k 7 11 0x2585837da0106e08ebc034bed510936e3303fa4d0d2dc1d3381015300290a081dbc0ce041699ba91808108569e4a36086dc5fb57c17385045182a4ca307d0405071b8b8583541041028b83ec6a5e1ae4c1c1aa086a5e07911460a330213f3741816f5d)
(br 74
(br 172
(k 7 10 0x25c936e169980a3378d14f76f1b40a33998961be3018d10408504138d6f0084bda6607f3697198080bdb6ebe228ce1e27e688206a82ce8a6e2783dbc0d7ddd436a99c61f1a1ee343f05070b5d)
(br 179
(k 6 9 0x1be30ce46671a02cce8a22a341412d9c25b3a2c699cc842411146d178d0134500c699af81bcd9b43c0d6261183c6a288d3503b7b38b20074febfa2b38358d03cd825d76d0b5d)
(k 7 10 0x5db82e2dcaddc334b07e4bb71b8d021b76d036021a6ddc62f1aa20671a033204e3402ed00236208b82819bb80636023699fb6dd7c0966c3e1609c3e162e208469a81d9dac4b276f5d)))
(k 7 12 0x9e1e820393c1ede038584f4508412d9c9e5e82de1984725230101405330cc8c7b02dbf6af81f0b104070b5d08466050eb6e02be044f492c2cda24c2c7d4e6412ba88402be099750380eff366d0b5d7d0d)))))
(br 149
(br 94
(br 140
(br 154
(k 6 8 0x3ec1b08290be52c418bfd841fe46811290be52c089485fe0460c758694712ae0e6408be97248924235fdc907e471117f8110b1d422837d291b)
(k 7 10 0x20e047f67d1346cb10c23fb3eea8d237ca7cc56c0a4c47db9972e4fa8d09f117145bf0c4b96fe8ebd2361f65cc51cb96fc4dc79346c3f3220c63469072dfd4f97ed1418858089c97ed14918dbf0ca11c11061617ed15d51ab6c63a65c57c52144e11cd922273a922279bc5bf2342704f027529115b05))
(br 132
(br 162
(k 6 8 0x1941d5508d3fe8e87b91aadcc08e223299947d0e556e434c10ea6ff3b42dac03779f84e0a028547d45b911)
(k 7 12 0x1567c5a0d956e405a581cdca297ecc50acbf6360618a3622044ac3608cfd565c4baa82a9cdc8dc887e427c9adaa48862026ef930ee6146323aa56062565a0536f2222c2c46e46c0a97e4bf911a5f919d7f32e2e4e4bf9915587097614507f2e18c39598b7e4b8c21f446e7146c111f89c2b8fe806fdd7f3738a02b9b972fc98abf9875505))
(br 148
(k 5 8 0x550c1235f469561183c3106e332007fcf88b8806be9be7c8cab4f829ab05833b)
(br 152
(k 6 9 0x184a60c6112d559c55c1b88fa0691e190e3560ff11e5fb06beb5cf88e0a760ed9402dd67c7d1b110144a1ee7c3b1be9471a4ac0d87f62208b8811ab3b49b9)
(k 7 10 0x20c17faa9887b314795811571560d44236459d061488ef6af322ab14623f02867469060ffab05b6b6706be84f8311e35be7cecb1032b157e9f817ed8a480a253da385b47248063b3d96e0fe93448a4be8bf7a67c118881111abf4fc16fbc8d1cb701623da758a7ba0891bea4e29dac54986a9b3382d751107c8911442cd61c05552bb9)))))
(br 101
(br 74
(br 142
(k 6 9 0x3b87e65c1ac37942e29bb80397fdace61c4fb58cf5f1390e1d9cb5988d20b17570ae9b3105f643cf8b80e7d0bec077881631379f3963)
(k 7 11 0x29cf8aad218ce4ec11a1fb67389ccc8a65713f62a25e95e640722f96b573b02a3ad26854caf723609827161444c340bf7e7b450dbb9b755133908c6905a4e0b76edc22f772a6ee15f040dc3b7836b757f91a21cc7c46db72686c4b5b934942c18f54c11c6defcbf618d8495142bc3b14571b10f321b250517))
(br 79
(k 7 12 0x5778d9820ced6fa05d72d00aaa112bd480d0512e0a3a20cc4ce5aee4985a261cab8f8a106316a9132b9b8af1a0895c145c71304265200ff71513a8680551571df620504d1446e46101d616b5c978c2b90d0c2d6669843fa6e02262361ded0321fb074171b6b6f3b)
(k 7 12 0x4704089b83e162631b0422720986ddc89a4c3422a603f61dd84dc1fc83f62b0606b064c1f08b6b13948376b3b06e8ff07ec376b11830923e870743e32428aea5b44c1261c2ff3d8f82e055afc6a40b9282e0cf884ea4df60aea424aa63c76fa0518fc12505ea42c3b78857521f7bcf57352640f9c9b44412a58cf311f1a45d5c1a4bc1fb06dadbc6b075b46317373b8d)))
(br 108
(br 99
(k 6 8 0x361f38c5c016522e4a184a422070602702448fc447d4c2054e44e22ac5e0644e047c23cfa28070300d1c033f1b11b9)
(k 7 12 0x445310211532507c0c15c76b91b45bd8c10b088c9174b08b82a24a076b92ff8fc6c871f033504420446e7240baf86fb1288c5845888b88b871f53234705355d1045bd84f924a8f0205b7dc92502e4a878b07cc2065208e3e588b9ba041b1168f3e5e220dc44129bed2e2a03716f60dd8423290dc44951c1f2bcc51b22874eced15e3e6e2206018039280cdfb1e53573583))
(br 150
(br 99
(k 7 10 0x23d54cd0597aa601c196805a386e7e118288a885e11007065aee0a494233f028b82d04523d27248bb8632603a380327cfb2e02c47d54c031f64634fc7c23418fa1a0db8703070b54e441ca38fd548b1ef627e051ea0e07f50e7d2f0311b9)
(br 97
(k 7 12 0x6b37ec794d5c1ae5f68e173b11d36150d1294715e52065486b1fdaa56e6c1581cbe481296e6d1c231653232a403178062b8b6461dd087607360526fd032f47db582a032b8c8aebe0383f623a5c2bda4b854dc2383851036b2f1135)
(k 7 9 0xcaed61da7c680bfa91872038d00fd9d87c0cfc44530d64f9130446378c2b9127e034ec8c1c448525e060dd44fc8b224352e2f231100c0f5708f92471a0a15c1bed2f027ea607d5e341913ca91bc5f2760e08e056f3b8d0354c2d5f2393)))
(br 157
(k 7 12 0xa615c5e34018772f2b9f88805e7cd248bbd5b69562f578d050fcae0bd56771b261be378c068397ab95314d440980d7cb92065d4f6c07fee43f5305c6a299700cbc4400a0fb1788a45dc6d178db7)
(br 164
(br 80
(k 6 9 0x20c3a498553583a905b71c1928b60d71d491a00b02de37831dc30141698a2dc8052fca144bc992f06053177)
(k 7 12 0x281b6e0e0283a03b75f1c72261abc682d92829c338d4a380c549aabc186f609f8220186b0a54948983aa908c5cfedc1146811fa6e230a29131c4074286f12220706468fc1453148ee0e8cb0906e3272e5b93e77050442281dbdc80a7691af8231123d5e342bd487145b911cae05170c51aaf0f66b1ee377832f))
(k 7 10 0x1724a005af24e7c8d1caf13ec0ae33fa924c4fa46e4c44f8ec8d1d141fa4554719f8cbb83f530a7531a0c3c724422db831bc6468520d01cec8e4c1dc76460e110506d1d3b03a4a032165c1dcb77473a7e4768ec0f283ada6fb3522c11c9d5604156e40f165201c0a3a7647062ff)))))))
(br 99
(br 101
(br 94
(k 7 9 0x596bb89666946e40b0e644b91102cc466a6872f6e2e68a1287430d88154460d29d455510e44e5cd88896f68e61cdc5a4691fc1eb91fdc08a26912a2822230500ff88ba84c711284b5569270b17)
(k 7 10 0x1da53122424ba14a9289388c4d89c5db7041414e0844be86a9c981a44c881a912101c17095574401d1ff3e699119372930d3963344f10d14807f217bbb636cdfa0f220b8a228bb9cef449858816085b48f8691f044b45551b9530451ba88b81a511457cb57246073223eed1cc851fa919f220e7125494e79587173bf176d13))
(br 133
(br 131
(k 6 9 0x4b8a6561f4f63ed29184088be8038f2bd7288d82627bd83d969a86c45ccc93487fae01484662307d2161d72501625615117)
(k 7 12 0x18617e690a0dc414caccfb635cae0cb4730ab1e48955f41b24928f8421b03efa2515441117ff8bfc6ecff4210c23ec317fbee48917f30c140f88f870e1b2529170b0210517144428a0666b021021565c72522ec261b890881331088be842dd0679213a6c85fdb6013553335037920e1566c1caab39094803199a8dfa19a992e392191084c333110bc1))
(br 117
(k 7 10 0x2b970d83ea6b99989e0adc6cc3987e5c1f3893c6c2c1c1f16816085a45d841f0845c058b96944a42cc845c07d4c2cb4170daa616a3238203c5c3f1f01383690fe880f9b5a45e463420c2c5d521ef3c262254e0cb4548981dbd3f07e2ec3020945c7b028f64a5a106162e23d4833754796aa8360288e4a2ec2522784a29858421e2e4f8162e058d87253d72d91ed)
(br 145
(k 7 11 0x6a26aa710c11709637da0dfb61e4405e08dc094dd247ddaaaa61c6a60d8666d35c10b0ee26092970e61b102f68b2717b80bdf82e56521b610843c0da78854cdc4417f81ed21a81e2e07c8893e690f9660fc3558d)
(k 6 11 0x31069591f551526e0924a0e06c520e69129b8f9cc312af68470702e0e30c1e05841d4cd4c250704ca41989c0aa833751851661ad8741dc4530d4dc0d8ff41fe40c261ff07110b83)))))
(br 94
(br 154
(br 140
(br 156
(k 5 9 0x768078650f27cab83e6551a0449c4693a381aa3ab83e4c21676816ba2e9db068d997d)
(br 135
(k 4 7 0x38aecc11052a1ae0d285dc8578d99)
(br 163
(k 7 11 0x8c997503c0b654c87688bedcc7f461184d476dc92a48ba89e65f47d6a808dca65f6ff94b9184d408dcbe9c85d41be88c63185fc612bf6fc9c5f7d232860d2bedc9a431becce283615f6aa7199182fa45615b)
(k 7 10 0x14434ab9063091ee56c4cbe82ff3eb096c9511c73b11fe8c2ea4f9d112a67eab98ce40eafa0f90fbdac3721aa891d7857834083fdb91bc1aca55c688b1aa8863c132dc9181cdce09951a20d8c08dc8687db9c101147b9410b75a5))))
(k 7 11 0x174bc0a4aec44f0e348cb2a7d08d866293c3ab98ae2e64183ff41e1aa8f64b12d443dd787d5f4b9902306231d0b93913c8ebc870570e1629b245c86ba853b9117d4d73ed05b720712fcd6286713c683acaab32f62ecc571734d45))
(br 164
(br 140
(k 7 11 0x570b17ffcb92a7d1329028dc9fcb87e461ad98a9711d6c3f20cb7246c38fe828c3290b941a38b941a389948270a4fd0965267e8977f221492a8530ca5dc2361cdcbbf826230461307cab808fa536e5f4194df25a0f3173)
(k 7 10 0x4d94b4a2ee2c4ef0e194135f6b04d755dcc0ce186f04c2aca5aeeaa3094402226fa652db91de46bb03594f4dc8997620c0596b2948998b9a28163f046228302b22ca5a118b9a5258a2465a36064f65a3a08fb4d0472506160877b5f230115711af82b06265a23c4c03c5faae9e3e8874d750cd7d4d231bb973ed))
(br 169
(br 152
(k 7 10 0x329442db91fc712aa591a1cb2bdcc8137f3d8c1b9110731a04ce59409a38e4440165a26ca52622f8baca0cd29311cb2a68baf6e2e607ec82055c83541092826f9131577206ee44921417b3b)
(k 7 11 0x25a88b4876f186711fd2e6554092ea02d1d2e655431172820857282f6ea039119f11ebc9f60b3de1f90721f9af1728e3fc5e902f9f74f98919d8d82723bd8c32f9f09e06abe65312d7bed099414fb886202dedd4b9231b3b73))
(br 159
(br 156
(k 4 8 0x2d7f771dc02f92fcba5f5fd1664d517)
(br 163
(k 5 8 0xfae60ca3b32aa1842a93a0ecceb0c72cb23fb65171063a4fed)
(br 170
(k 6 9 0x2e44c3955710c6738a76034133b8f078493b32b8cc9da24849b97517572467636049213b410927772e3115da5a1c51417c68abb9833b4773)
(k 7 10 0xb95b0dea2aa2e3985c831d130593b1b3b4741b0e8c23b2aa88b91897e12884f3b05562dc9dba8d85f5520fb4743b2e7b5cc19572c65ca4ba8b90145f639f3ac924b9632302d635b0e30291172dfd2d828425b63552717a5))))
(br 140
(k 7 12 0x112b948c35b851065245130de1be909a361948dbc3b71027612e7bc4d14bf6138362fb10267ea3f462451313615fa8fd3bec9e6413aaa8a5bfc89721f416c34a0ed868c4b188b69ff12c623897ef3c8b3e04d65911de488a5e29a0df43b8d99632144e38937144d9fa14c31c471b31c4ffb9e0885f7164eb60a0caa571bb13e76de1c665347506d35860c431ef45130b73)
(br 152
(k 6 11 0x1cc390e8c4ec27053727f0ec6414b3f47f92e62dcd3f60cea83b39ae8353b410ed227f39dcf7898e10ecc89f712398a5c9ca48aa3a76f61c4557f994b)
(k 7 11 0x96e112f0d56646f5106223cfb893c05a7f6876713d847719f6f730bee2552e425afcc8464b51ed11c5c889edd431278c25927f79ec111e6c2b218a7d7919d8d8527103f3d933865e1f91d483c31948eec3eb54645d7b133b03b233f08c17b40bb9e32262e8329b6339551d)))))))
(br 89
(br 164
(k 7 9 0x15228af4177f3f30c542fd48742fa208a2ae612e0b0e719c6ba7e2f22398da2e4f0263f238ba89c7862223ea41454c1f52e60c42ca2328cabe51194be6fd8f298e64b4a9c25f690f1757)
(br 154
(br 88
(k 7 12 0x5d94499947c65175f1fc691799132360fc144b93211321a835c11793b48bb282e2f24c8409e5427691765af47e93217037a99939836651c30ad22eeff00df849ea664e61737e878329b87ea4654a84213b2b48ba98826bc982e735d0aa3e39ae8de1f176539)
(k 7 10 0x724fd27368217f374a2da7e33f5ce2a1522e4e0a328ca511957c5d8611c9c1d1530c4e075b42a6e7e368ca3e7333a20a3e31f3f2583f1f39988ba1558d941fe61c145e440fa7837258ba88370fc311))
(br 159
(br 137
(k 7 10 0x1c208e8fd7fcb03737e8d63c33a29cd98b6a30370df26a4fc8eff3232c8402e724703ba22a6c03e0f9815d390398132c85645cbc213248c2e9c8575d288c71e2e5e6eca05ebc0bd78982617d708e4fd08b7e3f2f1144c5717370f)
(br 88
(k 6 9 0xfe874b2a81e7f2a8852787a915e72a9730fc472e8fc21329bf63c3f530aa4fd17644e47c5117c5eb21b063422f9a922a92765035f517ae86eca050f17)
(k 7 10 0x8328906be2fb9c329cd78be7e3e3842ff3f817653f93ef9c18c7ce42b5e35c3f9a2bc7daefe7f320157c2304b82f893c18b89a12e7eb6ff32167c48e086a4e31fd765cfc7e041944c7dae0f83e6ff3684fc62e0f83745991745df4098f9c62e62114ef32194b25f1ff8b831ccf1946ba138373963651f5591)))
(br 137
(k 6 12 0x643f3526ba28cb931e5b35c3c07f8988c3990363209d4c98360a7e0388a5b155181fb07c17c9bb58d836aa9b87a383603d143682186825e22904216f079301fb6d6539)
(k 7 13 0xf3037e24fb11ebc2bf75c11ebf26a4fe64167c49f605fe735e19b33c67e3e39812c4d94bb0e0e6bdc6623e4c8ba3fae03dcc399918a283f082ee1ee318ce6643938d8c09b9333c67e3eab222787e55511545fa9c31103732238fc7c1f2383e9617c9e3e27e189613d4cc9bf63c07d76447b733907dd700cf75332730f57)))))
(br 84
(br 154
(k 7 10 0x3b584370f0505c37ed531d40aaa82e24aaa39b86fda02f0c0b1f1b83cc875a56189527c8a9217d28c2e4c0beb8a5276bb0c84157c20859820776c981b111265bc121044c3c9069182dc81bd4cc8de264bcdc310b1f075374103c5b09e1d85321b05175d)
(br 159
(k 7 12 0x664c02f4ad7c1050c21e3503f2e51d4c98d7a311829d9084fe876c0d1e484a8fb7953da43263a82a6bc9dae43820abe123c69324eee54d7ed092ea4f154a28e6ea60ee4c0fba84f7504c4fd70347e04ec3fd4817ee9fea43676098995554978f9522e6e8235e6411ca8466e2e05f8423553b055d)
(k 6 9 0xdc0dc0d1c1dc5cdc14441de5d53260de5717d73070c157c6f28803e5cdd043feb9ae309b908a937571848c145d742d007052dd70d8c330c841b230517b9)))
(br 154
(br 74
(k 7 10 0xfb79326eba1768c0fa654d8f8c25d08da2a0e68a2a05f949742a61c87caa085cfb41a858bab81f1346e92265d46e728a1a426e48bec270f0b1a43e8a2ec6ca22bb4c32b05f64d93623f55f461c9b26c2fb27c51705)
(br 133
(k 6 10 0x13a4c1de8a1ceb9683d9820d64bc2a4995054920f760c4565a18926e28a15c725aaa0162c5d9423888fa18984564c0d8b8282e19a73ae5a5165ed)
(k 7 11 0xe55c7ca1028d45c7306e7b65498576f17615d02083dd8e66e2af6c1a78bb170bc3ea3f6c18184bcb7b64c3b68e852657655f1cc55379147c1cb88598712c6f7e30b7fc2cc38ab7eafd8b0576569a91bcd45c83165949508f5e0a19684611b3711ed51)))
(br 101
(k 7 12 0x20fb4b441d98eb4a2ebe14a5aee2aa7c6f2d085747c2fc88146a0131fdc08266f0e058b17611bc375500b7e592441fdc08572137492a4910fee052abe2ea2518645d5906e8ff0fe9921b86e8a6fcb055a3050b83e40502ff1a31717cc0916c9213b11506147d434289381b27821d449510d1305eba053eaba1aae0b644ae5553b9)
(k 7 12 0x1a883265481b5b610c4276181053b0633b6481b3b8b053b47676a99921da6e2c864ee4171738216f6c9af8b9c905ddb16610c453e714cac1f2244e2f5e06f928b4717c4ca409f6c0aa8a2e2047b91b0bd78379207f4afb31c4c30235166e62cee0c17b7814899047c70b08b9b8e239308366a3f8fa4f1b1160d27f81b412f59b93b5d)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch264 : ClosedState 0 238 (0x80140c000000000000000000000000000, 0xfa010400000000000000000000000000) :=
(br 134
(br 95
(br 133
(k 6 9 0x164d066eb4abe418e6b55f25009ad190674a175f4f0e65292466328e13eb6920452464473183010acd24193c392513a5b1fc867191ff8d21aeaf6064c4499f012d)
(k 7 11 0x13f7506b6a010b5f10ab41693d9427a685a095d44f3726dafb8a916c585a6ecebe2689bd23b864771ba6a3ef45a9b8b5e92d67015318d42016f4a1358912402f2534d403334730c9a16858639f348b64ba9d0a78a149018583))
(br 81
(br 193
(br 132
(k 5 6 0x16a2d1063087e4f77a020580b7f184b21f9bd51)
(br 87
(k 4 5 0x2fd48bf6a3c9680b2d51)
(br 78
(k 4 6 0x1484864c5a4a380fe525130a3283f9492383)
(k 7 11 0x29062ff096021217c05ec19c1861c1a7af45fe9ff106025c969885a728022b0762134cc45a49180e4a81cffa47cc1a3800b1a486e7e1f8e400afa0d3ffaa07e12021f9732a5a6220c54093fb108b2f8311a381f8e5df7aa20c045a6220c547f621c8f67e061ca397fe7c0909a0a0099af811a8ae4ccb42f18ea2b9330758b49234729))))
(br 172
(k 6 9 0x54d1ccb9b525041d9afc783ce6a0c959c653d866e4b4770942b0617b9aa612c1c793ee311d4cb30943fae383670330e01465dc973999a32308db9b0f3e9a1251d062db901)
(br 186
(k 7 9 0x940400a5802b60048d064b1e418040b52c06740120d1c852925671b42fda92823d794d7ea44fb557c9f19065dc053417008025b7216c0416958eeb6160af479fbb186565a4a028c6923f27cb101746bd1c02f947ed7827af0b05771951)
(br 165
(k 6 10 0x113aa5012302d3bb2a984f2d0499f6b278091b38a53d96dc8057708cdc7705246015e9bdf8319bb28197733850b4a319495100251d50057ca90168c6401774d)
(k 7 11 0xad9064a00464ef7a058a60b0960c063c04683a5a95f058a69e2f864b577014d1940b4cd7c5f51b29180e0b68d978c519985acaa627d3c4f2d09fe94714b3a966ea49dc060d9c7305d3c528933e3202005b4492f80a7e2fd2db9)))))
(br 74
(br 172
(k 6 8 0x5bdabc8ca02ee36c04dc27c4a02ca71bc96e05b92d04a01092b412d69fdb946030975a420a0b4ac26ab61d2ce52584e9b14c385a677325335f)
(br 186
(k 7 11 0x14d2e641184a88a228a9404dc653c825b3b2896f24a194ad442515dc968de00cf9726f16958ce298a76a9a028ceb52c066570a27f118c4b339b01691a599948ad093f255f12c334d07e332b5177)
(k 7 13 0x4c84a2b4253c5314d3fac90137019d6cca581202ee0093e0cc8c33532b4f16a9a19c16b52c19a988c1988ca6f21194dd49f211ff8e12308d9c5fe50839b90cc8d8f54957c3cf18cea671872a64a12a7c57725a01ed948e74ac2b252d05a27d6a74ac56829ed2c393552c957c2fcff7a0aee0254431b2825ad2884ba82551213761)))
(br 67
(br 165
(k 7 14 0x654d5c85aad0a612998257c17654d5c8121702eca9ab9a51a41b4257eb4650953ab55f4d0945b720f975012afbfd6ae4845e99ab425b90b02e25096235fa94d0b6e5e42304746930334666f20049f90040ccd4c1985b92292300b2815d18928e322f6147e65979b86d0b0fe4e19bd770951)
(br 172
(k 6 8 0x160157c47b969b51a469b917d06164a20d7c160288f07725a0a67e662382419b2bae695a06416e69404828cc2c332384e27c8352725158301)
(k 7 11 0x1342db90b44d990b4042db90b5322f8b4042db9cd0a94d5f0b6e695d4995c90814decb6e41987fd4d4b0b496641986307ccea3825334ea59dc060c41cc859147329abe4a5c96bc824a6cc8175f251062a4199808c3832d0b)))
(br 165
(br 53
(k 7 9 0x1184a88a214b6e4f725a268a31951046a20c84998510908de4145165770512331b28241448d947e0a3ab7ac6a66e3c93427425b4055b425fcb7094cc8eb419b4866463049c2d23b7b95f)
(k 7 11 0x60a8cca0928caf018cc271c0751ff87ec0a82e38180635638bf92da135a038be2dc100c0ba7af84dc8a228994dc5adc96e129739e494284d6af908f23a93ea9490849dcf66db812d6ba8864c3a808b4cd7c26d18be66ca239dc24884934fad5f0923))
(k 5 6 0x23328ee2d7905a338091825690952eb57c12a3879b72db9))))))
(br 99
(br 95
(k 7 12 0xbe72278240c1bf5ca06652100f3f8190d68030f1dd94089ffc169d57f61682c3f16888785a1105c7de8064e9bb38081d0b044bedeb1cb47f017137b6bee11207b61e152272e330de759d7d4c7300824d72996829cb9685b3a088021e0030a225a360604426728e0f6d72d6706c2c33274091b534f5fb9)
(br 81
(br 132
(k 7 11 0x4e4998b5e37917e471c76a4e137900c1681c58332d270163a0e657665a27060d87b07c95441c7be8e848793ae3194239d05aa683bd8f0bd2d530ce0d9c00f947e167d5b54c7b05c187808bd1b05322032b11d225a818bdc50c7291390a582df86614cfe44158dfe3f854aad40243d6bea64998842c0c13f2962452ca4bd3fbf058751)
(br 69
(k 7 12 0x5c87fc0f124906d44924c2a2b9030f017332704c008af750e7d85032d0b50f16a884613b947194dc270742e87394c6c41b549625206ee40ff83c48b129310020baf7d0302944cb95816377d4312fb35c8782e66260043fa078b41fc81effde503d98010bb94783)
(br 60
(k 7 10 0x63b8c5f9ec755200f7e12011b0338c3339c9f619c393885e3002377251032d2e4138b6e4ccb958a548d1c01fb09210f1b419fe1fb03c700a123f2119292131f91a89b827ea5ec4a94b89819d78ba751619916364a03e1c0f7da9472742d1b0161f93d8e80b2bec57dbd8e8f636620026f3a07d4866bf158dc389d1b11e1f5201dec01a91d7d0383)
(br 150
(k 7 10 0x844bdea98b151233f3708bb185830fc04878a26f7e5cbe83f09394dc09448fcacb91b97246097d0e428f29f8c73711c480cbf4890dcfc5c969130605a0f94b188780842f1de88c89077960c2d2260ee5f4bfe0600c12e39ca88b107d826e47a92544ab25526e48c95256c48b898347)
(k 6 11 0x1c6119ba0ca90e6751cb9718262c544fcdd06118e51c911887e9ff0fec448ce8740c031ca387eb12a43a072e24851373f23c3851a9152fa3a325ff9f)))))
(br 74
(br 117
(k 7 9 0xcd4c198671e460b49f4ff70f65acea73a012f20602d1fe6eeda98e617210f2744f730a6d2026bdae4a04ce410b4a9a78b85f988ac0c6ee40095894670b8c73a96012f206360845c36c208ceb360b9ff3c23c83d360b90b699c339d31ad)
(br 132
(k 7 10 0xb0f4e9bf419c3c07b7ea3303fb55881a880598d6853db01c843c5e8dab4131b6147e5603c2c6d0514cdefd442410878053309a8b281fc88c4c0781c84fc0271c3c1bad3e8a228c5809c70f00e961bad870379)
(k 7 11 0x1782849081b7b530579e1596a970e5abd92ab5bf17316005bf294b1f80e9212360638de41733da46aa60d93a1b530366af20607fc6f223c8ee43f1b647f9c8fe7c36a60e5a23fdb60da898e2b4a2063f210fd4c246302d9d63536537)))
(br 60
(br 172
(k 7 12 0x238260d846ee7e00227233308c16df48c6d1c10878128e7285d7cfc973c118d826f62d51c962c418e962b609a6d54170fc6e1c19a7fdfe5c6d239738201d5f37213f051ae2d95bb87b0720cdcb9b59d03f08c1267aa79dfabec1bce807835b1e6fc3f21f89f9e158af9331f9be5ec741e5737fe62b047e65a9066e5c828bf55f619bf81082998f27e2b7b1b03)
(br 158
(k 7 12 0x182159f86e2b0cc5d3a2f827063a1b8331383cf0cc721b92ebe7f362ff04cb92d1b83f210948d7c1383d500b823309938f6057702d0f770b82d928145e6cb908d444b128660a2e1185f07535e2e4cd7e11bf88f23a99d47)
(k 7 10 0x8c25441088fa909032e40bdce4812420245de41c3c5113c1c23650377204a6b821283f1bc968c70fc1b548190849b8018db920f5a608250de483dc87e2746cada903211e4a96702ff1b01c9e5b724583f21a9ad235f)))
(br 158
(br 53
(k 6 9 0x2d4f05fa53c91c7b8c0504ca6fe718840b53bd0f02e2d0704c3f2119863171691afdc897891984ea7ec0b9b07630d4272f05e5c17331383)
(k 7 13 0xb90b02c84470467e0ef244807973f2b13fd6931a928a20238d1c3306c33951ba391912a614cdc094708c420e7e7180e1b9f43725213f2249375531734a37bc86ea2468fbcf025241f908477917d9c8c8903a98b55fb9ab1b4ce1fcae4330dd948c2b19a9898978908ccc3338db49589153ce250584b2a0e8e033692717630565e331383))
(k 6 9 0x5314f3c13350236b95896e410dc9c6f21e0e13d4cdc790843c2d437823f210d2c9171691dc80fda5d48c3f21ad5f))))))
(br 94
(br 140
(br 154
(k 7 13 0xa38e2589c259384ab87986bb04ea65186aa30da3ec443d1c0282c0f9572a8530b5cbe86a94ac42dcc9a49c25948637582e549c5faae1c3d68b4b619e8995b55344c54d036b612239461a09ebc44115899e4eae96fa1e13c9caeef314b75ec33183)
(br 174
(k 6 9 0x1440298a3816138a5541b11044b93d04ec6ab4a04d3cc60c1fd342c5b9928bb837cb78745b014c63b0634846426380a460dbf84d6823418ddc802a947faf5561513b)
(br 164
(k 6 10 0x83518a2a33bc8828bbcb87e43a4a5f44711d9fa6f911f9ca391318297704653372efe14a170606b06169a41dc823948bf67f130f73)
(k 7 11 0x2e52eaa1b0832e4ec8e5c3f21061e961685a5fb184761da0df7556c3b0164e15eb64f9ee58355630c49e5c92c5ca0c9e75541d91d64e118ac44bcf08e5c9d6c1420c3cc5cc0fe13461e04bb87f1ce4fa51b06d6c8c27bf98a7f1b07e0a635b093bad))))
(br 132
(br 98
(k 7 12 0x1088c25968ab321d831458a1223b87270eea83a289d8c8151d0964e41e1ccaab384b0d87632135a04188c398547141fcb8a38a320fc645120c44289391a582308df4cf3527bdd519c13b288e22461388c09c1f33a2b06aa020d874f32aaf61c2f55664190c2177aa38a051114705fa28f9819492215664a3462300f95111274bbf)
(br 84
(k 7 9 0xceaa11de932b60ac45442c4054c15a897a02225e802aabf0e08d7c42abfebe5ff0eeec934d926077d3aba3626fb0953088a8822763c4756abf2e325e87404b58462236588c518a6ec65c1de29c8c823750a2ea161dca837dd7852fffb15b03)
(br 147
(k 6 9 0x12e1cc204d84914bc395a882595a88ce0f067b505c3de80a981e2895808f1d292d9c735e83c059409e041f2e30472e11b980f3c058880887b980cac7301dd83)
(k 7 12 0x9902383e48c04449924422bece056464b00b0a886751032135a3cd843a1086d44ce37d697a0aaa80919d822510761fbad0441242338df6044d532010fda984c932a69a0494cb51bed5f62b0f0ad45fc51144ac045461c06f44888e8511536714c3b1e81837f82713dd011183c90b))))
(br 136
(br 147
(br 149
(k 6 10 0x18ad8315b0fc8872491ef401c3a5ea811c1a485991b0f9411418e4541cc9e0fc4c41120fc46741f2a5bd88773062e62a03f287d5b50ceea110a5dd31837b2b)
(k 7 10 0x3556c1f60d6f0c9641af443afa5822532481127854187bd8230c927236541d29065f4b04eca197cd9cea196e4ec5987ae60deda401c381f90a4299116a52070faa5c906a52317f0dccb919d7c910c4354603790070e254479e037d023cf2931837b2b))
(k 7 11 0xf2bb0057c568c2579eefc0246367609c3c5f69288830f124ec1587b98081dd29a56caa11dccad3c056fc0c72046d3621221e3d9d80891dd4adf81a483b230ec051c6ee4118379a32d59da0ca300cae3c4049e0d2c1101a142a3a08de4c31622f01ab14a2f01278306aa212cc26a1b01114705))
(br 148
(br 137
(k 7 11 0x24c018a8d918638487851918ca89f82302307d3ca28b0c46b60a08cfc510326a998305010098fe4b1c7115104c051ee190804cffa59193f064141909969187b2d08c9903fa6b860b06ce023ef055b08d3c04b1fa41f8146c5e466719ad)
(br 158
(k 5 8 0x264947febd05a338ca8a64bd11bcd184a00de88c17f84786cebe728941505096d2252d83)
(br 95
(k 5 7 0x6513c011102c1e1a01a147ea6be058004a444170c09ca80c13112d83)
(k 7 13 0xa61907bcd18f25a0c64b3209607c87c0b8c15792d830940a418be832951ea8094e646521b5f0122329830a68ec415ad9ed7ea30d818795e88c0d4603cb60df444a305a46016ad9d7c7301335150f7663da79196c18362904d3507e59c46bea300a52e5831117c0252878165282d7c7fe022be024602c2b0f2d830d31))))
(br 138
(br 133
(k 7 11 0x790897aea562706c5214c38192c4ff21fea6cad5c08a49ec18099ecacb45594d5c7a9e1d277ee885a4656363e8397daf10e2ff029872b7d4d255f0f2755316256290046c129a84636fa1286e1c44270ac4c0fb4b926a530891ab88b4d09804f51c05fa92324f0d832249ed3c3fb48de283647bd3b)
(br 154
(k 7 13 0x3eafe289a016be9a01c547027e4d44d995f6b0338b93c221c040bec2913e50fa2bed6008e1ca74526cfd1fe6c40bfd7e47240793e40b17e8f42ba14bf615ebe464f97d03c489fe4046afdb129d15f87cf2b20d2a23a8c6183fc011b5f7d0be036a20f0c87010b31)
(k 6 10 0x763601002a63b14d7c52958c40098808988095879777b9208e9e0131e50b0418087208f1b3bd9890e2fd90e62c303442868560c4cac4911d4a7b6708c85132bbd2d)))
(br 164
(k 7 10 0x1342c471357c943f064269ec8c2ba98527b23cf5f25ad04a32a200c091d5ba03063205375b509432efdd1184ae46bf725c8b91124d284a960560ca508fb5fde88228365b9012940881867ccb97b08fbb97d232d)
(br 156
(k 5 8 0xbe1440c2c9903d440f2fd68281194a3aec022522fd470f17d6a624a1ec0431252d)
(br 172
(k 6 9 0x51280f051e6463dc8ef41f1e760c27646012764667f49f8097f032473b230517c96b4a53d8395f251067bee906ca237b012d)
(br 176
(k 6 9 0x5fb919404b92307a11191621219a32e4678c80db10309064b103233b3f0fc00a8858afd10622321d8b1011103b9492e42e4ec5f20295b734a462e42c5cd29187611510147)
(k 7 10 0x832763c66e8c0df7ca5b3961c3f2060ca4808f9414fc870043f2068e11ee468a397211c0536d416d1c0544649902c4a01510f04b32094a69a2988f1652badcdaaf8ea1f8480ab92303c1f848f32387e48ee5a4051240547b9013baf))))))))))
(br 139
(br 95
(k 7 12 0x9e9f95703c4f3767016ae02eaf922b8580e0b0378507d81737059bfdfc05e481d5c843c2107e1e06470361fb052420bc2bf8db9105d3b0aae6e9e1202e6c3fc735d9206d3c65acb5e38195c0ec28fc02f0a3fa903c6c341fe4ff1d5c240b8981e04d4aba4404c5d2437bfb59a909d842908484bae0300cd28d9aa38078d40403091b3bb9)
(br 103
(k 5 7 0x2701c8d1c0f090cb77078481f84bbc0b081b090da120e4c8496d09a391)
(br 98
(br 79
(k 7 12 0x641901b615177090ae32777901b5cc08de528c855adce86d3f1c6f34836326af254875460df37de4da951c6c2db79a474e790a4ff05e058674241641b3ff8fe41b8f1913c4e8be46d841846c5f20646e95bc1c27bf964031bfbc6c1d03ab232da548759c35b0831c0b0b78b2d23c4cd9b314f9d213b)
(k 7 12 0x13c4f7f0da6404ece4276036ae134d5b45767c90366e76245b41d67215fa3037923118f0a31dacd4ec85144fc347718ee5f5324a52e4403c284b919d02b222f91f25203e45bc59b0a8979085f9497a14299101497e48343d3a1790838bf429da445428938bc2991a36d09))
(br 96
(k 7 12 0x1462a41b4e8bfc8d7c6d518468e0868c1b1291af988f2a328c3c3a8431e12ee3c8234d755f28cb90f0d6008c84bb82329a942307cba80959215f6107e058740b256d092e402009fa981bb9116eabe46621a1bc240b27e121f465f570427e5481d19066a5b4067a5723fd1456484242c8c819a9036cf19e93f184d202564663c19b9233b)
(br 93
(br 107
(br 88
(k 6 9 0x22a45d840b0ba982ea212e742795b986c25f880f2b039c393364b22478548b9d80ba7839ac85841b03352da2503c5d44bc09e1e4a2e1b0c2760331eb32f51a93f)
(k 7 12 0xd60d9f87ed8e3ff1440e0b7f1847639585458e1ac5491031f80b09855ac2f3f0fdb1c7fe0d6072f6104c061a00dacec070589645fc849107f227f0fdb1d4c3a81675310d2a43f8105edf93a86b08ee7300d2c311f92c8869a91241e7f193b6d))
(k 7 10 0x1cc13cad465c8daa55c643f02d5c15cd41bba060b8c2da3685e44a93fa30f096da0798430ba83e4844086922dd23254840dc8bad281d6d056c51bb915c5d3d7c0156de9191d066a43f18b221f85ea55c1227f9c5b9031b3b))
(k 5 8 0xbb680e7723662575f2315c3998825db5709e2e76460d47e2a575337))))))
(br 84
(br 154
(br 107
(k 6 8 0x897a174fca98118d88833e890af8281ada96a02a67a2a86d2f570a256088784f97a8ab868aed101e7fd0af0fb2f51211537a0b80d0887d4b694621575309)
(br 98
(k 5 8 0x4434b4b55f1468c79e30df62d51918090268c3c6b8274499635f21)
(k 7 13 0x4c8a2126b88de68ca9046f2092902423790d47137ceb101e1a8e0ae13720ad46be462ba99725c83e45f518586d6ee58b953d1172522e5f4aeede42d510d3fc8420463a1a6210a04b12f8b48e1ac20510d29d1d8ab9bec119682d0357caea42d02d0d2b3105a56e5551dcf9315c5f0d004cd878397c5f39b9122049bef4447168d8bf6aa3533d)))
(br 164
(br 103
(k 5 8 0x28c8c02a60bd2dd711d18152347790ee021d3523277510742ea90f09)
(br 95
(k 6 9 0x240bafab8be1a038b5d75f01dc889518a9370b75e5c4db55f06c2f723393c168da7e464846d7d444deae43767970153)
(k 7 11 0x54d89188806fa91952be03661510d39c454cdc0ca8874572158c5c5132d1e1f52244a3a96d1521e0642fa96d12a2fa957510d1223581f25ea242123920d80a88850f00546a54cdc240b435dc3a03afa310d2b833aa8ee78c89b550510d2abb86e1c40aa81e515c868ccb81e5eaa85f23290f2da7d2f58434a357a993)))
(br 149
(br 150
(k 6 9 0x2918f402806d1449edc83803471e86e1d9cf7e460a220dd1c37da5e4cb92e7d437044b4df67aa60eef401dcb745fa2e54c0757d106f7a244dd5d44193b8050d3b2309)
(k 7 10 0xfa1557e80a00cf6d6f438c3d9c33a980a611da88e3670f191445f05f93d53b5bd77144672bf65c3393ec11d445ffd22a0441246e3492bd7a1f52154053b2338ca2028be7ff0ecbecf2e2f809233b15590ee37530f57ed41184a4805c70653f7a1eb8c3d53670f1d))
(k 7 10 0x2d4b5755f0147a2fec54b695cec243cd513a040ec9af85b3b13d34248c2d9d811d4874159c02d183aa92fecc6121e4203c99bd2a55c2406cb8af53262f4cebe7aa65a8f4aa2d4145c1ec485913c7fa933b231bb9))))
(br 79
(br 154
(br 107
(k 6 8 0xe94606d454c5708afa383197854060c72d08ce40a8d189108d0a9858a68893ca10aea59cc9515765)
(br 117
(k 5 6 0x44c605236fa8e518247b3985d5d94292b89eaff0c5ec329686c47a97d93)
(k 7 12 0x2a8864732e479e302dd82e7331471860fcb5d546528ae444111904717b90618a848e68e522388a78ca14b345414ac8d82b86730131831262a510510d1502dc81514ee417317262a47293128c1d0c75c55540051cbd46230613cc4610089fae13cc49f22a2792c0acbf77214e0d3f5c49853dd83312580be8961d050377233b0853834f7b652d)))
(br 149
(br 98
(k 7 11 0x5c8558337d81208c197e411972a423cec5fe3a2a47a0c0c63ced6c9a1dc24e54491c45443b0775e8e2397f366372361d8b45c8b9e735c79d838a219ead027622145dcb907502a27612068311d42842cf8e87e41544d7ee80d0e9d80df3f28893ee0e740c8d8e79d06c270edac3b4193e677c4c4831ed225a96024ec740d247043b0ed442427117765)
(br 133
(k 7 11 0x20c55540acc4546e8cbe8189db2807c98c1bdb983dab8ab2676047eebdabb2a4cb40a93ec15d880663bb073a0551c2855ced940c86815313b0551e4c065ef6ed888d086ed8888191c31033ceaa0f65262473b15831b)
(br 147
(k 6 9 0x83238aa562385706360dc917b65106923d95d481965d710623f1be8dc6ef45b20cc45301a623b83f71ec2cdecc427e4cffd4c6541adb38374716677261833eb357658f9d)
(br 77
(k 7 11 0x65a94497d1d0630607cf18a63a81fe0cbba3a04a06772c3292474039dd583f720d0a91074839d184bfbaf641d88dc312f8296b13fc3bf517f445457419b907633ece07b095fc917d9c003dd778e94989523b8eaac193a18e75ec2a2cc18d609653b8f)
(br 70
(k 7 9 0x49818899bb284d7d36c762a1223a056207434762a1ccc49f600e749350b2924409a8aeec1922074546e061061f99748aa8312b7303a77531e125023fb076ca4981d03839d7d04d731300c019893ee0c614737d5)
(br 63
(k 6 8 0x17d3c5f1b88a685737194ec4e9b992576549afb3876164bc67f836aeca6ea2009615119445dc9d03e4ce3288af9262a55c0d17aee6e2609653b8f)
(k 7 12 0x418626e549cd7c8323c24ec11cec1b160520613154560d260a9c73a8e6fb0fc86318c27024e99775f4830999ecaf62751c3989b29b8ab8b31812062b7e2f83441a483720ec5f474657711106ee4e832ca3a770a04d94770991)))))))
(br 133
(k 7 12 0xaa62adce83d989db99ee4d014c45c1db2807cbaa94f6e64182b5ba504eae0514e0dee74b415fef066215ebfd0fed0fdab14a2fb8f3b0c40ad2bbc18abfdf4ed3c2d4903923d79d8c85583062478b4b88f3b19935f1b)
(k 7 11 0xca093b13c318de0a1276b614aaabe4f1d1e4174f00fc9cc741a620eaac1fb8420169506f20745c832d5f0362e2d11c362dbd15242386a42674ee3c1d11f521d6d00d62614eea43a0a09f24912baf966765ace54952da15e33520a20d3c8379174d))))
(br 74
(br 154
(k 7 12 0x51162ca022fa0bdd15ec4f409e1c274b1705009871cb98da049aec6275717a30f0f459056a60f736518cd7a3e32d15c0f0d0121e420340486d185ae3879af7336ae7a04da58786ae55c10ab21e2e420abe03cf45a0a2564b5715c7a723600f8731f10e10f099b7337)
(br 103
(k 3 3 0x241c632d)
(br 98
(k 5 7 0x7bb8ef822589607ae5ee7408a8ae46c0c1393be2624b57)
(k 7 12 0xa20183677721b44b0d0f00fcb6cf9dc571b5117bca3c67415776d533704cda5083f22d46f930e1baa81e16dcbd8a2168eee46c038343c2d1ddcb9ab84b1c9b40e6e078223617fc8927c8e674b41119cb40eeea6ca065c95701c5b8e1e248440d88818b13906822065a124031b12675eceee40d8881c03ce9b8b91b28674b432403e511bd77533d))))
(br 97
(br 81
(br 35
(k 6 9 0x14201c289c7303c14548514c563f603c151d3b014151d0952df45701454c45f600c2b132f04c0aca128df60515290052ffce8545f120189c4d2e51f20fb49)
(br 204
(k 6 10 0x5402de80a9b3f91940ae884eca62015952c151b8062656520d8052ffce8551c0ff8be240a83ec8f3749)
(k 7 11 0xa0a9242c02944570c7d149547409a6e8e094df62bca6d0f4171c0e8ee1d17e8da0551075943f26487ac32047f20e07f292da2387637d8525ff7705af19239ab8bf4aa3265c7703872b08e5e0e8a929bfc4b8bd7f6038fec0736d880e929522537da5f941fc83fe0d6d07f20e2a0bc540fd8ee3f96505ef)))
(br 88
(k 7 12 0x61c281b8f29f384a30cdfa0d156b93a0c9cf9c43969cc364b3603c646507b980b3be2624d86c0163c3fa029eecd953a9662aa4250f00bce3673cea387305b5203e947b3173cb054679c0b1ee7404838ae191ecf02f257caccf2e40c039d01f1f520f627cdcc785ff0f7349)
(k 7 12 0x3f74ca0644ddc134b01e968e14cdf63344ca7e209fc5ce4f90261519d70368e618a92805689ca0537d8a92e61b9899868b02a5ff0fd81949884e472984a3979c548cb69bed2e0e81a8e0a2a6189c4d54a1239ce28a3813e43dcc0a122a00e2b8632938989217febc9d0ddf9865ca4c2819d839e6c93428e133d)))
(k 7 12 0x12328881102775df20480ef43d329b60b1d84ab8573d0f4bf0511076aeca2b8af4a3344fbbe72db4ec271c3c0308eae06efc0c141db6892ae12014ed954436cc4471105498030f15d1c47249d84824838e68f92125ec0a7615c1cb547393db900bfe1fbc911470f50b2886c98ee19c4cdc116229f91b0cee76a9d473d530117701828061247e3)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch361 : ClosedState 0 238 (0x200140c000400000000000000000000000, 0x8fa010400000000000000000000000000) :=
(br 137
(br 149
(br 139
(k 5 6 0xc8ea3aae84519353d02eb63b8c9188f233a82e772f09)
(br 147
(k 6 12 0x17a4f89ff72da288b7a5eabf51c190a80d8f4cfd19f71ed6d14433f02aea1ee1aea222f48aea466c9ea3f4814ed833e4f7dcdfa229227d1eaa015e24787bd77)
(br 171
(br 75
(k 6 10 0xffb0322a05770b93fc6e87ec3f0d8105f201f7637605ec7746c91762465e0543f603d1762130d0ff88e3f11c6c07d88ec6044405ec6ecb1dd0543fe05ec4be0cd905405870143f6ee1765)
(k 7 11 0x55ac1b2e807dc7975ac446ec7858abfc5bef6b5d231221fb09f1c47fa0451c723cba1fb110048447f6cbdd8f288329f02f622dcd87e5748cbc06d45e45f837eaca055dc153f27fae85d08ed68ff238305e2e120149fe3bee9ba511dd74ff207f563aa01f6ba0ca880a83ec6d63ba0ff110d))
(br 179
(k 7 11 0x711fd83fd971e221a8460c47fbd59a05da5742dcd93c31cdb4c791803ecbe0c5897dd81fd349bf42c43c44ca178272f11c900fb0fec07fb3fcbe0e3c9d04e0ff110d3623a5143fb06e2088b111810d6eeca0fef45b690459a4fceb8ba91d588a1b032861b10c37d27e2ae0c7511472ec830c65e12d22e0e33ebdcb065cd7119770d)
(br 75
(k 7 10 0x5b02eb6bdbb17437e888d41166c0846832f17aee17658f1a45d05d966cb3116fdd5c443879b37a18abfb08f761b7a1ee743da41104e22832f1dc1783ee0c5883ec4410c5fa099bf41f66a7a03622eecb1e408ea810fd8aa9dc906477099d67c440d63b28491262d1fe1ee4996eb06e20ff)
(k 6 9 0x1ccbd3a43fe15078c8114efb83fb3e5f93e11fec77e1fd03d9d2f49f38b96d205e7e120b8648602bb88819393dbb04e121973e1b2f1100a8288bbb2835e59772443353d8f))))))
(br 93
(br 139
(k 5 8 0x1b04c0da4e2a1833c644d2514628d80666c5714268aee0b67f92fd8163aadf78fe632f17)
(br 91
(k 6 9 0x1a86a595db0922ba1848429910ff9220daec18fbd1486d2c206ae9781f6fcbdc4488687e49036975)
(br 67
(k 7 12 0x114bd767885f96e2d90840302ec73eea04dd40fb0c87ebe1f84d243fe6c9c47b1b0ea268a5ed20aaa25ebb32dc5b2184bd76863b80327e8065e2289a482631979fb48ffc1b6c85def4310f2c172323c179fae80a0843ff4adb1de2f2aa2d2b23096407e4bc2ed20581707d87fef27eb4a293637f8ea227a99a1f9ffdd4bdc4098bcfcbd0d25f1e923498a1e5b17437d)
(k 7 11 0x21803433f255241b21846d22e278aaa230a1822a883ec1b2290b389f762788a0933f4f97bbf7110c1301a49dc07d806427ed21746fd174c23ff036c24dae91b48ef4513cd2671b0fc21035882f06871e7a8cd0fcffe42eae2fa0d8aa862886c867e0db7406ec7cdb2a2921a65463d50d32aafd17592f))))
(br 86
(k 7 14 0x13dea4807e6f53ed28e1edcc09da5cfa47314a3fb13ffa419ad25f2d28e2f869210bc6927f834d504e511fa5217b388a4a28b555114443eb8d590422a0b385ab286833562fa0b4ab45ea88b408819cd17bc2d22ab4512f5c41945bf37c8065a43546bddcad12434bf7f398b82e003b5578e7de6a82114943)
(br 79
(br 191
(k 7 9 0x1769036c24f036c223fd75a4bc10974637569412f4d2308d8ba9e0fef44587e5a479ad86cf3bd2f51590ea47975646c9e05d8cbad35a06d7a1f9106d3762290d5441a3fc23fdd4113183f31fd67e86adeb4ab7c45ddb2f2d)
(br 184
(k 6 9 0x6908636cbd7f607e45f2d282023af87e5a46c2f4f7d01f94380fc8ffbe65e2387e5f7aa20ba78323ebb87d67471b59)
(k 7 11 0x388bad23157ad2450329f31bab8be9b2339c77576032d2364f17c81b01f9757127e85df6ac7133875631027d1b0fcb4a08bdbb2a9682d8b813f56c64cf8a3612afeb60d8ca2d682d9d1d30ff2c644345d28a8ff63391c40fca7c6cfcbb3a53fe790373a1f91144fd99f477b)))
(br 72
(k 6 10 0x1122c834fe84bae9dc4614bc166fc8369510fd0c34551a53c3f43ab2f42d730b674319ca2bd86ff05e74aa06aad9433d586a1e5c5f479d90d11a5)
(k 7 13 0x919d0300c1b628e776589e88a486a1507bb2228e279560e37efa1a221c418c1f6d23ff086b6ac14ecb243197e5a463ad0d3d1c4717d154d41146ed4452d670b6191b16c471945ad12449b7c892194fc892190fc98da50467836073a0633df72da28c7d25883607e672064beb1cf1cb7a063f8d9f87e00dce6a82832ac455583f2ce228e115a40d9eda8bd9d2d497b75))))))
(br 132
(br 149
(br 158
(k 6 10 0x3143dbf02b3a391028ffabf414cff88ae5c3f21382eeebe82d6b2e628a44f230e138c53927e98b2e09f3d2e5f93dd7f2321f8560f90fc1f68fe88e17e4ac27bd870567427e9ee0fbc505)
(br 151
(k 7 9 0x2fd8bf22e96483b71fe4ea0ba83cb6b20edc1ff3e1c8a22ed442415ee9160cbc0fcb140fc8aaf4573a1c8c5bd2283fc07ec0db61f86ba85645b511bf00706090122a5fb1440d090560cbc558341fe75472943edee283cc5593a87d17c81ac703b51119)
(br 95
(k 6 11 0x214ad7a3c6f61c3dcae1c722991029360504289a76d4ac1c97ed140efc8308b440317e9946cc108826b139044a422e5823768ee602fdc54d348bdc505fabd0722fd4d870311c4d11f719)
(br 81
(k 7 11 0x2d4640cfb9760ffab2c42ef24ffa8fdb064370417e0a560b8f036d6dc47a74acb422cb9cc45bf13b7e2ce28d80b13628cbe84d05b998a364bb148f7a13862979bfc0cc597192bc91018c10b9785075c7973f05a05a6ba89702a8ea92297b5292b87)
(k 6 8 0x4994650bc908cc10184ba85e828648e0c2f054ea2f48cbd7f61d48dff2ba2e8755d2317baa4edf82347d8de485b85b998a3613b16f45ba9a5c5ba9e793a13292b8791)))))
(br 143
(br 135
(k 5 8 0x2d21c877f0f03c647089d114d3fdf93a274457fa21d34ff4a5604724f3296755)
(k 7 10 0x25dfc55834f41ffe0af841351559c442ac38417f56858c832276fcd26755022335e4e5d85c5d25c455419e1d562c530aaa6165110ebf3d5deb0e27dbb0e45c57edf4694102c11a51697cd4f4a51963ff70df99cd2aaea9a09ff8543de914bd22c88bd911140efc5287e4bd8755154af0b154959701c3855bf0be43d214443d5f03711913))
(br 152
(k 7 13 0x22fa09b1efa0e3c2112b7bc6f9090fa1a34a0ab6941ffdf535d42c052ec646714b660b69550240588d29a426a895b894a49848be0684ba823a52114aea090a44c45f7041b3f81469a52fc02efcdf21202c447569a5711fc7f2d0138a2f05fbc55f9d2bd0d13737d6505a562f865a55a159a40bf40b47dd6baa68323446ff3917ee30a4f8df2bf2973133d)
(k 7 11 0x737e315fcac1ca5dfd6dc43291811c10b7efeb3d4d048d8ca065919dbf00a2ed2608fe9d3d4d00d7dc10177e015df217cbe9ee1b882dd96943d4d9d1b1862283047ef987bc34ad2488789fde883239b972b2d55))))
(br 117
(br 143
(br 95
(k 6 9 0x8a491cab05806f2238885379eb4d044e20fc650c4c3c958129488a1e18fe15e8834d2fba28921e61c14c3e1852277686169a44d0b09ad25292c3ec81abca685a697b9d75)
(k 7 10 0x2a86af24e5587e8626458aa4e4890c4c3f23bc8863ad26443f0d755303455c3ec138109c26c32f2905eea361de7d0ffa689a1fb186f21a59979a888113dc58299d1c8551ffd2976554d750aa8786045f43f4313c1))
(br 113
(k 7 10 0x6095928117d710d8c10989cfc0c89b0cad0c15a8856e20d4ea8e3609b0e520bf69a43e1958691930c14fd0d540ad35a40ad0d35442b5d694f64ca6928e10a4adf4f315b08561c857221488c383a9cf0b0856869a5bb214a5c391911c52e61c5cc11b8d6d2808ba8aa6a265efd24e8e39875d163397b05415057866c7f25c973d89959483d350149d1c2d394d45)
(br 95
(k 7 10 0x8e1b07e1902e6d3483058520b868601a5aa5750524a1a5d44feb431d576cd2d4dd91cc489680d3896babd8435b0729e83eb18a14ec8adcc692d0450dd534244df2034a65dfc320cbd90c1aa491c353901a0b2b29731345)
(k 7 10 0x30d3306530a66a086a6fa1ff01ff350fd815831254fad340241fed26c9541127e88a26fa1a488544ea38d93600b0e565217ec970966c5fe348c9fa18fa2f10f140ad4644220a42433a8a6a1ddec811dda8851bb2d0268eaa0e65652862684d2306e681b4a210121329117d45c1))))
(br 97
(br 140
(br 167
(k 6 10 0x432317446c463388232fda182616ea028227ff05b28116eb0ac6014a55eacf4c304d863ff02c43b1590cf13f5a98ab3d2be48a514974f72c55234d09c3d2fd8220a25264eb4f7f7d95)
(br 152
(k 6 9 0x1edf87afbde156fe9416c1fe867d01014e61d2fb4a4ad20221ab755d28b1230880b8897c5098268fd01b5b239b07f115b09c282625c4fc247530e61b17e918861b11e94d)
(k 7 12 0xe12509774fe18a4a9a7a3484c08e49a535942993bc825272742fddab06c27dd1101035792304aaa31495f65435156544608c944289e558df7ac95069e55538b28712379084f4110f70c9f712c80882ad895f40434714a962f36e04594573daba5)))
(br 164
(k 7 10 0xc31c414e1a183236aa018862a056ec2443329e48cbb389f43890eed34031e454b5d76429bc8067a3e8b6f616d0c033d4d75029bb650a5e48c0b0924daa471ece64b9cdd497d52913450540d149182a45ab30c9abb23d0e5a453fc8aa3d8161c8a0c92402c394a1ea82a1c516ac064550c8e6c056ed0c34a2b88710bf6868a9a295a44db32d7501)
(br 108
(k 6 10 0x4a8114d3d011bb9522ca6113dd916e4e033ba47621aaac115c48cae114dd1907f88d897806237506a2223c9a0fb2b9e24563ab3d01)
(k 7 12 0x550e22a0eae243154d10c8f64019bbe9d10c64d2d931510c498ab292ef2468a10d54bf16efe73691350d14a45513219399283d2d39b4a28163dd901baf871647bbb0c832378a0e73e55e7d8855cf279d0338a2dec8230d55962322d1b0aa1b059d314051fe56c138c89a2cbe414d28466a178881aab2acbd5cab2af3c4529710d4b1ab3de90147))))
(br 92
(br 81
(br 150
(k 6 9 0x156b20ff5a8fa8a0bf43c17b6ca235018b00347dda88fb007dc1f51f6029a8a16cac7ba2b387bafecdfa43ed8096ba84510e7d752d0123)
(br 69
(k 6 10 0x27300107d80fbc1a50043437c98432035f5cd347b0cdaa28c330d1f76a010f07a8ac304cf26c809b27a6fd04cd98bc12d)
(br 60
(k 6 8 0x9f398265b171545ae380ce89f172d49f019d0f02be9d90053e2b046750345bdce96873a50e6163a9e8e6fffe90e6268fd45)
(k 7 12 0x3a894fa036ec0411d8c7ec00dd9b25a1f92ac3e805e4348b954fc8466cdb8eace2c6ac0ff80ff96ba8680fb82fb45b948b3a8588a13f6eac32d3d115e4358bce42f052dd9e83ec476356118bc342681afb762d750100fb11d8879036b03225f73d9b206ea5ff9f))))
(br 85
(k 6 10 0x3ce79381293e7a2c0948fb27cf0164f17a2aa04ed44592bc8278b55004f753f26af2fa1a588d117005cc9d5c39e55d40b73e55ac3989817dee845dd138b353d)
(k 7 11 0x6b1c8136b410f13906b5e083639dd802678a49d148c390528a4e0d806521b6e1180ffd28ea5b8205aea821691aa8822304c452dc10368aaa520a36ec1b508c23257902c8b1b550fe6ee08dd4523797d0d073011691ab832cb6c8f3868b03213f5fd144c0ff9b20fb01ca684c1f63ff52a2839412d753d35)))
(br 82
(br 152
(br 76
(k 7 9 0x1d47f62204ef2ea4f86c0421130d01179750a4bf0d13610422660882ba0088bab8801b4d1fd8883ec0435ae8844c2b694845f949ecdff4fd82f416088fd648ba2907db5847ed6908fec630d753d)
(k 7 11 0x15f2863d4b92fc21d3aa3e8f56cbf65f86dfc1b0ea7a0fb0866f9bb0449e435f87a36fff016f4abe5ec3896a7dfc488d51fa2d5fe16fc4c07d81307dea8364f21ad8ea3889bfcb9594811130910927c3622025e08a6c23f44ca4c24da1ba8229b9549))
(k 7 11 0x6181361decb4a4ac149581ee1ca4acb40405762751105fa7a020f011c39580968d80f4269a15e1df8782ecffcd3586326298a1957e97a57e85fac5491b70e1ea690e1a4bf687d52d314134397e411175c45d87ec46cfd2325602864f82a1e537cd6c1c534f6ea232b0f45670bcc1ecd937638a09e543890fa6c45f61d53fe26d8cb87121f4f29f870d28033e2fd3919d9))
(br 147
(br 72
(k 6 9 0x438c9fa183da4ce90c04002bf98715fbc243f99faa8865d8f6f3c3b24b8222309948461138a5cc6724945)
(br 149
(k 6 10 0x724bb2bd10eaa194308c19d95e90c02fdcf9efdcb6fa8a73d20bb371e0d956940ca1ea816cffef2b22dc6e949d7b872b)
(k 7 12 0x2fda69582b3d09aafd099fa19765d9286527e8439592bad2831ba9e8228b797b0f4ad4586bd6f29bb23c8f4248c672eaf63c87a79eb1e47aea9a0bd948c8512efe0465ce6088f2114fdf492f0a5652492b4e44d14156976c0fef0c26223ad3426c379093b12955fe528fff2c1114c228ff064563ff7d04953a56975b5)))
(k 7 12 0x2052248918c6bb2ae882eca91cb8fe05071bf13732912e2aa9844269fb0b6861108c231ff01f61310c44a42e9e48ca639974453f7d2087dea64b8884e1432855a579239b1704c1cef54e4422710236ac29211844118459fae297072b7f5540d99656339))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch411 : ClosedState 0 238 (0x200140c000000000000000000000000000, 0x8fa010400400000000000000000000000) :=
(br 99
(br 143
(br 82
(br 113
(k 6 11 0xfc81ef610bea7b132b1f40f111e8c81c938cec986005def6746115afce28a1cb22858b1b0135f4d267c93d850698b3dd90bd8713911f)
(br 81
(k 6 12 0x268a21a09fe0b1861e1fd89feafd03eaf94587e62472a986fb0d1331c771aa986714cc51f63b8787ec7ac4868087fc0d0347f62d01a021e5e168860fc380107d91226ee1e0c919ab71a53d)
(k 7 11 0x1f510510d950871783b605a4ff05eee5693fcc4c92b49fe865245b047713fca21fb20c88a22897869a805c4a7fc27f944344582713ea22a4c89127ac8e081fc39ad9c0f0b3d531121a44e081e0a47e1bca38834e4bc1c8fb5c77c33d21)))
(br 85
(k 7 13 0x89810883105a5ff877b911303fe9303c7a4887fd263f62214973f1f032917701fc0ac83181dba5288b2188fec59a50b1f690eb7707ba23e7e2247c5eb297b128577137b0d1220ff9f8867b10e5c450c47dae3450bb60f91140c4dfa4f9777b911301a610b61c06b2843034b9e309b6d245eb6327225229310c1a91130eb09b4c8e080d0b3d5f)
(br 73
(k 6 8 0x60a4c0d139fbb8271875d8c34a973ceed73f5f0915f22449abe5d6721ac62f85e950d3f1f)
(br 76
(k 6 10 0x7a30a88e3b61b722263245e4fd117927a8e6a0358c3b8689b2848e39f86dc88647c8a266301293f4d4f40c8949fa1a8ef2364f41f3b9f81b07d81b2527e80df4b65ec1b258b4711)
(k 7 11 0x2f86a8f821390e95254958130f2435e427113f17c18868db0b0c5e57d0c10e2ec35e1861ef43c4365cfe56abd1691873104455188587ecf87191f05262568342fef5562e1c711e4342232ee2606818e1c0edaacdb1fa441311c7eade40286916c3471141)))))
(br 149
(br 97
(br 77
(k 7 9 0x6a99ba892fec81232ac356457f87d555fd84ebead9181e9d0dc300c07b182b43039b14a567d01a5357ff7cb8430881a4829dd3651c15b650c220623b197c7807f95ffba013361e07ce8eb03497d00c22092f71)
(k 6 8 0x4ea39180c2b1318cef0fe47dc307f2228e0c45cef18878da5627022c5ca2238897b1430098f47ea2c440c429fe4348d63f5422c787707f8fe5ba1e068f6811159132f))
(br 82
(br 113
(k 6 9 0x5ac40a118472217869889dc1712c4c12ae441a6260b880d57c81f60dc59ee38565693fc2b3e8693b226a04e16967d5dc3c44ad80fb47e8461a42c58d9127d6c88e77059d11)
(k 7 10 0x244d4a64ff1c435293d53723b663801fee33fd510d0910fd8376ca26a00a450f0fd817e969961e3f91b20f9165443444bc23fd4c970ee5b3a1cb75123614872ee890ac190dbb97fc3c44f443c890c0d0b24486639ea78e23888ca4233d48f495391db0855fdeeb641bfdc71cd90d1107))
(br 85
(k 7 11 0x3fc7a7e09dcfe9891f8225a1a13f3c0feb6081a0b84ff13cf049f1125144fad949c07fc7a1e9d0343485822f764423b6f626caee0fd0c7a1b72f1e24d3cb40fc1a625527f82d872aed8be57fe1cc4d26630be42b51fe160f51fe47a7f53db62ff4fc82d9103d52c7a3fc2c6524a7821472ca264991db7b07)
(k 7 12 0xb898263f2d092263f1f00a1fcd958913f01afa2f130f4ebb9823504d82f227b6c1d1c492380d6efb61a26c16513c716eb0f6c1c0f71c1a1e9d04e245dc344cc6caf24288f07d8380e91029b11f973f364250f09f907da2c6d3a8e22720dfa8b11023cec58d76f041c54422ee2d06b2813771140d1b0ab37ebd816751de4dd619860d50cf5916727f80b62f0734c1c3db0723))))
(br 113
(br 128
(k 6 8 0xf8f4e704071148cca261290cee1c969f842228b41c16cb83e42be83630212d9ed69c4452c8d9972b2d1a42b7280d2b972d1b03)
(br 152
(k 6 9 0xa65cca31ab45a1c45d5a460c6b44e9434b881b5b2d1c6b5ec11c6ccad256e28d98f0b1f0e277cc285bb205aff2e5621b14435b0f0468e15818d82739654d)
(br 161
(k 6 8 0x182833b8360da6c58e6086bd4432886bd0c9c38b9841292f82b978343130839b2b10203833b90e181755126aa4223c8460b49cb2803471b10c109ed68197d8f0f1f)
(k 7 11 0x7b0f32be8ad3a08b9d47231b0ac34af9fa18f611defbc67348fec1ccb84d39654e83d30f7b14435e8864f0e1efa3e08d7cee07121231de1e3ebe03c1e0d8c630464b626181e3e30c0d2325b109c1b4e91c0bea381fcd9183cbe7705170c6038302123255f00c56f55349d7b272d194bd9d1fd9))))
(br 101
(k 7 12 0x218262e04dae8605a95c40a2871fd6290268614fbc60b8955ab4a2ed24e8a1c84c0a697249e46094e75c1352826a2110d14429d2e78a49cb43d02e4e4ec48698953005e486b49cb18913906d0b690d10c21a9e784953eb27130a61c8b41cf42258ce42a859886c98f88b0a24e124611c9851114b54c13e494445db391377)
(br 95
(br 73
(k 5 7 0x14a0b630d3b861e0c98722247e4d8c1c0fa2872770f8523945d703)
(k 7 13 0x66805e4a39a8d777986ef47fa7822dd69f1e3ec311586d7cd0f367568fb0c2f241c017b2923e08a3e920e06e2d1c4416832865619c1c0fe592fa22363243f2e05a6c5e120b4bc3f94cb88a2808eb824ac0fa7ceec8183e3648a4b858fb5e4c0580707ca7e46c926b8d9c5047bc07caf42c7e5cfc2602ff9c8da5d149dd90353))
(br 161
(br 77
(br 135
(k 5 7 0xee56e2431dc24928f8252709486e61e2e02ec6771023efe420bb5421270f55)
(br 175
(k 7 10 0x9079f4898b0861c94819924fe868dd09839b04517130d75c8b155fc360f1f9707c131707f65243e8aaeb138243c6c81872c716ff93acfa0f0634507fc5a992a0f17fafa086af95feeb81f9b8b0a4ee4e9fd21)
(k 7 11 0xf10826a60795e0f212441b43531ff8af07848391721eb87a986bce41e1ca254c7d0407a19b206ebd8413531f0d03c8fb1ec360f07f9827d1f53fb9a37582b6c2e2375ea1e229b61f2e0a68a5f93d42f9117bd04ef0f21ad)))
(k 7 10 0xd44781888223912e22063f9007b6098481b03110d0522a868982547052272e49118320c2203fd1f0d3f2240c8464818db5f0be4ff23c2273c7d676d4e5c113240c03531b1aeee1f00cee478f8ee30dfc7d7ff4a1547c5577db21c1))
(br 83
(k 6 8 0x48b7e4d5444d8732e460aa5b2ea7b61117c71452106c228394803cd8d871079da527472222294a3e0da3d7c1ff88129afd2b482703a28c3a57771217d)
(k 7 11 0x1861e11b0c0ff7bd4cb42f71091312a969bae34a2ab3ed8865910cb2c21b302c2431eca57d552d0362fd7185ed4ae30609d861e219ae3645610add7f561986fa6197b8908861b08247c19894a8a777104e136bb0b0cb41b22826c3170f11))))))))
(br 134
(br 97
(br 59
(k 7 11 0x11912220881c232b01c2d8082cea3803795262c9b271a47645c093e00b4869189dbb25cbfe222d84400ad88f85c925e2cf6ad8c2b09de13b088f6242dcea38198a6887b3b01404df601932c6efb5b0994717f87b3b0ead202931605d2d31175f654f2189a4040118da4ba353b0d15)
(br 79
(k 7 11 0x11e6ec016943224ec03c7b887611ab077761c625df605fe2a498b4103543408092e1a50c55e411654d01527f8ff42221916e23247fa43bb07124220208b29160a9963c239953a02b6765a21818e693fcb4177d08a717d1268ff2d070622ff3740e31bace80823be81aa38bfc93cd2d150e2fa3496ce9d9e4284fb4aa611650d)
(br 69
(k 6 10 0x10d70b45288043556018a62a1e8683e0552406ac3d41690872a0aa0404068abc801a13d4d09a5080e6cac37e94c790d1504301690a6f23d4d9d2d)
(br 64
(br 67
(k 6 9 0x9312e920901c4684006749f651712a9a0927ca17d752b2ac7545e5875ab690754ffa27544fd7d496302fb4eb186989e10449bed8dd4ac754915)
(k 7 10 0x1d4121513b122b0302e8612684f54c754a88ff3268444170f5254c019e83da1110fd8018556dd52a1250c24d09ea9f5a69a24797a2480ad80cf4010067cba23560b7c29d8914c1ead82a89537514f5cac19faa7aa615044115363492d))
(k 7 10 0x45341ed0942112d2ac114dafc902bd6410829224a6d78097a4574415c52fdc58e1070a8229a11615eb070896815010562c49c9ab8f125561a49d63431ea683def10e74b54c1149899492f6751c20c4a2d8c32c98c67b9da10d)))))
(br 95
(br 82
(k 6 10 0x26c8b9d291c85e83e52e39b51a40fc4f08d2349c85f6929f39d16d3a6bcb95c29ae05bae1f7f970ad75971cda9f8713903e723a85baf2efe25f5c1256b51c4110113cd23e099d2f)
(br 76
(k 7 11 0x137e968882f4925cfc7cd700876751047ef25a4b827ea4a09227e10b18f8680256b5c028a248928b7b2751224a280b5cb422dd864c256a78ca64a48cb0e9d2d1f0703e5a450f69a4f9d02c115cc5a9b16135145aea13e9e9a05b4817ebe968fa481601a2f9192d1ed3645b9c1f63e8d435a6d57c6321ce77b1a4962c639d47)
(k 7 10 0x5b4589d14c88385aa74d62d1c4711dd4794d03ae69695ad75c23e086a0e91174fc7c34d70480e2258c34ece11261ac63e42034b4891aaea92be25d7c97899312400cb9d434038365c7c0b4973d220b61ed4278b47e5d7cfc02547e9fe61d3b623f4753)))
(br 96
(br 137
(k 6 13 0x429cb1b287e014fc84241c8f96a6a4b9fa0841072b4891bf55ab24225c4dbbf858d6c9b014e79a8a05b9bd757f0803d20b7842de9cd15fd2b2322a09eb60a2d91c72c73a6523)
(k 7 10 0x845aaf80e791f2513aea1904b3e191f013343923bf994568a32936150073434b1d2ba865d700ae819d714c05e4b4450fd7c8e22f988e2082507235f2b3048e60af8b26b9683c084eba82c1c072e82c1f02aba5b77823e85652c97903ed36a1ac214846723c84508caf5c1cb4094771))
(br 98
(br 82
(k 6 9 0x22c4501f37a188c86f90c6fc9f207e6f90d45f4f282b432283fad3250c220d19c533e74594e99fa218568a529c22a777e108fff15195b)
(k 7 11 0x11e4e4b86827975fc1055828e183363056ca49c01cfc24ec2d406b4bad296baf821f84af908f2471e57c1512e6a03c894eb80715094105b4b8b9382e98e08b67e18a245b3f0705d158c66f0417ae8d497153f0d2d0344e3ae948208a2da563319b448b6568384b8c8a869f9d806838a8015283e7876d216c542d9d354723))
(br 101
(k 6 9 0x114a4ec2a122248696d080d219ce13c898968aa984f348078f971f26c92760b81c172753000a7f6ae844e264bc1c2d08a5e9fa10077d1f990d3963)
(br 105
(k 6 10 0x1760a808913f4e87e2a7625d162a6b9ae2c8fdd80a8fdf75c3ef21f845d7153b0d224159116aea7e02a7716ad230341)
(k 7 13 0x35077b1edd42506a0f163e820380e7e0bb756907b757d99e71a868454c111c46d94dd8380e710b48b7511e5a5e2202460688c0d088869ea60348c820e01a111711c9fea60f805c35f49aa6be47751041c2c388451c04151f81a22d69087e15413b09)))))))
(br 84
(br 98
(br 79
(k 7 11 0x1868227386988085e348bc06cd8d988ba380d431f45d089881a112b034b686020bb765e8ac04375cb40d1e479c90a376790d2b5684d0de4ab41e42232555924d2e567ab9c22361a02ee0a9e236c93d403becb81b011a22f91bed0c54342d8b8d286013e66cc56d64087bd6d0c474f0f22fd191bad3b)
(k 7 12 0x15bae56808d713978885b4986893d7072d16d36b50d9d81e08daaf8bb67e82c3957e1e02078ff2078236bca320bca536c52b77395764384ae3dda256c87b5f52ec0f015a97a187f449e80086bab5c447f28848d818ee06eb89cba25c5dae288a2d2ef820cf5a0e1a43417ad3b0921))
(br 95
(br 82
(k 7 12 0x2c01218872d21eb95803f65ff448c8080286316b4023e25c43c52dcaeb878160335a4d01b112a760b7f1d6f517d89b2e00d89af2b12363c844010d90c1c88ebb8832431046c111f0b0088c86c860fb010645615a9aa54105faf236568050dd47d20eb81e064bea6d2ad1f87b5)
(br 85
(k 7 11 0x12d8020de2f38448d80d88e768869ce8e0dad6c4b51a28e367f92500580fa8d9240143da8b51f01a0f9279246deccb062f2f3a4dd807eb04e892e78588f9dc06c3da81203427140684c387fa9264401fb5c9c71763e03620f802f21a004b40fad0797)
(br 76
(k 6 10 0x1e0e5f07cc70fd8557707c3425b1b52489b7f00fd7a237221a4340ec60d8c62041dfc7c0ee5f819bd71740d351f69154320656af25d0d03817bbb10197)
(k 7 11 0x1aa447c5d30c021b2ef5de4931f18b22633b0d0008b9fe41fe49522639b0f34522361fe5241c172575c1ad5834ab06cd8783ed7b507d257c1743cac91ad12eb6638d4c7790887af81bcf1d4951c3f8bd693b3535c218995baf02246d5d5e40f86c57e2057ae5a1f815d0d41))))
(br 96
(br 66
(k 7 10 0x9b2d0ac1c2b5f00232032025a0e01c8cec6c06da882765a9821aaa00fc5193bad0461a0340583affd64d70e068c808f879591557c0d2c8aabefe2a9e464389ae76335a5a96aaa0bf7aee201e6caa28bc8a76a1a560d846aa076360bf22ff5559870233155190177)
(k 7 9 0xf7010d2d1b15a010d095c5ad3b1f104b54725442188a81a0b38dab6bb82d2b2d47c010a6029b0f1c48434a094ed5df3c0701a028e02317fcd9596abfae6b862611f37d80e5aaf82ec349f255b51fcf25))
(k 7 13 0x11e781101030890d5308806023b1f0e211251704b2a2f89c63950385843030381f075d97808034a95a163e03c1ad23fb46b46cbd0c8d419690da19d84877c10bc910cbb80c040d03c367bcf05e1b2206ec40cec064ec7f0cdad685a0fdd812e566892beab75cb5e40f87836326b87da486761a089ad75b503415d))))
(br 79
(br 149
(br 98
(br 164
(k 6 10 0x41d58be49a2d0b455775920cb14705b0e224446ddf6b6418892f4711c2ba38be7043bdda0d37249b12608bbac91e5b8625eec434d00c8eb2f249a5cc62a1a063150d310b55c7771ad)
(br 132
(k 6 9 0xd190c555642764811bd04f7af618aac5812930d6501f97b4791eab3a076d247aaac847af1900c4583fc07121df68be747111b)
(k 7 11 0x64f676360c8062cea9da18ba30574340a9950c571b01aaf3a7631c182d2505aca8a2d8b61f99d39d7e251b9b310c6118309d690dad9d8b82a0aa2fd868ab1e1bed6c3f20c56cab5f3a02d07cf3b7f4589d863e22bc9fa067dc1f3ce18928be4738966ce715a51b47)))
(br 101
(br 80
(k 6 10 0x70a6fa27f8a6ea2e938535d0d2d04fb39026432d15c12fa62760f2d61a056e6190d930480d5553770860d5383)
(br 152
(k 6 8 0x2d8480d7d53a10e41886928723326398c175be83b6b1cca4b41c0e7dc394d0b4c5cc2b190d13)
(k 7 13 0x41d095c491e4133b0ae137fc94cb448ab93a0cc406c98f50d137727c760d8f83fd22455c7915cec532d0d02fd39070960cc42d0ae5a0e834910601ff4a790d1377dd107420b524531d8a65a62af62fa14d07421681d06068f8870ad643429038f2148e59fa0fe85a621bbaee261233a4e05f6ba1a1cc4ef896989d8e709fc4c4b1491f577b)))
(br 97
(br 179
(k 7 11 0x7f25309224c7893865347ff58a60aee86829ee9688e13b9206127251ca6ac150d750f6a623ca65bba6194fac1a8a86c08367584a1a590866a362a01cebc80bac88e3621845240937ead84757ce8454749c91d475b1a1804b3fc1fe75d1408462c0483fcea5d0d2f)
(k 7 10 0x1363197ac93445818220327cd888e3884524110441a0ff16cb45b18c343b83fe2d64bdec710c61a4338cd8bc77969346c2d16cc6867149450b2e6588952e2a8c686efb5b095024353204972f15418c0eebad34432a81393ed14c4b5571605a62f63b1483163ef11fe34ed9788e12a742559312241fb2bbb0d15))
(k 7 12 0x1dd81c558a60fd968881c33e4b55aab811020e0fab68f2d112f4703b5715a773b152f136061df6c5705740708e97013f63f20fba819b1b01a2393edd47501c9f7021d4346307dd9d7d1cce20ed1f64f0c8da28ba75035dc22f6f04ea8e25ca41c190b37eaf733b1593))))
(br 139
(k 6 9 0x2e52a288b260e28a0af20c8e2191425ed3b63aceb27f8a8182a0a978488a4b878a549fa1f9191b931fc34a18eecd452110c7f66a28a8b261168597767097435bef007e715471b053b)
(br 159
(br 137
(br 171
(k 7 11 0x17fa05f24ffab03fb832f0ef210fd8f611c6ebeac09b28f6ba5e294f71e510f65eba6fd5b083af5120e3c27fa55745d41026ba5e328cb035716329c8ca15c12cbba10227f89b2d58128301f25feb2a8803fbddf513fd955c4a81f6ca2f095d0d)
(k 7 11 0x457f0af19931b07e74136507fd17bbc6c2ec58e67410fbc6c4337e8439d166865f1b8b1cafec1b06cdfa26d0c4f2e8167423d290cbe37160bd74e45f28211e8afe13e3c132b978866580fb098f10d743556ca3d88f1f4f21ce847af05293f6ad1c3f22bfc395d01f31e9e2b80d0c4bc489fabe36fa028b648bf8a86c2df78baf73a1421a4293ab8f50d13652d))
(br 113
(k 6 9 0x8f4a2e0a08b4a3ad4eec9d941f4794c050bd1cc62e0a829975f0d8c44704ca6bc637791e5b4d9b5583)
(k 7 11 0x418bc1fd868b954436b8b60a7de5b157f15aa96883530bc2b2d5d0ba1aeafa24c2ac9d2ba88422954b5748b0b48b265db314428aa9164c2d0f8fe2b455dbbc1057bb1f0572706ae968310d3b88113831705b262ec7c572d272942eab92e263e10d44ba5a1a4594c2706aa2aac409299391e53831279609aff45d85fdc09028fed740b47f6aa7da50d4565)))
(br 154
(br 152
(k 7 11 0x16924ca125371449329c88e32c98ca32e2a98ca72bfb03e60f7b08921ce0d9534068e7349249b280c736ec549224c34725365ef2d0a4564932c09cd6500e42491265acb1624994e5c4bf61c54415431540bffdd4a7dbb2d5b)
(k 6 11 0xcaf632be8f8651f0b7a40560d0c3e029cdb324eec5466acc8366b88a4bf6ca5a620ca1a532d2bd7061ddac845b0eed655ff2a0cb4a32ddc1828494701c71790932a79c5837d17))
(k 7 11 0x2a0aac9d80682ba16807ff5806524582aba4530d161527dcadd89713056eb8763790371663052b22606574362a77063bd76793b15820c583441af3b8904e8a1086cec5c14131580d1329248ba1d8681a2620e3c145f60521a2601ab276aef21cca42d034ed743b1b1565)))))
(br 74
(br 149
(br 95
(k 7 11 0x9224bd83d082d07098325f7ac1d8ce4f113c5c7605f6e731988c62e2e9e4b41cbd814ec345689d631f1ecb724053b07570c4561d445dc2d0b5dc43158cb0b61c45dc3c3de791230deca61c3bda84d777bbf9d04408948725ff17e8b56b08c48dfa8148fecee2264822ee125e02bc91fd9deac0aeef24adc7099b03)
(br 98
(k 5 6 0x148ec1508bbb0415968ed5c06e6cc44e87914ac45159ca9d7b0292f111b7703)
(k 7 12 0x62b8694c2b47b13034501b568187eced2424038983583899c81a1702e1a7636c3427174347f04091240ef252775f416a4a25ec160eae059f40fb4a3bc396f580e169dc9f0724b11d65a07c9d60fbd73a6fd1ff6ec9c5915a24ee05944275dbb05cee0f90d691648a22434b49d448e47c1106ff27c9384e2aa1777b5365)))
(br 139
(k 7 13 0x18abf4304c068a3140c6cec03c342e0261ff03b50f21a228362a067682ba01c76121d5e4448d9362e7609b7f97294483a082805c1717e8fabd88633fc8c2692f04ddc0b30809d50097f450d93f4bad27604cac5d451d96868121b076090f15cd83975971624537f8291ca2b390838423b8efea099484810cff30e72e2cdd585e08a725ff216b033d)
(br 144
(br 98
(k 5 7 0x24ecc7c461b5d5c4e2e4b917d22080e1ca401a68afd5c389)
(br 95
(k 6 10 0x19ea60ba14926787e24344c1f0aa3e2ec2426761a1fe53a0e649ac0d09137961939fea9b89355f5702edd9d72516758dfe13365f8571e158c43ca405e3fb11b58903)
(k 7 10 0x7450b0d3161aaece536b4868375a4bc696d0d7d22c1b0d0c5635eb2762d40c06904ec257407d4d8c148388969270f13123f61c10b4f583f321a2616826124340d59093b0aa319b0870bf3891f5765)))
(k 7 11 0xe607d3fcc38fb8a122e03472e2125949d1402eb831b50e41cbabd935140becac73ae1a272d10e9b31194164373c5ff3fcb145c5d390721a1a45c72cac63e14cb5248938a4d927455c630ea8a92727a1836a622b9590ec517055f))))
(br 69
(br 139
(br 95
(k 6 10 0x285040e6ef26a60847d5ec4390322603c92262fdd116aee218268a77961ca84159689bf86839e5e4d42820940a6bfa8786d5c1c9b0387742129cd5c45a4a98e71b094250bb53947)
(k 7 9 0x498018f9d8ea1861e160f261ae77561d8180f0b06cec1c1504950541c570100e150504313191144387136ef43c503493b0908b26048090d310255c04431de1ed40d8132b9787848c200ed5a42f0f413b5d))
(br 149
(br 147
(k 7 12 0xd539308937e9b44406e5e08281a4d91e843b0703f94717f6d10ecf3961a721ec34cb44a3a99e8431504c2adb02a4a2fd04a2b96034566c0f4e8159dcbf1312741f93bc7b9de716d960b6622bb64a8e0a19d7b1ec9f7ce4382af70a5e87e5dc7b05f98f1a51eb3cb52ad811053c4eef70e0e6222a32cc514439dfe1e0d05ef2b83)
(br 163
(k 7 11 0x4833262251cf45d66851191b03dcb779d03d790ef3abb960147aefa20655486a33fd07af20f59f2ba015df44095147d8680d2e844f43c3bf389c1507fdd67bb2c35bf20655cd7433fe826110345604ab0655401f69d5b0302bbaa686ea2ba841a4e83d8dd0a4ee80557ab3d83)
(br 179
(br 68
(k 5 8 0x5b67ce18ea3d698319601855a60cbc57298791fcb0cc30150e3e0eac3dc1)
(k 7 12 0xf43c473b95707860583e3c2749307860583e3c1e80792498f43506ee41a4afef740ac180f1720d255ca6419784987ab0a42e0560ddc340ac1ad4878f17e88349024720981e2b06eebfbd111c5ec120d0207978fe4025065e7617e43832f0f8f04c40c18a817c1b3fc5d0be0cc4833d77f8ee348787ac3175a67479b5dd0dcb))
(k 7 10 0x4cf45a9e82f83db13b06a28e27c3c0f8f5a886d22e2e8d2159263e0c19218689d8f60d24430572f8320cf5263c3db507fd581586b480e2886c788f0334b6a8e0ff01913d2b48551ebbc7815f6d9d1f76abfbc1))))
(br 98
(k 7 9 0x20c062a6bab81eebab8540a9d98f88c12735c4e09d6fc55c5c22df95eaa1d9145b0f17006b657749590ed104a5a87c387a079dade59894805c180d3457aa8645a1e85c03b50fc389)
(k 7 11 0x16a0600d1420b49d8416d8382a0305e0d7d8f3b490935c5a0a81a411bacff06c783813d14488a0aeea6ca8589a158579e0d92ab87315064e65626f20175e3ff02c1efa2b84c131f69169dc18066273d4cdd0d032730f8322420c4e273ccb2504c0f1773573d))))
(br 64
(br 139
(k 7 11 0x22655f42b5700c53935d0921a0bca81705071c4ae021d45eba06c1c2e0a0aa49d8480fabd89565d048e424d9ec63e228c64fd3b2124c42a1530d24ca1530ac366b8243d5c1c1ac8653e60f917847f114a4193cc6e1ddc6ea244c61cb8268afe3b84f7f455b2b033d)
(br 98
(k 6 11 0x2fc0055eac00c1b1c48364b93abbaa2281fe4bc3fc8a9481ad86bad8187e4320b40f90d05783d50a40d6c010f872b18d825717)
(br 97
(br 90
(k 7 12 0x274ee242d878b80292395120bdd2afc41724ca84ae48bfcc160932acf97a91fe1682d7fa4a84bef5c388a177aa1e2f3202a0200f895876054ac06245580a4816df7ac5e8f909c9fbe11769)
(k 7 10 0x4ba4594824929cc3d16120065d4c15e78cf1ab0e7f9172509d2b010bb9ab815c3cb85d4b958c82e1165cadcc4c890b70e56450a51206ec3f9de8647d24ecb10a90e564482c9d0ad6ec45b15490103))
(k 7 10 0x15c1bb008067602a06023ac030d7d00636b276921225d4c15c38644c009dbccf349158d71f255702e4e05d3fa138783b7d1f41ffd6298844fdf58174fe83f3da41f990d63650ab67168942b0bb9842c6ae177d2322e8ac438781e5b2bc99b01f7e2d61caca42eb589a1b1189033d))))
(k 7 10 0x1d8c14490031b6110c3601a2b48860a8d8c9d8480a95cec240786ad40a86821898543ca10ab4ed9da0ae8061e2af421a6d4f50f390377e1156d2e5606f2034e5742bd88c61a0d88b7e2d84cac894303213d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch502 : ClosedState 0 238 (0x800140c000000000000000000000000000, 0x28fa010400000000000000000000000000) :=
(br 97
(br 94
(br 140
(k 7 12 0xb1eb8d16c9dbf0624f900fdd0b5b2592ca8cf95036c42dcc83c0f3ef5c690808e561f2a27731309f010ee65d48513ca80ff9e852993e8d6555c16c1f2026e8783bd12bccc6d58e50ff80d5b84809dbacf94d0b359506bca3bc286a5580949e88876090b6765282475589abcb0867d8baa340a67cc429a5790123)
(br 98
(k 7 11 0x55013abf69554030230e4e9602054e747012b03d715509d15754680bb82308cb802061cb7e065206b567a1d81c28290a4d5e4034d5e4ea022a3a03fc0030fd699270026a9917da5808ead880d0a1a8a8e8279558876221512c3d2b03294310b562352a4e4611086714b2d818027915d9)
(br 147
(k 7 11 0x37454030df6018748e29dd153504ddd113d1cc00e7ee8023966c8fb2060dd7de3012311da20d14813f1808be01f21fc9880bcee8aba803374572c19f29a163b0430b33cac4c0615790efdcd46f0f95)
(br 154
(k 6 10 0x21c4927cb7954054a47ade0cf7929230881a2a023a1e47ade05854578d01731e43c91854347a11d9)
(k 7 13 0x2b204c35e435953ac5fab8d1b2a2234845700636ac3a9491f884600b989d73b108e2c00ceb640d1c27b78ab8d012b12eaa3c8442a097aa7b2903010347b6f01e8bec0f54d50fc8b2320c8ea06f6023ad9e59f073132705627d90ad0c0c95110271308869bc772a87a11d94d6b0c496318642918c0696498743e50b)))))
(br 99
(br 86
(k 5 8 0x7f40f9351026b1a0a50a120e07083fd0e6ff430f103120e9539e03290861d03852b97)
(br 82
(k 7 11 0x16dd005f46e0e0080380f5c380e4480fd70e092020e6a9ff432c435086c5126e43afc9d2b0057e1ed523a561bb7615841bb76140b02dbc0b7d09f66e56e20dc04093ba130e16860e520532e00ce8380e2385f62397fe7c4701e24d403d48079d01293711)
(k 7 11 0x2a83dbc21369b32e160e23c0ff58486063425398730701e6c3c1b405cc7197fc0137ed4ce80624fb0c58604048c0d62c8b890610b256d810684a45d49483a4a380683c4827206241c3c0ac1fac03b36560f272e4aaac091c40f554f03c460d01079d08d85448b9040ecd89c8189072163)))
(br 89
(br 144
(br 141
(k 5 8 0x943a2ace813e28192c3b1d1346f21170f15cb11509b6b16c3fa4dc50349)
(k 7 11 0x5d64561592c109baac5c3c13ff2e06006158d2426af91e9d288081fd1b64fba01d7fadb37f9b78e1e1357c9d2882b378f0118ebfd6d8bec797138783ffac01677c4039b00d24058ad2a3bf100e07360a80e06930e339021e02c3d3407b78138587a6f5826034100b07a7fc0cdc1fe03c2c0f1845b4780bef585701858ed04970a8d6066e8f935))
(br 88
(k 7 11 0x284945f00ce81bd9c7f26bc0aea52450928689392a4e485549068b593a486e421a8a929bf63c01124bb0fb434a5752248b9520b9582e05019d5b01fd108f93c0fe86f02020b82ee6560ffcd12871d04008bfcf66fd10b565589c2ff4acd8732749c9250f)
(br 95
(k 7 10 0x7582e58e48255f0789713ff252ab62a494766e8400ce833d0a486fd00c6aa1679d1d09ba1250fe500ace0b878d607d586ecf93fe84f13d1fab60f2ac4a3ad842fd2b1d1ff835a109343d603d8c0fa1ab4d85)
(k 7 10 0x173fe4f20b9e49a0f6f23c6f0f289586e6f26ec8eb6f124dc046d1045410c9821eb2718c549407b78dc0417f91e3df893ec490bfcf75e2749f60c676bc0449b69272e548a9592631939522a4ba2aa1ddfc92102591d1523c2ac78ea481fd408780820879a807a3feac3fa11fa1d590aa3e1d496b1240ef78ff4359b83a829ff21673b))))
(br 79
(br 149
(br 80
(k 7 11 0x3f65aab1e4343ac159fe55ba80becda05350d00aaa613cf5c08279851ffd60efa0144ff015bf2f2758380acf3ee6fdeb816f0c6250d5b40687f5d60af216ba86a7192814eb6d0c6b65b02205bc1a06bad1fee307dd)
(k 7 10 0x8f620e834aa710501c02acbccb805148d6dd7dab1680d0501562c20a40f741c31be8dec20c58c5964b8cbfe37eeec080a27ca40c3e9bf8c1a8ef33a1683fd1d606520e1d6fa0c49f6616f478149))
(k 6 8 0x5f02a520e6f00d7d47108aad715790760e5f0ec0ffeb0fa062081c54a4791d9aa18be073792e211c455e4227240c49c49fc84169bc9eb671153bd9))
(br 134
(br 69
(k 6 9 0x1421101803890454203cd21023120325ab601a028e4a2ff38c790386e68a80aa6bc8e66aad9aa734d0b10d2a79512b0da0e1e83b17c9ed52003167a4a8f421549)
(k 7 11 0x712a1b420e22b771131cb82293318ee9b3f8ae8484096641c25e940d99076326c6215e314b2504bc22ba94712d8e8524793452e12716a62c3c99a02e211e31500c31e6908e30300e072e24d8c84ac4f81eeaadb96858d24088fe55624c58564308f1892110d1585))
(br 69
(br 149
(br 136
(k 6 10 0x2940ac08780f90aeab5600bbacb2583e435f45500f937ed282903819882a3d025c60e1ede224448e0443fa21848a8863583f622066e03cac0f1bcfbc66f91e5c73e2167c62044342ab60f92d)
(br 108
(k 5 8 0xa55b1280f90780a8fe43f741fb6f38ce317c9c6fb56508368e848a807430337)
(k 7 11 0xb1b89837290308e0156d5c1c39abd0837432b81cd83702fbc4c37030dc8ea100b077302ab86e07361e01b36472508e0e055b0aa1fd03fc0736be8b68f900cafef7512fa6fd1d01a510dc75b437c0886f20e9b829c600f753654c48e9c6b60e56157c6038dc34942b0341d6f340e81f26eb79de03e774b60475b75bc1c1d370f15)))
(k 7 12 0xe82077ab124e938882b12d0e1f9e1e80e9209dba161e4a1dd480f3b23c870f0b730843fd2749c155c20c486e0df122473217565cac4b9130e321be1cdd0b730f130522603cec05d7897af13b1d3fe1137890ec4fb0161e03ca5bc77aa0e060dc4c03891cde413e502676719a2dd0d796d074523ac0daa27890504a052900da2494d8bf49707f271e894a6f2c03890715))
(k 7 11 0x78167fd0de1385afbe81a020780fc93fe82709c2d7df42da49ee0fe95809361df61e0d2749392ae159240f3e1c4b8192e1f904dcc154e84efc1ac040c0ab6251525600cdf2b64fb00be61712494175b026e6cf4b8140f032b872902c020056d253a059bc5b3b0f99)))))))
(br 117
(br 94
(br 134
(k 7 12 0x7d1fa3c0460b396918861ad827a5a8207ff010b4304a67c059c8c669e9760b734ca092816e0bc83866d8f6a4a148d4b4f433dd9371a11ade8664844b4f5042d234d02379311e4348d0464af208d2c0646b4c702b2500584878f82004ff8e17b059c4425094b25b012351)
(br 144
(br 141
(k 3 4 0x851a608559b8d41)
(br 186
(k 7 9 0x9c551892c972b394826a007ca962bcf9b25ce547ec9b976b10423e53cc23e52ffa5cd4209a90a11f2b5e7a48b5250055fcb3f982fd08fd9101f2bcd2cb502c4f96a8a98811c908c03112d2096203052b29)
(k 7 12 0x8f012342c85305cb3600cb5265c4e04b0f9cf73856e6488b60a0c45fb2b732d4941fe521281292e1f39ee70adcca47312cd81589ff67abef540c25aa99e07ee5d6c146f2a92862208bf656e68f900a2a046d605151cc32ae5616c14e62529016e625490ae0a72928162512e0fb37c8e517db58c9f82b72b7f415b98949f2064afa4058bf456b7360ff35)))
(br 148
(k 7 10 0x182c2710356746a09e83d16afc3d25c7b508cde3d845c44985a7fd2c8c81ea093e5bd9cec190fefc4a014fc1361f9418d0427e0b2e31814559d5428ab71c3d28ab59c1f8682a12019599f0fe88b89820be582e59f2c4942c85ee362153f2301)
(br 136
(k 6 9 0x14451388872f67e59f20aa95a8d1d647823c8c17d67288fae20676b237d18e232f1c43567967c11568c167232d01)
(br 138
(k 7 11 0x4a5285a0b7b12f080580bd80b02fa7942fd2531026d697047d21313eca4417b8ae289051f2166a011e7e8f492906942885823cf0119ae7898110fdb065ca4b4851bb6211e7948118512644ff24b0e561c4ec1eb8b783ec3b383dc70f288234771019f)
(k 6 10 0x56ad4d5011c4de28da89f2cb881301a5cfc5fa19d4754046471146d402b886251d519c0feb88c80958ceb5008ea029fcec3f3d7155))))))
(br 95
(br 91
(k 7 11 0x17362f00bc9088780bc94919c673542f24489ba5c44acfceb03ca47e1179ece811b8570f0b029aa184d4901fd1bd34d43c1a87a18d61ff8ae1e5606b2effd0032f6dcb83a0e9c9aa3fc1d0751fa4983b4392d6cf1a0169a5a2bd6dbc1359cb4de3059cbd6410d9d6cac03e166bee1684b391f0fc03e6a684724ace19c3e168d4d49d9)
(k 6 9 0x22c24809cc88727e2ad9db607e0222724e8b4113f030f07e4a05a1864da928b431ed7240f640ad3a03222c9240b2b3f7116a1290c57010bc902d570110c57010bdb0f0d))
(br 96
(k 7 13 0x2b8de1280884bc378ec8764365444a56d483ca9156d0bc76078388297b3ab5bc84fc15d44342b33b6487042505edf5a19f9c810719cbc2d3787cef6504a9108ad073ad9895510a5d6ec2d3b03eb8979d8f656289f4757b9d02d47f9d8e256a8ba8a80918466ca08822319c0eb39348c158ea0e8aa854ac9781d59230b2ce82760ad2c4a0964b9e3e9d578d)
(br 98
(br 91
(k 5 7 0x5c036a81e6a86027e9790b7d695a12c88566a04486ce5fb22466c0e87b691c21578d)
(k 7 12 0x15cdc443695c440225e067ee23f90ee358bca4251a46b691aaf5a6c96a6cbf87ec04844bdc4090d4916ca8e0b689b05e1c155b3fc86a96ae1a0dc443672ed7041d0dc9437430556f2521c687877592c4593f2521b882a8e983523c83ade4a7e3044fb4394a64c135431bca20892ec83f4315ead831ace0aed6ce02e527737378485e0bc88da86578dad21))
(br 107
(br 91
(br 89
(k 7 12 0x1d77fd984feb7985ac1d93f4592849fac242042d6c21285c782a9a92810aa8fa18784b8baa58400f5644308fa18d6aedf5a1a82f1bec1fecd9ad981787f40f99706f491bef541fd03c3b4907c9aa3fd821a8765e424d8975b37e850adcca3f491c91beb4551d6b67)
(k 7 12 0x10ab95219d65c4a51559c74c90885e424a7e43a6413291f8ce078f8969b0ac2fd19f7496521dc48183ff0f821d144b39f9aa180c7343cc2421c59ea4a51aad6ce4890b7d680847f345b674b16c3b2dfbab4cd5696d9dbc1848734ce1125d9))
(k 7 11 0x8d1fc9b235c72b40ff3c9f62150c07ad8729508e200b65467c0d24408869fb88c9911fa880217ad57006c880b88772a4fc043f24eca889212d9ca54277ad6d10c0a59c51592b05f424a7e2859f643bb583f96f074ec1fc8bc3e3412d48bfd123aacede1dc7fa16117ad2109))
(br 93
(br 168
(br 42
(k 5 7 0x17909528d2b1bc94510a27d2f60918085b3f0a21a9163d9)
(k 7 11 0x1345fe304030f9871f40187c9b2af937c98211809b26c9be55f227ddbf44580d226c91aefd57cc3e51f21c5bc8d6c982013655f246b658e1f24580c369181b222fb235b2c77e0ff364d9488bfcd957c9b212b655f6729045fec646b649f6b3b63f8941da9122624701df9160300317224580d23b601a2c01916b872149117db197fc00ea48c2891b64df20a24602d98729))
(k 7 11 0x144048c3a80d689163d915a422685701ad238d0df627ea44548a95d9fa649d45f60ac8c3d8961f39edfd1b248f3cbf4d957c9be400919222367e89111ed8bec910048cbfe10846af937c80b47f884210865fa6ca3fcdf210841152ba3fc5ffceb24882a06128f6251ec4ac30f9cf0ac2517fb9807208a95f9c9f6568070a608c164b3944048c03918729))
(k 6 9 0xb4c23bd90ecfc15e85ac57358d410031a5d8712f3e808018d77dad871018b0ea8d3e875292f01ad23)))))))
(br 113
(br 132
(k 7 13 0x158ca35b4420351aa2ad2b5b48d211bca21d0615156ac8ac7d30867913e985ecab3a02460a07f2e048058e062cdbc86b4f45688c169e81cd8a36a00a154163c048c1580d6946740f5beb4a50741d9ca2436e1583208819f81a00888c2553f050016748c05844edbaaa389a1440584b7118de3)
(br 137
(k 6 9 0x8740680474cc3d10c3a1bc37f4d88e9991b386612632b212a20f434460152632264156f6437cfb64068898e096709f211ac808e80a01173371)
(br 142
(k 6 11 0x24c3640c2fba01e4806da718635a0f6e01e4c4283db87a03fe078d93cd2100e550b855471681d9edc873a12927b20cb356d0598534255102d6761e3b7b5)
(br 147
(br 103
(k 6 8 0x527e03522066a0e652660a4c735330d0a4c2199a8040c441226a076e0d4a4010fcd434cc4e9486a1a8f821f822057a2979b3f0513b6e3f4707)
(k 7 10 0x3ecb7c777eb669467c81fdbe3d2e58862ddb4cd5abfecb08110f59c6c998aedf1c3d1ff43324cbedd8493057660acbc36dc1dc406ac21a661ea1ac2c7066166b6ea21882886898719b032b4e803353313a14e381816cb00f957010d3dad))
(k 7 12 0x19b8857522ac147471548330d1dcfa50fca9004b5a51d110ad5cd40acfea43e8447a3e96456e2023b3e1e866e2568aa47b8ab4e338ab66cad6b52066160238c540d7d05ad4945905b886d0966cac21c978ed40fa474a4a662e2d46b36808189ee73a620680d050a8ccb70cf0501339d23bb47)))))
(br 93
(br 137
(br 134
(k 6 9 0x3790442b6ce06602320b511ec5fb0683fbb8c998821506252052efb63e69f9082f31335b71)
(br 144
(k 6 10 0x1540faa8053305d7e3398c887c38aa0de4237a0b394403029cc3d1f22886e33b7855491ff87c39a81f37a3c0dcffaaace8217e42de3706e6a2f410f99)
(k 7 12 0xf03c7403a92595537908731e9087978da4fe383f1f5483fd11d2137062e602c0ae22e3880327c8e3d3ca3cc3f2175b1c44c7438aa8e2e608c42de08dac033f2f02bb63a81a08eb399803db634dc0f0bccdc43709f0ff8bc156f337110b3e4f85cbc074fcdb3e176f05cdc3f1c1f5c4cc0bab93e0bccd646ee21e1a0cf528e24d64de2a1c5bc1d59332301)))
(br 157
(br 149
(k 7 11 0x1a0e16054bc55375116e6e220bf8c431fcc680d0704b0ea10a18dc706cf9b84f9be381fbad03747f8584435bfe02e6f8e06a3f90bad066161983fc1e85d69226e1aef9570340bedcc93707c96e37cd1115a0e1b8685b880e3b8e7aa3985d68376d0b78d03274de7c4b8e3791a5e2b45fa4b07e367)
(br 155
(br 89
(k 6 11 0xda5e05d5c7f206e4a1b8bab80c370feddb71c3702492938ce21bbff541c43cb1ff83d0397d688600d7fe37571fc9082e15038da0fe8aa810838ff426dfc1c3ff2201e1cc59943e3)
(k 7 14 0x38c074106f8e0d5041c20979c64107db021a09a9b8b16e815bf4287e3fb66e5e3904bc368fe4dde337522820e4ff671047a2b83f72a15a4ffe336c434d9a8728ff66e45041c2c5b81a541224ff08fb71cdcb7703a0a065e1e8cd2b5c47a1fb0fe4bfe12adc0bad7f0a40ff9ae89b9ca00a5e4a7e4307e77cb07bde07f85d688295b70721))
(br 140
(k 6 9 0x16e8e1cedc1c8d3716457374309e6e0348250909be681f870be86ec8712ddf21066c0d377f11a6eae1661c7c2c9413fbcdc8db30c507c92896597f0bad)
(k 7 10 0x14f4ad7738cb22186904257142eb41c62d68744a02e650cdcb707f65be68686a0fdb858427a1391c5e11db4436f1a03b664259094861a411dc1fd513db838678d274436e2d88f0e4a00587213507e4a4199433755))))
(br 149
(br 132
(k 6 8 0x17f88711922cf5a00c9b05bf27c1632e2561448c2a87f7b6bb671823fb304c11fded868829780a4783fc7fdbee086b89980567cce448d030ce46f62c55ada2b5848c237b066237155059d)
(k 7 10 0x38c28e8289f8ac673f9e069a85138f3e7d26146a433d4cd9595ae31538c2b5248f6c33918cfc60e4e869881a15d9c8eed1c21b39924eba4343274ddb680dbb572447a30864675093a5262da57ad0ce36c3a7c15a1317137))
(br 145
(k 7 12 0x1192846cf958872b47190164a3e5d8c2562bc68e36e1663ff61ad370926e3b8926e4fd03f2b02f96138b687165b16ccb317c85b71cd21372f0cc3b88c381a236121ddec82b4edd846b05242c7c3f0171a05db9527eda4687f3e2a4fc3fb729213755)
(br 153
(k 7 12 0xe8173100f17768e26634996f1320e160ff67353a5d9b2ad6f0b70701e7cf8e25599491f36403752dcce6c8c4cf4209fae33e420382eae13fc0e750304283eab7b642e4202e4fb21043aa087549f657422bccd689f4c8acfc5090927640b978574299ad4137)
(k 6 9 0x750946f185b756b427fcfd5a9d0d9751ff80343d549413702bb210e97b267a1c71bf55244e2de66ee0940dd92378f342aa1ce80bad10d545da183761ad6f18ca93fd9491f))))))
(br 89
(br 137
(br 145
(k 4 6 0x8c064c33078ffcbc6b0da023f937)
(k 7 13 0x159931980eb5ac814002b2d63a66549263e0deccc21baa811ace5b78e90b384f5b00c863a0e19b0fa7ec8b2871e548b547e48aab5391f2ccb501d65bc051b96bb607551d674116a37de5843b340ac9bc173701ccc60f263d2f2c44f56059bb38353d2ac150c84c7093072103f0e991b60fb1a85dab3801a481f97eb870bfbef2072c2b8583fd0e6a03ffbfb59943410f))
(br 145
(k 7 10 0xad5c874305ba1b695c043c2c81ff21b65378c0f6384b6a1a85db8f85ff8be42ff2dd02aa6388c446b198155d1ce302860e4828660587912ddb238f0400db61edc0445dc044af3e05feae4b8e488227208b68039121b737)
(br 149
(k 7 10 0x1b65a902b537eafec05ed5022b9e9b9ff42b9ffb66b50b777cb695e047f20ccc402bb8055747672300a46018661182bb98e6f2206b9b03670ee7203c73d0643da380d8e00a1fd07c90f1babd680239d613181471420e0e80c5be580696ef96d00c1d2b45fa56a583b387823ad2a80fb71177e3)
(br 141
(k 7 11 0x1e4a0a56f1f07f180f4137ad0fe269bc7c3c0bfc3a3da7c47e11f0f074e31f1051c0bfc3a826ecfa2aa1ef8c06154cddc551f0e4ad07b0839675537910941284e0a330f2107c6e0f83549471acdd9d040f24d523f5aae09c85c6106d4d502eb818de3e0747fe018759c350f3743)
(k 7 12 0x32f1c719f85c15cdeb4ac1e8f8dd241c0bacf1455ef0f0372103ed021e13b5a1f7559c7f61ccc4ffe2a8783a3fc47ab41c0bd9ad43fac032a51c3d007c88b3db4ae826e2a4947d049ef17faab384961d91f9f00e7a2a55dc68e00f5a4203e0420585b41d04de840f2b4392b734853a2a8783823814793)))))
(br 137
(br 81
(br 94
(k 7 11 0x82c70b404388082a0281ac475b2238025123ec87101170710fe808bfe5032acab67b11d47fcf8232f3df1c4328875841d2183ace1e339441e3381fee20252145858e59ad43c71d90b4c22ae396a1ece31c0fd91d98e2d602ee2ccb40219dee463a0cf665aa207fe1a410f35)
(k 6 9 0x5aec86a2cdc76504150fcb51043cd50c74abc230d190ee32e206b1242b7b20a4b89f030f03db2421a8ce71d9413d))
(k 7 11 0xe9c42f230152fdb4107a41730bc7a1ea08eb381a999183f027eb387c4cd4dd04f700652197b6826ace21ca457350f3d43112930bccc8c70a786e3e5986f8e99714119ce27bb20056cce2d805c42f39c7e2a178e22a002ceb62db8acecc982a210b60a1c47fac70cd235b15042463897acc9eca08b30f0421e86164922171d93d07))
(br 81
(br 99
(k 7 12 0x2dc70e4334708e02712a8becc107e426e5ff9f0370107d81f23f3afca900e5fa0187e5c109bdfcf8c1bb1b86f660f0dc061fd412da8df1ca40afd6cc63df8170f6a2596a3200a577e19711620b0e02ee16982163b80807c7f792368683c2c4a0324b877705b535)
(k 6 10 0x71837a91290c3b847036611cef5ec2579aec84603c3f6b52f01a5eb201adaef822b9b43f0d37010506a1a2f0786b02ce802bbd9470c7bbd92d0ce1633da8b52c8680d71c1017733))
(k 6 9 0x3880f9c7664c77087aa1e0a821c4fc3f0f00b031f24410d6b787a083f7147e311fe059c41e1a047f87f43c1ff982ce6a8621aa44f1ab7d68e219c5ec63949d94137))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch576 : ClosedState 0 238 (0x10140c000000000000000000000000000, 0xa8fa010400000000000000000000000000) :=
(br 139
(br 105
(br 98
(k 7 12 0x26d8e0e31c1e3421e3d184887cd92607150deee1841fb1ff8c2fe21b39b9f8e33fa32110a1e01c24543b8d2444b30a64be8db4a3378613f370d6169f8240434a346c8826e4c7e0e2a16d19d9180fc513edd216ac4f7192b02fb118c25e6e2d310d129311580f01ddff96039180f07d13f430a32fd9fe42d87978b45c0bc1c3c13c88fa1399b461e5e6e03c1c0ba32d4b57)
(br 96
(k 7 10 0xae0f63ed25a83c6457b13b1ec3203f97399b3d7715c0fab90846ab8792846ab878c8572f27e87a119dcb838005dd1f6d602af71607a64d26b73cbf080f929f88c079d812025eb23c43c0f7906af21f83858ae1f0103eb20f3b190d)
(br 88
(k 7 10 0x961f3cc6215a5bd8a34b0c48717ecac3f1f00ff74315a5e780ac24bd2c9fa3216afc0f43017d9889dfd2c70bd8c5e733e1cc47e44334bc37a34bc1c3c62a444fb3f072da00979887f9184bc5c7c431ad3c03e6c2a7f9ef04fdcd237140eda3084b42f784b4327e687979b87b3d2d25)
(br 86
(k 6 9 0x21910ec6dcf046772e5aa8c1ca2bf92e3f231a019af2ff8df6433b2d4910b024ee8d04a33d)
(br 84
(k 7 11 0x1d8e91a3b1e8f817fe88eeb15b074f30745ffa208441b5d1872d9c6b126d5edb8b9e322d80084a358468c6a18f73c32cfe1f46218f4dcff24a3f800c6b0882762054a17c9c9e8ccb8e90f79c6f871f01f7e8621cff36563682f091ff836cde28e43c3df48acb41ef380bd1871f2591)
(k 7 9 0x524a11c88da4b9d89b23918d244914f0c476d6820c3d336084826ece7a081616f2f488b15b1286f17c8ee02799109012761d9e644a30ec2406bc8c75bcd0f10e64bd04430032e763b8ee0279918d15))))))
(br 113
(k 7 12 0x154889103410990f430040d8c08a251668bb2820ee2031250f0f83ab80f2f02a6a3f530540f7717a08686d1900f190d31c07cd23d641e5e8277262440c0319a8f2d5902db3717f970868a1f3b90db88220908390fe1e8336ee0b65c42158081fac8c9d82e253d4b43c34010640ee5bb9f83f192c8a6562287faa1e820c96429cb9584b950f2d033d)
(br 93
(br 157
(k 7 10 0xde170de0b10e34ff148d010cf3f1903f13190b15c024b26096da0206886f53ff9841defe4502df8a0a6a87fca4b16c5b04eb72ff810feb70a2e05cfc4db68ae13e6db67ff0225df89b4b99c5371aa3f0b946ef1792ab89106828189142828192b259290a1317213d)
(k 7 12 0x45114fe2a00b053fa59381617fa1d185b370b66e0e1e87d649b118d505a28182583e694d5690958a4b27d9b95a781a838034505f919779b2b0e28a771501114339b4141c01c8c1404184d3ea34a18456977fe5870b4865c7641d228bfe8c21764c53f1907c09cd4845cd2196f02aee8afe208546da303a0a0267e3a332609e425f93d593b))
(br 137
(br 89
(k 6 9 0x1785c596281605e78c90e05a3c665c1c8382d8e4c15c6339d50718cae033f18cae31908b807593ded450ea87a09e83f031dc07fc82b23a0e0105fb5b1705)
(k 7 11 0xfcbff3583fa30eb8e83262d81fa1877674527fe68b62e0a0850f951b8b8ce0a15c6f6b35413d063d92f0b6278329fd8f30ac9183f0fccfd973649fa326cb1d18499087e26cb3263a68bb8a918db460a20882b22c93c3d460ce8b2285213d07))
(k 7 12 0x25a1e697803e7243e44a3932cc910b03a2a15d2c3cdc21a30510c433f10d0452b782e8f8c0550cdc186d6dc039d4364c01da9e80a9805312b8a64b8381fe38189b6707cf3d06e593da104e571e9883e0f54c1e6e86d201e7a0f260f8277705488050f0fab80fe303c150e647700c0f0507f8e44055701e0e01f43aa8f033d018d)))))
(br 143
(br 85
(br 157
(k 6 10 0x4acaf7692ea643d009a84a044967a032200813ff342eba01ef0ba86165e90e64fcab208435d371744c5d3ad3424577beac04631ddfc18b482c964a2e018dc414b3d8d)
(br 163
(k 7 10 0x2dd0ece5a172dc63430b08d271bc391a43612344a430b5d15c91b71661fd2c38d22d022fa258e47e6a4bee7abe0f877bb19469b72d2712211b70b4f40c328885a161a023b834e3912b86e5f4399)
(k 7 12 0x5d264fc3d8d17a4e030a33f01de803011f07c87ffc603d03e90fff1cda0fc3db75f02d94771680de8d25bb65940ea7e1a131edbaf8bdbb1a4915b9698808f8035f40d353d5f17a0d2d2ec7c0497dc2dcb49cb705a027a0621eec57891e9b86337018e85d37251745d12808189680fb82509f6313b96808ae09c8aec3816808882d31570b1f67)))
(br 103
(k 6 11 0x860f9dc0b030c36f4a0f018d000cb89cb4eea3468280fd89e151ac6ca01f23461844e778d01f23467e12f048a0fc4e22ee1f8439991a3055d)
(br 91
(k 6 9 0x78129ec087a1e6e1bcc81a8f9cb7bb207a1871d9110dc260e8d41e7b1a760788d6ccdbb9324d22d66074fcd44399671431a2199bde993f0f3701f2226832430f3fa35d)
(br 151
(k 6 9 0x1e84415d0c179fd18423b9f88828259103c0fc71d434fcf41280c34631f90dbaf8044355d7c390f61764058685f6321b765)
(br 157
(k 7 10 0x251750f344317008219eaf9941b9ec6fb8873205aae862ec88435d07a1fb4d174de352c07e220a3d5f003fc2c22026aca1a18dca97098ba25910960a6a8649974fc050985c4b3d8d21)
(k 7 12 0x6e3b3507c4b160f90ec1fcb9b87eee329747ebc5d0ca6e4a720dd94ba0287b1a763a1d41683fc5baff584442ff7d4ea3a83fc2d94b7094f43ecc83d6907e3f6fee43808960f5a56fef9a1a4fd6f4aea1a8350105110020ff16e0f9cd0b5f4d))))))
(br 137
(br 134
(br 151
(k 7 13 0x34f48c417ee6c623863c72fe8a165d20a1fc1a7e3141afeee0f907f2f27d84f2f37c820cbbff0c7de82dcd00a7efe1680561d262f9053dcb4bf60127fe60b737841f21a082ee7f32d641c0abbb2c78428dfa0e7a2cc98c6ca72320560c0a24c1c09410c4148c8324c83cb07019a30ae69fc49e5aca09781221ccd199793012a30301e5cf40cf983203e1053f5b)
(k 7 11 0x15e0093c1f20087f77451647e9f1e126b2de0199731c9c79189e8f0259c7b9c80f1e7f970cf8f371bc3959932124e8d05063e00529f324ddd14011dd14650fc144f938f23384fe33862e107ca18776713e19cd6f3dc7767594507fe9e820018cbba28049f1e00c0a2a7f6f835b))
(br 144
(br 157
(k 7 10 0x346bcc59b3f17f8aae25f5462a08c52d9f9ea0d5f60662afc83d53147c3960e347eafb0bf6fef283f2e1fe297ed8c0d86700acdf93e4bb1885d6c14310ba26591d04c1fc50af8be62e9e667591d3f19)
(k 7 12 0x8f650cb1e463dc345d9fa2dee1bb3d78be06d7cdca35d8f41031032944c19c2708ca34836e13f0b82c79180155e3cd42240cdc0a464b80cfd04208a9f40a0dc29c227b84c42f1e5180a14819182f0ab306b60c8360149f60bb611fe99c146c1305415763c8c1901617fc7d18060a828d85d23024fd65040198f942c81ad8896339512591913831d))
(br 149
(k 7 10 0x1e80fcbf73ece0fc247d64bb47bdc0fe812d2fa0b1093f1f590d0b27a1e9fb880a2f0afb1d1502eb63604d170e789dcb62c9b4741594168c82f90a8ee360a3e83ab22d656700e0559032fa59657123006fa0c577190f0646dbc5a074e2fa450d826ca2d893558a56474548c1717aacde2d83c931d598d83)
(br 159
(br 79
(k 6 11 0x17c70ac8e157aa88110c9824459164fb07c88595647c03ec612f1b5b8f06287e5dc6cb6194e44187195647d9c015eb1642408eb26be0bc3424e702614c972826da05c9fa0a1f96571)
(k 7 11 0x1b2d8723e3b9b40a028b878215f0215f1f8f03fb790afb38174f00bb77e1ac887a08120643fa1fc2fc204f849309ac8f86c24176281f1993029087805e6e057f3184868370dc3777d8786e1a1242e22acdacf1903ebf2e0be5ef62fc69e86a211ba1e31868482f3908547920d5f370091f8f13c1f190f5d413f))
(k 7 10 0x1f22803909051436720d9f926064bd94990f0bdef2d8c8d8e83913ec2dbbdfa2807bf9f816ee36026aff07326bf902642413f01fe1563e4efc647564025853e1e3f87c3ab20e98ed65f03a467f591b6f)))))
(br 141
(br 134
(k 7 10 0x1060e5147c9a13e3f0f22108658f2684232c79343522a60b5dc9706c200c51b49f8372fb4f092d6c3e863c88a38c1cf3463c90e68bb1272eeeb601976ef7a1760eee5d92737c28afe0842105c10498c0931c2879c11060b46632f6571)
(br 144
(br 157
(k 6 9 0x895dc508d9be317f8aba7e2ef540fe35044685f184d2d9ac1abec0c0bc68fc708f84685c7aef555f64b87f8a5fb630c58f5dea8977e25eec96175b05)
(k 7 11 0x17c145b16c051d17f8a825da7856c02d6c0c0a3a176b63a03ebae391554d0823e71cd23c058fa680638eec14fc55388aa3f227fda303e871307c4585630ae0a55cd4138bc2ad82b283f9700fc8f9fc898a1761f91d5b03314175b051b))
(k 7 13 0x7d0961e3d8fab8632b83722aa9a0be439a318be3797086f40b1c2ab2e3efe14c2aaee7abece302c380a1c6bb2e2fbe118238bcf19382acbc98157e8c01ac2ba6e71bc879221fc3c3e0ef90f4b0fabbe9c61394637816306ea607a078f858432a98be374112347c6ab1ad216c051d17f8058346b281f0b43f1f47db59069e5f1b01)))
(br 147
(k 7 12 0x2958361185fb3f9f959a5c402958043c0b2c99405818d81d0b6703c652302c05818d996dda4e9194c47e4a24cca4601efa5e0988d960c047c0cc18144d6a8d21d192b01706028797b9c65cf4059ac183fc3c9eb487883050644c251180fcf1281a0a6aaeca861e87a93192c9944111f3656652523c190623218a2bf90e572e10d0f06931508c047bc7b9a0b0d654dd9)
(k 7 10 0x532a18931b0e48a0e85b28f81159126633965d90f49a0f4fd640155c5c3e9e8f85705430d0f04a2e5b8bc3d0f328f82fc8190e320f32a1b888d1786c7db20b87959970ddb8268d05c138b8727c64390bb6495948c0aa341409564bc5744826ee1d651f08d0b030543a06eae3432d59bc150a59534d4150c5b0349acbb215c94656311b5611051783))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch610 : ClosedState 0 238 (0x100140c000000000000000000000000000, 0xa9fa010400000000000000000000000000) :=
(br 139
(br 137
(br 162
(br 178
(k 6 8 0xe2ba2fd14e27a57938e28d0a38a661165d0e2288af3d20a466287e360cf154ae218a07b233450911c40a080aafd890ff143f3d37)
(br 151
(k 6 10 0xba6fb17ccc1072cbb8e5f07a421f48c6c1e9420af9b81e020bccc2148df46c3342b4433db0f09)
(br 169
(k 6 7 0x9a29aa020f005a31d504841304d3ff1b6a08bd282038cc12378f0ef23934387e33e9051b)
(k 7 11 0x1840a30ae9de23e2c782fcabf5431c7402ba17e5472c5f8f5916baa0243f2c460e98a6f00878276ada7ff01f89b6a880266026668a3c85e6d131d0b38d6d3740aa8f78ba5e4602b21e89c37c70ba26db6a778c533090086e0558424038e3ca940fe95bf2591643cb7e6941f7de0c38a8f17c82a6fb2f0662f947231be9))))
(br 166
(k 7 11 0x629b3d32617c8c41a53324c6619d98209f9bf986e093ce4c13338b87046093306b37411e8ce5dfc0ffcce422318e825d0838e3397a140df6361f923938b7b1ad1a085bfcbf5055ac070d01ca424a5015c50993fccb1be4bc242f098681f96684ca4cc3fb1dec2607f97ea6b093d03)
(k 7 10 0x1bc6fbf3f816bf196b39d18fee52b8675bc670b7b1d0165dbf3541189df83589df8197ec971a7a411cddf828048dd04e90569043ce270426a6e3843f619afe6c242dfc0ffcce3be5fda43fe587bda280863dd246f60f0240147d8174048d1f6f63d8f7ee08e6eff8ac2d6314df202bd87b07c85c20f782b481217c86f1e170dd0e0ac2be008173d81fd016123591b)))
(br 95
(br 113
(k 6 9 0x1237d98a62e898243c535980612fe048034b048ffc097f9b0a63ff0e4531ff87836b516acdd403090fc16f8a985a06e901c70843629bded4b50b0640c818d808f6190f1f)
(k 7 11 0x37e5827ebf9cc7090b78585c0f0f94a0b65c7d4c17122720fce71fa46c9c80c7e3404210fd047d07048209987fe048b4914b7f9b0847cd405b883691028b86b03386941c8bee8c4137b507c20b5e58b52fd8c8328fd6f610640187ec423e01f64201f642e20c8f89865b7818487813a126f910a0fbb5037109a0fdd0bf42d031f015d))
(br 151
(br 105
(k 7 9 0x104c21582efe121f4241c04c8447261ae45c61eabff6723096f0cc120ac8c9d09750fd262143c241c04c702c2e1e01146c25280ba8a36100c0da87e0a8fc84026c2327e8200467213f0537)
(k 7 11 0x10b79ade37818ace0fe4aff0b066972dbc1c3c2b03e940782a3d9c330b0109005a3b50ac04309b837b507c908de015a86e6f5a90802b575a50fe6e03e428202848dc2b076f0dc2b0701675f))
(br 74
(br 172
(br 105
(k 6 9 0xddbc25b083ed4f7298fe1ef23844b6d8100c4e0d8ab5c6800e5fa81b156b03c9c248d1ac37c97b78536a0bc8c04cc5908c5c591b0065218b360623274b05)
(k 7 11 0x31f8e7d4676e1b4460a1c80c07affc06db6f1a0fc2ad64e9380f9b19ccc059db70901004821bc1c263783cfedc66008022e3f8d88de54b055f1ac4e06c0c461225854d91b2ce9652821f89e344108c9d728489c0c20da898da0db0fa2561b3fb779))
(br 186
(br 156
(k 7 10 0x8d2700483964d8415f06d3af2deb5016ce036e32d74b5b7130a44e018a36d0ac0ca44f5e5ba244f3a5187f290933ca3295f033bca080ca6dc03279b05002009ad74015f290276a02975bc67012733)
(k 7 11 0xbfe4e8a851c686f39415d2d4211682c3edc7dec5915edb6e5b85c3c5d2dde4b4792e8af5d6b144130148de6dc0b8ffccebede5b82a4608c146608c8d6df519a6edcffe2dcb40cddf33baace02561ed74052d5757fe2886609016b09b2f3382af8f201078793f05d5e7f92b006f2236fb71b))
(br 165
(k 6 9 0xbe008483d9bb78b36a055ac4e1202ad68fb02ad6b20adbf8635740125801592f8d998592f95813a3e7a4f6e74b164675f1b05)
(k 7 11 0x736f5f1bc6f5f008486b031b7244606803b3b59080e79004548c240febc049ba7f59c466d01b79039b415d1043f949bec17a0cd826ae80919985f410debe420d83f20d8df210afbd825af8dbf9bec57a5b686f7909d5e9d01233a58a2b2fc0bdfbfa58ba00d75647f5f1b9b05))))
(br 165
(br 53
(k 7 11 0xbe1f84819511aa331a8e00802008c8018d973f002f601c04651f8c4bc380123192356afe6600a2c00c6cb8279711b9e06d67e8be6365c64fc208f89801192d71c25dabf99ae896096be6e25c68b89604b215de9c7235b446de01db48d230105)
(k 7 12 0x1b17145b2160cd742e87f4d60e19a98ba19ba8dc512f0901066a229afda8052713a02144043de7afd1f6d6378049c240155f22de7c3833cf87cb9c5b00ade2fc2405ad1f6198de07d8fe4fd0913a121ba081ffba99b586641e7cb1476a07595d104a3038281f90849043f05375f29))
(br 67
(k 7 12 0x5e96d57c5d0b16b4a0f0735393048052d3f384da2db70b791cc0a0904c076e3d81fd2b1e5340f31f4a562ca58f29adff231cc1600aaffe54b0a76a5907b17e9f8d8cf49262e8c82c7c0437004010b091d442be01f84a65d40f366d0b012da04864754d23015d00e2f1b4fd04410b24d0c809182806004fe4c6d4106d3f0f095d797d)
(k 7 10 0x2e3c02b3b79c657fba8080483b780989cbed43c130b45c0e160187567056ea46663989cd61202ba1bd048b01db882663680201c049fece7503a6fd13652c84157c07ae8d62709096063500c427e0a2c4267e8b0fc141583ac41be503b779)))))))
(br 137
(br 149
(br 97
(k 7 12 0x4e3eb14645e83df46f1e738039d6b2740fe8793b793a5a0783a1b05f26583e6741ede19ca23a0f598d11e51013e6fc54c4756402888223786ea2378ce6e3f96b136508f59511b0e7050d0f6de3b3a4609d2639d085597643640d1c13439cc6c9781c780887b98b808d64bcde26018dee62aba138409391b7808e8a74543414a389d0fd8ad582805bd2d33)
(br 79
(br 151
(k 6 9 0x13e7d1bcbc9f20665e1127c85fb5898de660947cb28337d00fc93a7dbc6eab3a32d5419afc083399b28220704595ac118117c83a2f99d98037d44c67336523cde0e1fd59)
(br 145
(k 6 8 0x2f09c2747cb2823edae7e75bc6f1167c19378325f90df7e9f8f6ff82f89b282eb58cc991e1d4d83baa0bd23c805114681d61656b6759)
(k 7 11 0x1999465f70abeeb24f954554ffc1f6f7015ee27c5f21b87f727a41accd94fff3a32a7427c8269102b28fa17c8d83706c14df617cce87e4024f29137da9675ec1b83e435a3ec5f30f7a0b42ff8f10f1e363e9bc5a6677861191bc1564742d0371687e4f71f7a0670e23eac15655427dad1f611e2d6b1b37c91a79596f9d67)))
(br 145
(k 6 10 0xd63701406b899ac888330ccd40f0182a678ede17a1fcfb8998dc34240d632ce5983fb8eb203c3f60330fc83fad66fd0243f78e368d6663f96f8d)
(k 7 10 0x11e7dbd023564f85fde8fe72dbcb38e0487a060d6b27a720484435b3902ba0884d96accc0901e7a060fcf4e408ac8028a84b799e38ca00cf40309910223d59044121e7e3583f815d0be1fb04dac13593d0ebee6b1117e9f0f07e110f7d09330d71))))
(br 134
(br 151
(k 7 9 0x3e8690e699413f434826603ee5bf8c8682f19f347d7f193337c86619466e623c9f2ff7a1987a1987e65c330312e2afeb6329d4592303424669402b48b20149c1f2599963ef411828fc643f5b37)
(k 7 11 0x138f6162c8970fc9b9edbcb40de3dfc670de3c65141b906d4198ffd066700a6f1e8b7a174ca0b6de59bdaf270b4596f05fbb62ac8b2df5e378641facde98a8bde46068ef0ffc35a4bb0bd942d87ef35bc2483048fc890509f192f473751))
(br 159
(br 79
(k 6 9 0x11eb2362d08f5f1b9d1641851e82be363296ad9aa3fad8d5bd1fdeab7963bcbc6ebe190143332afaca881b32be8be4088a2d0b89b29b8331baf8242d65a571)
(k 7 10 0x50bddfe7f01594090f04c5b0bf2e1c9ab39ba086e1bbbfc457f02e260ffcdd960c1be5864b2a2288349101233262ac6ece0a422c812320ddc57d04fc5f1940f0fc9fd5105e0ebc9c2ad95c45120a0fbc410bd78983f0d01a7ff02e1a4f96034fc823202a4291415f0933))
(br 169
(br 94
(k 7 14 0x642282289ba10d5d29380fcaec7407efa5e1f90ff146c2090d2819564deaa32dd82841bb022cab219565bdafbc8c01fb37ce49683a5ab7836d95bc832d0fd8656f478b4bc11cfd59be417c1f7b5822872ac64fc38afa0898288ffe3c7e09c9ddd050239fcb2fcdf204c845e0fde68159f9d084be36d6de0993b2236c849b910fa2f7175154109)
(k 7 12 0xab20813410ea614137b50551d231444628c18d6ca261071cbe03b3ed6ca6eb21048c1085b283a0a3700565212081f9178ca26a219564428ece80a36469fd016440483f977f812a206f8a130b02b2908263783208b601674b23a469ff6f))
(br 93
(k 7 9 0x30a8c79747e07ee26f97d2ec3238e58458f38978958f015c47fe1143a0f8f0445ee2fa1a2441548c081e5f1e088227ff26c526f9714105e5f4108446838f04893e72c17ef2f34bdc45db37bc1193e77404796d64f920f34bd4455178aa4e190f6f)
(k 7 11 0x887fe7d55b880859ff96e2821bd06bd51156e34a4e0d8512f6f02fbeb8d58817141085be942045f31ebb3dc205945f31ede2043f0bb54be5eb207f5bd47bc8c05c5fb23b7c1867e8c98ae77a1bc8c11d587e1a4171a511427e8c85e85148ff2498a62dcc299137c83a5ea0811b5b7c185f2306b23590d51ef13))))))
(br 143
(br 149
(br 85
(br 169
(k 6 8 0xcd167b35464c105a4ec9651987e22f9436c3fe5b0e076f2205ac991650d65a2c90e5a1fb559984887fcfc02ff0fdf2988f603872db711)
(br 142
(k 6 8 0x110657aa202d0ef61e188e6f6245ee1c488c5cf5534b70da3fb7112dc35933125cf65bc8aa81107e65c6dc48fe442d033df7)
(k 7 12 0x372c2e0c5359a26bc96818b9a68611d03fe9a7e1ed34b7a4b7018314b245aa570e18b98220373f511667e9ad51961134c7a4612de44ffeda185442d089542d31f73dc35458332791c903f207e4577e070e2e8c8599bf469f54d02c5bee5b87a692d0f7bbd)))
(br 103
(k 6 9 0xd3f0fd1c031fdb81694e090266ba1560ac13365035271127535030e579273f0502ee20e24e0aca2c43fe2ad9dd574cc445d1454ac203ecc127118d)
(br 67
(k 7 12 0x608283e4347a414443308adc7a16be07c3f033d01d193f0644c720fffea076ef21e8441f9e81f989f61d5631c0cf6dde4ca1e03ebad282cf40785db81d774fc750533115f17e310b04e22170220ff0b336571066c200dc4f36e0985cbd3899b280a368db0e0bed16e36e02efcf75282e0bbf71331151)
(k 7 10 0x16e199b40443f76f960a17044b475066199f80d76ac030f4e46514a0a0b5f331117e55d28661d4cc14457c05f04cd971dc4199959382167dc06018fe5931a19704330cca52265007231b8ec263975c41c4cf046e0067f6e0b9982f01f78266178182e38e20e267ba9a3f91151))))
(br 134
(k 7 10 0x4b208bacee3096675326505c77a19aea0239a0a9607a7ed2a6be158c25371b483d0c8183ff0232282e3054b794d03d0b0338b61058bb2841610162dc6045329666bae210e9a439b958c22e995c46401f98be959019c087e65c1f936100f93771bd51)
(br 99
(br 117
(k 6 11 0x2f4d42c05c88f41f83e43f7900f83e554fe9429aa8a6962b0b0d4d235de5fc398e10e5828962e1e87fbf0d0b0f09d7f2b5102c13018fefc217d71)
(br 113
(k 7 10 0x1c626b8ca2289760896b3e3e58e609c0c140d0b03e820b81144561bcc4a56586fa5d55567c7f73284b07c84b7f339380327087bd273f0359a6f41cb0ad0e4b170341112fd734de3d2d04c7f01ff7b7e670b0f)
(k 6 10 0x17a0ffaa6ce712342633b24672d0ba98781e09b294cbd02e0bf4e380d0b6d03f37b7e0d816d5bd01696271fdf89a029b83fbd132b8711066e58285f1c17657151)))
(br 94
(br 169
(k 6 8 0xb471bb175549918f76555d4d752f4176ad56942ea66ecaa9a4e4c8216109e6421351221ff535d022a62ad74842d276513)
(br 159
(k 5 8 0x13409a0a1abe1887ec7fe12d44155d40d055f4d7f0f47f61bd)
(br 174
(k 7 11 0x144609072cfae20aa3ffc70caab117127a51aa0fc7a0f9189be430a8f7de82e8ff411c9652f8211fe811652fe4d2b889817098881605c6cc80317d87213c91f88b87055f04c639c8a68c0b9ccd87113275d4d038f993ae87127051271ff811277157d82851cb017964e138a2522204d27f8bc9c157e1c39174110527190e4512902e7229eb02f2205d3f2e705277f4b)
(k 5 7 0xe15d2f80b5f754d0225f17c51757f294b0019be465c43565e1c8573bd13))))
(k 7 10 0x29c3a6cb81a5393750413fcc3820d794d765cdc415785d190f17c344c51083ce590c9c64ef201b2ec129c98140fa99eafb48511f2f44fd7f3d8191f1c69afeaa32882af09c3c16446da086ebe7a208c2a20220f951c90515d9117cf54c11e312c5d368418705de8987958aa0506e425302b2807dda080337fb054d7430a88751baea088227e311678d)))))
(br 141
(br 134
(k 7 10 0x2af25b061f268199fd361e444b998058f650b5fc26a98a40fa9c89065ea893434672f45b0634a8b7f49c134356cde45e1610ba6e17a024f9330dc6b0dcba518b93848b6a31083e681fbb1341fb3dd83efb8220e5cddfc02e084e91a3048d615336571)
(br 149
(k 7 10 0xaa3a2ff00d138346a45943d8f63db7f49d849f20c15551a02c8ce80293b0827539105d0312c15c471cb1c57efc20d965f9f717309c711519ce22f72cbf0f2e339c64460b88271583055533)
(k 7 11 0x655326aa80ae11355420f09f4ab220179c33d5f61bcbaa87f55e738c0a4f960fe829302aaaf9fb481a16cffc2c2710717f4b26aa8c2711346fe9383fa5e091a9b9660afaab38963eb88830d30805dcc4c6bc165714517a5f873087d6520c1202a597b8b794a00a42e2960bf47e0b4d7080b8b314960a915f55bf33)))
(br 117
(br 149
(br 97
(k 7 10 0x548b7b0546446ce8540c01ce99401948070a6604e0401999e90e7b658f6b27439dfb645415d505497055ce063db406be9647b054336b0f725cd356e1609a5c2c879c5cc5c089a84e1e8183a2a668d05)
(br 79
(k 7 12 0xaa0ff9f590b30e07e437bb0756585449d054667e0220f933857c0b061d447e673e9a0679e034b81f2c8b5b80226e1fbe505f2d626ca3389aa23f339f026ca2ee21b837db670dc13651104d6b3318704452443f20ac3b28d6b7239ba8865b7798f)
(br 67
(k 7 10 0x3d5b83985848e6f2fb1e07f46d7959011598727c6e1983f23682e083f1e07705658544bd5b81fe3bc9d4f402c7cf4e437f8c11e82ba71c337bc650f7a6604addb5343d048123d3f274651f9c85e076e088110b6b028aa513f3371)
(k 7 9 0x23960a558de123c9e83d4d119f0b96e1f9c96e063a82465ab2ac44cc0f2dc2a05030fce40c9f97e0a678ee200a678200dac02a6e38498e2686652014ce4705846487f8e66e202ada0a3a8bc43a68fc4d05c1331151))))
(k 6 10 0x2caec13f7042f642c9376405efedc1718e66de560669b3e15b7ecc8c387e2ec14ccbb04d3fe964151426bc88e0537690b23e17b2c204edc05b48b82f333382f332b6f71))
(k 7 10 0x55ac4e11bac53c18d3285a378b42dcb002061586a3edac4b2709c46b20a034ca2602b096d0d109f97e108584ee7df81645828d8081db8af469580505e5b48bdaf0f83262bf9653764cb0bd1f60ca4633765de093a9a10247061948c05830d590161))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch668 : ClosedState 0 238 (0x140c000000000000000000000000000, 0xb9fa010400000000000000000000000000) :=
(br 134
(br 137
(br 139
(br 162
(br 172
(k 6 8 0x1607f9ecb505f21a4f7a5fdbc7b2d02ec0bc81fdce90b3d23fb174c507fb872c25c46152866595d01)
(k 7 12 0x663f8bf43f95f32e002b27f97318bf7a409038f4028e1ca48046b3269ffe900117ef49c86617f964fe0da0ff71f302459010b25e1673db5c417fd4f49f81ca09b8bf9147a425271428c140193e905af4cbc99c96a0df7262a00707fb6d4d1a388e935e0f8093f712a40b48f1cba2a2ff07eba019ebf83e20ae85da50f9e847106245f20fc8c27a6f6a09fa724706e7231909e8823f0949e1))
(br 166
(k 7 10 0xb274bfbcd1403fa13edfebdbc189180b086605013c2ba0127bc2fe628029387ec5f23ef013c21080a1fb11af9b85fa105a1499c5c3bdf9b495e0a8cd5e00a46033a6aabc17ee2914e417e9f93ec66abeca5388ffec67b06e093d7fe14f)
(k 7 12 0x3a504bad22d7853c093cbab0e0b008fe2ec38061f93c8127ad262012fe016111c47e900c8fe60bb13e6f611fa441166793f0900cf48effc224e24921fe6dd27f8ad3521c2169e0823f96082426f66039c5370fa0af8295d028524941096945)))
(br 151
(br 142
(k 6 11 0xe15d8f69e3285de17b11e397f45174728f31690934fff483f8bf7a4e47f162a2b27e2ea3c049f91e3e9072e6d0a0fea483d21a24c1cca73c20876397c9c81fd8f3119)
(br 170
(k 7 10 0x1f92419054039fcc48b603e464ffa417ec17ef48c9c819e90325a723a62c325fb08e730cf483e431939d28e28e845963035be1016b485a16668f730e45fb1045a660b7cc1fdcd5a8c9884970b4ce87e1740c8947007c8696d3f211f94ccffa4163a62407089f89d07478fbd)
(br 149
(k 5 6 0x8e3fbd01f2418b24766d27307e5d0b27fd38a529a4335d3119)
(br 107
(k 6 11 0x7091f8ad209262f08e1850bb7e7ffcd2fda3da5145d177dc49090e594649906381aec491c04869f83e49d599963ef4231740aca1eac8093fa5013e6b3024410290e680aca7ff5b)
(k 7 12 0x17ae61f9fc92321a0067e326603f41cd32ad8320c9783f7548a0998163856e641d7343fa3e8ffa0ff1909fa20978f5a434ffe09be12105198662231ccd741899b287d0d0fbd207ff8e21cbab066b65aea084cdd605aed961eb48ba3281f65e83e5b403e5a7f5f434242df085be15d0147904aef483ff838decb1e16df45bbb2d23a5)))))
(br 145
(br 108
(k 6 9 0xb43c55f85a8a07ca9378f07cb26f0b168c834aec34b23e3191ca1833722c690d0489fff947e5e66124791a11072338eb26f019f)
(br 92
(k 7 10 0x1b8b22d1982d2f372300097ac8b4cc4f9782d2f3906b2f592337110b327c5f26e5e0c73ede07ec371fc88d6406340473f3a02068035b564de7cbc24014fabc5e9a4342d5b9d0d55e013383)
(br 84
(k 7 12 0x2db48123711e3e7f0121bd2b2321bce9192d828cd0c067a68c6616816cbc3425a4df9a1981bafb49bc25fc0247cde1957e893191cf48090d198bfc1cf4d8802b6b33e2ec2a47ffef050664c05f65eb2120f90d0847f6f1dfe6b2b607557ef784434752f33bd)
(k 7 10 0x12bf2d90c0fafcf82d5b2c409039f6f0cc9fcd3ca282dabc64109ba1828a323930d4021babd6c5ee6c58021b0600c23a3054984206ce8474707e71213fca6b632354618d7c8e4c229182d23f33339))))
(br 97
(br 166
(k 7 9 0x519980241004145437196064b4541f202278033d3149cdf866c1ec545fe0050f34fe1a8df5e0de0b3a6e1693def841ecdf3a5be71222cbc2dbb009fc2f029073400415a40247ff324f6f1ec07cbdc04b674355785af61acb43105013347)
(k 7 10 0x2ed3c07b0da97f00286620f9690cc490ffc124059ccc0180392334707ccfb7863974e89d01e50348f370dc9d1a433ca0263365490c5489ebc9d37e10474606cef4c4837808341f27280a4e668f7a28c9d6301f23fc781c480707c807e50d2332f1e9247844e554838829f9d471f))
(br 91
(br 142
(k 7 10 0x274a48e2491cbf65e91421690d0b5d518b793c10b496514e41bf26bc18b785fb4539670076f391bc8a5fb16a496faff7032def34f8defe18cf5261ea4dbfe42792f440925844999a901f9bd0cb7899694f872fe8a2f91ee1fbfcb9264226784bd479d0be6e47494f8f)
(br 160
(k 6 11 0x2bc676a2d4668f1606a0a1f99f780a9323d79187e1208a5f362185b0ca7fca19b17c0f846798c5f0343e98928ca18d09f1e228e2c8cd218f23f24b50d3f37)
(k 7 13 0xdd7c0933a3ea400cdcc50c2499c24999f6f0490be468f3f5e0be8f3e2ff783fcfaf9bc7a78e19b17ce410a046b160a45ae85a4f0639ac545330471ffa7d78310d2ea2fef579499c242d165149e1329e3ff3cd9da41a97dd213d5f2ff1e2281791afa78ffccfde09f9a42378bf1f460065e236937ce9ffc4f37d79b869a92ccb4e14f7b5b)))
(br 169
(k 7 12 0x22848723e196a56a4fa287ed222be8450927d7a4523da47d64bc1f90ef41f450658f1f69ab086028fea5a4054537014f9ada290c10e6b1ed243a18fb7832d48b5a4188090dbc0bfc326658f1f0b443693789fcd00832728a0c8b43777a2f985a0dc14374316b49bf856ca91b8d3566f224333fe91e6e15b19ea8df3e49927122fa3992333f8fbd23)
(k 7 13 0x30a38087f474f0016931431c24769a917cca2f994ffe3798a8a17ccbc23297c3ff0bf3a7ff27da7f789ef62293a5df0a7d2803ee7493329c8fc9f61649f617f9893e27d8c269313ff8f2b3086d20f9e9015b004225d3284f7b05961e1a91f4de5919931f13a21864e7ca3288a0a22aa64f866c12e42874693890cca3198be433213f05f3702ce8b3a9a306f9013347bd)))))))
(br 141
(br 144
(br 152
(k 5 6 0x12c31a5c7ad806008afb4b630b62e2da582b8849631f)
(br 142
(k 5 8 0x41cb8187e408f2fdceb1c48ff1433b56741a63f548957d8bb2f224e39b9187634b)
(br 117
(k 5 7 0x44ce81994a90969ff038312c5fb09b2e45ad922970e66258274bbd288519380cffab54d05)
(k 7 11 0x17a7fd3fc97946a6803e31e4160a2bec2962c399a587e01ad8034b33f4df20fc0efc4ec884e0b0e122368c4b33005018918c7b8fffaa6a87f4152e742d8a9aa4ffb1a4c181fa6d058c0a1c5745d411c6d444a0ce818914126c4ec60522c3f53176d42917507133a063ff09e695b2760c2da094d9c6951d537))))
(br 151
(br 152
(k 7 12 0x792f009e17931473e127c998c62104f46633902ec66604854662585d8c9f2398ce19cdf35fdc916ca4671465ec179690422e128f96509725cd8670739e10bf620eedcc6725c50956d24bf0ccdf20481204e38058c370481abec0bb08e9090ff086e01bf15a02b65fb38494370dfc612e79a5d849092ecb64f4a16cdfdeb16c3fa04d69b8cebb1f7f)
(br 142
(k 6 9 0x3349a0e59c9afa26e299a7f1247932e69ff84493cd8c087a58e1cf36fe85d69e19d7b0c62ed1c1a734358e1cc5252f0216563914b)
(k 7 11 0x9e82650940601a084863938240c03415d16c090d8300cca1280c2411f9c1c4d1b8ff40109aea07fbe86c1d28ba0907b1f52f25e41f8962fbe113ae8920b9384d180a1707b2f0fc8fc1d1c0701c3415d117a8e4d97a8e1a1f90f60b9ff56c7b4bb183bb04dbb0837d37195345d6c3cd684b9a9d7b01f6cdee74b149072c4276699819939e606f73af2138afdb1654b2d)))
(br 165
(br 67
(br 108
(k 6 7 0x304cc511a5d51d4c28dd86907c944dc244d05a7fd07da5459442b49760e0a86975636508569a13783)
(br 180
(k 6 10 0x2eb487dc132c796a0fc3ec6a1bb483f1e1086eba07df5e47fe8202cb4376904ef2658f831934a1bc183e1a8ffa5af29aad)
(k 7 13 0x8be602a585c4513450c1808b84acf0027f2e12af48bce4fb06612bbf73d422287f9d2c452388abdf30b48a2e2287d2cdf2d60149d54854de9fc3e73c3fe70fe5c9f629946a1834b2d43705cb60ca21bd6b7f45ef98ad0b0cd749d5e82a585cdf24e328832f4716b7a7e22af7cc0ccffa9d831704d56ba8847febd1947c33834b63)))
(k 7 11 0x15b1a823197a7e24ad6354c235355aa74a45002a624895b429938a26efe5a085946393238c67e1958d2c26a991e82ade10e4289bb1857f3a9a3a48f8a20e494a28a229c24a5a14d947c5aa0863a3329254cde441b91d041052c0c2120f3a8451569fcce1f37cb5982c701c135a212708b1f1ba099433094929))
(br 74
(br 186
(k 7 11 0x519f19c674d4b0df3e2684dd5ad4b01d4a33ea929b826b598e7c0dce7849463588416b04b36c7aa2993a596851651d2962088494144ecf86717a489bc24a13867d88a64e3ff0fd878cee7ac44f8e19eb66d2ccd7c2109e8c9d718013965631f)
(k 6 11 0x707fd56a63a8dd0425a2d6845490a692228f60696ce6fb06e820825f96aabed8cad0500ece8a568842becdd04966c354152c4b2f8926e4ada09d533ab393d0453651f))
(k 7 10 0x1b93416c7fe960428a175a02c4b795f4d9b00b4125568127914aea6e528ea16795f4d6d092218f02d055a249954a258582593794d1f0bbf74b08917a5b191c7c2d0c7aa19a3a591e8a10825a56c3ccf81707cb48011687c1f31e4a1e42e4a24a746a3c99a58179d014d83)))))
(br 139
(br 95
(k 7 11 0x72413a8f841a1370291f284dc842401c35373901c689e52f48470b1f81c4ea693cb59c4f248636a3ea602518c230840cdb09f9ba08cc0ce6eafb9144816cde6f84309b824ae1407d3dd407372c424fc0d7429d28043e0643fee34a854c4b12d3ab57509d37cad52c1f602090379)
(br 151
(k 7 11 0x58064114257fba98484dc0b13adf4a021223f6a1462083ed8412162287c05d40fb0926518485812020e0fd84a3019467e1200767213f0569e10938181193b0d1829bae8020cf3c0098ae868009199866120052c0c1265eb22b4b07450498aa75ec9d2747f6960e5a24dfc41b51f79)
(br 165
(br 53
(k 7 11 0x174dc5a28ccc82be1744bd5189b8b7532d0b24a4b5f062ae959b8b41b849042f8d5f3ffb68c90480e378d010dd448d0a42537fc256e259980892629588d23a488e56ef9375f2300937510245a4d812413f029bae8549286921cd8d5a8a92713c25bc1912b1427a0ad856c5a9375f7f049b746824044f0173f49090422a5b6d4fedd7c05c2fb9b019973731415d1f)
(br 67
(k 6 8 0x7c1c05dd4a605dd6dd7ed40904afe1f2107f6e3491d4c12a21081fbf90848060aba6e14c3125bbe5b40cd7dd4a21b83faba461f01)
(k 7 13 0x97418c390ec52b1752cdcb704867849fae8f91a05c6d3f872742310d293b0e03eb235a6dc2d258024a660de125633a582887629580a7d28d052cdd7c1f13c026e24c7c429099a820d606a32105375d00c49fe2f967091263375192467509015a805d1c8dd4248979a82422082e42126e095b446008826e6fd09375232080a932106f21b737ee68230985075f29)))
(br 172
(br 60
(k 6 9 0x19a58120705c0504838581202ba12826bae699cb41be945da41be5eca3004ce1d2d7c19a587c7f259cd141fdb8beb3412d79)
(k 7 11 0x371fd9a824bc3f070eb8a168b87e0e161b849374b066a65a0209c0e5af2228943ca69680aa3096943cf2833e59b1cac67249874b31405170248259bdedc253379695f1145a3c80cc9565e469b5a55f01c45067965af2162589d4b08f979508a63cc7b3694335d6ff918667911d4c3f2384866bbd21f010d))
(br 179
(k 7 10 0xf9bc3753a54f090092b4f0ac2b4f25a28ce0b0096ae8532096bc896212783f21005242419d2c84278ff4b2820a208f24666be1682ca5bc8f20464af2b34abe11419a996bc8584b0cb687c751141faf99bc896195d23010d)
(k 6 10 0x9544020adbc4d159280b81544ac1b6978495a4008fec33a55882533270dbd29dd54b5f12c7c2580802ba008412b375f0942999a585f752b792d))))))
(br 143
(br 117
(br 145
(k 5 7 0x15b489a370ce1c1ad181faf8719110642a5fcdcac3caa4fdaa0bbd61)
(br 163
(k 7 11 0xb08b78917ad27a2de242d3d61062bfef07ff3187017528c3f3d1ee7f6e11cd07a0ac15d5a41982a599a3d25a50fc14db81526da12c140c00d2c144a2d33790ca3c80774ea0ff2df347512ce46487ec319b333d0b0fd26788fedc25db8440599a1dd8759303fd5287f9aea0bb789123e203f6ea7e937903ed20e52c1fa52507c11f72d07c3f7feac412d1f37a1fc90b3d53)
(k 5 7 0x4b6d2442207ec791ae39e9281a12c94f6f40d4980612c98fa353f3d1f)))
(br 113
(k 7 13 0xafe9258223d38ba85d1127089e319843eb3f53184611c7c52c0d5359c35a509b96c2ea12e7e5d331920d610532938cd18ce069283375718936d0c4eacea638c7aea060ffcf1c731d949ccb29827cb350066a2988733718621f9c7cba51fd84310c754043534b40b4f54d460cfe789530d2456e0e5968d8c35106dc2996904f4415d031f)
(br 105
(k 6 9 0x11e3288c2044cc05c430e3882955312c511c4cca64e334620b8c4a5a082a6e33f122828d004f40c7c5120832b39441f3922088206188061897edc4a20b164688967415337)
(br 101
(k 6 9 0x7a07a661627894ce0f42d354dc65a034f41c9ec980d3d0c29630a2cafd3117631f04a721c5845095a88b817054687163390672d0bb18918ba1530137)
(k 7 14 0xf707e7acea66e082a67a611f0fc064703e064703df496a5896da1885bd223b69283137bd13cd23fee30a348d28447a401dba4c8eda1b8328f7a0f4d5260cbbf41683e4178d691f4d08e169e90d5fa05a7a8e0b4f4dfa40f8dc8f0e12d298b3a98083e0f86f02c20f8b71fea82c2ec2a61fcce71a5518bd61370f856035854a87351b42b05a3191151)))))
(br 117
(br 145
(br 144
(k 6 8 0x36c189d15dba0c0c03097872bb73f05a56007045a4185a48561180123cf19019f999121981a21cd3f08b462e1a42403372b05)
(br 165
(br 140
(k 6 9 0x83291a0d6c00adb7fe2c0103fc5a1bc786e01bb5fe847630b79d01873fcf812635ba0ca30579)
(k 7 11 0x2ec57cf8091976118084a0c05e290602ca096bc8a0663c178b6ff08b221148ca4c51cb28a94fe28725311dd9b89fd5629145e8498a9a7ef227e747e49a74636539054cfa38248d0692024fb08c2f77b286977e288a2f92f6ecdcaf0d27e1203704830ff80d594ef788fb115df22f94d79f306629329e48c790bd0d795914cf3761223f1453bb372b))
(br 81
(k 7 11 0xcbba9a239b8009bdd976bd05ac8c10b11c1f49014d9f0046a0bcdd96010bcbb2300a3fc6b3e368168c6408d1cdcb422d64940fa48bbc747047010fac803764a07d64d50fa685cf802029b952003760ff02c02b33e8ff3268c6a321953465372d87)
(k 6 10 0x127145294a0f9691725094236902a465a565b98a14c7ff761205646526604829233357e86eaf0cc04af0fc053fe2ff277543f1f9f))))
(br 147
(br 163
(br 95
(k 6 10 0x199fe6802f2114c9339b0f8598e69066166a016cd8b07c86a722462ccd9d0435124ce6fb0ebee4f244cd8b334dd9f1c25e4e74923ea61130a060ac014985a183)
(br 144
(k 6 9 0x21988c794100123332083fca401158979a15b341fe05f9cd2b18a3e4d41519414054c4042979338700453cd33a0c537969)
(k 7 10 0x530b14dd453790ac0ff0033a1e4ac1fe6a41d097679334067c010047fa238fd1fe23d0866392393b126a11904a61c44370dd837666907660570e0ff0b7919aea114187ff4782f917ef343404c4890cc4ff1be68a677b2424c7fac917ce587f6e1af219b3e4fb066223a8662246196749def83310161)))
(br 97
(k 6 10 0x8229621c0369338083d034b9d02eca3c8f5ec089380d2c4b1e411b327c78461253b7f957d8342a0f9015b022c6031f)
(br 91
(k 7 10 0x18e1e8cd9cc1230920e1220f94f3d06791337900c1e99924e56c3c93e3c49bd87b0ecf3a960889d234f7b892092d64f3d5b21c9e60b4ceb39b819cf4fcc487498bd640f67d3e74089c8723f3d491f)
(k 7 12 0xf90dd3fa1426e92333288824ca41c9313a9fd2964c0b090d3c0a149184bc44dd1d266d8440897b2b04cd9c08d987a9e3f80e462501b84407cbaf4e6a587a9f3a124f47fdc3c9989248a2d2ccd279b93a491f3d6753))))
(br 97
(k 6 10 0x2acde5b81e97809751e86beadda41f2054ef9b11a4e961ea399837d08d7567a9210cf7562586b2c78068a80b36620443dcd334ea38a111044228161ffc9a13d494d)
(br 79
(k 7 11 0x3fc33ab067224f9b4333f1159034721883343e93f0633a24ce5944713a8731e518c067e660ce74729bec2f9111168e3329499f01488f49993e43c889fe53a88a492a681824b02c2345926e22921e676dd260563526ca0a5e407daf49b022c8520fb3386729cf12c6535c9251f4111f53fa0f9029b77907d81aabc933b5863813f338f)
(k 6 9 0x274d29f1f314b208e689f67e00fb333f011c73301f6756539e93049d75009ef1e83e407cb1c47349f0b13eb29d7931)))))
(k 7 11 0x26a98245a1f0b4450c7263e725785212114b537cc4d27cb43e2e2eebc0fc36ec24ad844d07ea61f84dd80515ddc18015905d35143e16c33661f2d4307f461905c17334516405e1b467e321585d14ffe014641745185665a9a0c91404390640c65631f71))))))
(br 139
(br 137
(br 166
(br 79
(k 7 11 0x7ff015bfe2e0bd98511fff2c740049f70a438298137c9985d6baf6f38417c80517211522e13e602414275d0feb49e60e8bfc198e8180717ca3827df88070a1491cccdf2238c5641723d042d931e4018be504012d335f218d841330826602aae293105475740c1ba08b58ce17f2bc558bf49f63545fa3a2c43f2668ffc4d8183766dff31054f)
(br 88
(k 5 6 0x337b1664f8d0110b52631740c240b84952ba0da0403bf8d0bbc2178537)
(k 7 15 0x3c40631a25051a3180a2e9e81c2820baa78361d7b0082e12662141bc24df2a5214ffe0fb0781834028480a6e4211abaf617634dc6581829035d028487ec18e151a0a3d98ce4049aa3405024f6140c07575ec12678e3ff006c711cdf75e27df80a39052c7f303857f0dc023786d9eab5fa38dfc2379a7cc0f62fd031b1d67)))
(br 159
(k 6 10 0x8f5e0be59a0491c3f3ce02c2847170dd04175dc50bb5ef7522f9ec02e0a4366610cd7c8cb31743c00fcc7bf93f5057cdc2497814ba2476c4f2317091b)
(k 7 11 0x32c74bfb146c08c3f23fb0083ff11c3f2238620bce6f97b6f024df8c42431374307b3895f662ba188b8d8783a59805177f0922f9c51b2a4d54f3780a7f00f146cdf20c57e861d05d8a0b918dd7802bf97c09491ba507a3a0e9665a0f424118ffdafa46deca901723af05fa0be40e6f23311b2fc5d7b1d0161)))
(br 117
(k 7 13 0x1e44737410dcb56a1aadc15090f2513308c256f02049b8338fe467231f7255e344b6ab681fcc783d91c7c983723b70700dab9b80d75931d4cc8c338dcc4c36e5a0204702712ba3857411c4ae8e6e1c6a42ff4837e5b63b717)
(br 147
(k 6 9 0x375d05713f981534054b7902b7b15d35e6a4018672b819ebc8ae0e69eae463d5d1b4269186887b73c4ce44471b926e90dd9f1cf4371998d5215b994a1bb397427797b575301)
(br 157
(k 7 11 0xae8e4b1cce17b12ed44b01386a4312fcf64bb506f94b0154abed7420bc8967b5d08ef6175856dbc15ded2c044310d6c297091deea72c66803373d5d0ba4727790122b6138456e60938a12174ac626e86de122da1261cf6ae9603aa04e63575b1230e025c43157051b0dc096108eafc51ba917)
(br 107
(k 7 11 0x548314b0d844c3817550dbc5d354075d0c44ff0c41c213d096f1746309174f0120b81413c6aed289e4bd55721a88ba0ae0ef74a2deacc80591174536382b851fc834255c4b7104b879113cf40ba8fb2b73278f696afaa5299c9e25b24ce0da784852f4c785e344681836b9cadcd5c4b055d3101)
(k 6 9 0x37e4492f6f02705578d0e63fb14a67077b034140f74b02461e9aa980a0d40e0aaf1a021bc6c0280a580900ad40ce6054f79))))))
(br 137
(br 144
(br 79
(k 7 11 0x10606572f41402d7891570695f374101c13aa9082c78335529f309eb600d763c16c0e0c8f13d6c16278445c391eae7996cbb0615d8f01d50516c11a2f9035d0df8a2b87e4de3e6c970ce447d1bc548f0fc8692f03f981949880152931d56f1ab065fb07e40cc63796c4bea857d1c4e7aa8b6311b051d)
(br 91
(k 6 11 0x1d33150280626c52349bcafb17c9fe079a6be240cd418cc66cbf6e949aa5ef4807e713226e06f125fb0dd1a06631f)
(br 97
(k 6 11 0x1be646a03ff1bf61c3a0ce3f96fc901fcbe808381ea8448023ab20c5bcd400949981ae8b63516cd531012d234d50a8b70a3a0066e01358905)
(k 7 10 0x381b6f318593cdbc246f0e0dc26a63c1b8ea2414386241bea8e8285f819b862de0763565740483806ba4487414340f8127ce3dbc241c3d0e885378905210f01419aa810a14dc1627cc111b85d032141424746f24554da2d4951))))
(br 149
(br 79
(br 151
(k 6 10 0x5f25f9313741cae93eecc171d393ba27d87f4358a8143de045f20e556cc5f23d543fa6e3c88f5f695ebe851812ea0c12bb11e8e3155590c4e97b6f9f)
(br 175
(br 107
(k 4 5 0x2b8af1105488ca0b8741433888c6be8e4fb)
(br 147
(k 5 6 0x13ec05198d8332917e67c6901f63ffb0d98055b4f)
(k 7 11 0x47daa85fa517d1f636690ffe40fbb253c11d6c6cd235805c97906762088d97992810ba7ffb3eb610cabdeb0657fd83ed925e9efa3387b3313ea2f774836ce0a1fb00e333a417745530f786804b38fecf65eb2016dbfe6f907f51f6d63c8096b8b199541fd591b05fb3319c3f2025bfebff00917c812528fb65b5812c73e0fffde35414df227e341f7d06fddd1ffd7a0a1f94f6f)))
(k 6 10 0x5b4f6f06f07db5a041ab21bd6cb403fa03fa8fb65b598e7dbc27ec4371a349b80e93ec1d835b055951016c5f28e19988d8282387e51f66319aaa0668e239c87e5bd667c3567cb6d6b32d67)))
(br 97
(k 7 10 0xadfd2724805e71e40197b7fcdfa0281fd37e8743f634803499f1fcb78277383e4b45fd87fd2f09ebfbab1b40a5083f907d58bb4807470b805470bad93e3a0f5913c4f13c516b6ff9bf4050fd82f92793e692783e47f2df1a11c1407f20b1a63ab18c47051104e1d2ecaa8e0a2a0ba1fb152385a921bd740d412dfaa0fc8bb297b9f1d0333)
(k 7 10 0x1645c31b785d849bfe1fb0247f2b33e08964599f0b21207c8121fd690d0240486b481b9c9e80f906e921e39c705c721b3e088bb560f4de32d5cfe385569022fa55075ee7c34cdc40c6de59c70dc342438998dc3359110723669196556acfb78363fe83f6017d56fb134872363f9598d51)))
(br 94
(br 174
(k 7 11 0x175c4345ab3932e282036949c9108252065584f8f17dc5069403abe82f701d415f8f4f24429031bef2323c0fcbccffe37c91ed65d01791814a87fe1a2a9742eb2052062a82120d8361173ee24f8da3f481491e7dc4471747111a0818df98e506bbb1529031d7b)
(br 169
(k 7 10 0x3530a6504a5271bc3a21c1f941028d8611d06a07e57d0447051bef0411be955d29185e00c3f2876f1bc0d8a25eb22c43f2876f9f6b0156eb78e82806d0e52062a82120be0fe918d837c8d8361fb08e37560a3481210bacc88e0191e3c07c815291de91b4104f06124f2ea82232d7b)
(k 7 10 0x9e5f231242e120b82e2789f065123ef105060289e825123af146956c83119062fa0c4f13c7ff1e5123af0a24620b8d2aa82d1196a0487ec463ff4105a3ff8306c3c03e61c17cc55f6aa0497c923602564be499f717b)))
(br 159
(br 79
(br 175
(k 6 10 0x1b8dfa61218139c1082939a813f49f7925109f93ba1a9ff228e0775045544c9af84113dbc9f20bf085e6fd06848125f8ffcfc230b841bab87f44209270dc5abe0df4a8b214f65)
(k 7 11 0xc0fb10837218b1c80907f64fb1853fb5e0486c180279cbe8205af04fb20d48b56d9c0909fa04ae81727d8caba9fd3ff857fafe480527e80ab242048125fb0d0aeca72e20b57cb20be41fd0486912164151c02a38bd79962c8b4a40249f60a8e17ecbf47175b0ca328be6041fd3951))
(k 7 9 0x3936814029e86e1f170f0ca3e0184b24328145c85443d828eb42828c66e078f8bc18ce24bd8061cbf892018e72cd5b66e2484210e4c78993ff88424d7b3897811093e3ce4018f6735e910f1f41))
(k 6 9 0x5aaa96a1e0285490c797855078f88d040e7547dbd8454de81eb2049aa3adf3e0743f21bbfba473a38741447d924108483a46b33e248826e10848591d238f1b)))))
(br 143
(br 89
(k 7 10 0x15b9b28eb26086066a93b70672e2f8ca3f221c77e3ff0adfc010fa627194d55a47d8c5ce338d1c75818228e096874647270f050864e13bac0c3115da42a8c4e59c7c57072aea21cd5d4cdd74488f822574703dcb2587834cb87a780343993741)
(br 99
(k 7 10 0x8e2e0511206171261a678d49c0ae261c0cb417515319ea608868062d22ec61a3e319bb282203ac594a0889ce8b399ca386131e95040f050026707c381ac7a52d03790a6061fc1e10b8b18b81e40c343c0d3eeeb9a4f532d5f)
(br 94
(k 7 12 0x4c875417900d045d505e4028c282f2628e0285c8b02e0a4eba02a380a004f4117b3ac2927d55d030f2f97a00958565e8ad34028530e869603cae672b38c1e9643de80ea8aebd01ef256137a44d0088683ecac2fca587ab9ce11f344d790dbd010443cbaa082b01245e4353d53677b2d)
(k 7 13 0x1b61137068297ac3f2620c43f2f64ea65aca2f81e50a9969e8220a05aaeca15d94443d15d94650d0f1949ac15111f8c9301a5a7a39c732b2d47533517eba5f00fd52b269683d2bae8ba0a6e2b844aea081800ea968ba6e0a6a0e30fc988a619d4d95c7aa5a41112ca28e25e43755059143))))
(br 141
(br 149
(k 7 11 0x24090f6becaf25d05715c3594132233710ce12363aa9a6e0ab1a7247027478d491f0c15733134ce2499c896a98911769b1a3e1ecba79612de32fc920156c7452857a50f83e5bc0ea7d7c9f1f4d0541a73ab969a85e3aa985e75ab035bad894818051d153300a8e02a186ff701492174d578d83)
(k 7 13 0x9d8eec3ea356da4611683e0fc883efa618d0dc24848dc37bd0837697aa06d8f658705ec791b77e6c5872f43f20620b18fa1b78be1057c1f9bb091412e8f891415f6917c477112c4738a08c62f762684705bb6719c8e02c197da4cc20c898c1b8e8bbd54b054355))
(br 117
(br 149
(br 97
(k 7 11 0xc903135cc3c6acab3fe83e43e99addc47d00e3450b9bda68b1335088f5242b181e8bec7433470cca40f94bf2be1c1f95488d4d736d9f23423468af7da1a92358c5c0303c1a00657ba662a0783127c83d35673c534cdec611e846660683e40d0f7d2d)
(br 79
(br 175
(br 49
(k 5 8 0x102656eaac4f9e635345a2f534ce2ae353c0699bcbe8728193ee6634737)
(k 7 12 0x8d3c8ef13ef6c1b8386f029e1accde477c08f78237069817d204dd3cdb0ce05e449be8dc813919c6bfed3fa528c29e1accd6ef22796ef27ff06b33791b635ff60fb0d4552346eda2d038fe4370f6374fe83ed83343388710306e443f2048499f03870adcc469981b8ddd06b6ef2f6d6ce102c21983ff043fb1b607f7820ff26b58a81562f6d028e653751))
(k 7 12 0x731f462610922266be8c4a93db0f288e1b861c98d5fe8b775cd01f93130a7b5cf837871d73430eaa796819f286ebfd01fd750272694398fad666f33e013934a79177107430ac838662ab699a0e488c35e1d2343a4699f284737006661d8d6b4d031913599b8cf82f871856c3ee48865ec1332d671343a2a8741d2c42a67ca0205d587047f6239ba6b5cf871371751))
(k 7 12 0x368b41f202a5a66220196eda057aa3fb12233877b2d790dc089e8099103134cc1bc3b6cf85c198f444b40ae7af2112d0b812b76d0d0f0d6078f0b8373d00edc6b339f2dc2e03c24019c9e8076e08956d6673f8e0b8b79f1fd844b73686b335bcf85de4335bd286b88060a998608fec2bc89ba686ec907c363dac590246ab79f04437c92dc363db4371751)))
(k 6 11 0x16e04723c10dedc15d96450c435bb6c78476d177826611e546f6f3eaa3059418d551cdc63b71720c20c3ed2c76e338831e81a199e1f2392a3703b7a92d))
(k 6 11 0x218283a15cf80204a680e91a187ec11808682c18b28d27c0d0533016dd1c258b7eb092b005a36f430aa4383010f04b558d218474d27c35cf8feec430a3c6808f886172d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x140c000000000000000000000000000, 0x72010400000000000000000000000000) :=
(br 123
branch142
(br 127
branch196
(br 131
branch264
(br 133
(br 94
branch361
branch411)
(br 135
branch502
(br 128
branch576
(br 132
branch610
branch668)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch774 : ClosedState 0 238 (0x8100c002000000000000000000000000, 0x12072410480000000000000000000000000) :=
(br 94
(br 88
(br 140
(br 149
(k 6 9 0x559561fb15676d60bc460455f49561fb1b50fb0c37e19e96b072d611811d03a4a13fca23366013296b8d0e42227814d)
(br 137
(k 5 10 0x359a87edbc5e263784f0c238dea2fe961392c25cf8fb4804eff2b02c235ad)
(br 161
(k 7 10 0x11c1293d883519130d226348eb6f169ac0b283f9074398149ca5acf113d5c684e0f92ab4468d49425ad3fc9860c896b57f2094624e30ccf27e9d1186d673361da4b5e31526a69a184e47c137a4945b86538851d192fdcc4c7fa051bf470fbf84eb32b41aa387c5fa7d4d251634a55194b95)
(k 7 11 0x13c08eb81350146fbf254946369650b2caed06bda1884e56696517c91a12cb25e2d653dc3517cb7b5825964de5eed652105f957e2832263f8952ecd446b598fa9a09a4a4fda0b4694d956530c25278d99))))
(br 142
(br 70
(k 7 9 0xa655c69942af4e34ab4a9969c2c0c832d22992c682f390977d9554610d261819515609b5afc68d647e9be1ab4c0b2b78cadd0d2de12e7df4bd560c23a6b5a7610e468bfc94abc2065542934a693cc4191d24cd3399f01)
(k 7 12 0x12b27e2492595695df0c531259384f6f14d56541a9c8024e05caee96805cc87653859acaa340bce59414909a655278d15616096fa5eab9f3b670ec4cc683125a3ca85d682c4e5ed946fbd926531a132521fb4289e65858270fd89f16c34fd2c4e654942f298497b6285f613275585eab34cd4e405ac1a89f02c21a956d2ad3b5d))
(br 138
(k 7 13 0x55c68a21d950b156953285b69322fcd26213714942c04e4a57a213e28e4169889c684e189498672caaa2b6cc6a315fc2b5104d7c0f92ac6857875449f665e19daca209a9c2d95bc07fc81151c2166b5a27b48250b3dc5813decc4b4af252703a160ddb3352b2d0844083a1ff0b355d13ed30c2f13348ab0b368159c2f03b33566fd33b)
(br 148
(br 137
(k 6 9 0x1356932021ae981acaa374c2cb10f697e33e098337e02af1d5190169b6834c3fe2f35135d34c01df05)
(k 7 11 0xd66afa3adb40a1ae9c2e54109ac09b5f5be8d6005afad3429aa96b2896538982af39ac5fe35d3e9c68260e469b589ca8583595184bdbc1b44c2a6a096da6a5e1ac4e3406b43ad32faca4cc68be4f6f035ab8d01c325472df5687bdf8b0326dad019cf150c62c3d8afdd55933c9f3e24a9655818a88cb68140402fb35196d0cf35195d13ed))
(k 7 9 0x499b4016b4fad05546e98397b016b99001ab8d070a685cccae180fe8080107c9685f6f17fb4053d84d293d9280d68950b0097425aabb5fc2aca41cd889e5ef6024b3211d2cd3af026aa4f8f08fa73e06a8fa6ba053b1b)))))
(br 98
(br 81
(k 6 10 0x16379d82e05a06542322874816f3b613b57cc31185e0a37f02ee4eca1dfb41dfb47f26b6505c13d19ac1fb6f05cb4075447f223ed8103aee172f01)
(br 79
(k 7 11 0xdf15a8a34f9474ec0d9bd5a76f56103627b3fcec3ab58d6da075192fccdcb8499767f91a35bacbef7c04e507717d8c81d3be59713b2805f736e5b16b00476a8805547716c0117d8bb08a3173b2781)
(br 80
(k 6 8 0x45ca83b297505e73293b8ee408a515d44c994a47381952715a0134554e25203a1fb013bab)
(k 7 11 0x6994a5c14979385680835e1af89fd27ec3b32aa526982f326889e0fb013b06cda0ee5f901f73e025285dfab03be2294a9a6420755f292102fbe514cacb829216d0029a1d9dc81178bd98762abb861811702ede3b77fbf84d0043f65200c082e77ba05e5f945d99da420b42f10d697e4768ff44adf97c5c0a893d187571157162280245993bbaef88a1d3b03))))
(br 108
(br 71
(k 6 9 0x22ed812984b69148ed351106127a3298170fdbb446042c51c082e6b3942ed2ad353b14c722902fdbbe3b99)
(br 65
(k 7 13 0x39918faaa0eef9685c0970d14168f81dad618100f96bd8948c2d032906a0621f9748ed688b231f251367c6d558c6972317df0100629a8e058404a2e73eb1ce8c9c721d79f4607edc4ea702295518c36a7c868c06931011f0fe3e2edaa6002d75a1d1ad9a0bf4047c0f7c2c5595a614c90d18292f099676b0b033b)
(k 7 10 0x1a8888c11788231fdf09c2205c948e04040d4bc9781113b1be460b88f68358fed66a216af932045ac7c191708c2e2dc44678ca2c8c7e04041104401ab27f81b4047f223021a9173e6d0d6222e5e760b5cc08f29b4232d1d133be3b17edb1)))
(br 138
(br 63
(k 7 11 0x5a6b2a261602c4d944f0b9262f8d44d16344b8d49c0b391dde246c395e261d59c4a73a21c82882f74c417af1329550be13a9ba8de2f08c941311b3b2b881a85ca82f51026ce52ca220b23fd40d98de6a991bd1e9faf0df3e5b83a0edbecff29b0bcb023e917d847260bdc43a23e9b0cb108d79c85e32b7adc4efc2aca41345164c42c11948e439479f673b)
(k 7 11 0x6a172a11b282d0b2cd5a9fda3152e4e152542ba204a2b8a2548e5c3398abc4ca554ab378812f91b2b880b9502e1627a98166d5fed0524a67651116e22ab0741d0b24e7db4ab24c1d13bf34ae81113348b9d8aa09d541309da4ec1d8765f94fc08163b650ee653f62e0e3d24ff82362522353fe42f8cb8221505c9c4c08ca4ee4db495378aa11ed5d21))
(br 148
(br 56
(k 7 10 0xa2aa1bda55a5b8bb08ca67a5d4e620f85d8429da57e9646b7f554a465768895a2f2a83226534945c3dd6828c2fd564be9925eddf05ec25be98698221f92f9f0bdf834e0466cc0b61ad3b)
(k 7 11 0xaa7ff92d2652156641d75667b77c46c2823b153948264b948138514c9859ac8c8c64aa7394fd8b8df0bc46140bd8cec17b184f7c22720ca5e220324e34a5ac12a7fc53d88cb1a525b8a865613b47632b08256f5f9fcabf40dfe12a7fe4f7c2f29351022609a7fc1a89c28952314e46d38d291dbd6350664c56cdb43920452fe4b4a83089c0a55bc11ed5d))
(k 5 9 0x56985321d96e99568591a612f87732d65d450ecbe6fcc8d95a3b09507da06b5bd325f1f))))))
(br 114
(br 88
(br 122
(br 77
(k 7 11 0x18cde3e54e184a54b98186172fcd123b5a23c9423cf8fab4043788b310e9bb981d166041c9787f4dc7c6b03fe05e18ff4592fad4f1a24a1d00a54ab8d1043542d6858c631a3fc61bd83f90fea79666715b8616d66f320d63b5a1bfad5657d69aa340f9363b9607ce75455018ab8db38f2f3b)
(k 7 13 0x2aca413cc43b2b160eeb51a46d994c0ed48092a55c6cc88b0e9dcf9324726654538d252b42b604d4ec6e186423ecbeeb4439f6b54c56a3e41bf2c3f629f5cd83fd758cb4ddd6fc9aca8525484e86342dac5483fd1d13076241f408778e559760b6b9900becf11feb585d6a9ca98602fb1d6b371785239ab8d6d0b34c979b81d510d63a39998d41))
(br 150
(br 137
(k 6 10 0xd5ef8409788aac81355d3ac3cebc629e5e0521ffad75abe4110301f217864221fd35070e5561a8381a83988aa55ab41ebc8d01cd4766c9921004bb992f6b)
(k 7 11 0x11af71bd5f2bd074f00e1147d9366f96a853f5470b01c03f23a4d0b0620e9ede11e7c047c27b7806b48d02f47f87f4420e298dc374a858044d1b91a3fcd8beec3e81f20e2115eab36160137cb582083c988dbb06f1a16016b4f99))
(br 87
(k 5 8 0x3be3120ee2604013d4815d3b2f06a22f3cda3e029b6b42c053b95)
(br 73
(k 7 10 0x414f10664a9ad2640ff87fa2655a3fdeb0a50a820e162cd3c59a0a88551d0fa47ec78167d1d2b998d14456858551f56a78391e1d56d98d7ad0fb09b8717301ea4071f07496032a23b66610c25e0eb25680e038982f074b1d7f3b)
(k 7 9 0x3523a4797aa62554c53c7a92a45497e44a2ff00fbe063b320a90b0723f63c3a1ae540e8973a854dcc1becc3ff9847d5a9e2cdbd44258611fd56d18556ba65acc1cec47e82797ef3d366f818e837d7a3f4a91d732b2f)))))
(br 98
(k 7 11 0x2ccb2a31587711022efca3bef9be6385bd1be5b64ab5b418f7eb533164a002ee2263044a4152b2ee2216422ee119dd1c4818838431a11290ec777f2ed6795b413c3fd07971ce0f42630079725e84a5bf1a4080276142195ffbd6062406624ef7e8e6ca10a5be0e63851d)
(br 128
(br 82
(k 7 10 0x3a110ddc70c16c769c01c2c877eb4710079b11a070b217fdf990ad7281c877c68c48d8e2ad4b01390b5ef81189798d8da5393eb20e96b6096f74e0c83665ac8394e1b6b8f00e42590d84b2d9566f7bcb568996b7da70b1d3b)
(br 76
(k 7 10 0x96b610233963a762783a1616e3a0e76568769e1db8e6908023696c2eac8e9dd1876131b026a798b9825a114d68291d99096262a89e9662175ec205ac6b595b0bb023226631d3ba7)
(k 7 11 0xa4a74b28f9684630a3e5a10073b59631d8b0e51d63043be045073b0d978073b212641fc2e052a774e3a270a1284a9601c8546b61d8084c77eb494591bf3256a31d930d53b4b042eedfbd0d6b2679086b460a66417da244b0d6facb7f293ba71d136d)))
(br 138
(k 7 11 0x388d6a33b07ba70770ff2fd82205b881676fe3a25cbd0aca69c42891d6d1543b1d0f3d1a71e7a242627226076931b24e9c1d838ce02e9f2c465c4b163586f2891216aa3b810d6313b11394708b55a70eae21c88de894058c444e21be5c65cbac8df4ea33b1da1)
(br 148
(br 78
(k 7 13 0x15209e00ef6066d37c94e1876bb00676f601ceea43b5559044e21870dbc61cdaa86b17f915363ac1c0cedfe5c55204aa5683ac8ac8408bb844cfe38ba11813ba3013e70b1486b29992ac618f07b0fc8c5bd56ba2b41c37838226a96378b37bad6108d1ffd5cc8587fe51fd2c85a99f3ba7)
(br 73
(k 7 9 0x2243b0dbbe820e00e99df0b2353ec74c8899b1c839db183be520624549b95a16061ad1fe859dc2902df01cece44c06ec34e521101c560385ef81602e9dacb314fea350b6d0bc61b7073b03)
(k 7 12 0x459b4ee8c0ec0b1d9cd388b185e08d38a7813928c0441f6813ba76d130165b25ded640b2c46e0d5ad6e161f913cdd01c6a8fb6b7b1b0b606afeaf0b4bdd58d3807008b707a7611643616c35bea5eeac69ceca4058047d864a8dcec446f059643ba3df03)))
(k 6 9 0x15b660820e3e6fd6a642c6fd68df07018f9b87201dfc36062c8390763264b707031f3b2b403455494e99264a3773955a1))))))
(br 99
(br 108
(br 82
(k 6 10 0xfd6b59b81c928f838279483825370950a13e144a520e3ee201c8da7838f8883a4486b350b208724b0d66a16410b11f391623e960e5ffaf5f8011a83fcd7838f807151d853b)
(k 7 10 0xdf149a852689a9dba8dfbb117be166e8f65245ef9d83875d11d400ba82792c5838fefa9962729b41f8937184025e0363b614f07110ec390ee2c1c1023a1ff356d0360203a024bbe0d137250b735315b020e9d81285e183a760e822a0382b5a73076e61195a731505c1c95b4128888c076d0444b6f8870125078b1f47))
(br 128
(br 82
(k 6 8 0x618ce2dad070011f61839866ee21bbb4070b1620e022206a1ccfb59041d2ffd780bf50d6366a06d9c1b0107853b)
(br 76
(k 6 10 0x39a78c27601d26c604ba2df63cd2104a527718c27d954e7165b00e524b9a18c845b00e524b162ff150e64a1ce2c4c2bcdf6e73b931b)
(k 7 11 0x15e13b18a7e7130cf0954e0fce2b363194e2629c4c1be163b7bad1503b9359631d0df3701fb4ad0b0c4dfad0770c0454962c109d8011f1160e5e0c512171f037f838453f22f1da7130a4812b09f5bbe39484104ee9e0425538eefe1b8b1d1585)))
(br 138
(k 6 10 0x4a16da0a83e03b3894e7445340b757609453816eaec2c1c0b377108b074f1ec6e0962c1c2c4411c7c726a06dce0dc29c8383ed20e6f41b1dbf3b)
(br 148
(k 7 13 0x981b070c34e1b350314c072b5daa61855a76822a5382b1633c5415e7d3b689c0803a08a8da262a4bfebf158194809cbac853131b0ec7f0bfc375a2bbe459b441368a807b129cdc0c440ee5c1c378d01c20d49bfca04b260e419b1cf39ca0702c76831637eb411ed1f4edb4543097e0e76054078b7f1db16b3bec6388440c2fa0f5ebf3b0321)
(k 5 7 0x409d838771a1c8ad0725151041f07630e23b0703)))))
(br 89
(br 88
(br 139
(br 122
(k 7 10 0x108e461a780ffa7948380087ff0e841444c65ea20e19a9b610eefdd16df8d584c80eb84a870bec33c2e8abe4279528777ee8943b651f1099a9a12649e0e6e035b30d40774a70a4cb68310b1b4fe1d2b29136b)
(br 150
(k 5 6 0x49e7305fba139cbe6a0749e5ed62603a84076b37)
(k 7 11 0x41ca9a106a0e9900eb82592d0f88036b0016ba9a13704ff3ff49a4f07ee54346545cdd4a839524fd6b27152136bd99661bcffeb34f1675247ebcc8070ff819d7355480959787f35049eba7e886f0b27bf8a93751b30137f6f0baf87da9186261604ea44bd72b9921007250ff80e82026cf96d038e76d03802325e6a0024b9ef1ab15)))
(br 148
(k 7 10 0xb0b89f32262a53c2e5593e64dca917cd40bab1f06a32739b6a40cb68141866f5342d6ca278157c5349937a96ba70106e011719496538a717ea79bcc8377f264022a4c805970c942781f3522a53c7f3c452da16261b8035203216d6262e03fb5600f7f5c07f4fad66fa79b8a71f72dac208bf53c4e644c898ef31930020fb0853f9ef3e89b9955a9c32b)
(br 85
(k 6 10 0x29c2e021370ab1a11a84f2a04c4a01656b2d05cb11fc89cdc05d483707730b84f07d8dc6c12cc8da6b01a7ab)
(br 76
(k 7 11 0x7c64788fd38f11f7303f4e2acb32f6d038d737d827ce82e6ce02e6fb1901c2f4e020b8a71f61a794ec30b808c3a79901b29dd1325e0e1a8211f2941af00117dd1325e0e29c1fd23fd0253a797b6829db264bc6a831e01ca76d1f08216e61a42c022e0f925)
(br 175
(k 7 11 0x2ffc27f89fadd2ffdadbc00edac7a11fc89e0da7ca74f016b370e72139c6cd413f485ad046d0060e6d6b0dbce6b35102da6ee78d5324e5e1793241e71ae840093cd74e2f90b68424f5606efe1b3b04f5e2e73abc7ca12842a7c5ac9d940750d38097e618370feacceebc3612e675c210bc1c6df101a97efe789fbce3ece156a404f52fefb3213217c9482627957f033ba622e568fd)
(k 7 11 0x1f2844e2e1784eca285ae9c040dd089c3787ec6e420069629210293778d4d0cf814a12842f2921410bc6b4c8523ec32ff81f2fe707670073720d48379f0c3673707145066400a68275551172b))))))
(br 137
(k 7 11 0x2db8462039c80fa09cb98652d9c9cc074fa11ec1406f1f6bc9084e5cc00eb2728a1c8d94e07c8361fd0a5ac01ef80e72423fae6f9b40703056706e9e047cb59bb282f9a71d05b998f11f4e07fd59bf5c1b55828084b598014b0053e8474070082966010052ca729e848f934fd7ad)
(br 116
(k 7 11 0x4e66b4251355732058131d1509506b53c0082103251f00627fe284c168c68f9f51a8382b25928084a0aa04434a042da4b269f5a01cceb92e0e7ad294c93c295a4787f11dfd692827175b25c14a7d69af323ada0a4239b2b08c843e8035254979584a424e11e4e7599a30305)
(br 158
(k 7 12 0x5b258460b9bd4d0830c14a9a103e49724189df62a6840a8fd2b0cb4277d92ad8251dea6840a3ada0ca01312d9323770d949684e42fb0c25e5a10a80b0b8e87c0ea89580a2f9cc378dd945e84942d874ee56a7016d0e6262c9449f4219684942553a8404e60435cad6c052535c7c254080bf9c1d9c63252139d1)
(k 7 10 0x14250817d9382d68e63983e4d700416b4d71ae2e0ab6da0175ae6d71f05415cb86195cba3e45b42508c3a102cba4c35d3a5c4e1402c5c846b131cd4f4278b5c15b47405e07dd8b9e4c940729c54840b929cc6da7a139)))))
(br 139
(br 64
(br 88
(br 59
(k 6 10 0x1660330ea23b21d86045d49876c252a4ecf1c598aa542e9084f57db320a809ea131482fb45d58a9371dff16029d14fe8ff45ddd136b02fb3bfdfc5ddd2707)
(br 71
(k 7 12 0x4e0e24b580e170520e172ff80e2a4905c0715248350b0b89e0f4fde05dfc4a1502f0e93c27f90e61b9b00b6b04c1cac2f4e6f94ed607f95992c3b7c5d240ff82f86426ff0a9d1248542cb427926ac99204bfe618dd245f216b6d)
(k 7 11 0x6b02629c77adb4d66a1071cc70263ad7350ff8130a9a805eb0d5048604ec1513434a3e604d409fd6db31bd7e04841505d0fe9ff41b47c9a8be421ff11610f5c48c7dd3ac9fe2b57da5082b8e04e8415eb530e6a2227d44181b324d8e816121372846a042f61ac0858ff427eed581abfff5c158b1034e1a8a8844c3fe04e019b95cd82e0aca4bfe439bfc3a42cf7ba3767a704ff37216b07)))
(br 137
(k 7 12 0x2a40d98ef406fe00741bd2117baa00c78d807411f4f0c65e818fa485ec396c046122817a701190f63e04c5b13ed3ff7b425d4fd703f858a17f53e5838b601e3cb247cd0a4ecc5b014f05dcb311745fa49a7f42e89c08c80541098177f07cf6360dd3ad8cb4787fe0ffecc840bfdfd1f216142429513285d4172359611d)
(k 7 11 0x50828b9420e82b7802150dc7b0e80d0a980cbf8d74e5925c2841f68f936d3858e898028ba083a0fe3b4fae261d5240a128a75b1dd70305e35d87022106dcd5b05a783a0813ee9c7427d3eb9da01e9c2dcc4cc4a402c7c4c1b0079713211d05e0615d7054009286f9128037e3a0bd7c4c97a8fd750b04aea023e06920384e2f001bf1d490305df)))
(br 59
(br 137
(k 7 13 0x1c06308f86c2cf8b9c03c79746d5c518d72d660118c1d4df61f95fad92c0a8d6260fb59610d403985664c0bb08d908b3008c8f6596118436594b571d006363547db41d0d8c29613d847d0406e42c219571749074de658082eac8bf7f6fcb00a5829c1f2c7383c7c99753c935f81f93e712cdbaa24c763c0647455740edfabc3eb79091f2b31761d7)
(br 88
(br 149
(k 6 10 0x27cf09c1423fecdb4050159fe27e3d584ab329c0c928aeb819150b9ce0aa4b6856d63a6a13c959a5f8324b4e0a8d806f150ec217eee819d71de4a9fa24b2b07)
(k 7 10 0x271f52d7133ae9e308c2b35118b4e19b8a2ef783eba787ab68e504d72e83cc9b8355104e8b04af609454ad741d3c6d0289e0e511b425050841e3c6902b17e83a7aeccf6807ce5866eb9083a438381295c0874d41f2c22960596b3512cc1f25b08930183e407dff1497d6ef074f6f))
(br 116
(k 7 10 0x4a6f3b40fa0b78153c06d3dbc02147b44f0974abe616f2100414741705fb46100696018fafb782b3092936ab4f0b6c60297e4a063a02920dd260e37b0a6402ad8063e1840c352b0ac5447a581fd61a32501d7)
(k 6 9 0x504c7c04a4692054709b684200eb924e4d705c03d7370742159af81b5b25a7b780f81a48070305010266e076ccd70eae84b2daea7b78266b9241d05a3018161))))
(br 69
(br 88
(br 77
(k 5 7 0xc32cd022a308b46c2b004969c030da4a03151b4cf4fae1eb6732204542ba70b73)
(k 7 10 0x5a054945b9e04d9f25385fe0645477adb4508510b39a76b02c0b6129f5c92258a7610541b13191d29d2604ec11e2ada0daef585f250554e05fad25b46bf3ae87fc490ba00928a8c8250b731746f77b404b0baf8b49168a253d7823a48584d0ba717fb494619596e783442c5cac8b49047c9bfc73470ba76b95))
(br 137
(k 6 9 0x55fc23e42c334e1adbc00dacdfec2363686ed609f3908363086f9e8401bf8d16f59815a701190de1d01d38e71d1551b0eb8449ca091c1d0196b0b1d5044137dd784b1dbf0349)
(k 7 11 0x4a8580429d3f29513d72842a3694e72263a00e2407c3b4e261ac1c0f5c3701f3703014900717f974e1612f6b9830c2e9c4c2bae081236d4749312917efe2f8d86e421084f46128aeb84a128a801254700296006bc7c1dbf04b7501250349df)))
(k 7 10 0x255b097b53ecc255f14fae49012540188474458aeb8387b07dbd4d707371bc152848e92379f68c060584768e8173776a497c4ba8c143aa068f5c0a49584752d0a46d24077c41206840d9140c1407f9c1ca7011bc2aa361d70b34f2cafc3a9753cdfce0e53808b22c8b8bf6de9611d3b))))
(br 79
(br 154
(br 138
(k 5 8 0xca76af88916d122f14102aff1522d99caa8caaf2cda43281c54a465391a54c4fc971)
(br 142
(k 7 11 0x49c585d8c0618604c673ae018c41481d786fdea3802df428c423afe50ae20f937cc600a3d7c58c6a61b9141781e2f7c550bf68a3aa575cff203904c62554c1f31ff1949e5f0e39229010ab3e2880514bf62a97c9e06f3eaff1c4f7c2020f9e53949)
(k 7 11 0xcb662ccbf62ce8ccb1507c8082a9fae278050155a91663a2ad08df1d055117c0e6f0a10fd88b2815810a6ac24be96833e73604cade0386092d36601dbcbe3780de2dbe8444a6cac22cd241bb0aa839df37da4651bb08ea88c94d0ea9a9232414752bcbdf75c6f8c84def611d0117)))
(br 149
(br 148
(k 7 10 0xbc1ac0f68893b102371109f4e76dbaa0ac3ba703205d66d151cb46214ee9c3c7246f1bb588b2d08391f499f064a329c4e240bfea54f421625f8666f7d8d245c045dc77460c845940456c5d86922b05)
(k 7 10 0xf65aaa3186417a7d730d24056fb0c0d829d89229c5f5ce43e9570c75857620b52518110523a484ff0fef5c5db56c13f5cb455a90aa5aee0fb3fae57836b60a777a018df0fcabe8c19651273f4e3690f161165e75d163016c5adc280f5e06038fa3dc596863859f39491f))
(k 7 12 0x3b420ed8b074f7307d240bc0b08131f1162a131d124e417e845c723dd447413124e47e042bc926272184dc391249f7ce24d78fe8aa80284cbd942a41fdaa8fa78424f5137711dabe3b57ca29205df06531390cb8b074f116f61cde82cc5e58fb980703053b)))
(br 108
(br 88
(k 7 12 0x5e2c45f9e2e3b46502efa5f664d7fe9628ff30c172f3ac172f6f76c0b684d2041f656fb108fd076c5841f0bb797b581fcc58c32530c3ffd6047e9bf4ff217d8e5ac128b87cbc1583e567d6deab032991ded07)
(k 7 10 0x5186f3b03257b09b8f8883683a2e6eed11a10e4408eb68a853038524b160fb6a389a3761837af1f008fd616baf371f1104b3205f2321aebc74ab0d75e6e1fd1fdf037dd7979bc0e8fec4baf3722437d97c783e5f8eb6855c2852b10a83fbe5ffaf073b03))
(br 128
(k 7 12 0x8a26576515fe0b8890abe360563aae03e2f1b519944c9fa03672260e8a82b310eab9bec64b30caae3e06dbc167d1719467c08ae1928250945ff4602b864a56077363e97b58d818ae1d8c827ce408065e3085d329a1db7b586b05dbcbdda2207f4deabc3a7)
(br 88
(k 7 12 0xdbdaca70705e06129879e0a819bf63ca6390369302f5f534e768d63583d7b2c5835d78d8de0ee3c1c3bbd1bf165325a906bdf65538faa94e538b81fb758723e176576a6819204e707a930c94544d769da4a22cda1bb5efad7520a928bfc35f595ee9186d6f6de06497b49f2ca0caa532c30640545f632da07ed2b0156d1d8c844a91945e4d996ba71d)
(k 6 8 0x23d4856b6256d2046511390110b0234e2e261537c07110314e760a61ffed01fb653711a11d))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch858 : ClosedState 0 238 (0x8010100c002000000000000000000000000, 0x120f2410480000000000000000000000000) :=
(br 82
(br 154
(br 157
(k 7 11 0x15f14570179686b6688862bedb56c34d3d5f643c5290afb29391a2ae1dfaa1c3279495886921864f903fcc46285a185196c6802d59464e8fb31979e80041fe325e2918b6262afe5da0bf151f602d620e7ff9b574b18a5a2f0974607f84ea33555e6aefdcf0a60ff14a8c27518866b9eafb021a55197b185e109e8576307d3df)
(br 149
(k 7 14 0x10fca6239248faa5334d35fc98a584905e2b0f9e064bfada7a25292c0bcd343f5d7351e9e0558a4fb0462b0f860aa8d2cc4059a6b24f90d35927c96c5fe08cac87e98c3815314b612921c43e8cd817c3b6e6cac3a0aac45597a7ecd32acbe6d2d5c2c9788db326d19e849af5282a0b2c9a70e6252a78490fe93c2b8aa8c21cbe6c2a9262961e9161587d892155ff85987232ddf)
(k 7 11 0xa6090f6ae18f1cf72c62a1cac2c9cbd81d5719b314e863cc69be53a19a835436880761291c44b4347c9bfc1aabb7fbc290d6c2bff2182924adb7e1443356d334f230c7fa0ea3039cb310ed3e985892a702a5a2598e78921ec685247420179bbe4b19a5f8a658a7cb315bf66efd5ff87ff1c6cc3fa18d6e03c68a86fb183824bdee946f9e81c5997ac82d948e4c45b1da7d34f)))
(br 161
(br 114
(k 6 11 0xdcd62443071e40907f50a46a4a8ff47909c4dac0a5fcdf7ca30cea3fd072109fe04baa568c7134462772bde82939014bafaadd844c149cbd97ab63a02652621d43a7)
(br 64
(k 6 9 0x6fbb8e15790d6c43ad95cd8678498c7fa16c755c1d0870eb6522a37d0c3210c7fa291c852435b02d75cd00ef8fa48862789ee243a18ff45b09ab83909e5845877f29a7)
(br 69
(k 7 11 0x37c020f1f37c74064df49124051fa0f1f0e97fc310755dbe560277bcfdfd90641b948f82de8cd9a3121ac1c091f290075b9b075a26eabc4812070247ca65fbaa148b7124e01d6ca7490b68fb1d47c6b07291fe87b1f15f6875bdf43)
(k 7 9 0x112560e370dc7fa1dcbfed93b08f970f5a183e308c4ac0751f20df0e12ce2d0743290523e6f8e83221ca47cbfe18896aedf2b6c8db01f6c2299eb670fd631cca8c3de880f1f37d6c5fa4b29438d))))
(br 147
(k 7 10 0x4321dbe5615ec87243164d30107a58c9a6a304f2f3d3c8adec742ce981e0781e9f9d315bdde82aef1adf42bb306fa62b0f12da6699a63fd14b8869a597ab81e07979ebc835cb34eccc276fe13c3202218780346491f)
(br 98
(k 7 13 0xaf37c96560a4c43a86007eee797efc280277629a23d2b95a144943190520025e539e0c4a4df2a14b5786a2f10e2f9d13f88c07ef93603d1fd2f29574b2b1240703a2fd1ad2e349903f3c2733f4df2872f294301d1be50e5e438a948872fdf0ac2b1d9b1da86930ab60cd315ea5cd8763d77d9)
(br 91
(br 189
(k 6 9 0xde1ea6837a76b13427f8860e086aff0737090f0bd9a0385e7a1e0525e6e929e2582aae2143cf5e41aa58192ffd7b644f850092f2901fe8497d186f0935433b)
(k 7 11 0x1c4259d661bc1212c241feceb33b05ba51524a7821dfca614158a5d4de5e538de3e86235bd5c50d39ecc8120e25e134ab30de861a90a123276124253c37838871a0496f2f71790c74e7b331e096b2761e90e6409264999b2b0979ea54c8a932929e1155f0a37cb68a560f53c966fa2e983e07f4dfb35b430fd5))
(br 175
(br 77
(k 7 10 0x991c5e4351c5e4006ae2cab79592f07b16791e70c84e5284e517b4daca4d38b0070c3b2ad5de69c3bad809eb1bfc37f8bca425bd9be1794ade7abec43870246a21e886aae326796e2feb6315)
(k 7 12 0x132b6190d35b01048022bed9e45992b2f0617f02564ec1a966792f46bfcc9090e0053256435b0335e00c290c7d241bc284c451b978531a1e8891c8030a0fb2f234090025f9992f8fcbe9a716228dc03861d81cbdcc9ebcd39da6f90e3437286353c3e8d42a5e07ca5bf1a02048c2192fc9462a30892326a760de324f3b18e092f71796d))
(br 182
(k 7 14 0x4dbb469a5834d852cbf216c96c26336490a1e59b2c5b3129ff0d744ec146339e8569c4ab81431a1f969ada58a15b1d0df23e5209e0f57db3f427abec3ed9cf69ef84f17e462b603fe794f005840ff8453b79592f16532184a47a9e4687fd861dbc9082b01074293143fe869f4e15dbe560647615b2599329e53964ed0c54259589e450fc29be16d3c02966fa2e983e0481fd355b430f07)
(k 7 10 0x34dae2cdf01115e429218526f2f5b88a0d6b69f9a1ea8a76b3a642132292f1aa188a67ad866143b6fec8a82f1f0d50c0907ebc5b43852f45719115fc451bb7d6f4c3c1d1dc6ff1495f2a1850f63a45d30a4f68743a7))))))))
(br 88
(br 64
(br 122
(k 7 12 0x10401171fc0755c4873ab1ab698c5f61a6326202cacf101c1652621fe45e2f0e165cc4315cd88639dec48c62fd3a205f632c30da32619480ed281fa63222747d5879e0c8beeac6d0a699ab3fc80187d16b5b14d0e0ecc83ba64a85e0e5205e245ff30cd652196620e10fa42b3fe83acb310b208becd48ba113)
(br 80
(k 7 9 0x64873d8268719310ac052e8539662b60f7bf5e3442c26df31730b6f61916c03e7b55ec32b218bf8e867f48becb1354539e21ddfb37a22d8e8f10be6c642fe6c5f7d2149967f3fcc385d1900429cd2ce5ad9895635df25)
(br 73
(k 7 11 0xdb0ae6c521e564fe3a69c4814cbe45ffcb6dbffc148285289cf318167c494c74c05b88312b015fdbc0b0b8ac961c3dc48d3259be905ff1921c171927e8520a19e1c8919cf3843231d35bd10751a951306bea26f4dac4f09f9a596bcf1335603b581e6bce1ec7c7b2527df)
(br 59
(k 7 11 0x294a98e02b1c06ac63d29bfa65d16ca49c0bedacd16785f7562e938c25b29070fe16de9ff43f8386317d939289e27d99847901312b01c170f75e7fd188624a2273c9b17df49c2171296662599e47b4f3feadd583698894ac293fb6c33ddff9614ee9fe436eeb6c5f6b60a774bf9188983e25df270f)
(k 7 10 0xf67a3b0a4269e9e5ee641e938120eba02662528909f7f4c1298825d1e93840bf494c40325fb273fc8bad84abddf04e0a438c9be7f134009fe45a7fd21c09e931d17321c7f0330e0cbf9fe7bc7f2d252b9b)))))
(br 59
(br 91
(k 7 11 0xdf1adbe761ac688637f3d8c67a1812d6da0494908f2991081279374195d3b024cf636f8928c27837928bede2339e12da2a3d6cc10b18eb63811a91a3df50f06fa7f59939166599d86a1e13ece3f7404872c7d60becd5bc1a93ecc297903f34356ff507)
(br 154
(br 157
(br 10
(k 6 9 0x1590d7e1bc0bf66f14c4632b17f80e1388bcf63a551827e83c9ca8622b6f8cf3749a5bd9d293033de5617042fa0fd8027fd4b09)
(k 7 11 0xc8b8aca3df1da2d074b1978a2ac1f296279e862314c4c517cb05faed0f62fd067157f2967fd87e82701ce79c5db14fe8072931e544b00e967fd5984b692a12c64d435390561237ec58c2584949020935070effb3295e466d2a7d5e880a5d09c2729071bc0e5d6d21))
(br 149
(k 7 11 0x7d27072334e064c60e272b04e0a0ff9e4ab1cbeac87230a9c61a502fd5b258c8e817db6849ce522a29cb2fa148aa7ec3115856518be43917fa7e4259883139258c8e86d150987f859ab06a5607fd16b20e39ca40c9a82fb070915d1)
(k 6 10 0xf67d37019877f6f0310cac8b72c07564642b2db3791e4d349815939ec0957eb660de05840a8bec0ad9b3fc8b0aca8f59324d4b56f20e3e9e45d15094f)))
(br 73
(k 7 11 0x7f614b05dc4191f6f4155b0761ff05df47d3c17294c20e334dd743c350b79e2e1bc3c140f13ca50f4781ec29fd0537e4307c057fe76f0701fde2799a1e6eed019617f05ff070f6f5d5fc8191d12c6f1db0e68612e83825646d03804a7eab5d3bfec5d0e2760ee9d9a9f963c8fa154fb305402b7ae86a76c20285c6f070df9a075d0f31)
(k 7 11 0x9ec458caaac4b3937d8b20e6c69c7c37d84c1681c3f9dfca3408d33bc70542473bd774962fb01de281950245a31464e767b6da1aca4290245f6da0b8f10f050d4a4356dab10c015903d8becb74c5b29f550c3c1cc5f6dab109ee652560e0054e0faf05a0e5953e99c80095b9852049a80e095d4315d1))))
(br 114
(br 73
(k 7 9 0x12ca427df03d2af20a43c1287f39b91244f380ef21389652893d7b03c05209e81e0e4abcd988937185872a0c341ef4a948ef0f358d61ffe7070b03d314f096620c43cd54b5b431363c8cac81605311d3b)
(k 7 12 0x4c2904b9fdf3b68388b1483e881aab0f74534139e8291fe8f6960e4a0991633cc4a41d040a41f449a37cf414e8839281ad986a160e833644a5437c9c94f68c6d00f1e10e5429070bd1003a26d0d41d8910c359ab3e6542d341c8163a0e82508520d46d45bf988742c6e0e3153c1ca1fe3a310b9525a7))
(br 89
(br 73
(k 6 8 0x14828e6a7e106a990b1ac1c29411a20713fca4159c14a7874297f37c5214bfe52ba2679ce29054b6d)
(k 7 11 0x7f002e7a2005cd3482138bf60096929d614a08abd120cc88203feda4b261380773d105ba29a14a080d4c45fe95ef0562ff2cd8b2a5a4b361e0d4640793c0262e61b52d560db860203e89a928a86d6b0049e43d10a41670942da2e4fd82e670a43214e7b6e8a684cb68e8a1c70f410a1cf033a27f9ef1b79ea16d25a7))
(k 7 13 0x398db9e05152568c008b986430ba70025aa33b4cf791ce320e6070c0454ef02fb076da7250059b0f02f5f4e0090cfe5b151cc03b987bea1e19e328600b98a8730c8090e9cc44a9fe45a07a95ef3fc8b5ea1e0cd3819618f25fb3fc8f25a027adb45497441329cf42062c0a1668f98bf50f0121610e2cdb034e0e826781475b6c08ce991b79c6d81ed33de40529f8405673d21)))))
(br 76
(br 172
(br 114
(k 7 9 0xa300e82a393041810f017d11042fe34eea5182ef1a7950851653e891653e8c7fc1d8c05cee04008761f025ea300fce05cef4484148589f2a2097a1d075fcc6160c66fb8518f446d291781a713)
(br 90
(k 7 13 0x4610a92471a7eb4983d492169e8401a30ed4651b242e070105c0f69604943c0742a5584ab7384103b88c20ff43f5807d105cec1b2620d1a3e4bc0b8083c3beb49873a5a4d0f7803a082e4d42ce24a1c49a50564c25a109401d9a32d)
(br 122
(k 7 12 0x5d3f30a520a413350ecbefe2cda1b49476099031a17ce185b43b412145c128c852b10962efc36c78979c5fa056fcda148984a09a342f9dfc3d44ca467a10a4bc0d70a2652099e9ae5ee90a42c392649928c83277c8c219252341b58494546ab58993ef9f4428c04bc010d2144a53b61b927a2278bcdb0224c043419f0c04250f24d3ca407ac9269e193b23)
(br 58
(k 6 8 0xa328e845f8a42e90f3bf898508d4f54c2fa306a7a829247ec3b932dd5f20384a4601d0614a4133684aba07e715)
(br 138
(k 6 10 0x93ce02dfc0123251b362468f79c07f3bf9b2d5d136802bd1b42c0bff343c961fe05293ce20d788b7ed92cd7a05feda163bf343c94ff25881480c08daf22a4688ba2b136a4947426fb)
(k 7 10 0x17d33803de15fa0093f22fd3b00435b45d778078bf42d9c496daf04c248fb687e428c5f23b49d901efaef1691a2e8ad8893196d0e58d49052932f15e711a52ef36946492da11ad42148a8520f4d411c694f3873969ed085eda927f925))))))
(br 154
(k 7 12 0xf2374aa58811501053663db2ca7b34f08f953598588a147039229a50c80b888d2903cd5461680f354b00766842f5081f46c67a1142c4ad78781e5a1ab5e2a04f8abda5494fdf0a41aa9829e78d1b68d2401f3649d54b28c8e848d02ff1fe464040e24f75a34e2a02cfff17f8eb6983bd96e00817f964069f65e2d02f03a6325181e1a2574d46b24e1248f937f8b4592f1f6361)
(br 148
(k 7 9 0xcb185419027161782cd307632102b0a22c874d05fc69b598c631534c2a9a066cd0434c644c698cb18fed3291877c85642d948c6292fc8c6e518dac69b18390817611ea683d9941a7)
(br 160
(k 7 11 0x27a3082d613ed3e9c268e635d390f385e2862c8405f7a2ee0bedce6aa1a78537ca7c91fd4f2ba62621482592f0b4834634c2d0a4102fc80b0f4d38c7952542c73f5a65a60e4c93f2388f5bef6429da090b18354107a9a21e718c44a558c16d60c968353b418549)
(k 7 11 0x7337db2fe1471620d393ece7e90b48a730e6de53a789e8a4fb637b01e7faf03f22ef305fe059050f5e92320b99fa4295e6ff1307682da6cabf441317e10c289bf93f4a109645bf7f1141737cb283e214dac0e6fa0ec83e0aa2c2c3c5849f8d7805dac4cdfe0045ca417d8351337f8cc280117bfa7364368762632774bd35b)))))
(br 70
(br 80
(br 154
(k 6 11 0x1d20c42f941d24ad8178480a58d117c84b158c89319097d2231fe8fa2f813109710e9e52dd98a3350b408ba0c4e6190935d14303a02519783ad1350d126a30d53f22f94a8a3591ddf)
(k 7 11 0x27bf5082a9c6c9b20a9624d78cf0910cd6141bceefcee05f203b25983f286623212c4b9b2d8285f92682606c9988020bed6c960a1465d435b0933b57e8b443b35915e78c8a3197484317d8879e2606a1f9195ba71d))
(br 86
(k 7 11 0x8177d309f9d3270e23b776fc282ff9794f0b120a5dc620ff502215acbc8da3224ac642fc8c5fc3167861d37f0860b17d82fb85448cd38e88510ad64287a8c5f60bf3e24646f9d804811d9e420c0978791224c4e77be420877e8f4c21465a7122174ca69d6ccf10dccaf1a21f0a43191f)
(br 78
(k 6 8 0x17e29ce25fa9cef94109db65a6977a28c9c5249364314b9b28f4d6c754a8079b314b64b29310079b87f8495b1252e044b296110aea077125)
(br 96
(k 7 10 0xb20c74dfc158ec090d31191b205e76824fd1462fb449bec6437d3fe622568c740cd1ece9ad8af731135ed9191f28c218d046a39519e431a622980919a3146022c4243cc40729a8d8434a3105465ee228cdfe188bdac075180f4f8d21df25)
(k 7 12 0x3c6a09407a5b44c45f65e524d82917d97c28711d97e4270e9364913ad98802009881a1e4a461daac1ac281bc24bc5f68529074108d569b017d938381e430077eacbc55f38764e12a1e4a12efd6ca486342686b7c166fc0d19e512ca4740a6342907da690446938a4856c0a634dfed0f234de950b092460292f097fc8121fd270125a3)))))
(br 64
(br 148
(k 7 12 0xcc3f4196f97e405b0864c44c0cc3f4192fc9be4a45b7c26622a0a4c6950121db5e9838981ef2d098c6337f4c4c84250024f9e503125015b6f85d1913155902a02d0adb7c1a974644cac5b07a20bda7fc63421bfbcac64a8840d53f28f97a86a10f581aced3e525442d6160ff4299514cdf0218bf88c2197e44fd943aa63ba0e16cdf24f0d459d3191703366994113a7)
(br 154
(k 7 11 0x231ce531a30856698acc315bffc842fda4ad87bcb421a6424f905f65621d565e2117055f4d2801eb67c3e8956a1e5496308238e7e883214d3a181fe61d8429009cfd11fe61dc4ac50b89422d810d4342918d0c5d19d12842d496885abf1750c5f7d20a6ad630e5f90cbf2f13c02b3c24bc870bf44314e59fe4bf6ef5b3102f21cf01f9c355333c318b41df15)
(k 7 11 0x16c0d6ef4fca1dc8492b74253b44a7873440bf442f4fff48becac53f2c4932064aba54c93e7440ce8c3a4b19be3b048763bb7c3c732b2f1cda68934f7c8474c49421bceedc710ec05adde9c4c490b84cd593e79449061d118a4d29ca4999e908417a72f401058ca4c38c6190ec0edb0643cbc1903ddd1239e2ce7be4211af307311ce6b1217a7131f)))
(br 58
(br 154
(k 7 12 0x258030e062c24b2fbf69d186a0a72c97a62091d085e27ec2fb0d0877c0c7d1ab37c1d64bc951788c1a4fdd1f28698bcc45c31df2708c012f49631666f927669e53a948f977859d6531d64c06dc14cbf67f9004b48c2dd1a4c5ffa566c953da592a92004347409dec3c1d01df2f15)
(k 7 11 0xaf399bed05ec2f0892ffd78528653f3aff44991add5fe264985c2f8908d258c50d18c673e58b45d4aaac0e5e2a29c4c3fdf8aa7eca71a6b209d383ed340d4ee8c31978a84315a74116c2a34efc038a88c632f7b5904e9cd32fc13e76997e412efc54e713317f211d))
(k 6 9 0x9fb14ca741af05c11a1a48424ec60625e0c909134fce0643d4e86260c824edf7494a71265215ef92f381484a8cbc3b519a828a8b6d35382594988f44b6125a19b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch912 : ClosedState 0 238 (0x8000100c002000000000000000000000000, 0x121f2410480000000000000000000000000) :=
(br 131
(br 88
(br 64
(br 154
(k 7 11 0xe637dcc3c39879780a4210ce117a79889dec0b87870ca8782e6668909385331d882b0d22fc21f2a3843c57ad340da694e9e0bf2452e653835c70befc5d63a020da622a0386863b1017d958c817d93e4f6622a5e06307c87b786ff03f59e6d5319e6daf51950913c3854dcc3c731cc9e565ea700f420e89e192b09150a3660f2137)
(br 148
(k 7 11 0x493fc83352df0980fd93e9c36039782609590b65d0914f122642ffb29c351900808feb27c978cb68489e0488464dd44e10a6011304ac8136d2124dc20246c01048c93e4bcc4ab00abe0adcc374a3981fb4e8f9174ab29c584c28ca84ac95233956db1263019e96d51214d)
(br 140
(k 6 9 0x1b013e6953c1349a68c9880f268d837d1498091393f44c65fc0ca49fc17fe9f21520f091927ed982137f832da064dfe6d1b6bfe5ff0649fae14d5b)
(br 144
(k 6 9 0xf3490ba6e565395609d1026a43513892cc15a79b9ec9ab63395fa2cd7f6cb7b0bace2d865b534c404b8452491506c93e629ccf15311b527c4538983352099b45fd2e189af)
(k 7 10 0x1c0a1d8f20e05692bc64a9015134f3541e9a56385bef61245fa320041fa5d0020fd2ea695d78f607aa41f20be9adea987bd1745270f8a4c17ec5fa7bdf02fd8bf4ac6770bd8098b985e45828ab1bfcab2f4f5d1b)))))
(br 94
(br 154
(k 7 13 0x67e59bfa2270be522fd898e290a74419dd17e8be598cbf962c60d22e1e4e05ce6d10f8b4d196325f0d232d349f2a2e1e960a4ab8b1b0ac31297301915057c42598c5c3fc3906a2bd6cf91d0109c3e979082e03f7843773decbcf1108a413fc2e8db6542045f66a210cf17d9a884bc290965f9e6d951509)
(br 73
(k 5 7 0x2f8a80f194beb1cc9c369a898da0bc1fa6d6f288152f5d09)
(k 7 11 0x12d0c051b13fa0081a128fb09effd6e61cd740a17d107227c70ba72270a8682ee1238a6db2a0b9740a6a4a80d732186f7496148171b0d7f4fd92a0d46c31735d028fe11c3d6c5f4534091d81227311fc4d09c5fa3b195b027c8c9880b195b4312a319c94e6367cad835151c84beb04801eb09818e793e44fd0967cb68c8e82a051b51)))
(br 59
(br 154
(k 7 11 0x3c0f8b09e1fd6960c832e60cd987d0ad5a7859f39a831733901573c7abf1073e7127569e6316025993c0f00b9938024f3843c17ea1c64688381e42288a2963ffca86f0f096872b190044fb3311527c84f5d7d13c4f3107bd848011d03dcccd47842a3660cff075d4f37)
(k 7 10 0xe4df6362ad3c158a83c05ccdb6592d0c5585602e627a3c2e5d1b09f9627d9a1e886393d580f07e81243071fc96625994f32ffb6f09c6a0a8253d32ba420480fd0c75227a3c0a365ffaf063078f03f4ac1d0241f22d80e0f94f4ca18194e28c64048bee9c7425812323b1e12c598c808e83f400427e848c8eae801a5c58dc4e0a0d57f4b5b0b237dad83a5643191751))
(br 69
(br 154
(k 7 10 0x1cc074540407f407ac0ab6848c802cb0df73e10f00e8a80f583e8af5848cf3896598163228d384a180841534b101eb14ea3b114ef72b16be1ce544d3987962424a84d39abe40f3d81a327)
(k 7 13 0x56e61b1b412e143043a7368585c0a0aae80dbbe79c13dfed3239f095815b786d7c398af382e935e53a650f45342947752961b14eda17fc735e0981d0ba7c81dcf27c958c81319538338ca58249f29943510325ff06d492ffd791e34864743656598ba9a01c3b4f3286060e628a183f4ba6ff04e0ace3c827020281bed2c57ac261ff6d21))
(br 44
(k 7 11 0xa328c48122895207fc559f3478e0031251a5854dec492d3f69a03d2c94138ca8868e651e8832cc50c2c9e5487a6952239b4654407a681e9629c2c9e0f0925951464b2787836f581f46debe1d6dade5d0921)
(k 7 12 0x9c272504e4a9fb2540cac73508269cb1136568c09068124204834092101c03269465409212ffd7800b9874c4012585d214f4d13d44ac0ea5803fec424641ed09753c94eb2e8bea7291468d0c7fa09cac3ac941c54078349c122e84e096deb21e7))))))
(br 144
(br 94
(k 7 13 0x109e412adb66a213a9828d8b68148c53948980a060153c0285d6cec12b6d386ff166a25e12b46a2da327ff09024728e92805427747574316f9ba231d057b02e0a82bc80a5d096653c06425640a9282a0a4f91d4b0abb3050abb30517f84b4e02db41704816049e41f6a63fb1ec2f965f06cd234e5d9988da79338b32cc7fa6596613020fb51194d)
(br 82
(br 108
(k 6 9 0x249a6a0d534461a88c3b2f0916e1216112424f4b0b76213aada55821092f118578ff6cc89bd0e83a05a68511fe8eecc1f6993505)
(br 98
(k 6 8 0x5e0d6cf3484310640931590746eb44a4c45fe2a2c8329a1788ece8c05ef6b63a1a87fa29471b)
(k 7 10 0xb301edc5f230940fd2f05d372fd80e2b1746dec323544d2e3d94d38160ec160fb350f6b6136fd987bb35f4c908e8310b0568f90df2f36d1d66a03db82a464c944bd1ecc25224bf61be5b42304aea5e8e9e29c6ad3c48992c1dc4ad84b1514e2fbe51fe80b8f28974350546a8f937f93207e894bca76d291d09)))
(br 148
(k 7 11 0x464481211a4b6d184d8901fa357909611a6b68961fe8bc25a7ec8e2e8ce7396c42583b95cf363db94971615fa0c8befa4b64b6d09151247603cd8494b82819694cf2c2b185101fa434e1120fb158c88951224869db439988ba590d8c81aa67c4846d89a78513)
(k 7 10 0xc91cdf24909715310541911a4849660ca6d182851188329b4604907d9a89ad2468e22d4e127911d12e6261248c05630e62bf16f94f12270b7a0319b0622a8e5fc849e62c0dc2c55cc0b3e715473105614024c4544da36d0525))))
(br 116
(k 7 13 0x3f96c56943783f57c2e898d85c0186dec5f81bf80980d753c6a1ec6e05d2a7d98154f5f18c5992afcc908e8036262bc1f68515318b2cd325f211d0da2a63069b311cafde10f06e014703c022a63164ae631897330758c8c2309b7e3992b6801592f99d18febd146be4f28d64740c1401e4803bf16f64e6da097460311df9cc03ccc8c6c140ed198c23331749)
(br 137
(br 148
(br 145
(k 6 11 0x6c5b05802ce02c2402b2960263c0549f2810feb2ecc0a80c590d898491e02d987e55e258047f4784998bf40b00811f799d99896602808060a99815332cdfcb2da12cfd19)
(br 82
(k 7 12 0x3fabc55ca027941c97febc2d8ba962a01feb3cb7e0499b3f4192c93c33a583fcc404f2827f58a84b0dfe322a5ffaf0d475093305d09198517e8a1853d06c0cd67d40bb74b05b27d86fbcda2fd0a0e8f94f29092af19c6f31bf4b0375e2bdec335b7fd8da629e9ff)
(k 7 11 0x6d0913eca722c6ebc4b029e6337e0460a02369bc24cc01007f998c93ecc0550943163306f4b2d82a9c5d196d0907d836028c85d0d8c8bf44f290123214eb69e525f906c3dada78133f88c2464c61405f380b4b4913c6d0b23e409e5262de3fb090162fc9ff6b24fb321)))
(k 7 11 0xcde85f9e666da32a219af405a584b33197f0501edef212cb3278c4098480fd14b7f1933096b305009f36f0cd2de56c5c21447af796915e0a791a616f40151c92d217f96fe9607520142426249c807ea79243cea97404a783f43505af0c42783f45b05af37d81cea96ebd7a124bf63c927bcc6140c3b85c174f090461217792484b00c5946122305331b))
(br 95
(k 7 10 0x154214262e672108140c18c5853a1390023fd031d07e8134d8e84750885cc92726a25cc43a4f26417ea64e439a16305c2edeb98a713e5e8499211d130394ba7d08140e145d17452d9a64740309c4d3c849209a964e2ae2c9527030533)
(br 172
(br 67
(k 7 11 0x9ef1b00427ca88a37ada012fe3ba68f24f951014537081f2e6022381e0f91b33124e6721de361e1fc3de40581f20fe8b21202e64a479441633944590d5b44be10b1fd8ce1ca88f24d0d5b44d04a8c7924827d7842f2c0ac799d7c591668409f22a660a164bc6da3538a6233309011d)
(br 70
(k 6 10 0x953c5c528597c03a84245b030244d3c1f49564e57f4b1d00c0bf52c14b60ed3bb82b13c4c740b2573)
(br 92
(k 5 6 0xe2312ab707d8a805151248ccc0284f05251b03)
(k 7 11 0x1024f00c8425a14742300ff73798429b05153304f1b0e8281848460e8e40482998a83606f21e454131701217c55e48c1fa558283c8e898240508de412067f90def2b3046cb0959a88054d0107d92609896147207425732ac420a2a1cc1fa1723330242f8ebc9242f8d828197f78054b0cc9ee62875401bf02dcc05bf8ac3fa580e9f0fd7b1d67))))
(k 7 11 0x2a524f206d24f20c8bf23b0a06ccc991d2102e1e0474b11c6dfc3de40da7ff191b859194b0b01232023a4a12c0937d813b26a02b840599d11c8377a01404528ba580937f8928e36660a61f1605bf86399a103de4190b8ab0f4b052502c190112c93299984931a3e4a7f585991d4d)))))))
(br 132
(br 148
(br 137
(br 171
(k 7 10 0x10a07a06d6032aff75790f4460aba9083e583d1edd7d41ee5909a6bf92f46580f4c6580f4c5fa325f904d5e05e9a8d98afd14efb5e3ea588b411045f9851ca856b1d4f4d303a14a40ded8400ded841882803cb791901)
(k 7 12 0x482889a1443a605bf10a2603f4136d21028c85fe2cccb32c7face32024fa32e2308c2e1d30f4642c3ca8ad8cb16be80187e5ed9c28a3ec51cb0b019fae9e5865852dfc00dec157f0128203890b1ec7b69adb0869b6a144c66334e0060980c3fa120de8f671fd9851f6d659db9de71191b))
(br 95
(k 7 12 0x6c6f05bd30329c4ecde42d9a51664106841c2d72e21d3037f01fa7959021cb5b1c8ff4216cffa6074e02932359a90998583927ec3903ed341319c2845bf01464395acbc89977b035901)
(br 151
(k 5 9 0x1b8a729cbca7815f6f00907e899fc2972d12b630bf842334e1601832b2a701)
(k 7 12 0x1328a14e6ff339ff6421fd4f0a824d0b0a45f926808215e4128f90b2f20487b151ef944e9f2c2c4d14c17eeeb6ca2164b010a25b25b780bf5653496021be4a7cb0cd4f6e0e7aa02b21652620f74e1622614a2023780550ac8087b010a1dd03f4de823d9fcc47f0af13d31951a70b81069bf8b2f74e162d82dbc2cd66fc1d27fd97e45fbb3597b012961))))
(br 138
(k 7 11 0x17e400514bf2e24b869212709cd1133903c198f7a2260f9132953d89c3c280f4503c4207a0b784204a085b8de80fdf389320f38837bede1ee1433448f7be9a023e388570a14764710b0123205414ac04cc00bd8166c8081cd919a7e43313c56f842abedec54e4cb388334d02fd330b011f31)
(br 113
(br 137
(k 7 11 0x5907c9fe2d2c1e633deaf69169bc0383c4c45b31048efe72b600acc39e8545fca729ecc477f3914f42205674e270b7a2c80a320b5420507ca580ad906cb2c5b3bd01fa37c813e9e8916369bfc7fbe6478591b07e8b6cd6c050131e366989bd30721e15146992f2c69b32d7f03)
(br 95
(k 7 11 0x5394f421f03f2e538994f42722350a4e10b0e8556078362b012641b01bd03c0f891f07c8a653cc84e139887c3fccd13e8d607e8d337fa261d6c0ac9d3f2a10298d98113eacb6b0b53116cc2d22cc85585e98850b270f7f03)
(k 6 11 0x104b4a1269b2fe8a7229ce4108374e270b7a1572e8e131f28402c9f95129c06f5b43e3fa84e43d802028adf81685a1ded7e561bebd7e02958d8187f031f2931)))
(br 98
(br 94
(k 7 10 0x6a06470e38a4e5e90e1ee2b7efc34404ec7a325f918a87270d801970a8c9887a1bf36577e1e8c8df47034033d27bd00c522587bb20b8340f3d192703207d808a98a68461a8181af7c9fa068e1b68c1da586c0ca445178f41ea6b4f140ce28bec1174e8c2f23970ec5e739e85c01cdb9c652c9c2f157f)
(k 7 11 0x712fc9be51bf0c8a30d6fa68761d8a3e511e5dc765fc1b0a4df272b004271b24f1a7a9a13e58a0465ffbfdf0a3bfdf4dbd00c97fceebc0d86a96761865ff3fc84be66ca52c4bdf45bf05f05e8fd0be3f24f7fbe561d8f419d1d97f03))
(k 7 12 0x6e4a8266e288dca17501017a7054271666005d40ca4c40104ff1ba55bc1f012901e1f19b7833870181611a626184ec1e6f34dc4539ddeb688f0714c1fa3641c5b0d83f74403c787f450b1841fa0164f92dece89d8450b06cc4275b29030da2645938020083f4541b29c13170d989480fd0a9d5c495042b59b465440b03f46f937f96f16260c8320fd153b33b3)))))
(br 134
(br 116
(br 108
(k 7 11 0x1bedb47591b1857e78b401318b02f9016d152525cda8b1f21ce60b65c7c3534862c6b64c84e1f0be72427eca827e93887611fe109c1ef3eae287a1cc5f202624a7208e2c87348b4572e1899e35d88e56d8c46affc59baa347ad209b4a1f99952533)
(k 6 11 0x4bc68cc3919b187f25150e59733f5fd12449a6ff1f903974dacbfe1c8ad7b2efe1ff0a831b4f34bc6716060086c13654843858b4a31158b2573))
(br 95
(br 108
(k 7 11 0x18c26dfea4314b134d6846350c28c62689a5b926b12faa821cd14d61cf9cb4826239f555e308678462659ab326480e28013fc0a2929c8a6631461a8589724459a98dac02da66504e47c12ad672c6075850d49d846b99211cc681293e787ffe289ab64b05a303f2e1ae14d46b00416171ccb44f25cf275333)
(br 138
(k 5 7 0x63bd8506c45bd042a30b00989c8a3159391c07e899476b3933)
(k 7 12 0x28ccc06228270b00345c3990becac2f0a890694ad19991a33034481695ccc2a682b850389b04b9b992b270306cbd16c5311c1dfc0e5e84698190a37fb4cfe018e47f60e4b97403d350b087f7d1360a0183d287e64853c1581813f7e79ea6259a44b9903331920b664bc0e24a106c1d53ff32560626c0c27938d54cce14132072efe1a8d60663333979)))
(br 137
(br 108
(k 5 9 0x32826337259e42d0103202338c52ccc1ad5a8c0b0327f3541391f)
(k 7 13 0x116c1bbd8906d1cbd0cd1c0718417c8c8098830e381d1c033a3e77b12fe0a00d1c96047af0ddea0836074200d6c471b19848033fde8060ab4d27c31216c7bbd107cdc36620b081b7b0fb4c1ce4698d35b071a796d561cd4b214f196ce3cf2d66d2070a3fba69e193481cbbf839310c44fcd0e5fd6c54258199b31031b01b019b03105150140d2c7f393379))
(br 151
(br 46
(k 7 10 0x5f201132d61bd841583cc86d428385bf8286e06494094c586cc052437cc8cd070b09417999880b982e3842efe2b003cda5b30701b07190f8134a0fd02b099311c8ca6249c8072106c5612066e9e4c83f8fc98241c0482812664609ccd4c310c4e41cc9856536184928564b09cc4cc544517a3639f30d2d3393106d2c892b0379)
(br 53
(k 7 10 0x6f00e0a34924136603f40abf83b9858cd0c984941985f2092498d98330c98862a50c92b9808a60900fb428637b34a3e54c134a528129202f2124ba4a2f614cd04b2ccdb325a5104078501c9415928cd9fa1a4945fa322487925331f4f)
(br 39
(k 7 11 0xb755329403f42cc58402eea12026141c2c3a85806cc14009ba493266812ea0e5fc1c2c02e607c5c709432e1c90bf8ac66d2d98380d838c87c6683d283f40500e0aa12b142063611a49ba78e5258a86222966620bd292c28251900f420496c54c5b43e0b33109150b3a54fd84e2aa6664c82a0aa7ed2c7f1594a15a7a5869b3319b0379)
(k 5 7 0x121649012161889405cc01106643d998947b8553066fa2f0979))))
(br 67
(br 172
(k 6 9 0x202a7501330dc170b7f050bc1692314945f315441fa10e75334d128084d27f84a0e518120ac0998085b980e5f2142aa6090a2125f00827955300acf2704e9f935153379)
(k 7 9 0x2511c1fa0127ff2b0b45c2c03f4020a9a0b4172595144dd240485802bd05c024a4a998613a808dc253412b09129a048124ca6ca85a48a1090949b4bc98554cf507d7c120b075d5250fcca089a13ac52aa612c9c05351533797d))
(br 108
(k 7 11 0x5f2020d414a603531b30115016841b979660272b62595e0593ff34372f052d9c3c28b8360c61c6a8622f9c904a587f431384622f915eb60c4561c26cc04943792a0bbf85d28169605fe4a12c3fa62026628c72de0102e16fe4f1f)
(k 7 10 0x7f0cc6c4706cc415853685b1733b3055a61b18c8416e6c72ef92f8b6853c3f8624f9150844f2b0ae16f4188a84212ebc622ada3f85c0fff670ea92b85250a5009fc174d27a30024e46188d40041f6253127153305)))))))
(br 135
(br 88
(br 94
(br 119
(k 5 9 0x9c127a826c758938e5ac1c80b13931ec524fea0ae38686b13e3ca81e3adbd7c290921)
(k 7 11 0x708ac949e730d45c398969c268786a07ec242c5dbc130356b0ba7052359ecc5cc1c80febe81f3564a3a0202d840ff8172a1e01178d13c4f250991a85b580fab1082b78621d0105a521342cd45cf40c9a8939921168092d8587c3a02465264ada0512b4a07f6166a090352539011779))
(br 119
(br 122
(k 7 11 0x6a3e4306415bfbcc2ea45103e45f7f252a461251441fdd3ff1c07a1aa462078f8941f20430b0f9535aca68d31f0ac160ac5fab601f21f8a4a9e09fc22893cadfc01af135964f0d1072b013173)
(k 7 10 0x1a9d61cc94a454a69ccd49c9325835a516d4d08f225874e69e0e02e4e9a12a1fda68bcd878a52893c3983efe6a1796144ce564399dbd7c02c5686174d0f2133c2103f5803a08133107ca94848026284dcd534231d35520641917f808e8189580801310b733515))
(br 89
(br 122
(k 6 8 0x1cc063c0d5cd441f0aea5fc2c79268fe18e2a78b8bf50bf8a207c932fef21f4efdd10da4fd2cbfa68af9528013eb5cc8a3260ba4c0fc5a14f25)
(br 108
(k 6 8 0x7c9fa823bdc2fe4ade07f931250d6621d0ac77eed94495cc04258cf1a93e8a84945c2d0958a1d084dc0117a5a9)
(k 7 11 0x358736b370a7ac1c1cc02ffd78c2d584a1d39847a516d4d084d170f2fe4da9005cc9c1fca45c00b98954d179b0f01493f43a737f6f04a0e98e574b335212c13f4dfe4a8a5b5fd841e2e420dac7250ff80380b985b53d600494204f2023c96e781facd41e4d4048207ab15)))
(br 69
(br 113
(k 6 9 0x43fd4938da2f82908310647fa1609456023a2a1b5364a2a44b4a2e9200f900d48581601170abcb0b0cb07c858be9a3fd1bc9b8e5582a1fd0125a7)
(k 7 12 0x28807ca1c54947b14ed61662e606d2517f8a9247405c943c1fc7fa22c945d240cb6fcd3b3e41f22493a681fd8fe316ba7730b9509c011d0688a98808a70c4545f26b0c4242dcc1ca7084a9255fd245383e421274d29dcc2c02398e60f91cc8418effdab6f4d0f3d))
(br 64
(br 146
(k 6 12 0x1e409c1cff3dee133d28025a04816c2992101c1d01074dc541ea6800859580e6d1779a70842a13a84f4999549)
(k 7 11 0x3e095e2620dc94ac1fcac94e6269cd0c2e9c059888218858f842c71d0561e3f85b981e3f87e54e14a2fb43a4dfcac95bc4f0494dc3958560ae1f45275e0560f36490a98b984a04a8f92b04d6454923a021349402e9de4954900fca92a48162b79d1871240583d7f21e5c4ffafe059e534011d5b0a14fa7130b101c673c03cdff2ac642778f26ffa79317))
(k 5 8 0x73008cda92100f90b02cf41af840131254f02c43548392a0587fa0e4af2208c5310b73a7))))))
(br 95
(br 148
(k 6 9 0x294d30ac92d350b0869f7cb8b6560e9e34e1403142a5039b2b0e44692d0a48a53901998084da505637ed28082b7d4599)
(br 138
(k 6 8 0x14ef614e164fb03efd1447428c522a49c92835a28581c12b782141450f1f01ac4f2c2cd4050f2ac6b390133)
(br 153
(k 6 9 0x1ce2d081cd0f0858ac990cdfc992beca507ead892a5698c93243fd9b03a1314510a509c928c7a569998b86b0b1a61e3782e648499491f)
(k 7 11 0xb879280666428cc9905ac299a92581bf83e3323542509a9020728252421e1988a72a1997f03507fa288ede0e5be643d63664a10e41fd99c69a85a6a483192d281f0b03e168a12a843313cb3500853a69283842ff07c9fc969c3ebfa2807ff280f96b1f0b9979))))
(br 144
(br 148
(k 0 0 0x0)
(br 138
(k 5 8 0x6f18a2a1891c1c2c539960f048985809e58242de4cc03818a39a8f63129130b1f)
(k 7 10 0x4c9440cdac4e54996f0061507c381fd82c3cd41fa01f9a078581fab66285c941411734338183cdc616f0fe803cb04a641a87fa072a6f04b4e147340b12d385ca4bf2d817852529c7d3ff1a9a9202d3404a641f24a044c385898168f4e2658d247c453389f90a80ff3580a2b961a848582615993379)))
(br 151
(br 113
(k 6 10 0x62032948c2b00c2e1406858485a068de6623a55f004b587f412be86a95147f53bd812bea3d14ae640b8a50fe81f24aea098543417f74fad62281d47fd28285c0c4fa8f92f87f40f9252301)
(k 7 12 0x7c07c627fd0ff85f22e9e2bfc240309e84174f0c5cc2bfdcedc1c736f06b0b19824a28926216192573032b22fc91e17310560e063a023a83427b082e0b0f2108421eb01d8e7300e42eb6e9481f0f810cb09071fea08094939874361407b9806920380907174fb737))
(br 165
(k 7 12 0x26817549ba482e1597c1fa01336561519808e82b0311a4a331703c0fd02a683e214958b5211a845d242b02c2340e424927db78f83e256284a962e9e0ac1fa042178d5f6f29465ad98808e9480ba10057f268bad813908320f9b171434e1b6845c50d387f524054d142160c92c5d3c944f0e5247c0a83f452afb78286a66cac296a45fe591504a62a549011d81)
(br 172
(br 60
(br 138
(k 6 9 0x1d5f07e9581e8a0d6665621c1e8a4a026997e8a03c025a1ac9e265604dad14cc038d307cb04a28f80abcc980564de72c150127d81501c5250b)
(k 7 13 0xa7953781e0fd0a78b3f8a71f12c98486994e2f903450bd0a78a55f8724fba10466602dfc945c2d2fd1f905fb01f4e9e8434c2c1dfc0c5f8266f98b7985afe6614684d323e5fc951404ccc4f199be62c19c5f98d3a74b813092f99bf8fbc80b27d8026fed08037e17dbc7c5f81a9c2d11c3fa4a8a92278566f0ad6496f22588f93ea956c11f3decb2559011d))
(k 7 10 0x1582404740969c2d2404a56455f07e8074a826128a28d38584a0943f60951fe1fd09606840703e4339587f5ac330901730be1fda299c1d07f68aa2288134fc85fe12bde581ca1090b05c12a287f41902a16660930b17f8a92b9893151d0179))
(k 6 11 0xcc2c0485a692412808e8664289a0b44c465f93f99a281085a59147c2b109329a3a004d4074d454cca1090021a8583e4994d472579)))))))
(br 138
(br 88
(br 91
(k 6 9 0x4c0ebd82ade0fd2346e178546edf320acdd660bc24cb74bdb78782607e8a12b370dc0e8aa1b7a88d64586f0940839a9323d2241e143507e86bdb2a43afe1a84c6b37518d0b)
(br 119
(k 7 10 0x27804acffa3798a9e3d4cb433504859087b4f06a5602278cec64bfd8a4706aa62b9616620f70ede3861d52658e83e31430b0de129e0e82a2fd2be1c21f2d4cc405340e8c82fca898dcacc5432f4725e95c382637008bfd09a3fb01fda6a183fc95cb350b3151)
(k 7 13 0x6f12ba24ac2c58de0121d46a4289b8a2de158084f21c3cdc4d28b78511d2051a373101d56d05365a3c04c41c9519a1465bd5b6a61ff17a31f10132a664ac28431abfd1fd0ad3a90a31a3f83b967a10d1396708c7450a18a8ca9a8548fe6acf91e289d3d14d19c89d385c910a6e2f7c4315ea1ccc4cb5c2ca86e02fb1495b589c6b6885319a6857f31070b)))
(br 172
(br 161
(br 189
(k 7 10 0x9a1f94700fc89f992a8b0a4298c2a01ff0a263a1e26a06bba0ff29130a64c5334c1c1a87e486da8e3e0a4541a8a44db449a988e01feda5226d666698ea07e8ff411d8ad7a70211c040becd54226750d007fb148ad626523d847a5751174235133d39)
(k 7 9 0x33b85143a55b34a427d9aad9a0be43a7b537100e9589c291c68acdd4478b03c4fb313393d19c09c28e90a3e0041fa0f59e14e4093599b182a09b581e013904c3a52368263a11c4c136d334351))
(k 7 10 0xbe40fd479b442898e81d2783f4cc4f19c9e0f070e2b301fe3d677907a08715f334beb30be738a9e0fd7b09e2783f2c1c0f07472f282338cebe0e7153c1fa8a0242a3fb01fa8a1cc38da2283ac84d158fec07ea2815838560fd1fd80fd45590d60fd078ae1ca4197101))
(br 144
(k 6 10 0x349122625417122a5351db43d8a87b8b0e10fc865aa16da263a074c385816f712265e9b51c7c37b5856471497a2b08e5f9c56d0b33)
(br 151
(k 7 10 0x3307b0b39bd00f7b24de82fd148e97a0f2737a0fd3fe8394502c0bd1bd0e97e6141d0f4da0e83c780e1609ebef62913c741fa4200f39af7b10a728a23881f324c2837d2af859bdf48794a16737a5997d320b1d41)
(k 6 9 0x7e85f6264909eea03f40f41133908fb3189907c9322fd13853cc0bf102d1f6723a0d452264700fd7b14c2c02e65ac1f2265ac930e723e2788a6f990d41399073328fb43858420fd33)))))
(br 148
(br 165
(k 7 11 0x6b7d3d9a7663d8f766ea1ef947d130901fd9f74c64f602083e233a30263dd3ee146c1718fc417330d66a0f8dc293ec9500389cb070a2ae0fdd35b0afa60fde88f5101a92840ff3e87b07f87f1f3d93ecaf07f6fe8f937f813f4b23337cabc247f1f6d2255e1a848b2f7c2164fe633106b6603a780e12065994209750c6132aa21ff94318b89f63fd13f4e53321d30b)
(k 7 10 0xdf20df26aa309164cb311f009598925c3531a244f2dec2c0fedec59bd1670a025ac0fdd35b1b0fe1667ad83d90f38137f0164fb7b85a10ef8fbd01fab6360b32fcbd8132fc8c5fc2c254263c35bd83df3b307e803090b5bd34f024670b3511304859a8576d1b4426fb578da862b884ce8c5b1b08439230e50ac6109b5120176642720d486144c0b64fd19bfec844a83f4890b5157d319))
(br 153
(k 7 10 0x18a622248907bd004c63c42de806393107e81b02dec0a7155f4cc50c0c4a41fa2b91c1c317108e6208d131e3638405c595cc56f4dac18f387f98f0c42e4c7c085adfc3e2b8241fd8088b108135ffd09ce981f91980b21d31f3117)
(k 7 11 0x1911ef406184a25eaf523482e661442cc4a32a5a6f50c219886b350896b8f0b97ab8d82a484bd5c1a8825e86060d85c040d18703bd11e82316903c6fccfe3e9279a3c820f6f3cb071e3e6823e34c3fe62e34d5c699c95c009c998b8c956350338a620b998d23e3d8f6d235598afe77a860997a47ecc40c31479042eae07af4d203c0fcc894781fa1fd1f1b79))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1009 : ClosedState 0 238 (0x100c002000000000000000000000000, 0x920f2410480000000000000000000000000) :=
(br 145
(br 131
(br 144
(br 148
(br 98
(k 6 9 0x47aa0c9ee0fead9477e5fa3e524574286d194916c15193327c8013313ec8b1e4bf8b0a91d185b1502a1266bab20b766af2303ffac97fa4612371b)
(br 154
(k 6 9 0x8cc66181ffd9a58a86e00c0c69c7fe2b6696426f98cdf030066a25b6897ca2a1230d6c0b4b57)
(br 162
(k 7 11 0x4cc65fe843b605fe2b2d004012b5383f415c4cac248a826a75727cb69a827cd8801e50150993e5b4d42c166cd2cb41501896ae0fda3026b307e8d859e38a84c130cc059aaecdf62a03091b403ed4f0a261a81c48518bee24032d92c541abbec35dd13575d)
(k 6 11 0x6a8cf150df256490fc817f8bf456afb3542b07e912bb7e2241fa360616b18ba07e896aa258f18513017ca121b44c3503890cf6d1357d5a7))))
(br 94
(br 98
(k 7 12 0x15ecc652c1380ff9aa38888c4947ea14173552d5d6c01ef8354b00a3de859a5df96c2d8bf68707daa82a26a3b7c0483ed24642308eb6df37d9861a8487fcc31392a35054bc24a6eebc118460fb35519e6bb1e69a0fb12ac8b65792c973400a38d835471489e460524e23b34b28d0fb1a88c24024f931)
(k 7 11 0x2ce9c6d02ecc9521004194b8112d3ca70c9742e9aae0b97402e9db45385bcd742e9a27ec310b8979453a9f65eba188644a0a7ce9db6cc5394b7c191755090b409f2da622596c585a176302b6d0b0b3954b2d0bf22bd18b8c9864b257900c037502c2e2db149))
(br 88
(k 7 12 0x4bb3146b6f711697678e53975460d0112a7926d1b9d4c0dca8874d0d134a70ffc4de91361f44a71353019064ffa8f2f2982f176657a78569ab70a18a3c268df632a712a9807daec654e054659ea7530654e250d0943603f69e2ebc0b24896491b4240b6602aa8cb07d8cb07d8c8050bbb4d5b35)
(br 82
(k 6 9 0x16c5d1b4ba9a0166f979b6d98491e0d836620635f664b161be3fd4d0c41b3512c622b66b60a035b32f06bba7997a3f63d1645de82ec326a16da28c8c1935055b49)
(k 7 9 0x928e11c47877924cb8438aa48c84b0c51c54249a8880fd0548c24d8854d68c144cb18f2264594c791306a2224a268c15b6f44585fcc5d994e6d55090625515790a3119bf56c1a8501547bb1461bb3318b0525)))))
(br 134
(k 7 10 0x5c1405250ee0a0146524cc4d146669202587190d99bc88e85125b42709c8ca6661222c0633e5055b40cb6a48090d0181b2501c587f02fb2727c8c86ccc1444c405e66946e0aa14178a8184a428b99848026c4442d233349df)
(br 119
(br 148
(br 116
(k 6 9 0x781f5e32006335efe023b31b3301819351321019e735064012ff819155d084d4455c2580444112305)
(br 137
(k 6 10 0x19022362068d2633de0950fcafcdf215c66bcd44c0b02a321b0c432fe0544512a1a7b307a58357f07e190202d980cd5c9f2321fd01)
(k 7 12 0x2783c2b30c94b54e1663ff4782b3e15ae9a80346326183379028c81f9538011530c4b215093e4164a0529081b3a302c0aa584ecc84e5051114eb60024f9c32505d13351e297464ac98cab9898615c642b81f6398981186ae7b83ec732be62bc6c2bd780464a74b0b044b6570555)))
(k 7 11 0xaa154cd420c8a40732a67e6aa259dbc827c5bf98c01fe296c6b625025f14b0949c2b1319571700c07bc9d8f302b6aa93eaf067af89f30645c4f8694c9f873cd54ac0f1d807ca8eebc652d5ea4a1044032304d0108e661881d988c5828524aaa84bb33b791b))
(br 99
(br 116
(k 6 10 0xfe010562cd2c6e4a3a42588322a119986c2e921162a3322cc631998e89f0623659cf90a323a2b9e172509)
(k 7 10 0x17e3a1b03186f20a82c2494396cc748b0dcda06121ca336225c64543692097944abbb68073e0ba4c3888331b8132a46048999ee51501fd10b686c2fa20927225424cf94098b86a3ada22aa0b52c02ccc74d4390dc74090b1e5526a8eb68160ceccd41199848bdf83a248159f096d013b))
(br 94
(br 154
(k 7 13 0x466f8482bf845b3f7c242100222520b661ff4469e1fcaa121573d5e9c0c828622544613bf66028c5be9e5517064726a84f9194b05b35498a82923032da08ca44b57cfb10d40907f8cf299302574549f219c2296162edde125b1de17e8b129d547d83f2960a6202ff1502e1aa8020a4441403507f91d9a5909665913eec67a59de366223cbc178becd5260882fdef1b1909df1d)
(br 174
(br 137
(k 6 8 0x65743cc2c5e9ffecd2c140d4240d0111828d81ac78c82aba0656c01f281fff2ea8b1e50ae5a5828e857829665905bfa58f2131fd2c164368c9323091917)
(k 7 10 0xb33ffa5828af051b0f272cf02eff16a70e5092309e8c14174380d4e12cd41d0d8a8274ba305290063a0b8492425b94742e0a22620280ac78c813048cae8960a3a13e2cc6050e417f988161a8884e39817f191755))
(k 7 13 0xe9241b79074aa49035618c8eabe787f53804d5c1f627c989546475b4090655d7402c4f91931025545c0ed2eccd52b83bb6814ed6c136f80a8d446cc166203fa96c73285a0549f2da05353b1901605990c40ba74b016da5d1fc146554759c054c49a0a0257403ec444d23051b0054b5b14e96aa05815575d03cb26ab7c624f905191d01)))
(br 79
(k 7 13 0x17e3a031a74b0df54096f832633e3ada02209b337d340c0f0d59fb15901e5919df2a8192c93e4c4741423828459b83908794dc7684121382845849e422f3c54749f25203a0a1261bc8698803e53681760fb178a8ef28493e1b05df27c5a2982f16394f5525)
(k 7 12 0xdf0901f8600ff151d19570320c858e8df0925e502515550199fa927d86589ce73f884d3117d8a8c8eab94e09a2aae0b1949092ae39c93d62a758342c25b4a702aab4207464560bc446d5c2b05437ce27095d06c4589cefb11813282a110d0728e9880637ba0455e068c1522c4411032f05)))))))
(br 135
(br 91
(br 119
(k 7 11 0x2a8e8031d0ae0617d349e1895606866cac2ba260457057617fedda271c8103a5ff1c81dc7bb4d5f150618126ab80b5773a73bc2aabfc05d51571c3fa075558e02eaa69aa50e3a787942028aa0ebfa9d5f2468ae0b366a0299fe0ae384fd076fe2b95c4a9e07dc02e680a4ff17f602c7936057c1555fe4fd11aae15c7014551dd50f21)
(br 107
(k 6 9 0xd90874c2798f0bb2d367047ce3d093c2c8c38e99a16b11fa0e926ff915c591d8105f38ec20ad8fd6f53fe4cff0f218d)
(k 7 11 0x3996e17fb4ebc0913f56c091cdd640948478be604d50c02bf92764eca1778ae8fd15c23f455391fee59a80849557bc3c1245fe030fe86a4087f49bba084d40f154a42a87f45ff03de14e4fb1549fa73350e42a93ec7fa27ecc8be42c0be5de420be5b302762195c07fb8f3210c7fa7fe9aa684caa9498eae9e2b854958eb084303996bbb8d)))
(br 147
(br 113
(k 7 11 0x39b648a0c5df1eaa339d8062a8ae5c1d1c80fd0d1521cb677c799c7f01fe6b310b333501ff456ddd407e92e0ffcce36540522b6eea08a662603f56e2a1bea4a82a0fd46c08d9d503b36560349f63fea89c5445176630e0b0c7bcccd58407454d403d90346b15fac1a6a6600736560e43bd6759aa54390d1502a1a660fd5f0431315e541503a862657eb3565)
(br 153
(k 5 6 0x1898a4a314947c8a237bd7671d9155ee0f3bcea62bdddf02c20fd)
(br 163
(k 6 9 0x18f2a0f0435595650356517c8d53fad9941f2a160ac86cb76188ab9a0b7365615350752e218ae622a1880aaa66be19b08161e0fd)
(k 7 11 0x253640fd390fe0a495b3dcb215b54fe03f7deec743723c3f98d08d8f55cd043555b0b03a86d93b03a5601796ef550f07e8d9129c89212585556c452a8e8be6041956c67ba6e9d91a6e1a9962ab0c6f783a2b154cc1fa1151fa2da14af3e10d5d542b228ec8f551d08c50b0c6a4a3e449124e432aa91a92b67b9640fd8b232fb91dd8e857eb15577ba662f96b))))
(br 107
(br 119
(k 6 11 0x186866cad4e04eae1a15e3e543c4d9594273a717cc0815d0342184740e6caca139d3b58558f03b1e81f707457550f210421e614f)
(k 7 10 0x887c72005cc3a09272c6196844407b30a04604d6728172c15c871c4f99670255539876041cc3acad62203a615454249287601128ef280e83a5ff032118e063b8a84b6db84a07f342da4f03c3a1c93c3bca194551d878fe5b4842a40e7c0304e215747ec780851faaeaa30a794203495b0614ca491ecb42211d6b8d))
(br 99
(br 119
(k 6 9 0x330a8030028603f61fd3b151d8903c84030ac420690c762a6a068150d33054ac041ff825150d04c1ff41f607fb262d99fa8aba80115356179)
(br 70
(k 7 10 0x150901fe8a84cf9d819848a84c2dd40a84877150b04f8884ccc9f15093b95256341d8ffdba8f03fd1506887d404a2a8f97508c1f60201e383a3b11fa39d12c4218d2904c1ff0d3512a660305616261dc7fad1150979)
(k 7 11 0xc55449067a212022a9546847230183a23954c44306a661b762af2249b23cbf81838bcdf804190628b0fb26600819f7006a4ec7431096120ab0e1945793f85509155e4c4cc2c074040addca8491a920123fd1c40d17f808a8020b6c8c221fb8aa167145337925e5)))
(br 67
(br 163
(k 6 10 0x499a542cd902a66160747f60b04c3fe950163fb4cddb686657057926c2b27e866d602c4c7205b98a9f307d523fb17c6a16ae2ff1767354ab8cc05af8aed63e526384561079cca8563a0fd)
(br 171
(k 7 9 0x14a4339d867fe5bc88a0501d3012760abc833fde42c02b3fcef2c3c8580ff849db38d6093a8453906ff93157901330c28a012daf21b604337957f8083305009339f07479330557f9d812049dca8010fe9e44706ddd339509bb23)
(br 195
(br 113
(k 7 11 0x1c82a2333010d9cc44c2a66160cc8c394729c5da3d146e9a859989b5801bb08da60061dee71339f02aaad36c8aaef5d80c78433503fd0296fc8987fc0c44d0f74d4cc2db40d48cccae0a32f1c2b5d81531658a7dd15d9ffee166a2a99c0f90c4cae16be0e8151d2b5383a66020fd)
(k 7 11 0x3b204675f07e8353b17c1fa014266a2a8742f99cf83f5ac159541fa0563b1e024293e0fd02a5707e807e989d9a85c0a3e43bc0cc2fdc1e1ff353b0cc19cf87fcea06a2a4a375de1e3b020253817ee058d6aabe064754e0e89613e475accc041fa1fd0cc19ca85807fc7ff0feb3b64ec330109))
(k 7 10 0x333681993f484120a19c05350ffb59d8d3024cff336706fd7a99ff765084c3fe6a3accff36c26ec8de4155383c350d43fa3093fdac2849febe0e872aa1e420aacf960740987fccfff7bb351540a7d7344ff675f0260d5bf22beac2f20fd))))
(br 163
(br 35
(k 7 13 0x8f3667c55050148c6b15db40fc82c69b22a8958f157547f61c7645f2da2283a331fd9b22f905791321fd9a8051fe8dabe4603c8e542a8c47fa990143e36ec078f8f24a84998198ff51aea0794fc8bfc521ff10ccf9af0663f993351431b2ada00cccca08f933329aca85747e8ae671ad61615e9c572185796c2e9cd72c08aff4a7198582bc5d381ae1d1f222663fb5f1523fb612846a1e0fd)
(br 51
(k 7 10 0x1b210cd4438d0b19414dd918ae66aee3c04e8fd19abcc85c6b582bb28ae4fc875e4d415755e48db41d29d5c7302c42ae00616ae1d4315d024505aaaf8aa13ab8787f2288b4e1fd11b1e2f92a47f6c20fd)
(k 6 11 0x51121dd91b28032b82bc8ce255acd5b206b972ba6163f842621887fb9a3a83193811561f62ae68d55b57859a83a97039350ba715455cd215f03aaa430f08b4e5383e1f6c20fd)))
(k 6 8 0x2b8d65208ad60ec741404114a5e4088be4046121846ec948c5704521928ef28ca016b074215705d3)))))))
(br 134
(br 113
(br 137
(k 6 10 0x695e97a0331e1add9c68c1fe1a0cda45eb68336d699f00c1fb6e31c7c24dd9a42504188e68c5b032d)
(br 144
(k 5 8 0xaf1949012822d0312b274d0518ef4491262c7c8b3989a5611a48d22d16c19c54d1733)
(br 151
(k 7 11 0x9cd004614d9b02ada269986f9798bec2f0669a2b36560d2666204f16c634984cc7c5c0c5355e2a250f8cd2401e984ea301fbd69a2240edc0323f4038b1ca083103006ea9a1f2dd109e17c8b81fa0be7746934fdc054be2c25041fda51ec25b02146669a1f0c2a60c8b532135fd857fe2f901b233329907dc5305e0a46a1090d)
(k 7 11 0x956da3052147342128e454268c824dd935b67c0483fc9a3602d4c0545f29f94aa696998bd1c9de1c8fadb48690be48e3c1a54c3feab14e47cb4a3019c517330d817ceaaa421f632db8afe9a34cc43bc7fe07f9196e031e298924fc8bfdee95066564909bb0723e5a5086b32394d0d61))))
(br 137
(k 7 12 0x5e83761056eb65b99867761fc09fa7ff00b6e6ad863873bb7ccdbe7c08eb79ada2d86c0c013b91ccc091b8625b2db30ca4f93589fa0cd1eec6881c4bf828598c9b8879f0102402660c8578c8587f4578c9a5fc00803762222aec36c3b49ccf8fa48d32f0095e0243614af39bd2f4b7378dfde46178496e6f013373)
(br 119
(k 7 11 0x7116cf759b886e0de06cc330fe382a035fdf2105c3921836e37a0df2a0afb82a4f5e388de42189c415df8ba514cdc944712a9a1c86988694d7133732f4065e82f1103f300d23bd16db45b0302fb27332b02ada088184e04e5ec246668e1357c06836154ffcde28660cdffbee690468e9b03bb0cc198be7c4c53f803b37106cd82a03472f3105)
(br 117
(k 7 10 0x5b812168b7094d750b04409df0241f0cc261c862487c659ac839a13be5ede2dc0be61c044bd277dbe7cbb1be4adee600c0a864fef80899829466f9984c0a6809bea119c022d26b986f0fe934151c8881185634928c5186b090c09cd5b47733110565)
(k 6 10 0xb135946e0a09d941cb49ba4892cb0bc1f0bd7fe2f934b28065300ca63fd1a4121a6ee200b0bdda68375b19d98484d5b0507d250c6f0ddcc1b818491a0dcdf4a4a1f49df)))))
(br 132
(br 113
(br 137
(k 6 8 0x19077c0e587ac81d591a80801454a8194fb69045a2b6e05a165ad6d140c368982d45031dd3)
(k 7 10 0x14d323f63c5f958782b1606166fc39e98582a023a164050aaf1ca0217bf05f4ce40a85b4c5381534230a8e56404340783e720096476342d09c4df5cb00c3ab3a604126e5b4c68139a946469a020ff965a5488a01cb0146534059c946051d59d3811346a008051ca68b72c0503c729a320e89f23959d30d61))
(br 137
(br 148
(k 7 10 0xde1ccbc4d6e1a82404dacb413598d0b45e04896d74e29db4456b1333670ca6e00cafd8902e9c40886cc190b13591fcb414ed61f95b04c359985fe1f9bf6fd30e603c3fb7ede3bc8f93545f2622e9151a08d95a60a1fd5901)
(k 7 11 0x1ba3c02b6ed35b6d34d6e0622c077e0185b4513851b454ce7c11a340c19168322fc5dfc34cc1434d78b20202de268898be998a1cc68736f7a0089f01190d212d37f02609949e2733e328ffe335e084123935868130bb71a4b4c404c25bc04b78b59c0569bd3373))
(k 6 9 0x38b7ccc024ddc40539efe99d60d02a1295b70739f6d029be95b76f00a66ca02a5f6e1982866750158133054d1ac3e358af9f7102c0a6266e61cc2c0a611d015f)))
(br 137
(br 91
(k 6 7 0x2a31c082112605a6344716604350b08c54358d430963ff638d26a1cfdd66690e63f1f020fd)
(br 155
(k 6 9 0x1d2fd1ee60e83a4f9b1011eaa18e82e05ccda409d787d0c1dd3739515e860750f54735d1503a6a33073351dd30b)
(br 171
(k 7 9 0x261b42ee67923049848bb98da518bbc9983a0c9a47927cca81e0b8e8231779f3d3004348b9748c2840fb47c91c5e34025ac2c4a8eae80b730f8745f4c3f60058479849c5b10d3e6631eda3983b6224c6823692181cbc99e9f98b81d095d2f)
(k 7 11 0x13003766a86005cc39b59e41109bb0743e0900c78048b975cda4cc50ae9762e076c409958fd30309a832021fd1d02da6c72ecd40e8a80b982a30c09978e006ecd5e41fa1a45c0934ae81d090d212460d263622acaa374e3c4b06931d325d88790f1e586544b399e4541fa01773bf34998e627ca3c04d7dda183a0ed88d32ba60166ae60266a1fd1d10de41fa1a3ff))))
(br 119
(br 88
(k 7 12 0xa80c791e2f935826420583a021fd1ada669978ffc396984d044aaf8d410fde574c150e8087dbc5be6340e8a83a0e8aee8d64175c696615c3b1435b6b4ea6046b1ad4c1febacd6547f60bf1e621ace51ebff066625232d4e5403f226863a169a10811178b0841788c5c7815d788f931010d2a474a15337)
(k 7 12 0xf88f7a07247c51f0228e13ecbbf339bd55002e051f147c52f9811f36d23816737ae20db1226470c58b471f11659b684259c4a2fdc4c750c38871135ff308435d31fd85da991ebfe6054ea35bb1fd8791f0b176950a82c4c15a547f61a7dfcf4c7fe1a0e822352f817027282629de1ca8517ba5220b886a2b0725fb015d869965f5f83a86169a019b3851d3731))
(k 7 11 0x9a2304c012303e1d6f354300206b5859983703a569aae03ad6afa638815caaeaa99cc8667110d64de0f9c4118698c785931033712f10e66d30d8f00a44d9c02661a16da11e1a34a340e4bda7cc16b2622e468409caa9c74c1a63b0a2615434179)))))))
(br 135
(br 108
(br 134
(k 7 11 0xab0348c023eb1a93c583a38790f20f94fd87fa463948d56662953f5607faf2470ac612e7b1a1e80e3fd0f73d114ecf68797d510e1dcfbf90e4a4fd4103b7784ace8ff9f1ee0e5feb0dc070d1cece8d3d996339)
(br 144
(k 7 10 0x16e2ec3c8ce52d8ae2f81c0c1fe52378ec57dd87866b71351f1a1608d8cae03cf08c8d5711c23b1234dfe4d0325dca66530e03a2c23332bcd6ae12e0ff0d50f3702dae1c3fa4d03350cc53f8ab8c75707035373787f4a74d0399)
(br 154
(k 6 9 0x74708707290301c2acab180e950303798c5bca3918ae04e0f92ac4f1eaf920195c3c57b7b94079ba29cc680b750aa175795072af1a46896ae0aac7ca45393d33)
(k 7 11 0x1c661181d1c072bd8407710e20e760610a6e42bc877121529ff85070308caf0303a385209d5fc454ab84c93ecdce79c07be6725737152aed70a1bdac148196272e7428380757019ce750430fd27e9ca0d7c686a042167a8d552c51a169eb783ea59567c035d954353d0b3b3367))))
(br 73
(br 88
(k 7 10 0x789aeac03b59b83a739bf4728205c1e6fd104e4948d368b1170a5624ab59c80b174b253316c6612ca6348901a9c25f8a273cd50c0a63504104a6341c1da91128f6d039d84107314b6890820e73e64080e7230f89885e980ce7d2cec071040e53c0fb86e1bcf84a786a14a24242c5516295f76f5f037fb1cf82e9a07edbc594133dce6e1e0fd)
(br 94
(k 7 12 0x11be24b0520fb2a91a46c9e98268d3ad6e0fb0784ad9650ec253f62e237c4b14b0991a138504b620329034532658a543fd1a8f13d3ab39cb5822130134fd8b8d33bf1270ee4c8d296d1e2261dc4ceb3ba59381e5f392c4224abac8d1a520fd05c4a1d81fa19cec7407e926cede00fd23291e845343f604b4d8d29eb08af1130de5)
(br 82
(k 6 8 0x16e4d06b561288ba74e2de24af292356e72fef211662521bc8c07b789037078d5b8b7c72dc1c1fa729e03f407ed7b4cd32187886d3591d)
(k 7 11 0x6c86eea69b641d04c727ecf21d1d672790e863a7a3f434e3c1ce4c4a41725c41d139095b554d90e5cc671d3b8d0d31705fc49c23139a607eade262c3cc5a243a24cd349c5a78745e1466a780f1a0941c1f6e1d8763a12aaba28179d32dc20a7e9877d60fd39630f46e1ca09e24586a1a93ece79c1113c1a9b879dc283f425d1637c28ef883507e8747385894313))))
(br 94
(br 113
(br 82
(k 5 7 0xb71d807ea543f60ce1fb6b6f169e871dd0724a07eb78b4b1b729)
(br 79
(k 6 10 0x1bc5b830b7e6c5bca41f7ee37814d884a7ec3099ce502927c8ed8fbb783ecc4290c252710d0e6dc23584a5bc94048682e71294d)
(k 7 11 0x25e3d88972a1e606f898bd807eadc0b2d317311e5c37c6806b388e8662160685533e435350a235bc3fe897f3315506a62163f97d6d1ee4d43951305a7a16ab8346ff7388573504fc9aa380fd570d4d0346b3a8357cca1e95c1a4a3a82664cc97c35353f612a9a521aa347bb5b19e92aae0fb0996b3d1ac4c3d8d8539)))
(br 93
(k 6 10 0x64ff0980e7bada2223290524e077270bdd111307e8da037505c12878ec8c154a41fa262dcbfe7719f2235b9ba0fd291195)
(br 88
(k 7 11 0x65468173fec283a1eb7fc0ee54741f20ba7839898ec282e3381fa263f9f700fdf70ecf1588350b950fd83e407e87f45f01ff0d559bcec2d398caaa16d61bf1cca9e625da7c09fa7a8d03c07a7ee3e54e55455be8aa5a9e4a016d6250d7e2b12705c170bab3d09405a1894d405b5817a605c2c972c32859846b997d950a7391b6ae4cab19c4dac70a58bc68960f064f70529616d6be0fd4d)
(k 6 8 0x4f26a7ec551fc9189517d8af959711016ce07e8987604c8e129c859a872ca052dece1e62652390b5f6b))))
(br 101
(k 6 10 0xfac7a603513894369b9842ec87dab095c9d1409ce9b1844e89a83b0a26f21345c720ea3403e49a550ee7a9c1d73354357)
(br 122
(br 88
(k 7 11 0xc43c8941f2c702dccd4371ad04861c95f21345f3c9634208380e3fd01d8c5f2682529676b09e2ffcf9ee0d1b9488806b7e41f207e39ccd41fa3684dc50def24f01e3fef3312916d5264f0c480b0df246a0e36c68350746fa84ae8f082a9ff41cc4bfe720e5040e0d72c46a688dd155996b47d3)
(br 113
(k 7 13 0xab13556731a01485db869ce170a5c5b4351c4af9b78b07103121a8a62ce70e66252da4603f406fb8d1313bd33947069e4d5c2831d3605a2689bf74ce58c038e2fb6e3583f40583e50c4c38ee818859174dbc14e9d58471a7a312761c724718f29b703)
(k 7 9 0x7c859a8fec6f34d3c179633af80c4a50c4c0713c1fa1181c73a618a1a3c5886498e55407eb4e7e2400cd50c218980c1b4dc0e065200db4148583a3db821c488b27d90ca44c060469a0fd82207b72909a1e6a8e0fd09)))
(k 7 11 0x10c4c1b9d8182627f4c861b92a388712e62180e1301d1edc1307e84841af1542e4a064d50c6f04e7a137cc2d574c0949b0ed32707eab8068131c7203f52a061e69ac81c8d60f9603f7dcecbe04c1fad37f0aa454334e243dcc01c73a65203f485af6319c850fc898afb703f418859174c5bc48c93d39d9037997))))))
(br 137
(br 128
(br 134
(k 6 7 0x9e7124dbcfe31872074604f93e4e58e3d949f1461aa08c93f44fc3c59ca8b2648f9f396349)
(br 144
(k 7 10 0x6f9be6ff0370a2906e269c2ca3d8bbee62177c645394819132dc28fa04a0916738f03226c56f35571ca3a04e162443c2a4b1803df5b7543fe8581e8203d046706c1f20f0b6f33c0f658381e8d5b859ee0f415922437291246b298d0365e14d3926140f0d819df49358f03)
(br 149
(k 7 12 0x261fc846b5c7818ae0e67c2ec62b8c43f90fcf888d9306c322653892a78f3681807db444c36c6ab8238f235b4df07032ff8afe35e1bcb223567541c1306d26461adcd4f1b1e5388d779c17e8319b43a5ff08f9f8d05206632327cac86cbc63650da06923790e5b4f8b64f9b10073e31836262efa06c139f598da785)
(k 7 10 0x264bdf4019ab2c3507f584dc21265ad040395c3fa0fd893cf03dcc06632123cb604c6d263ad6b20872c36616f026037113ed604e0507dc089af03090b0260309410520610b5493cbe701b3903850767b7))))
(br 134
(br 108
(k 7 9 0x1101db4351ce3f937c9e820f163263c1a0383f910904bc00d5c2c5b193272cf976379e858424f8652a22da6651a7c674f87fd7b80e35411927e87fe70df2ffa0c3c584f8f1b4d4078d1144cb4f9a7c994f419710418cf85e826fd1c434a2857cf28324fd9f8f17e89e9f0b6339)
(k 7 10 0x3e866d22392c1f20cc334fd83703499fe2469bf8cc8d93df02f6b03b2896f31ee7b93ee3e7f344fb4c0797037f39214f116c601884ca334b2dc8200df4fe424980e8e24411e67fda33280d5bcf999460bf47a16ed62f97d1037f3979))
(br 151
(k 7 10 0x7b733c8e6024f81a10d5b493e18b993ef202660583a8227df434f38070b960e3741fe6f0f031046c55fe00ec41ff3e036e162060d8673e423a34807630420ff119f570441100ff0b81f732c1c35bd80b980706be9040383fedde41fa1641fa9f1cc0379074e6791fdd884f90a789fb12b8ae03891d1ea42079948de5f4b716e421e650bd3)
(br 175
(br 91
(k 5 7 0x91acd31a35a34aa23b992e265ac4c750c0890869637910312120fd)
(br 155
(k 6 8 0xaf03a06316b0f29e730c5a46b432310d0f9062d3aa673303ad600475ff62b9e5abee25424f2d531d3)
(br 171
(k 7 10 0x9e46805ac3499b4c6b04b4f4457024cc7f2408ce016b850d11c661712614091a45c27cf957443cda67e14bf20249fe1241c12d606008023fb799897800b5819cc0103f46523405ad5c92047d12fc996632a121fb)
(k 7 11 0x4557b80e1f21a49fd8dd515c088fe417217b8c4cc691a6c46995d301c7b0107e801349980205b4e9d583fc491847400c774c461200c2e3fd15c2e6b49eaa7840887dc623a3086de4343fe8bf20e8927927ea89e1ae35243089ed3a6f23fd4fe89e0df62794b58189e6224d3cbf3ba00c1c2493da45c7f25e2784f172649ed7aa198f3a60ffab7d))))
(br 169
(br 155
(k 5 7 0x2241ce56ebdea87f65bda081987e436579ec03abff550c7427d9247f1d730b)
(k 7 10 0x26eb6e00ff794b4fbe84cfa86607e83fc34f53adb80b891acf20975234f506ec07e8861603f48d0708e0e0fe4eb5e9317c80e0ffb7084f20c47af2f17b0242c218d41690e6570fe85707e87ec05ac40c1b2a822079f5702d6e8d490ca16e6d60793e0ff30889dd3a8ea03ee83fc2c15c1c466202c74339f03b10959))
(br 181
(k 7 11 0x47f8821fb27c82f25bb4c4116e0e41897334c4f0157082cf94680e0381dba4ac83a30bc93c7301c4f0b571aa177d79d304f13def541cba170118c8e03ab80e00c75043c9984b3125c26f63acf907f849032395c1b44e2479479fd8248787b07f9a83e41fd105e59f35e86de108faf203d055c1f6042c1fe02edc0f7d15cf37639acd789e2e0fd)
(br 157
(k 7 12 0x1a63a01cba3a0ff1bc6990c1fe04b1d118924d7818218680ffb713df6ec1b21b78ae21a4acc2afe434db89e07ebe80ba4c280ff5785c7f2b27fd1a64fd5b4893186beec3dbbc1fed36e34861afbb7d1560d11cf90c5515e7f4cd3112135e0603fc2e03fd0c89af1fc816249cc1f24f87f49f0ab25f90363a1e61455dbd7b495e0fd1cc3a07f8b221224ae1279af4341)
(br 155
(k 6 10 0x2ac1fb112263f90291d132310cbf921074058e83fc7f10c0bd31d6b13cf2448f7ca3abf901cba0b7fd818b1b72dc038464ff57a1dbec2443650fa9e3e848d47f60131)
(k 7 11 0x27be821d198a1443008020ffab1ea1a27cb60356fa02f56020184dbdd83f903fc092865f912cc41fe1a1e4c50a210c45c05de52c3cc985f55f43ce98cc1ff560fe40183d59264f8c45c00bc8257f6ea0fe407ab07fdbb486b07156d2ca21abc5d01fe5f91fc8473468e54d35b8388cc42f030959)))))))))
(br 141
(br 134
(k 7 11 0x1be2bf7c0cca6f9994637dd52a66120390e5ae5cf40c0349d183d63650064f91c99bc833f7c0e8ccbae1384e269ac59b4129046a208979e2c1c3687a4f4625534021ac9cf54ccc00f92f070d0840e7ac61781c41d107927ea091207630d25c7b28f84977c3d82d34e71163df38ff22fd636b06f1a0e7392e3fd1cec673cbea9ce0bd165c6a4fd413d3949)
(br 128
(k 7 10 0x10413dacbcaf417d016d65a29cdca70e5254ca71d4d0be265709aca2f8d925cc1cc984c0b57a70492ffd794e4985030a65a4f98d4e578930a071e1254c7263018af4e9b1a020769c0da1e2c1da75703c5b491ec0957b39b4a40dd9c2c0e63a0c4818074a55e9cc60496b7d37c78496b2098a169a071a5394e261d312360ed38af74ada4818a71d638543)
(k 6 9 0x1761e95534556902c0b4d11c3ad26657a1405bda7ccc4d550e5c40447315c21d57d315e7fd10a26ca07ad2f31a0d602e600849981cbc8781e06016aae60933d377)))
(br 119
(br 132
(k 7 12 0x660f926a985b98a651e590a1c80f4c3de40782c8437af8be19a985b98335f006360999858161e12e20732e1b1469a6b09a9f970c46d4716260893e09c58599b9836a319848031b09a1603a37901)
(k 7 10 0x6f0c60e5318e95e4f703a78225b8dc394d530b026522ac494a0cdec33c5290d9caf81d05fa5227cde244c18c3835268e8c44d5c9f0861af889a5dec110b4707b2fc8aa1fb5915ef6de7088e62454d390101398a98359caf9e998750720611fb12397f2dccc853c7f2041253337971d9))
(br 149
(br 128
(k 7 11 0x268968c64c2894441972c68329bec6f9792b68da5384a531a73263294e81588f4b1653502907252db574f1aae194654e1649fba31cd9439a73114fce6fa1a681903dccbc19653a4620d8bd3c28994608a4adc0bcf4e6340773d654e0962e8c7549236306a0b6cc48e257b11e89229dc48c6aea0a69d4621b7d263438cf80fdf1c4e4940f2d2f03)
(k 7 10 0x98728909c0a363dac09c08d71a4485b68063588d1342daccdcc1b0188c36c0806ea661227c390b368987a06f2ee1984d3fe9940d67b3e7266f2216ac851106b3dab37c8c359e889986b72cf90e4a0d25a0f9310f5d667c864116b4d3949d9))
(k 7 12 0xb272f10721fc87e41cb993ef9c27c9ac790b851bc7901745866144c06fa376e0931e00f7c3ca6248de5e79398d2501fe6524a1803328359e834e4cde43d1184411630c73e0c65c3d63693949d9)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x100c002000000000000000000000000, 0x12072410480000000000000000000000000) :=
(br 127
branch774
(br 139
(br 128
branch858
branch912)
branch1009))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,true),(133,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,false),(97,true),(136,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, true), (133, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, true), (136, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b2 b3 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := OMA.Board238.result

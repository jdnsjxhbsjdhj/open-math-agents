import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @wholien. New branching certificates using @bigdegenenergy's
-- 279-cell checker, based on Michael Siebert's bit-parallel propagation.
namespace Mirror279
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


private theorem pk (g h code : Nat) {e : Nat} {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s := rejectFast_sound hok

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 135 279 (0x10000000000000000040004500000000000000000000000000000000, 0x1101000101011000010101010101000000000000000000000) :=
  br 196 (br 76 (br 96 (br 152 (pk 7 12 0x24e15355c9990b59cb78919670ed839b26759fe1e2a785f4eb49d6b08f0a51b649c14a2c865112858659feb396f0a736e6acb78bfa662fe858bea4eb59be17e2a62d64fc9d9f60c35ad2716b0dbb2e32e798fb55d232166b8758aba461d68592b0a7a462de9598e6d836d531575ac2d679a7e2862d6a9a4e3265bc54d270b74fd0b37d650ef10b37c1deb3ade1be9f9270890db4ad430db0db31e7787d92335c35d2713f28649cdf55d6d) (br 168 (pk 7 12 0x4ccdf24e46c36d611d55bc3fc9396f1ca9d86b8b798a395230f313b36c1ae628e548d650eb091adea78a7ace4cc48cb38a791f36d6b06b94e2a65ac6516b2344cc50d6b214df6f449c5dd8d2ce58448cd2859da5584e6ba21771355ad971231e61672d63483d8b26d8b5869057194df53c37c50c5bd3765d911351be26ab5b9ade8778ff21e4cc9d98d16f16f4eda56a4a5) (br 178 (pk 6 9 0x7d8918c74fc6f84992321e37c1e2cb9b6a7843c5d08d3942866d97a1b624e6f882ca8ab842d573ac37c064eb50c48c9390f1273ac43c759bea785ad3b61410e10e798b59666b82ad6b0e52dcdf4fd6d) (br 176 (pk 7 10 0x1532d6cb83cd3f5bc5ad3b16f07db562de6fa7ed289d96b32e27eb7b0a24624e37d7d34a18554d4f1231be9fba21670ff60d930a55ec1a4a7ade27e14aa993b674be89194f1bb4eca180893b13b53d6f695a907d9ae0df1ab4eda311333e30a37dab53c615bf23eab89582ddab23e60d4f08f2d69f85b9ab21ea1b0e0e550c37d3f0871ae37d4f5bd6d) (pk 8 15 0x10f0eb2ce3bc6b81963ec61ace999be0c337d2f0479ae9f90f63437c35c6d83f87f96a6f90f6541666f87791f25661a66b7893913089a666d8d70eb16716e999be1fe08f63c2166b9d61d648cdb0979ae72a7602735c979270eb24e858d1b1e9a859c7d8ff4ccdf0439ae2a66fa7ecb83bc7b0e51be7f8a987dad642d3f0639ae3952f10b16f3953b13b0b39bea9a4e0e54ed136143ad2b55c5ac4d8ef12e1de788778529133156f0eb21e2a69388f18608ab79ae1674cc8787d85aa2643d6f16f4fc2dca183ad334fc9390f4d454c999134bc4fcabad66fa9e3160d2b39430df53c2ee59c619be35c2ce7f84cd673bc6b9d608b37d3f0d718337d2721e2464fc4fc08275a6649d85256ab820816aa99be9f8938c19ab24e43cdf5ad4f5b575))))) (br 120 (pk 8 15 0x282778c30ef4cc958a882aaca9b8518359d64dc99a9e2ca8981dc4da164ac594f34c40fe4cd4f1514dc9f8b71de49c9798e0aa2a61d6a1a4e44c9789382a8ef3ac7d1331574ac39c4ad6b21693a626589b8f724e1966381e9be17d36d6112f504ba8b589d9ee16b42c54cf736c6381e9be07a0170f52715327e50d0b036a161360dab58a9a169399607a3cc8598e17607a31cf713742cdb246b29414c40ef2ec48cc736c4c4df294ad0899ae15312b505611672c2a89861be63893800ac22c236c5452718e5295a7282744a87598e39469049ceb32c584938eb16148cd71f4b1) (br 114 (pk 7 15 0x659431435942ca5b5435840053d28227a5b4b2b621d61be25cb79fe0cb4f458465aa69391f11f1573fc59ceb4cc36c504b59331d6658b59869d87f90f11f5acaba462765bc1965daae1d61a42ae3694a7b82cc694b29d6a196b1612940fa3696b0192d652996938294cb0c33bd2323e127294df01931cad0939672c2266e88a18356a4a52d551) (br 112 (pk 8 15 0x2945b4cb0cb15742c5044cc85ada529be29e638858df0c713337d4f2a65d431d6521437ca997527464c979132ea19646c004c71be14a50c6d5b442c3ad2b23e44c3fc778004fb55c8da7606d6ac42c66d2316f4acc7049a166f90f4fc001274eb21e23619636e4e9d643dad16f21eb6a86b08c39370ef0012ad431272cc43c6b8c74fcc2acacc8658779761969389b99729eab85d8e724e53d6b0c32d653c5adad5840d2758b59461662accb0e702b166618d713154d2709899630d0b26e06dbeab396b4ccdf12343c26e8582ed6b4cc29eaba46638568919272ae5f82196b09295ab09861650ff17eb5a4e2ae5ac49d6748c999962ae2164952729e4dc9998e0bb48d0f1b44dc1764ea862868582ac6d8cb59c3fd6b4cc37d1b1332264c4274a791b48cc721551) (pk 8 12 0xb283acd70a794a6d855ca531d6d09f9435b4286b6aca092916b6ac2cc86b83ccc75953113729e32c938939ae46c5048998e0f35ad31544064a797514358431c2ec939d11616a4eb5440cb1275aceb5453127425cc99312fa5d41ce658d75b450c9e89a9435b431d3116d5859906b86a1ce24e6b8b208246c8511b1ce17e53cd49d62a82fa939d698aa25a8b08c69230b3b2e758b5a7658459c585a57455113321e4ec1de6f93b3ada9157091839ad6758b396f0ff5acdf545311991532cc91837d993acd4854d6d4c40d73ac3fce705516b4ccdf4c5512d4c5))))) (br 96 (br 102 (pk 8 15 0x2d661c9f83f9be1377345acf303927e6fa621be3ad6721e3563cc2dc759f61d6538759be30a6942c45ad3b6c56723e2761f637c37cf35ac91a62ab8ab8f10b71e755c48d6f16f2ae4dd6b0a34fcf309fb4a1e69b9d616e25e4fcf309f0392dceb37c87a9e2ce4fc2a64fcfb093ad675816e9bad67982d8f31de9190f53d7516b0df5bc5ac91aea1e6276778999be03937ceb53c1ae7f9131de30a858a996b37d57043877a1637d5701aaae37c5ad7553db15b4266ba93122626ed88a987d91373424ea99234c4b6aaeb88918ec96b5943fcb58df29e146b791f4fc7547d8a79865ad3b5845bc49c5ed4f5ac2a69387597b4dc2ae9185eb6ea7aca2d653d610b5a9e585ad1671335ac1de42d675941f693898a6e1576dd4f14f6b5cd6c551) (br 182 (pk 8 14 0x1571574cc1156f1861363cc43c999de5e8114bf13614f3ad271b13bc8989994f3fc8505b9750bf55d271273fc26cf30baa4e5bc999573bcb514318653c42c8982092b06d61c4fd7519729e4aca1aae938bb3ac34c9f87fa864bc65c2d53f2de9190b3bc54cab94f11a7899e1b129c09d5313f2a65e88d09a9d624e5bd3f0b11de3ccb7aa65a89391b21e6187884296f3cc87848c6d3ad4f35c4fcab8a195749c50d2f0eb53c898a18458ff54ca7b6229e4fc27c5baae43c8d07fb5244c50c2d6939d64cc30d0b226b38a78a7b0e55d7d13f1865b96a6f86558d2de21e2d646c9f93311337c87b1a186b7aa60a733c23c3accf2d442cdf55c2ae5bcb5584e5) (br 202 (pk 7 12 0x48c55c919a62ae07aa194f3cc0f42f59318b19353c64d4306955d270c31ae5d9d60ad5ac55d2325e16e48cf321678854ceb03907f1d6568a191a7f81e8eb24e55c22d930eb59d6b0fb2dc2550b37c4fc62c3ed3f2762ae91a6205d30c5acdf0c33fd4339426a208a185699e758759be2ae59c3cd4f35d75) (br 152 (pk 8 15 0x24e4ec918ab8e51beb789990b1873fc2d47287faae91ace19353c48d570bb3ac7889d9432ae728db9be17f3fd332160fe0da62c68dcd6d5275ac53c7d8a78c32163ed270c59f634aa78c30ab9f60daa78c33ccff1571865f4919de082082ab8a195730a4185d95e26e186a1b9a34a2ecf309fa8624eab9de14e5ac42c9511a7899e32654448d4f1e229e4dc3ed3f3cc4dc7f842a46ab9ae08f30c1fe9393b27e16f3fd4325612730cfb5ace50d99f639a59c26c734eb1f662c67aa67f8c98ff1f60ff71ccf5ac10ac996e26e1d69398609b5ac5fca795750c5ac5ba7e798a98b7a864fd0b37d650699e62dea18ef0cf18d0854ccdf4dc2d5272ce18d37c2dec6a86b2854cbb1b365c5a837d375ac37d33069a869192b55d71) (pk 6 12 0x1ad5bc33c6fb4a2de1231b53f59437d75018b822ea2eab2ae209329e43cbdaca5bc1752314f6b5510f791e2de9f8429be674755ad585cd036ad64d423cb58939332d6ab9515c5bd))))) (br 120 (pk 8 13 0xc305d2162a2999be2868d8504af2261d61e6a78b70af504cf1412366b89d92313b4fc30d330739a693a4a24e53c504d70c3494a50e2ada0fa46d4f09382a92b7a04a595952c450454449d710932fa6f4ca897a46618fa2ae24eb592305b8c3073b6669a4e2a250d0b246b29414c442c3dc26e1890b37c0faa8961394c3294ad09f21648c276758999ee29e27d231372da858a7941584b70d707ba829f8aba460352fd3315309f1169193353c2aeb88a7aca2de595514dcf304edf95849b8918f3266a7a5e25e1d69ba362760cf16e75a9e0a796e7597b4fc594595514dc3bc79a5e0b3544a78528b597e2cd5318f1712da529de1653bd3b49c4dc5b53b2a27b85b55316b54533494cd) (br 94 (br 102 (pk 7 11 0x93849aea1fe4dcf316d21e9791b09fada4c4a0aae2daa789789391b53c42c75a7eb08bb96712f5b498898897ace5b54110f2365d4062dd8b590eb6a9e01921e22675a9eb2b620194dc4dd3112f5844c4b0a82cc8bb93129e0ef2dd67216098aae3ac5c5333cc2cea996549537075aa65ac62cb749c19ea793746d51) (pk 8 17 0x3b22ae2567992f0679d6a187592f54c8d849c97b62a783ad430eb54c7254f4941a67588592f6c5410eb12554c4d54f22699ada1613ac55d270d89d6b694f0599d66b8a0a36529a90d30d7018a4a69aa653c33c27e418aba4e4acd305b2ec5789294342d654c435c3523e9272166991b2662d655c9390b0ef4cd315444f4988a1ada2ea5b54f13d0192aeb694f3cc4f40656d4bc5c4b6975093adaa7a4a0450642ece346c42c0652b095862032a79e6032978a095346c064ba8baa9e92b921575b5610b710b26650d6d16d4bc21d132620b7a8646d6d585991a91d61d65290b0928fa93869a661c68d8176b5a4a98aa25a8758bab2a0b735ca50d71995c42d67f8e30f335d514c49d)) (br 112 (br 168 (pk 8 14 0xeb0b59cea1a4e2ae918919de1de16b3ad2753c9b86792343c33c778e70193ec85848cbf19eab91f02521647cdf39416b3ec34d4349ca793b26e03d37cb70cf48c8510b2661be8d842cdf394a503ed4f5ac3bd5312507f59d0b18307f9d61fe3ecdf2aea98c78a52ae85a6e1fe4c49b90b1575853b03ac51a9e9295748c2ee9b8a9ace5ac5c4b3aae1255c43bc8588594ab38b3ad66fa6616e4dcb3a3666837cad0ff4c49185183f8b8a666f96613b2cc5ad270af48c37d3323e5b8939671275ac174739a60fa3bc73ac2246878b590f0b30b35ad3306f42cdf30c214214df35c15a989b50c313754c9990b37c4ed613349d) (pk 8 12 0x13316d2ca928e69d60eb494b5834d2753c2ec34d4f55c0960b8ff06f42cdf020aca5d4852b437c26642cdf5b4a500e9855c4be899aea5b443c5ac8dadaa782b46f9fe1d644c87a9eb2825ea089bae2c285b8df5b55733437c17438d2f55c59d53042bea614abae25d49d10b0e52946f8cd0015d4674b6ae214323e4cd9d13b25e47c89b0aa082c49791b058a5e6686d13aa08568d313a43c668b59be9f80087296228252834c192741ca528008a321e4eb5a5b54358444c9d849c010013ac1b44dc852c5430d8a8606d0059f0bf4ecca80087590f1b4b14fc4fccd59599)) (br 114 (pk 7 11 0x8986fa6233446d855c450c6f91b31ab682958713b335610de98519ab88a187f8fb37c10d9516226266aca1be0df55ca51623356d6c45c427600ada15ab280093b0012ca4ed6d58466b321272ce584175a90b59fe2ce5ad334c4df1311330e714a989be5a85a82e9d61869d87d8d227a6f89e891b524169d94a2a642ab587ba762ae91a625684ccdf0df266b396133551) (br 168 (pk 7 12 0x1bd2262761e69191b5bc316d29cd08daf6daad62366dd65034b5a2ae37d6f0fc9d6b2a6e24e48c37d6f09b81ca9e798859beb2837d4f17f1f61be758bf9ae939335ad3113321648c2149895a0bf3ac7d85a8a542c9b82950b0635ac7da666f91b59c1de3ad530fb4cc3ad230d490b4dcb392724669571045a9e29e62d275ac2a69385eceb4dc1d691a9eb2a4a34a0d73ad6517b4ed61) (pk 8 15 0x9292f0779e646d6f1871873ac8da9e0b51be528a799530e226979232dc42cb155d6d0eb051ade55d2321e30e978a9a360b75b43e9cd3261fe1dea7ade9d86796d50416ec5841ada2daab8cb9d643d3f58448ca08b6a66085a66b6aae18554d375c455c3cc49cb12ae1d6a7adaba89991f0f344c25e46d4f23eb588f83792f23eab8a7af6b3837da336e16e0770c48701912f4cd0b16b13354cdf55d6d060d6b53d750fa832246ba8bb937326c2844cbbb0aab848cc2aaeb6ae2137734064c9b0a18737c79a625b4ba8bf806537614064939234c442d6d55c4ec6dc29d573266ac5790f65c3ac7180c9e60194c5931235d487ad632689a9eb2b620f31c632e61d8f00cb0e5ad0b0d5ad66fada32a62c2b5852dab2898ae216e0629280c9570315ed2f21603120c62d6f23eb58cf96d5940c43acfb24a14a2dc5896a0e68627daae9dac20196148f81887d858b0a30a6b5ab4ecc191f18544d6150599)))))))) (br 204 (br 76 (br 152 (pk 7 14 0x112276be8be96b5441b6f48049ce28e2fe2fc7f9275ac38ab5afa758715e93c43cc1e6759ae30c39c7599636ca1832c0906d812ab9433c56d0f14f459c92a825e8b58e7147193296b59d61d639d2716f16f4ecf716f1275acdf0779e624eab84da861851e4df0b71e62ae52c39d275ac6fbda16a1765fa4ab6852d6b1e61b10a557504c51572fa18a1571e4c70c537d6d065afa27455cc71432161fe998a2a8e5f4df544e1) (br 168 (br 162 (pk 6 10 0xadaae59c6c5651435b42ae49cc78ff4ed611931a313b63d270a5052a4ea19472666f8ff5ac55cb28e6ad65b44d417e448eb5ac2ca93a860c7a4e75a762767f91f584e1) (br 182 (pk 8 14 0x6d8ef21e918890bf1ae758e49613c414c294e710b23651cd72d44ccbb9232362ca929bb09187ab08048919e61d68d9432c24881ce20a4a584b5314724bb8e4ac22ee39c858a39be1be8d94a236488a393b0c74cca18da17742c6f91b214e1143157286918bbb2e14a1a550d77584e505da6652c2250b1be1662166fa4e46c1be938b59ee24e31e7b91b4ed6112749451c9389388d9ae788a19ca919a20f70df49c87ad65f4584584d1075922628b54ed5b) (pk 8 13 0x1e51b4584e517a24e2cebb9250939ca0e51f53b26ab0b5a1130eb3956b6947140a52515b5ec3167c4c8a8603749cc7ab6b586456b59d8d0ad16a3442ae68a7abe8024798c8a8646cb094a2f42cc939130738522767b94a688344b094a091bca68a861863aa5295a7292224a595d111b2862b45a88780a9ee37cd1135724052c6b9a31a3c468a4a2ae46c4ed6f2ce48c788b54f5bd073ad61cead84ec6d2cec689db5a0fb1b4f6b9211f715cd0a1aae286b5891aceda9650528da31c87856aca9285ddc90a35ac9a8688bb9d646c4ec3ac87912b589d91f4d5ad0df21e3ad65584e1))) (br 160 (pk 8 16 0x2ce14899aee2ae314ff0d10b71de72a7602956c2ee998ad8d11ca9daae1fe1a29da5e4887f892ab60ef0a43ad0b55c9ab2a1be1864e9c244c3cc7f8149d627e256bb830c42cd70cb3bc694f73945a87943934462a760c34ac5bd4318a7f94a14a8988592f16f4ac2253b09d9d611295aee089215130cf9be14a638a193f3ac879136b456c4bcbb9be31c87b3a0eb275853841fe7393f0cb31c4fc60d2f37c8787b87fa5642c6f8bba5e47ce5515610f31d618a9d875a261224ec2f4eb1f42c43acbd07ba76688c29caca82459106d922122bbbea03236837cc321e2ee3ac85224e10df21e1612b4e551565) (br 162 (pk 7 14 0x2561872eeb59fe658bf00c8da6186580097e2dc618c1ace4fc4fc93aca0fb49d350c194a7f83ecb327e979be07595b5ad2710b4fc1ceb5a5626a7f859a5e6390f0c31ae36c3dd8f1fe16e36c8796d35ab28b687d8ff21ebba5e12723c7f8e6859aee97ad611256c50d6b37c0fec791b07db466f8a19fe0cb6c449c7bb1e3fd3b294e5) (br 112 (pk 8 13 0x1de3fc5bc5dcdf16f3fd6b0ab9be3bc16e6fa4e5bc5bd6b59449c3bd771fe16630c004a337d2f0b5ab68782ea56d8f1fe30691a5e16742c60ccba5e1d6cf9131231433fd6d5ac1129790b226306498938eb5ac6dacaa584e8ada5614a2ce858ef48c5bcb688598b2da12663ad65dcdf05b97e0bf2cd6b3ac64c91a1e0b755c7583e98e43d654fc19659cef16739c7f85ed2750c5fd5b0cb18a24e3bc7f87f98a7d87d97eab8588b34fc5bc39c7d90b1b6bb851ab61b632ceb0b596632c75a9619608942c2da7db1e68aae7291b4ec61c4fd6b18627e6387f9be43d35) (br 182 (pk 8 13 0x1a20ff49d6b0af0df55c1fd6f59437c1fe449ca9785aa1e1e60913cc919ae1ae788df0959ee3ec50cdf21648c3ecd73453f06d9252f405249cf71be6883c8df3142c4e506f9660e56846ba5e48c31c6f8459ae9f867d270d74fc6f9d617f004ff226b5a960b33ec5bcc30cb0e730c7296227e2de4fc36d5739c8591b14b015226ab9ca13f62c395851575dcbd86195b63cf73442966b8cb2d428c55c9103caae758ab84398f3dcb53153b03dc0053f35c3fcdb2f455c36c790192d450cdf31535) (pk 8 15 0xad0b59163fd2f2261d62d6345650d11b54312f2261a2b2a7a4d41ee2de738eb0cb37d270eb1be394ff0eb48c1fe67c89ad6a587387d87596b32c35c5789396f39c0e4f715b2de52cef30ce50ce8aa5a82a81ca166b41862a85bc5539c28cd73948d8134910da7b9a235a0022a859157244794791833fc146268fc859274194793dcc54ec0022a9f91a36941ae2a8e70913dcd10db1a291a7a09397a6b8939be12349cd107b9a29da7e1e255c3ac7fa864fc49cdf4d4a5))))))) (br 186 (pk 8 15 0x13aa7b45883e9a24bc2eeb2a7e126a583790f27416261a46092a46bb891977594594918c18c5aca48d27226a599a2ee2eea194b5b4004878eaaca1cd3846b565334334b116aa285e82b52725e43ce14d4266428009a643c1be5aceb2162ae5f8e310b34c5ad1317700cab619ea3b9a002186a5ac23695a0b756c9196b16b49c43db32ce1d659c99aee2c2246c59b31675dd4b07d2eeab9472743426cc48d8b22639abba9624e2f62b693870aeece89197b15b49c0d6bdb16e6a8e6687d8569be15a9790f087977296b0b9a1cd584cd51571) (br 176 (br 162 (pk 8 14 0x1be63c5dcff0cf146b58d88a592f5ada12e21f659422d6b1fea8830c21085842b5893ae20855ac64d672e209a37d770b71e5412945b449cb297125e6189393f0095dc38d2f5ac5dd411740b2758e31e60aba36758f311b0214bce35b4b10a08bf0632c4b707d96b11433c6d2b44e877827cb7274c301907daae256735270a5a827f95a24e4e9a608213b2d60b36c4fb49c2d6959fe1f6778a0a7e5b99a21634230c518618b32dcfb0bd9833eca59fe27e71a5e2b650d0f0c780243c30c8592619e7f834c015ac1fea1897849a7e7d95b14117742cd30b72fc850618421a630d6b12f23e5b93a093ab63eccf10b2fc4e94a0322165dc598c35ac9f8418c34bc3ed4b2b647ccd37ce1127093a869d9650cf18f3fd6b085aae47ca31c539a5b48782fcad21635c6690f5dc38c8599e978b293b25e8d82ad770368326781c9c22ca2288d2a22ee2ee28667a5e5a83a99a061b462a28591b5aca537ce5) (br 182 (br 154 (pk 4 6 0x18712f5ac61848a4e5e8e1) (br 157 (pk 7 10 0x34c529ca12f2c4619c225e56c3ac7b8b29e646c38c38cf74bd6b33427e71871a5e1464bce7043b0a5dc56d8f3dc3dc02a5899a79897a3668868852d3f19b3dc1c2b2aae1debb8064e14bc3dd5b335250e723610e1dc519ee0572941d4c30f31c616e759626684bca3394b5) (pk 8 15 0x1e21c63ac7b8f12c41a29392b21e3c4e708d1ce798739be0cd2dc6fa160b33ac3bc4aceb48c3450b03e99a19a689e61e61a291a4a37d770e31e615b38cf7085ad66fa5e25e3c43cc788df3440b71f479ad61c6384d102e82a928df334122758cd2f5650e51e234c6185ace50df384a50df0f730c3dc6fa4e44cd10211a25a830cd312f2d4bd50c4bc938d08f334468449ccd494334df30e16f30c928719a2918798df3fc3cc2cc91a5e1af4bd8b0d1a5e24e68cd5a46bf81e668a46c3ae21274947f8394e30e33fc738f74bc084c389f90b1e2bf9be25e49cc3a8644d6b52c2b648d2723e0213445a89197a385771270212f4084cd59551))) (br 112 (br 111 (pk 6 13 0x2ae7d8ff23e44c0dc0047f94603230ceb21e2ded683696b16e43cf68a0bba754004d15954315b1a159464cc2ad662c55cb5a5e1d67f91352c316a18728d119ab2aa218f504002c58eb5ac28d650eb5dd3f) (br 78 (pk 5 9 0x2869385b9de00aa6a1ae39d6b49c85851a466983ec9f8e69de5b816ed89de15e48ce34bccd15b0c348d0f) (br 102 (pk 8 13 0x2ee4bc4bc7d12f2ee5952512f3444bc77ab61f618555cb79fe2f661cb7a5615756c718cf1fe2ae2ae778ff5dd2f06796e8d8ad91343d410fb2e2594b5923236157494939233bc29c694c295b3bc7196b246978979fea584953b07f8eb21ec5a820561d643d8b5ac3fc2b4fb21643c48ceb09134d770d119b5040ac21615b16b58958299d6166918569a642d776140329d92f18b5ac4bc92aeed682dcb310e43c2cc7daee1a285aca9f84ec150ad8ef4edad13b59551) (pk 8 12 0xa321406a5b9f642c8d90f143236728174a312534c8791a14646c5b83c8505a50a72824fceb2dc35c5f8cf4bc69475a36429621fe27e5f850d2730c27e678c796b26a938929433fcd312b43c55c19e0ca860da3ac69a962caa89ca0bf0e46182c5a51f429c005411412966180d4c3282ce8ba0eb46c8781c8bf3944524468418d6b1e51142ec67a16226494a0849ceb226678a092534da50105271773fcd30a733d9d214ad042d435dc5ac92a4e157214929512fc8d85691b394a5)))) (pk 8 14 0xba25ed681caca0d30e53d0451435ada50eb226a082ea6a044d4134cad3c4072a18a194b4bce503924e44cd10cf0619be56816f3fc6752750d6b03e95a46d3b3940e46b885a4e24e898244544854ec24492a4e7b8e51e51ae3948996a24e44cdf34442c2dd230eb3fc6946b8d149c8d97a5286f8978154eb21643d8b33eb587d92502a9d62fe79ad61f63cd2f21637d770109de37ccf97759448c5ac3ec2f4619ee0c3174ef4bc5acdf49c306979651a60ef4bd271be7f91352c06449c77aca694108855f92ca61468cb58b596ed29629d827e4bc7f8ef21e2e860d3b1fe2764ad7721ece82dc778ff0b71febb90f1756515421e1e82690b226428858ff25618616e568a34ec1ee9d92b5dc8994a0fa44cbd6954101d53b6b405565544cd)))) (br 146 (br 178 (pk 7 12 0x7f94731ab885ad2721ea88858eb0df2fc49c9f8ff34c851e21d65dc0c58b0ea8aa28e754e1614326bb98b0e116e16ef6af66b45dc5dd2b5049bae22ce62c0e52312352c62d2717b3169baa26685b45508737c8787390f38414e718ad9be04b0e4519e643ccd3442e2a1855d6d2820ff62c85493adaa890f334bd) (pk 8 14 0x21609630c5dc16c75a8e56caba4649c2ee37c93a961beada16668918df1ee5a8ab800ab630c52cab97d34c56c48d4b2ae49c9f99a5e85297d34a2ae38c2ae42a8eb68619e217634c858a5186688008d300109b8025f85f9be17e5d94a1270042fa9baae0853ad472b4e112709b8fb3dc71af6216b389183ad774ac1c6b6a162169baae66ae21f60cd4ec42d47093216216a3a963c567062c553343fc85a621a643c0820c98b334e15ac5dc42cbbb2a1ee9d83c80c8df21e669c2ad825652855da52b4e112f1571e6bb92b33442d315c54101b8b5a1e214529c224e16748c3ed2726e6684dccd38442c4dc3ad772b45dc9199ad282b4e1635711bb12e1a6a5849cd32141be939a2186788429c21d637c42d272b624e5ad4b0518cf51c3bd7748ccd5b551)) (br 206 (pk 8 17 0x11f13b56c62d67097ace55d7710f34478856d2f21e23e6f9c20ba3fc385574c415a0c349cdf3941ee939a221e12b504064bf1ca0ba51c7f8fb2666f94a2163fc50cd30451467596210f1be52c49cbbaae6986f90f30c9d042cbf37c1be008ff34c2eeab94b0cf56c004c3394002938b5a1630c9d2b4e114b08599f4dd5710b2f649c1beabaee0ba1be939a215a5aab612f17b5dd5b15b4ad4133452c274d314114a2864e8ad55c4cc2146193a001214ad37c05d5acdf093893a9655d6b2b4e50df10b5042d437d77282ab99a98ae20cd2b498afa51434c9781141925e708589e226642c42ce137c4bc4bca713137ccd0a5ae225e6f96a12f52c39c698df384938798798df52ccd3444cc24e529a21be0d10643454b5c4cd1756d) (br 86 (pk 7 12 0xad8709313821c2a29b55ac2d66d4e128aa09350e28ad9c2c68ab85ad512aea1a8a2561fea18a5a162ae0df504cd694c6a6212f6f4a298d4f57113b27a5c456c42d6b0bd4f4335714c57d1672764dcf484ad431132f4654f1504187008bd0c33c443ccd2a2e08a2a7ab28959131132f422685844d5b13b55c8fb821d6d299a0438721a62292223e4e8ad90f25e23e6f8da708b39574c585) (pk 8 13 0xcf37c34c5dca5ae216e47d852741bea89ca12f14b37d672fa5c43fc9591f59430c6f8c39770b28aaa586f96b51c59437d477b5715b40c33cc52cdf17746d6d544cd051ca50550df5dc3cd473356d17112723637c46ccd12748d6d544d116d0f324e988b2a822364c4a088daa26684c466aa24e97a1132625e8d11cd3843854117f1cd127286c597f5ac48d676c42b670865ccd51455c1e4df0b1394256b599a2d45ea6211b394544bd1133453d07085ea4e1e69baa255c316669435141f4a89454f5b15c4b28938688f1266858a393f0d342c9989d9a21a2788bb8779515fcab86796b1a28599a7984ccd30d33c4728e107baa268a861a21c2728bd96b0b2bbea580aa8a66a5e19e2665f89990b39442cd116a0b597e49cab94b42c52d2f334df5b485))))))) (br 152 (pk 7 12 0x70afa07719456878ade1875fcbb96f37c3fc61d430ef48d8d5441e25e8958e714f3acc51c22162ce54c8598a6f8938759b60b7a8e5dd4324e31454c112bfa86859be60aca18d5fc42d932f61d62ec53d931e25e83ed470c753c9f84a8a9a7e64c5fc5dd432a6859be6083c8c10c32ec304df314f31270f729e1d69398a24e5e8658c724618e939e20c99d63ed4718e1f631d3729e1ae3ec54d0b49c0e53f30525) (br 168 (br 178 (pk 7 11 0x1771d617750cdf13729e79859cc50db2f51b16f24e14f75d770f724e37ca79d6b08788f71b749c879930628f23c4eb4943bc8797b14f24ebb8938c5a8e5eceb0df29e0eb2dcbba4e43d611b30df51d7f0a39be0df2dca3a4ec9842c6916d49c87a4a6089d86d8f10c1b4675a9e43c49c6890f50c53cf30a3aee18e06a75a9e43d252361d615a7790f39523) (pk 8 16 0x28a4f49bb262f6bf8bf9821bef69232360356d45ecc387fb6a182a2a8646d6724a2a62dea2846d432f62de31ebba764d5ad0b398e49c8d853dab3ac5fc49cdf94f5dd3b13b4d5a55842f69d8ff07da6630e5a9be30e938384cb18f30e628bd3ac3ac2bc938ff4eca998231e54c13c5a9be2a62a6eeaee1ae2867f90f0ee9d6a393b3057f1531be3047157f0b517a28e608bfaa6759e61271d6a993b46c63ca997b35e46ded10b1ee49c7890f0351a235cc118f3ac43d411470eb49c87aa6928bd8c797b3ac1d6d2aee19f49c878eb13b5dd5358453c32ca59d6384224e50eb49c7f90f1273065bc3cc3fd4324e5bd8f21e38abd8a1aa6b08d59831475ec18278b1e1773ad534948da46b68c78ff18f0df3fd430a7aee9193514b12712743d5314b10f54d234958d)) (br 160 (pk 8 15 0x2cdf90e147c858394a54ec1fef093b2169f84f853de14ec8586ba7e7589990b06b9861613eca79a20a325d3b2667b90f035d3f13b5dd613952f0a50ff2cc5e8b50b29b62c2528b3344878b68bb8db594e505298a2f4785611b3594eb50c2166b86d9d614b2c229e51d653acc514318653c6b86b96613f35cc7344f30bb2961c2b08708eb5951b1670e112f09150c6f91b34446c4957730a62ada07b90f50c31cf3344244695d9315650a59ca2d431c7598a1435dc898369135b4d1584791670f3286276286738f327e958a1a6627e8591b1ca27e46cbd5b435a5b4d10f70e753c31d3f4ac3cc9fa5e13f3450b05694aa29130e7196113694ad3ad6113b2162265e885913167514ad0f727e2b525594f1) (br 96 (br 162 (pk 6 11 0x1872de1f65d43fd9f19f52c29eb6b4244d83079a1644cd7089ada7283cc859ae2da0936cd8337c174e514f23e6daca16a59cc1836d833ed3b) (pk 8 14 0x3c4938ff21e1e6122728489fe16f5b4df21e9786f90f0fb1be9387d8df3ad6517d306356c98c990f2fa60d750875bc35c46cdf4bc1ae63877a4e06935c326b3a4e758979be43d6553c37ecb8c78ff6ac49c7fb0634a1a26857d0e52fab6a5e1d61d6a7860d6d4bc3bcc1837a1608a3452349d6552c53c4bc859be1a2072b298349c878688ff21e0d649d4f5ec0df1a4c1aea6758719d0690ff60d750878df53d6564c06b9ca758618c99ca32cef17d37d2725e16a30e37d833fc89a96a986ac8f3261e26883ecd71be978bd8bd8688f31bed5ada5d43bd1f54c4943acfb1e60325b8799a23941a4df5953f17d0858ff49452cc329ebd83fc5dcfb4fc5ed4b69454c9f875a9e34abb8ff64cb780657b0438ff3aca532c296758ff36c2269786748d17d6946944fd6f5b4174a53ece508d97d2da9787da7e0d742d273453b)) (br 120 (pk 7 13 0x16e59873a562566d82cd3f2961969da1619691913091a4e52c48d3f14b35c3c2b6a7627e48d4f1f42a693893a9653c35c6f88596e2ed3f2341ce2ee7ba760d2918b6a1644ca5093af629e6389d9d61ce3dc286938f722668853da531c911a52944bc9da8a56897856aa635c68d3b226166b68638d72769f80ea8a2362963dcd116d54ca53943dc186738c749c4ac79923063a466da9e44c0b729e779b60551f4cb3acbd) (pk 8 12 0x7d8e72362ee594eb0d70c5a9eb293568435c9a8b6aa6528a79531772cc1b6a790f48c54c8794a2a62caa794b14f4eceb314342a18bbaea59425ea798e1768d8a7a1e708a787ba7e2463cca1891a9ebb8a194f4d446d3b06d17b2ee7baa6688d08b6a761434fd770a554cb29ca18e2365280658716552c246a7ade18750ca594a628b796a0b735ce51f526a4ec5d5530f328653c9d836aa6bb846cc721e919a23c88786b90f48c3ea5954f3ac14aa5897a864fcbd0a78e731c8789d84bd27276276b2a7e7b9a214a2a65a8528d29654fcd1395e1)))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 135 279 (0x1000000000000000000040004500000000000000000000000000000000, 0x10000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 76 (br 112 (br 48 (pk 8 15 0x1244cc9b9b632c3bcbf1862a28582ed5110b30c8908587fa66a88a9897abe32eab8628bb50c11662a9eb694a24e27a978a8a16c2855c51877a662be4f50b2fc58ca98ff133504af85b4a542cc54fc36c2a25da4a186a18a894132c54c504659635dcdf43c17e26643cbb29451a361564f44ad4118628203554d6d2ec4cc8789990f50d512ba7282194f0ef04f2e61b6afa6e49c49d4f37c6591b16303d1863143bcbb5cd43091ac649d25125177236a78ab9135cd410c52364955d13f23629e4fd2513f28637cbb0971760224fca7a4a46c4fcab94f0a557cdf31457c30aab9433fc54c7f9be658c35b4eb) (br 114 (pk 6 10 0x50a5e46cc711b30c2a69e889aba658758458eb2466595a2480c8c68af9d643d61091a86ae8d298d2baa0b3202957329e9991f37c53c99830ceb49c7f8b79271fe9190f50d51) (br 66 (pk 8 13 0x5f8cb0fb02142c6d91310b087b6226859001584a50b094a4fcb706f0a083254ca532cdf04cca113f42c9b9be26e8d8a797513f5752500880223658ac22c22ae998a1a4603d50c064aea767f87f9be2862da5753b39ccb3ac55c50c3fc6d9be43d5309dbeacc83ed570df54d7513b27e032a180440137c8dac21d65dc91aba5d885837d0b1d6af82492f236a78a785ba7e1574fd23574126af82fd9900129d2311353d6115712b57c2dc89a9e2e62ba99892a5625e85a7e15d4cc2dd2b226bba826384488594a1428d82fd5343c25cc715729e46c2ed0f48d51) (pk 8 15 0x4cc7f856a6e26625648cbb24e28254425d4f1ce4fc4ed3717d27693a4a5f80baa1a4e2869b8e730c14aaf81dd3b2867f8bf9431574ace715d1512baa1a4e6589289589fa4aa085452548c2c252885a824f49b94f4bcc707324e2a25d8c743c1341253f1760024bc938ff23e468be831a9e1d69f8a19270db216b0a7a0ff12487a825682a69790b5b40648585da86022b0941664a537c2ec4bc4bd4332c5dc9b9b6286504a99753ec5dca093f42c36c93851a8628685aa23321beaf8738249573ed3b0194fc2b462a9e0924fd4113709b98aab8b183ec9197649d7350c1875dd4332c073a4e7da762869189192753d6154428637cc31852ee62855d2b32d5d14329eba9d613757c42c12523256246a7ac20929e88589fa56a089b923544c713f246246a897543c9d)))) (br 98 (br 82 (pk 8 16 0x5dcb187b9fe0ff37d3f1771975f4c18979ee27e4bcdf53c0d50f12311b615510df0eb1bea79256f412e2ec17ea987f2ae43cd73dc176a18a19fe2a6136af9573dc4fc7991b35c2be7b8ef1fe659d60108fe759931de1534cd350f71fe4bc89a861534cc8591325e25e9aa820ee18c36e7d8eb2364b8c98ef1d651a9e1e63ac8582d8a32164b8bb4fc01a7d90b2264582697743cdf5b41466f84fca7916494eb21e30aa8843d517e49d0df0694cc2266fa8647c3fc8d86fb9aa78254979be43c36c1f66b9d643c35025c5ba866f8274df53c9d89ab0818442c55ca78b74ccdf21e1083d8259be148878a79ae0ef2eceb0d443c43cd711314329e9782d83ba6643d5337c4d5b4c1) (pk 8 16 0xa31ce1e6ae828d5d3dc26a519be1b64cc8787587daa61fe5cd330fb50c8f9be13736ca180a94f28642cdf574c10759ae28653c25cf718e4bce714329e6f84b91b15d32e1ae898bb3ac2cc2eceb2266f80f62a9fe7383209d9ae7b891a1e1e69f850c191432ec2ba55c3b9412867f85d9de6580c9572be4d4a0891a9e6b91327e7583fd850db44c2be0c94329e29e899d613e12e2ecff4fcdf18432c54cbb0c736c8793b10f35c54c4ec53cdf65c35d3f0db1962664fc7b1065d9d644c18c9f8bb0db0ee1fe659d61963ac9f8bb35c879130d70bb3ac879131944d4114879b61a8c21be07b37c9b2260ca43cd713443c8988591b21e6b8a18509b62a67d8b310b35c50d1337c693056d)) (br 96 (br 82 (br 182 (pk 8 16 0x4cc27678aae2ae8584d8c33fc2462698e43c176778db04d8d231cf30c7a4e7d81783d9f649c3ed533ac8d8298fb30e26c23d350fb12ea9a166b8878ab9ae0d726c9383085d06455c9386a7599616e5f49391b0b99833ec8da5e24e1f6a78fa90f58411cd1823b5629ebf8d1b2aafa862c255c24c15ceb09b24e85abe9f87d824c9b3fc1fceb0a742c898c324e06630c7f93f0d74bc938b0a862bea7b261ae32c3fc5d87f26c8b099b8abe899a1ea982b82162baae13332d5305753c2110b19321ea994329e2c808816cbb14e328529a9be0b507737c6b94f07719635c851641a41be508379ae368521d611e778db19607f53c9f9ae38a878a189390f54c29c29cef53c5908591b35c690d4e5) (pk 8 15 0x619d632c2e9be4ec8d855d5f2269991f16f04b5ccd297d50c2ae758308c285225443c3536c2ee998f337c3cc9391b7454f0d72a629eaf8b78d71de49c19349d5f37c49ce55453d02717628648c7592b49c08e6fa161ca2ec398ba33e2dca789eaa243c5a90a0da44c1b47f9ca0df1b4d71513ac2149186ba166d90f16e0a8938b194f634246fe9c55f458c49c95a9e545851940c746cdf1b62dc61c9fa1618636c858ba4a83ed3f0c70b18ae7590f53c4ac50d0b2260ef30d5317d31a9790f39435c879b61a84fd4f0ab9fe49c5da861de6584bc5b3ec0ed130df2266d89a2a2276c687d8939bec286192a0133ac9391312f1fe0ca9390f2266f84296a31a256429f61bec286b83fd432266f86fade43c37c879260a8b210b2bec388798627e7d8618fb21e6d84a8538ba7286a1fe1fea987f9e63ec695131b64ec4d7e561)) (br 182 (pk 8 16 0x2ae2867f93518e44c3269190b23631c879ae16350c44d4f1430c58089d67fa7e4bc8591357c14326c2ec7f3fd531572861d6a787f90f54d3537c29ecb81369990b0351ae3fb2e7582698e43c43c9d95344c54cbb36c2a67d875a9e2a62669a99614f1842cd532262a65d9b65e87d9130b114f2143fc0d4899ae309d60fb1d649d4f04d24ea190b0b744c9a9be5a875854c632669d8a98df25ea788792f0fb37d3f12709b4fd430a99d64ccbb0db44c37c7449f94f3ac0222b98e43c1367f8eb1ae43c6115f27621ea9808a9e1be43c61714226a79530db185b52140cb0d4612d4e513b24e43c31cfb13b42c8d8a19571ae46c1fcc721e6d8ab8c98ab4cc2aee89f644c2a6a191336c879350b30fb29c42cd70db0c73ed4f21e44c8537c32e1f69786da26a78a791b4ec1bee19270db44d4307d90b37d3f39469) (pk 6 10 0x588a9b2224621650cdb0899b6468a19caae89b90f0c72f443c8513712353c6188f35a6b87d935099aa6429be4f424e4eca181a9e64684ed9721455d23575bd))) (br 94 (pk 8 18 0x4e94a0fe584a892f25c9b84ba7e12e09b2d4a530c598ab976193294929f62fa2aeb6849ae614a55d0b27e2a29b89389ba165b82a6a7ada26eb19752a2929d603229475a3643c4d4504afa7e09242d2516314127a85a5e25e8d8a780652b23ea095125e7398e24e14a5b53b1574ac2ae9d830aa6544938970352ccd710b24e4ac9998e46c39d0f06517e2c6c292b0caabe49c92852a66a98a98a994a1f561042ada0b55b55316d58c54d614d42c60c2afadaa088d96124a1f5513accb0569d61f44cc3cd4f23647ca50612be9285292511b5cd4114f2662faab85298e46d3d15329eba8165d115f1847447d5842941d69db3209994a4b87b8d700caa69290b133256ab9d62ec8d90f1856d36c4ac142798294f34cc2944ecf71ce958aba1646c266de9754dcdb1950eb135266a983bc855056d32cf1) (br 90 (pk 7 14 0x4bca794128637c39c8908921535c658c228253c5b8a79be46c226918b732c504c70641264d9230ff35c53d8514f05550d5d12b2daa0b2a2c20f71be46c9b07baa60aab08b0a7a0daa09961361bea781fa826b87b89dac21d6a089385da763ac4f50b24646cd716402a6b91225e23c3ec858bb2366b89594132c35019284612944ec4cca79be50d51) (pk 8 16 0x6f4eb0c753d512c249c49c6d831c29544085410de9be1761a8c25283c41549b19617632d6350c2866d87891f1366184ac6132d530df08f92f2361a8c21e25b8c753c2dac9830d5f3ac878184fb4ec9f837d8d1d643c788b718ea7ac231a14310b37cf109786a1be4bc879961365d8c2b6a820998cb1855f03689fb1a30ac29e8999532c21de53cb0b0a19f5dc1be42b5a1de49cb0b0afcaa21fe2be4fc8f92721612353d2f2366384ad5f0f724e4bd5313b2866155d15d5045753d06f94aa89965083094112729e14aa1aa20ba2a600d54c9790f17618d084cb1843eba2b095a7288d8518939d66586b98e1d646c638d22362da5748d8a791b31c69394b1)))))) (br 112 (br 78 (pk 7 13 0x1fe43cdf0ad24624e3ecdf2cc1de918539fe1571ec9b90f1573fc3fc9f2b41a62cc13e599d67f91f13f14a859be6687f8fb2166b87590f15321e1de859be10b37ca30ef21e919862ee3349f834cff57c57457449d7755c1ce7583ed5d1ae93ac29d8a895d08b57c3346b8719a6b082b8539a635d5748c574276938248afa4e0fe739a61465dac21d639d574ac1869592343cb708598628650414624824aaeb099a43d2f) (br 82 (pk 8 14 0x5d54c24a7589990b37d6d1412362864fcdf2ae2822fc0646b8bf37d5f6642666f91b54421e1be7591b2c623637d570928f61d66f91b54d6d16d28630aabae21575c599028d2312349d4f28214f48c2ec85a4e92854d4314342cdf0ab9de24a7f97d0ff5dd33236a899a16213337d513944cc2e2db9274942ac17d2f1252a2859be1be8d90f0ab08546ce50ad12f3943ecdf14624a1f66f86f9ca43caf33c46ca180a85dcdf4cd530999be0b6a0aae17e9e88f847d3337ca1899a3626692aa25d82bc4d8929572ec214aba1643c2eceb0ab97e518518eb37c2ed1b5b41f69791b05d2ae37c04eb6a5e49c8daa62ae54cafa86b889390b2862462be9990b15f49d2509394342cdf03546d5133461) (br 102 (br 168 (pk 7 12 0x4cc5dd0b24602f26e9d84d9312ee9982ba465b8d19230a3246ab81a8ad3ac3bcb72662ee7fa862a615a3ed370ff50c57c2ee599fe998d6a166f8a189396f1fea994129e2a69982cd3357c262b795f0a31d6a7a46928918518ff1d653c77a760eb48d430d28faabac212630c5d8b31712dd1b) (br 176 (pk 7 12 0x13616e9d89fa1625e53c48d530b725e28657461a4e9d8c9a820fb24c4ecff0fb48c4ecb74fca31272be06348c89a9e226a089387795d2dd3b0b117e2dcafa7e7583ec85913177675411431c648c8591b57425e4fcfb13f3ac2b50b37c1dc7d55c48c8da1e07d12448d5d091be29f875824a5e4fc4fd0b23e2ae575135042dc2dc9793f24e51814c493ac5047d80cb1e42d574ed99) (pk 8 15 0x24e286858759430b755d23038c4928699850cdf3ac8d90f0971431be9fac625e13b2169791b0191de5ba662166faae08521e998c31970ef4fc3bd2f0bf01929cff21e92861899a164bc7f91f37c8daa621e17e3bd3b0df0588929f9d612655c5ba36a7ada1d650c1de6fa661be4fd0b0a79fe9790f23611b0649f875a9e5ba821fe2da2da989771771993fcb69d6af8cf8eb2360ff50c8d867a5e5dd635040c2cb830b826f421675a6e5cc57d312da21644d8555c2ae998a192725e46c14ea1aae16d4bd3348c32a9b8aba8631603a7c59549458cabb0a0df4cd6d3fd535c43ac67858a4e4fc4fc578b33fc2ed230bba6629e9187d8ff1dea196e1fe1d6998779874ecaf83ad4349c146c28a99d69b86792708f3ac91a9e1fe04e49c7d8ef1d69d847a462dc1255f4fd250fb15f53c3ed370fb50c61865ceb0495dc9fa6628250c9fa166f849cb11462ee4dd332ae1575b4b746d5d))) (br 88 (pk 7 12 0x30c490a79fe262504e71312827580097643cad0cf14f39c4ccff14f48c4ac9193313b3ecb70998ad3fc38d230b73ed430490cf3ec858b714e0924ac859ce928568518a1a46678538fb19e5b93709f2ec4dc0652306786e4dcb72fceb0cf0b734c4dceb1268d85d4d32362ae5da1e428c69611461631241256129e9782494f0d74eca989346ce5) (br 80 (pk 7 13 0x1dc9f85c5532ba4ed370a8a6e5749f94f27693823cc312515a5da8614133d570492664bc5dc618a097e858008bb3fcdf0cf1be8787f9230492b457cb715316d53c4dd5d0b755cbf15f2a627e7d89fa160de0eb3bcb72fcdf05f96e8d8558df43c19ed89410ff246b187faa627648d5d11b21ea89764285389f9be4bc1f69797e1668d8215512ece5) (pk 8 16 0x10e02e27eb0a4a266282859be2c250449c54d372166f99e1274fca18df0df2ae50d3304953c12485a8210b33ce734c57ca7895aa61cea08958a1a4eb092f246618a0a1e1572a6b893d282286b097610b50ca793726624e53c77a4628687aa224e4cc95895a4619e8589f94f28208648d5149449c739231fea184684cd512ec6789990b30c19ea895f1bc2a67d81bc5d42c9313d5f419e5d9fe6f8a19570ab976b987f8c358c02e4f4a1ae2c686f9712ae2bebe85c5573fc55d235dceb0192be1769194147c611230b9aa61be246698ba976a18a9a6eb88124bf03a8922fcdf0a99f61ce5dca9a5627e8592334c878bb58424c5b92312343d51214045a5ea98c69530ff58d435c4064bb97d27a1f69f94f5842be9991f28603243d23544e5)))))) (br 94 (br 96 (pk 7 11 0xfb07daae7590f0854cc3ac999355c4ca8858eb2261d64cd530ff1d6266b9875a9e26e4cc3ac99a9e7991b5443bc7e47e4c394f3bd570fc9f61fe49c89a9e35a9f9d6b099a0d734c13b34cb510f30c54c064cb97355c26cd34cc1a69da9e7783cd3b05d94eab87fa6644c4cc95927226a78a79331333353f3ad6d137069a664ad5706baa61734cc3bd27256abada27634c34d3317327657ceb0ef1fe1869b94f0d34ccf354427e7994f5d531) (br 102 (pk 8 17 0x29e2fa24c52aae1f929eb084b94f5b4ff14f2ae2a6b09410bf2c2a89ee16a3bc5055742c54ca08fb4fc58cb89750378a555d6d077ada9f89f8bf1c67f8779570ff5dd4f18b15153c4fc4d9c67ba6629e1761dea9ae21ae4cc65c499d62665daa29b899885853a7e14e14e9f8eb3fc93aa613f4ec61ca99d6a784fd5f5d43ac3ad4f2be0fb3ad53216b08278c39fe0eb3fd370eb49d710ff13157c58c5ccb19d69b899a9e49d5115f1f642d4114143d250f72de0d72d471aae0fb55d611632a69b858d611833ed4f0bb98f5b5410e316d55d3f0718f30ef3dd6d13b57cb189f8b19de42d571575cc5b54129e5dd3321e9789784ccef4eca086980c5333cc2669f8aba762daa09d6af8a08a09e62827da9e2821734ec85a7e1e634c7593f24e4bd4f5840ae55c759f63dc1ae9da6e49c55c9ba160eb3bc9892517f2e279869aee99aa25b89b829c4f8b753c24c5b8d750453d533ac26c678d738d1b) (br 152 (pk 7 12 0x4ac3ac93871a5639cd30850ff34c214e32b421453cb72a226e6b84fcab94f133544931732da5c4ff0452a242cb70b71732e27f93a6983fcd32ecf30b89513fc7d8f321629e4fcb713f39c9389397319f5b44dd6329e0575cd513ad25) (pk 8 17 0xf334c99858d4f2e62dceb24e0c25690f15346c92aa21c12ec54d7f11b62d7117128210a3ac5fcb9ae2614f325e282928d216a4ac1d661aa6256a089d89d8e73ad4f0f725653c778e34cc42c2fc77a660c27b8eb4fc1c69997627610a4ac93a9e0cf4ac4fd0b5041c642a665b875895a820d31fc75a9e33e2be7b8214613ad3f0a79a61d6a9a66928176a99ae33d2f15743c50433ceb46d6d05b4b9a7e05a498b89fe698959372a60d29e83193f5b4eb01aada5d83cc7d1575d4ad0cf4bc5c4998a79410935c4eb4943ad1b0a7ada1571249b8b6a9e1c5350cf1c64981f4f34bc4ccb993d2562e29b86babe2daa796e07d2dd1b2d59503ccaf12b2eccf0a79d66b86ba3624e16e3ccd70109ae3082dce30bb24e6ba362361d624e8d9ae3896a2a625e7987d92b33c19e5b842cd73cc505253ac35d1b21435c8da1e528978214d708f4bc9290f2949d)))) (br 96 (br 102 (br 88 (pk 6 10 0x741a6998d70592263fc6c48529c61ada0eb57c48c4dca19fea9844ca71f6abae20d230ca78729f61f93ec56b9ab083789b0538b64f8678ff1f644c0ca4f9ae0d259937214054a191b06b8ca4284d3955d) (br 52 (pk 8 15 0x1e21a635d0b1be3cc4fc9d94f05d4cceb2362ae46c545612ea5b40ce544eb29cae879a66918bb875ac21610d55d5f435c4ccd31333cc4cc459be3162e699899ae2759fe11b37c53ceb14314f544135612da799260a348c5446b4b1ac22c29380c5614fc2ba29e654a748c7fa8615a28c53a6e75837c18ca750c0c53f05d4dd0b0572ea2a23aca10eb29c579f646ccf099a8634617757c859be1333fcf35444dca1aba05e28c42cf11e637c4eca79d6b096d2266190f) (pk 8 14 0x1662165188592f2762162ae9da665d8518a79434cc859a61573bcd71872ba24ea193f0cb9ae2be9393f53c27657c26d7d55c9fa6675851859a662665d8999ca16116ca19d67f90f069a661667f8319271fe4fceb19727e859be2861169b88589f9d62867f93729c2be7f80642d9633ad2325ea790f0319d6142859be1de4fca196106f42c24d2314f4bcfb33c04e9985859328c8785d90b3c4544a796103f126af9d604e50c5dd4f25e584fb1331f642cdf2dc28c9990f0d337c6c442c27d3b3ac26c3fd774cc630a9a4e2869d9330eb4dc7f8a996d2c29790f2ecc3))) (br 152 (pk 8 14 0x3bc758779a60b7a8649cc584da667f9be12b64cc3869a667983fd331373cc42c998eb1876b4d2a86af8a1ac60ff37c3fcfb0cb9d63ed2715318d65d430b71a69982fcd31ae91869a56ab83bcff19e35c3cc8d0cf0a188a778759ae5a875837ac6728778758af9fea18678998eb57c5ba7e16e938af93f13f24c50cb516e859beb6821603a95885a66c789392b2dd5f05699e19ea18788a79a635d5748d750eb1fe246778b9899abe2be48cef3cc34c58ceb1e22be48cf333c3fc9187f93721648cf335c1de619ca1fe126b189e822b5ab996f0f30eb49c3fd3309342d5f37d51) (pk 8 16 0x2b5cd0bb9be99835c854ec3cd3554430a7f92721e31650d630fb0ff4cd51047b0aab831a6a10ad6ae221635c9d8998cba86214e50bba7646aba11354c54d2315f50c50d631b32861a69191355c39428675a46ae856aea1a69ab2a1e209b29e799fe04506429cab12614e5884fc192dceb2261a628602d50d5d12b0194fd4f3ac8791333c4ec136698eb21ea783ac19574d704593e2ac29cbb0192bc24cd70191534cc499d603235d0b22643c4bc53d3321e08a7590b2265b9be13630c26c65d2722615f24612693a9e24ea191333ceb0d3058832759ae14301929e7599e28655cd33bc0640647590b11ea18558939d6a791337cb508f1862d453ca99be0b7a9e54cdf4cc878a78c30ef4cd3b0292763491a1860b24cc89a864ec37d3f11321ea795d04521e2c414e35cb12d4193956d))) (br 114 (pk 8 16 0xa78ff1d642c9189585b4f74ec8591f246618348b534c47c30c9713b1fe5399a16f0ff6340c33ad3321632ac6abe2163fd635c47e49891f54413f42c8799ab095a2ee22c34d3f1512c2574b68bb050cab2625a9a6938fb0a516d3dc7f8bb986998508ad43c27e26d3321e3eccd0b514a22c6693f24e0f730c2946199a99abe2da13357ccd1ae49c9fa166f847ccf0c31ce0cf42d3f276af89f8bb0b54ec14e668619ee99aa63b22ee668cf2da186af8a191f18d0bb4cd6d54d710c69e243c7e4884a321e668bb86fa7e31aa993b5b42da6193b2d5611230854ec4ec66ac2a7854c3113b57c50dbd4f52f0cf18665430ccd0cf29430c24ccf16d5852f0bf0b694a6785099aa986f8cf1d616a0a530c30cb537c12cd318f3ad5f50c9d8508a54f51b) (br 120 (pk 8 15 0x55c6193312353c3ac9da4e1869b8a18a996130ca094f266978a793f0b694e2bea884fa7e9989193b4bc4bc75a6e0fe0f64eceb49c2e2545333dd2507716626649857a4604a146578379863a897848d6d53c3dd33294f31371a635d1b09da4a5042da378b694e5055712308731eb6a9e1b57e430cbb96f2e204a2eb9a29ea0817523495510e6b0e5042da91a4ab096e2665043ac8d825877166618b6a6614f5b5413342bc8981bceb33c46cd708dada53dbd14f03109a6b94a25e27ea08b6a662daa79373348513f16e15e2dccf06794693846a4616330ca505b99e13b2e2999ee66a4a588a8861b2a30a54c919411235d5310b71ee21650442cbf17632a4c46107f2162ec148ba6f94a24e53c7589b9863dc5b85d8eb216bb96108b1c61a67989393f42c1165b9713ac7507f17642cab9330ef38c14cb88b0a4e758979e61714ccf72942dc7b8490490f4b1334ad) (br 168 (pk 8 15 0x9989ba161c69187587d8f71d69d92713b4dc859232dc6147b85a8f75dc3dc7f9d648c3ec0ea77a6626691a622ee3ac5bc35d630a555c13e6b97716e75a462fe58cbba66a78b79632be5dc2dc499d64cc30c3acb315a166498d29b9e62be1d62fea9a622625dc678459fe0ff30c679d61267d8b74dc13157ceb1f6938a08af877a6698a166f80d5ad038ae65bcb18a79970eb62c99aee68c5c462d9912368da51a3575cd1231275c453cc59335ddd90eb15748c0dc5d83a95e2fec59b75dc0ea79ade126b19336d54303519e1d6498ab9271ae528a096e8d8938b99630e78b19e69b9732867f96f0d321630a5cceb49d530ff29ea086ac7fa6642c93abe1315bc62d5f1632de3cc718eb53d2349454c55c7b87b8ab9de5b91b0f314f57ceb4ec5f449cafb8629e57cb19873ac61c63cdba9e3ecb1aae9185bd3b12313b5dd5d7e561) (br 174 (pk 8 14 0x42c9f8858c323e918618b0afa1de30d231fe7589989f99e0712c4ff38c2cc918859c63dc1fceb0b30274fc58d3729e6789b899a7653c3dce31613acc30c31d6348598bb27e61c6790b0b53dcb149453c14d370afb7653d430014944eca79435840ea138598eb1614fd3b2be15714d7703a8a653d2314114f27e91b0e0753ac9b97716f48d713bc4ec4fd2335cb709b1f624e5a87d95e27e8589393f26e09b6c44dd774cc4ccaf13f42c9f12726e01926d3323e42cc307523e0eaa18fb13f42cb737c1d4a98af87713e19e4985896e75853ccf38d1b) (br 176 (pk 8 14 0x4fc55cb7b1642acf84fd6f4ec4fd631a10315fc42d9f21e24e19ecf94f21eb7891ac6d689393b28213f5fd9f13f16f48d5712343c02a249d6d28b1862d6f3ec60c4ed6f079a4644d6353c4ec3ed6316367c758c5aae43cafa7e2ae10f49cabac6a9b0a27624ea78a9b0ebe865d572c62ae58d4327e3463ac55c75a7e6f8579b70eb1be9fb0e28646c0640653b5bcb199307f4fc4fceb11b43d410aba7646c55cc39d6a783ac9d8aba3658d4f6140b124ea98b7a9e5a8e2b3e24e4fc2954f3ac87a4ab681889fade2ae5bd4f0af123236a793f61c0c4cf89da9e54d250a1b9a5dca985ddcd4ec37c5dc93b0e54cb567453c0c491818a9eb780a5e955d8514329e04e9f91f0978d23e83494f4945dd71695f9) (br 184 (pk 8 13 0x1973ac3ad8b2261d62363fd3307fa66ecaee21619e758d6b8298868d335b429468cc58bbb2e7f897adab18918d19932ee21691b2a6f45cc48da33e2d286f93316338d6d0f3045b2e75893a161d689a6eab85b5431771a54c4294cbada9991b18b32e236b992526226646c97adab18cb80c9b3382b993155d411731317c430e989632dee6898b8218b64c4cd7704da669189b973316f887f99313348dc165449c6f9571e60df3bc97891aae3dcbba66032366b181f6759feaba6e46d851272864bc46d630df55c38cbf85da5e3dc17679aae166bba66b68499375d553) (br 160 (pk 7 12 0x329d877a5e14a858a1b3e16e2166f87f8b73cd3313f3ac63d1b21e0a54ec9f90f0f73ac0651b53c1d69990b23e03242c878eb4942de0ca863162ec759e646d5313f16f0f34cc7fb0e1de4324ccf30192166fb2e0e66b84b8d746d63) (br 182 (pk 8 14 0x38cf71a60755dcdf09b0df42d9f0f70df42d330b7187294eb21e44c42c2dc4ece30713cc6f8778df42d330f313317e6f9d69f837d3311327e25ec392750d6309b1133ac0fe7984eca54bc919c627627e97879a1631e5b9de13b21648d2f0310bba167796e46ca708b1ee16e7582c47738c38d4300d53b42cef2d41d6999272164bc8f9beab8758e309989d9ee14a5d9c61461669d8999860a7294bb3bd2f0189b1286528c30388bb1367182ec4394a30cef4ccf301ed8b49c2fc5db2e27e176918539231363bd33216718529e627e2ea939d69284c58b0cb9de16a29cbb936998a185fa7e16630d333ac4fc5dd331261430ef4cca51265aa1647cdf0eb46d5315324e43c5b85bcd70979ae7b8ab831a460e29f9c616f65cab9de9d837c5ba66276d08a98939be5dc2d4f30d72c45bb2e0620625b8389632c53f3ac24c798e31533acab8b746d4f) (pk 5 7 0xcd8d5a6e26e7584da9e27e938378930f31be9fa161d60ea798afa8619e286718d755d23))))))))))))) (br 204 (br 76 (br 160 (pk 8 17 0x4ec75875a2604e98a1a2694e54ec1ca9590b03c8553145a8e54eceb06118a7f875a265280b62c89d8a598e3ada9694d69351f45bcab8c712f42cc985bd0b4fc958739934ec4fc4fd2b18f2e660d3b3ac2e67585bcc74fcff13f43c64d1312b0c744c1fe7589598e43d9d5dce10659fe4fc30c9785f90b4fcdf12f1fe6390f13f25646c57c5509596e2b6bbb4a27e43ce110f234d116a1fe3dc5dd2f25647c859caa286885508daae708ad94a2aea28528ef2ae42ca193b23614af69255cc3842953b5bd511432c21431f4899a21d65dcc515b15b27e8593b1573fc2c5610e71fe958619330e73ac958ff50c5dd1b3855d) (br 168 (pk 8 16 0x2c22de246b995b0a3a1649c9d8a393b5f57f1272464cc02a9da7a0ae48c93875a16b9aae46c4ec938ff0e518a344b9afaa18d48d1a7635237d3535ab083fd85494a50bb90b5cc31c8593357c56cb9837c878eb5cd771472be48c9d8918d1ae6bbb0a1f62ee9993b5f5570aea661b67593b46c0bb5cd7707dab65bc14cbbae6be95d50c226af839c55c08d773ec63cbbaba7591b4ec55c9189d89f0c299661a4e3fc63827c9d17330cdf21e9a8bb91b18e26a06b4d41de9d93a7d8e53ac87b5ab083ad47494e11c52c21273ac7f96116155c2cd1b384214bd0a32ae49c50c5dd610a555cf73444dc344f311f2e6ab83c4d146c1a29d86fb5ab0abe23e326294deae61435dd6f1772be5cd7d3a26b4ae8c9a4aa38584bd17d2e643c638694eb27643d61385351f43cca3831d8f494beada1be4d468c63d0b1833eca187da7643d6106f87ba76b09ca1f60b7714f72ae46c4ec8dabe2e6a39a25b545) (br 162 (pk 7 11 0x1345fa7613e68c739862ae4fc2752701109d19693abe13f2fc61a161661433ec17d0b5dd2f37c186938ff26a2169798e43c7348980226fa1650da31a11fe0223fcfb4ec2da248248fb21ec183eda15dd2f39446c8786191b394d180c94321e4fc2dc2ed431e643d774bc3425dca585294b39c8d9ca02a63cf74ecd1) (br 182 (pk 7 12 0x3cc2dceb21e1beaf89381b50b3852f0369d606d124d118a1627890f0192d5431f51b764c3accf8cfb1a69467ded16adfa961a57bc064788e563414afa86d18631436cbd1e2394eb07398a394b54ec35c27e529be43c1f675893875a8624e859be3c84ec6f9d62766b96a13b3dc214cb0b531c6d97a1ae788ab9872be17e9f8c318e0fb29456ca1a5e6f90f38535) (pk 8 15 0x24e44c978d2a865dc9e8af89eaeee28e287a4c53ac72a764942eec39430b54ed3513d04d694674c508d17a344878d2a763e843cd10d113b09a6294ad68ce8f100118a18a6fa7e9ab520c31d62ea65a4e4ac7f91318348c63c31cc68d298d62c14ad6b3ed08c198b6147f842a46978878758ff22643d5f0ad9be3fc9190f4bd4315718e67c3446f8c39d6afa7e2e616e3ad2321e0fb0b3394eb12355d435dc0b6628bf06d30c9280caba0618324e89f95f21424ab9b4a0dac2977036b065dd5d6842ee6581352727e4e88505d83a215256b416ec68619761f651806585196a58eb0ff1d6ae9ca2ae8da7609daeeab877a864fc4fd8714330c2eeab8bba7e2b61d656d5749cdf06fa7e6390f4d4e1))))) (br 160 (br 174 (pk 7 11 0x21e0ba42c5dd3b3ac3fc1d4fb2e61d68591f55c4ec718428b89fe1feb09d6a1842c750759fea191f37c2ae5b9771be6889f94315b2760cf2c4ff0df5dd9d13f0b74ec4fd770e74ac3ac4eca199a7fac27087586f90a3851b) (pk 8 16 0x13325642c3ac70b524f46b49a9452aeec89987155f50c3fcec90b55c56d2f06146c44c9897a14a788cf8cfab655c12545201694cd2b44ac9790f1731fe4c5574946a40aa9d91310b2262266f8f71132d4a53441d64d4a52f462c0757735a0b73acab89fb166a4b8862d575bc56ca191311b28627e58857d1b2f450cff3ad7721ed299a25e42c3cc5b8a5026ca54ec95aee01546d7169411437c5510f23446c7b94a68a8a0f20191fe42c29ceb0bb19e3ad1b214b112b28642c5f875a361a25dc33c898f26f94a1fe42c16c859d625e8d90e8bf37c0046986a2ec0ee2487a0bf3ac4518b25e00250cff145256bb8a1a1e3695a1d64fc6b8b89be1869788455b43c9d0b7a160793bd3b0fb50c4ec675571835140a5514fb5dd2f0b72ee958aba261624bc64cb79734ec57cb7a562eea19fe1774aca185ba268799a70ac21c244c46d4513d11b514ad1a549551)) (br 168 (pk 7 14 0x11b37c4ec19ad6875aba0a34ecaba465b90f1be46c2166f83ea36af81f4fb4d5610aba8e10f5853515f06155c8d8ab91b6157d2b4216a3a4a1373347096d28a1c299855d332867f8b69432ae918eca361bd49c8987294a28626eab91b3846684cdc528646d452b449c42cad82ea466685cd0b2b61c27fb4a1fe49c47ce16b405b3ad0b0c34cc42d2310b56d6d49571) (br 152 (pk 7 12 0x28e02157ccd0cd2f42d43ecab99a5882fc669be2b652d272ae17e9986787590b37c42d331a12ae66a8e2ae919c2ba8728ab8309be70857ce10ad9c219e859be28a668bd1e61be2ec698bd0a2a8e66aae5687582fd0b266216ad9be28eab837dc316a1be2d55f14351449c91aae668bd5d57100919a2767085b5a15d433442c5ea8e1ce48d575c525) (br 176 (br 112 (pk 8 14 0x61c6b59f0e6a5e236afb1a1de3fc30c0fa668c337d5f3ac37c46c6f9a2ab90f089aae1fe1feaba46ae855d2709391b30c46cd157c3fc9291b48c2ec6180c8d13952f52c3446f875aee0ff2166f86f9a2afa7e25e0ce2967f861a5e002126b8a1621e2dc7f88a6f819ee68bb9ca2ee6849f99a979f600129455cb71c64ac879a2a28758ff0bf0cd34461a5e14655c334ab9a624e55ceb03fb4234210a589d6ae96e14a14618f4fceb10b55ccd4948da760a53ec4ac9f8a72b42dcbf09393a6182146195a2ae4e9a643d35) (pk 8 13 0x24a3945a85aa6a06d1ca688574d112f52c9a96a24a11b52cb52f56d1a512f2eeb6857ceb19f28c87a7e00928c0129f8fb3ac5a8cfaba9d99a16d084728468064b50312147294a68a8a25e296688bd0550e511352da52949a855d2712f0df2942952352c294e515f1a21a2a596a4d461c8589791b52cbd5b442c1757512769461cd2ada668a58a196a05537c7d91b294734b699a0aa10a2d4668af9ee19a938e52942dc7292721e469a2a2ae21a208534468c4ed431bb0e54bd4b2d446c72aba12734478885893a463fc97a96b89355b418b2eeab80a95f3ac87b4a346574574d2ae2b68694b6a5e0523455f4fc1f6d283ada56b53b3345c425e5a91b3944ec19e979c616e798b888d394d1514b1)) (br 146 (pk 6 9 0x2f449c87875a8e70842ceb24e668708cd23e49ca3ada10b49c28e858859a27088582e86f86fa4e3ad0b51c3acada6e66aba0ad42c5e839d2b1f64bc33470a16938979233fc38c214eb0eb39c9787084297a4cd0b5b557) (pk 8 15 0x14a0ba50c8d99a63437c9994b13356c9787654363450c8daba708998d117a236aeb4a0e17653509b9c21c29990b0e14bc8d866c85bb2aba8a21626e9991b17351c29433c44cd33847887099aa194b25632a9e89b86993549c898788bd29434c4cd4326e51ce11433355b099b2a0eb3853707d0d33844dccd56c4d5cd55cad0ad0b52f46344bd331d643c32a7591321eaf870d5b51c44c56c68b1a4cc37c699d6a58939232ee46d5d1b30d15dc1842dc9d6555738455cc78735575dc8992714315b5dd37070ab61c250d572561be0f73ac6ed572debfb2a1d61d6a192b49d470eb2ba05d3ac70ce151d8b334197334eb0669d68986692751c28ea1887a465dc8daba16aa5b52099a8647ce1085a86aba8aba96d))))))) (br 168 (br 194 (pk 7 12 0x9b84d58f2be51d73137246b78a9ada2a614f3ac5a93357d1b1472661e6a78608e53fc13eafa4e4ec8d842cf3236226b794a3da51d6d10b2be46ce15fc2946896d0d157442d6f0659fe0d23452754c53cb78ff48c48c7f92757c31ce1035c6914a57cc114726e49c639c2e88688bd085ac6528e16b525) (br 182 (pk 8 14 0xa781ed3b5841ec3ecf71be49d432365fc3ac8d8bb94f24e91b0630e5fd5d13312750c24e5b87b9e61d63fc93a869db1e24e57434a6fb1e21621e4cd8f3069285282bcf73454351c33e43c9991b5dc1ed6f123236495971472de24a50d27236c185dcfab3e236cbafe24a6cc3ad7f63c1ceb78a19253fc50cf712549d9354c29e9183952314f6dd9319365c46c49d2336ec183cd4f10f50c5144cca29e650d3b63c32ec184cd7764c43c79887a4ac7aa631e1ae31e75a4a2d43ac929c2a3ba21b5384284529ca1535dc1d5970df34646d911a361c4ccd38a190b54d9371416f54d937b45dc8f8314ff0b518a7590f50d8f0eb49541) (pk 7 11 0xa183eceb236a78ff08d8f71271eec7aee09398ac7afe18a1823145eaeee8a762964ec61c5cceb48c6bd8f57c48c1d691abe53c32c70a769a8775431b15cc5cd5d2de4942a6bb892a4651454d1b3262764f449489b4624ac78d1a8ab78d18f72365bc27a9da46236a9ac2e28515614d591))) (br 160 (br 174 (pk 5 10 0x584a189589fa1643c6f83c9e650c43d133440d2032b0aee684c510b06d58430d4309d46ce1) (br 182 (br 120 (pk 6 10 0x2869987b85787998ebb879a7e9589d84ecf750c998df2944ed0b0d746c2166f83e9961a24cc858ef50ce50618db3cc28e7599646cbd) (pk 8 17 0x21e06a2564cca39d625e8d86fa1e65846d0f35c23eb0842ca54bc3ad2514b46cc70468da3ac8791b06d31c490af0b335c28a578249ae42cdf0df2ec2bc3ccd731c12513036a7e236639c20f209235cb30494fc2dc42d2f1e6638fa0da1767b91a294d106d9fe2160329f93337c8d8708089fe25ebb91b31c2cc9fa1e1be4fc0442bed98d187a0221a8a9983135610639fe9291b06416eb08aa758088df0210a34bc8d8ca0e14fc8d89d8a59ae7b8af8fea9e4fc8d9d62de6f86a25e46c3ac63a4a2a94a62857825cd731c3ec51d0b0b71e66380c99646ceb00c912d897a1b106431c550eb2366841d6088df1ae6844d0eb0d449455314b509798e32c5a81e5613441b41b6d88aa0322d41be3c98e30c54ccb0d4a5023aa652c29ec7a5ede847c9f9be1662852f684e5)) (pk 8 15 0x4bd7727e27e87842d3f31c13a089833ac46c8788d98e21643d3f05298e32ceb1e438442c67cc71c21a84f4790c7254550c68920c74bc3ad0b10b4fda52b4e50d71be46c7b90f05b94321644c5526ad089d824abe4d4858124df07942c879c29f897863a5650c31d130496757714a6880e8552d418e9f90f18d3ac42c5dcc71d643ce10d727609a4e94a6841fc1fcf71460d71e43cd7731c27e57c5fd8f6344ed9d3acd08aa2565a98a2ee10a44cc71ad3ac5a97a13b3dc5150b25e2164ec3ccd74fc3cc34a3fa7628695aee0cb4aceb0d744cf1))) (br 96 (br 82 (pk 7 12 0xc8ba0ba1a80ce150f11742167590f1c533e148ca18f57c48ca193f5dc5dd3b09f9be97837c9754c4d03492e42c2fca990f36c4bc25d0b09754cdf17d394355b43ec36831c6ba5e1e22166b8af9b633e6f8eb1a43517d2862faa5889a7a4fc4fcbea5e4ec4d69435c4bc859be43c4fca78df3ac3443fc879be0d237ceb134c5) (pk 8 15 0xaf9d603a44c37d3f286bb8a5a160db21675a760fb2266fa5e2361960a7194ff3ac4fc4fcdf1fee2aa643c2dc64c9f8ca035194c731a43cd086389d9530d48784971429d7d39431c0b61a9d643c31c54c9d9d643cbe83d8cb14f31c8797d0f435c54c859d61a8f213643c1bea99d62698a113684844350df2143ac6f86f8e50d47900f9be2696a0c531c194ef0c736c18a498899b618a7f9be43c65c53c9daee296ce84ed77574ba831573276c686d94f24e4ec89b06758bb887aea60c21d6f0c70cb9d6a986f8c39d6afa7e2164ac37cff24e3ac898d5aa61fe48d8352c49c89a7a1462366d86d9d69db8a10a27e50d8d0ef07f9e66f8879b60d649c4ac93abe5dc9d9d66284b86b9fe43c8d6b41ae1a8d10eb17537cc55f469)) (br 120 (pk 7 13 0x13f3dc8592322606d15430693a8a468bb8658df49c2252f07f18e8589d8c71761ce57a7e3e80a5a512f27648c85a6a1254ac9191313425e1490b17406a63897a8a28abf97d2a62a8bb93f18e37c979231b4a50e72162ee2a8b689db8a9f873a8a19f2fa3c86d0ba14568455294e51273425f40dad294a216a295a0fe22624646d4f36c4ac8591311b49c97893a461769f9a21d618e3ac7d32cbd) (br 94 (pk 5 7 0x1770d74fc13aa7865a9610a9f9d60853ac2749aa7e1269198e2fa4d4b5) (br 114 (pk 7 15 0x25e9f9532da2bec181a86d21ebb87f9452b4154a296a1c20aac6842c979770b554c355b45cc9789faeed294a27e0df10b61d3f57c4aca191b0d14eca795d16abb89db060d15b40a4a554dc50a56b454ca193b29e276ae8eb5f47906591325e1ae5748da76d084d8b735a276e2a8a18643c598b75dc6844bcaf12f31c4ec8596e9f89f95318d27ad08a9afa11aa295a0aa16d57d452d449) (br 90 (pk 5 8 0xd08e88ee8df13439c6b9230d4790ff2463a8a582ed7d54c1f55b4c19d69d853c9d9d65bd2b0d748c55) (br 98 (pk 7 13 0x7f86d94a35c7f1531660ff2a66ba7e518939771530f328d3f37c1e62169789590b12321693abe9f897a9e1c29a98e43c32c9289387392e28d4f13f13f4d44fd0b37c1fe715752da2da3fc5fca715a10252abe1cec18a7aee4d5a31832fe5dc9f8bf9c52115f49fa4a14617d6349701152d4f4eceb1a10d0b464ac85808a767589798e43c18624831c930df4d53f09f92614b42cdb1274d44d53b3ac690a18c6a76d08aa0151e431c552949d) (pk 8 16 0x1352cc5b93f0599f64ac08d0b05b95d4eca993532ceb13f43c256af85792f52ca784992f4fc4ad3531c1b4a993527e18613a49d4301153c32d4b1534fceb13f43cad036a5e2ee8593f23617632d0f0ff13514b294cb3ac13a42d3f0934f4a792f0d886a9197d091a7e9a98e3c8a290f0c721ebb842d5f27654c8786fa6a9f82bc9b12f35c5dc50d3f37c8589590b31c50ca9a1e09236d130fb23627e87842d3f31ce12142a6598709770a34fc939be1f66389fa1e09218e7090a3687149aa4e44c4fc9aa8a1f643ca98a9a4e368e12b426a9f90f23409263863a1e3cd2302a9be2466390f09718e37c6d294d1))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 135 279 (0x100000000000000000000040004500000000000000000000000000000000, 0x1010000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 76 (br 112 (br 48 (pk 8 16 0x9b9271232ec39cc513115749ccb07fa624dc5ad4f24e928a784d9961de5d865a4ea187d85f82195aa983ad671a355cafa6e09d18ab5a8617659c7783f9fe57cb5a660ddaa657d332ae614a1a166f82fcdf1768d837d330bb48d0f11f29e09b32d4339437c8d86f90f236bb8a18d1977286b3861a9e75837d4f0df4bc9591b615410a193324e48ccb1860a32ae8595326e176a1836d772be5ac7fa666f91b4f45ec43d3f2622560db634bf10b30c10ccb1367586f86f93b0bf4ac899d64c437d3f21e62aca18a4c575) (br 168 (pk 8 14 0xb0830c9750c4cc9b97616b50d270c3a864cccb0fb2a61960ee32cff50c4f4618aba868586d95f4dc10ca08568c319642d772be5ad3337c32c91a1e0df42c65c2cc7f8ef4f4a7a660bb32c32d2748cc70b5a6653c53d272ae186a183982ec49ad607aa1a4e4cccb0a546c2ec93a1e19653c9b91f092a169383e96b46cc71b454c918bba362162d699913055855a163ecbf13321e5d8266a9877294cb5dc2fca18a1a164cd3137c12e9991305ad2726e85a623560eeab94f23628c93a466390a0c32d6196ab8ff4eca783bd3d29e99865a3e1969182a6778df0a149c8787790f48c24e52956658c350ce5) (pk 7 13 0x3990f18d11f55c42d3f37c63850d3b27e31ce504947f3ac2c49f98e32c850cb9bea080655f00891357d4101108546c9591f1670853ec1466fa1618e9590f09d48d3f13f2ae011504e515746d3b0bdb4243d43097a8613f49d9f1f51ca9db1ab08c393b30a1ca0c318a559d6a1871c6d16b4ed3f59599))) (br 96 (br 152 (pk 8 15 0xf34dca783c57755c18e5ed232161d69b865a662466955757c50c638d726e3fc85ace2be42c3b664ceb3fc3c463a9eb58b5842c7dad66ba4e1b52fa196bfabe0db2fd672d61fe36e7d8b5aa6a18bb9671b72ce5f4d2abe9b8715ad2be0953ac3ad7d54d270b708531a528c718d36abb8bfabe26c5aca9a4e50d0b37c35c938b584cca51af286b5a162d633e1b6bb96b2fe85abe3263eca1a4e2ce49d7d37d3d16b0bf8c7a9e9189393727e326a7ad604e18ea793f21634a9b9e66b81cd3718e6d84996b16b4dc34a4284aaae31d270850b590a9f8b596750d0b16b2a609b50d0b314df5942d6798caabe4cc3fc7792709989984eb2a3b6d59fe14e85abe32eab859d0b10b3156537d430bf0f31d65ac9390b57c136b5826a1621662aca1e66ba7e1d61634dcf30eb0ef16e4e87596a9182dcbf0ff2665e9b610a58c30c042afa867f89f9431932dc5ad653ec3ec6195f49c36c07ceb4ccdf53d75) (br 82 (br 158 (pk 6 8 0x8d88989191b53cdb1de49c32c30cef12f2466b84bd5710b5452712744c2ae77a9e7289b8998dd9e65ac7da9e2d62c27d85aa86938a896144cdf) (pk 8 13 0xc323661c8f89aace21647d6b13b19316b49ceb0ff19348cf353c24e7599611357c6198723e59c26c7fa860308d20c2b19e611e4ecc9aae24651a9e0ee50c46c87a9eb59b624e0ee7f808cff5dc8f9431330ee2665f98559c24e858328f34dc1751f0b3a663cd4f4d454c1dca998b3cc24cdb1852ce99913026c773565fd3324e44d4f57c35c899430f3226a78999430c353c288592544cc49c89a9e3289986359750df95acdf1233524ec0567f90f26cc2859d572d6a79ca16311f1cac98df53c32e28a862bea8859d3b14357c3c44ece553c0ba72a5e43c57cdf634be87f8df35612a13414426b56a788593b23637d5169425e6f9631674ec144b186587d92737da13560eb50c134fb4ec9ab4a32e32eab849d3b545857e4684be83564bd4f6841d691aa2d28b192f08518e43c72891b4a4bc47cdf53d8d74561)) (br 202 (pk 6 10 0x24eab9430d753c448798939435ac91835cef2866daba1e648c6da7a2461d648c8d9b609e55cdf0df0eb36c8faca4686b8858f321e23e6daca1b69e97a0ef50c48d4f0ab594e5) (pk 8 15 0x24625e18e919e611a31448c9da4e4dceb13b2a63cc978c53ec49c75a162464bcff21e46c43c3fc8791a1fe1fcbd07f0789e64694210b3ac8d9331942686b86b9d631c8793a2c21fea190f314db13322650c9f84fcff0c349c8984dc9d18a99aa6286858be87fb1a17d65cc6a9e35642cc6a7eb08ae83f98d4dc85859ceb49c59d3321e44c3fc6d82154f2ce9992721644d5f54453c89a7a0ca21e468c5594df0a18df5742ee7792721e24e43cdf54437c37c469420d5653941e6b196712721647d6b0b30b59d647c8d035214db0db3142ee59d371672d6a191f0a7a6a5ac8f91a16754c29c59ad642c8537c65cb58194eb36c054bf96b2166f8a18a18ef19749c6fa9e728a18df2d61fe799232345dc2fcf328659c6389b9ae02a5ac9994314342cdf3155d1230ef39453cdf0919ca9388d4f5bd)))) (br 98 (pk 8 13 0x13f2d41d63da761ee44c8f92354424a1ce0a32ccdf50c87aa213764c2a279aba1e15749f9ee1772ce9b84da866f8c23481be7fa861d69b8744eb48c58d0f0e88a1a46a88959235859914321e2866f8e2afa2ced286fb0a21eb0839c9ba4a26e494f72361354dc5ad432266fb7a3094a2461ae1ae6fabe2461ae2866fabe309412ca06136c1be309e65dc928758c758c36d7b16509b5ad4316316737c7b85fc4a9beaf85fcff5ad330ff1773dc3dcb54ec1e66b8db0173bd2354531) (br 114 (pk 8 15 0x27e50861a8616a9d94f2820eb32d6517d584284a0965184142a18a1aca5059913b3c4594658ab89d93f584a095a16b50ca093d0a1942b296166429e509e23e86f863aba0c353d650c2186788d214f18e789f90b5b1acc859c30d4314353c959e217713b684c2ac2cca8204ec0112b276e298d585994f4a50bb2c6266b389dac224e31a3bc6ba764cc91a7a065ad6bb875ace26618e93a7ad686fb0a1961bea78b094f1be568a7865a862c21fe9e98554ca574463442c7f87fac65291f0ff36c154529961335dc49c8faa6594df13d07d9ee16e3ed4f17749c7fa76595616a551) (br 90 (pk 6 10 0x635611751844f59908d9ae196254e7544584226a0842ac2cc82eceb24e0f74dc8587ba4e6b83acd746c44c7392731d5129418461c9388592735c42cc754531) (br 88 (pk 5 8 0x9e8323e93107599624646c9a94135cb084ec758dea4646cd71a4f1) (br 94 (pk 8 16 0x1a53ec36d6504db4aa09bd09e9430d744d6537a27a076a18a1b1a52b3214a2cc3fc9399626e49c599ae46c44c93a1e26644c9398ea88a19572825840b2a096166410b294d71432666582950b0cb4cc5ad2731c87aa24e84283cd5f2d62ec42c5d98e1969388587da4e4cc855453114329e4dc2864a9ee46c3fccb14f10b1ee9291b35c4cc8d8979eea08a18cb1ae49c50c999ee46c30d9925ee8892899a5e46c3321b6a194f3ad652eaca8af8a19332160e69b873a82de99509b1572cede93716732af09ee06e3ecbb89b89ba4a759ae1b68d8d22a28782aa7e26642c5d8929ae1fe658bf9672be938c9927594a0a623089b856a561869392f1871770c758c8da9e2c6a188dace0f753d6b07711b53cc28a1acea08a7aea0a21f44e895834a1644c42c7d6a5610f32165044ad754c4db1752c21d6286939131275847d25e2563bc17f5ad5149d3132cf1) (pk 6 11 0x54c918f314f5ac2625daae26642cb592715748cc70a9a661374c52705fa62859be07387390b5ad272469899629e30a53c9594a4c541093863a5648d4f0df4fd7513b29e544be89d9a929561)))))))) (br 96 (br 102 (br 168 (pk 8 12 0x6f4b70169de5e85389199e1e62cc9310b2664f8d212333c1de5e96e0d24f8b21a9714c280a9b701526ebdaca3288583fd43266b58b08c348c9d0348725689994f04197b595432c224e0cf394ff5ac18c53d6b37c5d01516b16348c1a4f36d476cb08afb0a4dcb3b8a30e2c693899aced68af82e94348c8987f810a46e6985099ad6266afb5af68af861a762c255d2322619e3956b075a46798ab96706357c89824d4f1fe1ae79ad65eb4a0fb2c69d8a788994314226c35cf32665ead6de8c22ca236276b0b8a01550cb58a793b2d6b0b9a2464ecb589194613e75b4a11b4ec59d6b6f55d) (pk 8 16 0x1e630ab183fd5715f59c8fa7e38e2ae6ed631a31635ad8b35213f3ac3ad63326326b3957075962bdb2aa18758c997b50c4fcabace9d82c4f30b12861de9d92305b32679aae30e10ad28a19be1869b815cbd186b185e833cbd654b13ac37d0f53c4cc8997537a187326ca86755f734bd889bf213357d750e6b2aab9bd17b0ca9d6ba8c996312f5eded595435c402ad08b5838a7e02a5ad4f1572f69daca1de06ac2834b5a47cb28c2b08b587d90b4dc216b1813a4e24649c7f94e2165781694603958c93936a1891a9e44c2861c94f2261663bd3313b2661f637d4317b266a79361de29e6fb9e2760729b81c91b53d772dc2169d92305d1ca3bc5c4ff50c57c4fd0b37c8d93e24e3fc898939361fe2666f91b53c53c4d85bad646d3b30c352a79712d62d66853b5840de6b85b02d27c35c899e227e246a7853a8672818e210008ca4f8b31ca42842cd72663c44d2c55d)) (br 202 (pk 7 12 0x1272f407a56aea2a655ca189e94349d711670d72755d049ae20933acd714f34cf30aeae27782355d3c42cc27a2784face4987f16b55c24e558999864e849d711274f45ad4f2b4df14f32e1de99831ad795750d710d71be0f655d4329eb29ca1ae5c535) (pk 8 15 0x17f276c683c4eb24e46c50cd31ca0ff57cdf54464c938df167634bdaca43a675712ea30a39427459d9d5c53312312327a4dc6fabe2463aad68df23e4f43c58d5843fcbdaca35a2f6a885ed515949eae228648d757341fea18585513bc54cdf06993e99859c67ac23bc6b8f10759fe0fe7d9be4689384cc6f37c42cd70eb1712be59cdf1ae7f93a1362563bc7f90b33c998999be46ce557458c286b18bba4e7d88fa66266b387f87da4e216b38da83fc6149d4326647d6b1270a7166b58ad16b234df13b00a9be4cd6b4f4266a892b2864f44f5cd0998c29aae213e33c59d4306bb4ab58a19de1fe1fe9989394342cb59be19e50c4ccdf0c35ac286678df266429ca24e4ac544ff2765ac8d575bd))) (br 120 (pk 8 12 0x6a4a7849c89a86b884ccdf5441f44294210a1f41f595049d711ae4294a58893859d5130c5f56112713324661a9e4dc1ee308e51270c3544ab96129e1d653d4137ca52b4654859230ef0589365ba860a319e9189d9ee9291b11b2ce286aea8224a2ea574aba860eb65c26677aae9bae234234ac3875ad65749d897a8214658c49c8989791b6ad7b0691ae0ca505873ad4f093a164ec24e928d48b76ad7b1251e630a569d69f8aeaaeb08da89193b58433c9b875a4e2162ee7796ea18a1891a9e2e29b9e60c349c5acd746c4dc5dcb18b599e9182cd4349d25544cd) (br 94 (br 102 (pk 8 13 0x1c6092092799d602712475a7e43c20c5b96b16b57ccb8d29a95944bccb96550d6112512f32eb09635042ea758b5a7e30a2d6b2ac2fc83cc1fceb50c879571ab15f2f6b2889889a865dd575c4594494c38fb05716e3cd6b0491e697824a16276b2a7e2f62f6685a50495954358427eb08bbabe65c30ab0b422368fa82cc83dc59a761de8593718750c53c50cef4cc2ae7d87da9e16e3fc7b8419d6a184ed4f4cc1862c6a793357c62cb1ae2595373cc5dc5dc75a6e26ea7862d6b4cc2d675a4e928108711e635c33ce346d51) (pk 8 14 0x350354dc0d56704919e8d85ba4e12734c71a4a14f3cc3bccf0f335c46ce3215511570b53cc8d92f15ab8893892b4a5f4ba892aca1ae8785a93b2160d74ecf705a9a65d92716128649435cbb12549ceb21ea8b520d5abe4f5996541d61d64cd4f26e19e24d1b16b4945dc6795aa889aae22e24f434c8daca1e65d5e16546106792e286494d326619e8791b0d321e4e853d6b1d62ee9b89d875ad61e6a095a16b3ad2525e15ab8856b2a308d20012ec929610cf0cf2ec6baa212f1cd1b11b49c388ab86b8b5584929bd05a9aea890a13735c33cad0cf46c92892a820f35442ed1b5c423649cabae2ca8c20f335c9d0cf43ca5)) (br 112 (br 168 (pk 8 13 0x578938c328c8791b0cf23610b2ec5f9be4286f8bf3942669e89192753c9b891a3e16e48c87ac214f1849b830a4e1a349cd305da4687a4a1f629e2ee9b9d642c2166186197623eb58b71d62cd3337cad0a310f1be5782bd2521e1d6146859be46cbf07597e15e216999be46cbb1ae2460ab4cc4cd0b37c6951b2142fc2acdf2867294a15a2661bea196624e1c69187d8eb24699891a3e5b89390f0ef26e49c87a8616e54c47d3311f5ac3ac93a166f98624e43c3ec859be6b93a27642c0c2a7a4630e29e9d83ad4f49cb703e9de9b82ee85a6e53c3be2dcc39d691a4a19e48cb89871375ec28c28c7fb162dceb0b755d43075a6e2ee18675a8642cdf0b396e1675c459d5f14f5dcb5a4a1773fd431b30755c459d6b37d3313713337c57ccf46ccd) (pk 8 15 0x16e3e9950a146c4fca78429d643d2510f26e6341fd5727e6f861a8606199e72a5e1d553c6cd4321e6681b4b113a9e88f89796223e4e8af99aa08cb92b2361beca98b1953348788997737a1c6ca8baa6eab87d9131854ec57c57d954fc49cca83e9861ca18b5ac852c468cb591f01921e9282ddbb2d6ca99aa1aca0634d3274b725e2468783ec493342cab592f0978a2594cd4943acc6822a166f8144589a635c3662480ca5e42ccd0e519aaba762e25ec878295cd63430c0accd5954358465442c8f9136141be999ad066b56ca842c5111b47d8557c28c6cc16224a5e44c8f99a25643c9d097aee36e4bd3b0978a2c581452f57da519725650c6f8bda5e43dad5854166429c6b99719754c47d5f11f55c55c8face1411453d2ea1a60df29ed29cd2144fc97b1a47c3669f887a8666aca18626647c3354355c65447d85061a864ac8f91b57d4105195a0a29d89593b2be9f89f8eb50d6566461)) (br 102 (br 168 (pk 8 14 0x58c77cc383f9872dc16a6b8b73cceb1870af3cc5baae42c14634ccf0d32dc618c79f62ae91a4e17b21449c3fcc30b542cdf0a528c3fcb71772ae7983cccf2ee2ee53c93a462ee8595e14155cbb8b5a4e2ae85828d2748d8b50c50c3fc5b9d63cc55d5f17728655c3acf342d370eb2f616e594bbaae1652c65dcf34dc1238847d8c31ee7986b853d5f3ac7b8759de5bac21e63ac3957730ea1a7626e33c7985b8b537c37ce313b35d1b0a79435dc5057f0851235dd6717f5ac2eeb393b07baceb59236cc49426ebbb8a24ae6858d670f726ebbb5a2cede8fc88daee6f55d5c43fcab93724a50cb397761d33) (br 204 (pk 8 15 0x21644c48c144df071ad692a7e34247c34233ecba4e32ec58cb9fe47d6b0df32aaf91350c59c5acb3a861c68d8b39774953b0a31e644c2bab39254ec1feb39270f0ace9da7e0df65c59d3b22665421e97b16a1aca2d60d72dd8b0491ee494978ef1be9383ec490fb2d67987da46bb8bd96b5942c43ac28cbf9e6b5828a4a0b52c4fb2ae16e5dc2dd67236aea762ce5ec734c38bdb56d281fd6b30eae8938b5b662d6c5acaa1ac218b57cab8575272ee55d9718b1676556515d16b55c33d654dd710fb3164bc065571a125e1d65ecd70b13dcaba7609255d131972fe1feb58c3af655cbba8630e928aeace47d41) (pk 8 15 0x6189f1ca2d6718ef0ef2dc8f859d3b0e357c18628ad604e58a4a0ff4cc85842d4323eb59be0a68d82dc8318b2fe9d9430d6a4eb58588d696a9784fcd757c575970278fe8fac22ba4ec70d3f26e31e59c9d847a7e75828d431934ec858d994f1ca38d6b17532679861875962b18ae96316b53c27d3737c7f13f4bc3ec928798b725ea18a1ababd90f59447c0c643d4f5ac35228897b5a316c299323e65d610b5abe4fc8faba16125c6bac6326126cf96326647d6750459c1f646cb1b5625e58d43057c516ad3f58448c65ceb1c64941a51b574ba8e186545127e758978f35ec4fd0f59461))) (pk 6 10 0xdf574b085a9420a22845846195a3e8568c213d14450c61cabae20aab28ad65413d50d61295990999be0ff37ca109390f17638c30d332166f94a13329e295a92b551))))))) (br 204 (br 76 (br 152 (pk 8 16 0x1570a18df59d4727657c0e731c50cdf31450c9196a24e5e8f10ff0c7079b1a6f863a4e628bd1e2d6ad62b62761e64ed5b5fc3c43fd332461be5fc6eda30c565d275ac5fc9184d8cb8b537c78ad6a186f9270e72f53d5f424aa381367b8eb51d5b14755c18e5a8084f71d699abe0d1a4e7389390490b0492869393624e568cb8cba4e3b85d97e75ad614382435a27d974cc32ea593f2ae32e6b893ab6b58afa162662ae27c9b07f2b5470612fc0ee3c92721627e6b835c9d51da937c09b1e4c509995a658af9862be55cbf09190b26c32cbf31c18a309be04951c4cc9f94b24650d5f6a4e100647f1ae49d5f19756c0120caae2ae6397a10b36c659232866a46180e55f2ae5acad3c575) (br 162 (br 90 (pk 4 5 0x46c97af61c55dd430bbb1a5043fc3fd3b5ad51) (br 114 (pk 7 13 0x1be4bc8f844da10aba7642c8fa821972f69da5e41646c9592707fa4e9d89d8ff3ac5fd5b1ad64d6b093892092bd86fa160b31246fb8a11264dad049089715435dc36c344b7056a5ebd85b8db5dc6356b595611612f624ebf8ff157504a3868c68ca1afe939930b0a4e4ccdf1433fd6b09f2ce13ea193714326e6f91f59551) (pk 8 16 0xb2849d5117eab8b2a865d40afad6938269fe658bf0af96b27473986b0856cad16b16b2bead8ada664dc30d430618c2b2aa205baee1667385698616b3ad352ca1960da61abe93864ca59432b64fd6b15f5d42ec61aee858369433fc4fc27485aee97ac26f85050b25e4ac16613ad18c349c9f8d1a5624e7f885a5eb098e0ad4cca1a1e12b0b73ccc716b1774bc2dd3f27629625ed29272b44fcaf96b16b28c6b8db276429ee16e36d0f11313f2be23e6d8f359427ea1aee2860da1662ad770b339d27226b589f837aee979be25e46c8788f93b29616e429ee0da47c899be25e0fa55cb592f3dc6f90f5954116b13324e16b50c224b5a666f8c721ebb86f88dabe1b69d8b08c70e737c9991b5ad5b54454457cf300124e1a556c5992221436ead861a4ea89ee00239ca097725e1ce1e6bb941544df294d1))) (br 112 (br 186 (pk 6 10 0x1d6af92315b10f4bc6ad5f50c08918614e599be3fc89abea584291b06749c9790f037a4e4bc89a963a664c3ad4306f1f6bba7eb28ab875a8656d35) (br 176 (br 178 (pk 7 12 0x248a59434bc50d0f10f2ae57ca89432968985191315f24c61d8f2d631e5ad510eb50d270eb6a446c44d2f0e543ca8830cb5a4e46c6f92f50d770b312b63c4987596e5acc99430958de1d6a1aee9f89386b92612e5b87dad636c03a2489f95f2dc216d9af60debb8db09fa4eb59d646d3b) (pk 8 15 0xdf1675accb8b5ab632e5ad4b0ff25e5accb8858bfa5ead8ad89fa56bb8ab95f44d410b59d62361866cceb7145ac75b2e16b3ad5b4ec5044fd6b18e17756cdf4d45ac5dcb5a7634637c31c6fad69aaa22fe5ac37c75aee2be5ad4b0b58fa2d67291b4eda11931d618e9f89fa1e28614a46d9321e2169f859db33ac214afab6bd81d69db262824ed135fc56c1caa8a760bb5ec186938ff2be7591b0ab37d4310b1d637ca1a7ebbb5a2b665c3ac6fa7e38a092c58e291352d6b0919d637d770ad96642c1b42454b2b6d085ad4b3948da7611b4ed5115b2be55c9f96b18e03a5acdf4d43fc56d0b12f1fe7287f98e2ce3fc4fd7737c55cafa26a0b0a1fe2464fc4fceb21e1275fcdf286af897875a9624a9f82254306f82a9fb16b583ec619432acb58b5ab616e4bca1875ab655ce54ed8d)) (pk 8 14 0x878778ff50c8d83ad5b4eca38c78ff0155fc11e0a80aa160155dcc3276c68999130bf49c50cff07b47dad5ac0926595757c18d56cdf0df23eb5a6a2be5dc57cdf0df46c2cea3a4ac28ad828d3b1374cc47d2355c2666fa3610f15f4ed5b5ac21e1ca9dab60df39c314ff21eb5a86be8418878c744c12e4491b1bea182ad432cc68c4dc62d2749418a55a86758d191b21d49585594133236ad899aced283fd676b4316858b59ca31c17ea393f18e5ad2b0bb96b56c63a5e43c42c8f9be15f21e5ad5b44c2bcaf8ef1be2ee37d2f21ea1aca2960bf51c778ff27e31d2507fb46ab842cc74bc2ce9f85dc492ce978ff37c37d1361541))) (br 82 (pk 8 16 0x56c8d8a1aae012112ada7608959d4706a4f324ebf84dd3355c49c6fa36af85fcdf4d4224012c6a4e17a3943dd434ec65cbf9fe12759c1913ad271fea1857d3b0cfa8693ab6d69130f11be9aad60122462865fd3b17f1be9391356c184ab893afe46d5f13b1271fe32e6f8d150d6b5f42f444cd108da66d4842da9226a8a8224e44c6cc898c592750d6b0a8b5a4f577068a869783ace516a56c52dc530a1ca2a83456b5444947b98a0e55ada54ec3149e868b4a17abb9850891be89a820021ee31ca098a2d4788a19be9a87f95f17b25ed094b16b2b66853b13b0bd2461772253b7153d08905ec129d82255f56c49d2316b0af9129db42c68d0b0a504615357e44f427a91a762764f5771c509b25ebb8bdb2e38a9ea821e25453517f09db9a4bc92aeed698d6a561) (br 202 (pk 6 8 0x59cbd113344124e5075aae25eaf9220df2867289d9133455d10f0d706ba167594324411a9d9a22762ee3ad4339565) (br 62 (pk 8 16 0x24ed4ac25f4ba831d612c42ee5fd5b091282b3842ad609135c5442149bb527587598e43c3ad1324eb287d8d727a49d7d2ea27630ea18b2a461236a47b91b06b88a639222d61229d9232266dac213d5f412336da9584f12f44dc5852f21e21e91828cf31510fb584b38789d150c2a2bbab60729f9ee9d8a184bd4309352c9db521be59551246938598a0b7a745133442b448c285656a455cb38ad744142ae82cda91d6b2a820ad4bc25ea182ccd14ec49d4b1413ada9584e5) (br 72 (br 114 (pk 6 10 0x1654112f28658431d51123226226638b25a82b93322627a25ea095130cad0b70ab95e4bc998a895b3dd3b15b06f2b6a18a192f2cd2724644cd1) (br 104 (pk 6 10 0x1233c44bcf721e2ca544b0899839b2616e42897976ad8c28b2ac29f8ae97d3c53b14b2a230c9790f14b0972d6a193b1ae09750d513dc2eed49e2938978db1273c513) (pk 8 18 0x495775045fc7da7e2828593715113f2fec5a866f425629c5f8bb3cc1dd431472cc50c20ca1aa2584f74ec3ec9b8931ee6185b86183f93b584770c3ac25984dcc31612ccf713f26e4ecbb3fc4dc68d2b0f31dc7d824d2b3fcc721e2b607f2dd6119355c0ff2cceb21e1665da869385989f9e627624a9b8a1a4e56c57c1fd3b584eb1651614ec4ecff2ec3dc85a8243c3cc504c331cbd13b0933ac858c310f48c28c5852321e5b8a083ba460c69b84fc7731c7b9e646c246594b5a4a26e136ad9e61d68d89d86b4c52ca9fac20f74ec31d2f0bfa768590f226a087b8639e646d3d2f4d7024aae5ac0ee7fa862b64ac1467fa86a08958d49fe4ed6116b0ff50c3cc1bd435041fe9593b584f703b9613ac4ccff31c87835ceb44c0bb4cceb24627a56ca09e60f36f56b03b9d63fd432365d42d67f92327646d612f4db0a097a13b36c615412b4f1))) (pk 7 12 0xb28b38a191b595410a09d628231ce71e2b087d90b24643c11a6f8f12469393b2265f4d107906fa8624e92aca17f286ae8bb98559435ca1acea085b9231ae4167585dceb5040753b584c50bf99d30aa097d1412f4b5068aca1de1ae97a8234a18f2cd65584e5)))))))) (br 168 (br 112 (pk 8 14 0x1432d6246c68bfafa2cec28ad820c594af16e6686885193a69a860679f62ca85a864dcad85295b4ccdf2145ac3ec5282d67fa7613b5945ad5b49c49d233342d657d272742750f2dc20ca591f10b57c57c5aca5875a8666aca6fac22d62824ec37d6b16b5948546c56c5c4ada664dc8f8b3885a6e47c99aae2960679beb2a4e56c9d93323eb586788faca0bbab66fabe23eb593b46c4ec44c6cd3b13b5ad650aba4e9aac25687790f28251c4cd6b12310e9d652893893ad61fe9199a246c6ae210b334334c5a861773ed4b0688c352c31675a86938a59a624e62d6b1370c5859aee66a867f90f59525) (pk 8 14 0x2fe614b282445710ade869a664942fa3e9e210a2ca569ca057594bf89d965614be92533446c37ce507d1cab2a8a2462ca1e616e6fa1648ccd0df1332f42d6a199a7f837cd32ae1de918aba169385ea26286216b586796b46c46cb59472ca28ebb9a2a28d88529a22f44dc6fc85a865f41d693842ace4dc5ed8b594cd1471431432d6e68bbb8a66a8a2e8d48618bd1ca528ab8c6ad6a288d88db9a5f4b299a5681865297a14a688a190b085a86bb8a1ace56c5ec85a6e14742cb5a4e21656c56d775743ac42d8718b14337d772ce55c9b862ceb21693aca66a4ab88c5885ace1e65e844ca50cf0cf5dcad885ace6688d97a428244eb1e22ae3bcb399a568668c587d9975dcff49541)) (br 160 (br 174 (pk 6 10 0x15b4fc34d2b0573dc4ecef09d9de0eb62cff21ea187d95b1710b362c5c56150c064065432965850b23e6f810d0f1d638d1b13b05d2763dcb72362c4f10669be21619ab09434ec2eeab88544cd1) (br 194 (br 112 (pk 7 12 0x1a63345d866a7e0ff5952b0fb0d2ace56d3b0bb19e85aae19e27e9d867867a8e17e33ccd4ac28e75a160ad1f69f9a605330e04ea395733432e9f96734cff4942cec595f15b2cea3855c5fb16b582cd3b2dc2f67daee0b33ec7194b3fd2f16b2ee09328ec5a160fb28c5994b2ee30d2f1fe6f8bb92b43c03a9790f2ae21e37c5b8ab92656856cad2951b) (pk 8 16 0x12b12b23e0e647cd313f3bc62c8fabe7f842ceb03924aad851ceb2be95b2a32e34ad085eda134abf8d292f32e1fea59575ac5ac4bd7b1d6216ab987256b281847712f5fc1d69fa56af83cceb1ae2be7b8ab9dead885877a5e49434cb759d3b0a598612b494af9573ac33c0ee7596e1d6af80dd473bcf307596e27e4acf334c25e2a8fb14b34c8f9bebb8248758c39be5b83786f96e69a2606f94a5684952b16142ccd0ad44cf10f30b73ec879330551ee29416e798e09ee66a760cd2dd1334444c758568ba3523ac3acd4a4a585a50569d646ca5075ab6236d089d879aee929c1334bd)) (br 178 (br 94 (pk 5 7 0x6992246c87838d0b22643c3aa248fa90ad2879485704cd) (br 104 (pk 6 11 0x8515727e7994313f4942ee4fcfb1c628a5dcaf842aae24aa392f2867999a1c233429697a8a6f8494e10cd37d0f) (br 102 (pk 8 16 0x5b9e635c2dd5f2ae16e1fe79a5e27e35c978ef4ec57d1321e2163bc718eb59c4bd430730b728e55d4510f44d5b12f29647c95895ad60cf30d6707325643d5b15f44c9d88d9676558714b2f60553ad95161256a28a195744c31e89ab6b889793b23e21e9585d13f0ff21e9593b226708f38ff1b75ac5acdf7741c2f28df7543cc89837a760cf2dd2b0e15ada505b9fe19e798fb14b3bc8d8d4a5e2966f8798df65d430ef06fa5e43c779a308f1de7dac221e958afb2ead84aceb13f3ec6b8a19de4bc878978eb1f643cdf59d7716b11b61c2bed09471aebd897a8a0512ae6f84bd7b3bc6bab614b28e57d2b2360b151d433ac4ac8987993b25646dab11b0df1614bd4509596646d7b0ef55cd29f625615a4ad256557715b43d8b) (pk 7 12 0x1ce1667f91f2361feb885b8ff5dc1b43fd8b5ac34ca3869aae4bc8d90f10b2266f97e1de46c4bc899be43cc317b2b642c2dd2b25e43c57d1333c37c30c46c87922568bb85f9be46c852840ada76ab92f2361a68795a16e276ad92b0cf50c33d1b214b1)))) (br 176 (pk 8 16 0x2260e32445295a23e14a9d852a266887d82ee9d89da5ed292211b3aca52f43cc6cc4bd7f4ec898d9b1616e5ac44d2f5dc2d66cd131e54ec44cb58b5bbabbab638a38abbb2e4423ca7590f10f44c5ec6dd7f4ec226e3aeed0828c6ad7b09786a2b675b1643da52e2d699a2f613f3acc9a7644c6cc9795f5dc43caf97762c43c55c8057b21ec789790f66c4bc87ad615f62db305ba361a687aee2ae5dd3b56c4ecc596b059af643d7765c16e7593f13f65cad8afa860351febda5e25e4fcdf0d343dad384126438a30ef37c37cb70a313442c30cdf19447c5b93a17f0935acbb9e612b23e4bcb32165b8ba15b57c65d8b1132b665c69ccbafe61cb70936cc65cff0d730e3dc29d971132fed5ad6092d084aceb25e37c4acad9e6bb8fe8bf98b6ac1455b12b5dcd094ad288d8294b73dc16e5a869449334468bb9a679879897a2647cdf3442dc16e9d9fe52c9590b13f4bc42c42d5b37c56d1f38545) (pk 7 18 0x550fb0cf2ee62d432b642c958ad885aae92892899ace2eeada5e11a879c20aa4ac25675ace2cea59570859c24ad5b334296b38b3aae47c384bbab6de843ca59c20491be356a59c27fb5a1fe9e91315705e8fa13325ead92b2367083092b15746ccd2b455c3845ecaba161c295ab692b2a16b2ae15a97ace47d45))))) (br 176 (br 112 (br 154 (pk 5 7 0x5dc9f96b0b72fc49ca19862d61b455c4ecff25656830d2315749c9d34c5ad0f) (br 157 (pk 7 12 0xc307d90a3ac5d96e4bc514728bb83fd7b4942dc73ad66987392714b4bcc32b43ec9294a0b73ec2cce721610b4bce53441a2d992f03f96e1864fd2f5fc0b61a8d296230c1f659a5eb583ac7790b51427e7d9574bd770bf8bf9f642d271dead8298b70a32965ed2f10b55c6855b61426c50d7b0ef24c3ec7796e0b7494ff097966b5aca6691b) (br 162 (pk 7 14 0x55c1bc5b8229feb28229271fe43d5f0fb296978e6ad60de0b761cbaaca19e9781bd651fe4ac85aee10662d6b07f9275aca587d8d0ad602a6f8ff1c6978bba1624ead91f734cd02dc6f21e978938b757c2be4fcb71ae186176859be0fb37d2f5ac9d06b88d49c9586fa160cd33c29d7700137d2f06694e0026fabe5285ad6513f37c3345286696e38d2f0df43cd1) (pk 8 14 0x15f0df5dc28c9796b5ec55c1de7d90f48c31e938df21e97889abeba84bd272be18b0556b6342ec234c31a30493ec5d4bd8d98df2162f6978ff5ddb133456c49c87b160df2dd77344b5aca0569ce1ce6f8ef06f1ae56d0b5941862b6859beaf82cdb31aeb586152706f1866f8578a51271272ec56cc33bc6f99a38c67d6b4bc24e77a462d61beafa261a60a7594b58759be669fea587f8df08592b614d6836b3e19a3ac878c3b0a10f695c531a1d643dad62d6b0d3048b4243c758d348c34c16ed0a46c287354312548d7510f25e246928df6b5770bf0c5ad66683e9a61a66883fceb2166fabe21617e758b58930d98925199a25656c1b56b34c6cd430a1aea19a7fb521663ac3ac69a56072858344cd50d775953f)))) (br 162 (pk 8 12 0x5d1440ba24ad608e316b58b5b0e5dc79ddd2d424412489b0e3e2e6b4a16b5fcd0bd216b30c1752f0b55dc2d628b9ab889394321608d35a93893a5e15b145430d7a5e59d0b5ac25e8589e90b50d7708d8a29d833dd519ab29ca27e27628c979ee27e0394ecf70971763352f3cc032b5824a5e092bb8cd14a234df13b04937ce505b9ee43c8d88d9be1ca37d270ee8a23424fd6b634236d0828ad6c38c3acaf481444908724e30e46c4bd6b37ccf0cf0df5ad9305ba5e3cd775c4d1) (br 102 (pk 8 16 0x8583ad275ac3ec7fa5e1de37d6510b32e47c4bd7f15d4ac3ac7d90b2566787592b27c24a7580e97f3cc7d90b2f57701a2fcaeed295d106aeeba8d980e9a55dc66d8b595430c580e90b5ed6516b092a7e2ab0a1651f4978fb17712f5ed256945dd5d4ec48c3ec5fcef09f35c5ecf74ec4949783bc5130c2ccdf49c89824e289862fe4f9fe276694a552c5fcd68049135942be2485ba7627e16eabacac2bd23aa10a2b4979130f3286bbb8a42a236bbbba0d17756535a25e286bb93b0bf9773169f80aa86366a590f5ac24cb58ff38ad187d97701525e02abbb4224eb2b0e1ee13f3cd7734488444d4b1ad4edcd14327627ebbabad29621d644c48d272ba59424ed584bd277b4f28c58618fb7956515456cb286184bd275d43ac6f8f322604930cff5945552d71) (pk 7 13 0x3161621f669aee594495270eb16b1f669a8616236269a7a15a788b5861a867282dd3f03e96e939133442d46887293b0f29a2afa7a0738df49cd107f80249cbd50c3945a8af879a7644cd152c342c68288688a19ca64d6b4ec145857a433c4bce516a344b10390c5872c6830c391133454b06faee1ca939134f57105abca9a94a12f4fcae98726a5946b45a8009272f45285a85a97a9e9350e51133454b5c5a9)))) (br 162 (pk 8 14 0x1935621646d9757c65d571773462eed88fb00e8bacaaca1770f328646cbbb16b28978d6aca1de8589f2eecba6e2865ac65d574ac51cab81ca8646c0e45d50b25667865d4325ebbace12715f2ce6f8d721e24e4ac8f9a64e8378b705d5ac7f8ba9654dc2d6ba8b759c9599a1d652c719332941fe4ad6b2160cd50c6990b37c42d3321424eb5871a5e2165ac97a660c33ac30d4b15742c99a6e28e5dcb590b4acad38455c998ab965334296b288591355c2966f8a3a160ef4bd33236b393d2b4e5079aee3842ac1eccf15f5dcb505501d5dcb28e1214d1) (br 158 (pk 5 6 0x3e84289791b394a505290a46cbd1270ff4bc8d81f4e5294ad) (br 165 (pk 8 13 0xb50938aa688b103fc939be214e516a24e44cd129405548cb5a4e0aa38cff1770d326e3fc9f0595a949c38cff30c136bba166f848c958b2a6ebb8fc937055594ff3cc05d5952702eacabb9370619be1f6bbab6978b295f46ccd0b5a4e1a63441f65999a24e619be1a211e4dc3ed5b3345dc9b85d8c356cdf4bc37cafa367087884bce529426e1c8ada5e1be8d9c21572365ac7f9c26989596712b6acd083cc7b9f624e1a6bb91337c24cb556c6a43ad8b1130eb62ded0e179565334ad) (br 154 (pk 5 7 0xab81f55724ead85a8a50ff215430d73c456c3ecb58af986a1849d5b04e96ea19a643ce1) (br 163 (pk 8 17 0xdf0939be5f86f95a7288582e87d0fb2952734415a01d7e48513a7590f2f428c78ceb2ba5ac2dc162594b59d60a26f8fb49c2c40757b3fc166bd868aaebba861e63fc0e4568f305b494eb4ac2ca57c9581caf6316b59d6286bba6e1ae3dc0743cd2b1f6758758ef49c1f69390b37c49d5f56c28637ceb59c246778fb10b37c4acff05905fa4a958c793717e2b62563fd432cc3fcad9beb285f81d5432dd0b0c996624a5b8859bebb9d61be2fc4bca50bb9be5b89295e798aa6689783ed6521693848cfb216216bb8a19feab813e9295a0f23ec9296b2dc14ea18a1893ab659c91a4a5accf092b265f9d605d4bc55c9995a72855d5b067a4e2fceb0b395a2fd0b0afa16999be43ce1) (br 161 (pk 8 16 0x2a9ca2266883ac390698724297a2ae2ae61d6715757c1de9bb160de61c33c7789bacabd86f96555d7718f0c348c30d6b12f3dc7d82495d3bc4bc3acc337d2716b0af3161d69baf632eab9fe2be37d1302cace216ab8619654dc2dc9bb160fe0ba4ac919d661c26e5baf655d7705b99e48cb58169860a3594ef1be1d61d6619f693857c8544c3ac65c3cd8b5ecae842abe55cff154cd0f718b3ac0aae681c9a29391301ca4eab8ab8d102a99a4291357ca50bd017455344588bd49c174a523444c93864d0b3ac49c97b1a1de4bd7b2662d6878ca97717722685aae10b09d30cdf07f93a37cd308546c61c42cdf0b730cab99a43d5f0211620212ee4bd7b1132eeab81bc213accd00e91a2ae5ec4980c8ba9d65b99a92816ebd99a7f87f91306fa4e928778e321615e42cdf3345887190b34485594e1) (pk 5 11 0x65c13665d2756cb28bd99f0ff49c49ccbb267d87582a8f73343ace14ac38428d9342c3fcf30ff4cc59513))))))))))) (br 152 (br 186 (pk 8 16 0x59d4727e0c758c4955f0a19b601951ccb3c4bd06fa8e0ee49c135232f609a85abe25653c9d1770d29be26665abe2be5eb8a24e03a5e96705e87249d5f6b4275952fa6084ccc12d41d6b38778609be1ab37d6751c286bf8a38a3afe6384cc913dc3acc10e749c42c9980989b28e2fea193f0352fe85927304df57cc503289210b1e5670638f29182746b8cb0eb13337c3ad433147957ce102ecdb1ae48865851d431373cc0ca1ca166f85d97a6087b8758f751c9f86b873a4e14342cc137cc510b0491bea394f0491273154338565) (pk 7 13 0x99aee1c29b8df24e28a0eed6ace24a59cbf892a464ed8d2be0bb3cc9f85ed433dc938c70c727e2ee93a4a0db5ec32c85151048aee9298e5e84fc9397735c29e4dcd73cc31cdb3040fe49d43042a4e1512150b5fc50d37026a162166098a6f8a9842a16017314bb97b50c929c2b286f8294d71be1be939822d43ccbd14338449450c9297a286494939822867083c84d98a304df5957d)) (br 168 (br 194 (pk 7 12 0x2c629e9990b167187266af8cf8ff54dc514f50454d6514f0af868a8e9b8a3a9eb18bd852d4f64c13cc39be09135c4cd4f57458d3514f5057f07b8df4dd653cc4dcbf875a4e4ec49d5314f5042ec6287997ab2a3614b5dc1ccff1c249c3fc93893a162d468aba17609a3ac6d9823c431ce11a2b19410939a22465e83acbd08d244c159525) (br 178 (pk 8 13 0xa69388592731c87842c8521e6faee0fe46c8788d98e70887812e48a4e4ecf70fb2366388f91337cc517b24e24e5990f0db46c46c9398e5e849d43093a4a5691b048a865fc49d3b2366284d92514353c8d86ba4e5e9d614349c42c4ed610d99a2216c78db50d7714314332ceb3943cc27c49cbd3ac2ee4686298e634879be39442c8788797a6d80d4879ca36c2f46d8e518a7589b9e64889390f0eb3cc51d7b514c116329e43c9381cd4f2ce50c50d4b24e24aae97b3ac8d83452739523) (pk 8 13 0x488778ff50c3ec182385ab3ac8da9e2fe42c27abba4646d5f0cf95d3ac7286b8c797a7b91b09133e63dc511b1a3366c7afe9d83ad0b0bd4ec3ac78a469a8789871be49ca28bfb4a18754c2169994351d670ff14359d410a509db4ab0a6a1821e624e9291b5dc3265ed77236b38a984d49db6e26ac9aeeb0b5a0e53ad5d64454c6ac3cd3d57c61c8f94348c49c47c49d2357d6713d1ad53c2a6c78ff0fb0fb53d2350c54cc7849d5f6b5255dcbf830c998fb5dc858f34d58d))) (br 160 (br 194 (pk 6 15 0x29e4ac7f9330bd12f53c4f57f3dc25cb514f2fec98e10bfa567591b1be0f3256a78959d644cf113310b26697ace0913ac788d11be46d5d0899be2fe4bc8d8df314154a78c72ba42c6f9a21ee4bc8d97a39565) (pk 8 15 0x3c41c5684c99a216e728b551429e4fd9b01327ec783cd3f61c4fd7f0f164c1363c895ac62c69787b8e54ec8987992f0c34ec5ed133c5770f330e5fcaf98f3260f32cc4ed630f71be3fd4315f44d7765c0913945e84b8ad3c5774f5a509a9e2d6850cb50d70b71e650d3b17744cd106f8db3ac6b91313b0bf9d6798bf90f50c8d9220d235c9d9131e4c557443c31c879a22266288f9ca38405e9d89dace9f835d3f2ce50ceb0a194227e4bc50cdf21e628584eb068a5652cf728618e9790f236574344e52440f29788fa3650c584a18979432364898a1ae3cc659630f750c9790f2365e89d83ca8672b62bb8978ad0c751c2c6709130f328631c8d90f1ee4898a2072446f9a218e43cbd12b17750ce55fd65)) (br 178 (pk 8 15 0x17d52c29d4f28a2444aca58a5a161ae7989393b1ae0db514b313b24ebb9ee1ce878bd94b28610aa98bea7653c20c6b89da8616ea7aee2f6a29ca14b28654d271435dc52d4537cd10b70b73ec658d70334bc50ca5a162562968598e1273ec5dd0b37c87877daf11b0b722675922569c22961ce2dd3f04ecbba7e9292205539c32c489d636c4fcd713f0915dd3b3dc3ec4ac91a4e07949d4b31c1c2a1a1e1d64fcbb9be628314ef01c9b6234629d621e24e43c8586a728688009b621e37c8d0eb24e24e6f98a348a78af9be0d1a16bd9ca2ea6da8a6080cccb03336c6888d8c71d61d64aca9a4a09fa4631c7b9ae1366d91b53c26cd12443443bc7990b1a236c69304bd) (br 190 (pk 8 14 0x3155d14b57c3fd3514b34a0e73155d4ec5ecaf8aea761d649d536bc3eca78448f111b53d750c1226236a7ababb827ca194b5d427ca595361c4ed7b48c24e9283da8624e7883c8f1286af82f4629ae24a3c85e8e16c478a760c74ac3ed3b30453c53ce51f6143294df4bc27c97835c7fa96a98519533c43ad2705506b1e4639c291b1a17b0ff57c2454329e60848c9794330470aea276ae85ea6ad0891a3e0023941b64897a2d44ec9795f24e113294df30448c31db13853d) (br 154 (pk 7 12 0x1f63c8a50249b6032514df0a9a4e4eca28f26886f94f0df50c6c59b2be23ea989392f23ed686884fc7925ecbb4a7086ac8518e2d4bd34224e24e85827a4627624e8590a1ae46859a8a1ee1e6a294a13f3cc4ecf717536c53ceb2f4f1) (br 208 (pk 7 14 0x4fc3043050b49c1d6788759c29594f23e44c3fc8f875a56296859135fc39452c5d8ef1ca6084698d3c427ec78f15fd2f0c30759823c58d48c2be50c97b1a0c34bc5153f0e51a21fea2a4e608d69cd24a634f1078b1aa78e28c514a6346b47da8a34678afe9d8244f10c5125134a78a50913c5ad5dc3947884694f3041d66b87283948d3053b0f1182a7aeeae8a183b80e4e149d5f1930391d649d5f09d4bc0e4bda8a60857cd13c575) (pk 8 16 0xf10ff54c9d8a9aba38aa28b38618d5a9e66d3b1ab1a329e4f57b57c2ce53c48d3d5ec24633afe33624ec78aea7a29ecb8cfafe9db8a0fb26c3dc798fb1be9f862a762463cd2513b3265ed4f11313b04748d3f09b53c67d437142bec395d32e12225e6095d74438abd8e17753d06709b09b3fc385234fc26c91a9e13646c26cc10671ca305d14edab5dda5091a7e0eea791f1136ac244cb94b10f50c9f94513f29632ea792728a60abe25650c46d9712730453c27d9748c9f88f857da51be3854f0791e2a1aeee28759770c548c8f87f9820c10e4a584898a1828fb8aa9aea1254ec4ed532fe346bb89f9536fc5ed3d17764ca283b91323e1434bd772a6bab5a14325e1820d697852db14ed7b63c02a328bd98a1ee43cd116a2f46f83fc878eb5ecc157c246a7945182ba8bd9531453c41fc638c10e73ac6d89f8bd9d63046f8d22fe4eca53143fceb8928bf9be1d693abeba85595f09d4bce16b58d)))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 135 279 (0x100000000000000000000000000040004500000000000000000000000000000000, 0x101010000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 76 (br 96 (br 152 (pk 7 13 0x195099b463564ccf31de32a758b38a742cdf57c3566554318f4cc959270fb24e59d6b246ab8789230eb5ac64cb78ab8c9ad6919ae32e938a18274c51de3ad3301d6ac9387f8d596f50c93ad66fa9e2864ccb789390b57c5bcaf9ae9f855cff15349c2fc176ab9fe31cdb078aae2ae9383c5574ec3ed3f35c3bc1decbace1de3267d97f4fcb9842d9749c7b43ac85a7e2a693abe19365cb387da7e32e93aae2de57d4337d6d0b39be49d3d) (br 82 (br 158 (pk 5 8 0x37cb596f0df362a9837d4f57c938799532d61f64ec899ca36c49c899be63561) (br 176 (pk 7 15 0x12f16f2c67f8b68d286f07d96e59d8d1912d4ff37c13664c5ada53fc3267f9be758a9a261ca37d2716b43c1d65b5434d43ac59cb5851a5e54cfb16b16b2a67d9ca0bb16c3ec7998e25e24c24cf32d454c49c7d8ff22c5b9673acdf4fc3ec0acb18939f6758618fb28c3229f96a1912be49ceb32c0d42c9ca1de6da762460d41be26b4a08521e1d535d9313f37d8d12312f684275ab695d11c51c5784e8875dd11d17158d5b54f) (pk 8 18 0xd70368438ca1dd6709b30c7f9be46c9783ac9b0eb35d3f09b1de87832ceb19327e6fa4e127164e5087adeb989390f4ac3bc5fc30d6737c0c9ace859be3cc5ac759ae4ad3f0eb4ed5f0df2de0db6355f16758c14e2393616e49d730e54ad430df21564c4fcc9878b42f08d599365433e78b8a32ae887982847797d0850ba9a86d37d930f32364bc3cc37ceb12336d352fa1becaac6d883acdf123236788728b19ae1de2844cc6501d97e2ac878d5ae6369bec9b7a05b214878b18e564c3acf1075a7e02fb5ea995f4cc4d4a1a1e4bc5dc6b9672d64bcfb37d8d0f11ae1f64d4df5bd4f))) (br 182 (br 32 (pk 8 15 0x2d6ab855d3b5745d8a19332ae2ecef18e2864d459a4e28609354c938af96b50c9a9d626a578b595328632c599fe0ff3ac3fcfb2d6a791313f2ae09f3ac6f09faae2ae9994f3fc22c558b35ac5ac55d2721e9a91a216196938c98b315732cb39fe2a6618a1a261fe2ceb58ef53c3ac32cff24e42d352d418e2f8b30aba86658bb07d9fe2aea194f2be42ceb226629be10e50cb38ae96b55c5ad4f2362ce2c257cb3a862ce50d3504387244d4f0ff216ab9be43c1fc44cc531cdb) (br 52 (pk 7 14 0x5ac21493a7642c8d8778c73ec55c6b91b089a9e6390f36c3567990b1b6191164fb08744c53c36c7d9672265ad3321e16b3ec6daae21e55d3516b16b55d3f2342866d8b30a12ae7d8859ae44cc537c30c32e6f92f0db44c6d56b53c24e4796b0db44d431972ae5ac89a7625e2166f85985196f3ecd74fce5) (pk 8 16 0x13b57465cab8bb3bc4d459a4e0b59f67f92707fabe5ad4305d0f35ac63d270a71664ccff54c42c7585ccff1d6a99432c29a854cfb15f3ac3ad6b53c50d1337c3cc46c7f0cbaba5ac48c5ba7e24e9a89d96b53ceb0fb0f35ac9a94f31c879ae09a042759351ab26a48c43cd706154d4f1574eca183fcdf21eb59131131ae14235d572865d9b61fe4d41fe0ca4d90f1842ccbb36c09caf8fb08753cd72f43bc00b35c8512703535c613ac50c9790b22621644c4d04d11353c114b094f00d50d6b04554c850285533fc1157d0798c6b590b2263093537cb507d8cb07750cdf27618e43cd722629e50c9f93514327e5d8a19531c555db32fe75829e2d6a185da7e7f8a1a266f832c3505a80efa85d891b6229ef68c986ada9d63098a0670bb26c2ec89bf2e890a81a80e936da86da1e3082dc859ae32c31cee837d5d71431dbd8543dac883382dac638ac6853de164c31d5d7459519413e0d4612d4e5))) (pk 8 14 0x31a14f3cc8d844d6b1a92ce53cff37c11a6f89d18e6d88592323626e1d6a191b36c1e30a9531533fcbe9be1be1ae31d1339453c53cff14349c2666d86d90a2ee628e54ec50d2314327ab5b7a09337c3cd2313729e50cdb16b1372266d889823ad66f91a13631ca79caca8d2ae89f9270db18aa986ba462ba26a1cd4d4b537c57c49d351912f4696557507faba1e2a78598ae9d60ff694fb4fc5753d0d72160d753ceb22627a638639fe43cdb14f18d54c9e8c68eb18d3fd3f37d61)))) (br 120 (pk 8 14 0x9394f22613337c8d8619760e25b8c71430d75049785ba9e4fc2ccc7584a50b7ac22a6246ab842d272fc1362ce858b7a6e6f9860b749c8592331c1be85826d5349ccb0d59be2c69393f12755c1e66f8db53c91aea505310a798e1d653c50d271b43094a5682fc7591b0d731c31ce51a45b448cc71bd06d55cb0875aea22613675a82658fa5884ccf714f1ce758a79e646c29e1a8a7b42ba84dcb329eb28958ef0ef3ac8983e84e94aa787b96f29eb6ac21d13ad57077a162ae958f34c42626d83ccdb5d436ca7aca27e53d6124e6392f0db16b2660aaa1877a822daab9d607a59855d2b1333bc0fea9a4e9892f32cbd) (br 114 (pk 7 13 0x55c29e6f95731c6185a95732c53c0fec89962245aaba13b684a78d0adab2858a822dab08d4897836aae1d648cd09961432b4c35943ac1f4c7113254654b55741be4bcc70df2ba61814c7f16a65adad88b686f56d574594224deadaa1864cb6a86b08a527a032a0b320320aa3accb0a7aca1a4ad0a1aa602e47c4da9e03530c4bcbb50448d3d29464446c6fada2a61aea786b92f5049e94a5a814ae2adab086c52f4fc61) (br 112 (pk 8 16 0x8d90aada6641bc6d90f29e5845953d2b42c4af8116659d631d610c7594ae8d987b553099942a79be1be878979570df25ea798e14236c2565098eb2842cdf575b12141126f89598e53c31d3d0850451b56127449c618cb0bf1866f858a1e18e25e618fa16142c49c9992f32c584c321e12b24eb284bac27595a27e42c6d8cb042c7f37cab85b86b32ceb2360a68783f8858eb22636d651232266755d0b68fea098e161113504c716123631c3fcd28b2a4e659d65890a16e2166f87590f50ca089fa7626642c584658c53ac4f49f92329e63aba4e89217754c978b3a7e2664bd4f2262a650ccb0bf43c64c65ca793f37c8d86f9967586589f92f37c8d90f19521e46c6548dac6d89433325d8ab87f95f2ae4fc6c54f3ac57ca989f89fa5eab897a9e6f90f3146c48794327655c3154f5f46344d89d98a18aa78878eb18a9f85595712732c50ca793706f4fcab8c537d315942a6bea7a04baee6291b57461) (br 94 (pk 8 14 0x758ab852898aae5045ad653accb0a51661e655ceb36c36d0f1bd131594c705897313357ca1ada1ae50463a62cc824eafa624e831d6d0759124c4450638939aeb68e211b35c46cab97527a658aa0456c43bd31131155992d42cc62854d3f18609d2244ec973cc6585a9666b90f23622616b3cd3f0f339cc70b2996654de854c410cb1fc32d9324e216326a995f15f50449d3f29e6bada758b29b62481c56d0cb0d894a6d8979aebb91b0e743c2e614a7d82949b17b25cf321e6ba7e2ca236584b388dabe07aab94f0d9aa657c7d55701949ca099624a55ca093f29e6bada75832caf95727e49c57cd75b429ec9816ccb49d654c461) (pk 8 13 0x1a114a1236c4afa621862ae758d7059a5e6f8684eb0eb35c918df1541243ac4bce707b24644c4d12f234166979232563a8555b5b11bd13b39c6f961019575991572865f4ba842d7537c39c6f941665312d46d41369186ba7e0eb21e37d3f0eb53c7f437d4f6c437d995b4a519711b1b71ae758df53c6d41bea7b260df35d3f6c4cc85b4f306953c8dabade84fc55cf71b537d6d0999e642c91aea1e60f655cb593f37c4dd0b25648d650d71be5d4a086b8eb16d12a35cdf57d994c461)))))) (br 96 (br 102 (br 174 (pk 7 14 0x54c6187d93355c26d0b2362369d8d297b075a463ed2722658c9d89b867a4e65c5f4d092317b2a693830c193fda9226d1889833c5d16e7588998312754cdf26d430df1fe3ec23c93abe1cd55d3b1631f69182149313b2ee5ba26a787f8a8a4646c48ccb977675670ff26648c57d0b01ca1613e30c5b9d61d67fa861532667589fa166f82149305d2dd1b5b42da0c90aa8653c898cb96f4fcd0813e9db862164ed9707899e9f9131a561) (pk 8 14 0x61a8655c1dee6a6649c18493a9e0f357c05a7daae9183ad4302ea16ab87987580e4b73bd570bbae6a184bcef0ef3cc8faa69985d85d8f30f33ac8daa62c69d98609f9e69d879a3631e44c1c53f0f30d72c461ac675a9e1d64cc42c7591350c26c1745b9d6a7865d0b15f3ad5708593607275a7e6fada1751932ea99abe06a326ca8ceb9a2defc86ad956c45bcb3aeaa9850d951436c432aa1891a6259d75091a86d2aaeb887790b25e19e2c467caba5e9f855cbd2212c455cb74ec60d530519f61a36b57b0fb2be7591321e54cc30bdc420c27590f2fa1d6b683f29dade47c8985e8c2d2a9e0eb55c8794f27e6fac21be4dc498d9a4e44c3acff1770df59d331432ce1d6618bba9e2ae99a46266136799572165ec37c5ba26af8176988ff4ec919130c359caf83ad1353c44cdf6946d4d2823c396c44cdbd5f439a2f5a558551)) (br 152 (br 114 (pk 6 11 0x27a286ca95716713355d8d15f694286758c309fa4e6b8ef0ef37d6d15712754c9993b2be26657cdf0ab96f27650cff1f637c99853c5f97f2be758fb1673fd275ad51) (br 111 (pk 7 13 0xb687d8f327aa787d89b9e6ab82083fdb51b75f5275442aea89674cc15cb396b17d0413fd3715716a3ac0657d49c5acb3a660fb5453d06edcd6342ee58ccf9676353713d2fe59d3324eb88a18d5a4e2ce99adaa98be8b707592610a5ba6619e4cc4dcc35ac072d28a1ada2665ad513fc2a2346b98b6aa675a4eaf82ceb596d57c9e83ad5f4fc5c459cb98b55b553099ace16eb585fd6b49c5ad5f5450b) (pk 8 13 0x28669455d6d1a55445d4d2a7e0324fc32eb6aae2d6ba84daa2938b18ab93763455da52fa27e2ec55d275b42d6ab89b92732a30d5f00cad63562be9ba4e6954f5d42ec39af7a4ea899e2e25b457d7d1712ea70d2307155c2e24196d2ea10aaf84195f55ccf3bc2d6ba826d572e657cd28a9ae25b4ff1772e25b41157d14f48cef0eb12b246a79372a227e4b8ba9712a2d289f976679e615f3bc5b4ba8bb48c5d44fc5c52754c24e64d7553c4fc55c9faeaaf842d9309b1b368d275456b0ff2d60c2be96d0d316b2fa32ebaa9e9190b14f4dc9f9e66b80e4851ae16b49c85857c3904da9e91853a16678ab9de0322d6919aeba8798938f353c35c858d1a4eb5933544f1))) (br 182 (br 114 (pk 6 11 0x116678df1862263bc55cdf1236359516b2ae4cc2c81a90aae85c4f10328d244c5d90f1d64f8329562c433c35cb12d419) (br 111 (pk 7 12 0x43c2ecff0a73ac5791301b46929c0e4af166498998bb13f24e2be999d60ba49c6ba161268993e0b3a1628653d273ac49caf12f3fcab12f0195ac89855d6b53c032c9a7e28653c0653325e49c8dabe5b8b394f0eb14f2ceb5a860452ce7f822aa69f8ef15315330d270394bc2ce498b724e35c59cc342c2ce498b746cb50391fe07205a49ceb10f44c16ac9ad6a7864c6d0bb3bd4314f1575ac7e4d724e02d2ceb581696757ceb4fc8d) (pk 8 12 0x29e29e9383b84fa4e598b70a793e10a5888d2fc05a4282dd5d24e9f94e26629e5588d0452765a84d893a9e4ccbd1e730cef046bf2788a782d4a79fe5f8a713b186779e609b574ab8c7a4e12b55c0f6aba4e9a85a857d2729c4aca18cbaceaea7e14e2dc9396353c2867587f94e30c10a75a9e44cf314312327e10e939d62ec9784fd4342cef016a4e2c63bc79a9e0823cc49cef234f133c1e65384d96e27e5889d93f0853ccbd05385aca88d09385a1d69d89399310b5bcbaaa624e5ac75a7e5a81690f02d4ecc30ef1673ac684cb8ef1fe9faba2761a65bcf321e0c78da2c6cbb2657431ec995f49ceb53cd7))) (pk 8 16 0x7587d8b198d3adcd14f3c41d61898d21e3fcdf08f24608f50c79a9e1ca3ac0a5273ec3cd330759fe1e6af8a9a4e08f57d3321643cdf226a887b4bd8bba66ce8a993d6b43ac87913014a6e43ce6aa2d2ae25f448d750189fe0c632e7f891ace678d70ab13f19ea19333bc63c8984f9fe6f83acef13f34c7881c9ae0726f91a2661be7f93a1a533c35d1b1be72aba1d64cc6353b2fa2669a83fdcd37c49c85814a661be33c6b850c852f449cad7356b13b075a4e4ec99ad69e83fc8d09324e2a233cff21455c55c854ec37c7883fceb266428fd9673956b575bd0c6b2631aaf8c985ed430414dcb3bf2266d88898cb9734dcb3b1aa98208a1a665bc635972fe1bf1a59d039705570df2261d649d5f4f4156b58cb96729e7f8ef1e21572269196b061ad64e8d20ba286918b3ad672aba1e2127104d312719e758938b51c15ac5b9be04153c704d4a6e59cd75d595)))) (br 94 (br 102 (pk 8 15 0x10f1e14cc125250309e61e699830a4a0714bc4bcf32ead891b54c216ca8d8a66ab83ac43b62a7ada2f62f679833c7f54c9b854d274c449d4f024a4a53d3f14f0f34c55721e1e646c176a194f27e929d6b2857c1921e46c759a1362a0864c7f2621fe758ccabe1d644c999772da4c55719950408249c9791b2ea2ce99b62a9ae23261d6a194104934a5942d56d4fc71457cd0b4a594b6b320316641e6248b29f63aca9a4a53df958426675875a860635cc1863ed771d6a1861a625043acbda9e2be5c5333cc2dc7e54f5841ec798d70cf38d1b0ff0f71d69b92729e57c57d3349551) (br 78 (pk 6 9 0x1d643c2e279b2a186584a890f2942860c8858ba8baaae53cd3176798afa4a1c635c5cc1ae42ad60e2af8eb3cc34d2554531) (br 90 (pk 7 14 0xfa5d44fcba96f266b685d4d74bc34c5bc99ada92875a360fa25e46c46c875b416b2364bd275b5f953c2ea3e82dc7f0b75c44ac8599e49c42cd725e46d6d55c2def0897b326a56113d2da0e2798eb24a4cc5b493a9e2765b46dc615842a66b8e346ca513326e1d626e4cd4f3cc38d1b1274940e43ad4f2c249c92b5213b35c2eceb2661ae93893a3652aa20d355c3ad99045544282a995149531) (pk 8 13 0x310d4a8221e3ad255b439a43d650d2a9eba9bd0d71c624a7589792526621eb296628655c928929a685adad882ae5b92f23650c55d331dd2c292adacc8af9410b699ed893321e52824a0c94f594ba8baaae0d354ca795733c2ae699ae1a655c35c69a9e54c1a6a9a4a938679370b699e2da42cd30e31de9994124eafb329886787ba764dc8583ea4e0825d91b17743c9985790f29429e9d86b9573ec5ad2502549c85877a6698aa239a2864dc998b58eb53cf314a0962951b0d34943cc9291b5042aea1869a7a0324f5b124a14f3cc1a52509e8a7b26799253ad650939a6ba8678bb1a68db2a13334c33c6b9d61c65d86784fcd33ac99a4a19e9790f06b9d68dada1ce16521434d57127544eb04292e2166b85447112e3764fc95b2627e859a61d65d9e612e2a27392716d193594595513ad254c461)))) (br 112 (br 168 (pk 8 20 0x938c328c8785da362162165f85fa1e46c850249be728b58519be55c738369532ce57ceb1de2d67d8988eb17d54c34c7587599eb587595742d430679860ab064eb53c17e93a761765dc57cdf4dc1f66f96b1de998698b5aee8789992721e5b8938185273ac216a19ca3bc5ad0f07f21e5da462d65947358d18d4f5712b424e928998b392742c42ccf37c37d0f1ae46c4cc48d0f0a09768d90a10f50ce52942dc2cc5b95f49c2ba938ab9fe9d85acdf4cc8587fa462468f87582dceb584878af893a161ce42c9991f5acdf30c55c878b590b37cd727442c3ad270b70fb5dc7fa661fe9194f0ff12713624ed19462ee59ca78ff3ac3fd3350c0cf1fca99f62a624eaf9d610a1d652a660a6859be2461be4cdb31b35dc2dcd99234c55717d14a1775c4b746c1fce2853c7f6946957d1cd5944edb3584cd) (br 48 (pk 8 18 0x37b620851bc064cf15701950cbb14f47caf8d89864bc2ec6191f057b6aab95f665651531372cae693d0a1b9a55cb2b32b88214af26627e3324f8939460ff19e7d8e326643c24d0b13f1169195e26613b4cc47d413fc18d232ed2505da461772ecff21e2ae2daa9ae25952f09309faca28255c9fa16578a189b30cdf0bb1468d8734d2ae2143085652b4cd07587590b2266f8a30191be4bc8d99a0df4cc59d632ec4bca180c92f53c2ec859be579990bf57c43c8d9aeb68b680c96d50c46c3354357c31a2b8b6a66a9ae21b12fd3d29431aa18918cd57c4c46649899aab93d1235749d) (br 204 (pk 8 12 0x5b91b13f37c6689d80ca66654124df0df33557099b5a1cd12595019634b690f1a52daabae216755c10ad88cd019366daa8616b0659500c96210b4fcdf13f3356d0508da6d4b68d99713352559437c0653b0192f65ad9f0ceaf6bb8065f51145dd570e6be21d642cdf4fc0543ac8792333525584286c68cfb5a0192f64ad776742e6ceaae1d64fc9587589f92f3353b22603243d77585411431be46c064bb89f97e46c3ac8989f93710b49c8997e6f90a032728654b6ae25045b4b381fc49494a191b4ec27624a6e16e9f99a03216b4dcdf13b33e6554307f2824fc4ed4314337d612755d) (br 216 (pk 8 15 0x32e635cd09783259d410c98327045dd951772e67058d54c6353d066b2aab8ab8df5f40642fc37d0f0eb2dc17e6f9764286f9ca049064729620bb13342cdf1253aca50df07b09b37d5308db2e236b390f58c16e0c80ca9e2166faae66ada06d39437c8506f92f21e6795e17e5986f96e1d6618a981fc6f55ca198d0df2dc8f850df930c7e5712b41d693893a7e58843a5d9be43c494878b89d65884f8df21e116698679761a60cf2c54f08b5ac34c55d0b37c1a6589863695a0c8c990f00ca5ebd864cff2faa98b1a9e3263ac6cd3155ccd59437c578c303213f4941562dcbf37c5d90a11a72835cd30191865dca79be4e877c4926e53c032a99be2daab8419251272c6655431575b5713355d) (pk 7 12 0x6f8978fc92325e6795e17e598ae96e30c49427ab296d3941d6a0925019594852c429e59d2528655c37c87a5e4f4a095a11f25e1d6b391b13b2365bada0fb4fcbd87d0b1654b68ca8bdb9a685255941466f8388b3a821669d89393b2dc50d236755d3343ac6b86f9233349d))))) (br 120 (br 86 (pk 8 12 0x18648c30ca08798df0eb27653c9b9276f55108d5847d0859be1533ad272d648c27e858858bf15e69805ceb24642c79986b29411271ee57c34c91a9e13e9b8afa7e55d754c41665787b9162a2584e505faa2584064a0ac617e42d2716153c6353137ca514114348c55d3310b2669f84fc75a46a7854d250a750c29d4f0929d624a9d9573bc55d0b49c50c999570a50a724c53cb716255ceb4dc28c9995727e2ee5d89d9c697853cb725e0392ae5ba6e7985dd2f01caa29d8bb3dccd) (pk 8 16 0xe321646c146d8a86127326a194f27eb0849c89a86b886faa20e32ac4bccf17650877899a6e49c4cca786793629ebb85d9270bb3dc918b69732ee85aae27e4ec4ed4112353d612dc544a185ba7653c2dd3f0972ce2ec9f97701c9713bcb74cc57537052a7627e151295531652c29d9d69389d84d93b4ccf749448c9993b1332ec1ecb08ab9767b85d9c616350499a169783792f16e25e928979862621eeb68b728699858d7116327eb28a9aa255c99a6e1862bc5b4a52461373ac9997b2dd4f3cc1b32dd3725e14a2825b9ae8d99a19a6743359505185a35c8d8e50a309324679957236668738a081ca9e678bf16e286938a099a0fa504d70d746c855b4186248a78855b43359559419a248298fa6557507354f3347845bdc51c56343eadab084fcd31952da2dccf0c348c30c33c9f9a6938458cf10a5284b8e326e49c5ec5c5333dccd494b1)) (br 114 (br 168 (pk 6 12 0xc31a464c7f9be3f21a933ca79be5285a83ed2719e2767b867aae5689387daca18639a594daa4eb595f15f2d6999be9887d9271ee33c8584f9d628c9984f86795aab87d90b37c3fc28d3b584cd) (pk 8 16 0x618939432663ec35d0b37c33d1b25e0fa0fa469422c25688d96228646c978b395d17446cbd9612da5899a071694b28568cd2baca9bd0b519a10a10a6f91b2956d1840df33cca8074c30cf55c4fc938fb37c4fcab8fa568b114f1f9226a189195e18637d3134266aca2761763353313b53c33543052a7e29e9782a8a550c53d3323e27e8584d99a6f80d4cf0eb54c54d4346c2fc37c6796a2c44bc8d8859be66aaeb683356d19514a32658ccd16331ab6a8615e65426675adaab8595a94f5710a1885a7a53cdf2361d653c8d86f97e2aca1051a861ae8d99aaeb621422e2019124899422c56d042caf1d6b28b6a5e15d20d2311357ccd16d0192dab094a2ae1573345ad6d5947e4b6ac2236aea761be6f53d0b5abe4f437d6d4c599)) (br 168 (pk 8 13 0x2210b9a869191091353c68c1fe759be46d5d0b717348d6513722649c3ac99a4618f53c4ccdf236af83ad5326642c3fca992350c1d65ba36ae84183fceb37c1751b14f26e79acad480e499875a9e29e919e62dc3fc9990b16e6f85d8d197b2ce5dc6f95e24699b662ee26e11ea79e637c8d9aeda828db316e0fb0e41fd4f1b34ccf30cbaa657c9990b37c2fa3f94a0ef26e0a50e54f3cc0e45290b37cd74c42ee418a990b1d69b83adc349c5ed5f29e1263fc3fd7716e998b3a4605d3fc3ad272461de3fd332ec52a4a0ef50c6f8d70bdb9ab28d79235f43860c8064cfa9e37ca569561) (br 48 (pk 7 17 0x53c9f8b893e0ef33d2f0eb46c6f89791b146082236718eb27cbb1271315dcb091f0e312742c7593e568878a30bb1469782d9c646c1fc899be1460c66f9d66184bc5386face3dc8fa6657c32a97871a4a9d835ceb2764bd4f2361b754c32ea994358db13321be4bc9991f2360e254c35d636c5410191332c6b68a0b32b8848d4f15f23e19d1c56f4fc2c6ceada24e4fc6756d6656129430c30ca313a035064a51612b469) (br 204 (pk 7 13 0x61a86af82e685b2a37c1f437d9521eafada32e32a5dc5dd9d1754c4b6aaeb88fa85db6a1b52ed952e228632ae0aae36a9f84fcdf5b46d459d6d2e292aca2ca39a939130b55dc2d56d19d0cf9627d8759be9f8518d597f2d464c75879a7e55cfb4ec5b5255844c450c2c4cea7644d615043ec8597f03157cb387197624ecb913177236a08899774dc0ba918fb1ae9f82fd670d75841fd430392ce9291b4ed5d) (br 216 (pk 8 14 0x3cca183f8d755c37c17e6f92f4cc06449cbbaea176b1a8632e25e50d634ec0644ccdf0eb236ba81fceb236b1a9e16e1c6a191b25e25e538cb96353c34c7185b9de4bd330b525e6faaeb6863c4dceb58c0659317559c2c42ed2f226bd825e5d9135ec106e6b260cf50c89aeaa9865cfb1233267993b1972c61e66b9d643c89a9e29e1d338d2316d64c38c35cf34c429e6b9d61f611e7590b37d575945d449d7b0eb2ee2ceb6ac610619350dcd1232ee59d7517712f59c0e4bbada99aa616512365d950df17358c89b9a5dc5956d55d7119312f58cb380cb826b41be0c8cb9331e6a98cb8498eb1feb3ac6b6a8205d124a09230478ba28c174859be6182693b32e2ec9f1770eb2166f96e11b5043dc2464da4e0727f893b2ea184cc24d9754c859132c65dd375c448c4dc859be0724ed1b35d5d) (pk 7 11 0x19e0cf2cd6d2ea2a65ed650cf57449c4eda16742ceb694113b2826b8b68298b75759d3ac2d444cfb0fb4ec2c6978d59ae43c75a9e1e69985b91b575231b716e106b0828c83236ae97d2ca2ba595cd075aba595a11250a34bd7517453c38d251f91235bd9d0e3694be826c8592338c2469d9ae46c504ca96327e75ada32a4957509b12f38c3eceb594b1))))))))))) (br 204 (br 76 (br 152 (pk 8 13 0x57c4fca38b9a96b58a39be0c72ae5ccbd1572d455ce11beca84ad472761731beabb2ad88ab842ce15cd251cd1472aed28ab94709b1672b54b2b60af83248ca39d6658a18a19fe55c57d37063ab6a39ad36c2740656d0aa06a639ae5e8658550c25a8a38308858cb31d5f0e71933ad6b0d72b639c85825d5f28e2166b80eab6308b596a6f8bb84fc7f9d632e738df5ac38ab5ab616b2455f68437c35cad865cf70cb31c6ccad9be99abe2e606e7586cc49cd765cdf2b6b5b5a62aea0e15ccd8836699875ad61ae6fabe16b6455b14b176494a186116a5eaea4f57d) (br 160 (pk 8 19 0xa51a13ac3853f0a518d3ac3153f6a46a49f8eb16a13d3445d8b52ae4fc244789d6075f911a1a22b6728aa30627e17a2de3086b93a7b94a628bf96727e2b6ab855d8d326729c29d868815478b521936a47894a35631c4bcdf21e70b3abb8d68e144c3cc738428bb15b52cf721e226226af9be2343fc3fd2b2164fc0649798e0192b642d3f1774bcdf21e708ab8ff0393dc55d0b0b74ac9791f3954510f1d61e28984fcb59d62b68984390f00cac26f836baa3aa0eefab622e646c878c70a1b626fb6abb9c212214737c879c20c54aceb1e21833ac3ad930b31e2bb8789129d8314b31d689b5221e17650ceb2260c2b786b9e20f14ecd11ca0df184e16545ccb08ab95b2c26f8c70ad18e978b5a5643c4bc4aceb2b6684e50911ca3dc2ed0f09fac247cdf345455940a12ae9d8ff3940fa42c728af9ee9d91334414227e75a7612b3acff0ef1614ad77236708bb9a13155d) (br 162 (pk 8 14 0x4d4ec52d832ca17e57c15a529773fd6b32c5ac3ec4d49f27457ce730c1ce0c861861ad69a856ccb57cb28ad95f19359c06406461a4ebb95742c9f8a193f2967f8b58125435dc1257304960ca5a5e6f874c68d6b3ac0326594b2ae85885a7e03252cff0cb4ac1675cd0b4bcc715b43c63c49da10df57c2dc8d88d9be0b749c49d4321646ceb0af9a349c6fab62e636eaf96764d6b01535a032e6a5e1f61a32cd932b65ac2b5a1594e5024e9593f25e7385b9e66381c8b300cb2e24eb29831e46946b8db2143cc6d8da0f34fc1b5a12b4f70f743c56c9f89f9435acaf873a9603213625c59a8652d2f1b60aa8985ac9390f59443c79aee342342bba5e369be1c223643c5511a1265ad9313b073a4e37c8dad6ad9ca1ce3cc07236c4d0ca25e4286192f1b4f70390aa6f84882a9ce4bce5294d1) (br 182 (pk 8 14 0x2163ac6f90f13f25e57d4b0fa832a180a91b4ec6942feb5a9621ea193b31450ca593b2d41221ae3fd6b16b57d4b0bb95f774d885ba169f839ccb0f736d432f430c9f8d897a7887d95d2967284684940bd6b11b1ee309ae10b34aa587ba861ae9fb42224bd0b712536c49d6b31e43ad08738d70356941e4b30d763cf70489ae1d6a598e43c24e75893a960191853f37cc50eb13f31c3bc4acc710b37cc521e708d08abb6272aca1e64ecab90b21e16655caf89fad62d6c790b3ac32cf10bd15742cdb0f137c55c9f8c713f25e6f90f38535) (br 112 (pk 8 14 0xeb2ac60d5b25e1be43c68ceb5ac91873862ad648c979fe0df57d130eb01e95737c3bc56d273ad655dc14ed08658859be1be75abe31e64c50c24d736841bd5b59439c67cb39d664d6b0b39935ac979fe16b31d2315f44d4b0b78e2b1a21635a75b3eb58344c71beaf8958eb1be0b748d5d0959d61d6b99436b5770eb0df1d65bccfad61d62e66f8858eb5ac2867596ebbaca43d3f0bb96b177574c51572ba214bf0afab614abb99606a3bc224e730c2ee2b69281aad66285997e28660c2955b32c0d4c36b467c2aca5b0633eb989faee14b5cc4fd7b13f5dda50a1922032bf85fa7e2d6af89f8ef56d8d18309d196bbabad087d8bbb4236c2fd6b59439c778fb2ba143294aeb2631a1861f65b8cb1ae2ec77a4ead86d839ca532ceb2ae7291b4ec2ee7592321e0df5dd4312719d3ed57058aae1226196b4ed35) (pk 8 15 0x43c39c899a23945ecaf92f0e55ac918ff226a580da91b625753d26a1be34264d6b25e48c52c918f2a5ea185e85ac3934442cc54fc1a2afa7a1a15ac1d693a864f442d3f25ecf8488f10eb1c57e4e50e29ee122729a21ca5a8728aa0eb1847887d9a3395a50fb18f17eb58ff2be31e685f90d709d183184c303cb1a34abd98339cf73153b0c327607297a2624e1965e864ceb1be62837d273445a8d28795433140e4d116a9d8628d134a2be6f9a14fc12f2767b9a237c5aa7abb8bb837ceb50c1e4788b54ed352941e235c628b51a2918236b78f124e37d4327abb8ae8f10c734437d5f0b51771ce628ce9a29da7e0f74ec4eceb0db1be3449eaee25e16a6fa7e1d60c535d3f495ad06d8892f448c4ac37d0b246938738df50c63c91a9611a9d9a215a296759ca03515406a9386b9be1be75a7e52c0647ba7662aca1b61fe6f85e86290b37d3f4d5a9)))))) (br 112 (br 176 (br 78 (pk 7 12 0x4d2dd270a324e73849d430e72d60e75ad270151ae7d96e0e32dd2334c4fcad96b0c348d0f1432b63ac9f95f05f6840964bcb304b0ad1ae9398643d6b10f1d63ecb714a6f84bcb301527e56837c4968414e575271f602a778054ad9f69790f2dc4bc2dd410b75745d042b620154bd410fb0854bc859be5281de7d96e43c5dd2f48ccd) (br 86 (pk 8 21 0x6f8858cf00c83a4fcdf1b11148787d59442c89abe1be97842cd30d0a164bc8791b0193fcdf0fa1757701525e52d251770df10f4bd4501952cc309f9be43c75913075acabba820ea0327f92f22603234a7756549c878064d35dd6b07f8322ae9592f24e43d3514310f5ac9aaa213f0642ed4321649c032a280ca7e42c495272fc2dc4fc9d96b18f0fab282d87d5dcfb13b27e9281792b50450492a1669875a361273ac1050b0ff1454fc5dd2f3ec52c4fcfb0bb42cd313f25e5f8a092f44cdf2142ac9f9270ef24e61875a3643c2821c9250e730c3e816c7d22c1246307d2cc28a588ab186368318a28da0dabb8674e72cc5d34c9112731a1d6d28e6a8a0da07a31aa2861a76d896b5945adc50c312f515a13941f637d773424fc33c4ec85aee1bed0b9a75460ce28979275c4362b883ec4925647d415dd9d09f8922a23e8b8a4ad281dc1251327e1e9a511324a1f5d51d51d4105dd594cd) (br 102 (pk 8 16 0x42c9d868aca056619410572ba2b655c9185998f1ad5dcb2a767d8a18b2a76574ff0d88adaba9d89da46778aea7e1d62ee1d69d9fe4ac3fd3f5045dc34d4118648d0f2dc2864fc5049f9575dc30caba761832ee528438b32dd453ec176528a31572dc2dcc313f13f5dd413bc52c9f9232ce246ab9c62465dc9f850d77504ff21e978bb9573664bc2164fab631e2f61f638d8f4bc2cc918ff1f643c75aee0b32bcc7aca9f8ab8b6a5e0ef6cc1bc77a5e34263c77aca93a9625632656c64d654ec16e41aeea09514944bc3450f46c42c61856d2728cab90f0ff23e44d410b9a5e50c124eb0bf42c49c8fab6a28064c3226186978ff52c10657d655445fcbb85fa160a656ceb4fcdf) (pk 7 12 0x16857a4e2867d92312342c0bc7d15d46c87828cb339450c1e4df2340f24682d8938ff0ff50424e0c9f65b90b05396e2825f9d6176176bb8eb46c850ff01cab607267a5e2768d9ca588514fb2824943ec065410429274fca8a4a5f91b0519a22868d9ca09b06444cd71133444fca89132fc514e50a714654428d3f14b35c7937ca5)))) (br 146 (pk 8 14 0x12233c0d65191a0bf5c450d65143504851410b2a8242836a4e4bc0650b18627e26642c852fcdf21e07f0ff27e6985dc6137c87aca3626a4f68759310bf5dd570612662ae678739d6a3ae20cf3261be43d7708321eb5aca1d6594c686f8bb10a4cd775c5512b42da49d510eb16d544cf2940e737c5950f23442ca53443ac3ac93ab624e0bb6c57712f2eed2850543655571830af5dc245a90d48eb0af28eb3bca7b4d6ae22e2ad8f2b42b28778ad97b2ae10b55d475c56d0572161bead8adada28e9b8b28f2adaa1aba2b626e50cad84dd0b246d28a1adab89411933061d642d770bba867f8a38ff5b565544cd) (br 206 (pk 8 13 0x99851ada15f3ad770a31a25ad2721e16d42c2da858ff16d5ad4b0bb99a2fc5dcfb0bb97e8590f266a39be2da59c1f637d772daad8a18cd1beaf824842aee56d3321e97817e3088588592f335b110b11a68a4e17e42c694469621be66ada0cd3ec6f85da660df334d15dd571a5041b26b58a5abe7343fda9157296cf8a592f18d0d34cca5abe2e64cd575dcad06fabe2aecf8af8ff26631a4ccdf17b2669790f0345c55cd575dc32e66851a7609d37d7757541) (pk 8 15 0x39a0b763450c3aca5b1a6f91b544be89f96726e28214649d7150cab89d94146d5d0184df29428c6f91b14b4bccd5b4244b895d2ca5b4216a095d1ca2e25b413e7f8e724e4e9a60b75743bc7fa82668b892728a68a861273fc0af50c669fe49c17eb58bb94550cab95b42d711271b10ff4ccab96b5dd5d16b5b42e6858fb26e2fc42ccd594df17715f51459da900e8cd5056514b5b52f02fd8d5445041aed4aeeaea364283ec6106155c0c2e2b2a32ec684ac5dd3355da507b26601937d0b2f638a286859375ac37d2f24e2868d826261ad6a5b9a2862bea394b6a405446cdeb8a4d4988999431435ac714ab8bba365ada531ab8aa2186266a18cd35246cd89570d31be335515f4362bb837d5759c4bc8dae63265bc245c15ac5cded0d994750c1be41ad62be8d82ac3d236d4aa23ca46d71594ad)))) (br 160 (pk 8 16 0x7f856dcd6543cc5181a96e2c432e60d3b03fcf31745c4a55dc555842ec5dd6717756c44c3aa2ea761e6755770551fe0aabbbbab08ee8a18af6c4174eeac228e16ebb8af495a91a11432364fd732b6e0aca0fe5c429d9727e47c95837b2a2de2b65bd574ec23e6faee0ba8d8a18b79834ec89875aeeb0aba22627644c7056550c37d672b64955103ace71de698ca9be0b74bd132622ba5445752b0a19570b717f3cd3f4ec98a162ca5dd2f12f44ccd1bd1653346f4528cd2b4115952c4f107b99a2c45c4a528a0b52442d48d14a0921e62a99a35243c798df0ae83a668a55dc6a4668a544c11b2d4669c60727981c9be29446a8ab082a8a50879be28e7999a11a1ee5282a99a19aaea760b73dc47cdf0cd3cd456744bc4bc738f74ed2534416e46d5119a1654ec852621572e27591321e4c4ad09891a54525177584bd) (br 88 (pk 8 15 0xd29f6ba9b115a15a939130cd2940846683accd50c3c41f4cd2b5951a52ea10a688e55141ca56a7a0fb1576c4214b50f33441a2bbb3e66b3a12f52c10ad8b3ab686193f0eb4f45ada526a3c44bcb59ca1863f202ad288d16a7285a8e5344a5067a3616e694f70d29ee16a699e615a25e469caa2850d770cea8649d713424ec5dd653ba2e212f5dc68426dcd4ecfb11306b936bb8718529e6a29a2d299a2e259448d3b26a5dc2862485dc494ec4ecb2a96d887b91b0a33c44bca587b92750ce55ac46c21ccd021394b55b56106996d21419e49d750d327a4895a0ab9f617755c619e6ba8e695a6681eeaf9571275acad39531) (br 208 (br 152 (pk 6 10 0xbaba8e095a2ea928fc8af9335b429610a4a4281093a24a5a84287daea1e637db11771472b6b6837d275c52533456c654b595a36224e2b691a4ab69e22d65b4e5) (pk 8 15 0x33456866b2a2bea286c4850caaca56a7a1a225e1d637ca1a4e6682b62a99ab28a1aba9282e8f2a96296a39452ba2d452cbd1ca17b2b65745dd4733451cbd4956d13f24e44c2dd77127494495a526a3c449c899a23946943ac35c9124a46cbd18d27e122694f71be688fc868a7644c9a96a1136940653d2767294a3064bc6cd6533e2be898ee8ba8aa136d2aee1864946952f0eb37c03ab2b3e44d4b06fabe594cf85ec212166cc3ecd725ebba7e0aa012b283ecbd6953b3342b65a850ded0eba7e25ea5bba0fe4bc4fd5b00952c5ec4bcbda96d8bca694cd0c319a16b2cca596a0b54fca196e46c0cf0845dcb299a56d3f17f24ea5a4a5eada1775b4d281a81e61ca5e12f0e487aee5a8cd0f71be1bed286f8aa5281b421234d1089ad615f5ad8d11b5ec2be6190b2ca2a88d1b15b4e551561)) (br 94 (pk 8 15 0x9b96a43c1a6928a395a46c9e84793a1d65ab2a15e1d6b095124a2663ac8505b9d64cc9293a1d626ab08a8a4a5a94a1373440f33ad4729615750c344938eb56c89b9aba852cbdaca2cab980eaced88e2855c759f634444d4b695611a507583a59c9baca2162ee42d4326eab9610eb56d2516516549551334286b58a8947147334594a3b529283ac859131ce43d6531a2869a9510eb1ee24a9390f2d6a388592f236a59336c56d0569a612755c999252144949d16a16e2ae9296d33531) (br 104 (pk 7 11 0x51ca599512329417437d2f25607237d370a89ee37c9f05d14b3dcc30f71f65299a16e1e2a392309b0f1495950fa0393dc56cdf3343dc7d8df24a52a4e0ba0ba25e5dd612951312721e093b9a52b260f737d7712f0b0b265dca52144bc585775d545) (br 102 (br 82 (pk 6 11 0x50c9791b1cd2f651c30d450396555f1b10df51d6d0e69be38a42ab60a32f6d296d0e6b4a5b54b09d2daa2ac21865dcd297d2da2d5510a396d56cb087f92354525) (br 58 (pk 7 13 0x1750a2aced88ba96a5741d6a28abaee16e30caeae6e68678a1aee2ba61b3a08526d5b0df0fa55d310abaee28628ebbb52286b08858a198616e1f642d47246bb9611fee69130859be988aa28646cb28a191b0df21650c8da8ae6aa21976c56d) (pk 8 15 0x97a8612f5d54b13724ead8e198617615b7357549430c48d7757452d650192ca16550c5954b37d450eb1655dc51cb2ae60c32ed231c559c1d6e2ab6ca829c29c77a8658450cff2dc5751b1e61373ac34d432963cc2ccff14342c899be1b12160ef2ec49cf150de502dd4742c798bba463fdcd4945dc3bd270319bea591330c55033cc35946c55d08db6221630d45734216bb893967595255447d42965445ed4732ef2897891a9651ded6c56d09b825a8646cada1617644cd6afa35a7f898a4615a3cc6f8af35aa38258718209f6a39234bc28419e9297625e48c42d312bc33cad12f2d493077a464dc29caeabe05756c37d5f28ad681ac3706b3ccb78ab8f34dc5b5511571be3c46b4eb50c89859c572eaa2a163620556c5752da0eb6b5255941de3c50b1433ec919134bcb71271655ec5a8798ad3ac16ebd8eb16ad69130cf95a0633cd7b0a715a758b552c46c56891a4aa88b39b11675d54530c39))) (pk 7 14 0x1c66f92f2362364bc57d3d0c99bea18af8eb52c49cb6ab6b0833cbb17e5449990a1a917e4c433ca5214a1051cdf25eb688f8b6a5eb096a1fe0826359505ec39584b29951b163430cc9b8a0de594c6aa208646a8a0df4bc1162e98624e51da50a2ac2468a1aa252834ce71431c55acc316b235312b41be939131420c31f444ca88bba9651ca52b4f1))))))))) (br 152 (pk 8 13 0x28626e63829da50cb14e939be1ee48c32d274942f6788c708532c6b9252f43cc49c7b8bb0859d631ce74943dc3ac6ba4e0c74954f1e43cc7b8759760f2938c76c42e6d88bfa4e6f98a0eb2b4314216629be3c88598e0859d63ca4a70855830c916c454cdf1651651e430c3ca867085a97a2de1d654cf0a4e3845ea4a28660afa29e1d731d470f75bc2447384e9ae0d7244eb0399e632cc70a79ce0f64cceb1e55f075a7e1ae5bd47063a4610e7b83ca4ea7aca0ca5bc266cbabe24eb29be14f31452c5d9b635c2ca48b625e83f86f99613a2286589229e32cbd3c41e66f875842cdf214390cbabe60c50c5dd4765442c35d7730642b4a29649c57c859d607b13e13e77a664fc6b54724e09f51d0b37cc530575) (br 160 (br 120 (pk 6 11 0x35a27626a9590b5144fcbb88594a1e6468ad6741a58d06ba5e1ee1be53c6b9e69f859d3f2c65150b0bd3ac89aca1be50c16e6d875a861473accb2365eada12b3cc8589da8644d5d) (pk 8 19 0x6741c292836ac233aae9a20e5634635930c71e117a6b87987858d3dcd121e394294e14fc0e17e4a78859ae4fd8d33a759771250b318e2160faa59933ac4bcbb21e46cd705bac250c8d9b60874ec30d0f18e0fb63ca58c721643c3dcf335c50cdb23617729e2969f90b28e9284ec99a962ecf30a395f29e216a59cea191b3acc506294a18aa185292f31c87862a3670858431c414bc3ad433956d1250d72f40b69d98a2161a2958db31c50d0f23621e46ce10db11b35c39cb08b0bea46cc51c2758b09cab2831df91c2236688a19caae9220c74bc4fc7589798e4283f91b2b42249d0a50c350c4bcc714343c5947595d46c910190192e660d8d2ca2861ce43d2f2360aa122ce93a5298a1b328e43d4309146c24431ce74bc092c6ac20850648d943112b297a04950c53d2f0a7863a7ec69c50a55b56101a892b295d395b1)) (br 96 (br 162 (pk 7 10 0x539864fc32c6fcc18c1ae675a4e47c0e51b0d71733061aeb797537d0b1271a330c5bc49d7f3067d87f9b627e49cd14ec5fc688729f62263cc46cdf57c3442e68591b2966f84696d3958f0d690a08d0e5a11e61e6788e560d2f) (br 190 (pk 6 10 0x14f2963429782d49f49c8d8294cb0b394a24e57cd752c54c93a9e75875848aba1fe5d91b36c1228d9a206a694e509392f1a40dc4bd8d294df) (br 208 (pk 7 14 0x7789194f5dc9d86290f1e6af8d103923643cdb0aea9e1b6af8faa76758bd98d065234e509f08f22618d7446f98f226a794310b4fd5f1ab1f637c64d4f286bb80c94f13f29e27ea59be06672a5e09286a42c97bda2de29653d7b0a586aaeb8a0eb7b5f50f11cac6a76b68fa8ff27e50c8983da9e4f41ae8580e4d730d3b1dd18a0fb37c72ada9786b99d27abb85b55f1b4a5) (br 214 (pk 6 9 0x75427eb78b794b60c7a5533ec60dbf13f13f68c494d1ac61254ec9eb260fb4fc2353b5bd9109f98e1fe1b6a79be13f29ea995f216758af92f06faa657d3f7758d0df24e0d249d4f13f4bc4fc5bd4f5dc1be3498354d75) (pk 8 14 0x57c57d7b13d5742142446d8469ca9d84fd2f5cc64cbdabed289f89d97315337cc50692ce1ca37d2f14f57da56340df35ca786fa5e43d8d0c990f37cd983953f24e9d8a78728df6352f63c1ca43c2169f9bec6823b1eafada3564fc938a7837d6d6348faa6ba8758fb1a237c1a48d8d11b69d85b59353c37c26c6f86fa7e1b69db4a34ab68d2a9e1222f6a7aeacb91f0df0df5753d5dc3fc9390f2f64f423468a7652c1be62b1a1b61beee9253ea15f64d8d5b424eb686fa9e1bea5aeac185797b17b356a599f1bf4fc3449fade296216b797b17b5fc65d7557c32e758f31ab3ec688df0ae9ae1aeb7a7613f2de9191311b63d4f1131be9eaee2ba52c296cbaf63ae67d7f13d644baaa629e3624ec91a960c552d7560dc5))))) (br 120 (pk 8 13 0x5b87399613b39d2b12b36c2245b8cb0b71969da1613e9191312b14325632d2712727e8586ba46468bb865a4e1668592f10b2569f885a463e828691b4a1224ec959232169a94a1864aca993b14342c898958b293b42d3f1a50b72362a94a728938978da1a13446d91a13f12353da51f449c49ca79d62769f89d93f7144fda10f34bd450df0c31b4a52b453c3dc3ac9191318d177694a513aa79b632c2ee7b92f0f725e48d4f1a125e32c32d0b24693913344bd) (br 60 (br 104 (pk 7 15 0x14b28a226af9532761ee9a8be83dc3554c0d54301921e31d4f0b31b57700ca564bc9d817cc71be858f312b0193cc85abe10213e7baa61e627635cf71be43d770190195fc4ad772dec788443515d2eaa9b8a0df0d5350e11e636a7e11331d23) (pk 8 14 0x294cb0cb2d4a786595f08d6b432d6564c2d4594c74fc3fc2166f91b21e29e4fc9196e6b8a5885a7e2ee15e91a9e494ae98e26a2363ac2ac979be25e9294a659c214f48c4bc5b8af9fe2167081a9ae9f817c350353fc2dc5d8ab1964b81a9432a62dc7f9660b30d4db00ca7e6b9ee1ae8780c90f01a9fe5989a85b43554c16a1aaee16e3cd652be42d3f37c3ec6f80d4fb0a9a4e6f885abea18d181aa4a1a30d4df4fc0d61a9232be32ebe8faacaa581fc190ff37c5a8179462dc0d4919ae24655a9e0191655fcc79770194fd2518f2fe2feb2893b0627ebb9f61b60322466b92e032a5a9e9d9d61433ec844738a59aea78a5a7e2962a625c63ce74fc695931930e725d773dc3f29297627e53cc717718e53d6f21e06e25ea794b16d2fe5dd3f12f5bcdf294c5)) (br 216 (pk 8 19 0x7f2fc2fd2327e22661830c6d23643c9111b0494d49d11b21e3466394a06a3cc06a9f80c9667b90f10f0e731c3cc3cd3f1667b95a2342cc2dc065a521e25e5dcc739c53c0653f18350ca590b13f514df03528a37c879b618e7092321438a7b8a797728a714df22431c5dc0653f37c24e3e9ee36848c911770913269d9ee0192150f03926a6f94a68848d4f17726a5953f1f51534fc064ff14a3bc53cdb13f35cf709f43c1e65f58d3065942ca3fb467584d4a5274c510886a1bebe9352d41864889f8c716e46cd704925e1666b91b3442864891b36c39cb50d12241fc174d706ba766889198e46c18e4289a8ba3452f294bd13f3a231a5b45b5c554c276c9b061a2978249532762765141254f3ac1245b8bb12f31c6b8859be9faca286306a79655f4e5) (br 36 (pk 6 14 0x2960c75dd6f1775d49a98d1770e14fc3cc63d2f52c9e8598738d74fc9e94b3dc4fd0f12323639cb516333a5d4a59d6236ae89793f29e574e568436c30c53ceb314708a79cab2807d3f1ca5f491848cd11b5e1) (br 114 (pk 6 9 0xa564c39c154a53ac15aa796e1f63acc727e5741046b8c72d4039844369a564c69442d5f0b3216b29534fcd1) (pk 8 14 0x53ca592f04502f1667b854d272163cc5b9d612e52c8583dca54bc41093a4a05ea788598e1d62ccf71f48d9ae0c31a41fc6392353c53d1b36c3ec4ecc30f32a627654cfb4fc30c5d84ec2f3eca50fb28654c618959fe59897879a9e638a7a1e13f2967990b13b29654c3fcf33dc879ae0fb8443eca7aee1fe598c721e6d89f9532962a67d94314336c2d47d84eca9a7e52d256cc34a7393f09d9cea58a1a4e574690d0abace893893a160d2918ae9e62dcd73acc509f89fa8a53c898bb3cc25657d3f14f5dc879ce34a14f3cc4bc7382daca9d879aa69f85293f13f4eca195324ebb8a19531ae4224d5452ccf73447e4ae856a9612e31454d2753c294594c54fc17649c7398627e49ca78beaba62a8618a53cae88515d27cb7095a4a42cae85b92325ea7848d2f52c9e98e1768d850d4f43ce1))))))))))

set_option maxHeartbeats 0 in
private theorem part5 : ClosedState 135 279 (0x10000010000000000000000000000040004500000000000000000000000000000000, 0x100000101010000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 68 (br 96 (br 152 (pk 7 12 0x1f62fe59d6b085b9e0ae7f877875a9e27eaf92b3cc0b6b58939fe2e6a795f37d871232860955f4df0f30eb65cc28cbb9a67c95ad6b196f13d0fb29e61c9e9676d44dc6f8bfbba2d61be7f9236d4b387f8f3615b1091be2136da879b0a59dd50f34ad575943ccb284f4df5bc2c4c3a86286b185bd536f459424c2669bad64adbd55d71) (pk 8 13 0x246b08999632ca26ec28479136941d6a192326644d5d5c40de2c55d1231bb09d4f5cd1377b4ae8e6b4ab8869a6aca82ce4288d5744cc42c75933256ab847887ad6a195d099aae9a893a7ab8b7a1576bc3ed3f16f19758c6c55750c136cb8134373cc6dc3cd575ac3ec5e8f34fd4f0f313713755db1614b391f0b31de352b394f1572365ac0726f92316346d4f039306a19361b150c8509bb821cac287889a214b15743ec5ac6f93f13b246a7ade2262ca9f8b2a9ec396321e1633eca7aae1d6226d4abab08999831bd58c898498abb0a67437d5d37a266b5aa61374cd671fb2462ae7f82c47f1d604eaba4e1d6b185ba26a19615c4cd)) (br 120 (pk 7 15 0x2ca6785193f0cf55d6103490a09399e4294a654b1058da51536544dc3ad632cedeae227e0494bc8da9e59ca182bc5ba9e7988513f0eb58d2559448ca7828cb150c3bc4ecf74948daba24e4ec67c8d8eb53c4ec53c799253ad3f2c62ba53d57584cd049ccd2fab0849ceb5c424a9f95728625e79879a6e1c63ad4f594ad0858579a630cad1431e62c69299a50531) (br 48 (pk 8 13 0x26c552d473ca5035dfb2948506f2b44fd1f2c21be98827e53d6f0b558d6119504915ae69611956156507991b5bc20caf93321eb1ada236ae815c44d61049abe7996a14637c3acf330c32ab896123e2e29895a15f0833ad432822ba5b53f1574c45d1411855840ae1aada52b320e2a660de1aada30ab88e78419335b4215b5157157595310b5a66c291f175b13341248f87591b14f2a66f86fa3e0af48c55c99a16266a189f9be2ae8d91f3356d19926e13626ec2aa610aa184ea3eb888daba7086643acb19676f4c2ae20d33fc53ccd59433c43c9909593f55c6655f29e1b13ac1aed8a7eb19e60f33ad1b5b40a27d96d58410a34c55cbb157334f34c4bd) (br 94 (pk 7 10 0x34c5b56109558cab91b0cf2364b87856d49c2cad4833c7d0d31633ac87a4a3c243cb7a824cd6d2144e8684b521e4cc58c899d630e3327d93355c5b41bd635041d6b6857acaa789992529e16d57d4117f2ae5b4a19635843ed654fccd) (br 112 (pk 8 15 0x6193a27e23eb399a23eb78a993d1632824f585332b88214eb10f1be21e6795e2cc37cb71860eb2144cce50739ca46d6f2c42c446cb3ac6216b790f19723e29ec3857891a66abb6221e55d993356d11b0990d746ce509d92e49c75c9da6e59c1fc75a9e0b32c457851a66a19570eb0b350cb596e1f654cb590b37c61c33d7146ccd037cb73346193aae87592b0ff67c2d6cfa862d6a0866a2613a16e2465199a2ba7291b07f167574eb0fb2baaba765b561) (br 102 (br 216 (pk 7 12 0x2ce6dc48d8753c5ac58d4f1be50c8f8c2a66ab8ab8aba66a98b396d5044ccd2892ada03f4ccd589bac6c2ae21b715ea794319712354d871230b715eb684d91f6155759450c9991f2462e255d1b15324692899837a6e53c8f967246d489b9572d62c446d1f6155d) (pk 8 15 0x7b8b79de2ce9291b089ada0fb3bd6155c342ae8d0aca2d62ca5ad2715d2d69d9132dab0a8613b4948f85ad270bf9675acae9254ed611672c2b28bf82cd432ce5fc8fad62d64953b5b53f15d4dc65420dbd12533a9bae20b35ac3ace292515d50c1627dace9d8c2a26a0853c5114f5acb3873451093ad62d69b96716e146494b123eceaba2d61f971d3b13f67c89858a9e0a2d68588df09f8a2b7b3a5f44fc59d3b2260a2a7aba0b1674d6ac6b081fd9f34a186b195d05bb9ab0828c7f2c657487b0ab2858cb7a82494ae90f26614644cc308712f3dc939131ae5a843877a166644fd6f09f9deae96e05b1fc0c67196a29e574b191b3ac4bc574f74ccb15b5e1)) (pk 5 10 0x155cf11b286ae9711a94f46a5610552262bc5a91f29e2fca10698de47cb08b0986568b1))))))) (br 112 (pk 7 12 0x628a798e46c314a79be39414242842a7e0d73955d0c721eb78a195327e6f8c55b457442c2cc629d643c42cdf4fca1ac213a9e813ab5a7a53c8d90f14339416b2beb3b4a6b4de9d606d31c5ac42cb598e0c7164856b53114f2361be584e514f10b2466393ac2aa23226f437c8556b01f57d310df236c289f8d8aa6136a194f14327e8f84d91f3156d09d57461) (br 152 (pk 8 13 0xb192709724e63836c615945fc9b9670613dc6382ed372c659c3ac6b44aa66af879ad66f84b93f2a212e7b85095113f42cdf594c51271737f45ad910a79be2a63fd671b10afa166385e89511a758b39de93b5a0f32be42cdf2de15337d2761436c266858b5aae5bc6dd5f24e5f4df4f42ae6b8ab8cb214638a19571573bd272de18e6d8b78c38b72a23ed3716314321463a4e0b63153f2ae6faca608af8a9ace2ce49d6b1733326b4fe9915f437c4d8c715328679849cab93f734da90a1de49c4dcf327e4689393f2f467c26e6fb0e5bc9f86d8df55c59c48d4f12355c0f53f31cad594f114313f2866f85d9272f56d) (br 182 (pk 7 10 0x2a635c738c29be14f6f42c6758798df4fc4fd856c4584afb3257461087a7e10a35c599ce15739c9f9131432ae939d60550ef24ea194f3ac9f8c25e8b09570b154ca194f12f10b37c6ba7e1332ec214350550cb30a5d9420df294665612d42d53f184e5) (br 202 (pk 5 9 0x332142c28f11851e25e8878f091a3225e9821433944dc36d3b29e49c53d2316b23453ce53055d) (br 82 (pk 7 13 0x9dae624e53d672d626ad29232fa0eb4d449c8f860a86b592512309198243c6f8b1893ae675a6aa78b795324659c2d5356a5bd11b0bb4cc2de79927236a792509b0de90b19535060a661fe44d53314df1cac2837cb7a7e24e9a893a4632e43d530938a255d3b1532ae58c3ad3b3c4cc85ac510df5bc37d572a2c284ec5106fa7e27eb7b5a5f44fc9294f3c4a8b52b0848df917a22635237d4f1511be938898728df49d613053d) (pk 8 17 0x3669990f1852f4728b3891b4a2364cc7595f276d6831cdf21e35a75923584be8b192721e3ac49cdf5945fc2867f8269e61ca959336bc49ca18e548c3151357446c938d695337c5453d14f5945444ecf30c544d5d6141beae81a8134ff37d614fcc10350db25646824c4d2749f8609ca14f36cbd3c418a6083154f7341be628e56146a437c99b0a13d35c6f90a2b435c59ca996b37c8783a92330a3098a39a26649d8524a5eaa2de85e83dd510ff37cc50c2aa20eb544bd0a12a2728a7853ceb2f4f16a4550f12a26f45446f4f12b45886a4f12f47d))))))) (br 204 (br 76 (br 152 (pk 6 10 0x6fabe2fa59d430e713337c918758e749d6b24a2fe36ad89255b41cea393b35a1d6af850ceb5f44fc744afaae27ea18314914946844957d2be63ada5e89393b0af9bec29452da708d68998309275443ccbd5f4f1) (br 176 (pk 8 15 0xcfa5e342a1893a6a14b49c9f9231a14bc795352942ceaf8759855aca88ad9574d4362c28b9abe9f83ad6b50c43ca595f1434bc49d3510f4fc27e97895a6ac2b3e7085ad851832d65fc5ad857942944289d33a17655c49461a96c2860c9d1856855d15d1830a3216b7957614e53853b12f2762764bd8544c246af9ad26a13521e91b06d48a89432261432967593f6a5651572de1beaf89fad61b11246c42448d96f4ec9a824a7ec2b4218e0fa6f89f96f30a2a21d69fb0e5e8245852be1dd4fd8721e628c29cab2ada1136fcc3870afe0d12144ac8dafeb593b26a0fb344b5aca2be276b58afab60a191361d5f394eb12f23e2d6af824b0e18321e709355fc36259adad085fd6b2761ee1767990f17f37cd14fd45) (pk 7 11 0xb5a8659cbf9652fa0bd1cab297d5b4276b58a2a6a27abe96d56c6c4ab91b2d65942369eafa2ca5acbeada9182f53b0a537c4ed6d1353841a2938af96f4ecb2866d655b44d49d95f3855706fabe1beb2a36c28bf868b0a6b43ac91b065ac5b43458559525))) (br 176 (br 194 (pk 7 12 0xe50e43952701cb42504a512530e15f4edc506f89244c49cb5a7e3f29db42092588959068b3b663caafa762ae89a82668b595f12f67c57d13095ad69f8e6885b3632eb5872abe09249caf9250351ca978afa36d0a760d98af334759cd0771d6afa760cd57d13504e10a516f0d349c9790f385350d8a963629d85eaca4d56d) (pk 8 13 0x3345754327a55ca582cccd4fc4f4a192f2460e148d4b1352be9fb521cd384d48cd09d0a1ae266aba12352c52c3353f5ac1255f6b455d350ad17a2e205552d873356549c0aab2a262de5741fe598709de9195b0d1068b5236227ecf85b9d61d6ad95f385ad5fd3b11324e1f644d5715f2d6c38dd95f0dd892e6852c4961da119f1be3bc3dc2352757c8f8858b29beab82dd5f11b5ac9a96561d5b17302e99ab2a7e2564fc8788f9be0fb384979de13b226d088d8df56d5f02cc49684ad93f024ad6092af89fa5ed6a4e1fe43d355fd450e10688a219a5eaca052d9f049336a290f795a15fd6d)) (pk 8 15 0x14a38466b2a2e632aadb7a6a49e8a59952ca574fe8b59332ca1332bd233425f44d4d0b7a28e685955b5b10296728919a29394a28630650ca59d64cc1fe24a462fe57d5b21e70833d2712750c978c1a960ff1252333450c978a59be294878d10e55f43ac91891b2e66adace8092a39c226e5fcb399a19a595a905fda50592e6e6aae56d9503c9c22f455ccd5b5251cb125694de91328a1b10cf30e3069db3a668999431434ec8d9c2ae8688cd28ab28a592b08fa5e708978ab8589c256a761c223e56a261672ae6682954b384d4a4ac2a820de9c21c266b3a1c22b492b0a5f43cc5f59d075b42335255b531))) (pk 8 15 0x1ad2ba13566cafb0e28a5757f0cfaa633eafada0959232169fabeb78314a295f078a8a9aafe1e633a9ab0e5745fd6d6843fc49d431274f4a7862a7614b49cb68c3abe2c69a93b28a758729430fb21e395451873ac26a599e235a29449cafa8a60b4214b6752360c51437d6f13b0df12b53c89ade0f14fc57cc15157f060a9648d835944ec49ca79532c691854cef24e59d4b09d98268416a608f148d5d5f42de28eb393511b16f4945bd616b5910e7276322276bf8e11caa989d9832a691ada16124a628d697a3942c2b7875afe0eb1a58328a6089296f1b72364958348d650999a20eb305532be14a2ed3b1732be166006529be9a860aca2a61b637c37ce157c2f56546c5bcd6863a46182a9831cbd182af860aca92b0aa88b385cd256b432caf8df1630c15bd2561458d7d0a18f12f462810a1c8c537c36c1e6bf8bf90a314be9bea198210b37d6f1850c76dc3ac938f158c9f83bcd75bd2559531))

end Mirror279

open Mirror279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) part1
  · exact close_prescribed hq (not_goal hs ha) part2
  · exact close_prescribed hq (not_goal hs ha) part3
  · exact close_prescribed hq (not_goal hs ha) part4
  · exact close_prescribed hq (not_goal hs ha) part5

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
private theorem part1 : ClosedState 135 279 (0x10000000000000000000000000000040004500000000000000000000000000000000, 0x100010101010000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 68 (br 96 (br 152 (pk 8 15 0x5bcbd8959231fe1fe2dcfb55c2dc678c32164ac2dcfb1cf39439e729feb58938fb29e57cb79632162dea18b1a7e1433fc5b96b55cdf0cfa9e55c1349f8bb0c3aae6f9fe1fe04e9f8b1a9e1c716d575ac29ec3afa2ae19aa7a461a6959e6b28c28b3b2a1ed5ac2a6fc96550c5bc57d274f5cd0610eb73458cbda8639a9eb5a7044f4c18c3b562d6b78b5ac6de8c29650999fe0f34dd6b256deaaeb888582dcdf3cc42d6b03563885b93a9393f26e7584e89199a4ccf31270fb3cc999bea786793716549c57c859e214f33c1d667a6e798918a7aee7784290b16757c57ca793f14f4ccf316b5dc53caf96a6fa861260cd4cc93abe0b63ec53d27266b5879a5616753d2355d75) (br 102 (br 176 (pk 7 14 0x1a11135bcb18ce91361c6f96b06959458cb5a761d643c13a0a96f16f48dad0695ac89a9e3862ec89aae05b93a5ea7e1d5674a78b5891a9e3ed3f1741fc27453c5d13f2f5e105d04986a5ebda3084fc4ec9fb3a1d6d2bc201560dcd18334aee9a11533ba246a793f6a55d) (pk 8 14 0x2ae1ae1d6619e62ae3acdf0f307755d6b0759be3ec09d6b4fc21461842ad61d616e3fd5737c1de138349be0726181c8b75acf350c4fcd4ace07f3bc9184f9d616b3ac6fb9e0ff28cab8eb2461462dd6b04d17a9f9e6a7872a3e16e30c9d91326603933c55cdf2be4fd430618722c6918aba26a78de81cb522662d66788993e9b97f1a959c850771de59c48c3ecdf15346d4f73c4ec4f88d93f59c54c9191353d7714326e59c53d8514f1e22687590a58aba1e611e6f9b31975ac32a758898b5b62695850392fe615bd55c36299ace2ea0799d6cbb2a2de5ed8b22658c35acab3a24649c6b5b17045ec758759fe2ba3ed230bd9fe48cf36a45bc5fdc10ad24e58d9d1a56a5bd0b1b2e266694deb5236e6959d1577c57750d71)) (pk 8 12 0x1be7d87043121ea793d10f1a57b4d683ad2373453cf103137cbeac20ff3ac3fd7b21e1269b8a1a664f57113d27650c6f81893a0ff0c4a18a19de2ea0627f9be4288d8f6a8672aba1362762e27991a1e6568469757141566f8259e6382276ae8e0ae24685093b2b4574b89cab586b9572e23826a55d0d72743ccad01eb9e352ae971395231714d5950ce823c87b9a14259c87ad66555327a2662667f93508fa6eb592b55d710df28628659d6b0ff1434ec59ca1869a764ac99ad642816d570312166f8da0ff4ec8d575bd))) (br 120 (br 86 (pk 7 10 0xc32821a65f56106f95301953cc32820bf49d712942ae49c918af9575dd711570e353c4289b9e6b2850d2707d5ac5ac9f9231873ad4f1a934a92941584cd01fd43095ad648d4f16b246abaea2ae1be3348515f0cd4dcf359531) (pk 8 15 0x26646c5dd430cf17eab86793b16d53c9f8a7aaeb0833d435c429428ccf2841ae428a995d1a40b78548d0fa2262ae9d893a860fac383e8d7226a0889a664284fc7f24e18699a4ab685dc598cf27e4948d12a2e23eb2a1275acb69410a735c9294a5889b853a4e0a7a46b09de286286a789d94f286919371613bc504574584ef27ea1814c7555d0b13717d2e250cef4cc4ec50d333dcb70a32f638c53c27d3f3ac2ba5c4ef4cc54d370bda760a51975ad5313b5845ad4f3ad2709baf60b32eeae9714ccf74942ec9d93316348c33c214abace266a193742c6b8919c607b30c719333dd2f038d3b3dc55c998a093313e216718499632cd7f0b750d3f0cf07f266a1a5e15748c979ae38254c3ad3325e27e2dd2353c5aca785ad532aeb88a78a9ad6b2a6e79835d7705b95f4dceb46ccd)) (br 94 (br 102 (pk 8 12 0xfb0d08e29289f95312f6542ce9990f1d692ada1535b4685635041e69f858cb51d6928d2a82b08a0843d6d163216b085d48538c5b4b29d6928b08b09ae4dcf30eb46c610c3a760fe6ccc389d9774bd5712f23643cab8aba66a98a188daa6ba8b688d92f58cd0a821d65dc59d4116d55c55cb19a9157704b6a86b88978f323655c16e778ff1e64bd431971133ad4f23eb2b622f63ac9f91f14357c5c429c9f9855943fcc3adaab85dd430f32ca9f8b2b0e1f659cbd8d9b1692ac22ae59c7356150599) (pk 8 17 0x35c2826b92f24eb68a983e9d655c8d82dc492362e29289949c54c5d5572ec0cf064bb23616e46d2711438b622e24f4216db889adeb687f8c393325e12e8dadaaf96166424ee0835d7514158c3ac87acad489f94323643c1a65a9530678920b6a99d643d251570774fc495534cc3acd081ae5dac6d8a82b690a0f359427e79856ae27f9771994d41c7664e0ae2de833cd70bb13b1ae9f86785da7e266b7a4a69869a4e13f176798be9bd30e286cca4a7590f0939d68dada3089d17d1a42ec5b5613621c49380c88da824cc928664cf5b43ad612143ac0eb2bcad1e6678799ae1763ad1b1843ac54c758f335c9d0cf43ca51410719a649d5f29e5944c8665432b41d6a18c203259c5b90b13f39c93849c850c2664eb4944dc6b8b29573322ea4e82ca429fe5f46134c1de3fc2755734cbb3cd31)) (br 112 (br 48 (pk 8 16 0xab9410c353c6f8d28698cf26250d650499a6ba9232145ac55d71157246baaee12648d1f04c55716553cad15e27c4bc9393722617627c2d6b295a758cc9430bf574a08ccada9f839eccad69880bc5d94e2ae578ad48c8505197617e4f8b20bb21c4dcc31cf236498af15f0874bca191b0bf15eaba464d897877a461767f8df1860ef29c9b077a46578758bb27c50457cff08f48cad5dc5049f856ad648d1f3341febb91f0cd12316373423ea0b0ad8ae22461be48d315d42ed5d2745ac18ca992b236bb889a3e0eb21644cdf0bf2bc0b6ab82dac65d8b198502759c55d533345bc282b3ac62366b89f8d72dea786faaef08438cd1beccada16d4cc5b54108fb0aab8e6a8616d6f5995c4a5) (br 36 (br 78 (pk 7 12 0x2e2ab97523e1be3ec3ec8fa82b08938c29be2865046fac2599a615e1663ec9196e1d655c5b96b1772ce919855c42cc50cb75048f8504b70514ec2dc87ad62ba91ac26682ba5b8aead6bb86f93635a5741453b05125ea0ac247c50cb095d48cc3) (br 102 (pk 8 13 0x8786f8bb9f61f4b6ac23e2654b8aca1f615a27c87a4a1d66f8b58b699550d650df57d3f0b31de1673ad2523616648c5c459d613ad4314324a04e6fa7eae8b683bd4323626e6faba2c22861beb095a3eaae1f60fb2dc92a763060a29d9572be38d2f031ad685865d7750c55d1311347d411672ae24644c6dcb3ad6a78ba9332eea98495331cd2daa18c2aaeb88b383ad635b4226abb0aa083fcb116e2ee4dcb306f16e48c2dd6b1fc26ecb8deb525b5715746cc3ad6b0cf3fcd089d94f615651652a619eb592347db1043d9759414cb3aba2860fe2fe97a7e47ca08bf93732e1fd5d7342463f89796247d8516727e2ce999430eb2dc4fcdf2360fe32e59d334bc8fada1972de6656d0ef26e49c09c9b8ef24ea18b716b37d5d675e1) (pk 8 13 0xeb2362862864f571133236b684d83aa36ae9ca02f2365f8e521e28246c43c93a4a698878d335c851410a090a5f8b321e0da53c3ec33d1b2fce507f95e2260de858932fcdf067a8217e6f96e30ca10b12c22c2428589611611614943fd41214cf0b129e49c5049994f55c505772c22e22867d85853f4949987d873a560e2a1a82429a60da5847d90b06d2fc50cd32666f891a1e29e2148f89dac219e4f499ae2728938d8aa6362a78119be1be43d4130cad))) (pk 8 14 0xfb246ab84c8e51be294ca8cd24ab685dd3321e5b4abae259421ee693f276495610abb3a1d6b085c4b717135c4c4c32744bca191b21e668b894aa08a184dceb46c46ce50e6ae26689993aae83fc5fa4a2ae5b8918bf43c2bca195316e16e5f9be16d55c4fd2521e1572dceb2c42ee07a4ccd355c1bcdf1232e224a07a6981e9be47d65214ad0a183a9d6b694a1c653c09cad0b884e47cdf0139be43cd712f14137cc31431be35c61aba4e8a1891aae03f96eaba8228226637c878eb236a7850cb71beab85d5250a51fe6f91b54d6d099b9a614b691b16750454d431fd2da09b4dd8555d7108dad607126cb715a2d604e5b90a10a7f8c2a3eb286f818c5b3fc4eca18cba665b8ab94348c2e26fad646d5d335b1))) (br 114 (pk 8 16 0x5959506faae2365856f06f99e5084c8852c433a298d7162aeada2f66147e437d3f0eb0af4fc7d5842bccaada1461ae8daba6686f88d9362a655d77018a9e29e8d94357426d7109b4f446c42caf16a2fc5b45f90a264a104291f5942ae18ae2568b108da9e4eca1837c4955c286dbb0e14f1243ac9187f50d5d12f15a2369d81891f50d6516d09789261c5b5570312da58891aeea1ae266847c7354327ab886b8619be06a55ccd1762a61bea190ab694a0bbaa66f81bdcf595316c42d430c991272362ee6f91f0df2864294a29e37c8d88fa86668ab837c6f10ab791f7840fe3acbd9850576c4cd0bf19ab6aca1bd50c7b56d5c419e8d84f99aae85d8ad14f17454ca516f14f55cae99d5b5610bb94a15ab2a623086547d1772c228458ada0af49cb69132be2d657ceb09b15d2c48fa462c25b5773345c4064b6ac2528ab850ccd59455cb6ac2236aea76157065310a54f599) (br 48 (pk 8 14 0x14646c0547b8b6aea7986f8bb12628c15d610498c6136af9e65a87b8a190b25e2869383ba6e47ccf0beaae2ee7f8eb21e4f95a1d647c3ac919132dab08918eb59446d5d067a8644c8fa826182eccf2861c65dc8f9612b43fd4111f2ee504c317461cb58df2e200ab565b53f18b2daa1ac22c22c2b3a825285191b1373cc2da4285386fabeb083dc9b9267996a14637c7991f0f33ac919860c296ab084be2159453d752b423c8d8f30cf21439a1887bac2568d211b33c3ac9f0bb13e19e619360512ec8512f28219e3acb1a8646c67d3f5845d18b09b0f73cc8fa6621e1e69983895ea799902b96d53c2de0a8c5ada43d3f07116d4fcaf58433eb691f23623e9986f92f26646d63504a578453c9791b0831465d82fde726e1de8591b1be4f81bc4faee47cad13725e46c4c49193613337d7723e618b591f15715762c58cab91f2bc59c48d5730e99ada157704b68bb94161571295b1) (br 204 (pk 8 14 0x1372461be50d5f0e3071a5e2d6798759be9f90f10b0af61c18c85ad62866faaeb689b8dea625b41752ee44cc5a86e69952daafae208fb0a9b8b38b5ada47c92a7e12565c5ad8b16b5b462c5ad6d3cc3bd1f50d6516b0fb2469387d96b5dc2465287b9272de47d6b24ac58495dd5b42d66f87596b62c1bec383ad8b5ad270b518b5accb8d0b4abb875a262d6b296d50c25e9f860dcd55c2dc3ecf3051adea1ad614a92a76b082cc850cf26c33c7b9c610a42c899be3bc5b4c58695272ceb59715848f88f9774dc1de9190b1611c6a1828a4a09342c42c9f37d3f0b3ac2029b5635d613bc5b43ad4326e5187180c9d628d252369daba3426cc70c3769da7e1ae75b1613b7855d17f7046bc316b0a7e47d9d18b18b12f5bcc1a014ec928aba2647d8504dabade9950d330630a306b097724a9d8aba5e50c8face276276ab9434c541) (br 216 (pk 8 15 0x1be38c4dcf35ad4f07b01913e91aae0fe4ccd984bde716b6d424643d6b236fea9e24e4cc878d590f53c9d8b3a86b1829ec28a9aea62dab1850b3a465ddb34cc4ec918979532cecdb2e47d5714f23e17753db761d6d09996723eab8342db858aceb1adaa08bf9852da5dc73d671970ff60d371751772dab1a8618b2dab185dd3359d411cd32e59c2660e6c1a6ec296d55d7117b1be0ae979752360727985b89f1313bc7184f9be30a1f648d312da79aae10a4dc979630855ec1fe6faae0fe072ab9e6a18718eb23609230c48c7591327c9b03903f872db89b93e1fea99e6a78598ef47d6516729e2669b8f71831854ccef08535213e4d94f0589fe718918b73bc8fa861774cc2dc4fa6e13628254d972162fe186c5ad6a186797753c5ad1f37c43c2dc4f8b13ac33ce346c684a784291f162a980caee2869186cc194ec6bcbb8a1a465b5714955d) (br 182 (pk 7 12 0x6cc5325e13365c6857d246b78678c313330ad0ac60faba8389230eb21e6baba0b54fcb789d90f1d648d5d674504879331d646c1d6a09253cc28cc30271ee19e9791b12f3cc074d72d427c3dc79ade19557d750139deae96e2886f92f2361be518519861be123574ba9d646cb705104d9465ba662e84fcb515d33e7b879a660a350c2cc14cd729e7991b3acb1) (pk 8 16 0x3dc1bc918eb53c2dea79f62866f9530a34fc5ec65c4bdab33e9f8bdaa658c715ad2fa2de0274fc49d535ac6fb3a5a8b597d06fa7ed28fa2de7342de28b5a29ed2a4a23e2a60fea791f5bc0c66954f23eb59670c5b560b71443adab21e44da50b7306ceac258d41089b9a27e65d612ce1de38c32e718eb49404eb096e28659c62cb1abe49c9b8138ff2dea985a9335ac8f9bece8144c313e2c4584b704d8a22dca79be3f82cc859be46cd757431665dcd30aba81d53f0433ac7e57b0fc8a248c7f091bf21be9f90f2f6979a10a18a7a7ee695d6941460a2758c5af6e698565565)))))))))) (br 96 (br 152 (pk 8 15 0xdf3fc0874cc75aa63bc7face1672e66fabe0ff37d4f0a519f3ec3ecc70b5a166b8ef0df2d675a4e2e61be5cdc50a787dae62a6a19be3c435c5aceb49dad0eaae6714715ad7f449cb7b22be8b78798bb9674ccb7823c67dad4cd5f15f42cdf0eb04d9bea9a4ec28b792706195f49c21c55d771575ac65ccf96b57d332fa6fa7a14f48c2ce91aae1273accb065a4e42c958429f608527e6b9e6b583ccf110b5ac55cbb2de29e4dcc736c2a6798a9a4e27a54d0b28616e9f8a897d1cd1943490b3141d6a185ba7e2d6ab95f214df5942ca47879abe2de2464acf10eb246938b9875a4e2c65ccd5a666fa9e24e1de6d83cc75abe55c1844cd6b2ca136d590b314356af90a1775ac8596a6fa862de0ee2d6798eb24e42d5f0c55943ecd74fd75) (br 82 (pk 8 13 0x31c1de1be9391b0b79fe1d693a8647dcd13b113276939234f416f55c2166ba4e47d6b0b99fe26a75a6602a2ced284d87fae60655ce014d4df0938ff23eb582560153c54c30c0ca75a6e1b68f806a9e9a9bee6b7a03cdf94dc6fc01d730799d6175374d4df0e51670d6ae69a9be9986fa9ec287986b9e234a7583fda53941d699889a7a1674cd8537da954461c77877a4e2ee9f83f93f11354cdf0db07dad61d659cdf4fc1744a8354d4a9893a7a09a0ff1ca9fad69db3a1d6394684759be1beab875879b0e3ec0b26b9ca1e655c4d4eb37d3f0ef27e24e44cdf4f5a509d2a60b2e68c592b2ce54d6b2a2c286f8a184fd8754c9e8b7a76ce837d3f0349f6eab5a2de25e6fa9e5f44bc9f8fb1230c51a40e46d09a4bd4f13f37da56a561) (pk 8 15 0x6b54f0ff4fc4fc1454f59446d3d0ff1971e69191b54448c4fc919e624675891a1646d5d14311b69446d8511b4f435c5bc899ad2faa790f584ba9651970eb4dc958778ff58431491a8618a89aba6d8268d998a2c62667591336c286a982893f584266d683f885266a9aa27f8c8afa6f8b28a1aba1de47c6faa2728d286f83293b29e50cdb0b3a6e50d6b246ae93d15715737c3c4db23e1d63226b8b59beae91a32e47c9e8c8a6a5e81955d395950eb0db35aa78428a79e299829cff0f31f63284cd852340b2d690a6f87f8a19be49c30d1f0c57356b1971913141d679a762760a27f9270db42d6b133246b385888511a1e62166f98aa18478e508f2349392353d5d12712711a6f8e54f5bd))) (br 120 (pk 8 16 0x16e4bc26653d5114f5d4b283f85d8e73ad6d09b0c753c266a89654dcf316546c2c6c393b2260fa2954f187332b6ac239a276654a51775b5571332ae1654dcf34c4db0e722609249cb303e9de2ae50ca8a4e7592f0c72662c655d2b07393693a626580da6d97d0eb37d510db2465f5610938999997c4c8aa233e55c758bd95736c29c9390b2864fcab9be3aa246ab8dba9e07a9f98eb28bd875abe4fc49c91a9e24e4ac91aaebaa623524c46384cd3137ca0837df9584a52b4246658a798e27e53c89aca544584ad08d9ae2a6618c70df504504b68b6aae31c5b54f3424fd611f926653c91aa2529ca2ba21650c691870379273ac3acc729e4fce704d0f355ca9861a9e1669389d9ee46cd71cab68349410510cab6935654b1) (br 114 (pk 8 15 0x2547084a96a055615410709420a131d8559448c30a5aaba26653c3ad851beab89786f9ae9fada0dab08584ae80ca861621624ad85504e11572ba595950de89250d6d0d714307d55cc28e158450d6d295990df09557432c31d850c72b461aca1420fa50c9fa4e2aeae89f9beb6b62195154594ad053256256a19532825284d8de81a94a39ef08a1b32b6850aca574bb06909b0351366656d294c304d9be2a606a54c37d3f35c26cc3065b9e30de112b286ccada29e11b1556d574b50a5584610970da1fe42c998b9a76584a789385cccb94f7153b1c54cd3d2fa2764cda52945bc93853cdf13313337ca56b44ec99b4a575a912713b26624ea7893a8670869493a86d495d3ac2b4694be94a14ad4a461a94cc37c48ca789198e70aae2ae2956161551) (br 112 (br 48 (pk 8 12 0x14f6c473c8556b2bea8837aca14a14f4c57514f13114a99aa2bb8a08bba9e216a8b0a0925944c4a30b698a859430a50ff315334fc1bebba3609d1535b4a524617e9fa1e11b13f2266fada1bea8811e6faa2568a885445937ca189b0614bf544b295a5d8504a9ada57414c59da530a0a64d8c293a24656aa2594cb0bb16b0db594df0d6b4a0deb284b8a793f37d6d73c60c2d655da52362a650c9991337d5114f332b686591b5757731450c05cdf30ceb) (br 168 (pk 7 11 0x9a91842d7710f18e19631ceb0c721e26b5a2462166f853d23155a529432c858378cb4cc518eb1330215acc74c429eb083f927216584df10b15748cc76144cc30d4f26e2a630d272ae1614ec9999616f4f45ac92a4e24ea78afa6e1965753331c878c28529d68d8da17e2dc46c638088b22361a86f933694a510f48c28caf93315f31c5ad654c485) (pk 8 14 0x8591329e236a9837d570c753c5dd535b4044615611615b5990df06f5949e89dac256831ccb1be2ae29ed8aea19612b32ceb13d29e6f8268df286ccaba27e12f504c713f37c0450f5849d0df0b157ca082c54105889a9f858a86b086f835574b28ab8a1ada9889785daae1be43d430df21ea9898aea2761be9893f18eb295d6c485037a5e3fc2744fce74ac4f4a08778b31369fa1636c2cc5f8d713616e9590b0db53c9ea4607d32c1964b95a2820cb68431cb098aae93a16e2ca574575410271ce3bd430214cccb21450c1b56513f286b0a4e758214eb46c18e598758c32665689f89b885a7a53d5d097a862169fac24e87595302b97e9f90a6f8918df43c49))) (br 94 (pk 8 15 0x136a996537a1413ac0642c6a1b42d887587391350d990191731e6092a98d8ac643cd74fd6d0d21533dc4d45d06a3c2cc94a1ae3acd486b94f2946a5752c24e88d8e71993ac3884a8939ae5842da6b854c7139c39d4127ad88032b6abe585991542cc4289e8e25296a2764cc8d90f11324e6385293a0639ae5296a23606a39c7789d29434b0a35a49c50c3fc9b97649da906b94a5a9d6a889a832d33644495852361ae25ea78a194f3ac8da820eb644c28d2185595950a52ae46c1ee529b643c32c6b8ab94f65c8983bcdb1fe35cbb0d749ceb0799ee9fada308274bb0352ca35c8514349c1aeb686daca5f455d271844fc49d57282cc87f8b2aae59c55ca1a4ea88ab96510b24e4cd5131d31) (br 152 (pk 7 14 0x2ea30aa88738ab9532ec12ebeaa25a8928cb1861966b83793f2861b6959760f3332b697d0bf1de4fd6509b0633cc77aa225ceb1845043fc1c5532165a83f89fada1fe4cd7516d42c5f44fd0b594611ab0774fc9b8308954cc4dc2dad9a662daa1aaecc8be8ab8eb2c659cbb87f93a2d5371674cc53ce683fdad2fa7153357c3acd5830a66b5965544df) (pk 8 15 0x30a4cc9f91f14f48cb285ba821f527446c9993b61435d2354435c064e709f9632167382a90b35d5d14305555c4bc6ba7e6f8d088d8eb5740bcdf0fb21648c256c28df3ac7506b8df25e1ce25e6fa9e29e1becb98354c4bd41614556c425c36e0caae57c2762a8dea86ae8a18088799ae9f9becc85cd3f0b19532ae1dea193f2ec6f4c2aba7591b0db43c30c7f80ca26032286cc9d613e0aa7fa7e6f8c2b686ccdf2860e69d90f0c2835cf30d73dd5d28c4d43fcb3a864ccdf07f9beb68c234835d630f34dc5ace698569439a59da52ee614f72362863325dd350eb1532ee9993564426c4cd35614df03cc7d93355cbb1570f32669f9be1d630e25e61d770bba5ec282f88592e12e45a7e6f823e6d89994337c85aae58cbb6c455ca191b099a7e6fb32b68a994f0b08aacc86118512326e75847dcd0998cad489a834a66c29be69551274a5)))))))) (br 204 (br 68 (br 152 (br 190 (pk 5 8 0x1951320b15d43089906149456cb52f41437057516d6c4cd) (br 184 (pk 7 12 0x8d3942b60c9c24f4274064939a62fe56c52d6b37c18557093ad628c6fd570c32d66f9ca16a55c37dcd06fa9655d6b0bda16256b5957504cd674214618739a60857c449ca58a3ab6e69be55c031075f102d184d486f85babe1be26e798b7b16b58b5a462eeabb9a668b509983a5eaea28e1465ed2724624e3dcb797b4dc99899ace0322ee48ccd55d25) (pk 8 15 0xd324a2d655caf86195f42cdf0ad1be0ad57d6b14b59c4ed57085ace55d25334494bd0958c36840aaf88feaee70432eadad60faaf99a0b73cc718719573ec1f6678f71ae072d6b9a2865a9622de1f69b8caa4e24ebb9330b99be56c50ccaa4eb3830cb39be16259ce71aea584eaae056c6113a6fa161be668b994b2ae93abe0852fc55ccf0790852fceb10b34266a8e0d752ca395748ce11f901ca66af8caaae0b157c33d4719555dc12f57502e9c217aba9250708b599a2f41225eb2aba85accd0c32f5b104ec7f2ee5accd1471e55dc739272f44ccbd97756d256856d))) (br 160 (br 94 (pk 6 11 0x34c59db113b1d646ca519a2ce19ade9a911a9286991b21e382494cd59422656866a4ab88276498334f75dc6cd136940c424db30b7245850bf99a1d6c589daee44da111a0b7334184eb0eb44ca51854d561) (br 120 (pk 7 13 0x2261ae5285295a1ae44cd11772261d644cad6a44ac6cc6b8a31a12d6c5897afe9d8a18f31d64ad7712f44c3bccb98b30e60c3dc95aeece99a2ee0f35dccd1573621d692b2a1ae57d135c444c5882e8f725646ccd5742141ce699132b46c42b4b3b522b60a27585ba7e236bb8cf5843cd2533565) (br 104 (pk 8 13 0x43c2866f87d87ba567999a05b3345853f06fa5e1325853f42c37d4315727ebb92b10b4cc50c99a1e7084294319d3cc42d250aba5e38c6b84bd8506b8aab09e666823525185584ae9ee9d810a2be43cab86b9575dccd14ad28288878df3845a8a56156110f57416ebbae28988d8f721e1ee43c34c1f4cd3cc56cdf4fc1ee9790f13f23e6f84ac3f3cd7707b87a1e69f895aee43c235c50d29e637dd504fc7d6943347baf6e6b420cd3cc2ee979be1be87aca5c545) (br 112 (br 174 (pk 5 8 0xb713a05d2c250c9d34c3bc9f92b0cf0599467fa86668a193321630c2fc3ed3f1433fccd37c55d1b) (br 184 (pk 6 11 0x6cc7f99a494256bb95b087857a56bba4ad28b795b6541fed48a5b1634a9990f6746a5ed0791cb62c898878b790f58492aee2b64959528ae686798b1332967357728a5947b5956c46c42eea58b5ace2eeab90f675bd) (br 178 (pk 7 14 0x1773ba2b64fc5f82894325e42c9591333c850ab18627e16650cff34c8d869a1e4888796b1fe0de47cbb97e28a1febb91321e6782356b30c6102292228652c6f90f49417e6f9432364294214251c60c618c22149915b0916a459cc2b622765dccb82bab61fe30c9590f62c07403a41baac284198505162da94940598a2bb8ff79450c9d8eb25644c8789da7e3ae4980558b5ac61c50d773167fbba2be27e5149300eb0a61c50d773fdd5584cd) (pk 8 17 0xb395b0b72b69d830a1647c2b45b8abaee16227ebbace43d2f0aba7e2be59d2f0eb2d64bcbbab647cdf11f0bb19aab8a591f132afa362d625ead86f9575dc2b659cb599a37c69a9647d250e318b6ccc386b99734c55cdf19e316758af96b1574ed5b21e44c34c9d859a5e1a69590f15f2ae47ccb96b157295135dc18339ad88175f5069c3a1a82511b114912b43aca50b595f62c33657cb32169d8958ff25e43c074df5dc2cc6fa266945adb10978ea5ddcd05d0418fe092afb662bec3baa668568df0e31be9792b21e4eb0a27613b42d571572867f82dd2b5dc60c62d6b16b3fc3ec7faee978af96b2ee2ee7f9be2ee87b3a16e3ca9f8b59730b74ecff21638a9594b0ad90b4fcdf0c1aee2ee60cdf4bc56d0f51561)))) (br 184 (pk 6 12 0x12525e44c15a758cb875a56bb8cb98344ca2b4a352f68154eb0979fe2aea395d05552d771d744c2b692b2a515cd16532ad88d498b19d59c25662d9d56dbd) (br 174 (pk 6 10 0x958bba7660c85ac2758ab855d834ecef0b0a162967f91f37c4ec5fcc18af9a161c61d613ad4316b2ae57d1b) (br 178 (pk 7 13 0xff18b3ac1be24aee43c096bb8ba0623cabb8bd98712b5dcff177175d5075bca2ee27e65da175525089875615b11d5028aee2eeeaac21d692b522f65dc074ff1b75ac092c582489f9be43d7715b028966bb8ba0576dccb8af0b71865ac87b1692bca2961fe59ca1af627ec180e8a5aeec5b52ee8d086fb160875dc9fb520ae11f6c4ad02b495850e44ece39b31b361cc597705dc15021755616a5a50b5b0a6c5c1) (br 176 (br 238 (pk 7 13 0x1de65c8f98b11f61c62d7f14312b2d6a291333c20c959432265fcc59d601d2dccd9a72760c6d98af93b13f62c7958721eb5ab61a63cc4bcfb1be1a650c79887a262c5a506b8ef1669d92b28644dd70632263edb30fb25650cff089b561be8fad6bb8e680eb665ad83) (pk 8 15 0x12b57cc397f031a1652c9586ba5e14b56c0ad2b12b5ad7f1a116ec3a8a32e27e684cb96e25e6182ddab146c28e287596e1663acff0759feb5afe9d8858c300aa165b8f32562ce4aceb0351d67f90f1451d643d6b62c35c878eb2ae8989d85ba2615a2265389f33c0de0a9360c6b580ab9a1d64ec959430b58fa79bca27616e9587fa86eaaee1fe19e758718eb2b433c50cff1ee4296202a5bcad8a2b4e03562d6b18b50c8981a8eb0eb4ec95943226bb8244353da794ea8fe89ad094a2961ab6858b1e534232e7f96b20d57d3b1570df57d130ff02490e37de511b13a2263fd5f7357713b2ee4ac5dc5d1d325644c0c57712b57dd5362d98a19571d643cd482dcef1863ad3b1a144c3bc878eb1433fc43d6b5dc0d4a569423e62d6b15b23e7557767455)) (pk 6 11 0xab96b0ef4ec55d131a55dc57cb591b4ac8f84ed6b056a76bb856cad2d69591f674d882b4b129647c5dc57ce34bc52c8f9beb38bb8b786faeead89d9775ac1bebb91f59d25))))))))) (br 184 (br 162 (pk 7 12 0x6f4fe8684d15b42ee344bf99755dcd1b11fe36273535143236b58a18064cd0d15958714329649c384214679a2d2ad612f24eb582d4497c5ad0e16c471c31697a8669c3bc42d2718b50c89abe2d652c60c6fa4e46d7f15f47dcd68430ed280858b15f6fdad1976c40e10bb37d430ff3cd2f14342c8fb9abbac224e43c5fd4b1f16b419acb9570cd58450cc5ad6e680e95f6a575) (br 158 (pk 5 8 0x7d7945f4ce9b10eb24e072b09a9734a506894a1ca56b7a17a6c595) (br 165 (pk 8 15 0xe516a0d12ee24e4dc7f92373450d5d2d6ce8246c5b9a2bad4aea3160eb15455d77674d482aace2ceb2b622b61be3cceb02a8eb49d230df5ac574b29fe30e5ac575a969489ac26685acd7055cdf734b599a1be1be939a20ba0aa669a90557349ab6224e2f45ac2d6e6b4a6695a24e24ed68d99a96956129462c93839cd116b3352f0a505999aa38ff2d66f8a196b1232eeab9672cad885ad271234bc19a4992f14a166b58ff37d610919461d625e91b161cd37d775d4394499351752ca0323fdcd0930aba5e528ff184cd0df1ce3fcd319f5acad15f2d68d9c21a21a2998334df57448d6b17b352b0842838d237b425e5ea6a12372d656c56d) (br 163 (pk 8 15 0x2b41d6678d73941fe3e875a4e35c8797a16e2ca0aace885a4a939a20b71252f50b19516748c9593e352072f2aca32a5883d8adaca15a5881655b2ca166589f62866b435292aca2c450cf71f695851a162f63ec3bd5b48d27058a56316b29672be7f83acfb09f49468833cb313e6f8cf82abca32ed8aca21632e758df5745ec1e6d7ab60aabf92b55c3ad675dccd0a30ff4ac5dc58a461de858519c610b67442d7755c28caf8cf17316b335570191772b45289599e10a2ee352b2a5666a4a7586795b17355c2ca57ccd17e7585197342c57c57cd14ccdf0eb19e3449b86f8ad56c0657313359ce521e708185bf14321eae86f8d14cc5acb98a1866a5e47c79a46684124788999c22f466b7ad885ac688bd55c694858d11a13857b1a117a9990f352266246c39732ce47db14956d) (pk 8 16 0x3e8ab9671cd57ccd1ca62c19e5b9953421612cc32abdab69786f4cab625ec6946f97f3ac87ad60b733c2857f1f612f28cef48d270eb1b32be1769790b33417b335e515f7340aaf2837b9ab0b420cd584a50f317b1a6778779d691aee1612b455ca50cbafe3f2b78d29655ec5dd57334184759331612d48786794a2ae57c69561334bd3fc5bc87866abe8989383c91b30eb0859aca56c49c16ebbaca2feb585ad7559c594ff1132d661c5d55d57ceb0151775d4ad849c7792f00a9667fbcab2af62261f6978ef15f2ee7fa6633a6f55707913a879c217b56c4ccb0b422bed48adb7a18b2ca918bfb426f5b15b4294668ae8d8acad483847590f62cd08ebaba2665d55f73449c316ad9773343347f8bdaee43ce167435e306deb3a21644dcd55d3715707d56c295611332c2b68a19e218634c6741d6ceb626f434d6d55c50d0f38535))))) (br 154 (pk 6 9 0xf319e2da718589a61ae4bc4c9e21833ecb58244b713f5acbf0ef2866184289f92718607a39d6b2b44fc9d34c50c50d6b43ce1) (br 178 (pk 8 14 0x37c8d92f21e17e34c6790f24c0329280c9be7f8ee8eeb62b58494490cf1f41f137ddd19f7b5b12142866191b21e0ff5ac4fd2534c91143362342a28d8b52728f110b24e21469850d2737c4ece50df21e395a912215b3426f8e50df43d4512502d2dc11aa283ca8642cdf0932d6728b5a1e709a20b793f21e28a4fd9b296f2ad607d154345a561c2da28814527028af6b6a963aa9da4a1877542d62e9877b5b113f18b5acc38a28d0a5e4fc2dd8712727e27e858e313f2166f90f5acd112b16d56cb58ada7630e2b64fc932d6a5a4a29660c25e0eaea0b3685871452d602a7f8cbb5a276eaaee01d52d856c4e13345b434aea99a264bd) (br 208 (br 162 (pk 8 13 0x30e0df2cdcd1ad0557354b0e10fb1e704937ce10df345430cd3cc27e66a1639487aee38a75449c62d771135fdcd1772f6296ea81ad7711b2ee6fb9a688ad8d288f9137158b32e226bfb0eaf8bb893afe0d3384296939cd60c34c25e7099a2d57f3ec2f639a8da5e1f69f872a4e2f6362b69ee68a762fe52c62cdbb36132042668698488719624283e99a1bebb9a2d29b108d0e1085345a509fb766dd9b1277d4316708cbaeef8b5a14306462ccd1976dc18b82d2f2362fe9f9be32ea58c5977695c512705537c38c2499a00aafe938a19fe42c19e248ff07738d2f093b16186bf9be70869893b165dce57356b) (br 158 (pk 3 3 0x7db0e1be4eca5) (br 157 (pk 7 14 0x9d03f86a56cf29d5334728eb01a95b335253841d6bb851afe11b3945ec56ceb2367083197f0bfa5ebd8bdaee66ad616b2fe25ebd97733427e3fcd312f0eb56ccd385256941a24883ec510734635acd892515439a92b4a6689f85ed6b36297856ccd4948d9c2c28d98bb9d60324bcbb96a56c1d65a8d9af6b59b15b42dc13a5b91b0c1ab635ccd7344fc0549d0adaee35ccd7155d) (pk 8 13 0x1be34cea8ad87fa5ebd90f3843441369799a2f6b595f11343da522107daee70aea0e15ad5d12f12f49c879b15b4494688c39251e61e67d99a0d12dc335253843447085d8bd9433ec50cf31be42ccd4bc7b44bcbbb9a25e30abbb8a216cf8c59b31cd49c23cbb8cd1775ec87b4af2862cbb99a0d9aee669c2d6ad618b143256bb89592f1be9399a03ead6668c59a6344334df3855f0878eb48c3846f8bd9af2be6683e95f2d487ad62e6d8ada9f8cb8688ba99a938ff2460d16941be938ff3343341d6249be1be689c2af86b9432e62bacf859a26b581d6bf97b5ac65db15b54b)))) (br 214 (pk 7 15 0xe51e224424e5dc2147da7e52c02abf98b13f5dc084fb4eda533428c798799a2395450d101c9ca344a50610df345452644ec1fec5ad61a24c839c778eb0eb57d4307fad63bcafa8a09d34c3fccd4fcb71272762f6a294b07d4fc27ea299e16e48c48db13bc4fce313f2ee7f823d452962d6ad9ca97848d4343c3ac87860cfb0193ac8f8afab6a28ada9609d19ab582cceb57d3f37c17e2f602f16691aee5accd4fc5ad4b494e1) (pk 8 13 0x13f3ac50d1316b19d3c444cd12943ac8989790b0f715b4bc7f868b2ed2aee31657c3cc1d706b4a42d774fc3160ea966687f8ad93f5ac5ac79aee2365acc1977344234e55142f44ecd101c9ca344a511f1ae2b66f86f86f90a176729a2a293212f62c6755f0ff5ac55c3fcd31d62ae6f8918df5d57703196e05733525077a4637d2f06d21e21ec585bb3eb587f8d31d615b3acdf57d3f15b1fe1fe9187fabe226b5a9621e2b62169f8ff0ff4ad6b17b2ae50c2bd0b00c8cd3ec8599737c8787d8df4fd2f5141853fcad0b72464e8858ab94b27e167294e34bc52c4fd2509f96eae9de14566c4f9fe6685f89312f5ac7f9ca15a13f5dccd15d2fc124739861feb595f3ac2cd1b4ece1)))))))) (br 152 (pk 8 15 0xbb13355c52c57d3337c0a46fb5a2662666f9b117350c0a473875a4605293ad6be8938049be012d085ac2936ad88148a5b42745255b45dc266a3ace0524cd5b091852ab832cc757c0f2148ab83fca352ceb00903c85275a4eb58a395f2ae2860f630c4fa6613e50cb9a8e5ac7f0f30b530c16aa5a166b80cab66faea13337c4cd67065a960124ccdf5ac39c024eb1ae1fe6faaea08a38eb35a2864957d1ed2be2be032caaae0caaae56d3b02d9cea386ba7e28e63a4a50d6d04e937216798799b61e630ce702454759c52d5f0091aeab8afab675aea24a266aba825e82ae14ada1e6be848ca75d45d4ad3c41e437c7d0612b417e6fada2daa8813f21652cdf286afaea24a6b5516a4e1) (br 176 (br 212 (pk 8 15 0x1452750c9e889a820917d53b0973841c25984ba766d89e84ba76368395413fc032a1a6a28646c385351130ff50c9ea5e2163ec978a896d143694f726a46d3b294514c38bb8bb9256b4aea762be14abb8a5b06a0857cff0c34ec4ed274d46bcaf8a0aee282494db594eb037ccbae6bb8a29e628a8587f8e14bc3cc504eb216af8e28f10f71ce628858294872da7b9a218a70a7618e1f69d95f6b44bc294859be1f621e37d4327670a6a1ae24e4ec2dcd73147d4d114518a6f8ee9c215a36aca9f81f49114a3c449c31c85a7e43cd10d718e43c694a531481c5dd3b14b60c3ad5f21e7085296a14a4fc0d45298a0c7294e116a9a81ae789a20f243cc559523) (br 112 (pk 8 16 0x1ce2867f87fa561665ac0324284f8ca5883695a938328269272c52309d93a03e4d49f14b0ad49cef12b0932d6939ce6185753b03793549c9189da1677833808d3b2ba5ba7e12e28c1e4b33fc3fc2ba48b427398a0fe4fc36862aba2464b891865214bf12b24e5ac97856ce70ef48c2dc919d610a85a7e0de36cb5923042a46978979fea589592f1fea098e25e3ad1b145085059abe5ad4b1731f65ad3549c514858b5a9656d2f0bf18a17e75862a169f8858ff1664fc7582cc9d0853ada150c21452cad44cdf0639622ba1a22be4ec9313b5ac6da9615aa894312f2761bebb8ff5041be56a8a598738ef0e732c639d6728ad93f16f48d0f) (br 162 (pk 7 12 0x7f897814a866f8970b58923fceb09f35a052a096527611b37d6b56c23c7f80c9be4bca094a03d30c4bd4b16d37da1014a964bc59497a8624e46d5f1274ec8785b85b9be36c46c87a8230e4ac87aca1f64ac8dad615f3dd3b56c256248e518e4bc1ee59a4e0523cc2dd2737c37d0f5dc39c214d09413dc5b4a89be2b67294a04889231ce70493cc8780c85da863ccdf4fcd1) (pk 8 14 0x59c9286d95a1f69e893a6a25ea087fa8624649c7f9350ff24ea190f31436c49cd73c428224824a5e50ce511f24613d2cca192349cd10db18534472a262d601496b6143153f7b5b104bd650294ec0a53f7b4fe818a39489ad62d64bd2552c296b5a86f2b423623cad0a6a0850a46f8148d11b65e83acb33143145ea6aeeada22649c3dd3b13b6741aed2892b5a614bd0d72261ce9393f12f226638794911514ecf704bc8549c899be688b51a52960723bc7fa7615b0b3a5e4ac3ad3b5dda530aa085ac7d13b545ad3942d4b59b126a0332f5dd5b4a5)))) (br 168 (br 146 (pk 7 13 0x65d6d5dcb38024e15ccc1870870abae2849da912718e70836ba2c2835dc524e3adad1571c53143ace11a23c48787090f1e20b617a4f8bf3ad47078abac1a460e157449c788709d6d696d5ac6154107092e1de938f721e3c401949ce118a2f4eb06892209270b0a0eb35c1de7598a3c443cd148d65) (br 194 (pk 7 13 0x2f47f8ada763442e656ca51a26f96d0a5b523067d8af94742cad9c22ca1d660d3b13b4cc2dd231ca27668868a4e0524dc6b8ff0ff48c26e148b79ca9d8728d149ca51b11ca0126f893afa362b2ada27648ce155c35c6d8b295f3ac2dab29be2824ec37d5f3851b) (pk 8 19 0x5e8e13621a24d4f6836c9107d2f444cd11e213312426a249c749c24e24a4617755d3b08546ce1715a52ba0e16f4b395b23e1735dc4ed5b0e16c5430eb46dad0db8a516f2f41223e9a23c43c5dd71414ae28ad9e2344aebcabe85dc495940247282493b3448d8728d134af28a097f28623623e46d41345bd06d1411a2deb626b4b2a8a0127b4de88357711b56c9aa8a009294025b16b411b28670b8a286e8abae685fd3b09d87b922e2aee3fc5288da8a57c744344a5362be8528ff23691a7a05223639c48cd15f43cd650f2a8e595ed5b44d40eb50df55945fc266a1aee46c286a3ace5bc34424475a3650d5d71446ded075b8a21eb291b48da9))) (pk 8 15 0x1e62ae7591b0192ce628d49a20d7654345573941e61269d9ae36c1aeab89da4a759130a5a560bb0a55b0091674ed5723662857c55cc54ec899a21de2966b8ff3621ae3455739491097ad61de2169daae226688064eb2365e84cc8587ba762e67faae0a26f91b3141ac7f9a917a9a94a1d62d60929f8ff37c4ec37c63ace14b39463ab6978a595b18e928b98859d64ed5702eabe8d9c22261e213b2446390f35c42cab865a86759132f42441259512f6a4e50871ed1ed2867ba7668835c291854ec3ad130916a4c5004bca1f646c8782846d3ac3ac6fa7eda89294328e23675892a7ed48929570728929791b614e11730295ac3ac5dc4fc97ae64ac8f991385b1515650729222ae50cb510f0e51ee9d91334446c8787391b12b14455d3b3ac5ccbf91b6a4c50249a942c9d8b39333fc3fd2b0049d6a191b3855d))))) (br 152 (br 112 (pk 6 10 0x142a19255942743fc51d330cb42cc724628e296af80e80ea4a53cc71272164cc29d4737cc51761be4fc49d4313f3eca7acaba8d682b52561410a6f92559551) (pk 8 15 0x32d431be1b65bd2507597b595512fa5d45944e8c70d704baea638bb039494a19220e713a2152506b48549565286a88658f30f35f4595510a19b628e52ccb5d4f12f4154a896a2a624ed68758b79be0ca2a658ceb495850cb2861e26d83ad0b1472a67d8bda461d6658639b6928b196f0855442fe1c8a2b1614ebb96f0bbb6242a866faca2c612ab2afa28e2566149f92757c52c4cc93abed685d8b28b3885abe71424c9f9371b151d6537c850e57530453c3ac73a8e1ce93851d4b59c1b6798a18d73dc52ceb108a961d752ceb0e71ae5a8f219693abe0c736c27cd712e2ec939822661ab3050b0938f23056318724e42c99866cbb8b38d227d3327e42c58d273055f37c2ec49ce705d9d63c83c892a4ea783c8c36c449cc113f2ea10b50c9f9826faca1676c412e48848b6237d65504494c283ad270c137d65544c5)) (br 168 (br 194 (pk 7 13 0x1ee30eaf96f1764d44ed4118a0a531cd109aa4e28213a14a85b8a708939a22d4df0a517634449c0dcb794a6f9820c137d650d71c254c36c1266285537c37ce157c1be6381eabea081e4c55951b0fb0033ac639231272b431c9d16a14a39c7b9273444dc7f8b2a4e1fe48cc73840d27582696536c58ca530525) (br 178 (pk 7 10 0x46d4f1af0c537c44d4f3ac3ac8d8898a1b6e18a75bead883cc971ee3c4bd90f1ab3ad2501a9ca3ac3ad250eb3cc5ecc186fafe18a21e6dac21f636c36ceb49469032ac25fcbda8a6086c4ef21e24e5bc878bb8eb16f60d4f5848d8a78b68cb99b5ecd7013a8e53ceb49523) (pk 8 17 0x11b05dd430ff48c8daced28b3a8a2ce9a8295732de46c4eded0c70d7304789271c228e75a4ad6854d3b28a28630edb8c39b757c9d8b190b0b729e1de53d9b18757d2314f1ee9da6ad28608eb1774ec4ed356b56109daee6455d1670c5286a38a0a763065ec4954b36617a1ae7d4c51c2bfaa6133236236a597f33e276c388f8778ff50c8d9bb11b42d7b06fa82b389391b03537c5fd9f11b362c8aa6e2843d531912f6a18878df46c77d7f6f42c2cb8a9ace6ddf51531412a66dd7f19146c54d252c2eeaee2f62862ce296bdb2ebb83ad8369449458492b6e59d877443441fea18a1a8e166dd8a3a16bd8a3ace46c51c16cff11b59d83075a4a50c8daa623616a50c43d7b2cec3850d7b60dd148d6d))) (br 160 (br 120 (pk 7 15 0x9f97705ba76ce8df13b4944ed4313f42c8d8d89ca0eb7b4295432365e84ad0b22634a1e69783cd7b2de58d2b0df44d7702dd3b3cc858122bf9e658ca99ce3bc728a29be1ee6ba7e3ea68461da51a52b4eb5842767b90b2265142b4eb0d712f3cc758bfa169faca0aa25627e85ac21aebf89da8644d5d) (br 216 (pk 8 14 0x17765c3ad831830815fc06475922b281be0c895a9e2a89592203212e39c914bc37c97a36c282746b1c513f7c43ac8d8d60d64bc8d922b684bcdf614a504294a1b452c60d0b09f8f26f90f4bc52c5d83ac7937c87a8614a8d85d9830df34abb8a99a54fd611472961d6bd897a7eb28b091b57442c52c0f2a59be978a5a36c29c20c550c21c39cc721e9791b1bd2366d831d771a55b56101aa961ae9f88959454cb284884e9ce9791b614bd18315d5dc9590b23e2161be6b9654fc5dc2eed2ac2594aea862c653c6949fac25952f0c7614e5) (pk 8 17 0x528b19435dc57c3ec89aee688bb98a3da4bca18978b0b2e0475dc9fb0e6289986fa264fcd15b403268b2a0a2b28a78b68a51ca3852f0d1495851c51f916314b5eda17b41cf148bba86d282ec7b12f52c65da5584296fc852d6135c6d82b4516956517f34a2ec7b431ce74bc8db0a0d768458543236ae86390f14f1ae75825cc717f3ac5d9e627e9794323636c1ae92aca06a0f46389f87d93b3dcd70f736c8d8739a10a1af6b29d6b086b86ba4a1ae31d2f0d746d852f427e6b89590b39c5fc3dabd94f4bc3cc53d2b4947e4528b350c5dc9f89fb4ab0965035d7329e9787993b495853dc8786da36688a390f25e50c8d85dc75b4ab087e435236b295d0afa36c29c210a27ed295d0b6ac25942b463b0a9782881a94a3454339491))) (br 96 (pk 8 19 0xa2214b70af9d64689ea16276296d68a7aca3283ac771e642c8f879926628574a593b3bc54c9d9fe0c53acd69652de44d4f21e6d8799a21c50d4368b509f8d1215a50292340446539465c5d4bda9e1263fd3f27a09b35c7f8df0b7a4644d4f0df2269eaee2ce5ecae8931fe34457cdb4ec1bebab0610f37c36c4fcdf31553091b0e5ec1dd970db4ec3fc4edab5dc4fc9d875aba49c3ac8592f37cc5075aee24eaf87f9be4691f0df4f44f4bab06e88b997b2ee60c9e866cff2261b6bbb4a575dd1910931b6bab5a1e62f67789294f3ac296a79b61b66faca0356940d74eceb24e37cc55f46909db3a12f775ad1a11831be306a5b3a29e9d98a3ba0d66293b5f47144f54312353c0d4bba761ab4bc9e93b5f5a529449c49d0b22617f2342357b6843cc85a7e14f14f60ce69756852f060cbf9f6d0a762ce57ca786ccb74fc2fe468ba97f53da159545) (br 120 (pk 8 13 0xa19452ca1ae21693a762169a87b8738d08df49d4309a90a5755308d53d770af94f35c63a460f3216af85b8e70bb3dc3cd0b4ec42c1764d8a78d7234f34d4215531232161e642c9191ab2a7e0b7a9ebb863a462ee27618e9190b4d53f0971be48c2cd3f54ca5089abe5149d88d85997d50ca9844a9ebb885a7e29e27e979ad0b35f435a9faa6529ca2763ac36c450db1b41b66891a14f48c3dd3b2a6684246a793b5f47d06714f5f4a513f0c30934fd6508d685452b452ca781a8618afa9654c7b91361c3ac3bd232262944ea9e6d8758618fa6589792712754c25d4f1bf29ed092313b3425953f344bd) (br 216 (pk 8 14 0xbd98706b5b40d48faea03229446cbd1a22da7293d7140d4e2852dd148d830ef1d6356798cb9be1be34acba861c55d4d2a9ebb8b69750ef21ec183446fb2e14aa186fa9ebba5e2464fca9814a728bd97ad2aee28ac1848c6d06d5dc1b5837453b0a1a7e5dcdb8cb870aee9385dd9d2fe0f2ba9be27650c48ca1aeed289da8a10a17643d4327653c9387594329e6f94560d351270e71b6344314df50cae8c1a9e52c7153b0553067293d5f47743145eaea16e2a66fafe5ec59c9f9d63ae0b72046b8df1e69f93b081306a7aee29e06a53d7736c7757d08910f1d6628d148d65) (br 60 (pk 7 14 0xbb50c9d94f2ba276296c394529e594eb0529ae6b4b2a7e12e2967593f13527e54cce8e2bf229e06a9ab4a529c21be50c25d4f08785a9bea9895abe19737d350b70b737d654fc0a29f86da9e43d2315f29e246a1908aa616d54d9735a1229a97d1431af246a5893a9ec1835891a9e4fd653ac53c5dcbfb562fe53d652fa24ec18bd9770ff1ce9f9ee5753b3142cc25d4311353c4229d89590b57c1eeceaa6336b280ca6a9f83ccc748cd1) (pk 8 16 0x15f25e2161667b8798b721675885861c7da7e0669d8afa9e758599ee3e91b35c57c3dd532961ee7d8638a59d648d4f14f46cdb13b29e2965989d9532ca9f8af98e27e87857448cb2a96798a59f642c87854d2f1e67b9ae2460ff5dcf721e6d82895f2ca0513cc93a9e2a657c145654fc39a738a7abe5954326a15334a2fea5a4a2f6a7853d7b2ee5f55d4eceb31448c54d3f2ca14b2cc5dd6334a3f2aea7629649cae8739860be5d86855d4ed43062a7e2e65dd5d2dc2866193e06a4281b8eb15f4ac8595d2ca2caa593d0eb53cc712f1d68d8a193f43ce10b327e2ca4bce70b7a7e13ea79453cc5dd1b0e743c286a28b692752c4ec938b7a9e54d770f30f34ec52d534fcf734428a7d8beb0e574186a1893aa616f2954f11b575770fca8652cae9d60c72947e442d5f2a6594d14fce5)))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 135 279 (0x10000000000000000000000040004500000000000000000000000000000000, 0x10100000101010000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 76 (br 112 (br 168 (pk 8 15 0xce3fc9b8a793724e24649d572fc24a5698613b3fc50ce70870b62cd2732c02e5d849d3132c31ac995d24ea18c229e55c02ec683fac26593a09d4c45cd5f1a354c1b62c89b2ba1aeafa6e24e5ad430a309d29455d4342c4c4185670a557c55c7fad69989988593313354c32d5f4c48537c30a6f89b8cb0ab3145b9d68d90f1730a550c50d3329e18613b49ccb3ac28665a460fb584a7b0a7281963f853a4a4dd0b23e1d661d3304ea621633fd3323eb583d8e89a929eb0899aae0771f46ac8514692a4646cc7) (pk 8 15 0x6f85b832986728a995706d2fc619d62de162a798e314142658429ca46c878978b71866f8a798e315b106ecdf2fc37c37ceb32c0448da760bf37d3f19312f6354f10b25e43c8d87590f32c2fc8d94321e36cbb07b14342c50d2f07b43c4d1530bb50c8d86ad88a18a189f8eb53cdf0bb46c8798a30839ceb21e1d631d3f1b723643c14a659ca0d74fcdf1ed31c4ed8555d9914326626c618c509d10a6f81d4c318532ce50df09590a928aba6e2be46d4f31c2ce4ac5b4e52369d82dcc70b6a164ccdf4fc26c618248739ca588c550d9914323630aba1ca55c1b435cc757453cab95d1853d0ae9d646c0042d60088592b67cb698e16b49c64cb6a166f90f4fc1ca008004273ac2c4c3008a7644cb6976246878c550d61)) (br 114 (br 168 (pk 6 10 0x1331230df24e47cc150c2843ad4329e48c5514324e1277e53b13b53c6a43a2a1a4e34aa79d614329ed4b263f20ff50d3d3222ded4a4627a53c53d61614a5093a8624ea7832d2714f55d23049dfb50cb094f64c7d) (br 82 (pk 8 14 0xa994f0758db1dca78511b4348ce8634b53426f4a194f1b4590d710b29e5382b8ee1ae256a994305753c5909391b2166b8d21a836c85176072614cb09d82a9ae5a84ac152eca78c11644cc3b92b0774fca1836cc153c3509d96a06a61912308c283095750d9905f2164ac8787e5272265b5430af9ae9d811dd118d4bd4f0a708f2fe2c8fc99d2fa14ec68ba1a87f92716b4ec37cb792753c9518d1d550c0d53f08519d78427e1ab1ab68c227631aa793f1273424fcc2bf27885b543665610d4b4a0c2d899909dbf244c309995853d) (pk 8 15 0x1be0924bc25e24a9e4f4c70a19d637c89829a5e2ba9e99613f55c6c435c658c2a984d8cb50c4ec1253f08950d5d27a42a13b145a9584b50b10f131c1562e9820ad27e6386b8c706a4acc16a41862488d94309b29eca837dfb13b246a7b7a60aba16f59444d5d0656f430a7a14214321644c9f9be14f28489ade06a93831cb311226c8506b8c31574ecef0cbb2a60cc69363288984d9862366b8329b6469820da9be01236c8d2841b43518630ada3487586f92f4fc5753d12716b4ec89889a7a6583ac7f19531c55d3d17d584ad089024a86b68b68cba76ae9611234f5991613c47d))) (br 120 (br 152 (pk 8 13 0x50c2be9b9e65acdb16b15f19353c295373ccd70a52ce5fc5fcf31572cea996b0194a53cc295534dc5fc294a9ace2feb597316f50d0b04f89d3acab8c749cdf0939ce1e61767b9b60fe4ccab8c3abe266b59be26642c93899ad648cc72b42766d90b2d60bf5ac85a4e5e8af8b70a79d63bd232162169387356b19629e5ad2313f0a7136a18cb42c850db0a79d63bd231571969391a1e61af3acc32ae19f42c939961ee48c37c9ba166d85b8f72162e642d2714f48cc72b42868586d98e32c50d272f565) (pk 8 15 0x3cd4f032b1e544899be36c2466b81ad4f1ae6d91a1261266b89d8d736c9d1332d648c898918919b6b287993aca89d9271230df49c8d16b246aeb7a18e588638f722661444d9513b2d6de86d9ce5e8c284ba9e50c31c9a8d4b7a12e44d85544544999664fc5f56115432c53c6f52737c4dcc72c20f732c639612c44fc1de7589398ea897a3e8ab86fa860ca9b86f91b3a2a797f0c71232366b8899bed48d4b221be2ae3cd330c342c26a99a9e49c35d136144d4b587991b6a46a591113142c286d9ce5e84cceb2760c2a786d98e37cad075ad654c9192b28624627ece8e6b0a6856307bb1a9d9130b18be92353cdb13b27e29e979ae27e53cdf17d44da9584a5)) (br 96 (br 152 (pk 8 15 0x26c58cb99e61c364c42dad6942e6ab8a1ace5d8b387d90b1766bad621634a59d232de5acc70bead62d66586b56b31c77a4e11e0db55d3721649c1d6938c2a163fd6707f8eb49c6153712755d732de14f5f42cd732ce31ebf8be9962c65bcbe8cbb6a02ad2a6e2e6938b39732fe2ce5ccbfa4e85abe2de1735fd331b52be858fa8eb1f514e6380eafa93ad66f8b58a894f27e2d61b565ce694f48d570a79d62be9d90b26e4fcf335c216b584ad5731cdb04faa616b55cf30fb18e938638b3a86858b58e695f2a6938638b3a862d659c63a7e8590a1536bc31d0b314df5941965ac5acfb16b17336e67d5f2ca858a7831d7342ca1a4e6f85cc3bd670f353ca19be1f64ad570c75bcdb4f449c64c9396f05daae9d8aba7e6b85d8b5aae31cdb0b7b2e59c9384cd932de30e64cb7abe9f8c99670b59f69f92755c59c939732de6f54337d6d) (br 82 (br 182 (pk 8 17 0x15719350c55cef18e17e938216ab8a9a4e758878859272deaba6a1f617649ceb4fc5bc48d2721e08558c939d6a79ae2a6216ab8a99433fca78d72360fb5bcc721e6d8de8c98cba4e47db10870651963ec3bace14e7f8c34cc23ede89391f216d8842c64c20936a984d9fe99aae1d644c4d5a13061b69990f1271b4326cb8af81d9352fa9990f6856319312f1272fe9ab422c6c1b7a0ae2e6c1b0e266ab89aade1562667981c95f16754cdb2d62ce758979f6c6a9e12f3ec805951356745fda119315754ccaba2342fc863535054ddd19455cc98823ba26b2ad883b8410412a64d8164771b45fca98cadea8617649c4cc9387f92757c3fc4592754ceb0bf32a5fc18d5324e8586a453d9300116ab7aa616767458da15acfb4fcdf) (pk 8 12 0x35c49cb1a8632633e64d3f6146841bed59a150d7d0df2c61be9f83acd713f37d4f63427e798879b619d4fc35d8d0d764c50cbb3ac21e4e8a78fb3aaa1831d2f4fcdf6a41fc938eb2ae32ea989381a44d37d3f0ab9d69d867cdf06f8a2b18b39633ac9db1a1a158c3aab1b56356ab8288df5bd857e41fe6389b94f35c53cef0b707332c53cd70398c20c2c2991352d289d8ab9673fc48cd726e5d9d637a246a784183d97e6586b94329e77a4e0eb34ae689380ab4a362a9b0a1276bc0ee7f89ba4e2be89b0afc81948f9272169a823d7f2e6a985cd330ff54c85913615bd17f30a1d69b90b17f44c4cc4dc999fe44d536a4df54416f48cdb1be4ec2c26fa26276187585231610b0bf2306ab93f57cdf49d3d)) (br 52 (pk 8 14 0x48cfb21627648d2721e2464fc53c9b9e67591b0f315d50c1cd4f10b35c594a1a6e12b53c7f93731c8d90f36c4fc3cc758fb13f1754f09349c58c4dceb36cbe82895313324e10e4cd5354459c938a9a7eb092f3fc36c574c544cdf1a52461be6d843cdb2f43ccb592312737c4eca79b61be35c8996b24646abaca89190f0733ac93835ceb5ac29c4d46509393336a9a899ad64681b9ad2d6429be2fe53c3cd4308549c2ce42a7648c1b69b87f8db50d6b57454437d274f5bd1231f642c3ec91a4e43c8d8144ab91331c879b63221e6ab8f0a6a15e9f81b94329e5ac2667da7e10e8990a2863ec42cd704544cc537d6d) (pk 8 17 0x919e646c28659cff0a19fe44d6b37c53c4d8c736c1b6638938c992a6faca15d2867f877abe13b3fd5718e12355c59553286938558778fb2ce2a655d330bb2d6a1893a6a53ceb085a6a578558bb1962ccff2262ce24ea18939434d43ac8996b53c2bc59c0ccb5b0e75a7e43c28632cff07595e9a96b23eab91a1f608a1de2fd5342c26a5594349c50c59859d4332cff093a86618a1a265a8a1850ccb13e2cc5d9fe44cc537c1674cd4f23611a4ec37c2fd6754c44d4f3ac3acb58bb22628644c8d17aab90f0bd059314c736d6d)))) (br 94 (pk 8 16 0x1b355c50d5f3ac124c709a9d60929f83ac0157cd70eb36c31d4f16d0a19d66581a9b604950c0fa00a7eccaca1a94fc2da758529b614aab8c70014fd995844fd3d020b324e858caf9d609b4fcc713527e092af9ae3520758c74fc3ad435b5995845853d2d455c42ceb21e46c35c5ad4332c3ac14a2ecb59d6a187596b53c8d90f36c1542862094f5b43ad8510f4fd651d128614a9f9995844fd3d1841b6a18a190b27e49d654c450c9b8a19664cc36d1b04ea4e127295d113b24e26a5ab522d62d424eb58a7a6ae689ab52de9d61d646c30c30d2729e24e928d9a6646ca50929d634b0a13326e2ecf319350c3fccb1571760cb64d6b27461c6b96a24a2e6658b2a8693832c778c196339d2726e4ccc74c551) (pk 8 13 0x8db0a1be5456114f2360ff54c9a9d648c53c9a89aace48db51532662768db0a08b33a7984599d3dd5d6f412f6144bd3f3dc2947b8ff15f29e798d72362be35c7785d9fe659d615353c29e9aa862becc8af852aa61aea79d637a11b53db1332c2828c5d9fe1766b854ca51fe75a7e6fada0731767985dad61e67b83ad372c65bc59d330eb04d92a99abe1e6b59be1ce1769b8ef27e0bb4dc95851a867b836cf32d627e859beb2832ceb13f17350cdf5b5311532761d6b08b186f9fe0a29d90f5444bc3fca79371614ec694638bb48c87aa25285ccf32d62d66384cd532d66fa624e87b8ff0c70533ace709783e6f83ac9f9ae276738b69be3ba0a2d4ac22a87f89d91b35c286de9be3089d913246a88308a19be3263dc32cc70b395f2d69994337d514c4b5)))))) (br 96 (br 152 (br 111 (pk 8 14 0x30c50c39ec796d54c5957d0a71060f65b4ab16d30d6b1672e61262da61ad6af8b99432dceb1372ae2a69f81c93f53c54cb5aa234c5c4b693f09b1a33ad572de2d6a8a867f8ab818c571369b93f13708f4fc5a82baa65584fd731872e65bd530595c49f16b1436b4b73ec10a2b5571571435ac5b8fc87f8b7595710b715a3345daa29b8758b72da9f9e616754426cbeabe27e2cea9ada1361373fd535c4544ab82fd3f1934dcf35ad3316d27a16b59d510a72da0ca0b25396d59cb7a862665b858c6b55f1a32feb5aa205927c55aa69380e4f31536c42dd654fd0b) (br 114 (pk 6 12 0xaba9e4ac9f863d4f017a4619eb5a8629e5ad5749c30c6946196f266a189fa9e29e50d5114355cff0b50ddad62cd271233fcd70c31fe1ae49c54d710571fea8ad613b35d573ec594b689f93357cb79630cf55cef) (br 120 (pk 6 10 0x2dc391513bc13661a16187326939370391a349d5108b0395450b5ac16b35c95a9e0bb0e4b196b4dc53d3f3cc29c3ac29ccf48c14e47a4e3bc95aae0b73bd33) (pk 8 14 0x49c59cff16d4fcb186b9371fec99330b1bdaaf8c7842ac664d4f1a50d1a4ec99631272c66784193712349c5b99aa18b18bb09b2be2dc2dd3733431efd95f49c63d930fb13753c95b4a30e7144adbd1376957109594e2d4de9335b5570cf246346c98cba4e6944ccbb066a6e346938ff50c24e6b8a9ae650c24ec7a9e5fcb38678d599336693b46b5aa21a33fc215230e6b463f6af99e14f594b896d2fa48c5b99a27602b99a9993e1f60827f95f33c3f66696eab9de2ae2ae4ccfb2861575454f0d2abe64c5d84eaae7787f96b16e9f84b84fd4f3ac6b43ed3f6942bcbb33c3fc57c3accb875ad6a78b5aae9190b26e1a69f9ae0394cc2467d8c7a66ab85d8c305b9de998309655ad370a8a46162b580dd974dc2f53353c1267d96b1335b53f334f3)))) (br 182 (br 114 (pk 6 9 0x136858a19d644c5d84fd0b2bc29c29c9b30c3ac898619fe2166b8850ff134b108b12730c35d0b0cf44c99855c395c469) (br 111 (pk 7 12 0xb30a114e0410e4af33c04b49ceb13f29e29e999fe2665795602d11408a209d62ce99893a1644c9f03929e4cc3ad3f2dc23cb59131134cc690ef079b3605a49ceb2261e6b5a9e10f54c3acef50c5ac104a99d60ff54cb5a669f91a02d4bc29cc396724eb590b22618d0b459d3354c2c2a1aae14e2acb39271ae2ce05a5755f2a6758b3a169f96a09f7e48f86188f94e23e5b8af0e4286998d24fccd) (pk 8 14 0xb0855a8655c5d870d4327e4cc5d93b05955cd305a85a97e2864ec9b0b753c538a7986699e60393fc61d270a1a4ea989392b286ab822c410b5b3e9389394e9f89f9130b585a44d931873c2052c7a4ea785854315f53ca9aba1571044ccef14e2dc31ea795325657c29ec790b55d2701696a53d93085574d33ac22c21cb50274d43cc75a7e11a32649cb796aa986996f15749c87abe1de6186980bcafa4e75a9e1d646d5d11b1a4d70aba161572149991f2ec2ec30d3354c5749982ddb155d3b13b53c9f8b58ff27e4eca787fa662be5b8c31271fe55ca793f2f428444ca194e1572265389f9365e88596e14e618721ae13f6544fc9b06f35c6510a589d622627e6b828cd716355c5b88753c0af2f4ef17e2be5ba6614f0e4c33cccd))) (br 102 (br 176 (pk 6 8 0x2c6185875511e109dc2a2c691b9a674d0aba30e27ecf853dd53bad4858b421f65bcb59cd13b6858509fa4e05255d3b675f9) (br 174 (pk 6 10 0x5b89b9be0392dc4f8b205d1646789998627c0e4ab87da7648c58d1b53c0e4578b718627d4326c58c2dda9067b52b38af93b24644d4f2143eca185ba9e4dc898728d73fc53c4d015214b1) (br 184 (pk 6 10 0x21633e759330b5b7ab185ba261fe49c6c5630e6aae58d653061de32ab3a6644d5305d0ff24e44d85093a6e44dcd54405430e5bdcd05d1933acd4bda1e6705b16540ad10a758a36a5a50b9b4ade86f55767543) (pk 8 14 0x727589f8eb4dc54d730390393ad4f05d28c8781c9a555c162f0bf229e55c4dc67c75a9e43cabb9a68453c29e1caaed8b0a16209b55c2be4d8b753ceb0b10a31a4ad1f901cb2a68db117449c2aefc82eb62a790ada83ad5309b9e6ab891a86e08d18b19d63cc5bd370b19d6a7875a7e17687b521af3ac5ad3306fb620d25943cd5f0eb1e6b5a9e35e89bf22ae4cc4cd672a6de8d19731af4dc7e54f1a309ba4e2d65bd4f7e5b50918d2d28b585bc8550c3acb196f0eb5ad4f6b434a4cd6b06954dbd734072da8b3a660ff3ac9990b1e62668dabe3463ac8d8759433cc99a4634607253cf30479d66facad4854cfb14f4ec4ed3313342c54c7d82ca6642cdf13b46c1f69b8df13b226a7822d374ccf361551)))) (pk 8 17 0x9fb1e1869183fc858fb21e6781c9331f66981c8d1a4e7580e4d31d64ccf318d1d60393fd370b2bf29390b1632a610e7fa6643cdf226a881490b1ad49c8990f0d6a4e75863d4f2264fcf101c92643c898ff37d611f90ff2c6ce823d510d31ca9993d61403970d43694614d2a26b897d067ae20df5448d07f26672aba2661fe55c938d74ec3cc99a6a1f62b4429be24e42c998368539562cc3acbd0852b5cd5ac3ad3d13724e1de3ac3acdf266ab842c8f1635ad4306f91e5ad5116b4f41166b9434d57116b023c395c49d80e5432764ac3fd335ac8516b2355d6f43ac082c691307592765c1a58d54d370f31d64cd350df19316f3266f9fe19737d272261be634eb50c3ac49d5f4f43c4758ab8ad48c15c5682b9e63c56b0eb2d66f80726b9e20fb7e40727f8c9ad6798aba166f882b280e4ff03942c898919de3c427469162ae89195d09391350d7139595)))) (br 120 (pk 8 15 0x6f8a889391350d711a95845c4a889894f33c850a50491f953c9899e2eca10c32e226649c54c9fa1607213e5f95114f24a37caf34c14648cb5b462be5acf310b1373cd6530c2bc738df29e55d414c43cca09611275c41be7589b9e648ca09712c2618fa18630a6a551282584282988c22623ac8590a5295a1271ae42858cc2ae2575bd0ad24a082b295d654b112325e3cc8d81c8b59e63f27591b53c42c898eb1e6a183bd3b2162862c6929d69f846cb111b2dc2624294eab88580a5cf24642cb70a5186346568b750c1863e82ddf90354dd4f0afa6e999e61371a46ba361de4cc1d679a6e3dc2a616e2cd6b3ad27495511271633cc89844ca716322699aae24aa88b2963226a1ae21e642c9d92f2c653c89a821d653c1240e4b150c8d81c837a462c44ecf74955d0d49d61d65ad4302918627e92851aba9d9130b5b3e16561ceb53cb18ae8b298553d57584cd) (br 94 (br 48 (pk 7 14 0xeb734b882c824a6e53c9f99a3265c4a50d8ae2ca93d1af1654fca7ac207f90b4fc4fc85a862ae99b32b6842cd70abb321f642c5ad33544be9a606a4fc9982ca6e66a620abada6b8cc99e4cc2865d8a19ee2762da9f9c62ca7d94f26619e4cc5853f3cccd21e978164350d319aaf8cc8d7214294678a890a7180b2679d635cf346c5444f434d6565432a6794a0e734c34d574c4ad) (br 168 (pk 7 11 0x1a63f88592755c8d90f26623643ca50f3216116ab85da669883ad370b749c37a75a7636e8d89993b1d61ae93875a3652857d254c4b50a505ad333cc24eb5a4a9893a09d96a778b09d60fb0d43ac98a861fea78b194f0bb3ed373cc3fc9b94f24e29e16e939d6928b887fad60de26c7796e18757cb896b3cd330b71e638c4ecd746ccd) (pk 8 17 0x5845c53d34249499889b7a0d33fc9d92f2361dd50d251574cd6d16d2ae988a093115725e46d6d06792f236b690a4943ac8d8495dd5b5612d424a52892a624e8b38b71ae04a4cceb2361fe58c35d6d236b78208759ae1ae8d92e13f49435cb72369382d57137a09b2564ec859a62d64ec4ecd32166b869a4e1e653cab9430b764c55d270678fe929d646c878664774cd6d2144e83ac631635ac16a289252c69f83aca1b621d699aae19e3ac0e56b53c3bc53ce30c2b62ab90f06194f3cc8d83fa4a75aca0b725e5a9871995ac494eb2c642c4bc759f616b66461ceb50ca787daaeb086156150419e3ac99a865057133449))) (br 112 (br 48 (pk 7 11 0x4bc27c8d97610a37ca70e689f20c998164832ec6194625e2166f95e2363ac4cc898b6898aa2429be1be5189788dae221646d513341266f887a360b20ba6fa665d82152f1512da6f95e5282e8cd2be0926192f274276ab84dd3112750cca98d141735710aba621d657c9db6a1bec291f544ad) (br 168 (pk 8 14 0x6184dc8d4948791b0df39443c3ec8585b97e6f91b2145ac50d3b1572868593315748c8f849d8d19955ca1850ccf39449c85853d8d39cd312512753d6121e3689394f26236a9190a5686f86f97e2ec6b88593312343c8d81f435394852942d63f8518a99d69b94f075a9e9187794f0593fd330fb1532be7587f8fb4dc5ad0b1cf3665c459d6b4ccdf0af1362d6d18b389b3ac5ad3350c1645ccb585bace27657cb592368db50b71bec2aae1be33c68c350012dc42a3627653caf854ca32463adb330e55d613346643ac77a4643c12349cb091f2dc43cd713130a584cd55c4c453ceb0d354c30d3716b14a858b58ff29e9991f37c9d) (pk 8 14 0x1530974f458d852c215e2fc5b8c30a7bc258813892813a86b584cdb1236b39612e26682dccd1864eaba16d2ba7285b91b0b75b4cd1640040053b23e44c27624abe33e195125431bd1a533e085125bd675575c41be248cd06f8929f84cca32362665b81294a1d650c8591f37c66aaeb689795f2d6366c28b5b1a18d19ab5b3e00224e43c698c31273359f50c1f6b592b5046151303695a2464e81246d13a758c99ca14605a928d9b0a6744fd2f33435d1b0c28920027daae9d897adab0849cdf23614333c73c899be428429ca05b8d350c33d1b2140044ed1b394b10df1de2be5acff16b49c899410b312728c5bcb3a4a46d3b1cf4dc4dc14ce6a863e2928139be9f99a39e26e6f8778d700127e938df5849d57599))) (br 114 (pk 8 14 0x27afcb620c337c8d92f1f42863e842cdf2bc5a8bf28433c9e9712c24ec0e4c32b458846d5d1862b42669786ba365881c8c28af23eab9430578720394cc8d962b687e5435c453ca1abad899a0cf2b46180e557334286fcada988da82858d157594aeb2a0551240aa2491328458ada2d642c7d8af9d644ccd15f2da584a50698cd55c3356516d58446d5d0cd0cd584ad4ec3ec6945bd9557cb693b4c45c4de9314f5990afa36174332b690a58414a6794205921430cdf2366681a96111b29430d312d419ab28c2ac24f42149ea62568c20df33c27a6fb0a1762163ac0d2fca46568a513d2662bea781c9fe1433fca794a6fb520e70851eea195a1a60ff5943fd6b50c57cb5a666fa6214a33c85854cb5a6642cdf19f1be28c33c9190b55c2ccff0a33ac99a8616b0eb595431f94ed6133551) (br 168 (br 176 (pk 6 9 0x7e5a31236dc49ca7892a46ae82e82aa9e44d8505d3bacc8b58778f70352ae6ba760594ec3ad2353c3ad1371459cb2b5206a1d66153b0eb53dad) (pk 8 16 0x33c33c3dd3121427642cef13303f2664d9d65b86b84c5b52a6758e79f61672946b46d5672feb5a160851676cc59d6b4c45acff29e99833c4ccc316e2b4eb0ad3ed3737c3ecb18ff27653c6dce30b1a166f9330e305d3dc75831a9e4d842d710fb29eb2856a765ac29e77a46d1a861a359c42c5cc778eb54c7356b49c7b85ad433fc1be2dcfb1763dc8583fd732c620c5b9d69b85aabe2d60ff1fceb53c0853fc4c56754c1fd5f0f75ad331312c653c53ce30b38fe75a469281664f8b73ac33ce31ae8d850cff29e44c53c44ca79062a64dca7a6657ceb17305953d93099867aae2dc58cab8eb35d4f14f1d629eaba869189d8eb1ee27658cb2a6e0ad3ad5f1732be03a2b56513b5ad570df26e2fa14a61d7f57cb5a669883dd3b22626e7d889a8215e58c3ad5f53c1fcb8a6613b4dc9880e5b353cad0832c657c6a4b195f4cc91877ceb53d25614f3)) (br 48 (pk 7 11 0xa30a323609b57cf32d446c50c9b9e62d644ca09be6189b85c5433ac5853f28227e9d849d574c4ad08d99e13e504b091f2b41d6a193130c5d0fb1d644c57d431315044ec0d5ad13f61561197079b2e9f9435b4a5097ac21f60852d5435c459) (br 204 (pk 8 14 0x2ca1f6166b5ac21661715ac5ad61161594eb49c5959511f06342c23c2dd5f3ac49c87ad6b685b4df4c427c57ceb44c3ac859132be2aeb288591357537075abe1f6b084396b1855943ed6155c58455cd59de2865187784f9d69291b5753b16706fad63ec8592349c0fa3cd6b0ce9627d9254ec65c3cc59a762be8582cdb55ac146b59be0a292ada16628655c759f60521d6ca875ada6f8f8a4a43d650f71d61de859431f61f6928858fb37d5d4fc59c9791f0eb50c35ab78d5abe286ab8c28eb59c144b39435753b15744c3dc4ed574c541) (pk 8 13 0x16b0b516b614a7ade0a2654145850a319f4fcc290f1d6e68b3b4ab2899843ad626685848d530510d74bd3b236b7ada1434941c629ad60533bcb71cf2c247ca79be46c6baba1d616a5748d9ae23614646c28d2f584b29c62c8b5843c8da463269d82c4775ad4f1632162866f91f0778df2dc3acb14cd57020b2e16299aa609e1262c457ac632e44ca9b0e09e66c38c778df2265784bc396dd575942ae998b1adaa08c996334a5943f2a99650e2a66abada04f0e407299aa62a644d41615710fdbf216d2dd5716726eb581c96d50c14c6ba361cf0e491a4a2368f81c91b30a494b1575b1)))))))))) (br 204 (br 76 (br 152 (pk 8 14 0x3ec4ed7f2ce0eeb783093b0c71be7089d98ad28788638f33146f85eace2869d87f8999be3c4215275adad0a3b8a4ec51c2b462abe79842c3153357cdf13314748c48d6f49585099abe0f75fc4dcdf1932f45fcf13cc3dc65d6f2e6a18d184898a35c49cbd18e1ce5a87f93316a6f8568e73c56b1df1e637c51c645275adb15f450cab86397d2f4588b50a1afa6fa7a0c2092b58df049c915ac5ad7d6c44ec9190b10b276738a38a590b35c42c5fd3b39cb54944943085890a28e5f41255f37c5acaf8928da639c21ae56c49caf830a8e6589383099636d570db13f5cd4301a85d35c5a8c990a9282149f9e655c21648a4a6397ab6945) (br 176 (br 162 (pk 8 16 0x3064f8899be21650da30a8ab6b58bf97321610b57cc787dafeada7623e1275ac8d6b4978ad8c88c39d664dd506d2c5651a30978aa22668d5f60c5ac9d83ac55226afafe0b17956d68424e57c3ec68473a4eb599604639cc3065a763fc32d5f2ae7285b8b5a5642c9f98e03699668d5b32609d005a119359c50cff0bf0bf42d3f0c9a864fc1ce618c99832e685a4e14a7fabe2be30c1ed6b16b4fc30d434d4df0bb18e1f66f8858c74fd2f21e7088d8899be1ce4ac8dad615f3065ad2721eb28ab8e715f3dd3b0739a349c46d5f0899221f6c187ba86978c695f15f61d650489669d90f6843067396b2be46cab8bb1a10b3594df09b43d93079893b1e5fcf721e00106d594fb12f3ccdf4fcd1) (br 182 (pk 8 13 0x1ce3dc728df49c49cff0b321637c91a5e326af8a58f717331e57c36253afe7591b4ec6c41ce489a22fe708d89d643c004df4fc24e2dec7993795430a593f2be758494913dc3dc184eb32c376488e708554424a42a7e638244eb23606a309b610a25650cad83ea7e614f707d07d286939be68892865abe5bc6f837d27043a4a2dc6f9d69f83dd2718f2be75a8634227e57ceb4ecc50b131a2a2c29cab283dcbd058a7e50cab9d617a2de9d95721e6d87f8eb10b4fcdf09f9d625e6f90f38535) (br 112 (pk 8 14 0xc33ac294cb0df3fc3ad3f0e750c614c99672be3fc37c314eb2162ded6a7e1fe1ad39cdf50c3ac878d08ff52c31d3f67d6b1b335243d23037b5a3065ad852462467f8d690b2469f8d08ff50c87a5e2d64bd13062b361662ae2ec9d39c06a2742fc6d49c7398612730d0b15b0a75fc16293ae63cab5893865a96c289f8b5b0aaeb4203524409ace94a0f23e85f8cb2143bc684cb275ad18d0bb0b32163bd2756c3629399d64c34293865a96c295d0ef1ce36c659d621663d573948da760c36149187faae30a9f94321e18549c9f9574ed35) (pk 8 14 0x6b8b598a24a48cd11ca54434472a864d43146b8979ca7f8a8a261d664cc28c78df1cea1839dc54fc2cc618498c332c56c794df1ee9e885a7eaf8599851a14f49f9434bc345231ad27e55d35061a4e26a97852d6b27e48c50d353145ac979ca7f8f28619ee03dbca30ceb32c3ac3acc336c6345ad8504e8f60c26190b79435c244c30870f3274e73dcc504387268463c978da214d107395a05d7e4d13c42aebf82a9f61660fb1ce938d718f3dcc30394bd6b15f34218624ec792f5acc2bf272a7635a5ac9d92f44ca51ad17f3060b55bc28c93b0632ebfb269d82f4ff0f717f39c858f11a29da7e1e20f2628b51a29192f1434d450c2de7d90b4fc31d2313f0b73dc72a7624a2b41229d98a2be7286fa7e75913595a9)))) (pk 8 16 0x1fee287fa6a296af857d3556c5bc2b4b7ab60a3184688fb5cc2e675afe17f2f4ff3cc2ce91847d4710b57c38468a46938cd8e713710b5fd5f07b9f6b7a76ab863ceb2ba5bc5bc2feae9d6a38758ef1fe43cb3887ade918cf87fa7abe827abea76ada861237141c27955b3261ca91885b9a6f527017e75a4e2b650cf730c5bcaf879afe07f8ee75a8673a76b581fc6fb0a0f67586fab61b635d3b0c35ad130f72361a2a39350f32aeaf9670e10d1216adad6a28615570b5286a38528e70a5384688de89daae46d855f56d1d1075bea1d6c18729834ec8db5206a0913cca191b3ac44846ded314688155b1143344e55b42be0826f8f146c276b6aaec28b586f9a2a2aca0e13ac34470b0a30ab68c1a4606b5bd3ac3acf149cb6ad63063443c468b0a12361424e7598a3456d59525))) (br 176 (br 182 (pk 8 16 0x79412463ccd4bcaf867d271fe37e42d3f1271fe39c30cf704937d2f0851dd3cc8d8df57d4b1252fe16e9391b05118d2b62b6c29ee46cd111b1d670885859a5e614f299a25e7282d5dd5753b1271e56354316b06696697897b1e0dbb5e25e66d7f5ade508524e64df50e113f24e37cd1635450390979ca58836eb990f2ae346af86dd5f61ddd0afb0ef2985092bcad08a182185191b3ac79bba024c2ac3bca614b1334122288f30f346c24a9388d8b9a4a429d6184774ab98730a2c4cd2f56516534261c3cad8b1a19361c1b1335e5684ad8795b16354b0d1069c4900149d6b0b17d5a10b5635455c41d6678c3ab65bc6c5a10a338535) (br 162 (pk 8 15 0x1a81aafe63c2823bd9360c8f81faca2d60872cc85a822e8af09facafc8d7ae205d2d6ee8b5b5ad086189393b13b57dad1b72be2be61de535ab2aa22864ac5ad270a342c2b4bf12704ba4e4e98616e1762e29395a16b49c9d34c2ce61893ad624eaf8c192b5043bc93a160920b71256b12757da11414fccd1a107dafe9fa5e28656d0f17111f5049781d4015ac27e5c4d0a165049790a16b49c0053f0014bc8f93a0024bc42cd712f2165f89d294286d093f1a142c8f8afaa2669be70855d711435941453b0f724eb58b287ba765aca30939f61ae8593b21e2862d68599e978af8af8b8ad6938b2a868d8c396b16b2cac980051b2962be49c85800a26b5b421132d446c93ad62d6b2ab66f9ca24e0b32dc5fd3f3dc39471833cb327e7ba5e43c1244bce346c33c0f627d1b57c50c938b3a26b59651a10e32e69fa5e6f8978899be27652cf713f3341246f89f99aa18958b9a7e699513ccd1) (br 137 (pk 6 12 0x215b338443d431272b6a59512766a44ed3d16b276ae86980097a17ad48504552964ecab9513356511f19f1c2af9570e124ea593b16554585) (br 157 (pk 8 12 0x788e50e5344d09350c303934472b0a0e33ac788619ca08b146788e5345e50c31a616e5a86196549424d410513c4634b2860d6564c919a2395a916519d15f1b1594d0b0afc8f28f28d8b6665c5bd5f6143445a89f96e25e619272bad0867cb59672be16eabb0a25ec1aca2a83edad2ca39ac2aa26682cc7d0b72c41667f8599ce42cad07d96e4e84289f9272b455c9d0ad16739c49cef30c4fc9395f33a55cae97e7587f855ca34bc684ab95a728938599fe24ed98a087fa7e3bcb712750c0fe298d0b06ae8938ef2160a6d9b0a306326b79570af95ac2b3a0354fc1223f9270ef2dc16e2494616e57d576152f334e1) (pk 8 16 0x5e8759c23349791f066a8695879a96296c28a58ae8569a6708b2857d6561cc299a9f85c55f25e1433ac1d63c9be2864fcad3846743845bd4b16f50d410e116f6b55f01d60c33a70891a964bd7102e8a2b28b2aa26683ac074cd594595712f5a90494392ae072a197a3942dca19a21a2072728b10d117a17a9f93d286d08728df0d1154928345b1675712943dc2ca2a8b2a4a7585e9de0eb144df10b2d61a10752f06183a6f8b152cab8326b9983595431430a1bcab2ae20b32465acafb5aa899a03531a56c919850df4fc684c6a86978b98615b31aea59430a1ab60829fb5ab5833419a619bea589786fb5a9fabe2b619aae86fb1a25e366c6a86b89c227e12f145230289beaf860ccd0fb2f428cc692321e68aca2462deb28758668bd5954b0bd4f5716a46149f9571e22be684bd4d527))))) (br 146 (pk 8 16 0x3fc4bc8589b943694be98d12f216e689bb3e2161d6a39330d16359555c0b38aa67de53345cda95940f21a150d2733451ca1893885a8e0929b99a70aba17a0d151cca9c2ad87b9470a1a1628e878009a2294e10eb00155c998b50ff24e43d472f42ceb29570491d65ad473356d0cf0ef24e27e49d5b2ae698428a538442c6f8f716b49ccd0850df19ea3800aae2945e827d57335714c40ad384668d135aa3870ad65b439ccf8f2885b521d6aea4e63449c51cb512734442c688a538451c33d233356d5c410a288b69d60fe19e938eb1dd5b4c28a38b6927795713345c4f112734565544352b28abb0a147614e1077ace1835bd570d356c335654ec296b38b593b55c50d714c541) (br 206 (pk 8 15 0x70866abe5ac2be668ab9c29d83357f2ae2beb5a625f41ced484dd570cf50c979c204952c48d5707957ccd16b0fb2169b833ceb51c34c124c352c2ae6f8d3186a18248a195a33e3acaf94b14355ca5394294569e21c2294d10b3a962969b87595750ccd49c28ebf84ea961d6295430bf06134c2b4528e737c4eaae0ad3ac34d330e11a60fb2b4e755c17634ce71866f9ca09232e03a52cb533eaf830aae66a62b8819e6f90a04933ce50a19be2964cce529451ca1869a960e534d331e630cb115728e52cb51331930f348d4b08d49c385473443ac1252312365ccd0df16a0c2668174d899a2d57d4c56d0a186ba96b68a11623c4216678c31572c437c9d3842da49d4329616e9b8248a198642cdf33450c1dea1a763c419aa18335434ece15055d) (br 86 (pk 8 17 0x1132621a637cab9133c44ec8590f25e2626f837d5f2ae8d9c21470e46f92f23643c4bd6713127647c89aae6687289d9c22ae56c5e8f1504266898aba822de141334f32369d86f8f351d850e14d5510528cd13b2367093d0f106126650ce14c5515f40eb7b43fc50d2719a44d570669d6a388593728e49c89ab6ca8ab83aaa221664c3ad5139442c3ad4325e70a8a0853ac5bd372161c29999f10b286a292f24e1e68d837d370e550c8992726aa887d84f9d62f470937216286939331334bc2951b59da91bd127226d4834cf1654545454f45144cd471f656c93821a6e2fa1a6a2a860ff05b4adc555c28ea1893ad60e333c69800a4eab9ca10a5e8a3832e24a1649c95abe15f1256b12b26e7989592755ccd4c57107d8a89ca3e844d41244a28f69008b9a825449fb5211b5458533565) (pk 8 15 0x24eb58a19832ba4c459ca89a16154114b147296b28a594757446cae88db8aa88a594328e6843cd9503f28636ea894732e28ed0bcab6ae216d37c46c4cc2161b92f2265f81b8f26f94a1861868591f2ae4bc9d0832ba46c20ca38419475b57117105361541067b6e9784bc492bad099a708ae841aa24c45c437d51294e509db0a2ca19e294342c999a166a3adab89a219a08a42c8d90f27a0355b451de53426689d5c444c98a825e8a08a8897b1ab88a893d0a08a0a5e668bd1a2d4aca0b9a86595a95742e6758f1a461a637d3300110b51c9382c4cd4bc5fcdf2bad09970c9b0e50c34452ca18d137de55944bc49c9994b37d8d1270cf24e859332460a137d655456d0bd4c41c244d5b0e148c1c2a092f12f44c6ac50d511a2a288983850b2361c2758708d150d45734294a2a7a56c50c4ccdf0492d634a5ad0b2466686f9ca2665ea62b8837ce10bfb5244c5cd3b334504b51132c55d71485)))))) (br 152 (pk 8 13 0x529823c553077b26af8788c71be28e1eea98bf9e22ec57cdf5cc5cc9b9232feb19e624624ea98639c224e06a24e5ea8e48d631271e21ae608e157c2f470ade928c28df1271bea98a9878a8637d6f091a86b387089993b64c2a660d2558cb3b5ac8858cf3286a28739271361e6248bd0d89be608b51c2be86589390b37c42cc70f10f164c3c5432f42b46cd4331426e6b93f0a79aec989385d9b6a1849daf2fa0fe49c85afe24ec988050b5bc1f6c98d2893b3e5457f2de42863927314df30439c4ecf718e1ce0a224e64cd710b246639225e8658639b67887893724e1f69f854cfb12742c9db0a5f4b78759961d648c9f98e1d664c5d8c736cc149565) (br 168 (br 178 (pk 8 14 0x6f9f61ca3bd2721e05b9f693849a7653c87ac21de26e858a99f651c9dafe27631e3ec28ca29be939470d728a4eca3863cfb10b37c77a4e60b261962a66289b92730417f49c9b982314df05ea6e7984f8a78c7a96738b9abe54c30ca7a7612737d0b584eb0c7b620b7394ef0659827590f1e624e24e35cf10c30d753ceb21eb0a4617a8d86092306fa6e09f6c527276bf91b61430c7887b9272162b43ccbd61451c5b8879b63c4c10fb21e3c5230a793715319693982193304bf8bb26e12264d272f45fcc18b9aa648cc53ad25) (br 154 (pk 5 8 0x1332ce3dab18c2abe42c4dc57cc6ae626e57c4ed7331abf9913cc4ed61) (br 214 (pk 6 11 0x1c550c4ed7364c3ed1b0b9a8e928b187b9475cc1beafa3624e3c4b996f1272e65bd5316f1e249d5f1c292b0a10f73c1dd5f63431a9d8c9ace53c49d5f10f27657cc9ae65bd61) (pk 8 15 0x1a32363265743ad8f07bb1e7991b4ec0ea39c928739e650ceb16f48d4711b1a737c37a314d19be42c729d623629649c304df1ca75b0614348cd7b1e1be266b38a19ee49d9354c6bc63d23060a4e63c91aa6b08bf8bfa7667cd289d8c7ada28a51d672ded785143cd6d54d9318313b5bc5cc3856f51c46d6717311b5bd5348d9110b01f34473852c9f57c3ac998379fea98a395f2de48c1d6b9a764f457c3ad3b246276b7a9e2a6276a39235b4f305eada296b78708d15cc51d230ff24e3c468aa624629693abe9285fc93abe1ae49d5346d85059da324e30e24ec18a794363c8da7611b09349d8312763d530eb0c1495475b449c5b593093a861fe53c93b069183056d0c19d6b0a7616749c37d7357c43cb998312357d2563417651d731832a6b68a986f86f9c2afa3628e24e28e49cc11273c5530f11ee49c738e157d25615d1)))) (br 96 (br 162 (pk 7 12 0x4393f0a59d69391f06b9be18727d271674fd0b1bf44c42c5fd5f049c8d68431cf31e207272b063bac6806ac198f6849f8f3085b1e6b8635a13956d4bc0fb30ce501d1a30fb6344fd6f5b4d70f31f649cd10ff36d3b10f0b39be34659cd742c1bc5b8858b737c2dc859ae7d842cd70d7254f30af86fb06186c7a4e12737d0b3ac35ca791f36d65) (br 82 (pk 7 12 0x1fe57c42d3b13b67464c64d836b4e287786fa7e1730e5431a100150d6327a44ddd031d2f37c58ca99ae28657ceb12f53c1cc5da76628af89592352c2f4c685ea46a793f1431a136ea593f4bc0d48d8859d67153b10f07f8c994b35d3f25e1bea790f634e2aa6b68a58e52362a632e9d89195f35ceb16725e5d8f101a81bb5e9791337d7d) (pk 8 16 0xff18e2fa246b295f08754d2710b28653c42d3f14f2964fd2f1131fe31e93aa612649d6537c63c8f85a8c760c63d8d13b7142d5a12ca296be9ca1fe44c61ceb21e246639b62da42c8d8aea4e29653d2f1271fe24e24e75a7e246a7abe0b39d6ce9ad31a13e6356d54c4eca789394f3ac31cf35940a21a8639273145740d54b2d57d13b2be16e35d4f2362be638a993b3fc879b60c7114d10a709f35c7f8db2261044d8d1053c2a011854d11741a21c8da03935cb509f01aa764bcb71b65f4650378ff35c6d8650d721e6891a7292211a15f61c49d6f0d127ac187da76ce8cb97f276ae83bcc71a22be43cdb19f21e64c9f9beb686b821cff37c27e6fadac68c186fa7e13b60d9318f1b6b781ae7586d9be62b1ad68a78216c994b48cef10f36c53c24d2737c5cc6f8a79b675aca1b66343acae92712737cc55f469))) (br 120 (pk 7 14 0x4ece70a99664d52b1b624e85865a4644c1669a9ad1235f47d11328a12b674be8aa1ee42c31d234d4a5085a4e25642d3f2464689380ea7644c64d4512b16542d3f085a8a529ca2ca1a253c9f81b54f22652bba0eb5944fc2dd2725ea291a568918529234ec34491a4e44c48d4f12727618ea79d62c624e53cd14fcbd) (br 60 (pk 8 16 0x2d5272be61ca78af95313b60c0e5ad2cac986f89d96e2ca63a7e12329427e5284e96e48cd715f26a21e9182753b26a7599604eabe9f89f93d29e9189fa6a63854d235f4e115f26a59449d4b2760a20512da6f8e121ea9895abe1ce9d8b68e14d454c6385ba7616e6b85b9beb2a7e1b638487a4617382cbf8e2ada06a53c91b0629631a9f839d8d53d5f0d18a22e69fb5a15350c9394f27e9a81a923362be828864c3529637d4f0352fe16ecfa7eb2857c512fe5b406ab98f3afeb2864d2729ec181aafa9d9d60e73ec6f87f96d4fc4bd4f16d30617691b8a14f275ad12329eb788793f15f27e75897a9e9a8b98a5b0613a64cf71769d8d88a9a4643c6fafa5298a14b59443d5306d4eca29351c50f3216af8e8aa60da42cb68a78145e701d37c5bd0b21ec696d8456526a9f87090f48cd1) (br 216 (pk 7 12 0xa194a51454d3f12327e9d863d2f2761d625e91b06c683ac36d2360c48d535b4ae8c88b6a7614b48d8371410f54c1d648b06b68c98878629d621e91b06cea6a09252c306d7a764d446c36cbd0c731431cd12ba43c5aa46be81248785d92b1e60729d90b18d5b53f246688248db1125e87b8eb31565) (br 36 (pk 7 18 0x2deb687d8afb0e57418ac787b9a23956d68449d3514b25e53c39c979ee3958d05997a06a6d8eb1cab284682bcfb18e2dc858f314537c87839d3f64c6d9233442769f89f9d65e8598db0513acc50d1063a7e3acc56b433eb6862887a46c1a6a2ba31a575235f5e1) (pk 8 16 0x4ec49c61d431fe598c796f0a55fd3f13f43c2ca9f98e2462967990b21e1763ccf735c2745985298e43cdb01aa4e0d74954b0db50c1fc52c939aea781797319b2a65957f4fc286af8a1aa62da9a97d61c144be8beb42ae9d62862cc4947da7e3463060fe7156d4ec61d7d1b3594eb15f1654fcc716d2fa3cc7f879a464bc3dc918929d63ecc3a7e30e9a863848e112c675a9e46cd71230ff50c9d86aceb0b798e91a9e46cdb2f41450a54fcc73cc514256b295f4fc879ce25e50c1022aa8a4d42869795f05b31e9d89d92754c9aa7e1271ae59b267b9a215349c6854b0a71ce49d4f0a998a2a6b6a7e0e729e2faae8938af9cec398a0c53bc73986a185f55d10a1764f96e21149448c9f8b6a9e9789fa6a63863a362464fd0f384326a1897a160564bcef12f1ae5b852819d273acad27e0ad4bc2953f31c46c5b89b15a16e6b8c72d45142dc174a50a51b5930af9651ee9590f13b2a67d84ecb742d3f344e5)))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 135 279 (0x1000000000000000000000000040004500000000000000000000000000000000, 0x10100010101010000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 76 (br 96 (br 152 (pk 8 16 0x5ac859371b65bc31c53cef0a50ef48cd73c406ecb88f35a29eb589d8b39fe4dcbb3ac5ac1d6b59ae938a183ad2718f1b627a5298742c2ecc39feb387793724e082abac62ae0f3635370d69d69383ad2742d7310b5bc3bc5ccff1632a62a6cf96f3569b854c2946db3eb38d5ae685862cb996342c75a4eaf8b78daa162a65ccab8daabe3fd33044b5a13d055c549d6b37c30e3ed230055cd49c2dc9d9f642d6b13727e1372156b04106357d233cc2ae6b8a1a4e5accb0c31f65bc5d85d96f5acdb16b16b1b62dcfb0b5a868584d8c749c2dc71cafa4e15349d0b21454c54d0b314df5941767f92707da7649c3ed3f35c3ac26cb58fb55ca19b606523c6186dd0b59c2a67f83bd5342c7da7e1126ac59d531f62a65957350c2c6a9957286939beb6849d6b12757c5bc55d2707da4e356999bea78d28b585acff6ac858a79f66f86fa4ea183fd6b2ca49c17cb29f60f35acd74fd75) (br 82 (br 182 (pk 7 11 0xca885b8a6f4d88b08938999bede82147b0da32ac2b629a89185d9273ac7d8789e615e16a369ca2c612658ceb16342c58caf96b3cc2ae75a666fa7e17649c3c4db05906a728af96115f2bcdf50c1ae9f8a18aba7e6f90f2661330a43486f9270ef43c4112710f35c43cdb13435c4d4df1de1fe22c28cd74fc55d2721e328b186f93f6346f56b0df0721be26b62368f610f1ec4fc174cebc20d74fdc50c36f4df5bd53) (pk 8 14 0x1e217616e939d61e2798939f625642c164fb39458c2d4fb1632d679893a163566355337c58c2a66acdf2de7f86fa4e1be8783ec938eb2ae6f87f9b6395a519f1ca2d659cdf07758d8d50c43c2de429be2de1e637d3f69416ed5b0a34ad0a6a25e49c6b87596a059394214105273acfb1270ff1e63ec144e54fd6b4ec246778db0aba760fb0d44ecef49c49d133944bc55ca1a4e44cdf4f4276c687f91b23ed685acff21e1de1be5bcff21ed6a8613536c634df4dc3bc8d86b4ef50c43ce50d7b1a61cb989bac65bc59c9babe6fb521275ac9985cd6737c3ac9d8db86f93359d356b591123276b086dce51be2d616a7786bd5f37d270df44d3d13711b49c49db10bb8abac657cb7a6e44c6f4d882ea6e9a9be1de3942be4dd632266f857cdf3fd3361551)) (br 182 (br 32 (pk 7 10 0x778bb1432ae9389996f13555c3fcb5a9e2ce176ab96f1532d659d334fc24ea985d96b50c1fe2696b53c8990a37e59ca18eb22662859c50ccb3fc61913085a7e53c9a95e5a9be0ff214878628ef10b54c27d5711350cdf14f18e43c89ade21e30c9d9432ecdb) (pk 8 14 0x5d92716b04d31c879131135bc3acbb36c06ab587daa61d643d4f35c3fc594b5a4e44c58c5d56b226a78b094329e9a809de111357cb2aa66f8778ff14f14f2d6af9ae1421ae5d9b65e837cff1ae44c4ec35d3f2863d8a18ab9334ec9195e13354c37cb591350c49c978df2d644d4f214e50ef1273ac7282d9530a794254c8516b28654c4d37cb50239532866f83d9ae4ec8984fcbb3ac3ad6531453c9f90f2362469389191b3c44cc6b91b0428fe6390f113314db15715e5942bd351334fc65c9a899ad62ee8990a04e1c71ec2d88f16650cff226629be1de2ca4bc36c7d9be24eb586da26a783196b2269d836c8f10f5ac89a860ca0653ecd719537d3f39469)) (pk 7 15 0xa187fa6643c4dc37d433ac50d2722609b9fe9992721629e4ccf3236af88da760633cc89a462a253c3ed3d0f31fe27a5bcfb4fc8986b8cba9e3fc8789ea266d8a1828b3a286c6828a7a0ff3acc6a7e6fac227e0eb76d231ca1d6614db0eb27e6faca0df645750429e61f6b585acd73c4758b5a4e135194b5854c8f2d6468d684ccff5ac8537dbd01486d92355c8d0db2f430a6f8db07b0f355d231041041969a8db2f4274b55d595)))) (br 120 (pk 8 14 0x1962562a265a4e44c1ae9f826cc350c50c35d3f5844ac5853b1aea0855d3b13b4cc91893b0aa894a1b648c58c9b861a9e48d51092ad624ec283287994336c50c50d2732c5ac4fd0b0a749cdf0b5a6e24693aaeb28a7957505311271ca1d61be93a861ca9d83b9270192467280cb0aa889d9312564bd41294ad07991b0979ce638368c73946911b0eb1ce6386b9230e724e759963e96212b3cc9789b834a664ec3ad4f2261e644ca511314f236a8b0a1f50d43e86349d2265298558465444d85342b28a7889ade226ab87991b1a4146a18898eb55c5dd4f61d6d073a1605daca9b9e6989b60eb0f43dc550eb22610a545271f4978518afa56286778b58a88b739c858ef49d3132cbd) (br 114 (pk 8 13 0xb2800852996b6815557236584064e15745dc6f865aae2ee6943fd8d2dab08999975745ac5b52359543165028802032e294a9e8e2800a860b30052b216002758e10df6342ae28b0a002aea822da246b2850d6d27aaeb6227e24637c8daba1d6a08a18a1832b0aae8919134f43ad4132c1c2b08a08a19d648ccb07f31c594692b45742dc8d9ae16549cc3061b0a349622860566587f90b2266f96a2ba37c37c97a9e25ea0842c8d96a6b846cb51be6184bd3b2260d71546f96a65ada24893865a8643c4f49729e2d4276858ff21e27a938da1c235c8913b0e750c196368a18d26b45aca7aca9395d3ac43c43d971765ac14270aae91858cff0c31433fd330f72d655d3b13b09e986a19673229391f127276b08999430b5a760cb50dad49ceb093a866a41fee2a7a9194a2662461be4cca555c53d6161551) (br 112 (br 66 (pk 7 11 0x2be1969d80c8df54c0f4998df176a187844953c5dd41141000976a1ac22a61b65ad3b286032a78a194f6856506fa8616e48d4f16b18eb2a6226e176a186d8cb4cc37d0f0bb46c14a3b91324e6381b54f0c743c8da460bf54ca185f8a3286858b5a6624a5ac539370b5a16998da95748cc74c551) (pk 8 14 0xdb10b37c5946194f246ba8b3a8257455c0649f8abb0ab2837c0116550d61282032aeb3224e46c284cb18643c30cdf09798e04d37c899863e836c49c504bf42c504c337c25c42cdf0abb32939d6568920cb236638449761374948d90f23432c42d2726e43c8d8939d652827657cb296b49ceb2b5511572563ac42cdf1b112748c37d4f2beba8266759960b132d4309b8ee2a69e94329e6faba10b7c4958598c53ac42cdf21e1d657487a861d643d411272ba9dac21fe16750c29d6b098ace2d6d698532d270b5a862c265aba07a2ac4c4af87784c4cb2ec61aa69381469899630d0b1772be9b80c85580b8cb5dd532be196b5a666f819698a164dc3fcaf87fad657533009d6b32c2dd5748cc70cb0bb48d0f5449d)) (br 98 (pk 7 12 0x15d15d6c437c1be7fa861769d828a1ea889995304b58435c8789b9432662a64cd8537c2fc164ef07f26e352614b9a666f9d6a894a15355c3326f85da46ba83fceb0b9a6e4cc4cd6b37d514c40472ec1ecdf0eab682387faa6ae8ae8df0599ee0f7154d72362ba75823823a9e08ea994337d6d1241241241253b5741254366444c39d3b246a88b6854d6d37c53d750739761eeb783ad372662de4cd6b37d514c4b5) (pk 8 12 0x16614a266599b60fe2ccd72362ee14a6da1e21e5183ccd722628222649d51294c714137a12735d6d18714f35c938ab94f01954d7515728634a49d4f595b104ed575b45b565052a864ed61282cc9d61464dca792b13735c256ab8ff29e29e54d27157664eb4c40fe55cd718e2ae75897a9e32aba814449cc706bbe275b32b08208a524e43c1ae52835c92985295273ad510bb2ea24e19618d32d273ad514c49d1750cb1993ac504a7879912144389aeb681249723618e73844cd70012eceb15400431c75846cb32156116316d5049eb625286ba621e639c7581e64dcf712549cd72361ae06a939d65283fc32d273ad31544b5)))))) (br 96 (br 102 (br 168 (pk 8 13 0xbb48caf8db94334653d6b0a35bc3e65d96b5ec2a62ea263661266f94f061a4eb58ff0cfa4e2d6b795f16155c65d4f48d65061b6a53c2aedaa662a66f849a26c289996b2de2ee1335dcff50c67c57d7b1235bc67d6b53c5c4b5a4e0720ca7581c96b4ccdf6b45dc186c786f9feb381c8b3aae3cd2322613117e9382b863d2730d4f1673fc1862e845a1644c59d3337c42c24e2e8ff30ce501c8e279ad610b4cc16cdf2362e244cf329e11b5cd3b6140723cd371431972ceb5a4e18f5ad4f1314ec7f87582ead60e5175571e69181c84da4e53c3fd3b6156506f87249c48c0e4ff24e2d6a7b9a29e37d856b5b1) (br 176 (pk 5 8 0x3acab98716b53c48cb58758cf3ec61d4f1be9f86fa3e0ff3ec6f9130ef4ec05489a9e29e04e518df4fd6f) (br 184 (pk 7 10 0xc396d075a6e11edeaae2a633a5edad37aa18988c39d626242c4c5330ff2de32acba8644d5713104dc2d262c3b2e0f11bea1adea98386bda861a348c50d3130aabacae68cb8b3a665b47345ed652daa18b285acb2a6ec296d55db1) (pk 8 16 0x74c37cfb1e61f63cd57031ad62863cd5748c1dc7789fa1648c93abe2d60fb49d231272de26ebd85ad870ef1beb7aa6988c396b4ec2ec32e7d86fa4e4ed310ff50c8f8a1a46ab82e89b9d648c1f69892355c05d48d9761c54d6f21ea784dc858b5a76346a791f55c54d7b614346b5848c411fea787584799e7d84585e9373ec569e61e62dc7f812aae6f91f4fc55ca787f8a1b2e53cb9a7e10b11e57d3f6d43acbdb5227e33ea78799cd16b6d5576141ca3ad4305d53c798b3aae91b2a26e26248d872ea2621d69390f11f342bda861de2a675877a463cc87891b0ea784d85ac9d8c7a4698b2e262b381e6d1b9a24618f48c79ad6daa9e13154c3cd4f079ad69db0aabb62b2853d3f14f13f2a6e2aea23650ca783f9beb781c4eb2263bc48c104b9b8a858f89beab848c1be43c79ad6baa9e25e1be93aa60ff3ac43c7990e12329cb5a161d642c5ac5d37d576c56d)))) (br 152 (br 111 (pk 8 14 0x4a8a89562a25b8c35ac08ab5abe0c35ac73d652e25b5533ac0ad11408a4f9362de61a8614f5cc55c7358d50c27c6196754c61cabae2286b68b39731675ac5ad43544eb3fc11458d3727e19e1d6b59712ee5583ad6b2dc19e2e93e10a0454dc9f96f27c55aa67d8bb822aae0722dc70d5f01caca16ea785baaeb581c81cad6a9a6e22111457c6995a072ba96d4fcf31670a15c459d6d09b13d2dc544ff57c54ca88af8b6a7e08a9b9533cd6b4cc08ab396f1cd57c2cea8a6618f50c49aa60b9ad6a881149f08f2ad5349c24cb59672662dd3f42c58c7358531a2c6266a98a1b62b683ed4f10b57d7515f0d59872c6758c59f631650d0b266b5899899ad6c6985544b5) (pk 8 15 0x2c4d710b33d6b09b96a266abae225650d6d0d69ab13f5954f0a12cea9854dcf2ce6b453da35445ac5aca996509b544cf50c19e2095f020ad609691a9e2467daae9381cd3f13f55c53c9b89babe55c9faea2aeb8b4a28654c7f93f1434dc50cc30ab9f66b97629e25468cbba4e1865d8bb9672de57ca79331b148cd307f9f61f69d8b716f4cd573bc1ae538b5a9e06f53c5dcab9f629cd30ef4cc5dc3fd5f1862da9f92e1fe30c5c5ad0fb4fda503bcff0874fcd32ecf304d99e2ae6b893ad624e16e246678c35ac33c14e67a46798228d342d650a711ab69e21a349c594fb1652764ccb680dcc348cef1273fc48c4aca72663ed570ab8b6abe156a88a8986938678c597619e57cab861aa2939fe12730cfb5ace5)) (br 182 (pk 8 13 0x34c7790f12b15730e939d60f353c878a79d6618168ab97625d330d321e05a9984d88d9ae7985d56b08b55cc382095f53c5d4c31767597a069a86b58938f3226a789a88594e43c29c7f9a61530b4d70f115e35c3c47f9a6020ad675a4e43d4f6c41de7f83d8ef3ac89a66428899332de43cb58508b3a6643cb7aa60ff4cc8faae1762ae58ceb0ef29e59c59d6b4cd3f04b16b3fc23d272261d63cc89a9e08f3fcb58978a18f35ad4f04da4e35c4ccff54db1214df16f0c312710a11cd33bc3bc44ca999e35c05ab59430afa9e356a1aea61d273ac26c898ba9675ac5ac5cceb0ef2ce53d332169f8618618b73ac2ad2f07fbce08e93816aceb581c96742c89a862660c32856b02d24c166509673fd5337cb51e103d99e24e4b8859be5a8da83283293348d951a4e5) (pk 8 16 0x2defa835d3f13f3946faca0fb50c938a19d646c30ce51532266faa25d418cb196f1233cc2e67f9be0b7b5a61c48d7b50c5dd3734a24e9eae219748d6503190f1bee1ac206237c3ac788df5853f1650d748d7573424e698ad08f37c6d49997b23eb5831842ad69a89a96b13523e50c34d3355c63553135545710df2e29eb7a18604165d3706f8ff1d62de6ba6e44c6156755c1e67f820a4e44c49ceb16f31a31a5bd7737a1feab8b58d26f8939132ae72a861d644c5dc93abe9e855ceb0ad1ca6145ec23d572dedaad62d63cc59cd303d55d230a79573c45ac59cc29fe6f882b28779270f335c49ceb049ae22dcdf5d595)))) (br 120 (br 86 (pk 7 10 0x18624e2deb08bb9235447d16b24661411e0fe579a60de48c858f330d654c45441cab08c2aa26194a14f7545ac1454f1f46152517b1d6092116758a74fc1fc75a9e1de21648ca755d651772ca26eabae227629c5c533127246a787bad62ae3cc7d13724649d25544cd) (pk 8 16 0x2148d85185199ea182462e89399ea1ae20fab082eee69be584c2aa224e25e678bb2841332341046b90a1b14ec0b53324e215255b41e62084592a0822e24aa4aca8598f32261270b348c79ada678d705accf246618738f734c14667a4e928fa24e1d6b096d0a735c9984586199e9294a58833d370b114a2cd2709314a48cef1271ee29e918139372e6858b289fa163dc5dcef50c3ac50d0b14f49c7bac25b8758d197750ca78918b796730ea9a662669d87789196e9f87594f0eb4fccf15f4dc50c30c6789f54c54c2fc59ad6a88b5a9e0a32945853b3bd270e317729e544b5a662c29d9ee9286b8aba8648c0d43e8b09654953f0f72e25441dd434cc55c30c99aa20f655d654dc284578b296e26eb58ab8d716e2bd2353cf30d30af96e9b822d3735d1b09fad62ee4fca78fa1c69285dd435c453c48d571254fd654bccd)) (br 94 (br 102 (pk 8 12 0x7f57c0ef4bd3f0b79c6a98ca94307fa761c6b5a9e26625ebaaa6d88c385ba864bc8d90f16b55d995b42be8d86194f3cc61d2516f079b62abb0a1de43c61d4f6843323f8929d655c87a7e03203293a62b28988eb2da332b28759771434c4b698555c594b68b39774cd535c44947d96b0b2a7ebd8b59435bc1f64953f694062d29650fb24a1fc3cc928fb3ac3cc21d2f16e3bab696a9f824aaeccac213757c50cf71433bc3bd330bbaa64c40d56110b1571d67f89d9eea189da9e1572ec61ca79d69b8b896b4ccf3075aee1d63fc3fd774cc3fcbb8a99653ad371652d6a78b58b71de93a4a0713ac6b8e346d51) (pk 8 17 0x3ec6c56512554c61d3d26e35ca792f14f43c6a5bd077aee2366b8e354433c19e53cf334c34d2526619e8791b1a40fab58b590f07d34d431271a69d8d8aa61e64bc87a9e3329986790f0a999e53ceb4956d13510f50cc59533524cc928a18b1b6254c9980c90f4956d0a999e9e86b89e9433ac3ad3b236495610af24aa894a1431fc7d90b14f4ac53c5bcef4cc1f6db87dac6ab8aba4e27642c0652b1575b4ba833d6516b55ca9a4e2aecc8d894f494eb4c46a4b88a50cf2a6b6813ccf0b6bc2544d35bc1375bcd70373ac970d32ec7849d8d729e332b08999375443aca52dc1f669a6219e36e544eb14f2de27e5d84c4ff544d34943ac254b883eaa26986796e35d2704fc49049584af94f35c5b4a799e9783acd71c68d96a04b892799250d20e33ac8794a0a19c669835d6b1575c4758bb3cc49c719710d35d5254c49d)) (br 112 (br 168 (pk 8 16 0x26e46c4cc3ec8599e43c8d90a17e2ece506f2be31a1d6daad628685850d271769d877a6647c3bc87867aae918498559a619ea78af887a4692850d2710b39c87ad60b599ea7aae36893853cd326643c43cb75dc30e5edcd0d3634de9c54c46d523214ad0bb13337c2ed1b143067a166f9ca5284282e9660ba5185995a1274ecaf8bba6648c48d1f2dc24675849cb70fb39d610e75ac87842d8f10b23eb59be618b090f0fb2166f9ae4e875898857d733fd33051a66a78998fb1533ac4cc759fe9b815d530a342c3aca7ad6938939a31375ec13eb39772d653c49c9bb162dceb0af2ee7f93350c57c4dc7f8fb54cb5820c7f9d6a1862cb9ad650d0b1b315d5c4b5a666f848c7d1b15ac4cca983ea46b39770d8a62b286f9716155713b14f714b28d9b0ab082e8a515f2dc2cd6b46ccd) (br 204 (pk 8 11 0x5ac33cd584c4d34cc8798d1336544dd575c4754ee8d18b99d6da9571b507d11f494cd4fc1ca03a668df55d855945ec5bc4519f634b287144908a1d55bc67d8d7353f051897b1a31a9fb9a9d8b296b13b2d648ccd4956113b14337c8d844d43276428e50b089380c9a6a1867a36428429ca5883ec491de12712451a4a46c28c615574dc2e25bdcd091892ce8919a139a7756150c55c2d6b09cd61c27c5b8fe9f99a2ee61455c93895a7eb089f9be19a4ccb799d0d08a22de91971585432755d) (pk 8 14 0x11b214618b59ca1537c4df0d72745bc3fd6713357c3fd5316748c4ec9f9335ac5bc758b7af62d699a860b114cb707f2a6286b59be46ccd036b420b77c44bcbf1861d6568d0828a7e47ccd6a432e9fb9a0da1be6680ea5ec2aca2ba1625689d4f40a149d4f2ae19a1a6a186baae91830c8d08d91a7287f86f90f2dc37cbf0452ec8507291a25e4292539a1cac29620321a66f837c1908534c064c306d2ed43095b4630eda98555cad18526225e1fec3a9e25e5ed4309b9274c403297b0aab99ab28cb8594194dc4cda91976148d85dc490b9b1a65d632ca18f595a950c35e24866acaabae21be15e728729621b3346ab9432e2568a513a9e84791b1be09255c4ccdf214234e507590a394b109d89254c4ccdf2865ac8d95700ca7648ca99571be1beb58fe1971242d624a8655d713344f414666a8619a4fca19330cd186a990b37c9d575b1))) (br 114 (br 168 (pk 7 10 0x1441f43ec3fd43266989be04921624e5f9be5083489199e1ce618938f72ec5dcdf039d6550c49d6b0932d64ccdf4c4ad04295a49c38c07261a4e47c17e988175773fd331ad42cdf02ce6195f4cc859bec294a29e3fc2ee6189f127262b28a7b0a584ad0939fe2ae85842d771315ad3337ccd) (pk 8 14 0x1be15e2c25a88f818ac230cad1f41f45a82fca137c2164cc509be46d5d5b427ea189f8d28fab0897ada1461ae8daba6686f86f86f91a2fc49030c4950cab8678619be06231a174cf186a1a62568b114f07591353c125850ad4c55704950ccd0a986234a66889aca04950cb2b52092c28899654f5710468af17e248248188c6a8627e859be0928d96a2c442c8d8df14312353d8733430c6683893f37c8d861a860853346faae52ada24e53c26d4323607d37c124852845889d94f0bba9e6f8594491676a4b6a8666abad88c5830d334c46359519a1be42c8999555c177124df0df55d6d19717733449d8d2dab0848ccd594266ab85a8cd2dab0891aca9d837dcd24e2be37e002af93b7345aac25953d1952da4f446d3b0cb8924eccd57599)) (br 168 (br 176 (pk 5 7 0x16b226226e294f1774ec2ae24675b9ab280e95d0b553c928d98ff1773eca791373585) (br 174 (pk 6 10 0xaf84d96b11b57ca79673ac5c5bd1430e35ac8da4616e48c4ccdf2d646d770eb0eb54c5dd330bb48c65cdf05346d85) (br 178 (pk 7 10 0x2e8bb22629eb58b5a4a34655c8d81f54f3cc65c46d731bb53dcd079a86d48b3875a9e92a463463cc35ddd0a196e16b6c4df0af90a7980e5b32d65ed256d427c62cc31e607267c1be3faaedb855d232d6d18ab9375edcd12536635c49cdf1e6d4a6214f3cc6f91b0919e61ae8d8899be16e37cff7341d67f898a4e53c53d2349585) (br 194 (pk 7 11 0xfb0c31f65bd371774cc5ccb7a9e2764dcb38bba66246a7aae1d61263ecab8bbb56057174af8d349d5319f2ee59cafa6615f4cd0b37c4ed1b06fae233e216bb9674cc5ec99abe04118b3fc62db32dea995f49ca78af94f48d25) (pk 8 13 0x5193129e4ecd19770a30b71c4eb1c61fe3bcc396f1230855dd730758e29b83885193348c75a9e1ee3fc759330350315dcb7a6e16f48d4f6a453c53c5ed3357c53d6b4c4f312718b67c49d871775bc5cd330712be0e2b996f4dc49d4f085071266b587593357d310b52162e299b526f8299432d611e918bb871ad648cc30cf2be498c5899ad602f3bd2312357cb71430ef4ccb58f71c63fc5c4b38c5ad6758998e31333ad2310b1373ad272942ee7f9330eb49c33d5f127266b58bb94f1d6918d29289b8ff2ae1fe7993b075a9e49caba461a635c2eceb0ff37c999575dc16ebb9531430f355d235bc53c9995710b2666f89981baf649d2557c4ec92848cd74c436e7f862ceb49d431771774ec5bd23030da33ad2753d6b1ad24a1beaf80b267a4e4cd6b0bb3fc2b433d2548c49c6f85ab6e4ccbdaeeb38298d744db5))))) (br 204 (pk 8 13 0x48c26e6b8cfa86af8da91b1d67842dc42c42d6b3cc42c759be9f8a19954ec87838ca71952d68598f10b2866faaeb685a96f177674b684ddcd2daabae20720fe5ec1fceb6d4b684ed2355c2ceca81ca4a07d37c92ada9f87544edb155d8559428c29c798df1f63e8c58778f316ebb8249be5a891a4a1be2d6cfaca0317756d16b12362c938c597b0df5ac5ad975dc1f468c1f56b62c898b59a15dda52da07f7556550c49c86c9f9f63562463bd6f0289a3714ea9cd6147756d2d45b5254ed6118f2c261caf96f23e59413e758b5a4ecb8afa2622632e75889b0a5dd370b589228624650cef1ee5b8719232ca5dc4fa4a0b742c42c9f37d3f1432c22867b8ab9953bc0c4719460c30e44f8619469291b4ed5d) (br 216 (pk 8 14 0xe30fb37c79ad624e4cc38d2355c3cc758e30e342c77899a8637c3566ed230abb2e9d8c3a261c637c7991b21e0832dd5736eb5a9e23e42c998979be16b4cd7554d6d03face33e36ad591b21ea783f9b3077a8691aa624643c89837d751fea9b0e16244c20d850ff25ea1af629e1c636ea78cd8c39d6b3a462462464f89d9232dc1ae91849a6e79a62246b68858758f34dc53cdbb1e2a66fb0aabaca24a59cb68c3b5665c6145b54359465c11349cb2a6ec2865c7b16550d6d55d710a7aca246ab88daf6246b3891aee23638d6b18f1435ec48d6713b246bb8bb96e16eab851ad60322ca65d53137286b59be3f842cdf2366b8cb91b2ae32e24e65da950c50d6d5c55d) (pk 8 14 0x174d08df83fa9e0a226ebdb2a2de92b522ea43c75875af607f14c97a7ee682e897b2a25ee686992f5ed850db9e64943bc85a5e05f42c2a697a7646ca7ade2d638a6554301dda15ad4f1c554d755b40c41dc2769fade22616e9faf6e686dd7b0ff29eb78bd8d3adee6b0a2d625eb7ada1435ec5ac6fade0b54fdcd6745bc8993f13f1f438d25695610a327e65c276518a1a665ecb39c63dc1fc929d619e2fc3dce35ac053584ef2dc3ac859651652dea98998288feb59be1d68d86f91b35d5d)))))))))) (br 204 (br 68 (br 152 (br 184 (pk 8 14 0x17b69437c48cd303e95a30ce516a25628a2d50b2463eccd0ad2f5c50698429ca10a668618e70e142cdf7156b16b13a07d57c0fa56ad65b4cd3cc334e68578bd0851ce5dc9184299a2f5cd715570c30afb9a6987348516b274df2ae1cd57c2bee6861a4e1ce08a49cc337d6b0df1ce28ebbaae72863dc30f35ec5dd573341765684dd6b37c3bc42cdf334b567452c5ad271a655c1f41762fd0b07d832002858da568858009864e9be1373cc6f893be21bed48a5842d4756c4dca58d198b49d6b0fb48c51557734cd0e31ee3bc6f96a00134c59d270ef334316a59e61cd0e5572f5750eb0eb2f621648ce10cd16a5ed4756c69448c48d773345b4bd55d25) (pk 7 12 0x1fe132ab8df714e124a132123335256143340a577ccd0bb99aada4ab68a5837c9289f56d471770c352d6b16b1be2d55f03e90a0927981f48501d55cfb1862560fa51cfb2161f6d095a1c65a9621ce16b0e43355f3cc57cad0d30d324e569622d69289906995a265572f4382ad82160c9be3355f16b17e30c1b4d313307542c5ac002afa163687937c4dc1be56a161469199ae283c84784c9be4e8b38ada7e66866a9629691842cdf57dad38575)) (br 168 (br 184 (pk 8 15 0x59485028c5d2ee9190b73448d3d05d1a72eef2885b7ab68a392708562c8f849ccf246b6ad628a1bebb82e8cd0d105d334df5b5571231a92da5e8bb9230152ca2e8b2a6e0ff5dc175235b4cd3cc30d1b0c397b266bb94523608517346d770a190a91b9a0ba9e8ab91356dc51771432eee29bd26a0e17158d2ca4f4ad0a51a20ff2ee9181ca1656c5ec85a6e1f642cad96b49ccd0b581aa46669c21c51a2708859232b628ebb99aae850d8b038642ccd50de55dc2ee59cab99a91aca14ac6849c06af6a46669a95b525) (pk 8 15 0x5156513b2cab082d4df24e1fe5296d5ac2b6b59ae55ce50b52f42ee37c8994a1e637c2ec6f9caa28b59256b4d10ef2ba15d5dca286fb6ab5891aae1fe1d61de575771fe9d8ab97748d61067abe2ce56c56cc35ad1b03199a51c3347f90f5ad250bb95f4ec5dc2b53b55c57d1b08783f99aa3a4ac2824e5b90f585350d8a86d685691b17b18b61cb5a4a18f2b5610b3a4e1422161f65b94710b5acad132a18b5a3655c284a396b1fe43c3ec5cca19fe42ccd4942142ac5ad3b7742ddd51130151fe495dd335615dc2b436a1699a2164ed572c246d85594e1)) (br 184 (br 146 (pk 8 14 0x1772ce61ceb15d2de61ca30bbacabd8b297703942d573345b4ae96a2ee5b4166bd8bbaae127334ab9d643d652f410b37ccd0cd49cd10369d61fe2d67595a294618d105ad271fe75859af6216ab99a16f3fcb592334c879c210f3843acbd99a2d6ae87c4cd59424ee68ff55d3707582d4ab9de2b66f85d2dc1e6bb8bba5e2b648c7596b174cf024a8603a719232164f89197703956cb38ad9675b4a53341fe4292721e15e2864dcb99d62162e6758b69c6ab967334bd0f310b38c42cdf24e688b996706d37c12b2e64296b2b4528429730eb56cdf33c4ccd121e18b56cb29770bb9f6958778df42c5ecab95b38c9186a470de55945ccad92b27c71d0b3accd38547) (br 86 (br 94 (pk 1 1 0x16b) (br 120 (pk 5 9 0x1865aca38fa07224e654c329457ca59652b655ca38d2ad6654cd) (br 102 (pk 8 12 0x16f7946555f15f0eb59d470d79d6a28ba875b62a581d6a2a8624ea38a1aee2d6a5826e75b2e1d6b983ed735dd577342ae678a58b9aaebb8a58deaae28ebbb62ce8f287f8bba5ee296b0ba9c2d8842ceb2eee683ac1d0b32f6979773ca03a795b1075aea1f6bbb9aa286c5a152d61093bca1f652c37d3713762c6749bb1e0b749c1d67daeea3828d8b5adcd0f72ee55cc796b0eb2ee9b83ad0b0eb5dd476555b0eb0395dc5dd4701c80ea8ebbab61fe5dd4b17528e0f34bc9b94b17751c85b9aa289590b1774bc750a2a5e25ea592b584b5) (pk 8 15 0xff2ae51c6543ad612ca1a930d4b0cf55c6f4b2a7a51c7d03e9d638c8986797e05649c3ac938326194a226296d48a58074cf55c6fd777345acf28ab846d5f684bbb8a1273ac49cd31be2d685977735615140012eeabb6209750c5ad4b28e19e4dcb594756dcd0b3b1a15b30d4b1e538a092e6a8ab08b2824a96d4827c5d875a6e56c978a1a1644cdf09383238c9594e1574cc4cc859be46cbf1430ff514146a194537c50d3334c850d28fa5ac5d5c506fa8a216ab94b6c457c37c97a8a52c5ad3718f26a5ac9bab619ea3b9a0eb59431ebba96143005476a46d00c83dad6a19450eb16137c5ad27161514c3274e1)))) (br 186 (pk 8 16 0x7589b85da360bf3acdf21443c2d69390f1b155ca29a60ba3529390f161514c32743eab28758fb0eb37d4715f2cea2859c7d52c362a1aba1a33165ddb1674226af947085b8eab8abaee1d63cc4f96f28e1be51d774dc1be3cd470fb48cb58709270a39bebb9132dc5acbb0a189261ab6e686c4e6a4e44c3ac898fb0352ae6faee0df49c89a9607d2eee287597773545584cd05b86797e4286d09396e6990f0493161f6bb8c5824aee6555b04590a9b8428125cd2babbb3a09262c93842a9651561334b107d17b2ae0dea294b0b31e6a380cb422ae342a58798e30b737d4756ccd34452c1bea3891a960df3dc1eeb395d1432166fa8e1e6a5aee668bb875abe1beb386b8eb73595042a6e2eea591f0d16a4b386692b296b0a8a5a8bb98b075abeca8cb8d690f5945dc50ceb51c3348da96d480e8eb2261a5335272ae24e44d4b584bd) (br 206 (pk 8 15 0x14617e6f93313314b2666f8129466183fc5514a508788a52c448c2d66f8a5a5e2b6b0ada2965296a35214b42c918c35b41ca37ca549cd116f097a4e55d7b07707da5ebd8688df55d771270a33ac7d8b7a165dc1467daae17b28d6b0ef1ee19e7d8e34bc3ac5cd0b2b61d642d7737c1a2ab8bb8ba79a8e12756c49c3fc77a5e3cd230fb06993e30cdf0af186356688b51f679aeea5856d8b0c32169386f8a5a5e3cd774dccd0af95d3ac99830d371fe1ce30d2728c8787397718642c878a394b5acdf17713357c30c344cd17633e296c69be1de99ab643d2f12712763449ceb12f24ebd86c57b5dc878ad92352d6112310b10b3ac2dd5b10b48d2709a96e2966f8ada660bb37c3453350d7755ce1) (br 176 (pk 8 17 0x12721455c9d3843fc9399a39a02a66891b520bd49cff2261622f47141245ed6f734cd12f34577694070b62f29a53345eaca22649c3945289393a70b1a1275acd48595e51872d637d8d6c56d0f2a4e44c1ca2d666a5e57d6d0ff24e1e637d650e1634eb0b102a9e55943ada511371449dcd2ba6688d9c224e6acb798d3445b49796a918898aea4e5b55b52c17aa185e8b55b53502e889a5e59c25e1cb8a52a7a34a27a47dcd31a34a71449dcd1ca02a714e699a1624acb53ac52c1a244d5f0d152c4ac8d85b4b34bc335275ade500c99a10a68b4a0d1ad6286bda5e42c376afa364ac8f82be3e99a19a5aa96e2b4227a17619a7b82dc490350cd50cdf3ec3ecd59e69783352f42c5b465da50fb216e6a4e47c3cd2b5dd45) (pk 8 15 0x1472ccb39770a319e858228334b7266344bba16ab8bb9650cf55cf30ab8d097752ca2965334216a39ca97885885a8e16a2ee668d150c28a5dccd1a2a593337c5dc48d6534202a55d97091a8e1d648d4b7b41272ccbb98d52c1eef2a8e68885867a5e2ca1c63cc3cd0b1d6a38685e552ccd2f45d04d54b28ab699500e57b794728e10852f56505d31665c8dabad485dc49c5dd455cc5cd37085a8acbaae31e65cbbabae686f92f2ca0baaea7a1d668ca595d066ae6ab8a186faae46c5ecd594b17323eabaeea28a589191b5758b32a1a216e574cd133384266728668d31be708eb62c89ab61d64bc28642ace356a58dea8a28a52d1b1bd24646d5d6a411b294e505d3446c4bd4f5c5)))))) (br 154 (pk 6 9 0xad0012642daa187da7649da11433c43ec50d772d62fc2dc56d2730c176146b590a25616e56d271fe5680a9b1274d316b43ce1) (br 178 (pk 8 15 0xea8a583396b514991133c419eb68105b11d5514e52c40026f90f1b134c63c2acada86514cf0d315b30c4fca299e4987586fa86286494d31452fcff07f9d62ce04644cc313f2fcdf0f2a4e1f4928ff34c87ad60011f4d48f6b627280082dd436c4928f29dd0ab6c47756b28a678a297e428928698eb2b612739c978ef52c6c53b30c2761c97e4880a87585592f5dc2b53b0ad5141a656a7e11aa5875977215b100c8da2264293218618669869a1e3e9627085b8189f649c6f861c557945acf2838da5754b109594b0491be9fbaa0df4fda93844bc9d8eea8a0755b54b30a097a96d097514503d4ec16e5ac7f83fcdf1054516b4eddd5dc25e3fd4b614e16c42ee9595b2d61265ad4b01510b774eaa769299a1a6684162698799d60d31dc9392f236b59252444c84bcb1334bd) (br 208 (br 162 (pk 7 16 0x2144fd8b0b5bb62d668d3b1a357c57c35d2f52d7b13f13f1a33bd3b2be1e697866a1643c62c68ccbad656c879bebb837c9901a8a2668af87b89590a24e69ad60f379577345a513f0e54bc52d5f0d113b395270979761c2775275ed8d12f24e1326f8798df5dc2765a97b0f35dc0a2f9828af625ebb893b16b589782492f5ddb11af25e25ecd90b12762c2d5771be174d8bca694cd02652f24e5dc005b1794e55b438abb868a76ea868d2f0d175575) (pk 8 16 0xf69c242c6ad5f0335a5384c6a5e12f3fd9f00abca2b61d66fabe34a5d4c6a5e9385ad2f09596e43de509d256ea866a1637c71c7958b32e5cc5ad0f694ae87086692748c95aeabb839de50f2a46bb95f1270513352f5b449c3441446899abb8b588f9ab62c89897a4ec68716212262ee93aea38aae8d290b0d10c33352721e07f6c5771e557c0a266a5eb6a8631612763468d852ea5b55f0d1b0a24a6fd8d093b1acf893a2603937c6155f0e31ae42d3f066bda1c672a5eb6ad6a580e47889f9273440e4e52942ec49497a4e24ebd8e2ad612534d6f384296928bbb462beb5842cada4a24a49da3236ea839446ce10b53356b79425c93885a96d8b0a2f611b3849906980a99a70a4ad28a193f1274bcbb89392f2ee56d251f52ee4bc635a324aee8a585e8929e29fb62b68fa8d793f16d63c8d85a8cd0d31d67091b5dddd0738eb2743dccd7155d4ec38abb849d2f1c534a9d8688f29ca2d5772953d)) (pk 8 14 0x15b15b30eaf814675b16b587580aaf616e37cd118f0ef48d755dc3345cc858978b748d770eb23e67c37c7590f19ac5ad61d60fab58d10eb37d5f4fc274214e71853fc2169f857d854bc1dc244fb5dc55c77ab6668ab95d3945ac39cc317714a2b666a4a19aae9d625e8da762d61d656cc316b29456c1fec7a761feaf87fad666a962ee2769f8d59fe18d1452f23e21e1975dd3b14b27eb5b6227e3564fd2f13f4ec879a2a284ee110ef1be43c9d11b1452fc850af0f730c43c8d070a36429a22b62b6a58a500cad65d8898a2ad64ecd10e1614e508515739444c7d3c456cbb86f94a5a85291b0f7344bd26448c878eb0eb3fc89866856ccf3ac33cf1097ab63fce5072a5e3fce15dc2dc9795f12f0cd57cff0798ad3342dc56899385774fc3fc3347fa5e5ac89a962261a252a7a1d62366893f1cb10b4fd6b0494bc57c85879a5e43d77514b1))))))) (br 152 (pk 8 13 0xb798e1c5384df1e22969285e8758df3144ece155c5bcab8f10759c218ae8a8e6b43c45bd574ecaf839c9389393337cc516a2f47880a4df0c6892938e117a3c5ad5ad511ad51437c50db10a58920527b86ba4e9287b479744788244db1b124a6b97ab68ad9570f752c275272de1ab36d3300caae03235d672b66f83ad4748c55c4fc0a4ff1cea596f1a11d76b455ca58149d63465d8c328673a4e1a135a328bf37d6b15f1a310a684a5ad617352c48c99aae494c70a29430eb52d6b6b451caf893b5ad49c20195ac064b386bada5bd4709155c39c75abe01939c57c6a54735d272f575) (br 168 (br 194 (pk 7 12 0xf12c255c8d83bd272de2ee5bd572369d89d81489da66ab86fa36af849cf11273443ace10d755d470788522de9d91b24aa085bc2912737c7889d9233841d637ce1585351250df24e46cc507f27672ba22461be8d96111b2f4788e51472ae0df3151b38565) (br 173 (pk 6 13 0x2eeab8d182952737c48c0a52757c8fad628646d5d3da18d125911c524e276ab91b4f42e614893ad62d6052bb98f2ae9d89391b31e43c44cdf0939ca2266f94a688778c71230eb4edf5384629355841d6a19414944ed6d) (br 145 (pk 6 10 0x16749463d4316b0a1b6ab99676341c29dac21e23948da7a02963535062a861e23956d7443ead48798eb019244c516b39565) (pk 8 13 0x1764cc6f8f713b28e938a09fe1fe4ec28a6fa4e1fe28a93a865b56b0db2865b49ea3627a2864ec8fa8a1e22f44ecc55949aac21ae43c4ccf10bd1e23452713338525024a765144cc729c20e56a5271fe07f6a51b16d55c1c29d85e89d98ab29355841e6d4824a961e2a1870a669292e26e4cc35cf11be46c5ac9d96d2c246dab0788f71be6886f98a9388d87b8df3453d093a765b4504c896d5ac644b6aae15f51561394a51410512c2488a595d0aade826a93b9a37ac88b3b52584a512506fc3ab2ada2860911245956152c236d489d49cbd16109394a569e215d5cc1256514b2ce1fea1ad62caab8a096b2be8d8a58248d4a4eb2836ad6928b582496b15d5dd3b26a24eb2ac27082ed412da57430d6515d51c4ec0a4938ff50cb6ad627657c49caeaee3aab2ac216b49d57394eb)))) (br 160 (br 162 (pk 6 11 0x528db07939c1b4f323643c2dcdf11a2764ac8f8af90b3acd086faee728728ad93f37c879c2362584d485f8df0df4bc9f90f38565) (br 82 (pk 7 12 0x658ff0b74ec15b2967287b9a29d8ff1673852f07ba6642c394ff0c51ca9daae2be8d878a4a27644c1f69d83ad3b35c8997a0554ec37d133445ac67c3fd6b34a7581cb0a25e34a9d8758ff4ad773944ecc3859913143226cbaee16637cbbade17a9e8c38fa8df4fd8d6a561) (pk 8 16 0x13b2265680527b90f35c052ab9252c250ceb0d744cbd075b0a5a8959132ba27646d8531443c2c27ba7621e899a21610a41fe5985890b35d2f16550c0529d9a27287d4911771feb793d0c50553ad8d0915740aa59887891314728155f51ca7586285e9ae37d3f5941229d8ff15f46c92b0ad483955b13b1fe05275aae17a9291b0b113b1d650c44cf12f456ca19cab283458523650d5d65435c44cad1131d61d69f89f8eb226b097a16b5743ad613944bc879133447d08db624946c4929f53acad8638df4fc0d452c6fa8646c9288d9253ac28492a7ed48b5895b9a2b6a191b11b6a55d0df21e21e8993b14327618e9586fa3643d7710b21e9f84fc6d13b2264fd653ac5bc3ea36b4a0eeae86390f4fc0b74fd6531a75b52b08328ff16b24a216ab9d61fe55c52d2f39442c2ccb994b18642d2f14b3fcdf0df46c074af967236495a9614e1))) (br 178 (pk 7 13 0x3522967287d1a90eb2ee685d55143623aaa29ca58848cc70913dc5b409265a4e3ec12435c914eca19d66140c76a4d74fc114d49e25e830c9118e051244eb1b637c246a582883c8b735d3f14b27e6fb52628729132861bea283f98b28615aa28b9a767583946f90f5140da568c52dea1aee28a43c9d83690f7755b0b71be43c2ee6298e9f84bc1d00e9d69d86fa7ec2837d7713b31e2dd3f6a4e1) (br 212 (pk 6 10 0x34a7f88d8eb57c2ba6b87590f3841ae688758df3855f4fc4fc35d231433953d06f8e14fc3845aa4644d4b1731a55dc4fc5aade06d2455d12315d3953d4ec4ed450b517737c3854328a47d35) (br 154 (pk 6 9 0x2446d85a9be2da3cc124b7aae0294fd3b2862864ecdb2f44ec589e22ae1c35152727e5ac5acc712f27e1fea19be43ce1) (br 226 (pk 8 12 0x81256b226a593d12b0df286938a5a261ce9d82ecd713a1ae39c851e25e835d3f13d2266383691337cd116a0ba15f49c55d3b56c6941de1c8d72369daee29644d85394a51130df21eb587d8df0df3957712321618e2fceb21e2166fa7e0ad2c4898c2923226b5a962ee56c614615b31776745ad5b3ad3b3840a4a191310b68c052bb9be127236af846c4937c4aca19feb58236b5abe24ec78ff4ec162b58739863946f90f38443c3951b0149ca2366f8bb2ce052bb86fa7eb58428739ca46d3b34545) (pk 8 15 0x12f2d644c344c6a862265dd3d0148dfabe02921489a864fc2353b3442be248148d150c9f89d80a5dd4fcd72f4029244d72d46c40fe48a861aea593b3144ece55b444c9d857d6d22608b49c89a8624e9f80ca7a2da6153b3442442cc850b5b4aa18004939ae9f8c6a7a5e8488852d4a50ef0575dc39d2b0ef42c2dcaf9d61d642cdf21e2461ca3ac6f91357c2cccb8eb18d67c89ad6a583fd8d2baa1835d4b2b62ee0fe56d85177574eb4ece10b32ee1e646d5f0195ac8793b0bb89257c50d2f276428619750d12ee6f90f3845a8329130b5966c69d539545))))))))) (br 152 (pk 8 13 0x1b61ee49ccb17b1d61d66597a0e73dc49cdf3141566f9c224e1e26d86d9472de31a5bca737cc15943c451c6d8e112757c5cc919535bc24e60b5a24ec88708c16355107f13f2ecb78b78d749c49c31c49c49cc735c912f41ee6d8a7a4649cf112724612735ceb08d3c42ecdb30449c639c2b2a4a6744ac266d5ace163244708df68437c9396713a12737cc5093ac65eb5a29e092d0a4624e21632c5b9431e46ac759272f43cc42cdf27e1bec285aa4e1be49dad3055f16f0eb2dea393f09124ea7842d2737c32c16e59d2714724e859be29e49c42cdf314c1062a4e1d66097a24e3ec2854f0c7124e159575) (br 168 (pk 8 17 0x3fd776348356d2ba2f60df49c628bd0c7a4e72aee21e1de72a4628e42a7287d94f36c3acdf3056518f6b428e33e5ed7761c24ebb8688bd99f3949395ec7b8a1275dc3ac49d475cc1e2305475bca08688384791a2b98bbade2ba9183c52326642c93abe17a49c788d154c18e488758db3043dc939a23c470b5a5058512721e24e43d7328235654c4ccf129649d5f246c6852c1f649d7768d8707da466ec31d0b5ec1d6858e71a21e299868a46c2851ceb0d71a29390f32ea988590f5056d0fa9271121ae919851d65e8bb9230cb26e53c939d621e6d98224e3ac065230d7304c510f1273acc29c2b2a4a2ba63ca1811d7b0472f6c7a7652c1f6c7aa64d44ec57c5cd8f49ca786f85b98f49ca783acdb4ed7715f14b53cb7865a4e43d23595611410a9b8a4ed6d14f12754c49cae93357c57d4161415a3145e8f15dc2ec29e3c98a2f5855951b) (br 160 (br 194 (pk 6 13 0xf735c6f83c8a517318ed099b3446c4bd1ca1476c42dd6d5944f42f56d10b3855f13b266b38d88bd9f6a784b92f0999beafa3601a8fb2a66b92229653cd28c717654c859a21653ace10a53c525) (br 178 (pk 7 13 0x22619635c4bcc723643c4bc899e25e82886390f2364898a1f60da8d90f384166979ca12b5dc14cf715f29e256bbac22ee8d836a4a7584adf50f71f642d2f12f2166f85e8c53cc65478a4a9f81fc46cd71e20eb245252f435c7586b90f1d6b098a395a1) (br 174 (pk 5 9 0x6d27e3ac2dc3ad2b21e16e688e512b13f42cf16843c418ad09d6a18628f11c23ad1b) (pk 8 15 0xab29437cb518a30e68853ce51772f462b621be3c475a360df4fc7b4d098a1224fcbd0790a56c4e54bc0b3244879ae32c244eb1b63da71461df50cba96d098a296186598a783c9ae9f89598e42cd10850f7294f149431e43ca998a18e3cc4ec3dcf32f43ccb521e6b8a28f309b1ae146529ee43cd10e716742c879c216731c34431d2b2165b9ca2c628ab98c7ada54c064689e642cdf0c713b3cc6f8799ae788c795f28a5cc37d872da1a731e2e66fa7e2da69d4f0911c22f55f1e2c69d60a193b2c6728f106b9225e83cd2b12b58c3cd2f12f4ec89b562864ec31d132c61e69fb2e2564bc1e6489433dc31cdf0f73c56f69437c4fda511f61c61d6f16f30efa8bd9977756d5dc2dea287389593b27e52cf70859ae2967b90f3141fcbd0629ae5a8629d63944fc16623b1e3562357717a14a729e2b685e8ea8ea9ae9f84ecf734427e629d63aa7283ad0b3c58d68561)))) (br 178 (pk 8 14 0x53c29c9fa8a19636c898a787989f891a9e7589d9ee46cd701aa9e6d92229e0690d4db1967897a1e63dc30c878c739c43cdb06ba4a2a649d4f3ac4fc9d84b9ae48c48cdb1250b763c6ec5b58f53ceb1e418f5b53f1435dcdf3141e64883ac910eb52d2505ea7e7d81e9a51755dcb7a9e0eb48c63d4f296b68214fb514684a29960eb3bc52c48d6f53c879b62166845bd3f06929cbb8a294f046ae69f94b2a6b69be6089f9770c324453c2e61ca8a06ab69827282b54b29e16f53d770c798a31e6385696e14e6fa7e24a53c315e5684e1) (br 154 (pk 6 12 0x54cf30494bc24e2889f94a62835cc532c6d849cb69773dcd114f27e2464fcc738421648c53d77344f10b9b0e31e54ca7aee6f891a3e25e3447082f6ceb6ea189397553c50c9d8bba9e1eea28bd3c5a1) (br 208 (pk 8 15 0x289f653c30ea18fb5bc24e9f9431433c5730f721e296728919e2ce84894303551448d4f5b425e938cea7e1c29e81e660b46a294f22631649c898a5849cc142c8f9435156f18d286b98a787d5a325ec6ada12b68ca7870a8610b49d3f0771be49cc15d55f09fa4a53c3056f1270c14bc85ae61b718f755732f6ce8b78d196f515c51251255ec5158f19721653c5ed8f7156d4ec67c1e257b0e37c1223cc49d7361c25ebda862c610abda7a4ed9d1a314f5eccf9dd5b40ee143385271be9f94f5d577093922236a793d0b527e53cbb84e9773848d86891b394394f14ed5d) (pk 8 13 0xa5a1653c286d78a194b65ceb0eb1fe49c898e10ff21ea18df8cbaeaa7a4632e1d6958304ff3cc3bc75a461a238462cdf42d3f1870e148c61d7b4f41d69583452b3cc858234f11273445d4e148c3cc898d596f48d4f093aea5ec48d6f50c122708a19ca226788af98237caea7abb8af8a587da4ec783cd9b0f33443bc5b9ca3843850b0afaf673a7e16d3c52315d14f31ebd8a795f31ed59d633a29e17639c708e54fda513f67c9e89f879a4a3ec46d4f5bc384728c50e52d55d5dd3b0a5a7e39a5dd8713d1f6bd865cc50693455d07b31e1af11c8f9975eca5ada2861a2304df18b52c3051f5d553))))))))

end Mirror279

open Mirror279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) part1
  · exact close_prescribed hq (not_goal hs ha) part2
  · exact close_prescribed hq (not_goal hs ha) part3

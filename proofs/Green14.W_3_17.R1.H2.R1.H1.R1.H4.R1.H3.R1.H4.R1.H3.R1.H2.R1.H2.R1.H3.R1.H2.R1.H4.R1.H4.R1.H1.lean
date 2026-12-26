import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private theorem part1 : ClosedState 135 279 (0x10000000044004100000000400000000000000000000000, 0x400010411000410010010000000000000000000000000) :=
  br 180 (br 168 (pk 6 12 0x9b9fe1934dd7724e2ee9189b9237741ee999c12461273ac7b9720eb36c57c69cc48d983cdf567d534dcff0ff16758ccfa16216938af96748ccd0db079aa67f834d5339c334c185c8c736d0b6a585) (br 170 (pk 8 16 0x1370eb48c7e52f0712e65bcb38b7a863dc1febaa6e3f25bd2f10b2fe59c38d2f624cd0689974dc918758f71ae1ce6d8b999a5bcff2e41b617e345911bb0d164557077a66b3a161de23ea1a460c226e1de32c8112f266b98e33343dc3352f2ce4486696705723e6d92f13338c449820cb18432ec499a5bcb93fd950335953fc97b3e19317332e6696f3fc7b8345033065bd2f16f1030cd64c4bd9573440c5d4cd6e440c8790b685375dc32e9b8345970cd0ff654e31de9785dceb2ce85a4e15b36cb398316f2e61deb3a6626e1fe5bd8350c938578ff0e749cad9832de6ac5bc6ba6615b6bd370d895b3565bd432e64cd954bc4bcb79671831835bd4348d81) (br 161 (br 190 (pk 6 9 0x654b3a166042e4ca8609955bc39d813fc0b930d2f2ceb182e5832ce19754c182568c318e718ef4bd2716f24e3520ff1a5c15d454c1a6c9abe6d87399913320649db959d31) (pk 8 14 0x12b1c66eccd0cbb226d8b7ace1b61ce7b96757c11438cf71b61b60593acff2dea99e61ce5ac16c1a2e6ab62b6599b62665bd770e30f32b66d96b58c5acb1a4e2de43c38d633fd2f0ef1771de66855d530ef5bd910d11b65dc43cff4bc57cad96f59d230b9aae57c778609fe26e57c778ab9fe6683353704f8b2ab868ade0cd284ff64426e6d8b99de39c31cb79feb38b18ff4bd0b081aee3ac08128ce71ab306758f31b736c55ce308f2d66687b8a9b2a6240e4e704c469624bb84b9cecb8849951a92ee66b42af9fe19e19749d6b15b2ee58cdb0db1ce38cff4bc55caf92f1de39c11e778989ced9897ad60ef5dda105c9b638c214c705c8c638ccd3fd0b0750853fc978ef21e2ee59caf92f21ec98759312ec1c67f838c633bccd48d75)) (br 171 (pk 7 11 0x38d634bc65c1a4ef2be1de1b6afb2a7f83bd9542cbb83ecbb0cb99a2ecdb06159165ceb13e1b67387da5e1d6334326c1b5230693866927099b9e5ccc99d631d9542d370b39460c554c6d9834dc1c936c6fd910331096459554cbba660b19a6cb86d9fa57c1c6698679fa57d9548d31) (br 152 (pk 7 11 0x65c58d5f2de1fe1b63fd5f10b0db24621675b72b3a662d60c65acf30c1b3e33c6b9fe1823345d99f2066d8cf9ce9b8b5860ceb0bf38cff18339d270adace326af8b3ade09757c1a677ace998319930ff32669834cdb2ec28c2ecdb304849034dc0d285a4eca8dc84b840c614dcdb16f1934dc305270c5a4edc9a960c3f460899877a0649db959d7d) (pk 8 14 0x518e71750518aecb9d61d636e4b8699766d87f8eb1ae0cf1a41a473a4e0d26b83e9feca84b92720633e5d4eb2e50b1034bc6143fc758bb206ca88194a306344698eb8ff4bc4aa127981ecf316b42c60cff0ff6cc6246456336649cad87fb06e68939b3724734c3927366dc86db5208f3fc49d5b5d436c67cb5877b767f81a4cf1913767f96b0eb67cf30ff4bc3cd5b654cd1b30e30bb4dc61d2f23ec595b10b59c58c3acb38c3a5e26e57cb392f58ccd0db2e4382669b106b8d33fc91b161d648db3425850b921217659d635f419a778424ef4bc858c58ddb22026c28d71bb34c3bc3ed9736cff0893420b2424424ff36c57c7f96f34c6b9e625e0d3164ff38c42c3bd371e62d664c30a66b0e0613cd973fceb6543fc62cf3087b2259d955dd33)))))) (br 132 (br 163 (br 115 (pk 7 11 0x9bab61861de59a7621e91854c973ec15a518ab97e758248a321e0a33dd3b0c9ab628cf316f08f55c87a4614348c4ecf72ce2fcb69d6688938aba460ee2fceb35c15b28657877946ab8b3830ab63ec56cb33dc1fc5f8ab96717e7f9d62b616675a1e09550c688b303b9fe758194fb06556c64d431a2ab92e6d83ad6715b07db4650d5725c30c79862d6748d6f0fb49cc7) (pk 8 14 0x18f31c2a64b8c733c2a64b9732b65dc29ccf8399ae2e6bba669780ad570b131cbf0cd15726c28cc53fc8784bd5b050d932bead92e04b8b34bd5b2ac4bcfb0fb2666b9ee0a34bc50cff197256998bf0a1abe578b98b9af62b6af9ee18a12e4c84c97e63856cf715e15b684b516f31c1cc2d4335332de4b8f706d826262bd95b2bc2fcc72c4d70a196d2d464c35d234cc2be392256ba8af93a7e8b52f6ad9ee17b56c26e28ac6519a27984082bc895dc2fc4d9660bf1cc5ecaf14631d311820c7304799ae2766784c826cb308133c9894617b2ae5f8ab2bc28c4199a28655c5785cd3b1313ed33304879b67781dcf717e2c655cef0dd9a21a26b865cc518b3f4a1aea1ad33c7d4695ad314a1b262f60c20f65f8c73f45b4c307b326bbac636eab8ba96332635d5348c5cc6b867833c853153728626e30d5b09b99ea99e617e0aeb185faee30ca985f89b25c5d4b1822aee12e6184baa6678c73fceb)) (br 161 (pk 8 15 0x16f55caf8ab96f59c55d910ef0b35bc40d5f6b45bcc19672bed28818ab852abe7b87d9de6d87b95703b91e22432c4b8b315f1335ccc10aba764499a26655cdb3bc2f66986997b28c878db04d98e43d5f0db2da64cbbaae73836c684b58975d45d425ccb9b6c9aa6759fe1b656c3446d87fa621faadabe1874dc3acff1035bd533cc58cad85b5772c619325c294fd182326a9b2e030d932ea1fc2bcbba6628c973dc2bcfb56cdb0db3bc54c6d8518dd98e43c31d8f14a18632e5184e8af176bd8c736d5b39d2f0c704d98e13665d755bc878879872de21e0d6b7aeaa98b7ace32213632c32d6f5d5570d318e57cf30639ce326ab9b62ce32eab91f3ad23) (br 171 (pk 8 17 0x5c8614d716e978699fe47c1a6166668c284ba6234cdb4cc0266d82ccdb64d2f3bc5fc36ccf06da667f9d613236c65dab2de49ce715307534c64c959fa3fc2cc26cfd1461794bd2715b2ce49cd339c39c33cd33dc16e738fd0db64ceb0ff0cf334224d31313265e45e57736c34ce73bc25ca98f70db39c3dc1b6919ce69873abe16214e2cd2f0b39f632c2bc978b32be6d8d339c34cf73f417e4b87f8e7039224d30db1ee7e9d605b2c6978f706583a102e099a17e6984b8cd08f15f26cb1899b2620cc116635613313c758d365cc1aa65dcdb0c19b6739de0cd32c6982fc5896654c67ca3306146699ce93b0a07a3322cc659fa5ec33d272be2ce6984b84b9ce18a7f8f73ac19325d2f0bf39cef0fd04ca5e2c4758ff0fb2b67392e15e08d25cc13bc12e77b62326cc9b6bea762f612a7d82cccd1a69d8f7067aa6758778d10850ad49c778f734caf83fd8354ce70334971ae39cfb4bd37) (br 169 (pk 8 16 0x64c26c5bb0a56c5ed033ed2f0d33fc87833e5a818ace2ceb1844b269d86699f19334d3713b1a6bd8a30bb05db0ac382946fc972ec51b2e0b3112c2a6e10e1f6669ae17623c2cd7f14669a6612e20c5ec4ccb34ec2665d9f60c13ec4ccbb0b35ecd719624e1fab199e97864d870af92e2eec997b4ec2ce18704cb18279f6c2a669790f36cef0bb1a616e5dc6d82ec4492e2625b8d30c29026da6677812a6d9623442c53135c1024b8d10c38c39f617653b0a6d8b31632de6795b07f93a58cd74bc4c4bb9932c65d457cd116333c1364b9ae2ea64cad85199e69a6e798778d317d1de32d270bb1f65fcb3b0e1621fa34d7f05da5ead8dd95b59d6f0bf966bd8af87d9032ceb78c38b3ade919274c449c254d30259a6518448cf2b6ba8baaf69b9ce0628db08559d3b0d34ccff13b3bc28c5d4d31ce1a25d4f34dceb) (pk 7 13 0xc797709b16a08a65abe314f70c08cb26e186b79ee6982ccfb18509d0cbae62ac9b09d34462a5e0cb25d5f13318a57d773dcdb065b5e5bc326518b34bc28d830a30a361432da567c40c614b557c1dc1dcbb1462deb385896614659c589967e8b587e82e45aade379ee072c18a316b59c5bd2334c13ac095f36ce70b39ce4dceb))))) (br 92 (br 102 (pk 8 17 0x116ab8858cf48c54c28d371ae9d831ccf51c1a6599fe0a607b274b728610229c2bccf26d2f16b09735c6384b8ab2dc35c5b93e2662665b96b24e1025ad531335441ec15c630ba9631775447b4cc09e3d9060465b8ba88313651a8e5f84b8939575ac25c81137102286b590a0bf15c4d9432dccf0698a133c9d9b61265e402d511554ccb182153755c20c58c5192e10a20c890ab16eb9a8600b14e32ca18db3064ccbcaaa13e28685aae9d829d0b0772cc20cbf25601520c55869256a182b85f93e15603a418bf42ca312b09d27ccb51c1123b89d8c9a665f9730a3b26c285f8214314cc95b720c6d48209ab1b61f6a39332866a461031a1612e6984294632c224215852ae5d4b77243ea0c8892da0c6c2aa2a99fe17e2a62165b99e18f31c0feb6831e538f610abf8a342c4ccb7133544bf19ea385f93b12b50cff48ceb0850ab36c2ccd71a619e19651ca19573ac1fc2dceb36d3b15b1f650c678d74bcf7) (br 109 (br 48 (pk 7 13 0x5f8bb82bd7751ca1867aa61432bce748c50c50cad9572bc284cf0b390a386a997e85842c85085ac6a189b865ce750d5710b05939cbb9815443264284ac5fb26e4851aa2a99fe24642c2fc9887da769b8758b599354cff055ceb3fc2cd3b13b48c55d3139cd30a195f39c3ac5f8afa769b92f40c50c286bb873aae9d8bb8bb9423ec1d642826c850e65787f0c9936519cea3850ca30e755d2f3dc51d0f) (br 66 (pk 8 17 0xa9a4602616e26ca1a467384181e95e33c4ccbf42c4eca995716316d59c0fd530e755d433fc4cc1fea19ce63897a062ae1ce7f9a643c39c34d571434bc11c55a8e7b834d5310358c51cad8a3ac6e48f28bd875a7627681b120f71733ad3b1332e642cff7255507f1fe32631c819ce1d67b86f21e2ce4dc8190f18e5faea02e97e5287b8c4a7607b3ad477256d0350b33dda50c439ac48c98a3ac656dc9081b522c662c58d5b725750f2bea00cb3e7f875a76e4aaa16351c1ce0ca761d67fb4a0d355ca38e49eec289226e0aead8b395b39cab8678ab13739d470a19ce1362bc5b4bf19e1ce63a8e9182bd432ae13611a578b697e17e63a8e8587b9034bc5d44ec9993719750d550e717eab89d8a51572cc559ee08350cc70192ae699fecc88190f073a8e7baa218e25e0ab2953b3dc2764dd550e714342d5b3ad81) (pk 5 8 0x10f11f3ac4bc9d9ee09e31c1fe599ee26e75b020bf3ac9192f0e71062fc57d230bf3ad3b0eb4c503))) (br 123 (pk 7 12 0x33d5b0429660224ea863ec0af2754303acc52bc6796631d2b0a1b2a5453703f8579d65dc6dc5799eaa84f834ddf33c3f45b8d8af2376ccb3e1993f56f56c34c658699fa5ed5f0cb09f15e7585294605269aae9d89d831c6183ad4732d431434ac1d6a1a767383099e0209332ae75a76698c2829aee1a69d9ae7f86184389d1992ccaa861ada3fd4304e98628cab97b4ec555030c335d2f) (br 117 (br 186 (pk 7 14 0x2d656c3fd33051a6eab8b58c50ff106678d150c12b63c59a4e43c1246b8c71864e859d1f28c1969397e00c4e71632fc8532c67818899146629fe15e0e6638d71a22ee17764d671275ac59d632fd0b51c2ee4e82fd0b18ab382fdc958c3fc62d4755412a428a3ace6054348c42c8184a8bf49c1cea3842a46133214ff0e71fe93b92a98678a997e0d2062409ce1c92aa19ea996351c6655748cfd) (pk 8 14 0x1370d34ec4ad53153286544998b195151d230e71930614dccf13e85830851d431474ac853fc54c85a4e19e6b91f12b09d9ceab8c08a9860543554853fc2bc39ccf0853fd4708517f16e6980bd2b33d2712347d8317709742c5dc36ebba1647d930fd0fd5dc618ff1671732cec996b42d6306318639c64d231931868583ed4710b49c7fa7616b42ca3a6e14742d335541ae31cc1aee2ee7f831d232763069393739d5707393a1fea392318719351d0b0d11feb1834cff28e2dd370a386212e4dd5710b1feb1bf236e49c9db6219f51c688d306bb3e9184b9fe99aa62663fc7382189b42c19628e5ba4618e2dc659ce18e2dd0b274216999faa897e17e4dcab96704f8bf49d4717f15e27c49c9b89b96751cbf42c54c4f8c321632c196a382fc993162bd6739d230a98c560c10d6706f0fe0ae4d84edcd28669854cd33146112e13754ca18ab98a10639cd58b3a866590a7f859d4747ca3)) (pk 8 15 0x2c4ba86ba5e1432a6ba8124c34bc162a38a50c34bc5f93a938a1859d3b3ec9789897b48c204b31812a2958bf1ae578a195315b2a69d85fa4e518a189d1232bc3145789193a5885289895e5f8275530cf50d2f0aaa7601d1855315b50ca8946818518258b38a35ac28cb74ec4dca1826d3b614ff1832ae59c60d6d0abb3e2b65bc2f24baaeb3a7691851851a860c2a98cc8612ea49d574c4d3028d5b05192a61a8e48c56c919034bc6142de4e95148cff0852be062a3842aae9898e0c751d0f))))) (br 188 (br 168 (pk 7 13 0xe31323ea3ba4c87f8a39d6e4830a461d61d66d83fcdb1a4c11471fa1c936cc161411f3ac938bb8eb21e34cff1a436cc1246d6b521321324cc3acb51827f8b58608e33fd2706d9829184c875a461fe93aaa0eb0c99fe9593309949d470d493291b0a52817ee48e4a8e246d4848d470badc84cdc903549c5dcf76949907f90b3ac6b8e307f9326d982b680d5471335546e5a52da0b257d851475dc266fa9e62d606a28eb5ada5542058542ccd) (br 76 (pk 8 16 0x10f24e3ac12a759fa10b3ac1a5856a41eeab9555b42943f43f5950fa8fad2aae0fd6555b2c21d1065550bf1ee0326dc725a524e2eeb3a8e0197d42664bba2aa8a3ab6b6b3201942c7b90f30a3f41d69db2a1274ed5b0ef24e3f48784a8353ac55c42ceb1fa43da951c3acc48758ab9faa394a15b064a386a57d32a52b320fd0a53ad953326955510b0ef2ee7b95b0a521e1d631252b92a3843dc95556d18403264cb781741935aad80c89dadaabb32988aa90309b10b35caa9fa24e26643cdb07fa7642d5709da4636c4ed732c2aa9de1b62ee9189da16146216b385b4850cf20c879b6a386dab601dd3b36d9509b5b5553acc1) (pk 8 16 0x6db2a40c9190f10a25e42c064f31fe195125853347e9310c20290ff2b49193138c216668db1a6778518db10b334eb19f13155c55cdb1d6ad87d8c88ad85cd2755d2f0ab14666a1615f2ac4cd573fc91820ccd3bc4c425cd70fb1de669b643c59c06a1285290b214db01a9fe1568599a75a8e13155c25e42d573bc56c10a85aae75a6e12f35c4bd3b24e097a4eb68a53fc32677836cef4bc30e5ddad09d8cad29fe66891899881a763fcdb13b334eb554c1))) (br 76 (br 96 (pk 7 13 0x1430a198e4a89190b28c51c93a5e1fe48c51d2f35c1cc27639aae50c35c971432eca883fc4e9f66390321e6d8819a20a51f41f451c8fa46658859a210b50c28d5326e51c48d511ae4a885885aae584a9aea10b50c55d3b0a9a169b82180a9362143bc8351c7f90f36ceb) (br 168 (pk 8 13 0x48ce718a35c254db13a40c10a4a9ee1030d43acfd61410a7f8d71f640c878a184ad473cc36c629fe758fd6b451c2eea39d610354d6324e1431473ada921e0cb352758639ce2ce6b96a19e36c7390a7f84cc81aa62564cc36d631d6a3873a4e1473ac0133fceb2c6959036a416a75a46c288792712766491aaa52849cef1f423e4b9271ce24ec181754710b274392a39fa3926390f36c174739ee2163fc082b3a861ce6dc725a551c879270e71275dcf76656d) (br 48 (pk 8 13 0x1fe1e60fe4cd470c9a767e90f1670b394a1fe4ad630a394ac9aa67586b8fd21e1fe51c59d9323e75aaaca857d9325e49c87875aaa51d6d08199e18729464d270c52da42c254858db3bd573ac2547b8eb0ef12e6d86da467e8b68859270ef216ab842c6958c52828d5315336c36d0b5b4eb0859ae19e9384d9d67e90f51c57c8190f1931ae1de6d86dac61b642c8faae75a6ed48fa81aab65544487b86b8629d628e4bd2756c1ceca85f49b48c9792755cb089d8939ce40c91865a5eaa94a0ff4ccad85dcbf2cea38b3a8616b1232954736c4cc36d5b15b50c59cad8d2ad6a39ee43d6d08506d9d649d5b02ea465b5574c599) (br 36 (pk 7 15 0x1d67e844863aaa51c58c7e9476156d0c50b690aab87384297e0e6778e18209a239d6d51c21642885aae9b87fa4e08555cf707f1d68190f0959232c6b693731c55c2354724e43c638ab9ee5a87b9230eb12318536d3b55cfd6a40d449cfd0e71f413359d5509714659d472b62cea185f8a30cb4cc59d4331c286b3a4e0a233c48cad9ce9782e8513427e865a1e1ce50c1cd5709751cf75b599) (br 90 (pk 6 8 0xb79931d156cb08d4afa1ae3fc33c5f9d6aa80045f9d60021967598e0ef55c6a54309751ccf0190c356caa814a8e6bada0e756cab87e873afa4a8214652fd31) (br 78 (pk 7 11 0x646ba4611f06449d7356c44848cc31fe06a32c6881a8a3a4e5f9d6224344938428599b67f82cd5505d56c3f47b92751cd70830e73dc0d4db10b28e1ceab97e75832b68009730c70e73f475800a46ab8a19271faad839d3b0014bc2ae0c897a4ea3839c0124632a1ae7da5e25e93ab6b683dd27584004938738ef24e81832ca30831ce6d8938e72fceb554a50ab9ae2da31c5d90336d31) (pk 8 16 0x150646880c8e71de05a61ada0de5b45f8739473bd2710b2b62eaaba620e748c6b8005a93ac8186b5a91de35281a7625e51d271f9147276ad96100125e26639a8192f3a2c487f800a5e93aaa528aa9670bf0858026d8f31fe99899ab6246155004ad8e736c5dd9110b59d470738022aec8868acea18a38ef14739c0baa397e1b639c77a5e027004d73f4246fd828c012cea186da661ce978d731c002978a1ace938778b9ab62b6a18598970f32fc55cb38009271fe658bf15b2cce751cf75b45d45d55b12355c2fd6d4c485))))))) (br 196 (br 168 (pk 7 13 0x51cfb2860a561533062d3330a669d60cd50c215330f71473358538c034a18a98b399e9b85d8bf49c16e5fa8e16651c3ac7b14318b3ac9996e266d297f19f075a8ebb9636143ac3ad4333cef0eb18e18ea19c68589b8b18c7286106a38a3b4abb8bb99f18e51c25cbba66c2831c67a6e26c599d613333425cd3085a6e08326666a8e7597e19a18b334eb3dcf300c89d3ac8789394a604e7) (br 169 (pk 8 16 0x1f63265bcd31762062ed0b081b3e718cf85ba6e79893a8e1262dc2dcf30313fc0a564cff206718c29a69984984b8b717ea3815c9997e0bf4dcb396d334bf8b73fc4ac4cc7f8cf51c1fe5f82099e9b9e675851ceb1633cd750c99fe14a1e69990338c1fccf4bc2d45d4d31d6738528e307f8626981258516749c98898b0e5d4cd0bab0a062718189a69982085b85b9fe28e3fcf33344cd670ff58c0c479aea75bf217e5d4715031431672867f867cba96342d4702091e2f6a18b71671c685a4e04949c49d872ea276b197b4bccd02cd4316758cbaa4e698b6859b0a17e10a7f8f33ac1fe669c62ce69a66d890f) (pk 8 16 0x3fc3fd0b2ce5d40fe71a5e1ab6043dd6d1815d45dc3fd3131c18469a6643d5f06996a302738f70e764c1fc7387b9a61ce9381fd933fc61d8350c39d372f631c4ed771731275fcbb9ab0f760c2bcc1ace35a60c85a8619f5dcb58b5aea9b9d647c19a7f8bf869a1675a66aa87585a8ca96d2ce2ceba83cc4958ceb33c1f43ac38d2729412ec3893ac6b6873867b329898e43c2bcbd899a761e67d898a16216b38294185314cc7b85fd0b31cbdabe0a53dc33c85a4e19349d630ff262bd88598e1e664c98a6671864d372662da50c5ecf33fc35ac3825af664c2fd7542c64c7face1fe0c65ad0b58ceb33547))) (br 102 (pk 8 14 0x12716e14e50c9f09b8ba1365b99e0b3186a385baa25f81269da4e0f60c65fa8e7182762593755c1d6d696d5445b4b3825aaea39de0d2aa2555370cf9554dc77a762b62fc7d8ef0d116e31c77a6e1372fe5d4a897e31c778418972bd0b51cf30eb2ae55455d430a89d61debb85cca19d638c9f05989615e778419c685a8e0a73aca1824a8e0c2ab8b382ea861c6ab83adad2dd0b4ecff0bf93b5545bc0c277aee1d6b3aa256c2da59cc71e618e718778b716731c554a88b727c2142fcb742c2945f8c730ceb51c3fc3ac7fa165dd5748c3dc56c1865aa8624ea383ed27276ab9c60cb96d4ed573bd2f) (pk 8 13 0x91ab6554528878295274ec10452a6e32a5b46390f51c42c3aca510f2462ee99adaa889189b8c739d572fc30c91820a160822ae9d89da4618ea39de0eb4ec104b6a1669891842ceb0ad34d3b16d51c879ce23e03285851cbf39cd159c1d67387398610a5b450cb696a6796102d19f39c67816b2a1a20726794a1ceb6ab604133cb693355c274638598c312738c14a759e66883cca524e18608273ada67a8e7b842d5528e18e1f455d0b49d750c304eab62b628e20d2731ce303bcf72ae9d87b8c749c8799e0f35b42d48194a30c55c1ee3f9ce9390f3452f16f19e06792a2ea639ce3cc71ab62ce19f2fd6d07397748d7555d31)))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 135 279 (0x10000000040004100000000400000000000000000000000, 0x400010415000410010010000000000000000000000000) :=
  br 98 (br 186 (br 152 (pk 7 13 0x3ac8119320649d4312755c51cfd0293022665ac7e8c2a48e68299de39c39c6110b09539c1dcef3f4b90e717e4c8638859d60ad16e2de55c9904da86618a1ad69181acbf9328593739c1cec390b3bc4cc28c5a5332d6a18a196e7f9b21571ad186a39d617212e1d66c8c72642146c8992b450cb70519322c4cb3fc19e428c712328c5d8638698ca14764c1a48b214b13cd09) (br 192 (pk 6 9 0x99a5e06dab697a963326c428c7e8ec9d6d4a8625616e255372863bc4cc3cd4b2867f836d4b28697a1210b30c6b8679fe1fe42ceb1ba42549) (br 92 (pk 8 15 0x759272124cc3fd370919ce1fe7b839c853ac184fb0751f678885a660c33bc3ece70959d67fa966584c831c5b30665cc596b48c5dc4ca1610a352d896904c9ce34c878c21d625c5b9b27f8309690ff36478ac60c36a41d6b59fe1363ec3ad9748d270d316b3ac4b8d906c9d636d23425430679d61a914ca19de1f66c8d4893a9609b16c3ac810612643dc26c6192a4e96351ce70d91ae3ac9983b95b52c33c75a86859fa0ef4241ee3b9ae0ee2d256c970a193a58cfd09d40c878af18e738b19370c339cf10539096a436c48cff0754249b3652f) (br 132 (br 104 (pk 5 8 0xcf0d305ba6e50c28c3dc5b9e20a31ec5897ea38458bb2b650d2f214f3) (pk 8 17 0x16e16e406a38953cc3752f05987e92e05e52cad83192e7d8bf4bc2467d865d2f25c5fa8e28e33c50c973fc87814cb310f2ec16658d2f25c0d49b863a8e679de13e0921e69198e1fe48cbb35c50ca9865c350f36854717729650ca39530bb30d233ac4bc91833a8e1864580881b8b24b8a38a596b54c51ca30b725c32c0be519ee43c81a5e03f3fd2321412e7b8326b18a3a96978a5aa61966180e92e7f90f0a19fe918c26e9320759fea18a982b48548c48cdb32c33cf10d30a38ca106458a32642b64ad5329250c19ed0a8e48c4dc8b214214578c706922c953cc3ac144f33f409726c52d850f3214db0af18e6ba5e5885f85f8695a42a618ea390f3f52312f0352a648c610d22ec479fe1fa0c71ba1067589750cff0971372fc26cad8a203b30c7b90f0598c27d9ba9793225e2642fc1fc438831a450c753ac50ca3852c693ad232b4d9)) (pk 7 13 0x799271d61fa1fa309020811841fe408204730eb49c81986b486e8eb3ec2cc918dd0c31f6759e2348638c38fb3ac35cfd0851faa487648514735c618eca4e52c3ad856c421648ca38ef49c25ca392335c7f8dd18449ca5830ceb51d9926451c978a1a3e0aa48c5b9ae1ce43c7d8a30992b45b851d4321647c693ac52c15728cfb14b3ac47a867f9b236228642ceb14310f51d990eb1a451c5687992f2156912f1ae2162b4eb364d1))))) (br 194 (br 108 (pk 8 13 0x2760e617e758999fe3c4938d20d71549d84c9feb6839c351fe5c87f86d9232650909193298849c992762c626e9d8519fe246938d20eb48c9384c9fe9887d84c9d61d691a125682fc6d96e28c4ed531e215a59d2702aa66b68264ff0ff2a691a1252d610b328e0e748d3b10f14b49c296738439de36d3b1ae34842c5507b6456d063a4e35c778439ce3dc2767b9025c84c88590e085b224c97e0c34ac39d0b36c5e42653327677a621f61327b923424fd) (br 132 (pk 8 14 0x21e1324b8bb07b07b1324b8ab21e4e96326e16627400c8b14640c1664b8479320f601b6a4991724e9ee2e64cc25cb1ab62e4ef52c1fa7783ecc30b73445c87e9620cf3ed5717e2e62c22655b0612ae2b65194b3ec0bc4e8a304cab67b9fa978db83ddb725c75820d2f2ec04cb93bcdb4ec55c36c6ba5e49c8794b05890a49d3b48c36c7b89b9ba3ac25c4cc9b89b96b214dd18e17e7b820c5f8974ec375373ad5704ea5e35c2ae214a33745dcab9d6a583dc28cdb55c2654b06b9569797209936c20c42852c8532ceb2c4ff0cf067859294266329230594ec9b93a1734bc4bd5315b4ec4ec978bf16e9b90a6886b8eb18e15b4bc1cd5728c22c3bca318e2ecfb067a761ae3ac51a965f9321fe28c638638a326424622d4b0151b609f34cff54c3ac5786253734c624bf4ec852c4f3) (br 180 (pk 6 10 0x1a2ab92f12f49c49cfd0388b22c6544fd2943cc58cfd0939a297b520694cd810c499606a2152f0b1a5e7e972102099902c492755c28e409fa10a55c28cfd2e531) (br 92 (pk 7 14 0x428428589fe39ceb0991fe7b8d30fcaf26056b0214310eb185470249a61ce75a76276a8b1231278831cdb0eb39c39cf70cb5ac7896e0c235c6783f9ce1b68183bc8531c4dc739e29784c43ad4733c28c34d4b3bc6b82d8b321631c274c3123216bc8b3ad61027d80d9832b61f685835aa614b25c5ad814eca890e0a58d24ec4c90a589ce1533ec6196b0c351cf7030d4b1f630227457a76738738209f642cd74bcfd) (pk 8 13 0x1312b55713b5841a69db1218e978fd0e70d142c7f92f0853f4610409e63f55110b2463fc6384bcc73f428cab82a868aae7589798e10b35c42ceb02aaae9d9fad48638799d6d88428c70919a275842c9192f52cfd0ab9d62a67e8c736251d895b44ec979b10de94a3dd5728e1334bc2b47baae2e6d8b12266276979475b4276c190b28e0db4ec7f9ee0a35cc81a5ed483494706925e12b4ed5736251d89085ace24e4ed570208aa2eea3b62d4842cd710b55ca389784ecdb55cd89476256d3f46102153b6a40d2de84e8309eed4aae3924ec39c429e66a5891470e49d69189594b1463dc1f67b92b6253b3f42fc1d634b5221414a799330c494a9d9fad6aa24c499))))) (br 210 (br 92 (pk 8 12 0xa1a665ac1961aa121ce1ce1cea898e1ce7b832c850855443ac615ac3522480a8104e76a4322739ee30a862960eb36c36d2350d09264104215570264956a54304b8a1a463082ca1252b621ce28e3ad3b21616e3fc1ee95a76ab83ecf70fb0611a6848479b2214ff09539c59cc198142c36400358cff4259150d8909592a1867b8b10510b5ab64d821d6715b3dd2b4ec55c3bc7384257959d470c3306424c8a8612a2767390e28651ca30145733ac144e72c42944d92b0a39ce31ceb0493bd4b48c55c2c6738d950c1d66ba8e1365cd4b42cfd) (br 108 (br 132 (pk 7 11 0x1de2c25b84c8b33f41ec25458c7325c13a2655b0ab2ccf70351492c25983d8cb8d125d5b3ec87a5e1433ec2d62865da5e3ac9912f2b450c978ad96318ea390f3f52316109b03d3ec9d9ba29691831d2312ea181a86eb122463481856b01e9ba978bb2644792a1234bc9d1492dc25c264eb2b4ff) (pk 8 13 0x26d571233fc51d272a27143fc759c92b41ba59c8f9730eb4ad57075899aee31c264dd23ec8a860b34ed5162436c758dd24616e5e55b0619ba3ac3ec759fe6e493a86b082a96718958c1feb0a960fb265490e70993753b09d9661329389d877877a764ca4617f1543dd5f1de24642ca33ac18c4c88f3fd430624694ec6b853a4e3fc04a3482a932624a39515e435cd12dc49c2cc691c91f62fc1ce9d84da8e42c693ac286759fe56b5212a35c56d2707b15a5fcb99671235853b15b50c2ae59d4329606ab18518ef4eda93f46447f84ec2d50c296ad83f9ba1bad8a5e16e0b72653b0612966e4bb8739ba9782a8978b7204349feb082cc3fcdd4bc5842c273a5e9d8e20810b4265913f56d)) (br 132 (br 104 (pk 6 11 0x2c27b87d9fa0b749c87a461ee7983ec246538d73cc09b051274fd2c24b9ee1ee52a5ea5856a6e03db5a362bb8234a32c4f30354bc1463dc5b9e65681ecbb9d6162798ad12f0bf3cc9d3f547) (pk 8 18 0x4b8529de2fc13aa58a1abe286b19670fb16d52d770bb96325c2ee4e852a767bab69784195b07d9ee598bf12f12f3f49751c56cc70950c750ca586c52f0953f54748c20c638bb0a32cc28c58d2f25cff0af9ee0f33f4bf1de10612ea19fe0c348ccb3ac3ac214624a318e2467e836ca312e97a8e1d61f697923524cf09b17e2066784aab618e2ee58c9719e978ff0f312f51d2335c1962c616ebba861d64b8a39467f8428a394691840c7f0c98a1ac64dc9d9673fc5f8cf1493dc51c32d4b13b2b67b903214a34bc2867f84da5e639ba18951c2c2528851ba978b0a467886c5472964cc48d5b0d0a8e9b93b0f332c1b651a8612e35c78a5e10a25c0f4a198e18e6b86b89b09b93b214bf196136a19d64c8639bd0514bc36c5aceb50d890919a60a19fe1fe9190a1a134c693acad03dc853ac18e4a8a384ba5e4283492f2fcdb3f4b1)) (br 164 (pk 7 13 0x4c8738459fa30891aa205249cf105528e47c2c275a460fb42c1962a8f148d270b310b33d2f0492a27fb5202a1fe36285855d0b3cc1252f04c8c218e97ac2e48f107585a4cc979fa1d610a78962b68a180e235b6262456a8e14b146658f312a6b52321e392132a893a0cf14349d2f3f439c9181ca5e7894a35a0d25882855f3fc1b6294cf4bd81) (br 76 (br 126 (pk 6 9 0x24e2f2b686b9732ce16722d574ecc48bc830b52179276e4ada24828e9784aa86d49896c424ec98008ef55c1241249b16749d4304151c39cd48bf29599) (pk 8 15 0x322f68bf039de54ec39d275840d4a3840c652947fb521de2fc63820a4e1ce7b865bdab68b082a83ad435856d21428c154a1b52392b68276e4ada1e6d493aa88b08738154f352ca39510428aa65c214d150da90f31c91e65f8858d128c28d43020b3258ada2f2055214938799ae4bda90589d61626b86ba5eb698e0a250c97a06248f282b4975dc938939235843325295f21651d89034b920cb4ed615e448cb98a5a56116858518918ff216a5ac2216392958ff3cc3bc79830c973fc8599716729642c30cff2be73852ce749d436a42ae91852cd728e798585915ac5446f5992d6a1ada028ca55843fc799576642a252b129d81a425c51b329da862f2795471571733cc22ca8a56276a382be3bca89d628d3b0693fd436a43fc584105a950d270c31fe39257cf3020b52a185296b51d6d13b14b28e50da91b16252f3dc0ad294e71b61d636d430469d67987994342c49c3ccff48c28d2f2ec61)) (pk 5 10 0x1bd1572b44dc52b120eb48cfd0688423fc7b840a5e0353445295a25ec48919fa3083089990a2b551)))))) (br 108 (pk 7 14 0x30a762e67f8c8a860ff2b52f1435843acf114325e35a50d6149c50ca5989143264724ad6a4264d49fa2fa06a06a1d691ac24e83bc7f92321ea19ad2641a42c8919321d4fd12f034b1a7f95a8480156f54308496ec481694b585910ff2920ff0b53b72423c6f4dcab60732cc5db1237438a5e1027eada1430d42163a9460971252f1230d27e97228601a3bc01a0a9fe246ab9ad26409473873aae56821c990992fc15a4c9b6045264ef3f531) (br 92 (pk 8 14 0x731960b7124e70c716e7f84ea161d60610d4ff2164c4a316221648c25640c7890f1ee5b94e0cb42c918ff10b50d330db2621313accb16e06a9d852ceb1b691a124280a88593b24643d4326603b9ceccad616b31d510db0879fe48c85424196518cf0ff3dc3dc971ae09b50c1ee7590f2ae4b9ce3084187b8779d631c8190f14348cdb0eb2ae1fe7b9ae1c93dca58a18ee7393a4c87d84e9ee52c2744ac4d8fb1867ba8e14e588214e70c321e3ec8490e1d65189590f1ce58a4619e35cb59330a32750b3f414a1a81a99e09231cd704b9ae14640c4ccc73bc850d73f421412326c9d3f42750321e2bc639ce18648c7d90b10b4dc1dce73c52f) (br 76 (br 78 (pk 7 14 0x5f8d7051dad3acf30f3075b5a1a2819ce2065f840c150f72fc665a91846a5514ec35a9da4e030aee0450545f9ce30d990413926a551151392a49fe14330c644e72929182a26d89d9fa1fe286759e6585a91a43fcd88d13121a41d6528fd21e1ee3f5890fd5241e648ca512335db11841574edc95456d08f0c69f6778bf0c717e1962fceb07b17e6b9e606914330cdb1ae7f843cdb14928e52cd748d09) (br 36 (pk 7 10 0x1e60b37248507b9b60c2759271a2518a898e3f4184689491b10e7725890851661ae7f895927276739ee1ce8780b4eb24e35cc700aa96544a4818415624589fab68a994b17e03733ca318e0a32fc35c9709731cff0970f328c28c0bceb2b612e28cb336d3b0c716d2a6758d748d09) (pk 8 16 0xff6a47256d3324c42925b94314352c2dcbb14b063296758bb0eb3f5231532961de5d9e612e33c5f8b09de28621e2fc419d625c5d9fe08357c52ca497e1b6518bb3cdad4243dc33cdb09186a3fc0d48717e2766d850ce71fe7b893832a7623e919fa4b8799270ff0ef3dc4ac7f90e1de3fcdb4ec10e358f31b69197606f17e25c15cf721e7f83f8a99fe2fc3ac8199e3f53b0cb49ca31c914349c2927e90a27619e7f92728c691970ff14b50c0d4f32943fc799ee1de36c6b97628687848df52167e8584a51e63dc878fd5241533ac3dcbb0153f487b92c4ada0938d717f2fd6b52c17ed6abe24e4cd5b2ae1de36c3bca317e81a622de63c6784b9de2fc32c3ac9712729610a20c9394b50ca31767f82cc8d0b32fc458778178ff206679462ecf30cb10f36c6b830ca33752342461))) (pk 8 14 0x204f10811840523c4b12140ad5446107e8999e67587da4e788d202d8542849392f3c41330b4852c581081073a4e7e90f0b71fa4e89181c9e625e48c939ce7894a1e61853104916d2924281bc8534c214a5a462c226e428579ba97849c61075a4627650c57d3715f0b35b5473cc35c5b45d9e63c52f21448c1d64683d9ae2fcb09e61815b52f27448c50d2f12f4ec6b54713b24e35c8789d92324ed093a7e8034f30974bc9394a0a53dc3c52f2b4d10510ea1b60ff3accb1430b622c33c5f9231fe598678cfaa69b9e612e3cc578d710e9790a1e63c4ad051cf724e1b69790f21436c0bd2f1d4fd2c509))))))) (br 186 (br 132 (br 145 (br 126 (pk 8 14 0x5bcb390f0d319659d570d958464c59cd9196585531610d4adea181a63aade316bfab614e56d67056aee62c1256f0ad2c45c9961b259cbf52c28c2c4c715347c694a590f56c52d671672fd470752a615b33d470b792f50c4cc56cb1b4a2c6b7a8e6c9f61f60fb39c679362965f8b389b196408b395316752c286d4a5e256262b38c98c59675bd432b6a392a1662bc25cc714314b56cb39612042bc6392f2c47536c0654bd431432b63162dea195b36d473cc52c678588638bf36c4c4cf51ceb) (br 161 (pk 8 16 0x12e28c0feab9a631c1accb1476ec63c63d8b2ee342b7ac213e28e55c51d535fc54c52cd916131d2f0cb0cb1b6ab81363a95a6c8c70d96956f6a418d36d6f05b54cb4b2612734c31cbb0c70c72ec2eccb1669783b8639362bca316f36cb715715765c5fd5b28e3966b4365a531eb7ace32e34ab7863d6f51c1865dcd909b2bcb7a5e16e1462e458996939f60425ac55c5a8d09972de2a65c9a6132638a596f3642e4658d92dc5bc6594b64c64c3ed6f59ce717b2de2cea58c714b32eab9ba7f8b78a3a5e136204589a62ae2ae6984498e1a65b9ce798c7852d770b099365d673fc5fcd582c4ff65d57065b2eaf8bf98f0f131d473ac264588a310e2d62d6af9573ad0f) (pk 8 14 0x1570e72aead91f1330659d656c3acd70f139d570659fe39d6723e698b087d8e705993e39d9723eab84bd9731647d6b07f92f05fb7673b2e19325499b4ab396e0cb65c32d63012a5e132e284c8b132cbbab616632c7d9e2938658e7099b566b91f1613165fcad91f5ec3fd5f03be97ab673a4ea98ab9671932ce32c758ab9e66b8ab8c5ade2dead8b7ace73860cd35ec978658f32ce346584b39ae56c97abe2fe60c1ad8b12f17d32d5b1e293a961f662c958ab8739e6ad91f1bb23e4ac2ae73b2e59cd296e12b2b679abe1574bc31c32ebe946ad8f149d47))) (br 127 (br 163 (pk 7 13 0x7b93228c694569310c716339c4792e5bcd90b304c8af2cc850a304c8eeb192e12e2cd6f36c075aa6c99362de132c9a566e8cd07584c9b63354355c1b6b483dcdb2cc18b26d433752f064d2b50c286c9895b524d86957b16f1ba2de6d8cd50cfb06d8cf214a59d649c0cacb89f12f26c254ad0a324e478cb89b2d4559de6086b8a9854d2b36c524989ae4d825cb32de3354304096631c2545bc9b16a2acc13bcf3) (br 175 (pk 7 15 0x335330e702d9326d830c659ce167264db1932de6ca620972dc0ea4b95a3cc0846d90a08518ccb1675ac1965cb02758196439d63bc3acd91932ce6d9822561a63ac32cf719736d9321e59c184bbac26e86099aa18b084ac759e69b8d586e9ee55c3056f21e19339c685813ad4354c34649d610dd1e6958bf873ac23345dc5bcd09ce2fe75b52a18364dd59d4b) (pk 8 15 0xbb2ee37449d690fb2ee5a477a66266136bd9e6a4836c738d95a42b5630d90ef3056116f13658c5dc59cb7ac6b09baa1849d851610ef36c30e779b21333bcd73042c6a19baa581d6798b586e8eb2141764d92a60a6e59c8f9610d98d9b0e55d611690cd182b0a5e59c1e6c68a5b421b21a65c8b319e3ac21462c95305c14dcef05b2c22ee998c9afe19f60c64c6eb1a6853723ebd84d87b9576146ec67d854ccc684da5647cb3b1215734c524cb09719673a4e0973bc136408b10992d45fca321e25ce70d316f25cdb08f3640d3334ef09736455cdb30455c1ad2b157584dd08726e59c18c1cd7f2ce4dd930ab8d4afe7392e5ac5dcbf967604eb50d53))) (br 121 (pk 8 14 0xb185fdbb3dc2922d9633bc16f3f4c49ee958224b593e33e47828d9f2dc5accf05ab820de7b86b92a15b2d57d19f12a5babe30a33c3066696e0cd194a5afa7786b8e299a33cb5b129b81150304539c0de7b96b16e335371033bd431030bdad254d2b073ac60ca335694dca495b0cd0dd8fe5ad371313129589b92b5fc30c4ddbf063a6e73ab6af88192b26e55c4c457d37316c4860aa62de7396e09b0a731cdb05a96610a5b9a21ee2dc639cea18334a316f19a56cc70ad94632e66a060f6224608bf98b32e6b85f9b6999de2620ca6d8d10c717e56c68a567ea8e0d73f4779530cd2c63bc194b19faa38a38a995b29655cef2be9b81b9a31a36a463d8b0bb04f56c71d570652b6639de00f36c5dcd4932182348813f54915b0c130a2a6ad9773bcafac228e0b351cd10c739cc7865cb1832ac2bb8578ef2c631d5b1635a4db50d2f) (br 151 (pk 8 14 0x14b0a99b2a18a5997099524b08b59672c65854310357c32c25cfb2dcdd1832ae1971f47d91f2cea3818cd5820ac6326618fb51cb5a862d632c364fb525690651a265c06a3799158421e49cd114365d6b04bb2659c58d4b14b24e7da8ead8a994b61449c778bd827926126ab82ed371372f6be8fd54c3f56b03aa920eaa996e19a1ee458a992ea39f640ccf15b0ef59c58c43c3bcb32c6ada8e1de58d4b15f15b3bc16657d852b6a9ac231e1f647cb30fb05b54cb70b3b522b6cb8bf3f425c305a531e2cc5f9dea48b08818c11bacb8b0b1a1de37426d5b0d110365cad8778fb5857769459c5dd6163c15e3a88502f8ee344254b49364b84d9ba3bcb301dd613bd6350cdb) (pk 7 14 0xf42dd2721e0f63ac2b64da067b8265672c41f61d4b91322c4a310f0eb3167b8759466c87b826ca340c879ba1662dc29cb10b309b9d6d498b09749c8796305887f40c206759020eb074852d421e6e8ca519a21a226cb19b630658c6b8b59a2ab85c8569622fc264d719e47cfd))))) (br 92 (br 126 (pk 7 12 0x91852ceb5dc93981226352186758ad9f624e5ac618d94ac4ad310971d63ea56d4b0b59ce3ad430250c32d66c87da8652d310d74cd0b0b113a30244c938a19272c6a3902a62678ca873a961ceb59a61f652c898678ef0459f6a394b4c4d92669186c8678a594358ce70fb26652cd74bc95) (br 141 (pk 0 0 0x0) (br 151 (pk 8 12 0xad90a6584299e1562a6738973fc6b810aa1867ac6738919b6818214d70cf16b2641362a9867398e43c2846b8518a592e1b650852cff0951672fd634ccef1771572965f8679362244cca58a5a4e6b89990b1de037554a19366d9f61f66899a14361c918ab9f612e68818e9184eab6738ad9a210e1a2a195b21667a4e18634430d230538aa21468b92286c4ac6788a18aa9433ec3ecef21e0e625d0b0552dc568184a32960ad48c973fc3fc778a195b42c8f8d158cd9) (br 101 (pk 8 14 0x51ad61666890a1d421402a428adaa6688c3274b190398e16215f127344853ac9883a98e958639f61368783bc5f9f639c4cc508064bf2643e9d626624e618619de39c18e779272867d8611bb17e58c6d8999de668518870351f64e87dac6788ea0e73ac879310679d635c264b39ce43d6b0ef4cc8548c0d42963a85f9ee43cc30eb1a67d89902a9ee3083a99a0fa16201950d530fa75875a6224e5ac3bd4b26250c2fcc712b29650cf721e4c90a7f810a4b99a0ea7d8428bf09d3ecc705181a932429ce262344d305196b1a29396314716b1a2428754f458d433c50b) (br 161 (pk 8 15 0x87ac649c56c2bc779d68589980eecc99a12e52cd930275831d2719ab49fe13a3ec618ef23e1862ceb58ab9f67f839d6b1f693a462061de668819d634c31c2963a9fe3bcd909b0c30771d4d939d310639573ec998788973ac1f675a4614e3ece70858ea365310fb49c34c25c7d8ef334334d93fcb70b5a461a68187f9ee0e758c7f8cca621fe459330ff2c604ab794b1315ac42d331d4d909516b0753ac61a16032255233c4ad0e71233349393103eabe3b2664c08cf0b719ab48a3a627f85681f4af8cf3ac28cc739c78a160fa3c42dcb395f3ad2321eb582acdb0ef1b685a66428664216106b59d63bc3fcf721e678248832466d90a21e36c6114731630cb58fb0854ac51d6324e12a19e93a46789321d61e2664b493712b62c0920e82cc492d6518b749c5a493ac643c850eb0e714714626c27820462cb1a8e738832bceb0eb33c8542cd1) (pk 6 12 0x9992a15abb833cf10d13ed2714758c37e3ed2712752c2b43ed271274ad4739c2f656c3ad5523ebb9630e749ca586ba66918b584d9f6123555330b190a59cad3fc4ac7f83ecad48d31)))))) (br 152 (br 108 (pk 8 15 0x1691c75ac2ec678b596e758b18519b604b28d6b09b2d45ac990af2dce70950b7224719de0b59f625c6698e0c638cef1872d62167d92b39d470eb3262fea585f42b4e356c30d675bc3ecc996f51caf8518758c72647d828caf39cef48c0e459c68c2eecb8bbb4699abec98b38348b7352afade13357c5256b52cff15b1d60b76a4719de12a1f6b7a8e2be06e31d47296b58b78439de2ec52d6b48c2ded48b796b51c3ed4b1c10ad1c452cb392aa49fe60828671839d4351cff0a593e5dc1463a8cb96e34ce748d5714b16707555caf8719de0ea2f62c6b79f62de39c778e361c38c77a66a3861cb59ce3bd4b48c3ec5ad490992d6a58a5abe12e15e25c9b1855dc2927d8bf2ce1362649731c614d4a96a3a167e91b) (br 76 (pk 7 12 0x8192751c32c6ea862cea58bb1030779d6658819ba9982fcf303532c3293a14b3fc33ca5a4642c21665a065a8918b50ef13a6d84cc9713a19e5aa8e7e8a58738db50c5acf3236308af9470393ac6b80e9b603a6e80e89e94b57cf301d55c3ac28e859ae147194db3f431c778639fe49c3ac6787f9ba0ca254f316b02b4cc7d81592a6da8e2be3cd3d1330f351d576242de7f8b79472c6336b3a1649c51cfd524c1) (br 68 (pk 8 13 0x9385aa8e18e7194b071a8ea48b485b99e16a3043bccf3ac2dc7d9c6a183345a52719918f49ceb0fb2ce07123c35260b5a31a16e635ad705690fb664ef50d230b49c62c4cc97755c0eb1f56b08518412a5a8fb1a616aab8bf2dce70ef2562c6a1899a6e26ead94b0998c716b3ad375241ae4294b1632b65ac738c396b33d0305f88199eb5822a6614b5ac9d1827583ec210c49855a5330c49826647d01b8425ac610a1ad21842fc58ad64284292a66a8e19e51c778075472ee39d690b5bf206a4e8b599acca467991b) (br 164 (pk 7 13 0xf319a46c266a39fa13342c30c859a649c42cb50db1c63bc31d471e62d4a10408b2668a39fab484cc8516a0eb2c42d4799de918858b5ace7fb0228e3cc1650b0698d21366e8589c67f83486690b3cd3702ca4642d2709d24642c6247d3bc4cc2ae2c94724e3bcd4a4642c18e7f8719670694dc0554742c3f22ca46b590a07126c42c939fa4a84d852d2728e718a38ef0b138d232d4c1) (pk 8 14 0x4da665089510a27a182a39fe182182798609fa66d230c9a8e07d51ce30c9893a7a654c2abe56dcd42c42c42c50c65b1219ec299551c26c16e329e69b832c573fc51c91aae2167e90202b624c283195b6543bcc2839ac89854cc154c9b2a1827da8e56cf3065cf351c91aae12b2ceca885b0a7eb9219748c286328309232145084a8853cc254509fa1020cd204f30813f5cd085a66b3838afea387d93356c3ac608195893cc3ecfd615ad08112334c38d272060cf204698a3a06798428409a61ce3fd2755c1a64b9570f340c938598699c635c14e859ba1c635c79a7a429822166547d96b19556c2d66db0a1aebf96719320649d433f469))))) (br 192 (br 164 (pk 8 14 0x60ccf624a18bb9de9b9130999d60b550ce70f32aa0c133c5fad627a2a6266b596f3ccd74dc898328718fd2d42b6718eb30c274659f693a160cd4cc3ccfd0ef0db56cc705f4c356c56cf10b739c38c498b721667a4e0db33d1307d9b63cc56ca59de1a952c999ae49d774bc16aa183ad7717730c60c75a863ccef0ef0a59de1de639ae44d2f13d2c619f304194f10e32ce50c8d98e1ce518a19d66184e86bb3e2a659c3055b30c112639ce195304ef14b19750ceb2d462c1d6cbacec386b8eb0ada5e719f693a4612e31c54d330c326631c38c4ccef335230a118e6785b85899a1e62d66590a7584d89502c92a136428ad3cc0923293315a214ef16b266718186a98919f60d62c92a15626eb590a7598216b1a4508b1374ff) (pk 6 10 0xcd0eb48c1d666842a964f43355515514b3bd233cc52c0829993d020a163bd4b35c93a5e46c2d6af92f0f326e4bc4bd3354c3cc97a7a26e2be1baa191b24e858a19ce26639d2f55589)) (br 102 (br 108 (pk 7 12 0x7b19e0eb29c719fe1363bc2ce539fe9186884e8bb3bc1433ed233fd2f17b09719ea186795b0998a71a26da867b850cdb3bc6256306305da5e778cf3fc8f0859de2667b8af86b92b55c3bd431435ac50c27d332d62fcb0a16758858f702c97e759fe5b91b) (br 164 (br 127 (pk 8 12 0x798b30798ca9180c9d6049064cf0d30e349cb10918a1aee9983cc3930c81049040892998248b128e26697bb2e48102778f348c6c4cf1844bc21471a660ca3ccc30a199e0d3124970698619de798cb0e222832c97927286d884bb2a2a942b4830d770ef36ca58f30699f64a8798d22141dc7583ad333bd970938ca0ca918ef0348ca6983296228649c9794706912767c778c348c31691aaa5082c8cf8c348c6992a1331a48538c3cc25c0753321416495584c1) (pk 8 16 0x69a6e2d6b1862d6b1975dc625631de2fe2a65f8b4ac613765d774cd472260b654c34d632265dc097124b704932ccf91b18613a65cc7ad218660830d4305f9866591b38c46c44cc31f678a4e0ea18f26d4313d32c32cbf14336c788678af26632ce302aaee136589e6a385dd611ab6541240cd5313e5a8608328f654caa9f619658d3316301f87293824aee50cb088901b2ee51c99955304c33bd23063346266c48ad93350c6244cd970cf1f6a1840ad235cf70551573ec919e205526ccb84cd57624f30a195b3dc60cadaae0c348c284f331c2fcd4a967789185f8c5a8e67c6796a2b667c23cb518e5a4c30c39360b60c6658518cb6546796a2f632c2f691ab62eca5986778654b535c7b8a399f1e20b575c56c8f2aa779f6938678db44d2f)) (br 68 (pk 8 14 0x13334c5f806977286584ef1470652660ca6185794b2667d8c492e7786b86b93e33c7786192a31230cd33acc1143147147214eb1773bc256a387da861d67796e918a18b38c751cad9572960cf56c3ec3ed5b51cab8a1aa652d270e090a286c4ac61473ec6b9ee3161f6ad8678fb50ca5850ccf58ce34bc074a19371a154c34470d972fea38a1aae28e4dc25e428fb6b4d0aaa1a23ec0755f29655c0c5616643ec3ed570fb585a51552be55c40d5312f04b42c3bcc315725e7da861a651caf851cb554d371574cd890e0a1626ea1867a4632aa38a595708532a216b58c351c655a516b48d9909e98b51ca99570caa8e216b59571cb54d3709f31e57d43624eb12f2864dc65c7596b0a3ad23ad43625633cc4bd1b) (br 52 (pk 7 14 0xa138c2fcb70a105ad4328e7f8a189d42ce30a99fe51c8588a0b373420cd70b594e1ae999c6429821fe3dc1862aa7da4e2d6b1893b2a71a5e02746350c1ee619a65087190207f2862c6d49422a810224aee2b625ea193758c950d318222c85038d430ff24669942228214951423083f93704a88a19eb1822a6e2c697a861426082a89b8ca40b2a79849cc10859b697842c1554710b4bc853ccd1) (br 104 (pk 5 9 0x7186b9d61433dc71a5e2ee10b5dc154b751c1542754735c274f710b2be50d2f0d758cf3) (pk 8 15 0xa9877a6e1763ac124973fc1c6a9a461434f451cbf1c632d0b1272ee62cca8e34bc16aa1871a462864dc859e61c697ad62a63fc362e6ac60ff175950d31ee16a75aee9981d6938a19de3fccb0998ca19e4d8aa9372fc194998ff2c61ee9e98536c1ec679c69787f80195362c4bc9bac60ca4f4a19375dc0841ecbba8e2eea989994763c12475a6e0551246455358cb5067aa61d6a39235ac48c25d5309b286978625771ecfb3cca103bd372867f8ca9e60e370c9ea161c642d270a99fe42c09e0eb2a1c6a39277e442c9180e9c60fe7988a1c62c677867806c773fcfb0ef29c2467da4e32e28e4bce30d30ef1fc3ec7b3cc45284388578ef1d61f6718938ef04551c9993d48c32e7783ed2738d2f097a86322a395527a176554b59b94dc959e64a87f858cef14342c3fca190b38c51d3d6244bc14351d8938c45097b124a8fa0eb20c558ff0ff12f58c1fe75aee9985587f891906718859de25ca7214c1)))))) (br 212 (br 127 (br 52 (pk 7 12 0x3ab4899075132308a393715324652c52d0b4bc12a7d83189529c718d283aade1d6a5825ce764cad0c30eb254990fc9a53ecb4834cab9f66791ea184c9572dcd90a10d33cc11ea59ba16955c4dd5307d2dea38508698faa48a4a4e14370c34dad08f5254b3ec1464d86d98e18e6b8b724e3cc18e4d9ba4c9822d225e6083084b8a39d643cc126485) (pk 8 14 0x922841c64a8798db0eb2547d30435c4e80c8c20cf31c799821366e8a39370e731c87828d271ae36c878678853ac1944289721e11ea59ba608fa4c89780e48f50c5b83bd4333c0e4a1a461a657cb194b00ea86b0b420fb4bc4bcad16eb4869823cad12f3bc4bcb093629629647a8626e28cd33ec7198209b4bc6989b96e6e83746111e106106758cf0394bc26cdd2640dc6989787792e06e6e8d318462499304950c31de0c339d4306ea5e47842d4326e1d6a59612b45b8ea2c65845856f12352c27aca96e28e2ae9b850c612544382888f52cc12d4d9)) (br 137 (pk 3 3 0x7895f13d0cf5252f) (br 147 (pk 8 15 0x4298b0428b513aa9851ac6a191f0cb4f458c32d2b6142a661835d533ac58cfb5241a468ad20ad5a4255630a19d6ab9120b70eb1864083ac7d0e310a34982a483f54716e0aa196304d113d33cf108116e51ceb2640d25b852d573048942c1faa185257d0bb54c40c3f54318ea39de18654cf714942c33ca4863835a163ec0e4855a4e3053a163ecd7065a8e16ec98afb0a5a4e7073a8e0ca448a3ad268a5e1de30c32c429d63c41d62a94210b1de3ec7d304146618619d63ec216328eb1f6608308e088530450cfd5a46916704550c4a84a9de3ac524610eb214104758b72d4891672862ce51ca99431433f4ef04298e0aa30cf10fb3f4e70cf0738b398667a860aa049154b532ceb07f12f31c73852cc13acd726523) (br 117 (pk 8 14 0x5a92a23e518ad2060ea788448bb963264852ae157654818fb2dc47c2fc8f932658254993f41eea18a18bb85ab2a362448caad295a8e0552864c9890a19321932655f0a18d2b4a8e52d371891432c6a3a927982dc890a72147882498216e304619b208550c619320721026c810a6d9a150c3cd3718751c991545a44dca5947264618d217e5fc2d4b4a6e28eaf87793755c1b24a8448c11325aa8613250cfd6545dc59d4b2c21025a44485188351d430409460d64496a68a161b21b2608248a10bb1633cc8904396e6c88194b304b50a4b0e4280c8c11433c4304bb0a9a8e3bc85264224694c11772644105a8921de47ca10b72be59c8f80c88552457c77a9619e2143ecf150c990a709526c518788bb2b43c45d96e6c8aa14339c256428bba8647c15478b2a4c83a98616e19e14673a867d8d20e60f125455cafa8652c993f523) (pk 8 15 0x28c878cb11f3f41e218ea3a6e7986381fc651fa8184a8599b6224ef23e978a182654b27a9786383298238c25ea19b23446ea8e858264739962ce10677a5e2be8f8348d923e52cfd48c12a3e8ab8858818f751ca58a5a467982090f4bc21c9796e448639230c74bc878b7097b1243ca58853046915f2961e659d471634dc3ec26ea39e60ef69452cb1abe1f6ab8bb48c29d2f31c4bcf721e4c89794709952cd10cf0b191e859231471634bc8f82ec6513d1a5233044bc9196e6c858d0b10b52cb08a5861a5ea491f3f4d7))))) (br 202 (br 164 (br 127 (pk 7 11 0x920c84109721e1e643d230f333c2844c9ba3081c8710412756912319e2862dc4c9ba1a54bc3bcad14323e5b92e15a0b39f691a5e38cbb36449c34a65d7d0dd2dc879361636bc65d2306d91e4b83bc9b1b65d9271943bc26cdd104124ad12738cc1) (pk 8 14 0x39d0f0c71de8589b9e61f63dc8789796e1ee2c4cb12f27a0c74bcef1c6608b19e66b88588f9ce32c5a4f30951233bcc10a3246216568f3123305a507502a8921e6858b11325a8694859ce47cd925c2d29190b09915a2dc1f50b36448c879825d851cf30751373cc51cc11868581d5470cb39c30cef48cf13ac154cb89e8bf6c463d690953043aca1865997304ef0fb3c414e349530cb30ce31431431c6ab9631975a478831ccb0bf1c63ed570c758c225691e2918d7887a8e1ee5686597e34671aa6738d89692a62a6678124b515b2d27198e07d1943ce63cb538c38cfb3043dc738304c338c7d9e29785a8ab0af3ec34832d231f62d25f98e34c264e709f3ac38c15e719f6196619e285a4e19e3cd13)) (br 180 (pk 8 13 0x79885a8619359c81a8e2ae3bc64d23123266a98688c11e69b8ad83f47507356d93206a39d625e32640c26c81ab6a389782a9e69b9ae19e4dc19419439d4323e4ad9751d2715728651c03a9b8518972d4c10958e350cd93fc21615f42c55c8f99748ceb077a4693a861b616b50cad95724e8586ba5e9b88190f0f30fd42ceb02a8920aa5a8d90593f41d5031aecb877c39d4365d2751c204ab82046324ea1887a8e24e64c68c2dc87b2e9b98232e2ee57d9328e6c9fee6825c691b750c1a454c6ed4348c28c60a163cc7e9d61a228e6c8fd35c6dc43cc11b20b54dcbb3fd91) (br 204 (pk 7 13 0x12a2aace55c1d61a293a8ead85d8d150c50cb505a91312355d433162864bc89887a46ad89b875828a4eada8ee68ab820a4e3ac899122162be2b4ff2261d912325c789d616750cff51cd91671ee2461e297873a1634419491abe0aab394349c39cb39fe44c3cc938129233ac899121d62be7f91b3653d) (pk 8 13 0x25e2563ad330c89d64ac4cd6755c30458d9116b65c62cc8a562c63fc758ef899b2e4acb5b22b3a8e04d9ba3acc1362a1840cb5193184d88a39829e859d5327a1d6092c596751c236d987ba8e308185c16c451c51c7592750c28685ace24e04a75a7a609120be34c8592b12f56c4bd3d097a16a1856d0b26609951d2323e16348d3d35c4ac5fc42d5b23ea385a9820e751c57cb3a462ec47c2bcaf8cf1de85b12a18918c14f4eb22611f304958af92b1c639a38d6f0b711e4b8154610ad316b18c6ace2be32e67838c65374b386e97758d6f0d78b7aeec8b4a3b221ecb92ec4a860aa3ac25cb7b124bd3d3fcd9)))) (pk 7 13 0x10f3ac3ac8983ac013fd99042b1225e899e22be43c1369baae286a9832a5619726c99aaa4f4c101ad2b3fc8f87fa5e2164bcaba6e17725460ccb831a6662cb59fe11f6243ecb59feb1a861de57c3ecb1a5e06550c5ad5f3fd3d0a996b304858bb99948c26ec895b2c297a9644cd916721e0725a83fc3921e44c610c32463165dcff0eb0dd3fcb70752b467c1cca59ba1f6bba5e44cd916310b4dc979133c549)))))))) (br 210 (br 82 (br 92 (pk 8 16 0x618951030b73acdb04c93a1b64298e21258c9394612a878518a19d624e6390f32c30693aae0ad30c5185184193a28e4283ac8512721e518c739c7799628e1d65184298e0c751ccb0309d6569b612a10a25cf708531ccf1ae7f82864583086d96e0b739ccb0b58ab1de6da86429d60b73fc6d85b9ee0fb0b73acdb50c9d04c9ce0fe3ec558739d66d946075859cff28cdb50d0905694681a7610a28c1469d9ce08b18426cad1771ce2dc850a390a6390f55c0644e8518db21425c6d98e1473ac6da1243d4348c28c7b9270c74acab839c5b9461ee3f8eb1de0fa1de998519f6ab87599e9d8638db19e24e3ac6383f9b63bc30ccf50d233c48d8518a397e29613a2145184e9069d861abe13a1463088551ce709d1e2214848738f148cc700518617e738f71630eb48d43043a461867ba7644ccf0bf35cfd) (br 68 (br 102 (pk 7 13 0xb720c8d8d692f5ac46c46ceb3441f6798ad9554bc710d70a73bc618798c21e668ac20fb1ec3cd2f03bc834bc7990a23626679ac2a487d850cff01a9869d84dca4b265dc4dd852c299899899a8e7d9e646c28e678d71e6186778718129612927781a9615ecfb1431e61e6c29774cd2f6242dcb0831cf30212dc4cc798818f32fc853bd09) (pk 8 17 0xdd20643c6397e25e7b897a261e650c33d3b24644c44c638dd4bc1e65f86ea5ed8863957286a893224e3fc39d3b05fa767992322612731c89a5e0bb4ec4eca1b625445458162448c8792f226a4ad60d731c43cbb1d61ee17e38cc71762767584c92f2926e9e61492fc8187998e43c38c879034bd234cc46c2464c9d6688388c314e26c678a58cf2b433c2bc688d752c2bcbf3cc0e72bcdd07f99e568169731c656c38c4ecdd50c5ad2b15f4dc6884c96115a186c4a66799ee15e15eab8718dd1fc375334bc33d1b21e308ab8c709950c31c4cc26e1aa0606a5844c8fb31cbf0c30e20964d8619c639cf73cc0d46247d9ae156132132619ce639034bc8791b02fd991ee798739034bc8791b3449d0872c215e3ac1854701fc614bd4921e6783f90f0e70eb584f316e6884582ed2f1031761ee7590f50c8537509)) (br 164 (br 127 (pk 7 12 0xd8932069724ad0c313e798518bb32c1a4724992142962fc6d9324e89192f05f9d64e98e43c15457dc50409ba246286759960a3374555840af3752f13e428184e719e56a122a20eb1c5b12c24241a4a133414e668284cb19a7582b87d89730c3ad370f31f69790f36c4bc3352321e6b89394725e25e3ed2338cc1) (pk 8 16 0x2c65f83da662666b85f9862c6304cd0c3424b683483045935c6784b8cf31c1423896104d8b26099a43c56c3041846084b99e7e9b6083304e344c334608b08e33bd270cd0ef1e6296718c735c38d276042b67180fe1c8b736d133c40bf15e7e85796e0b3ab6999de6d8ad8bd99e32c6686698e7990f42419e849ba9788487da4e09d204b698118e33e2869385513a24e1762a83f93a4c86595a09b52c3eccf3f463a129790f0718eb49cf139c42439c779271274bc89ac233642449c84a5e2b449c2143499a0cbace7385fa4e84ac24080e4778c32c2668e21137244bc850e712a46c610ab9ce2555112f12f39c07e65a4e8493224e0b2a382cafe2963ecef02c9ae0eb1a5270693bd9b0a71f61133ecd70831f67793e16d16422c778094e33ed272269787d8a59c635c8983c4c72366d8cd1613acc30899e6020a4e97863986778779d64c83cccf1d68490f30523)) (br 132 (br 104 (pk 6 10 0x1612060b75dcfb1822f62ee999e62c62c6bd8b095b6c4e7073a4e1ce518eb48c8787d84cd433cc57ce70e748c48d2752c3c46c4e721e3ac57c5b9e6051a867385b8a33cc3dc04ab3a867595a0f328c7590f30547) (br 96 (pk 6 10 0x2bcef0ef49c7582dc3ecff0ada5e779b61fe3bccd50c1de67a6e0c33cc3ed2f0b707715e3ac879de25625ead90f26cdb0819360ca0ca519031367799aa389784d81dc5d8d5aee2b6a3a5e779b63ad4b) (br 120 (pk 7 11 0x26e1de2de7dace12e29c5b9e62763741549b10a13679ab61d66441dc7d8309464c8b992b12f26c85073b1263814cb1a5e48cdd0853354300fa865684cc990cf49c5bc5dc4da5e25e7786d98e1b625e7b9ba25e48ccd50d61) (br 76 (pk 8 14 0xfd2be5ac58d4b0ef1fa52d6714b4ac1367384d84b8e74eca39dead85389d83f8a34bcef0eb26c5bac232e1f49587e8ca1f6b081a85523c0a339c6125420cb303f9464da8615a23c2dc9b13a0ae2fc4ea8e2b61f626d4336cc714b0f736c2dd3315b1361fea187f9b62b6779460aa48cc704ed433fc919d66583bc7f1d60c27e85f85197358cad89b95b2ce978228ad90a7ea8e6786249b0a58c26587b8af12e01a538958a71fc3fc9b07f25e48c7389d93642a861ce4bc519472dcdd) (pk 8 15 0x35077136ad81a9e629656d6b077136a183cc350a307592ad4a86c4877856c519de3ed4b0ef06152cf30af1333bc3acff1ee23c0c21a90a1ee3fc77946a1828c852dd610a194e0c356c25d433bc2b67d96739c2dea194b48c2cc1649b04b8c24a8ad96316326d4317302512aada96978d49630955cc15e77ab606a1956751cfd14315b2861366d8ad9de5185b8ef28699857d4329628c6b439c9d11628cdb0db48cfd21e0bf3dc7f90f3accb1271de3ac0d405636ccb1062cc4db927e806a4b90a10a2bd2f06125e568ad8972ce7ea8e67897895a86286c4856c9b15f0851467f8519ee06a3ec3dcb194697a86b09ba1e615e01a778bf16e9792706da867f85199e48c26c2fcef214cd))))) (br 76 (br 96 (pk 7 13 0xfb35c40c9b1de0fb35cc31370693ac25c5089b4ec2766b8779b6a587789b9ae4a86794626e899e61ae49c0d2a59de0759de6d8b091b1f66baee1d60773bcdb1ae61a4612a0ef6a44394225c3ec4b9b635cff0c30bb3bc3bcfb17340c30c91877a06939130c70bb3bc1fa2dc4d8ef4ecfb1fe44cdb07f8c73bccb08995b07992ea387d85e4653cd4b3f43bcc735d2f14b0eb226798899274bcd1) (br 126 (pk 7 17 0x15000a76164a70712cc5f87884ed43256738739ee2844b8eb0a38cabc859d476245f8c225626c39c4d88205951cbf214615130db10a12739d991e2638b6826dcf0bf25d4703797628c4b8eb226a182b69d82ca863c49b1432cc5f913214cf13b09d82aa38978e221449c2fd6d35214b6a53b059d2f25c7592719562425c25d2f6a5471845cc854851a904121547664d7) (br 48 (pk 8 15 0x5853b2b62ae4bc55d370dd4cd5f0739461ce7f8dd0104db6a5b1266a1895832ca32ae18939d434ec50d77266a883fcdd14351c25c2eca105f2766e8a199e9785384d9f6284c35b412e9d9de12f1fe0e226cf34cc26e4b8fe6b832c51ca89461616254339c6ba4e0f639c26ccf05fa4e17e2849585f8e74ecff2666584ecdb0ad2c2738738c896136d890cb18615a1fc4d9ce13625c509b6d4a8614b4acad8999ae4dc18c5b52b06ba76998509fe0352fc2fc63256d6aa20f737471045a5617e9993629626c3dccb0af36c25ccf15f39d433cc2ee358ad1551a93324cd4b5846656b0971512fc7f99b1ce798f48208956a54348ceb02553712b26e6d8fb2fc2bc26cdb1867b85089b2860a125c2554351ccf1de0ad26c4ad4339c30c26c2554339c77a460bb56c1fd430109462fc7d81b9de6784d9ba28626677ac6978c484d9234bd273c433c6b8db0f14bd1b) (br 120 (pk 7 14 0x7b12a0694ccbf1460aa618a196d2c67389b84d9ee3bcb087db5230c50ce705f8f712a798254eb50c16e28cbf1364299e09b3dc819331d66ea7609550d270a39ce3bc5dc33c6ea76a18b3a4e30d230ef0bbaaa0773bd5b09d3ec5182996117e1de4d8851466787b9ba9d8819231f628668a4e9782aa4dcdb4bd13) (pk 8 15 0xb6859ca1aee9192f2260bb0641ec08a5f9e636ceb4ec3dc0052349c266bb8004dd4bcff00114e1465f851a0631c17e9d800a4675828c0700150cff063a5e52c7b87b90318e5fa4e2061432ce919d6689ce12e39c40c6397e2767b8688aa2d60fa978ff6b43ac0fc6d9de208345a950c196d6a4ed882fcc71ce0bf28c5e5570824ccb59431a928681a7648c31c99820ad67f83ddad49c8daa2186186738009ae0014ed030919ae6382fcf73fc28c6387b9ae938418799ae0026d82c9ce1ce36c36d235840042a8318820e72dc798b25f9d62da24e17e919d668855c799de1ad51cb709daae1d6aa875a86c48ab8eb0fe28e5b91b286d4b6204155c5b4f328646cc48bf9571fe46da95449d))))) (pk 7 12 0x2753b13340c6144299a25e3349386692f62449c344eb2b46106d84e9d67983899a085204ad544186638419d61ae38c7799a0e33345183e8c31573ecdb0db3bd3b24e0a733422cdb12712722cfb0d70c336c973fc3cc718ef14629655cdb48c57c4d8334a73bc2ac9d94731a24eab8c738c49c5cc28cef0ff49d5714b1fe49d7b3ed2f3041de978719e63ac20cd70ef02535c759b60d63cc3bc759b60db094d752cfd)))))) (br 194 (br 170 (pk 7 12 0x6112f24e15772458a763fcc10b724e2c4fd0b39794ec3bcc105183993336d3b3f4d91510fca76b08798e30344f34bc85304194d8951079bf2999120711940ca9dac23448d9b26687382dc9948c16e42a164cc42c13c990b719a6fd791b29d839d47276b588593705507396e36cfb4ec215331470554ed6b6248d85dd0b12748c999131231ce9d9fa5c981) (br 132 (pk 7 9 0x2de6583ace75ac57c2b4af9ce3bcf30f318f3bd2f16f0f31b67b8ef24e0811de2ccdb4bcfd075a461462ce759fe1b63fcef16130439c9b96d15b256af87f9de7987995b0e760caf83fa4e0f34cc73827899035304db3bd2f0e704cade49d230ef077b26ad87b9a22b62cc56c7b9a22b6c796b35d2f3f54b) (pk 8 14 0x858f110b3bc7b8ff0cb39c688758ff2b435c28e6ba9614b51d2314739c1de6b8e74ecfd23629612351c16e91aee0d152d271feab8918ef1ce1673ad473f5b90a386a21652c49c55ceb51cd10c75440db1254b1e20d75b547078a8e689fa24e25616d3acd112f3f5470551a2a8b6211e2169587ba764dc15aa38f726e688ab835d4b1eea3842d47344fd2365cb520c160cb78669b14ec1d6608f11631e25c89d9372ce66a8e1377243ac78842d2f1e6668b5972a3a662763fc4acf354589052cfd2c22ae9db9213b55cb5825c353cc49d2f21e608d6aa21471a472460a761e2918805c93cc15452d270c14ed2f0993f5a90c4a16296b0871a5e182344f333426e1dea394b42c3ac3dc699ce9d82ce739d63c52310b2c648c48c73a76b587590b127256738f70ef1ce2be39d0b52cfd2e579))) (br 170 (br 92 (pk 7 12 0x16e52c345430739129d899b022ee605b9099ada48c4ccff1334edc90bf28660412439c99225b12361432364a83ed0b1ce0cd2554323644b1228652c7d9030a59435dc365271bd286302a590a858254cf09912a50ca59ce266698d11b2919130354ecfd) (br 192 (pk 6 9 0x66a861fe3352f2360f718760d4323630697879a66c483cc850919129791b09190ae288586da5e375890bfa4614e1de36c29ce328c29c898d71fe63a5e608508c13f549) (br 196 (pk 8 14 0x5e4f10e36442084c844c993c41fe3ec5cd3b1c6978c8a8647c8d9b26e88d8bb93a0cf1fe4ec73577266979432366c9121af3769d8348ab93736c4ecb5a5ebc91f1031034ec7592751c4ecb5850c7d5dc38cb392f07d36d931773260991f5c95e48f9fe6086c8214cf16e46c30c2cc89b264ccf30f723626e1a65ec51cc73ecf35dc21427699a1609522c2cc9b986195255333cc8d9d64486d83e9c613b4bc851570fb51c28451cfb3fc28e71a5e44825ee69fea49826689d860b062be44d51266525d1) (br 164 (pk 8 13 0x44c6e861da11c422446c611b237451c9786112f364715b4375d1058a461b659d0b0c721e978589472160fa48d2f3fc1f5272140e227c32cc30852c52316d0b148cf323603fce3214894bccd1950f318446cd69b2246112308d91c44bc55c3acb10c721e97ada44c9390ae28978ef1c61126682098721e5ec6845ed23335950a3923654eb0ab84c9ae2ce55d9b04530d231231e652c5e4fb14b3641867198e9790f5b4194a58718fb55c6fca19fe18e29c364639860cd48cef01b9c6364fb1fe97a4e1b68998204939c3ac67a1609933ca38eb342147194c15b4fd) (br 188 (pk 8 14 0x12319419477d3b26e79819e348d949c1b632a769781c4690d91b64c9fe2d62d637611a71aae9d868a6e1fe2ae938939034ed2f1230993cc3ec7f85ba7697c2aca834831c694bc4bc6daae1b61f67f9b243c52c9790f2141a431ce30ab9c6dc84c90a5883bc81a5e25e938979570db3fc3fd277248786893300ada32640c3054b0613ac64ccf8f71822c439c91a969381144104a8d21c648d9f0e33dd2706118275b2a0db304304b10d712319428edeb3218449cf10f10a59ae49c653049909926642cc89b2b69fa25e13b72597079a5e689a11ba0193047e9b2d884bc692660fb55c33e34aee0fabf84abf2296d0897b329dac225e1572043ad330811844bcd958425e344f31271274bce30f30f34bc85304cd) (pk 8 14 0xe728646c052978e2085afe3ec55d934ec1a5b95841de6d89793b3fc3fc4ab7225e3727f8dca4e0c336cc3a763498221630e939330c19365853b0e68ef25e5cc48ce32c29d848dc949c953f41e54bc8db9211b725c513b1272769791b1c414349c9d89386da76e4913254fd06d8d21b6a38918db0719b69da5e2767f982ca85dc650999fe36c4ca5e46cc888d86da5e21ea385dcdb0db30cff0ef644c113b26626642c0653b25c684a399e28e1de6d9820c14ed913f56d0558894bc8d89991b1334bcdcac26684486b4653640f6b99d124e44c44c8921430c29c8990a668a59130ff25e6853b0619573cc4bd131a21e646ceb0b70cf276979130553fcd93356103443bc5fcd74cc3ac6ba8e42b7a32644da102c92aca8d93f599)))))) (br 66 (br 132 (pk 8 15 0x3ac2dc27ca337456c146349fe6d8b395b2be0a33fcdb065132224dd39c87875a463125ac668db14334c5ad371ae49c7790f30428c0eb4ed431825dcff01a4dd1ae7f92748c1d628c57cff50c9381a6b38db50d2339d6117306150cb38b7059ab62b616e598bb374f721e35c16606925d5b04d8fe609b635cef09d9760a350c12451ab643cdb1ae286919ce97812e7ba764ac1323bd5b09b2cd2f0b10a72b62dea19ce2ce97a4609b39c2b6a18b72ce43d2334c4bcd73f43bcaf96b0fd52c4bd490b31771827f8ef0c14bc91a862be9584ecf70973bd5b07b9361663044bd5b3bccd177047a867f89d95b4dc779a615b4dce714b14756c4bd4914929656d3735cf3) (br 92 (pk 6 10 0x2d63c50b2461d67f81a88939c3dc42c34cff2469995a07d6441d69d858ce742c9196b26499a8614348c2869199e03250c5accf42c69839c9935c9d86ba667e91b) (pk 8 16 0x24e3fc9787f9e625e7e9131472463fc6686092325ec09135ac1ae348a89fe2464bccd30244d3314906960444ccd12f1372464bd811510c123625e7b8459d63cccd08b0c15444bd496058911b25e3cc544adb02ccad62a23124ec9792360448c2ee9790b1773cd89335332244ec9b89da562466089587fa6e28eb194b2be798b3873a7649d2f16317742c918c48f71d63043acdd4ec6a475a4ea185d87392750d6112325e49d4912f44c6f44ad3b14749c898b39ae524fd097b221d60d2b1875a4ea181447d51c49cbf9135443c489873a4ecc8758c107f8fab19135256b06d97e2c2788dd4cc991270539025689909d947624789493cc29278a5e13252d610b13f44bc1de26ceb2c21363bd27264c112b24658436c6b8f70d731c5d8318bb52cf30938fa978584812a2348a59fa17613636cf104525e6e982d48978c133579))) (br 176 (br 132 (pk 7 13 0x39c39cbb8619de7b84cc7b8e73bd2f24e1d618628cdb15f16b1bab79ce3bc58c39d6f0c11d6af9773fc9384c8c998d01b5bd670b7ace7f92748c56c5bccb84b8bb9dead87798248cdb0ad9b66c8df8cb96f16e59d2339c184518b718e0a358ce70db2ee7b9ba97a8624e1ba1ba609fe0c10d73ccff0ad81ca86b786cace738a195b49d23036ce756c1ae73a461ee6ea5ea58938334635673fc634e724e9185b865d232b67382f95b3dc48cf34bd49) (pk 8 13 0x1a44cc3fd4b72414649c9991b16b3fc39d2f3646840c2798b7224cd66404a1a89791b1844ec4ecff30442c938ff22624e24e3dd6f4edbd089b0e2deb599a19a1776f489a8699b1214e25eb18859d61872ce91a4e44c28cff12f6c41ba6c86092761c7e8918c38c13fd6f226a58be8db3629db520d97241feab8ab8c23487b8993323f460a960693ac59c48c551bd4bcd90353c44bc4bcb39326086e86e9322748446e9b21fe2163fd2725e608fd52da90f315b364a58c1335790b18b1ad68587fa6632e1fe59d6348c182d4a5e0c12b6978608304cb9d61d6788979cec3a461c685a4e44d49)) (br 126 (br 92 (pk 7 11 0x1ce3ac59d2722616339d0b0b59ce1ae7584c8999de91a9615b26c958618f11a43c41dd091442563d82fcfb1de918ada166c8184eb1ce6b87583bd271633ad231633eccf51c1ce2880c9ee1671864b80c95e1ee458cc8a244ccf01a96739c064919de2be7b87d43533cd907735d3b) (br 132 (pk 8 15 0x21e0c72c657ce715b2c66da5e0db59c56d2704d9730f756cdb12309b56ce74bd4b12f24e39c7586d9671673bc36cbb96731e5acf70f30973bc23c519ee1de3dcd90d939d2f16b24693ab62861823cd2f24e2b673abe52d3b051ace16e17eb392b0ef50ceb058ace4b83dc9b15e3bd5b07587a0ee2fc48cdb1d65898e1f60a34bcef30412e4ec9590f56c1ceb390f48c3bcc1365470ad9b62c659c9393351cd70eb1e60812cc6b8ad9b20af36cc14bd49) (pk 8 22 0x30407a22ccf1ee9d9130939462ec578c73bc3320c8a38c71240646139c0c213660a8e6b838c35d6b1f69d86ba662de1eeab8aba4e0f6b1a8624ebf84ccaba76e494b37244c04a7b8b1812873ad62c605e7b98649d5b1ae0f755d7f6f421693855d7f4edc9296e6829ccf0fb1de9186d8f725e5cc9b16716750d270a1abe2ceb19862766b91304b86aa58049064cf2bc364a19160af51c77986186798f714612751cc701936c59cd722628e75875a964cb522ce12e59c75a8e12b55dcd6240c24c84c95f49c48c8f84b8cf15b48d2715b19e6b9b21ae1b6184eb3523654b5e4690f11bd0e304099e308f142d2725e44d490a10db30581))) (br 196 (br 164 (pk 6 11 0xf318d50c1933acf30d4a86286d79fea38b39432ae26e26eab8ab96f50cff19f2ce2cea1ac685850d0b10b3cc3cd934cc26ed7b022ae2ce60d0b49c167264104c137438c6787d9ce9385acc16052f0f316b33d13) (br 168 (pk 7 11 0x1761b6738609fe0dd2fec1a1627642d2b09b8c6b98b9ace15a998959671473a2334c0982b585d893ad62d63dd7f2660d94ec7fba23343fd8112b06960cb38365771bf346758319811d6dda761821029d8c39d62ce73a1611e13231ce73027fb52a191b) (br 163 (pk 7 12 0x7fa6649c1fec8a864ac3ec8592b23c1ee9d845a4e1fe1f6c184cb22a19ce3221d6938609274ad6b09b26617e75846ad61e697838713a5e1e2424f35cc3344259337a0c71ba6c8c3982182424b7aee346c9b221ce37e39d770e73acc9b52a1ac62d650c5e5570f33521b23343ad090eb3aed4a86c9abe1fe4ac858e1ac6212b78b78959a364d912661b635a5bd0b1f64cd2f1935ad67) (pk 8 16 0x5f83ace767cbd8cf95f58c64d830588dd27649cbfb06858c1ad601a455365bd0eb1b26089d98304d9fec996b42d9106e9c60e36f5911a31bad4838d3b42d670c108b39c64c59d3b42c3acb59e69587f9272be216b5ae631e0dd3dd6b19a1ba7f879ac60cd4ec42d6324e5ad6716b5cd2f13b44c2d63cceb2ee44d331732de193225330e5a5e44c4bd33084aee25e99ae6b182b4b99a360c89aae30e18ebb993226376d58bb83ac7fb068591355c212b78dd9ee59c3652f226afb5232609799e3fdbd0c71febb9935bc4bd330bb8dd364364c10c1932758cd0512e423c739fe4cd5764543)))) (br 96 (br 132 (pk 7 10 0x10f48c36c52c5b9ba016698478eb1b64ed630c31d643d5f3fc13e286a3866a92186af92b3fc1fe43d4929691ad60fe36c4d8b71232b61366e84d9b62dcfb0db3c425c50c26d4715b52cdb3bd2f0a19a64dc48cc70ff3bc52ca393735c51c52c518c395e2ecdb1632966b8c74bcf3) (pk 8 15 0x3ec8d8dd0fb1de23c3ecbb18617679878a5e1363fc758c312b2ecdb16726e4bc799ae0453cc979ba3e89184bcfb49c898d08d31b637436c993fc28e758ff24e44c4dc918125953fc978a1a4e1b689ae62163c4799131274bd970a193232e2ecf325ed48fa0fa1c63ec8da4e1b61f6938209ae97859cafa86246b586da5e7fb0204913e24e61a4622619e93a5e0e31d6a184b9e60924f893a5e7f99aa4820ded0419de938798a3a5e788dd12752426c938b59d60f11f493842d6b3ad47020ae6ab82489b92321eb58f3071a4e97a92ca81aceb0b9a16778859e2374124c194b14b2ecf307d29697b521fe4bccd5e45dc5dd2302bcfb4ec23c57a4e3ac1249942c3744b8992ee7f891877a7604e938479fea186b8679d629693849d4348c3746986f3fc1246d8ff4ec58c136859fea4ad646c18c2e6ab9432927d856d973bc8991f1131272263bc490319f63bc611dc0ff0ccdd049a7649c8991a1bce34bcd9)) (br 216 (pk 8 15 0x184524d91721322c659cff1b6848cd1672c610958c224679327fb5228638c50d2b1431435dcff55c5e4032568896a415a59c6d8b39fe8486181a9b20f70d4b387b8599ce1ee619b606a7f9322ce84839d090b19b24c912d4a869d824827c5501ab526c88914b061224b92b409f265951470ad59c276fa8ff60c5454b112d48c180c84cace2a231d83296d49723354342c2860c86eaf21fe0aa85a9213b264a495b424f32360351540fa4d8bf2ccad83dc0d4d902086a67b52308891490c26e81a95b226374f11632ee1cd39d5b0af1ee1fc518c71e22dcdd42424e3fcc0a921b2448dd1c52f) (br 86 (br 132 (pk 6 10 0xb78064d0abe7f8b3839d673ad230a31ee1d658cafa861ce2667b93752ca49e624e1a6524ff0a4a869198e07224e59d471009ce2cebb9fe2b61125bd6709f3ec34ceb1fe57d233642b6a187f8a19671473ed233652f) (pk 8 16 0x1abda5240823cca19d646c23455ca19512925d99e1d6349321131a444d992241ce9192f60436c36cf71231f6699330eb1eeab842d575ac8d9720af1433ac8986d98e4c83acdb1a64cc1d66d92355c8d97278875d5715b4bc8983dc8b7047b5910f76842b6979136646fc3fc9da5ebc9c90711fe1367591352455ca1826c9933c3d8579ee1f63bd231231ce30e3ed2f2869380c8309232ec184e706150ceb226d48216bcab648c4dceb0b3a46938758992464ccff0970f69ce9d90b0cf1d657c6394b48c12c7b4a5a469381388f2c659ca59fe1fe99a862964ec42cb394349c24ebc9fe6e56b06f2d62860e6b5a4e3fd2f12f44c69085a761f67f81aa4e1333fc89167021bda52c610ff22c33230a66a191b2e4d9)) (pk 7 13 0xa382aa761ce938dd1671ba0fb524b3891a9656d2719301937439c348dd56d3b0dd06daae3746f55b4ecb18c212748ca59632be24ead828d5b18e77a12067936ad8dd0fb49c375093c52f15b157036d2b55c1555b4ec0923e8c71376a5633c44acad8998a59d66b85b8ef31d093cc4ed1b))))))))))) (br 170 (br 180 (br 126 (pk 6 12 0x17e93897b0a1430a18d271a460d94bc5f8cb022a5ea19ce1c68581a4d935c1a23487ba4e0b28186da1650ceb6541f63dca1a4e19548c859d65c89783bd2750d81) (br 96 (pk 8 14 0x1c6a98fa1f6348658e3294b388f93717755c6f5430652ae14aa1b2a6d82eb0224e27c61875aee24e1b63ac214e350d533345cc4f4655473ac3ac3bc7da7a9381867199a7f90f0cd23e0a54f5275ac3fc9383fccd0fb36d7755d230c707db1250c349b231231c879ae2ee0b24d9431c66687f87faae1fe998654ff364639033bc426538b318e63cc382c9a21893fc599f63fa2ccc78c730c33c65d232b62b661813d2314735cfb3bc11a718fb1431a4d949d2f16f0c39fe9984a804cff36c3bc65cff33e66a6e20619e6689e8cd5dc2863bccd3fd4717728e1ae778998a33fd2304d8619033bccd4bcf3) (br 196 (pk 8 12 0x196a395719f1435dc40c35d6b09d3ed274bc143214ff18b42c62c3ed770d749c6ca5e2ae18e1f693a5ec29721721466b5432161f69786152767c0074cc93a5e2164bd4362c1f63ad0b1f955c50c36d0306dc1ad6a5ebb99a1332e44cc1944dd912ce85aae24e1536ec6dd913fc05666a16a1825cd91962866391f0d937451c8186699750d771532d662c64cb5a1693a5eca897842a060cfaa64bd8b0a9b461126182046525e7d861c891874dc194c30a513731cfb6b57733435c51d370d74bc3ecdb10b19f4dc115431574cceb1471970d34cc65d8b1935ac334db4dc112dda867fb2a798818f312f4dc42c65d2713d3627fa862160a14bcff4cc1333fd430a19fe4cd5324e0fb5cc65d430b760c60d530cd1ae99a5ee6899844899a6e798858bba5e6ad4365581) (br 66 (pk 7 11 0x20625e50c165270d35dc9999a14a27a1ce9790b49c4bc32d27334d10bb8638e349d2f12f3cc3fc3fc54d773cc3cd2f334890e713355c5dc39d2750c4cc43ce74bcb914324e1761ae77835d3331c93a5ec08a1852a7a28651ccd0a394a4f426ebb99a0cd25ccfb027984f543073a7a1cecf98b5ac605332e5d9) (pk 8 12 0x5d8b240c1963acd149c27435c93a5e4483e8b386b8d11b297a4e25e81b7a0b70730ff59d0b55c3fd4305d9fe1fecba5e1ee17332e6c8c74bc3dd4349d951572862e6778ab851c3659754d433fc50c658ab9de8583fcfb1ae1973dcdb04932e0812949e8b20a379448cb5364ef4bccd07b9fe0b235c1ee509b620631ce74bd8111f0ca8c21de2e67f99aa183ed2355c50c36d5724e1272eeab9433350b1276041ae0aa3fd432166d8334a11030c724e5dccd2e4ef1ba978ba2464bc28e38850c714bc1650b10b54ccd0cd26617751d232167589192f2860e251c979436541749192f19717b26655d9550ccd050889335bd3fc28635d2f097a864cc4bc4bd4354cff604f3))))) (br 92 (br 126 (pk 8 12 0xd952c1ae75a8e1de97864d4714624e31d4b2262a252c9393b3bc49c899b29185389198614b604a891a2961d648cbf2643dc1dd2720413a0a88d0c311a9182d8de20454589104c89ce13b40c89867809eb3a8e7589985fa9644cd742c3449d9330b3a8e31d4b28644c196999de9182c5272760bf51c979ae1d635ca739c850e714b24e91867a5e44c32ae492f0cf48d7302161ab92ca80c9796c5970f72463629793b226e68bb9136e435c918679132761273ac9d91335c9910b15f35d3321495) (br 141 (pk 2 2 0x36d2f) (br 196 (pk 8 14 0x1d64f48783ad991a636d3b0429d63b264c67a4e43cff0cf42c3ac678fb20611243c64d972a21d65dd3d39c5eca88cf2ee19a332b689bb2ac99fe1ce2a27f87fb064f499b0219732a5ac36c9918675839ceb31c3064f4eb4cc6ca16a189b8e789b0eb32cbba7616e5dc5dd473ec225430cb8e6b267fa66147295730c191285aae14a10a818429ae43c04c5187790a7887786d9f66688f9b20f11eeab8d90e72ae43c638d95b439c8595718e365270c7604cf10b1ee1b6818818c0a86638c184d9834ed5721e09230cd95dd2f0cd1371a30cf36c36c32ccd1a6778334b73dc738bb9b29d83a82aace4ec4ed7742c39cb3a4eab81544904ba66778c70fb3dc739271273c433481825cef1333eccab623c5934bd85) (br 76 (pk 7 14 0x2467398e1991241fecc9622463fd4b07f97e309513ac124124db1231ce17948d3b1461ce588a3a964cccb1911b660c1254b09d1de9993731c87aae0197141fe0cb6249c6654b2a22da5442154b1515bc4f52731c39c93836c854ed0321e14b32c6150c49c33c092d89ce6390f4bc42c9d851cb710b49c2967390b4ed5706d90b1f63bcaba7649cb6a860c31967388194316b42ccf0cf8aa12660d571464cd3b4bcf1) (pk 8 15 0x24e43c16c87a4642c3fc879b616e0ff32cdb09d2662dc52cdb48c1de6d8699d685aae1de2963bd232162966d8cd50c1540b34ed5718552c1544b95b2465b5333bc1d4448528a12744b8a33dc16c678529b681814e4b9de6390f4bc3345f8a19de01a96eab94342c13a6d8618cd18e67a5e78829ce704183b9e253877a663444cccb42c57c9980c5332dc73a463fc3fc1a2658659ee40c4dcc721e73851d0b07d21e2be9d8938cf2be43d2310f3fccb3ac1f49d859a1678ad628e4ec3fc9190b10b5cd6b0e29ce1b65b54716f1d69190b3443fd331271d64cc146759a2dc89d8a393d5ac99bb2a18274db00c9b91c5614bc87f8d8a465fa663dc33d0307f8aa27a26ca71332465f8cf31cef0cb19f07f49d0318e7390f0858aa276e48818a5aee06a9daf24ccf14bc85))))) (br 108 (br 102 (pk 7 11 0x20c7f87f87d8ef48c2dc77a16a182acb30b33bc3bd0b1121f67f87f8ef48d2f0f70f109b2d50b0c72ee7f868d0b1fe31c1957750c2dc6d81950b1f66786d8c19f642c7e5435dd2f6240ca5b80aa7585fa66266a196e7f80fa7596e858154155330b53bcb748c23ca185ad0b1f62ee6d99e00e2969397748d2f5844bd1b) (br 182 (pk 7 11 0x710db42c4ecff0389120aa6e85987391217652cdd7152f0329121331d40d4cf0895dd2f13b375890fb0c99f625e5dd570fb08913a7180652f55cb53fc3bc3bc55ce33fc8f9b66091b1571b64cca582c88101937a4c8d125c13b029661274bc85913127344216d08a38aa4c99e09d2266d9827e8a191b11b05b2ae0d24e9fe1bd3fdb93040d42ae7f982182fcb120c10eae289d83d8aa0aa19e899021d5bd3f591) (br 202 (br 126 (pk 6 11 0x1de38c48cfb05542c7b842c5535c9982a92f0551366d8679ee9d913077a4618e858e30451eea182284ba164ccd702a88a08a978978f75cc48ce34ec8992a1854ed91) (pk 8 16 0x9d9270919ce5f82a9231774ecdb0e73dc59c7b9fe1ae3ac7f838d0b625910fb13b1feab98718e36235c7f9233bc4ecc3b2e1aeaf87fade1663fc2cd0b1670b7326738ef48d2705b9fe57c31c7f8aba76778228fb2461471549d9532fc2ce91a7a938154788dd18e8585dc553bc3bc7f89ea461667d878a160aa65d7718e93b624c893855c9917949ccf0228bb4ecdd0c3a161269daeec4a5e2e62ec2cd27093a5e4c893b1213b2647f8eb073a4e2de7f8eb664071155271d63fc15475b26d88dd8155993fd894f42659150c4bd1b14311325e47c38c3ed3d49c38c89ade04f1d69e913224254759135246457948c33c779131d66d81c567071ad66d85d83ec9b0e33bd9313b1f693893ade9785bd2f189645433fc33c3bc4cd2f4ec1de2f27da5e939130e4a4644c451a4c1)) (pk 8 12 0x14650c2352f2263222a813c8d00cb6243c5511b1ba1c8898395cc951430a1b769791b1490b7085a5ee4b8ab98e49a2388216b3a7636c9391b1274bc1b69d8b79773fc4ed2f24e44d4358424e5a82d450cc33fca304d8921fe71891ac24a828e329433fc1de4b877b929d9b62de4ec64c6b8b98e34ecef02552338c7da4e9791330413c276329430ff2860fb735274bc990518f73fc216ab96b05f5e53b17949c49d2f0951773fc9d92f24ea1ac21b64bc4bcef0ef29c448449c625e6b84cd934ec2f297a4e60864d2f0970fb09192a71a5e1f67b94349c1eee48e4b0e2ae64c64cdb6153b3f469)))) (br 164 (br 126 (pk 6 8 0xa592f21e3042f2859d61829382644bca3b92de8a580e45d6c5a111304cb7a97982b688986b8899b61b667a5e39c21449ca142d81) (br 96 (br 127 (pk 8 14 0x678758fb36c3ec879ae0e2f282c9a138c186a38bd8ef24e50d5316224e978328b5aa261c67cc3b421c6bc8d21d615126cdb0fb21e6b8bc95138ca56f44cc36ca89476ec34cc395128e718b5b2e1c965c719f50656f5791236840bac3b12b6848dc921e21e5d897a4e1b6bdb2a17b1dc194ef1473ac5ac3bc529421860d3124759f62cc9513335d731332ae6844bcc48c328406122c350822842c94a24e624a88978fe2866992a12729c29c59214e30850cf17630c50c939f62e655cc49a6718794fb10a75912668c49231972a24ccb787355360ca5a862665bc938c74bd81) (pk 7 12 0x23e30652d43177336336cb858ae6ab91b11f1f650c8d9b60b99d66b90f37452cb591b0a719e24e6559b55ce30fb2967783eccd30252c7783ad470db1ae77a660db3aca5a6e44cf3077a961de43cd7052ada2ee798389ae0f30920fe448a15b4e306e56d4cc04d4b0b6ae6ab9de6683cccf0619c66da262da52c63c294caaf2ab8c7861a96638ca8cfb4616ad5853b2ec0856d7933c59c0925a8bc98e718a599a30e246bc99e778f149d2f)) (br 76 (pk 7 14 0x1ce3744bcd712f2ec2460c85fd6d42d4b0ddb260cb2159f0b759c2466594352ceb024a5e32e51c859433ad270e724e87879a360ff6c45fc618ff3cc1de7f8bc9335b52f04e892938a399717928e1f67fa4e3bc1255f26e3068582dd332164dc42d4b3cceb21e25e8db9214b5ac18e52aae1d6a190f14349c8d8798798d8a4642ceb0eb3fc50d2721e44dbd17f0eb2ec4cdb71bd64c3cd4b02ea96a18b394349c8791b5b551) (br 196 (pk 7 14 0x6546688780c93322649c064ff3341740647999a2d4a10cf1e639cf12943cc8d8978cab26b68cd2243fc8f9ba25e43c678249d644c0652715726649c8d852852aee9799a16a6e849ce711342c286bba5e0726e9e2fc83c547089a16e88bb850dad3fccd54460c85857cff17f4cc859e60a7224295ab1ab5dcc1860d7731c99a5e46d81) (br 66 (pk 7 13 0x1a11935b4bc8408c20ff7655107f9a624626619e718ef4bc48d7712f2ee7f822ce349ccd12f0e30974bccd2c412485854d3316d48c52d0b3cc42c18e918cf0cf49c858ff38c21e7f90b3752f225b1066a6e42c97885a4e44cf10999e616a8592324e16a0e32d48586b90b4cc891e21e2e2a5e46d81) (pk 8 15 0x999d64bc9391314b1fe43c858f32361fe6e8491841b64b93a1fe2eea892734208f16c0c62d9e6164a50ff0528b679852a5e46c2fc938922a99a2262740ea9399a5882c82a80cb42669020d752c28eb69ee46c46c7b8eb27448c01949cb69c69791b01ca862dca896d11331e329e6669120611667f8d70d31ae9382cd2f12f0979427786b8ef3cd23099ae6173195233fccd0f312332e7f83ecef0508727f8c736c6b848c3949c7390f294142248b710f0771367f8e732c48c858669fe799d61368d83dcf32360b53cc3fc7991b3accd02d0919fe7991b34c2dc4bcf339c890b68ea0ea938d71d622443ca5043ccb3ac778d71ee1d635c51cf73cc1ee6ba5e5a8a58d30d32246171471)))))) (br 188 (br 52 (br 168 (pk 6 9 0x6db7a0c755d8535a2061275ad4b1572d66d89d9570fb5ac9387184b94a7f99a608e88cd1d106da7681993099b0a669e608536c3cc3fc38cf32943a27990a66982c4840d4717721675830c995b4fd) (pk 8 15 0x24e1324289d89d9fe32640c0c455cd31ee3ac81a7630661c655934dc30a42a66798719850858925cc7baae30e638c2a6643c6ea5ec4818881a5e2740490c5bd07164c0c442d6f2be276c98eb4cccd584326a38918a5a167592707b24e3264cceb65448d6d3f410a61434cdd21ec482286890319a97ac225e2167590f2640826b8d12da132919fa30864ceb19a312b68758cf1f62f6af879aae19a0f3334db2962968197b4dc2947d8b08e352c64cb087daae6d9de49d3b14b061a660a51943bcd752d6d077aee6685b821471aae52cef0e340d3b10349d2f14b17714b49c55d3b2945dc3ed3b05fd4b3263bd2f49dbd0ab8fd36c49d2f65424e64d953a21fa7d5c1342296dc8c1899b263f4194b16f56d48c392d6855ce31d618e6d94a0db27449c2764e9a671830ca708b0fe718d7294cd1a11231dd4eca5b92b685b8db0d338c35c6d8eb0559c6938778479c635ccd295bd3fcc1)) (pk 8 17 0xa88c49820db42c3bd2f3c42a260b5a0971de7590f24e5446c4b09270ef0cf49d2f3c40741fee4aa260b7a26626ebb85fd4715173436d852962be4dca5ad658466452d8555c724ab9616f53b15f15715752d77075aee55cafa769186394b0c328c3a2a893a19622c9d8c229636cc13fc39c918778ff1cea5a4e2060f12dd970999574ed8913b57c0e4818c70c739c40c7d9e293a5e5284bcdb05531c87836c9d3ac1d65f9276641ba978294bf3267590f04d8aacc8c212f4cc32d7b04d8aa1c97358955c2be2a89b1de42ceb09da5e939e20ca1d646836cef0d749c41014a5e6f4a51331ab4ec3cc0ca6d8dd4bd932f6c49821de39c25c308c135c614eb2667eb2a2ae1fe998f106397e65cd08f151c9390f10f4bc0645a8f16f47247992f0a3b624bd9704924e4bcd130455c1b6faa76266c9b1226619e19e6b8eb0a39ae06535d2f6ec18297927345bd3f56d)) (br 204 (br 68 (br 141 (pk 3 3 0x7f2ae0cf3752f) (br 102 (pk 7 14 0x9f3b25842d5893dc1ad5717b14330c35d8902bb1230d0351c7d8428b113e1a67d861a867f84f95f16d32aab8688fb16d2c54748c2be6b83185796a3624b8fb0259d65f8c751d0b01f9ae31c7f8c3885ad616242cd12142d42d5932ae1aec38c9ad63ed894dc26e5a8fb0d127c29c7d875a6e49c4f9fe0b351c9b80acb53ad0b13b1f63cd232dc31242cb68c49f60e2246b69a279867c8528e24656c52d9f1867f4deada0cf51d8938d2f) (pk 8 17 0x2c4f325e14b3cc1ec3dcc31f652c3dc5f89f186688e307110357c2749b1f6132a18818009a25b9ce0f339ccf4ec2be61863a8618e5b9fe0e72dc296a3a060e2638a5a8630d2315b1ae16e67867a060b7374ff07131d2f0eb09e9d63dc638d693a5b8ab8c74bd27294312c9868a6e26e5f9430cf4bc71835ca503533cf709b9573ccd30309362ecb786ea5e50c33cb707396a3ccc702e9893ccd33fc0f71c4276afb12071274b70bb27aa194a758c48410eb1852765433e0e22a25eccb9733ddc54ec3fcafa4610a8581ad3d0f7296e2a861ce42c4cc3dcc393713d734326e4b8a9d8c1a1679b122061266b82098e1ae1ce6390a0afa666b86399ec4a5ec081845d143081a8e42cf306133e51c51d9712756d2f7942ae28e679e624e97bfa071a8e7986ea5e2662867f8b3a1619e979272c5bd099b7228e0f372c30d2f4cdc96256d))) (br 182 (pk 7 12 0x2e8f11ba25e25ea395b32e18e46c878f13744ccc98a1a4e43c8db42f28c9863a4e685fd1431671fe2d4b117317e638104eb49c8d90f1e2de8e8875b921bb3acd590f26607f9d63c5337244cdb97d451cdd62419f3ac1c4d70bf39c788a1873a760329785f92f35c50d2722642bea1de36c3ccd10c899e6b9131231ce938c89e213614726c4ccbf3ac899271c935c21679927344856f4fd) (pk 8 17 0x13317e17e678d11b61b6a18104cf4bc27a738cf31c8786390f1570cf18e979de93840cd71a20bf39d273f48987e97b09b55c9986882dd0b4bc4f4e749c899e22664dc49d4723e14776414d7359c8983ccab91b2fde51431673f4d13ac43cdd0e725e3bc33cff0c749c8980092328e2c4092b58d10b149ce70011de2e6a191b744715893ac002e891337413733c26e799ce28677a7644c4f5270678aa49c898dd4bcf11f430c738654e714330d2314316717e73839c6197e798619b652c0d65a9332962fc274d10ef33c6d82b89e9a236d4340d3b05b97e50c26e5b913a867387994330c0a499806ce748cc73fc3bc688679b6143004c74bc19ea1839ca34bc17e4e8d731c2dc3d8c3123286a5891ace75a4e1d68d83d8e70cf1b62962862fc4da06738ef4ec154a186793362452c679de97833d2f49c4bd133c4a5))) (br 192 (pk 7 14 0xeb3dc4dd830fb4f44f4e70cd42c2e62dc7198b31e7b85399f17f5449e9fe3ec32eaf8af9fea18758c71513dc57ca9b3e2165fc20d533169e9834dc2fea986ad7f57c19a9b826cd757cc7b262a671a66798618a198224e6784d98f1fe49cd704299e7387398e2be31e2867f9c699a5e2be4bd1b) (br 168 (pk 7 14 0x619331d63bc40c51c999b61b65189ba7a26e899e620649c3c44dd034ece713321e3ac5d87394349cff0ab96e13d40cf3236448608eb0eb226788dd133295d11571d61ee5b9432161971573ed932f627ad59b120d2be2be9bb5a1fe4dd9f0ff1f606a75b1630e30e9b83898627618e9b9f6bb842cb528e55c6ad331573ec51c8595715731699b62c29e646ccd) (br 216 (br 68 (pk 7 13 0xa184ec194bc2ee979e61d69985dd2f17750c50c9eaf65a826cf31774bca193a1fe21640d472660614cd5707f9eea1835c410d731c38c6ea0697855cb52869391b044c413cc104979430414ccff305950ab982182a187f826d031f6a39571872aea18c98abb0a999e628630a55cf342c8d8858615953264cce34bccd03fa5e3cc70d572ee20f4bcddb26376d58dda8647c19a40cf32864bc5ac9d943216aba8e071b8a37638cf321647d934cd6d) (pk 8 14 0x11f3fc28675a7644c4bc54ce749c4ec2fd4727abd9330bf0c74bc89897a4e39d570aba762ee97927226788678eb05f9d64e835ce721e0f32fc899d63084ce152267886ed3b15765c08a47d934cc1153d7d44bc0ee2087f9964e8b304da8e3fc8fb7635ecb904a7a60b2a22608a2ce44dc51777353b2664f5d10a1a5e18e7f889aae47cdd16b3d249cb38f4a8e32a0a53053b0b39d63c533226abb0a0c721ea386d91b4ec9989d91b21ec98798e73c43fc67c999133cc12ed79274bc47c3fddd089a76e2b266084bd973756d)) (br 252 (pk 8 14 0x155d90195b436c9d8ff0bb0d740c899e61fe0ee9d9473acc103ccbf2eea38d78b98bf19675a7621639d270e726649d6d2267883fc8520625e17e4bd473c4dd03ddab018ae63ed470f71fe062a3aa60929b80c5cb4ccf30314bc4bd1b0cd07d99a7985a8c74bc6e9824483f4970fd3ac0656d1470f34ec214ff21e10a7591324e608644b3a16197654584b3b8a25ee6a7621693879a267884283ed3b226789ba19a0927d93723e0621ee9da8e26e3fc44d0b0310eb42d854cc31c8983283fc65654e699a60912ab8998224d73cc47cff0759b6a389d9330a51ba5cd473c57b) (pk 8 14 0x14740c3ad370ddabe4dd330db24e4cd2f21e2768d836d3b0d719e25e60a8e47cfd0f124e46c51cfd21e0f351c87aee32e1feb9822a6e28e7e91b3ac5cc9791b21e6eb0e39a6accb8d999342c38a9d8ff32e99899ae627689aae126206a390b069a7a9b89b9f6132206af8e34cc206a382fd474dc64d3361c182f3893a061bac38c3b3e31c3fd334bc67c9785d9ee5cc3cc97a662664bd0b55c4f499a364484c9830225c34bc8d8fa9fac387eb561950d768c2164cb86cb80c9c613a7daae1fa2242e64caaea386d8ff060a5e42c7f854cf32243cce364d335b43ac1eeab96e1fe51c51d8718e3ec1f706a6e26eab81c5872ae1265f8e31f61fe61d374ccf3099aae16a126a3832b0e55cf342c2ae798ab9f60713cc85a661f642c6153b0ff4cce34bc8d99a0fa1fe9986d8999fe2363f5c51776553b07156d32a9d885a66ab84cdf5615d1))))))))))) (br 194 (br 108 (pk 8 18 0x3ac7b9231fe47c9883ad0b0d71c64c52305d0eb3344b9fe99891873b128483c59504dade9d8ff0730399b61b67f8f726cdc8999771feb78919e20859f6bba965c84d97716f51c58c758ff4dc1773ad0b24626e7fa66352a583ac91a6626e7fb923487f8438bf51c9182a8ba938fc873abe49d310a5a763dc3fc939ce29691a125683357906d99a1deb68f70cd3fd331530b339c39d234243125ad3b24e1333fd092b439c91a96b091b0b39fe28e1fe99ada1ce8482245d9fe48c859320ff5b4988e23dc1c40e24da161369199a0e71de848a999a0970eb335534cc57ca989d99a91ac22ae14728c35c264ff52c28d574c422455c4c9468493d304b5) (br 132 (br 155 (pk 8 14 0x19e3ac1d4d30d32dc3ac624dd1ce35c624739a649c6681c85513b2d6c48518348b12a67599e569fe0a533434d4b15716b52ceb05196a6e9820d11de10a698699ee18214ac499a9d86883c4d133465cc995709b304569a605a0fe7b8215c53355f15715715714a6099a778334850cf9621a67b82dc9b0cf2cccd65c1fe678d360d8954c2ae429530a32767783dd3b57d5b0c115a27655cef52cf3066b062061e277b2e2c6c490f0b71de16b33c738d70519ba3c4b704b99e779f61ae19a31cef3cd5704b87399b55c639e61a281abe0b31ce35d572c631c4ed5f56c60cad8d752d2f) (br 165 (br 126 (pk 6 11 0x1ee3bc958266529b615f2945ccf33dc55cb78db1673dce724e9d84284997d35c5cc5b4f71de1ee13277ab613a26c7b8b314e2fca536c2146b9ce9781042756f5fc2feb7ab60cb5bd670a74bc684c595b49d23) (pk 8 14 0x2ce738658e755c6cc7b8e73cc3dc7f8f358435cc103fa565fc5ad670ff0d319f56cf335c3fc799ee2fe73abe04caae584e71832ae102b09fe26655c7b8e71bb3fc5dc738bbb6269963166798af85a8449a67f982b686b8cb0d355c0b32eeaba766d8569ce18630e55d5317715f55d3b3ccef0fc9fe3562ae7b8bb2666d8d701c9ae2fa6d8fc99ab086b8279811766dab61e61826d8278b935c35c6c4294c136d5b7043fc36cfb0fe3cc13a668e4afa0ea6d9de07f7ac214f71e63ec13a428abafa77ab61b70fb67ce717d3bd835b40feb08bc9de13639c68ccf9deadabe9785fccf97932c12ed5a5e1ab336beab60892ec618cb0a330455cd30b51464c4699ce7f863cd085fb062c2c58be97f12f67d5b39c34c3f89797656cd748d27)) (br 157 (br 173 (pk 7 12 0x3cc36cfd0a32ce36c55c58d670fb36cfd39c0aa798998db55c59cab8738c30411b669ade08f2158f3f4f703cd6b0555845bc275933f4f757c3dc20c13a429ee6d85296b1462ec599630b336ce707f0d13cc3dc7e9ceafa5e2f255cb18bb05519755c5dcaba5e798ab9ce0fd13c33423cf71769784b9771ceab84b84b9ee2bc5d8eb2644bc3ad772ce0a525c69aae608979726d9de392306ab81296b1b15f4e2a5e16210e2c4cb3f425c294e73bd27) (pk 8 17 0xe759cbf8659030c69eec9abe0ef39d2716319315f634b199e19e58c57d6739c3fcdd077ace6da5e18736c69825cb72ee09e6d9de39c9782292b2e67b9e60099b67785855f0d164c1b695ade7b8c3a5e1ce939fa19612e7d8f709f2a67585f9e61ee2c2979b60572fc7b8689462626d9ce04b99e14a5796e15e4bc0844296e79828cfb3fc294f70af1961ee5b9ce1f61f65b87dace4ac204f71826e83ccbf0ff33c2fcdb0bf1b6739d6c48b58cd9673743ad230af36c224f30db3dc162bf841ace739a60bf19a7f8db2465fc2fc75a56af8304b3196262224f30cb12f3cccf0c10893ccaf1ee1967587987997e3dcd3027ac259ca997725e0bf4c4b904295e4c85784789b0653ec4194a609b61a6739de0cb39c12e7d87d9ce6d8195311ce214ef25e31e344f71230fb39c36d2f12f3bc7bace4acfd06699634c1466882ccb1a5e0825199634ce749d57)) (pk 7 14 0x16e1f67799f0a71873bcc3077ada4d87e8c135c30c7d966026b191f0fb1b63f455cd723e918b08c112f2ec1827d82d5612ecd71a63dc7585b52f1f634cdb1ba2c29591f3fc1a6bf8ad9bb57c5386da5e3fc0853049d0229ee36c9904d93a5885b89d224d709d18216e4484e9ae34c13a429b6778b68ff16d1fa77ac67987d92b24e1c555c7ea461c532c5bcb39fa306939ce2ae0c157cdb1fe2d66b92b3cd31)))) (br 180 (br 126 (pk 7 11 0x3260d264d230db40c8585a9673520b281835c692148fac606960c14a348e74bc33cf749c49c3bc28ce748c9786890a5c87987397208139d8318959c48cc9815a06206b19b610b2fcb395f1e62066daa624614e08b54d2336d574c464d51) (br 151 (pk 7 13 0x19f18e43c31d0b1de2d61f65ad37266ab855c999dea989b91f0891761821c122485137624cd0a391281866972778718dd0798c616a68ae61725ad3d0c71a2ada16b186b90b059ccd3bd5360435c3b2818cd4f55f0f72d61827d82c8f715b2d673abe0b25cc5ccfb0ca98e3ed5b1ee0a53ecef16b2b673a8e54d27) (br 121 (pk 8 16 0x57ca992304dcff246af95b07b0c980999a9b9fe14aafaa6c58d68859a20cd51d5b0a50a52065f95f03494a6d81a8758db0db3bc51cd199f54c4cd5f624cd4dc3ac918c9ad63b2669b14f56312b0c130c48cfb0cd2d40d2b184dc6951c919a214a54db16a414a6253702d53718957ccd0551b681858c295932a632eb5b122bead9733ad470a394a958224eb075a8e5fa161ce918112a9a6e0cd256af8669dea39feca82150b15f1d92d69baa6c0829c810ad31c6990305928c304819b616b224305570890cf5ad531533ec6199a31248c64c818cd1863ed474f531) (pk 7 13 0x9388f90b0f749c38c738db4c5470174556c44cd894f448c858adac616e938ff21e3dc42c7fa660eb49c164b58fb2667fa6e18e0d34dc28d333fd3155c3fc57d2306125606158c57d3106149d231470fb4dc10a698e34ccff0ff3dd572b451c51d332be14a24e6694713757d6b0a305ac3520c55851d6b38c7799a8582c87fad660428e4d825c691f6ab951294db0b528e16a3355f4f4c1)))) (br 92 (br 126 (pk 7 13 0x4ec1262e96b0d717e938b598ea595709715614b5fcbf0d717f2fcd10bf31d4705acbf97e32d4719e7880de2ce68a8e5f82fceb226678c71a60d34ccef48c35d2f14727654448c7789b256032a595131c2cc43852d0b2fc979ae2065444bcd729ce704192e21416cbca4e296204429de31c12e5f91333c186a586586397e1f624e659462567ba8e13a0a67d8818f733d3b39c28e4c87d8818ef4eccf4bc4ec12e438bf0c34bce735ca5) (br 141 (pk 1 1 0xf1) (br 151 (pk 7 12 0x5590a13a529b618928c3a825c4eca332c8539c16c2355733c1867d857937085634519ce3bd030a51ee33c6d81048539cc70cb2b625c6784b9333bc5ad5f31213d33c56c9e94b34527056a4612330ce715716322c618fb33c750cf266136af88193362434467a4e529e22063dc112378a31332fcef1472a63dc09e54cfb3bc78b1212e24614e679e22965e41476c4bf08f15b604a592e999de0aa3dcd1214cd) (br 181 (pk 7 13 0x54c853dc638399a6246818a9a4e24642c5e4d318e3125b4f724eab865832c855e54b0cb0b736c3ad0b2466680a4cb0ad42c42c2b47390b55d89184166ab8cf0b18abb26a396710b2dce70739d633c7514a27a52d233c439c52cff2be42d81) (pk 8 16 0xf70631a27584dceb0eb0db2dc638d34ac3452739c4dc3452719e15e33c5b9d614e4cc334970eb234ef12706d95a7586d9a631ce742c42c9384cd4710b5e59714719e2b4d10cf24e78849d5b1312ce4ac42d793ac4ecd315131ce748c3dc1d65ba667f842cef1a61de63865ccd13332c519d652c9386980c8248cb4cc539d6428418d31d61de3ad0b6240634cc539d65686d8cb9d63b236ca583ac6334cad1843ac36cff3dc16e29ceb19e24e919e210a2dc788f70309d67d9ce3a8188d11231ce3089980c8d72dc9d26e1fe1327386595aa5839c611a25187789196e6d81ce6593a1ce344a31b6a88508509fe0b72744dca339cf709d0029d610a73a466382b4e73c4a5))))) (br 188 (br 52 (pk 8 15 0xc49b8188d34ec9890a43c6681896f03119ac980c5bd262294124cd55c062abab6798189030a3b126690f4bc2064ca9613b3ac52820431335611032963acfd09910b3441d4d3093a8e43d2f0d710a1473acd13f46105b8db08d14b49d4742c28e85ad62ae216a592758409b18c77a8e09634cb119315f5ad4b0cf334f307799a0b70d477a4e97855cc9a623ac4c4a30d72be3bd4b0b71de668b08798eb55c1e666abe52c58436d573bd3b24e0db30c52ce308335c55cfb0f313320677a761c693a5e1935ac978979610e349c49cb5abea5818e3b9f649c758e355cff294c103a9a602094a569d643c294c11770d142c7f99a1463ac818568ab10660cc118913335c850d352c2144cc5298210a10aab9a2669e610b264304958ab8cf48ca53f551) (pk 8 18 0x18e428af9ee3c44dc35c858ef55caf9e61e6c4858c4115752c55c2154735c52d273f43f493881a76978978a3b2e28ec486b85f9d6215270b18fb51c939fa27651c3ad5705accb52c4ed5726e51d270918aaaf8abb52362392a3b122c61ae3ac93a8e2c6919fa3085b8819de3ac3ad2709daae36c31cf31471b675b122c61474bcdb0f333c959271d67e98228e157312a39d61ce938978309d602a93b5a7883dcc30f739c0eb51d372664ac40c214f74ed8912b0db0519ee73a7649c374bb8e73fc1ce75a46ab8958a38209ce33d233f55129440c55cf70f33f432eab9d60b551c1963bca50ef2be7baae14a36c55ceb3f4610cf06b9627985b820830aae7782e9893cc184eb0b188249c759fa5298224e0aaab8fd1276b4f16543f4214f31b936c2be49d6b1faa586d8939feab87e95718531)) (br 196 (br 168 (pk 7 13 0x3ccd71fe0f351c9e96a26e13a3f41372567b9e64f4b54ec40c9b96725649d471fe0db2561ee9e9e626e1e66d9fe9994a37a09998e40c2146189ba667b8d89334f4f32365291216e16e8587b95301ba6e8589b90b51c294c30b199f54cbf8e29b14f53305792e7d9e646ccd) (br 216 (pk 7 12 0x65c3dcb3b8644cc1889a6673455c1e6e187fa561deb383cdc34bc8fa66a983355710318b2d6718668ab9c6858fb4bc14a3347dac65acb692b3cc25eb189792b55ce751c4bc4bd930959d61764acb39ee44ce698355c0a53bc294f716b4bc3dcff54d3305286b8cf3f57312f7342d4b38caa56c98d78db0db3c47b893ae610a3dc6da56aba8e4c83cc3fd2f54d3d) (br 120 (pk 5 7 0x64ca513755c06a26e2d67394a75873a4e39214a725575b547) (br 252 (pk 8 14 0x25e13d3ccb591b21e1c93cc47d2f4cc3cc7e92b2260c12d4fb2d61fa9993126553044a5e51c225531c92564dc8f9312269989ead6af9610819e63f48d89392f6ac4ad6f23e1127d8af93716f3fc9790f4cc5bd6b0891b619525ceb0851b6818608851bb35662c35a44b465a89bb9a43c305334bc3224cad61ae2be6d9faa3ac618e11342ccd10b14a7d810a188f333452a662ce4bc89889ad66082dcfb0c73bc31c5bd2f3cc9586da2649c49ceb0c722611a6d844ceb5ac851ba0eb5b44926557) (br 228 (br 76 (pk 8 18 0xc88758f722636c32c58cdb4cded0f77d50086d9bf133226d1b6e133645ab07b9b6d782d4fd1d63dc66d336f43ac3fcf71b644c738999136dcd79bd74458cc9858ca565cd597f2ce1b69591365409ed58d9ac61fee88ab855cb52eed5b2a1163ac55cf72067d895ade0853ac2943f4ef36c36cf31ee10a9786d8ab9d67fa66a981045bb2a0694cd534dc32e5a84cd730c759d2f09312b5bcfd0491ab5cd5707996a14ab99671733f4abb7a1ed6ac29573133133346f6aa610a0493acf31ce4bc93ac6b6a8e18b0db64d5f07b96aa991b1537453d) (pk 8 16 0x4c41c52d53b0b742c59c58d373fd9506998214a7981d5374bc19a5aa167d83053b1ee31e4dcf307999a9783053b13735c698c19673ac89a169987f867c959fe19a529e618b2d52f2366cc55c568335953cc1fe5aa5e46da3079ade46cc304196a3acc59f643c2d452858557334334f707f87f9deaba160d32d471812e5a9fe6689b9ee1d63dca53cc2da7fa5e99aa60325b44cc850429d65f8618125950a55cc86cb9ada5a8999f6668b79ee19342c54d9f1734cc7da5e43c4cc5fceb2763ec8f92b08f0c14bc5cccd42c60c978f739d5751c62c2d593052adea993115f2a62be73a5e46d3d)) (pk 8 13 0x127264644978979f625eb5b2616a68d8315f1834dc0c4ff1674bc33497ac69991f0896ac2243bc4acff25e9991f5bc2c44bcef0fd18e214db0a515f5ac7d9d613631c7596d37410ab389896d3cc33e5a96d4bc4cccd2254709909954c225470895bd3d1370b3a7644c59d2f4cc0824c8b69fe2d69796a0c71044dceb24e44ca512f0db2641121aad60895ac4c4999fe0827984cd6d4bcb50fb12f1fe99899a6e52aa60893acab90f04b9372653309793232259c979275ac265ad0cf3f4b507e9f60db5cc9b9e60d74bcef0ef3fc2847d9d649ca551dbd)))))) (br 90 (pk 7 11 0x1547b8c714b3ac64d6d0a514614a9e98218354c3bc39d0b52c7b8b1a7ad885f861dc952c104c713b26e7b87bb5a3629eaa21471843fcf705531c6e8f18798f751c778a394b42c296a398349db10dd1e66085289198e26ec19671373dd5155c1d6a88a88104bf51ccf0a58819cea3820aa216739d3b020ae6798f735cfd) (pk 8 13 0xaa52d2f2ae0ba46c978c70f725ea3860d2f23630855d3b12b51cc1091a8e78ada28e0eb0e4a38759fe4bcc11c91843cd3d57c14b4dc7f9d631c4ac919e21d628c6d93d3044edb10f70e74ac9189d9feab830d3b46d5109b12f3046c47d8ab9b63627392f06148d4b16316f5dc58dad14b2c6978b38f112b184e70eb1463c436c9798267855c650b68ca58d2f0db10e819aea389583dcc30a136d3b12b39c1de6186199e055104e748d513f40fe9d8b695f3ac51cc70eb4dc31d3112325625642d4b14715f2a27ba761fe9b93155c5b433d274bc25e9da361b60db42c42db135c48c63889a5e3c5570638820824eccf1310f33dcd751c36c28e8587ba766baa27e8b6851d0b23675844d0b1475b4f111324e2da46ceb3041249192f1570bf51c97a161ce3dd276c414a7b87b9ae55c4dc6da36a885f84ec970bf3ad47093a8e788b381541901535c1aea3acea5b620f74ec91913544fd34485)))))))) (br 202 (br 90 (br 126 (pk 7 12 0x978345ad50c28e5fa6264448c39c679473dc97826c410813ccb10cf0b1095164f330416417e13a2ed2f164f302762f9ee4bcf3204d14243bc3dc9b1272fc3dc0aa209312544ecb307d8939d6a397e67898812ebc8849f65b52f13125e858978f749c81a8e16b1736652f09b3dd3b35c99) (br 96 (br 158 (pk 6 9 0x12f0253cc3cca39d60a562418cc48cf18931c3bca53cc991890c31de6983ccb728e2d6918a53ac0b271a4ea48779271275ac38c49cef4bcd9) (br 121 (pk 6 9 0xc6292c08c096f65c15e4699e17335c604a49c6638a38dd40c26c5294311a19e819a21321a68494928c26e7f881ada3225b49904d882bc86b84dc4512f5b4a191225e1fc40cd319509197524b1) (pk 8 17 0xa98c0a9214764c9396f50c50c7d8a99c6ab8618cb8d6b02344eb13728e312c090324eb58344eb0c749d5742c51c3ac57c2554764c938cb8e35bd43085b520eb254778e36dc57aae7f80e8990ef364b58b3aae0fb50c8f8a1ace216254e30dd25cff644206a392726e4ec6049396f0eb42d43085aceab84c44189b09b3fceb26442c43cdd5e409ec989702d1d693a921128496208592eab835a66286b78136919ae3452709198e326938b98c72d2524206619120b240ca38b707723430c89424cf059aae12e9987f94609b48d27364ef1271432daa383fc56cb1a4ea19475a4bc87f9530c350c9d8316b9a8e50d2714315b15b51ca1a4eb69b21c52462dc54cb331e09e20c09d4715b2f29181cc2ca466b8ef19e2466386f10461cbc8c3b2eb686794a93a92718a185796d3ec55c42d6310b4ecb69c61c66381642dc4d92a13630c50d6d224ff424879033752f))) (br 76 (br 108 (pk 7 13 0x1d65f885b223dc51c85923266256b7877976246938f70849bd5bc28cbb64449c3bd2307799e7f8738ff4c53d50c3fc9382ec951274f4d70d73bc8f88585d92733c8f0618d724e9e9660932cc3fc49cd715e15349ce71273bd2326c3bc0d4678b309554d272fc23439c5503973456ca1b22848678c4aee2163ed5b0653742ed915b52f) (br 110 (pk 6 12 0x1330ab9369d92b2b61367589d92f40c879490191576a44bc3ad23216a4b622062b65b4f325e13351c8784b9d64c5570eb1735b498a86cc85b84ccad936978399435bc0cb4bc7396e11e22473a864b826d4340d09) (br 117 (pk 7 10 0xbf26e49c2fd23216678848bf35c55c17e95a7615754c18493a8e7f8cb8e708d24eb3a46658cf8972062125884d8738a525c32cbb3dc08d16509644f304a9de352fc877973664848589961623fc6385d93733cf705964543) (pk 8 16 0x2060bf425230fe49c0c25990f10321ecca8624e2ec2b69e93617626d570a191f48c81a5e2fcc714314325e618a48d4aa6938a18959667f82487fa4663891a1e4c44bc074f70b23522c6a18ca13b56c91858a624d858d492fd0932c03252456ca3b32678cc94931c6c454c56d4928e67a1213d085ace3dda912f1eea4b621ce5b433c39d034c47fb32425430bf097a12678c70cf42d573bc39cad9430bf2dc3bcc30a32bc658184cb1362b650cb69867b8ff0bf0a514629240cbf3bc292678f716265a1212f3bc32c5fa121767f98e79825c939ee43c28e2dcad92336279a0625e2be54ccb9492b60a564cadada12e525b13cc3dc6253d1968190f1843bc4dcad96d1fe26e266a3a5e2ce56d6f12e2ecf70ad9e68190f02a87b8c76243dd2f57c27679ab69eb324c40ada8e7d9334bc19351d2f48c2c454cada6e2b69987ba923265bcbe827b1e3fd2f14948cf3424d7)))) (br 56 (br 108 (pk 7 14 0x12324e3fc7b8778ff33462442c59c479fe668669eea18738ff3129e8ad943073b6250c9b2f247c7157305b936a48d89a216648c7fa7a15b76448d3d085a4ea48858b79fe4f58915428ead9771ba3fd6d0b71773fc28d233352f) (pk 8 15 0x3fc08a7f87fa16216ecb12312b38718dd0c76c52f26232e1de858e71432c49e8f71371ee798b690f4bc1ae302c4a5e10218e978718f302718e979de9199aa487b92f15b51c51c9baae1fe37642ccd066abe97a8616e4bc58ae628655d6709d99ad88ab92f10b25ea3ada2b69e8b68b3a8e42c13b55c16e52aa61375bd470bb5b4f73cc51c5ccb69ae28ebb8c704f176002639ba978bb86390b2dc2eeb9943133326b69e62163cceb3342dc858a99e6082698e70cd3ad3d6242a62e6a39e615307f8caa19733cc57d0b33407eb98208638ef335434bc21c3fc9ba5e26e7983cd5f2160653cd37335d95a42943dcf30e31ee5b42162b67398e93a5e16d6c418e47831d2f3cd233354913d4c489)) (br 108 (pk 6 9 0xd42c61a9fe0dd0d466a1612e2869384f53b4ac06ab38b9a6606aa19fe3222ee26ccd0cd50d0b2dc0927387b8ef1f616e8599e1470d47b8ab9673fc3dcb75dc1fea18998b9a86c8ad22860a22550b3752f) (pk 8 17 0x49c7f9c604a3fc4ccafa167583fd910eb1c64bccd24e4c4810b3abe4dc294e714742c2ce2480c93739c2661aa16ab8216b384cd935b433c8596e718e0867ada2be9e842ccd0e33fc6b96e7787b86793d31c4dcb739c6ea5e2fe06a1a62dc605c1335973521d62dce09a951c1ba5a597352ab82497b066892b196912f55c634d487ba8e4bd530cd1ee352a9a76b9834d531ee276aba560352cc51d0b1d93026c5630a3ac603560476569332af9536ec1862487194a06a2081a8759661a69b99a7b851d6327606a7f8dd4bd431af1bb54c33412497a16ab84bd5364c50cc9ac6b68334a3b920eb0d5813620b7bb2cc8764497240d43fd9964d5f4f4f322458c20439c494bc2ccf307589206a93a1609212679869a163084cce289ea16798334b714a5ad2f6054901a8f73cc3bcb6a5e1330d40d54332c39cd30cf33455c3ec81a5e2daa19ba06533c094eb2c509)))))) (br 82 (br 126 (br 92 (pk 6 9 0x1de17e44ccf11331ceb1e213620678a5e27621c26cf70810618c22fc9d32c5bc264f12060aa13a58d6f09560481a86639ce0bf39cd7) (br 180 (pk 7 12 0x4b85212ead8578f724e1ceb1a861f61d6b386d8b1942a1bb209748cb790317e59c22c8192754c31cb3a86988b9895ace35c59ceb16758c13a7596350da909d0eb50c938b79032c62fcb3a8e24e97897835d6751ca71640b2ad82cae635a9889784b96f51da925633c6587586787789b4bcdb30509) (pk 8 16 0x36c2b4136c69635b461d7325615a5b495aae9d855cdb4c42c6b3863a561633c48fb9a1c55dd6d262a3839cf10e48ee6085bd2b173312ab9670fb58c8192f02a9b62c69799e1e217e4ac8f8c27384a90335d4704109b0d26d8eb0b3a76d8a86d480a4ad2e615aab839cdb15b2da9783acad1315cd6751c0029787597359c89a8608235cd48bf275991270679d62b640cd718440c1ed231861b60d249c49cfb35c58c999c6978b789197764c75ace608288ad3c5791570bb0955bc4bcaf9576a54304396325459ab612ab3814c955cc2ae4b84b8a31d62c93628e54d2b0569ee48c0d4f307d9de3827b9b66585cc771476a42622a8b226c0c4ad33c23c4d8bf0bf1366387249b0a71845f99e0552ec49cc725451c59c1769db22678228c2569321e63ac14c1444b9de04a2548f0308ee6587d89709716e31c9526cdb30509))) (br 96 (br 132 (pk 7 11 0x6592e0fe1643092a20c3ec618bb1967f84b89d8fb01320d2f33c11e32855d3b26c91828d3714e799e215a32c32d6712a7584bcb70a99474bc20c43a867791f03b80c8774bca19de4787f89d8a308f10e999de43ccb09518e12f1947599e13355c276ada5e778a49431f62acff21e4d9b613615733cfb04d9f650cdb21e286758a38a726e50c4dcb73ccd1) (br 180 (pk 7 13 0x334718a99b613354d570a19d638d6b038ca71b6a196b48c334678a72661033ecdb07fa861f6939c697854d970ef0fb65caf8a74dc36d430adb2e978639c619ab99e625e24e71843d433ac1c4f334454c0663890f24ea196b0cd051933206669de1ae718a1a4e978bb863a6650c54d371332861ae345373344cc3453728c1a26689b9ae979e6348af8ef1333cc36c669fe19a9b800c3518e9787f87da5e9390f0798e60d73cc5dd2f33438d271a549) (pk 8 14 0x1370ef00121ea995f2769791b0392622de9baae0eb54c3c5475b440c798ef21e0ba07226cbb20675a860971f6638a1a369e851875c3ed4733d2f0b723643cdb12f02b0d74bcc714644cf307d9034ec3ec9b2da1b67992722678836c770d73cc8986d91326ceb13728e57c779274f5890778d20d272466abe15f3ccb38ff24eb58b68ef24e5bc4cd931235ed2f0b58d22da97834a4e1270fb1e6bda5e5ac24e97b26a3ab60ef25c3bc639f61f6759230cf49c5b43c4759276249909f0ef1f63fd2f4dd575e41e26d8cd0759b61c666a8646c1ae66ad61b60cf49cef1ae22649ce34bc1de9989199a4f436c35ccd4dc1c666a5e09b4bd133cc14e4ccff13318e50d23015d2f19e2bc7f8c73ecdb06799a59c59d430cd5ac9e91b0db053334ff3ac28c5cd5704b9de4dd3313d25e638668a3a7a759133cc057334ff0ff18e91863a5e46c48c48c979f6939c62c86b8db23643c4bd2705d9b644ceb26549))) (br 120 (pk 8 15 0x624570572a6b395b26e132568569270b94ace71090eb16739c990c709b36cad48c18e6790903485cd03067aae7d93351c0d26eaa68481a88b16728c63823c5d18e678e72e5890a30613446382b6739a28495a1de0b6136678dd54c3bcb393755caf8644ef2bead828c998c73bd631731931ba59d572be1de266afab69d8738b395b33c63a4e4ca5e1466c436c765372e61a2ad85ec6126c274274aba6e56cb72640db1544d81c96e4caf22ee0db4ac6b53726426e97819e30932a993615f4ec32284a6e5e4b76241b62b67b85fd770bf39cc4a8e1ee51c99aa64cada798b693707f36c1fcb946c49c1de49d2f6244bc0fe66b1279897a361e649c899092b549) (br 102 (pk 8 14 0x3259d47342032ad85b8578fb3cc8d8e21f60cf3bc7596e46c2a6618711430354f40d4b1ada9980d56313755cfb3cd890cbace0e215e4cccb912a182cb1628ed4862ccb84be0b3cc23c3cc5b9127fa8607d912799570cb91297a6e28e1fe2ee978a3b46a198b07f942b3bb2645895a42fc38c7da5e09f54c4cc7da5e7991b0ef1471de79832c99a867f80dcef4bc0e527284072798ab8b7071872a19fe35c0e461a4e1de1c6938409f66f52f23607f9f69784ccfb0374bcf3236448e20592dc31c1021c9b638d2f2363264ccf314325e46c30c779e63081c4f32be2f631c59d332d697b02c4a925e433c79841a864ec9982c9a262509) (br 132 (pk 8 14 0x17e4e8799430e294e2e48785797e15e6e8721b64e83acff0eb48c56ce715f5ac1de6d9e60c8ab6778d4abe978aba4e28e1deb391f0db50c0ba35a9249db11549902a8ae1ba7f81a9ce3264eca9877ace077902a3af21de6789b87da8e54c64c9939c1765b83f9326ea5e11e3824a8b30831565c823cef10614e40cfb2645bc5bc990ca26c13a4c98e738988664f72ce6449790f264dd50c3dc75849cff25ea986e87d8ef0a33fc639b632e1944d9cea1996081a6254c57d2b36c6582cc3ad6336d430a9a564dc255431ad4c40c26db5214354c39c7593ac893279b120ef28c12e2a8a33cc0554eca497628c57a5e0cf3dc918a1879ab633d2f040c4b93273972638308e7050cc739c3fc5f9d61d630932204cb0010a19464d825c570a31a4550553cc25c558308d2204eb344ad) (br 78 (pk 8 14 0x196c48c490f5a4348c48ab9690451de2dc71b127982fcf33ac2dc2dcf339c24e7387f8e715335cf727a3ac712364486c4f305d5a4bc9a21571fe36ceb18e43c4bd0323609b36c2fd0321e3ac2dc2dc8939d892e43dc87832a0618e43c819ce1b62fc174b91121c4eb1c93443dc4bc998004f340c39cc757c39c6390324ead89380090336c5b4939a2a185f8004e73dd570e70e73dc1ec739b6073a4eab97e75b3202aa465f81b85f9d66b8778bf36c49c154eb39c48d0f18499) (pk 8 19 0x12a136276779b61466883fc5c9b60db2e4a306d92e332738b39ba49cc8932a186e8a19ce1323bca30179325f8174b94f4cb123276256678ff0971769b82854726e1324d97e0fec88cc8afb129e833cdb50cf31732b63264dc4f5332d62e6ab86ba5eaf8ad95328e28e97ada3bc2ec4dc6792e2767385cd99374b7a861436646ba4e26626456838cad15713356c375433ccaf06ea86132ab976448af86653b56c7243ace755c51c51d571a5790978cb25c15b26ce728cb90738aa0aa224ff12f6c43fc6592f1433cd890bb1c40d297a4eb49ee13638c6d840877972518578cf0b936c1b65c946a185a4810b21761de579127985c99617e0bf1fc9eabe3bc3cccb13b2be1ce93a5e1d63323acdb19937428c375b139d432650302647f2be524f346c48d0f))))))) (br 126 (br 188 (pk 7 13 0x5bc9988592323e5bd6312f12e33c1552349c2ae37ac996f36cd49ad12b59d311a9162262684d907596211f19356dc13426c9676f5090450b39b298836ded424c10eb16319e5c9e225648c859330251e26d8f712b1230134acdb0db42c42d5b10b59d931a906da6295885aceb7b921d63c449c2646d9674c4d90e71ae5c859d2316f2e436cb142599) (br 163 (pk 8 15 0xd4850c690c75cc14e34a5619e7d84ba16304eb0979c642c73a4e35c04a30c094d4b265bcdb05959d3112323e2ceb784b9670fb33c7784d8154db33cf74ec25c1e27da5e0c31a42fccf3dd270692e60d2b393335c67c42d3309d8e755c26677b265bcdb0c70ef4cd674c4d90c316333c24622ade1234ec611e204556c1eea195b33d270452b66b8326b3b52664eb0db3046a4114d90b39b2cca624c8b78739e21670953b0129f626677a620ef48c7883c58f2c67d99e04a246679d62ce3dc9793335cb912712e25e2fcb116f59c59c2fd2f0e0ab647c5f9312ce739b216f4bc939ae28625ead9670999de3dc57ae61311ccbf0bf4ac4ac09495a860f76a5675bc2d225eb7897aaed48b996f7049736d09) (br 161 (pk 8 15 0x1ec2563490b3ac39d2712b24e9888790b012ace1f6978ef0cf3dc2b633cb59ee2a656cb196b4bc25d671a53b0c31f62a67b82aace93828d912ce3bc93a6244cd90ef12f6c43dc114690ef1f62a67b96749c898c6a626c831c551b2cc93202536433cf70c33bc1de97873a16b18b38ef4c489864c253ac31d812e424eb58644e748c18e7b9e624610f32659cd48a99f6919b2978b7859d6f48caf8a995f3dc5cc999de15e166b98b7b522e6b18b796326d2f36d09) (pk 8 13 0x1232b4718129232e43659116f12368da9191424166738129de35cb39134c42ce6c8f724e958128d70250691c61ee99aae5fc30c6ec095cd1d97046913a978678d716749c33cf75acd90f10bb35c4c4d916b2465cb322ce2ae77823ce71b67b8778f709b36436ce74bc4ad274255b1310c307384a8592f0999a6919722b638c959a102536c42c91a661ee4cc8fb821732569d812972c88778d712b2ceb791324e1b63bc30ce724ee4a626c83bcc31e642c93ad20129361eeb992b36c3dc2626da664acf30b5a6697834ce70e736d2342553)))) (br 141 (pk 5 7 0x1c61ba6d86e93719e9d84492f27a2fa5ad532b608d0db57d2f524f3) (br 96 (br 132 (pk 8 14 0x52469897a4e2cea18998334fb16734d570579f636402cd350cef0ab8b7a86b3818c9b16e979ba2d62cec08bb3ac15326d5708f136136b584b88f302066cb96f2d63024da867f8c08524d726c55c5cd532925b857a863267f84b818aa6136ab8518b7136a384cd7350cef4bc8f9b62de326978b58b3a4e24e31d4302296e16e55d43374fb05ba5e6d82bcdd3c428e47d433ad2314319a13615e25d431666d86d98e17756cab8c715726636d4328e77851d310db28e919ae27667c6b86ed6b17666a6e1fe063166578319de1de5d9b631c4ccb19572de4dc266a4b0231cd74bcf3) (br 108 (pk 7 12 0x15314724eab875ab60ff24e97a9247c3fc1fe7da5e36d430c71433fc4ec2ed433bc8f8a612f24e3ac490d31ba308ee25e4ec4ecd71d61e53746986f3fc3fcbb08d286939c624649c35c938129c63bd2f4f44f44f5271673fc4f4a38af9493fc93ad6093a46b387d82e6a99f67f87f9333bcdb55d31) (br 76 (pk 6 10 0x1311fe1fe7787f8a3a164bcd721e1fe48d270b39ae0e65ac8f94336c114448a19362466b8db2ec5ac50d6749ceb030ad650c3eca1ade43cdd0c4ae63bc9789b24e4f4f1) (br 68 (pk 8 14 0x28e55c6053707fad6a48a48a39d642c18e7d9fe1764c5570410834c493ad6b384dc652ae012b767f87595742d430ff59c59d470918919de1de93a860fb56c0856751c42d375a42dc919270213fc286d696751c3cd376a419e35800a8e30c30ce30a18b73ec49ce33fc6b49193326e79a92668b5854ccd28e7989990b24651c93a929e8578a4a6631c4cc858af90b20c32e50c0dd475a465c5d8a755d2712731ce30bb03749c49c53aae28e286b4a6612e639de978a48918a49a93fd670e34bcdd) (pk 8 13 0x799fe69857cd335c104e321e3c448c066518c74bc1fe7daae1161a67d9e29381856b0cf28e28e919e249c1c6b58169e648d813ac3ac0b4bbaae1f6b5855ce30eb5dcff05b9b607b1f6939c69783e8fb2ae1f69187fa661864ccaba6e26655d2f3cccd0f11430af1ae97a4e0f627c54cff0d70b715e7d9373cc50caf87da4e9799a1769887d89b9a635c7193d1230af94338cff33428671a4e14219a93a5e43c711330db1c62ec28ea199a2a651d673fc64cb393d1c685804a6d8e33352f0fb49d8916454ca3848c14eb1a5ea184d95b0e359c4cd7351c1f6978645b73cd373345cc50ce3071a86918f33ac50d270c9936322a1957051936919272ce2467c5734c41c449c68c9799a718b590b3ac4dc979e623e3ec71838a1626e2664dccd3cc0043ed274bc5952569))))) (br 76 (br 120 (pk 7 13 0x75875a8e1d68584d8858a39ce7592736439cc70859b6678569090554ec9382aace918dd0e710936c2bc5d8a32c654ca392733c212a3a460026ea5e15b26c1f4a30553126d8dd0bf28e4dc4dcdb1ba758a398e15b36d093cc05533d3b0ef2163ed270db3cd3d) (br 108 (pk 8 14 0x13642c778f707309d9de5d9d61062fc679233fc3b2b3a4e0e63dc1cceb18e2ce938d21d648d09073abe2ce93a620614247f8a9a761fec487f87f0ff28c919de1de43c9992357c1cc9da1615b5ec48d5f216b789e8d5ab63bc51c0d291ab67d8a4a161ce9d8598a4a46a9a4e10924e55cad9533ec56c24e9ea467390f2ec5ecad891abe1f6859ba97839d6326643c1664bcad9ce6d8758ff1667b83bc6706115a4ace711eb3847a7a10b59c1f6ab99e31c42cef0e71f69790f2ec3dce68858ef1ee28e4bc7790f58c374216b599e7f81c58d4c5d91090ff765bd0738ef58c7f9091662ce6eb12b784095b1a948c234ef1fe3ec3fc3bccc877b62ada7a1fe7b89785699748d6749d43) (pk 7 12 0x15b1434c4758ee8979769185782ccaf5bc0ca1e92b2ecdb09195e15eb7891a4e2ecd716f057a5ec49ba14608d33cdb0db2ec7792707991a6b8b78a317625e2ecd742487822cdb08d1b65d87385f9ae15b18cdb0db2ecf31993221ee0a326ce70552ecdb50ceb0a30c4a5e8490f0690e750ceb37461))) (br 86 (pk 8 15 0x1691a42ce6983fcd350c26e699e62625d89b8cca869e86653b24e2ee7f9ee19e979121162fc34d43069aae778e71573dc979721e559c59d6b2ae1d6778b795f2ae1673262be4b858adea19fe286939ce0af96f56caba762562d69baa60f756c3dd5367c2ed913cc2ce758f348c28e3dcab9fe1a679850cd348cc70f308948d2f4241533cc918c742439c6d9230e74bcb93c40e729c39cfb1de2b63c4f74ec3bd3324e27611a989492122ce6995f07dbda93a462ee5243ed31127246b39fe1271fe7d845a7652431d3342c2de7d92b14749c2de3ec45a762ecdb1530a739c9388492e33c988b793d1ee448988e27f8318bb18d3ca2ded4ace1775bc33cbb6449ea461761f6b383fc98ade2ed9142d430711493fc1366d96b0328af3ed271a43fc458a98ff3ecb906f0bb3fc56c2cd430af2ec50cfb48d094bcd9) (br 196 (br 121 (pk 7 16 0xa39020c21634ccc584bd6320458d9102515328ec8a6e26e4bd7333464413612a8606351d2b0815cceb1ae4c5690c716934c758229a91a62ec348c20c29880953319751cab9c1352276352a3ae60c62ecb59f933212ec083ad4702558cabbb2704195a950c3921283196b57d3d3348904913325e66838bf219a19a9b8094614cc3fd2f6054901a88581a4454cceb524f10bb9663ac17e318e75a498834d532c509) (pk 8 12 0x16f13d49c0946681a9721ba6c8698eb262375093fc19e1287597219a0af094db4253b0cd0c72e43ac6e9b285818e5c9ce1d6286448b942c35c39cb93fc0943acbb877a86858bb85393350c55cc72927f99a1ce3b25c9e216639c204668d71ba7fa125b8308605a33341ce519b21475cc58d434243345d849c25364638858e71de3dc2bcc328c172788c72dccf13315f0c751cab9de3dc2ae7d8ab9de35cb70ab9f611e4cd493c57710928e5cc2dc779271cd58cc8812991425430f72129bad211e0aa7f8611e20d950d093752f)) (pk 7 10 0xdd3fcd90ff42436cb90b942c1e25c835cff424b71691121fe0aa939b229278825cd918e604154679e25c8bb85cad22241766d8f1375094bc16442c78a9216235c6a4d3424f315b1a64f433434c895a41466690b0ff15750c16666a8e42cf301b99a97a9227642c7f8dd14924e0e7124b31125dc15493ad23752f36471))))))))) (br 108 (br 96 (pk 7 12 0x16b07d19e3bc33d3109b898ade49d532a20fb1c69989955cff0ab9fe3bd2328c0fa478578e33fc91851851ae638c1ac21cff17349d0b02548d6b52c094a59091330b690e35a38a967fac21de52c33d3b10f0932ce5cd572c252cff1672c21dea4a4e1ae012936525272967185b9de0af3eccf0972a651c54d2710b10e0d721c8913a1c638899ad6a59feb68679270c33fc878ef4252f) (pk 8 13 0x16724e2667fada0e29884ca121464380d56d1321324ace72465f8f704da1648ccd00650b2960c25b446a620a33fd091bd625910389462da2dd0b19948ccd50c094b383e9092dc49cab96b0abaa6998b78bb99aa194b3fc2fca581c44396e3e83acb73352358438ca49d10b31c64cc0d553157266a38a986e93355c5db22b685b4352be8484cd5310b14328e67ada6684eccf0dd28c33cb71773fc50d230a301d48c5b8e31773fc7d057c2d55cbd85da8604aa49330dd52d6d07d99e48ccd5844ec5849181790b5252714b3fc1463e8a5a8e102374054d71768589396e14b374ff5b43bc2ecff0b748ccd1c52f)) (br 164 (br 151 (pk 7 12 0x304a50770193dc87831dc932e2967190f304304b10410391241ae4490f304c35b431c998528918859c63ccc70cf3dcd760439c718129420c7124b10cbada19e528678fb3bcc149c2ee48cd71773bc2da7999e1230d4b710a1e615b39ccb204588cb89b1fa0f351cef304034428c137509) (pk 8 17 0x24e2fc3e855c50d5149d6d2621ba1ee7ea121621ce18e718ef21e2dc1de69946388104bf19e27c2dca5aee2c411e659ce2966e8424412a2b58104e721e33c59ca59baa18a59de4c8b685b4999d6a58dd1120825889394b4256114b0b159c6794709d49c8f8fb0a5981262092939627184cd4b3bcc148c2fe7b852ceb0853dc265094dc1d65f899a125b54718d306296af8c1a8e3bd233cc13673857a6e26e678ef13728e3f4bf05f9473cc3ac6e8e350c658fd30c55c7e812d6b16b3cc5b4fd52c1ba39c71871ace2ec38d4b5b438c658719e6c09622963f4bf35c3ac35d4b30659c59ccf182142c0871aae9385f4c10eb0413044c9fa112185434c50b)) (br 76 (br 152 (pk 6 9 0x18e644214b11572fc35cfd0a199648c858a1a0630849c6253b246658c6891a96a1839c413f43f4b142419e518208228b258884a963bc424a58b694b16248d57374c1) (br 132 (pk 7 13 0x3f4bf0214519663ac5894b3fc146a18a596656c3fc2fcb71de75a7604dada50d4b14b3ad2332c32c5987b92b55cad8428e715b3bc59a8e1ee56c1ce77aae9b99e26e2fa5894b14b1532969b95b2da29673a8e26e51ca59fe28e1d62fa79a96919ae2ae26e16626c26ca350c286b6a967f86087396e19603a518d69fea1a7628e04139d4b48cdd) (pk 8 16 0x47ceb065aa62666b8a3937133544bf0a9aeea58a33cc18619673b321cd2c2cc9b1161724c8b120f33dc518358f735c6e8e210321c56cf70b333cfd0bf0dbb12e694b073a6ed4aa214660a761a95f42767b8e236255c9993715f51c08f664209ee28cc8a86c48a18a58b9b5ae69a9544196c49827f8658f713709b50cb09ce93861861ac20723f5a948c1bab382090b52c32cf718304152c42cc718f2ae30e959ee79812465093a8e678a59ae7e8bd860dc930e34260d2352d6128615754c6854b0c151ca1b2234664c3dd57060aaec8842ceb0613dc7f8c74cc0c76447baae2ae93a8e326645436256d))) (br 132 (br 96 (pk 7 11 0x7d1371fe34cf31de14735c10e698d73fc3ad2352c35ca58699fe1fe52c12e29c4e89b35d4717d4dcf32c44dc0dd4729611a7e89b8999ae6881bd4b28e2dc4dca399e77a5e0893fc12e7f9461364ec5b8224b73ec8190f4bcdd) (br 88 (pk 6 10 0x3ac4c4a18a1a466587f953055d8f5b5470ff50c57ca1a6e7986b8a394319673a5e1ce0d751ccf02090a75873a62c481962349b17e17e75a4610a7992f04bcf321412481344fd) (pk 8 17 0x9d14329cf71612ae0eb6b4698cf2ae7b9fe28619e598a33cc1ce9d97e0851a6798429310bf34cff52c2562da5f8599ee79a8e0e732c3cccf3f41041de438b32e6166ad8b9a8e1ce9b99e97865859a86166276678a54bc32c214bf16d17e599613cccd0b59960f7215430b71feb08b085f8f70753fc878fe06a584b74bcdd15f0a99eea196b0594bc28e2891a14613754c2cd433cc97b8220626651cf30f3286918a38f34bd6d09d0814ec55c2fd5f39c2dd27246073afa9d8dd4bc28c2a67b9e648c5b52f50d6112b05f14e26d3b09b51c518bf09994328e79a5e17e03275a467e9a212335c4cca18698cf4ecf714b2fc52c26d533342966b89d9ce1e6af8a5ada50c33435d7709733cef1ba9784b8958ef0dd4bc66aa60dd09466a865b8a38a99e60cd3cd431771262cd4b1a9133296032a3b820d33cca587799aa19616b4246c59812be32633dc12c21813bc52ce70e73446e8cf5b52f21489))) (br 96 (pk 4 5 0x1d63fc3fc3cd370abadaa39621035b52f) (pk 8 18 0x214a53dc9888599a2161335b4bf0b6a762661815ad433fcf70759761433bcff3358915718754c4ec5f9ce17e335235842d6af8b5b021d61fe5887787f8309734ecf729435c4ed4318e42c779371f63fccd1c418450d7706690acb95b07fae6c0aa20851058d0d715b4dc1fe38a8655c2bea18c6ab655cf71572c45fbb228652c0c2a1aa2d48d687f9ee2c450c2954b3356115139219e266a9b9a704276af8705ad54d8109baa2d48bf9731c94dc38d330c6ae61370d49994aa884cc8518ea39572fc13702d3fd53604b11a9199302a18165b116f604e09a954c15ca9933057b52a181c48508526ed4ae6a899a31ab08bb8dda760f733543066aaea3adac49e613b6b47f84ed5f17756ccd16f2961e639c858cf1f6adb022b615b6b4cd0cd55dd91432ee19e9d90317729666ac215f7e4635610a531c818a38e0aa6332b099a0a1b26a9b02c484ec2953354ca384eccd10b4cd575b52f)))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 135 279 (0x10000000040004100000000400000000000000000000000, 0x400010411000410010010000000000000000000000000) :=
  br 146 part1 part2

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 135 279 (0x10000000040004100000000000400000000000000000000, 0x400010411000410011010400000000000000000000000) :=
  br 127 (br 92 (br 114 (br 111 (pk 8 15 0x24e0a38c6a883dcc307f2aca5abe1861825596e16a4dc9b4cc266979370ab073aae9b9366d8598a32621891544cd7715f5a42ad31055946a3a7a0ee1571fc8314b27c3dca30832ad7303f8a720c51cab0218fe264519ce4d84189b2660c65183095656839cdb31c05c4d857d932de58cdb14b25c4bc4b8a32ac2243505b12f52c4583f95611609e5a8c71464d9320831fc22cab2b4c304d9b60c229cab3054312f0a318e15628d73112a18609890b79571732eea39b628ca5a864d86096e12f16352d4749cfb) (pk 8 16 0x1845d9372762464ed5111f2de0eb1ec850c349d470390795b4a88b724ea984dc9b07d986176b9a4ea589882fc854cc49c91a962461deb385da9609e5b9ae0fe10e4dc8f9360c21fcfb06126e569b6ab83ed3b23e51c1467d85da661764ccc30bb31c48c54caa860ada6185b4c33ec55428c874cd4b3bc43c559231f630c4ccc72dc48c7245ccc152c52cc749d2f0998ba1f61364f4972dc25c999461d61367b90f06116a4f52707b936b78a307727a47c970f712322c4b8a352c9912712758c1dc0fcab22c5195a2e64f49796f01952c4b87592f21422c284991865b830d8b28c1360c95a21e21eb794b4cc264a59f66382d4eb1f60b65192f1232be0c243c9388f92e52d730a32964d828cab2b4c330410639d6f02d88b264568999572de608c22be5a4bd8f70ad58cb785392f15f0634bcab4cc850b7ad61829984cc634bd4b36d43)) (br 96 (pk 8 13 0x286678c5030aa61365d87d9864a849d530b74ec0c64da8e14718c4d99631cbf05fa4e50c23c9b18a5185acbca4e2ae4d84798a30ca1a962c628c2b5431470694ec32c5daa610e1dc56a86679de18652c2ed371474ac181214a5a6e4d8ef09b24a24aa18a1a5e558ab9250b9abe09a2755326c13e9983da12176979de5f8a982d8bf55c50c4d92b17ea58c73ec879b61234bc879ae17628e0b6aa9f61423ec32d5f0cb1f625655a8e08b3ec314cb156a18c359c30ca98a39515ac18d5707f12b2d6a8a662ce4ac99abe1f625cc517750d4b03d87723c2663d87921c5d82985cc3309f4ad431fc19e9b8ab96f15f1fc08492a8ea189580f8794dd3313330c9b04fa8e0a14cc55d4301588e07e33aa64d9f611e28e4d85dc671fcab36c52c05b22c9b15a7d8db16d24e2dcc305585b46326c5b8ad3ec6ba6619612554c998c9836a665bd552964d81fcdb1963b8c69952b5434bcdf) (pk 8 16 0x1060bb184cb09d2dc14d2f0bb0c2a566f90f12e09b2566182d8df1d61d65590f28c21c10f029be1ce2852f2ec37c37d2f25c6107b0ee20c878b70419b61d673a8612e0b2418348ee6f825c614bc9d2642a630ca318e2ec6782746121e31c54cbb36c3ac1fc6192a2da5dc5cd5736c5bca312e1761763ed6716712e5181e56936d370cb13736d311770fb36d330a9a6e13631a6da861375a52b07918e3dd3357c1d6b3827c4baee7d836d430db4cc20cc19d61d67d9361936b52b51c5a455d37163326a383b8b493628e7d8cb50d2f37c20c26cb318625c25ceb21e0cb26c3dc1fc9b2ae1b6274c309b32d430b38ee1b6a39d628651cfb1672fe3269b96916757c0f25f59351d2b37c49c6f8971261625992f2466389b9512ece70f735d25))) (br 96 (br 132 (br 111 (pk 8 12 0x9f2ce14550c16c9b92b2dc286a298aa9854c9552c126629430a751ccd0c4a8e1963264d8b1a8ea19b607724c624950b9a9651d2718928ea183b96e031a4e0b65bae6286c484a8b9ad2a393618a28e938a5945326a195a9783ed431434ac31455d4352c31412a7da5618e0fe51d4326cdb0568953ec254c516e0430fc50c63045a86799361431dc1fc1fd4326cdb13730d2f25c0c67184595a32c186514bbabea58a59b614329c3cc5a54312752c9b1432c652ccb4bcab) (br 113 (br 95 (pk 5 9 0x2beaa9471471574ec7b0abb129383d8c3a7649c2aa99aae12ea2893a9224e1dc952dc554ab8428952dcb1) (pk 8 16 0x14b29c4ec3f94616f4ecaf1471d616f36d5714728ca58bb26c5241fc1fd9f4ec2d251a8e2922bd5749c1443f9272dc57c1dea9a76524a392716916932a072aaa66a187d8c49534ed5707728a55ca1816ca71764d854c710f65b9272c455c92864d53013514554f30c6b0a584aaaaeaf8b788f04c58957c624ef55d3b1254ac55c4ec9b51c32e5a4554b7a8e998a296928eb18aa94507f26d5750cdb18910e4acbf84da7650c50c554a18b74ed5713b29293854cdb0a9aae4da8e518a98bfa662c2a29571532ae7785195749ca1a964b8194010131b41c825c650a724e3e93624e2bcb713314325c578428af1b47105709d8ee938971891fc1f4b705912e7783782889715c3d8e25196a19b57ca38a394631251ccd0cd49c3bc93a960fa2be0c6a38d6a4e668f61431744581fc9730e28693816c7151ccd30cab)) (br 117 (pk 6 10 0x15728ca58a18ef2962963bca308708b26cb12d4878b383daae26cbf07d08f88f2ac5a94618a26cb1021cef0733153b28e11ebb8b12fccf0c523e2ee1ec588ab9de0c221451d2b23e52c9b2fcdb) (br 109 (pk 8 17 0x30c4f82d95e31c18c6399619e5dc65d4712f15e28ccb09f05128c5792a778a58a39431474cc9f1631a512f52d4703d8ee25452c7f55ca318e628b794b0288aec385cd2f08b54c478cf189306339430308cab7877953286a5aae28e52c14450d4b55c4705131c9b0aa8ee55ca9858c4d1462a627c3d8ee7784f84e9534bc0f6b08a299314554d2f19413e3b9de13e13a2c851945195433144eca989d95f2a61dd3329628c58ca98a33ec194cb8aba8ea191e18a1556253b07f54ca580c5530f304eaa6aba761614ec1455313352d2f3bc18e7d96f15355ca5a864d8b08a3a8613679a564b850cf329623c3cc9b1de1853ec1ac52d473bc31ccb09729631c9b4bcab0398ce55c5cd4b10e1f64bcc715725e1ec970872ec18428e7d8e62144380d92e31c9b000292a8e55d330850f62c655ca4899a964b84b976979de5f90f) (pk 6 10 0xfe0fe2bc18ca323c0de6581c95a458578a9aaa6943792a14322c22c6192a2889d8af1e609daa6999692ec5192e1331ec358ab89d1570374bc973ec4bcb497632c1764a9465f83ed37039aae3cca98bb4eccf))))) (br 180 (br 164 (pk 8 13 0xc18719be2a67d95f55c28edd86f8fb5bc5f5830fb59c5f4f2879335431530388f2668bf33e60d6b0694bc32ea998318f18f24e2d6cbb626841e5a94bc3ec878c0abe5fc58cb79335ac5bcb599f18e43c3ed2717317349c25d9737d2f6b42865ecb79271be97b7aa28978b721e1d64ccab826d3350cbd9275cc164a18a1a8a684dc836db13725adcd1332865adad65c2de779430df49cd087954723ed8832e3ca5e34665d43605c102ca8e286d6aa2aa8268a9a6e356b3826c5936c2ec6f89babe43c4dc49cfb334b3aae26e0df164db3cc31cab8b9a6614e37d9717701d8b26f90f50c65c31d735ec0f2718a19be93a5e15f37c5d90f13321e36ecb97b4bc54c9783b973164cd5ad95) (br 60 (br 151 (pk 7 15 0x38cb550c49c5ed371472e62b451c9b17332c19a328c715a32c4d9b615a7286d9de1be49c5ad6338d436542666f83ed531272c6718639dea1a4a2661f66d89b9433cc2dc36d43394334e314307131e71a4ea286f85ccdf1ca19a71a8618355c31d333bc2ec79cc79c60fb51cdf49d55) (pk 8 16 0xef1be67c3bc8f86fadec889bace4c418a6d8e30db50c7793163459d7d05bcdb0db59cdf0df02b872c8879b3e00259d8d4dc38c6f96f49c8f8bd8ef4cd9504daf6266778668a30df36d433946a40e59111f65479893ad61e749c87a86a28b78f38df49c67cc1a6e47c26c77a66aa85ad311731deaa8aaaa237619e6ecef1272ae59ce30713954348c334a8836d2554c1be92aee1cacf836d255f433e92b1a06699f54d3704b8f62fa66a86ca8a980a54326e47d9533ea28a297f0690971333bccd50dad1310ca9be32a75a86b3abe1f55dc136bb9636b4645bd2fa2eebd8999de57c6b45cd6b5141be4cc7d8db27c49d531572865cd7755415e38d671462ee58c26d3709f37cdb066a862a6b5af609999a5bd432ae7785f8af49c50d5f65547)) (br 52 (br 170 (pk 6 13 0x48c48cbba8655c5ad2726e668999372fc4dc879b616e1ca2de71a861b662c639573bc50d274bc31e938cf0ef0ab29c0f67797e0de3cc4dd33284cd0ef35c610e316b36cb38728e34bc38d271f425ed0893bba64525) (pk 8 14 0x5591f1574dc4cc26cdf17325c26cfb1ad2854304f0a39f64b9460ef07d92e568bb84d2854328e1cd2b450a6e668a89531f555c48cfb2fc50d2f04b96736c2be9586d8cd31260d373cc32e9b90f24eb5822c65ceb1f69b91f1a9262262afa66ab83ac668309be6283089599a0c25f96757c7786fa4ea389b839a66a6e9987597355c1569b83cc8b4ac23c2669b9366d9bea881f6cba6e3123bc93a8e97b0a1474ac37cafafe16f2ce6d8a321e34666c35acb9b659d5f50c2a250c9b9b60d64dcb983edf5614cd17325649c9b97eb583bc9b91f2ce2de65d4336c3bc6391f17e7289b865d5350c3ed6737c49ca196738d2f5144dc085431c903f25d5321e21e5184cceb2fc3ec48ccf9733ac284db1733bc6b84ccc313354ce3071aa65f8c187795f4cc938a9aae09f4cc2748554585334334dd866abe072c889988f9b633e36cb3abec2a8a13365c1c66f97d50c36c6f877927615454bd25)) (br 151 (pk 7 10 0x2dc22ccb17e18a266778cba866d83cc31cef5143bd4735c3069b97326626e4944dcb3a8a6285cd332dc196a3a4e09b5541944cc9b25c08464c9b51c3ec2bccb1333264dae6a19be15726cb98ef0ef0fb49d470a11cf2e693a8a2e65bcb18aa8b19675cca39be1a158c5ccdf0ab2e69286f9673ed2750ce3) (pk 8 14 0x49c3bc668669270db37d910df67cb386ed532ceafa6e1be49c64c6fa6e3263266f8ef24eb996751c37c38ca30c99d603326c26d7337cdb0db0eb51c29c9704d2d654ce30fb5cccd50c4dc15c3353321e5b8669830cd12e9990f31493837d3725643c3cc7586d9be6286fa4ea384ac8f85ac7b2c6c4a8e2561b69b96723ea9abe0870ab4dc13654d3736cdf1832e647cc5a66a8b0a0af51c26e7599e13354c32c538bf51c55c5f9733bccd075a6619a67c93a8e12750d5338c32ac489b9de5dc43c77aa62663ed4336c27c2dd532ce2a228e5cd4336cdf55451cb993713757c37c4f866aee57d7f025e273345186f9b643c38cb3abea184ad4713324eb98dd85b9c65f85cd2b2864dcdb12767cc1ad6a2838ca3098b923ec4b90f36c60cc8838aaa2e638d9517325628671b3a1cf54493b0a6683accd15338d23066b9259c3926d838c970db614cd54c3357757d25))))) (br 164 (br 76 (pk 8 13 0x1271962a6778a99233941dc458a99f66f85083498a49c0ee939961f619e54d613bc3ec1424aae6584e512335c30c5586296d28e7d9beb38284ef2e61426181e449d452aaa99be2be0f2919ae1f62d6156619365ccb09caa5852cdf16b5bc26cb5a6e1a51a55bd8903d9be5bd7751c1365098616f50c2ed370099367d89754c879b607921e6b85385083b94e3f8508abb2a1f6d28cf95534ac49361362665d84d95630cb70a2a8633e1835cd453ed2707994225c04c4ba8a629be14223e4dc6f8fe1f62acb70c332e9385181a98677850da510f35c778955842546b88272a5e12318c7785d8a9a4e24e7799e266266a992f21e6d81a4f335cbf) (br 44 (pk 8 14 0x17926630652c9b03b1233ec9997e07d32c99ae60cd3ec2e697af212f2ae5f850ae6999de2f214654d3321e2a65f8669f66d81a59b19f17949cc0b127183b832a862866585bd5326650ca88a8a964d8658fb15129655d430fb4cd7318938cdf0799b62ce50c9b86da6626e5d9d62a61234cd2f0cf2eeab8ababe1c628c38cb99d617751c75a661c6aba861e60955cceb2dccd21e2861d67d848d5738c55c71a5e9384ccaba862dc4dc1ed5f0b98e226d4336c2c655d4359c2ae66a4e2ae31c998319332dc93838a8638d2f37d951610f335c49ce309714b2e64c5430e349cdf0fb266758584df32a49c9babe43c1d643cdb10f35c25ed899a2e636cb385ddb137a6852f161334df5b454c9986da865ad5151449c3ad6b0db1733ad330f30793ec36c9737c12e4ccef09736c2c2779d61422545cccd0fb25cdf514c5) (br 52 (br 111 (pk 7 10 0x7d8939c62a624e3945d52c3aca3855855a66728b792726e54d453340fe3b83895a3145dcb79572a61caa38314eb0e54cca2a6e4d839499899a8a4d8a398a7d9b612e26c2aca714514213a24cc514526cfb0999f66b829cab38d2f) (pk 8 14 0x628a715a21e11e7d9621365185397e1f628c3ecbf3bc18c2aa3b942015584a70a12b42664797e0cf17e7d8a70fb48c2e6aaa660ca284c3133173266a18a2ac2759de6681423ead615550c54d374cc3acc30a1093314639f60ef54cbf21e6d87d95719f4bc998bd9571574cd231672c255c28ab38b39f6a193313351ceb12f0a71234bd870a328a1570bcaaa462aea39633ec2aac48ec8aaa4697af2939c608b4bc2dad0a660ef48c3cd2f31c879ae2462a635660d233ec26cb78919773343bd4b4cc1564d8a38919531564d9f631299a861f643c47d9f30610a1f66395721eb38568a133426cb98fb1c607e6ba9618926cbf5ac0826b8999421de2dc9383f8e2284e316b2b43bcbf4bce5)) (pk 8 14 0x60c104335772a6919f61ae38c54c9b0711c65b83ac713bca886d98a9986685b8a39d699822d5f2ae919e6196076758634eb59c334b385dd632de5ec5dd8351c3ad533ec2ee75a66a182d9531ad2a67d891a66b08af87f07718e22cb71ad21e4d87598a19638c7d8db15759c1d6cda961633adad1ec2b47283accd51c9f04d85f9c652ceb0ad2e62aa718b39ca918d696f50c59ca5a6e43d535ac35a4f832ccd1b635c545675dc52c49c5bd435dd5f12712e09e6d8fd86dabe7286696718d16755d4324e4cd951272864cd5554cdf0bb14e4cc48c799ae18e43c4cd7736c0415ccb08bf3ec9986b8bf48ce514b07d8fe9389388b55c5b53338c3ec3ed8d0f331c1fc9715a1421267db3e24e07f5554314b1954cc635435b57737d2f)))) (br 196 (pk 8 15 0x578db3eda51676142664b8de86f8d709b36da53ed371571370df31477927062aceb78b3b261c95cd576141f6b986face2f658d5f07dae6abb4aa3831dbd1be24e4eccd1571be634d29ca1373342fd570159b66fb0aa887284b92326e4bda53260bd9ae5cc51cbf1c6ab8735934cc26e538bf3accd0ef0bf39471871a5e93aaa28651c4ccd70fb1514ac18a4ba864bcdb21e16150d270450f611e5a818d3b04f3bc54c9b07709b1b4cf18a31cbf0b521e1f64d8bf0cb176629460c324e2eca117e4a81b89b8e618e428bb0ef11e2864d9560771a42ec7789b54cbf36ceb06121e1b64bc9716a07d3bc6d91e0351dc4394e16b1f647cdb28449c16c610530c2509612542549b39451ca1830d670a9a8e7d92a062aa618ea3a560e51a54309b4dc26c4585084d8fea99f618a4b850c9b936559b61f6326a984daaa1f63145cca999326d470c2aa6326aaa660ee2c6ca8b589b2c2d295550d2f37c99) (br 188 (br 76 (pk 7 12 0xfb1ca0be6f9510eb15f37d2b0c54ec3946fa4e0a31a47794b12335c1363d9ca2ce6f8aa834a966db360f34cc4cd7f25659c32ac98b1a4e5bd2513312b52d5f0d71ca91aee053ad6728df1230ef32c4d94624649c951b6618b684b9de49c26c51c3ec973144ccb70ab1830b72ceb99473ed2737d2f) (br 52 (pk 8 15 0x26631434aa8877861aa2ce8bbafe33ab69553cc5b418699aa226637cc50df2e62fc95a4eb5830ce31de2c63bd270a715a3144f8bf1362fe64d773ac35c4589f09b36c3ed6737d250fb13e1d61ca615335dd57099b0a1331dd4b055a564cc9bad61d65ec9b9335fc18438da50e349d611372eeab84cce3025d514ccdf2ae49d25137072b3e99aaaaf82fcdb0bf394394d71c61d6778759e62de15f3345ecafa9659cb785cceb49d6b16b0f35557f16f2ce1d6939a95843bc3bd271d692b5a19a2ce554eb0ef0ab29675ac20d725cf366d3b16b1ae55c55d510bf2960fb5dd5739435cab8b7a661ae24e71a96aa92548c17e518f31860499f6628c736c02a4b81b98a2dc3bcaa98e6b8478ef0538fe28c9d855a8e0c62acc787da8e5bc3bd3b2ce5cd4507917e4ed5749ce31a509315eab89996e2ce2ae52cfb15728e71ada2ce2e62e667d4b28e16e2bd573ed2737d2f) (pk 8 15 0x2cea2814aaa2764ad4b072a96918b997f09b17349ce50eb26652d5516b544262dd858d6b17b2c6929d6a3b5a18e14515528a9284d8af93b5b55749c5b9c60fe26c629b61231f628e4599629649ca394e2fc51c458db26c29cc5065872569d612e266584ab8db26c12e7194e03f49c36d5f2b4e52c43cc6d82fccb1b67585b9573942ae4d84d8df5445cc6f8e549c6b4ab9dea386b8ab9ca9193e2ae1f624eb1a4a157314a8a664ac266a89e62624cca5abe1ae395235dc3cc22cbb19618e1e62784dada2dcd70a5849a66628c736c15552c62d7314b51cb38a3ac6155316156b9a96c987798f2ae6952349ce307d96d24ea3838d6d52c49c9b94712e18e2dd7316d4cd5537d2f))) (pk 8 14 0x24651c1a461861a464bcd707da8e0d2a18c31434bcdb21e0ef59c51864cc506f254731931461de5f996286638c3826ccb2fcd290a2a626c18ccb1373bcbb1731de51c3bcfb286a584ed3308549428e509251463d84d8b99470873bc296439365faa66d8508519962966d9867587d8a89ae23c14cb723e2767780d26da6e47c9b0770c729636ca10c329c15336ca5ae629643cc326d430a5872296a980e5534ec4a9a558405e5386185d94654cab9de2ae5b83ec950db28430ca70774dd434bce51730953ec6d81a4b18c352c25c5b8bfb262cece96154d2b026d8554455d5f4dc28461845a9659c2de2ce618972e6a299554d430652562e63f81959550c52c854db12a6284a9570db50c9b51c14e3f82f8a114759c4b98a2665b81fca118a29c658a994726d434bcdf)))))) (br 114 (br 76 (br 168 (pk 6 11 0x519371ee246b389b8db0f71561565aca589b30c4f4a598e1865d8db4ccdf0b98f71cc51d2712e6a448d3d0dd1362aca58a39b66f8938919ce30c2e6619ee24eb386f96f36ca5830dd14f56b1774cd43) (br 48 (pk 7 14 0x36c9199e2da186af92737c23e6185d899986778a394914948ca98a4a9693a5e2f636c758239361d67d899899a7a26cab0750fb16c3bcab2bc584a59160af23c45822c8f224b989b3742cc4d8478414bc0be4d9ee5a8b08dd25c87830c950b33dc26cdb33d43) (br 60 (pk 7 10 0x9992331c36c5992333c2760d29199e26648c8789d9232ecd7099a466396e28e0db31d5f0349534ccb714b49cdf0ab034ae66d8b388512e52ceb0e71675dd4716b1462aeb393d2de52d23075aee14936c75aa667a8603b94622c878df2dc0c62dcab1552862aa9e94b15a9198e0fe6d86d84f4ef64c35d232ed2f) (pk 8 15 0x55c1561566fa7a36caba6634a5bc678005932de25cc31ab32610a75ace16f004004bba669e83d89983aade619b6a18938bb864c192665bcc30f71d65aa86a58002619894cc5dcfb1331ba3acbb8b7ace2ce5dcc70bd98667a862865dc6b8cf55d47001000aae1272cd4333d3b01901914633c59cc327a16f30d4b50d23167127554ab947029cb7554a39571573bd331571b69d85d93317730c638b98c749d4b1332ae1dea5a4601917b0014cd775844cd550dd2465dcb6a9600189c2dd7714b48cc750d2f093aaa0ef5553308506749d430c32663ec37c6790a18693a8e0bb35c55ccf4ec4bc50d3d48db1)))) (br 188 (pk 6 11 0x3484f9bf1ce246bb86d898abe48c6789f0db39c4cd772b479030a8e1c6a88b996d0a38ad4cc1ece357c7937c57c1cee698b2be16f66caf9774ccb714b37d61) (br 60 (br 180 (pk 7 13 0x25cc705d13305cd6b31d432152f0b9877aaa99816c5d48c2fd531232147185a8779f60f719aa9877a5e5dd3355c48c7d84299e2663eccd50cb705d9de2664dc4ccef55c4cc7d8b596658c58c5982aa6e5f44bc0fd3703f1759528a6685399ea195a0ba286b5866a6618e5ac3353313355cad57c3ec5553313326ea98bb96717736c29c6da5e28e3ec5ccdb15612f7d4ca95a6684282b55336ccf50c54c15a66a660c72b466867a6e59cdb57cdf) (pk 8 13 0x539330ab07319ea194626628ea192f0ef08b2eeab8538fb50caf99a33cad0c712f50c2da638bb4cc4cd5f37c48c6789181c5233ec2decf8cd4cc1f6b38b999aa18538fb0d74cd612dc0c71732ecb74cc2ec4b9f606717643cb70b73345ac52cef31c5acbf48c16642848c4516f1f4538971c63ecb73752f05148b19ea18b707d246af85dc3accf0eb31d4325e5387794328a9995a0d21f666861dc7296b6863a4e13316cb7127033a5eb69761b698854d4314738ccf02e8584fb4cc7196e0c73ed4313652cdd0cf0e70295dcc713138d5f37d49)) (br 52 (pk 8 13 0x1124cc2152f1f60fa3ecdf04f6242b459c22c52d6f306a4ad616f524fb1870892b416661ad62de49cfb10f08b1f6a99630fb555894bc3061c6a58db1453354324e24e5dd2f0a4abe02a3ed53624df60431a43d8110a0fb50cab819cc31434cd492b4156508851270c3634ab933624df184186448bb851d4319330a99b126faa20669125682782795a21430ccd5ac186af885051df528a56847b1266a6612e0bbbea514ad3341425698e19a5b9f60db2143125699a15a3356b04096e0a995a66a8612e50d893ed5702ea860c74ccef051b1667cc085bb0ac482fc8114328a6682854312e6395a10219aa190a9784c43ed77674c897d0569860e30fccd54c334b709b933675510cd2ce18671866aa60d73dc66a661026dabe0810812b4a2a869784c4312c662cde82299a0ba335331cd6158937d69) (br 164 (pk 8 13 0xfb48c6787d94b30c38c48c759f620ccd11f15738c55ca582fd332144ccc73bc43ca58a59461461c6578b333437452cab31d431672a652c668bf10a31d274bc48c20d330c749c3ad571831274bc22d4b14625e52c428e731c678a58eb19e66a865681bc6e9163565589b0b08b631c51a961ba26c4bcab0cd52ce30e32ec186a99430b09866e8a195699893863a867d9be17638c07263a860cd31cef24e1763881c81fc390aa6687184d8fb31c0fcbb1c4df08517e5b81283099a18e07223ca299a9989788703933457cdb37cad284214176568fe26c0c71b4ad00694e428720fe33c284c712e0ba1c4cd00d1865186696e072428fb14b03a986918518b73ed2f604b1) (br 111 (pk 7 11 0xf75a46e82cc8322c2d2978951465584a8459ee28c9b08b1362ac30c66a4e0fe156a1a5e718978a899a2a235c57d3730c15f4dcc30a731c7b05198631c9b03f98631230cc18a331c18d2f2ad3306192f4ccbb05588b0f72d426ca330c26c26cc331c1467199a2ed4b0998a315e54c5dcc750c0af4bccd49cfb) (pk 8 15 0x1f69182b81a96a678579332966186193313b3ec4dc833340fc38d272663dc49cab1271272ac8b1232bca58a30b49860a70fceb1460329984189d95e7d84f8af284cd13d14652c52d330c339c1625994228e7d98e186284114ab33c1840327d9776644dc3ed435a42867d820a46286af98e33d572b4584ab86394728a4eca59615b42ec2b4b314b38c91838c8f30c63a4e15e4cc568a30c308f3ec5199a2ee2969198ea18a3899a761934cc3ed470bb99aab9de2d628e7d84798631d2718b15e2ee9990f1460fb5ec518bba666685593331d436242a6998a293b5b455d4b19321e28ca58998fb33463a86d487d899aa626eab8518508c302d9866e8579f66685ad331862d44ccab31d435a52f))))))) (br 98 (br 76 (br 78 (pk 8 16 0xe65b8a315616e4eca192b2a628ccb13726650c959662a62e64dca1a5e286b38c9897494db0770cb4ac6648307350c50cb30bf30ce7052d3b0a3106998ee6b89b82087b8ee2ae4183b8f24accb051a7629c478518db1cc2fc9b9731962e69da960f632cbb3cc0f23dc1dca31cc4b94b0e71865252750c18424e1a8f21967b8a30409062a63b97e0a711e5f8731532ec54c9736d253ac2969180ad511767987396e25c2a2a589750c39d270e70739b64b8bb0e749d251254bcc721e0b60ee4190f12b0ee3c8348a9a5e0c74bd6706117e0bf0d4971672a65da4a43cdb15329616e47c9b9450b3996c2aae1976143dca4b4a25c25cc70a31735ed4b4bc1b631c6516f29695a866ea121f60be3c897028d2f32c1e4fb1b736c0f2658fb31c6502fa5e13150d6f0db2864cc4cca19494bd891dc5146183b94631c1fc518c71e43ac296e28f20c254cdb07728c31c634db146c4aa21ee28cb74acdf) (br 48 (br 111 (pk 8 12 0x7987b8871cc3d8508e736c36c6304da864ac26c959ba618738a12ec04e758a59e62cc2cd3309b16614b26d770b339d471b10db1fc75933027a8609e99b52425531e42e62c2958c4a6e086739b63dc4ac9b8f730c9712b1854dca184ddf362432c1e4b351c30ac49f60131dc9728c36c798c30fb2ec4d865897166ab81fc0700725c30c5d89b28533003ace00e3ed9312e5186d94707f01312e51a9628e2daa5a66c281bca30a200e30c1fd671966e8a994339c28c6192e0ee254a15152f) (pk 8 12 0x26e39c21212b54cc336d43051c7b36d250d70cf0771ce54cdb50c286098b09569780984dcdb50cc33dc06764c1a4ab06507b3bc9592e6d84d93716630e5f815d9308752ccb09750cdd09592e27650c4dc7b16f54c54c59937286979ba0274dc9795309ba5e4b9ae7b8a986e9866241ec1ecbf15630cf30a39b692854c21186659d643ca305994e1f64387b8b38f732c514a99234949790f39c25c4241d673a76928109e621243d2f36c28ca990f35cbb)) (br 60 (br 111 (pk 7 12 0x59c58cdb24e4ac32c39cdb2cea1875813a4e04e958569e6a58a58770f75fd331a51a34c4146e2b262567582b5a50cf24e3ec2cd7f5cc31cd70fb2feb3aee0ca1f64d8418b34ace751c1b6a18bea6e2964c436d096340d47d81a9762866d8fe17f2963b82963bace228208ea7587cd2b06335c5446da929980d4988ee18ca354c3ecbe8a12124dc5cc8496751c52c255a950c32c254fb5252f) (pk 8 14 0x2a639cdb07f25e10218c54c773ac0fcab3dc3ac50d2b0774cc2be2786da66b789986e806ad6a1a962864b8988659d61de67a4e15a32cb585baa20e759d4309594339c6e8a19de35d4b48c1b63985fd7717f1ec7da967989186d92e1d693a4a1ba36c0d491ade25c1421ba960dd32d7f24e9798e1ba2469781ec97897a9625cdb07712f1cc1ec9702b144dd4244bc0d4289ba0ee4b9273dc8783d8a183b996a592712e759462964ec26c56843ae62cc77aa635212b31ca8a461675e4778b34ec8782fa759534ed2539c2a67b9ae14510f21292aa628cdb00fd9336c43ce74bcbb)) (pk 6 9 0x43c1bca318e07f1cc878c7087afa5d8524a18bf4bc9736c43c9389714731ccf04f09b2544acdb17614554c32ca19674bc51d8928c18e6d8a594728c4a9f618e36c1d52b25cdf)))) (br 132 (pk 8 14 0x13328e29651d771ab16751c196b5a965252f0bbaae57c65ca3aa62864c46b5731575dc2a66d8bb9be3924dcdd4bc77714346b98beb8a328a58a3aee0b75ddc517f2d61d6a1aa6958af98d0dd5bc3bc4b8bb1333355306694b12e6ea5e15750c50d2f37c4cc5ed432a6bb81ed23266336a183492352c2ce758759de0b31ed9b4ec5ec998b3a864ec37c65a9648d2f2eed2ac22ae12ebb96919e17732c25d533ac29625d770fb28652d2f0830a332c7582ec659ee4bd8d54cdf2b42a625ca59ba0cb1ec695770c38b71ee17ea585995e09e6385b92e6ea5eb08418a999e56a8a28651c26e99b5a043d531dcc094631c0d4a987b25c51c4cd532d2668a99766d89194705d996a99d61830ee2b425e7daae57d371834ac32260cb38c196768c25dad1ad5bd5325ea187d8ad0fb1d64d92b51cdf4943cc51cfb0f252c63828d9314b614055253341ee9292e0a2a563c89706d18e25cad3acb1) (br 164 (pk 8 15 0xca03948da51236741d699825c790614c4df71435c1421c9be3ac1d691b4a1233ec4cceb06d0c216d5dc68c99a623c9bee2ae60611c418458b8ac483acb105d9f61236c5330b712714617649cb73ec999d643c3ec939432d61574bd3312f52c52d6f1b12ce67da50d288aaf9be3c832e2966b53348c6c4266d8a4697806a8a3c99a0452ec7993312f2ee514084348a596f133694af8f2d489785dd2f1e5672fa6f825e4a8f20f2a299a43c615841026f87996b18e1d6998e28e2abe28ebc9be3c8998c72c4604604308722463c945334ad) (br 180 (pk 8 14 0x6d8df0df0619be31cdb2ce25666abe0779b6a1aae0b212f4cc791e51ab1e4eb21e17e1e637ca10509022c8d99ab18b3224bd332de3c99aa9804843c6faa63c87b8998f2d48154bf0eb1be36ca11530814acb98b20f60cb3bc6f8f354c793355106fa860f23023026f9ee59c4dd5757c16425c4ad9f15a5cc26e6d86dace988f20b22842e6c899f306286b38f27590f54c54c2a63c87bb9a664e0bcaa8b1a167186af84dc7955c4c42b4cf8a1b522ce988f243c30633ab38f26a4eb54d7d0770b9a5e3c850c79764e081ee3ca8637c155910a18f24dd2f1432d618e978369bede95a0b216ec884099a0db21ea98a9a5e3ca4aa280a6b382053308137d3723e10204554ccd4ac7106f8999370811147352b334711a4102368c712f0c254c59c9baae514cd2b585) (pk 8 14 0x2664945fc9da8a13aa586f82295a3089283b8b70bf93725649d9d35a9299a1ce6faa22a233a5dd472764c42eea385dd4b19d51d2f2764c57313b0df39cbba562c6336b5899aae0c755ce700fce751cdf17728e4dcb39230cd4ed2f2b449c31c3cc6599a97875a461573ac4ccbb0a725e37eab99a9dac22e64cc798799570cb39c9795a1dd1aecd8e70c719a14e34a7daee97ac2a282b4e71314dc3ac3acb3893ac65bd77066ac60df24eb196f5dc37d316b4be8bbadaa3864d3b09d4ac1ce75b1aa2839ceb2ee48d5149479))))) (br 110 (br 76 (br 168 (pk 7 11 0xc250c4b85f8cb286a589994b14b50cc721e26652cdf0f328617e55ca192e18632ca1b265bc4cca192b37c4cc61831c795e5ed5144ac5dd3328631226c5b89594313b1cca5996758624cb19e6f86f93318948c5dcc4a86638659430a31b62fc9d12b28628c4e9be1ae63986d286d8730c352c2fca596a0e2ab83cd332f27b87b83cc290a36252b17952c30d3337c4cc36d5731d85) (br 48 (pk 7 11 0x16a37c52ceb32c37cc30c34243dc0e728cc31966f8eb02fb122661469d92b063256a59ee0ea7596a4d826e2da28ec4a566f98612b37cb50df4bc7f21e1be0c65783587128c104eb13643c654b384b94631a2dea2847a6628cdf03b1162ceb9823d6758425d2b3ac879862625cc21c9b0a330c30c758f7624b50f733d43) (br 60 (pk 7 13 0x16610e2ccb512321e6385f9090f72d4758659be0e732c5552f31c9b0cf12f31c7f05fa664ac525230a29d69d8999932122567b90f0f721eb78970cf37d530b51462a67b90f12e37c32cc74bcb717313628c2dc458bd96f2ae52caf146848b994713652ceb0148c622c4d9be43c2ce95851a9610a37ca5ae625c2143dd771cea38658b30295852f14726cc701488a1a4a990f33d43) (pk 8 14 0x5e52f0973dc5f83f9792f650d4b0e70710631645b9462664ac2cd43195256b789715f52cf70f32661865b8658b350c7b84d85989b50cc71552f618ea1a969785b97ecc82ccf717e0cb01d2f09b0b321c518e60c74bc5f92e0f757c32caaa86a5a1218e08243c25cc71ee18e6d94b50c3dc3dc970871ee6f96e25e4ac4cc6d895a96af8918a58db57c52c9b99319159d7306183244a860014bcb717ecc8098c716721eb98a9a5618e448c686d8e243c50cc70319b661abe1b6224978df12f31c7f03b89e2244bc871ee28cb717e8493a07f31c4cc9b8cf0df54c9b185292292e496e0573ac4cca194b31c4bcdf1740024d833cdf4dc0f600a661470d439c6394600267a860df50c2fd332dc52c0054348c0cb004639360b3064ab9232dc6ac32d7f50d2f6641062cd3b256292918aba661ce5185187b996a98038a99969785f9530f71d628ccb0a34bc6f9361fc28c2dd2b0a326d4342485)))) (br 176 (br 164 (pk 6 11 0x2862dc50c50c5b8f26682fe3ed332dca1a1216e50cc705f96e266578b394b3ac00e3c98931c32e97855c8f2dca198933523031cc348d5f0cd2c450cb38b70b72bc196409be1966381a80aada668d098d57d45) (pk 8 14 0x2dc6f879a5648c1c6a2866af618e33431c66b4ab6a5e1f6061146668979be6187d98e1621be6199ea18a9861a5e2f62de07255c4cd7b4ed550cb0b515e28c4b9ce1f61560a2618fb4cd2f5146342cd7b54cb717f0e74ec2fd4513354c114388a99d652c39d4518e658619beaf84bc7114b2ae5191385baf62ce518758759be28cc318d0fb3ac59ca332c3ec59ca331da50a30295cc37c4bca320437c59ca330c4bcc75143ec51aaa2f6a9a868489d863a5e2f60c6cb828afe2ac37cfb1c62661ee31c6955425c7b82e665a12578519d625e2aa3c96a15712f51479157424cd4ec13c5bd3b48cb719f1571573353b0cb1096154b57d7906184799aa18678639f662cb6b321ee18555c64cbdaaa5a8734b728c0ae5b9d619a0db3acbd8a319ad285a97b5554342589)) (br 196 (pk 8 16 0xeb04091e668cf21e31c10238abe2fc2fc6696e256183204b7095902a8b0a0e350c205515544dc7189b9f61461860e22bcb73347b90f0cd31c16a5190aa18334630af99a6181eca996a16e75818cb5334853cc10a5b85dccd1462c6764b6ace6184d98e16e05d50cc305399a758fb4dc30c63a566f8a186196e1ae7b83eccd16e1c61362ad4330cdf21e24663a5e4482e8df0712aac086f8a996e302aaad2348694850892aa06ad299a32e554df12315534a668aa8c69574bcdf21e308428918cbb2a34aaa99a0a148cc721e2a6554334c1a6e6fb021436b450c33489695515243925f8518388b7335430f708555c2767baaa04f2d464ceb146a985b943334cb13728e0ca26d434bc21450ccb04195f50ccd0cb0c350d2f37d09) (br 66 (pk 8 13 0xc712b334678318668f627cf30f32565b85184f99a1be67a8617350d2306393618e4dcb70c750d2f0b716f21ea18a1a8e13318e43d434bc3cc51cdf16721ea18a9abe26637c2dd974bd45075a662661534ccf317f0f34dc54d3337d5115116766c37ce70f354d5f1334bd855a4154204538891fc694458a70a7224b703fb5a515d91331b14bd9d03b8a72dc2a69997e13650ca39967581f4b714332c26c4ccb7099ae6a18a2ad29798e43c2eeb39530a99e69b86ba662ce33ad2a8e156156a187196e31c136a1996979bea487180d9772fc2cccd079079073a76ab891a9254cb703ca764d99612b2dcdf0a49961574cca996e9782d4811531c4296d29450712dea9a560f24d8408a98e20b71e42dca369436271aaa6688950d09) (br 56 (br 188 (pk 6 9 0xcd296276a889d8970c71964d81493b5cd5509799a19a998c7514012668c713725e6f857e096559d09b98512f514aa96e1be52d5f42461469) (br 132 (pk 8 15 0x54cbb85aade4bca595721e2aa102a990f30c70c99957334554c719514b514d2817c7193b51465da57343349991f555b106fae664cb789d844a5eb18b196f59c334b3aae32ae2828c658c758da56741026183c98e15e33463a5e2e60f27192b13665af613b25e262b389da8a0aec2aae19501562c5cc8312f4cc98b8a362a2865b0aa983996f157053266a199a2ae4b8df0cb59d552dc19ace82dd431972bc52ceb21e0ca26ca298e6582e8b4957334658c737d5f) (pk 8 14 0x1ee3189796e1e612a0c25b43ba5e6f9861622563ecaf031a5e5b8178518c628e3b9866687d851cdf4ac2dd231434bcc713723e4cc5dccba5e097aaa65c47d7350c21eaaaf6ca89791f0594cc5aca18a1bb2ca9bd0b9aa6e6a8a1575458506391238c26e668659d616f196a19be1be5bcc326643d530970578f20c323c8933431c204590c71e4df51c4dc54c6d96750d57063a620c730c51d373346d861aceaf8a989986da8eaf80b21b9be2c636d335458567569))) (pk 8 16 0x9bb3a6184ac7f18518eaf9be4bc19c4dc9f14726e4587d98ea181984593730c734af8a4a662a29593b1dc30d2f137134b7050c395240cece8c7224a105b8aa3482dc970a70458e6659d643c28c48cb719d4bcc70bf14332c5549d83ec554cc3ac99a6e266979432560893ed7312e5b99a13354c00497a8600259d5f1472ce4bd4916d2bebc8cb8639534cc9b8a9a86d885b463a664dca595115350d5537c790df25e18e0ee6681892e03150c4bd49674b70a325e5f82fd4b09598e28a554af9866f85ecfb1861beaf828d9d0a331c2de6196e55543334894243341fca189b09b2fc790a19be4bc8789794333428c4d97e448c219d5e432ceb21e16e07703f224b70b7302cea920116c579334b1)))))) (br 132 (br 111 (pk 7 14 0xbb8b495aa38b19c60fe51c38d5752c9585196914b38c618cb54c296bb8c99460392b468c89d9708f6ac54d6f1c423d890b7aa6928a3989555691691126383ec658db54d5750c524a18cb8aba86a983ecaba867984b986292558928a34acb7095a9651c9b89b92b0ad50ca9838b120f7674b3937494c2ad210632d5709731d5f) (br 109 (pk 6 10 0xc309525c38cab1061462accb0f32cc1c4538e316f2cc5a4ab8c732c79051996266538659535dc3f851966588558b4a861eca98c30832c41c63c8c729c20ccb57c28c578b30bb20c2bc97079966166978cb1e4ef) (br 119 (br 60 (pk 7 11 0xce850d531c4b0854d3709f0b754cbbaae0af224718bb95313e56a862762dc638bb4bc50c9d996ca8a982cd534cc15eca8cb55c54ca3aee13757c4cd535a52515728e4cc5dc538b3196cb89d9332fc196e09c6266b0aaa25e29651ca192f4cda5) (pk 8 15 0x7d83b96e28628c5788b16152c9998614722c4b851c9da4a419c60972dc25c419764a849ca30a33ec5a8998b514c719661552a69d8a98e350c15d2f14b2ec50c60c5da5e5199616a4cc5181d87b0d62ec5b8a319617632c9d8594bc851470b54ed252fc1bc45859a662ec578a394611604a3a8cf037176b487d8af07522c5da6617633c3a86928c83093aae1f62763086195e9989997612f184a32fcad0bbaae584524a986c57328e59cb1899aa69784cd2f2eeab8799574ec0dea493315e15e55c998a320c54cb550d9513b13357c5dc1ed5f51c654bbaae33e2667d84dcbb1934cc20ca36b55349411649c584af0b71332cd2f4ecbb809e5da661270c53b1f6a995f13717755c55c24e38ac21769ba5ea5b0a1f65245854b14b51c3cca39434ec64d5f69489)) (pk 7 13 0x12352c4ad5309daa69289daae15e524cb01ca6654ca494b0af55c7f17b15f3dca582b5690c357d33153097625571932c65ec23cb196f1534956903495eab8af8c495f189495694cc4cda51c452c54d5703da4654cb78c4953494aaad210254da11fc5a43f946a18a49531234ec2c29d9536145a4d082bc812b5430204712865a8aaad229650c9d82daa6ab8a332c33cc29551c755c342a9a862f22cca99631531c46857b14655d4749527)))) (br 188 (pk 8 16 0x1610b9849c812b5a551c2dd250b0aae0e299aaa2aa2c2d296d51430a514ad18438c166c49be19351c1d6d7b5a35a6a4e0b0a1853ac2fd335dd2554432c778a28b22aae48a3aa232a718ad0b72c54917713b0774bc5a8a7266778bb9b61e675849da313312f266b9aaa6f8759c627624e5b5771271e62665b899adaa28ba2ae0e2af82ea920094bc1dc95aeed2b3a0759964bd4b1932964cd550979de49d455842769399b01b8db55cbd9334bc4bc29c93a8ebb89389b93b2665dd571572eeaf8afa92ca89d8ef12716e978798098db4bc99aeea295a1452ae2ae99867ce31be93b2a24ece83d93b5b4a88b6899b361b619649d47127545ad3ac24ea3877aae5b425e7daaa0616b55112b57d7749479) (br 164 (br 176 (pk 6 9 0xeb16b1f635a99a463c89392f0bdc222d6cba4612f725331842d691816e3ca4699b62362d080c86856d0ef6b57714357d45) (br 196 (pk 7 13 0x30a5ee69ad097b9a6b5f90df14316b48c48d336b5511372664bd810fca8635ea38afa4e4cc97858c2c477b062d699b021c6112538798ef4cdb10815452369431c065770f32ee38805d771742460c93d00cbbabb9021be03237cc709ea46798ab92f1e61f66faee4480d43101936c798df0771c47193d16449cb1033cad2464f4f312f0193ccab82ac7f2ae6f89799f4cd771842ee998d5a864bc4bc65d4348c5cc6bd4319f65d5f60595) (br 86 (pk 7 14 0x10c224eb0eb31c5882c4419d638c6d9862d299891877aa608954cc313757cf3058a6631cb3866d6957c2acb75ac1de99aae12330c50d6709f54c2ed332ae2866d83794316949cab9c69782661c8d5aceb49632ae2dc54d27044ad226e50d772a6af9be07234300855d4314349db11530714dc939330b58ba97b2aa28cf84f9be4cc4bc37d5f6046bc065a10a71de30d236c5a5) (br 206 (pk 7 12 0xc4891c61125f9970db9e66f5631232ee67c6f52f5ec50c978174fb0cb51ccbaae0bab182dc714cc174bb8bbabe58cdf1e43ac978779973cc1e64f9a31e406c658224390cb65d4324e508449be1e61333cc00d2f2ae778af9be2662be55cb3a862869792738c4cd971c5690eb1be1be25e59ce332ea18a19371334bcef07132e37d5f6046fc61838abe4bc67c2a2718069de998778e33ec38cc348da5) (br 210 (pk 5 8 0x2c41c5af0716849781a8a7097a6616e539121c625e778779833ec4bca71c43ec5396230d23) (br 66 (pk 6 12 0x16e2a23bc5b85b4cf8db3bd2f12f50d330e31433bca703b86d8eb266598cb1aeb982cca11d6448b695138cdf0a71234cc38cdf7641774bd3309394233e449be286b58938bba5e4cd6d13776545) (pk 8 16 0x9784b9271773bd970c3aeea38bbaa230e70448d516b429ca18798ef2fc55ca89c6b68a19272a217f6841058b2f6a386fa6614e2e62867d9be2666b9121cd4cc604df2dacb8e214628606b3ec419de7983ccbf1065b8938a19f66f85d8919d61de3ac7199616e112598d71bf32c49ce337c06e3d899aa64bc3bc9f3cc7912315726631d2f0c332c5ecb19570c32ee9989798ea18759be25e05b65c719be9394216e38cb10f316d37c006979573bc4bc4bda105d25e49c3ad6d51c2249781c9e6618a1ad62aa5b4df0b69be3bd335cc2d2a39672ae266778d0ada49c00d2f13348ce31691f5555970ef24e9e8e2ca8bb8175b717755d430509be938b594b1b638c204b705d1c69382e81b98e06ed081c98332ebb9de1331756d4bd45))))))) (br 60 (br 180 (br 170 (pk 7 10 0x154a1865a8e39aa88799514cc54c91877871ad6a185b9534cc49ca99be2d637c99a5e428038f31be0aebb8bba460fb19636d430fb49c31c60cbb1b64ccef4bc50c778db0b51b6a3877a66a98e21f62864cdb100724ecc89793354c4bc3622ea6e50c918a1ade0071753365525) (pk 8 13 0x266288a1aae2e66acb785b8779e69b91396f3563da68d372b41129b9ab6c41e67792b4cd530b30eb32c224958ce92b1c4df1c62ee0de38c37cc74bc2fa1baa6568578c708b55c6584dcfb3cc31d2f3bc15e6f8038fb1d6b986fa5693a8e3362aebb8569371974cd5357c0f750d5f1575dc6ec6ecc997b0bf65d3718b32299aa60b74dc38c77a869789585d8bf16e37600e77a6616e4bd5715357d370bbabe06e2dcd596f54c97a86caa4a19928ebb89387ba86072c8aa62c64cc5b9431531c693a5e28e54c65d2f12f7245cddd2ce25e25eb394376459db10b3aa651c28679a5ed48a9b22ca8a38b5a8609b9de59c59d274bc2a6e6a8628679854d2f705b16b545)) (pk 6 10 0x9f071b462c4b50ef3ec5ac3bca70713ecb70939c616a48c2dcfb3bd2f14532a1d6cd83dabe1f6bb877a5e5687d9230aba46718bb85b89f4ec67c33e5993ea39d69289b800ebba8e3d8a192b1c64f850d774bcdf)) (br 180 (br 52 (pk 8 14 0x26e0f34ccef13357c93aa60e24ac3cc979de0073ec95a4ea38778998df57d3d0851336242a673458d336744cd893cc4cd575446ac64c65d9b1ab2dec48b7aee1c67b96757c2dc3ecb31ae3565bc3bd332840f69997e24e71aa62a61d636ccb8e350d571572de3dc54d9f17359c38c97022966558225372fc1546f87b87ba6e58ccf9e62a6f2942a884dcc3a665bc4ccb71972deaf9270379de57c93aae2ce00e58c4dd8324ee6820553704e481a8a9a6ed4aa2c2a4a1252b424aa1aee10aa38c087bb525ccc8aa60ea978b59333361e6a38cb9670e31d6938959e65ad5325ec2841b5aa28978778d72dc3bc0ac779861127d9e61024284bc50d810fb5dd897a45dc798851844bc4bd7712f49c4bd811330ef2a60aabba8649da149555) (br 44 (br 56 (pk 7 12 0x3ac6f840850a5e146a99c614338d670a74dc046719370a151c2dd335cc51c2846fa869584cc9eabe2664ac38c95a4ea389993755c1425a8a708149caf8b754c27a93a5ec286c5771670e350d53077b2e38c2053d30a7652f5143bc3cca10508a6c28658ef2661be7dae608136d3d5540a653829ae61574bce31770a154d2b1432e638c2852b65454c97a8a0a154c4dd8925ec283bc7755525) (pk 8 12 0xfb1e650c3ecdf05ba663ecd714506f90a93842a8671855d891335cc1756719d0b717543097b62a29de0eb0fc51454d270b550ce313710611e758bb05daa6ca83ed2f514ef4943bc65843a8649c38c21c9b9de49d2f03937c12f37d276146c43bd2f51436c3bccb1431de3ecf31be2e89582a8c71533ac6fa8608e3ec75a4e15e2ec65c772e617350d950658c74bd45195554ef494a10df12f0771426fa4e1e632c6f96e24e26e7793313336c49cdf554196a8a8a1562ec1accb0bb1e565cb99de24e4bce304b86596ea98a993357c0e4af92f0396c471aaeca84dd531774bcd09955543ba1ca8a1275458549481)) (br 146 (pk 7 12 0x4cd3712737c7187186ccdf1c6a98508ef1c6afa860e350d570038df1d69b8f713759c3cd9f5441444ac5bcef1c6af84ac7d9be3ac67d3705bb1699aa60eb1c6a18d1a6eabb2a0bb1d677801d3357c9385b92719b57d571532be12b37d375458517718335265cb9aa62c638c6fa5e17354c765671972ceafb2a2de59c0fd271274bc5ad5f615451232864dc116978539f66f89395138d55) (pk 8 15 0x93abe38c26eafa6628e9589b933256a98a99f60730c34dd5f15f256a383d8ef2e62a29589992b57d533cc4cc3cc33ea99d63ed3755c55ca38459f62a65b9274bc4bc3ac31cfb37c3ad332ce0eb57c51c5aca9abe7992f19f37637699aae9b849d9d0af9e6a9a5626e31c11e5a8af90627cb316e28c51caf9332de1f608f1753319d6acb7b120af18e7d8eb2e6389de1063ec6c47d8e21163ac7db126f81087b8fb3cc11e38957624e30711331744bc510fb1161533ec959be2ee759061de184094338611742a627ceb1f61d6638aa5095aa1b2a0f351c5aca99330779c69787d9332a279865dcd32aa1b620722dcaf8af9e616e2a69389baf69787d8389066c4caa8656a8a0b73cc29c4cca11063ed430c4a663cc2a65a9d61ec50c8b0eb0f30c73ac3d8fe508a394e16650cfb37c544d714312702150c8538d55)))) (br 204 (pk 8 16 0x1ed552ce48c9b8598c32daa38184fb177495571e610616a494b30c329c514fb11e28c1661165385393e30c8314b284ad50c17e7984192349424679b16a88188b50ab9a14ec9b8c32fcb705d14326e23c589662fc1865f96e14e186508bf2b55f1672ae52c0a12ccf70ad3ac2d54b03f96a51820aaea185148f14614e5685698617e20cb0957495271471862ae50cad57c30c624084c313e48d25544e3097a76276a3875a862daa583889193b6943ec3ed3b5140829da4ab08798759234955112516762452d7713b1f6296bba5eab85a83ad4329661abe778518a598e3bc458799234bc3ccb716117755c3bcb73ecd715f0545473ac5156b4dc0b61c628e598c757ceb0639424587593ea1850cbbabea589382bcc320c30cb51ad3362d55f4ac2ee3d9f608350c79850d773ec5dd4b4bcdf) (br 168 (pk 7 13 0x1de03f2d4eb0b996a1161c635d335542d417677a669b9e60e323cd2a860e238c2c654ceb4dc5dc166389d627a5cd6b4cc23d4337c1741d6a989b94649d8b21d2860ba9bb2e26e1d69389993765c3ad677c426ea3891aceec82e8a9b162f63ad3708350da913324e50c49ce3246aa8718c59632a6758b3a46ce8b98b9aee57c54c6f83cd533ad370a99d69392361525) (br 192 (pk 6 9 0x4ec37c37cc72661972d4eb1336955f13725e50c1ec1c4eb1f66f8bb9ab1974cd9554c2667794314337d3d07f0999e6758999c626e0fe999be26e32e999251beaf8cb9332be1d62ee7d9be32e60ce350d55) (br 48 (pk 7 12 0x939f608f49c61c7d94709da663ed573bd2f0389ae3ac6186ba661332d4ef1f6798b185d9de1c63ed47071bfa2be64d472aa9987794714749ceb49414293875a6628e7d9be1de37c1eca32ae4cc30c694ad24a2ae24ab196a758579333ed430b52661ae3ad4707da8e1f6ab8aa8c9a8e55ceb0eb1f66f93d49c24a2b92f2ce2f62f6c585d8fb4bc798b69854cd530f34f42b47989dada2da99aae7785a8ab8df2bc5ecb1b160a123d3350db1) (pk 8 14 0x99aa61d6a381c5bd4f42dc5b55705ba76af8df28e1575b54371449ca18df1f6276276b6aae16e1be93b0eaa82765a9de176618a72862a655c31cd73ec3cceb1330a7106758a99f66f837d3d1c150cad6543bc758c596d4cc2c693899abe5b547042a6624ec9aaa3e258caa8c9adaa1a4a0ef494064bbb2a13b065851935b43ac64d851935b4bdb062dad58d4818b0a07b64d6d4cc3ac614798c2a5eb189799359c2a6c2a4e0ebb0ab1adaa384ccdf1d60323ccef28e49d3d0eb1c63dc6f86f9063ec065671375ec6a462ccbb9a032b69a558d43075a4e4cc64cc18caa669b89bace382352d2a8615e1e6a38dc9730196553313337c4cd435b5570a128e10637d3314713b38c2ee7d9be9389b81eceb4ccb70191c6276aba862ee4cd7b555b1))))))))))))))) (br 121 (br 180 (br 145 (pk 7 14 0x18f1894bcad85dcef2be7c4aba921c633c5bcef1d655d430bba8e9582c61f698b124bd4713155c58d516143ac55c5bcab9f6bb909554424a8955494624c990307b1a74bcabae625ead85dcef2be44c3bc1c55f4bc4bd5752413a6d87799a3acaba862ee3ac8985f8a72ee19eaba12aa9822b64ac9283acbba8eaa8554bba8e5b95715b57c2beb1892aeea88424cd2ae19e75a8644cd1099ab63ac98909151494c5) (br 163 (br 170 (pk 7 13 0x54c224c31a21be5ecc10890998b260b120eb4dc165890a8b620e21d644b126f83bca18179125edb130c7d84bc6d8fb0356558937473c32ea99ae206b998205b8b2544bdb6268aee1773343ec9986197754427416533345b10999be1ad4cd512f660a8a0bf4cc54c32a3899f30c1de38aee668538ef0b71de9b86d8e31a20f65fa666081c57733e65429c2fd371954ccc162509) (br 162 (pk 7 13 0x1857719f3742feaf8bfb220f6c29a20a340c638819d60eb1e4611be4242e6fa9851732beca99a322614ca909344ad1ab1f64dc998db1a92fe0bac2aa20b2112b99a205961432c97ae62b4c56c464437d7f0eb1b635eb58348cd30cbba6e3461d6bf97317b3146f9510bf9bede837d936152b0cd06307b306b99be4cc19ab9af6979823261f66f9031031be9785fc791be40c979ba2e61b664d2b304fd) (br 202 (pk 8 15 0x4c41c45f92f37c0db57d9317e37ceb0c340c26e758df206c48619030332b6979fa1333bc26677a8657c15450d6f6bcab82a9972f63eaafa560f60976bd371772f6186afa563882e9571435bd2f02f0814cccf9912c60d67583ad431dea987d9972f63762decea86bb8a49370fb5cc8489bade9795a1975dc2aeceae617750ccbb5261430c1c4ab9852b6778d6d882c8b5b5e66426cdd9970653e21deab833a5eb18e39d6645430578e20af4bcab875b5e34857912b98674710ce8e2b986fa6e84b12668c98038db37c5ec55ccb9dea48134cd1bea181ec9b0cd3bc25cd70d732c53a0639e3acaf93307b3126bcdb1b72de36e5bdaf14ec88cb95f1b6cfa6e1ae206b9830d7326e1beadac609b4dc36c6fa8605d0dc1ada91576457309756d094bcc104692e3462fcb7a5611231c6f84bc8317725e6f8599b6848158db58c37ceb50c40c9b8b994326e848b51ae304b71030692b440cc157cd1) (pk 7 12 0xef2b61fb76c779af5cc16a608c507b334182af8c515f335933061b60c6afad60a71ed894dc3345ccad9fa3564dd894bc32e3d96b0a7624c89834cc1866f93716b1b6818c88af9b69988181a4fd37cc50ef18a32ea98155cd112c48c333531)))) (br 151 (br 170 (pk 7 13 0x408fb1c63166d8719ba195724c88bfbba70410e2c8409dd1b6c5b6224a619a224a0130e4df3061736c4619ba02ab4232ed899a68aee18e10337ccd03930cc109992e31c9b9c113335cab88193d32e55d771030c19be31c50d3351455c999ae609de26e3269e9ab3066b454c999aec4913) (br 162 (br 194 (pk 4 5 0x13d26660c1e4609fa27a4cd5f) (pk 8 16 0xdf19a1ba2e8a98719ba1b612ed09ad334850332123da654cd2b415361cbb87dade186c197337c37cc71871914ccb78c396f4dcdb30431cec8a983d9b635cc11ba13631e35da91a95cccc8a1b5a292ca99abd8b181998e29230e5dd4306dac69e8a498b60c50d3337c3ae266c79836a42c6429d76c454c3bad8a92d09991a16b44cc5dd432c64dc0dd73654cd3bc5ec9b858cef50c36cc1ae61835cc710db30239a6f8a9ae64dc37cd0a92334ad3146ac18a344ad17f0db62c9b91b305a903497f304143704c17b5a133211b18150cbf982d6829cc104dd6f3058b1a15259557c0ee29c639c612a2e65f8b79f66d88d9632de6b8a99ad07d9ce1f66d8c59bea185d903306b998a2e61f63c9ba7e836c3931e1b61b6a1b62664d0840b820db6a4d0abe06d8f25bcc198f6a463c5ccbfbaed884ab22684c518b1a9322b18a99915ec2ded48bdafeaf9a23425bc27cb7b165cc19aa18bdae6644d165525)) (pk 8 14 0x3d8848cd2ae33a65cab95b57c54d894dc65cb79330539c6374688735af33a624cd58c3422f83096f6a40cc6589b36c2240026f95a1c46a5b117315e3bcc116f1db65c58d9d624cd0df18e19a568c10e268a12a185eccf1932fa3881c4ef35c5ed131a12a64ccad8c38d5ae61be4cd7750c67440c99aee35d9707786e65c6baf615b37c425032f6af8999972ee57d573340dc6b9baa48c586b909634ad98310955c8993306893357d3d614344bb868b160d11ec3458b56c31468ac60a1194d484fb5e56c6ad630ad8c733456cc303758cd165458d8d2fa28603cafa8498a133684c29633341e4d754d25))) (pk 8 17 0xb78df5dcef18914536d5f0b794e7b898836cdf0df19a17ecaa62ab8ab9ce1be5bc6153116b514f74ac35c65c25d5b57c6246ec615255146b8608cd2b6af86f94955cef0bb97e2b6af9ee9981ede51891b612e35a9999a6446258358c6259f0ceb2667c77866b2ec08cf8669de57c2058942415431667d9d65c37c67cdb266608c51ad38e1b6c58d6b3ec4862b1a133335834c41743dd4319715b1a365c7b8ceb2232ecf95a1b76ec13dad33e388a18a1b5a67db1334286569a21be32e2be9999a28665d910db2ae342af8abb2ecf9821b633e266c898235e67cc89ad1574cccd625950bf0794c428d030c32ec6bccf9d642432a67ceb2126882a26dac640c19495a6618a6dc3bcc4a66c886d95b25605ac28adb2acf836c2f60ccd49425c4959f19f05936c998cfb06c486d8f7306a18424cd1b62666b9deaaa6e32a514ab8a29ba34513)))) (br 164 (br 145 (pk 8 14 0x5f9f62643c435c989f62643150933c5549896360c23462a9644c33418e538cd2964f4d757c5543ad892ee162788e49ba0c7694c51631f65543ed770caaaa266d2b12668b1858cdb1633accf16319a14e758b557c3ad7f1510d2abe6bd632fdad1510c717e2c6d6898b12d28998cd212aab061d658d3d51c3747d855cbf4cc4ccc7042aaabb84cc9b08d2be314f107131cd704d8bf30431ccd08198e628ab878abe18e55cc533d09226978978eb0c71473acc50c53c4e70a5a620979ae6398a06931c51cb1a661551c4b5334ef) (br 163 (br 158 (pk 4 6 0x6c5893ac3bc66ac62063ad7b0625373adc5) (pk 8 14 0x1e23f4628b1b4a1d6a88638c53bc3ac37d510df0793ac6398a32654429cb718a78a6e32637cb783acad13326c65825caf2de6ba0607b3ad3707d2664dc266609d610a305091952b4f10fd0b10b133d030a897e759ba1337145bc819ae5b437cfca6215b40d09314db0778ca06ebd881abe212326e483d982f883d8f107b7e46a5b16240f6ee8c98eb262c48adb3ad28bd8bd8bdb6284840c7b2f6bb83268197b5dd8955458c31c779861de31d091892d462c3ad6b0eb64cb18d2ade9b8b19f6d786d861dbb1332f61deb1b2a695b110367458caab12b683f87d9be3bd57334424a88bdada4c456c31d372660c758c99a122c655c1deb1a66988589335b5a518b1c5312b68d6a12aab060ef3341b133478af6ad8c496f10364c64c77aaeaa8d78d8aee37454c37c654d299ab9aae34a37466af6b687d8b790336c6f8b51cf0cd55c36d3307886ebd86fa86ca9a54252f)) (br 151 (br 132 (pk 7 14 0x61c818c71c755c18c4a88197e2661450cd5726cdb15b193514638e397755c30c514639575ccbb86548b62ca595b57c5cc514ad1a926c684bb94ea19be15733c738c70c72ae5eca58304df64c4dd772b6af836da550cf10fb0fe2a6518fd18e56cab87e9935dc342198a9b265dcaba8a17326c2bcfb0c32eebd863ab6678cb05d94e326bb84197755c639b66281ed5b07b5ec8055f17932e56cbd95f55c18ead961694cd) (br 137 (pk 6 10 0x26430e34b1a1a157d4518e3a64dcdb0df15729ce303096f3f4d70a70c98fe6f87e9ae1bead9e21462f657d452ae31ccd) (br 182 (pk 8 16 0x1732241845d16219eb08b98cf2641732fc993f410228414319d7712e6f903184c307e8666b830c610593f4508c71620ee1ae0d2a29be2ec993142f26784d8bf0591835dcef04d93260d7337c29cab8c738c1426f8e330c5e49985fa961264cca59be05e2fcc717938cd73044ccd294516a1bd18459099b4a508b119728a6943bd33224342f286d8a9b42ca8ba1736845ccdb1ae326719971c42aed8875ccbb62d2b3a342266d2ac22aac482bccf1c61ae9998332e674c4b0218a1be4ccbf077aae7185197b2666b865d571a1514514625954cc59304cd) (pk 8 16 0x998c70bd93657cf117b0713125a8ad98e4cccd0c796a7e8578ad9be4cc6398a15f17c3c5950335541be2fb5218263876d7b10330e64c56d7b57c5e4af97b2b64cd570c0b1230e0fea18d5b1265db1077b62306c498e16a57c60d8955d55335770c70bcaae31cdb15718e6b8b98b9aae2aea98e79a560c99845867ae6af8568c193607653a866f85d83f48137c6086084c9beaf86d98f352ab8459330811826fac262831ac384598d336b79570d7b4abd81caf260ccf0b9aae5ec30c5ccdf30eaf8ab8349821be5698ac986ecc3abe316bdaee7882be1990a18a362214df16a4c817cc52be50c2862f9beb086f8199a154c0ccb98b9af2ab9fa6e8c18870ef1fa538c715f35c57c77aae2ae1bea185697357cf115f0793f4dd38c0d2ca9ad34232a568e0861abe314654ad1a955dd913305d3bc61c6baa61ae628c998f2a660c62aaed884a83896f6b4396c79a16956133545)))) (pk 7 13 0x6f9de2de61cdb06b98a6541bb64d452c6262ab9de9986d98b30252c5ccd718118255d3114b4241827596a4f42666d8184789b632e66b5a1be0b22dc6355f3ac64ccd4f59519730252c625835553709f2aa31aa28a299a55d13)))) (br 188 (br 132 (br 170 (pk 7 13 0x186316c48eb0d113681868838825ccf624bd94b55c1c655d7b07199ac49ee1063c4e74ec326b59830eb2ae9d82dd9315719a9db129b836cbbaae26e40c99a8e26629664cbb867a6e30a1b6c997755d3b304ef17b2ae51c56d3326eaf80d89995718e71829d93058b26ab86dade2deaf99e1822f6ab89998e2c2af9a21c6a583896139d23) (br 162 (pk 6 10 0x1a51de5ec7e92558c5ec52cfd55c2c255d7b0a3957304928bb957584c509b957304ef4ec2ec5fcb9ac22c637a18a774deb42b09255ec36c51c3266daae2ae37cd2ac2609de0cf1e436cc13f52f) (br 146 (pk 6 8 0x33ccd13731431c33c5ed950adabebe9621333bc4c4d7abe56ccd0cd1be5bc334b10db1be3c458b5a1be2c57d31547) (pk 8 18 0x7585dc919f63acc512f5ec778979fa262998bf8bdae64dc4cc312cf9b60f66a4cf99a95abe0c567c31c6f8ef0e33f56307d37e206738b1a5ebdab6098abe3bccd0cd0b136cc507f0bf28c7598216f16b57cf70cf4dc36d2f1ce1b64ccef56d3b0ad2064ac3acf715e15e2fcb12664ec918d88b19464cd2f15b25e39d7b17b08f1ce38d5b0df4ad5f15b26657c4ec5198a15b4bc58ca3304ef12b2461be978b10ef25e609faa583c467c75abe7b8e7053b5e3dc57ce752d611330a72ae39cef15b57c37cfd0e748c0fe1ce55cef52d371372be39c778738dc9c13927b55f0810589b64bcc16245bc6698a1b65dc7052f1ce77aae26e57c39cab9dea5a76c284ac91ade246bd8bd891abe136538ef0ef6bd630cd1e25dcc48688c11de9d84ec971a218e788e748c4ac7b8ef4cc3ecbda5e1a22be97a6eab86689b98251c26cab94707b28e0d2ab9827786f59d182bdab60c62e6979333f595)))) (br 52 (br 168 (pk 7 11 0x163155514bb8b194b0eb1b63266754b29c334a2b069b86797f2c61a23354540c334624608cd614314334c31a51a273a8a95840d775b45142b42659d1e42064c93a2aa1ee615031d668836d932060a74dd4b1372ae2aebba266083dceb0655ec2aa6b8f74cc3dd451bf2ee44d570d14ac2aeceada66a7615e28c1e4c71573ac1e4fd0d74943acb68638539d6aa98218e182759a244d23) (br 96 (br 162 (pk 7 13 0xeb4dc4dcef0959be1de18e5187799a618638b69be18e779735dc4cc9b962a38638cd04590625c14e60c71aae306b09be1c6639333bc2fc7787799abd82fcdf1552ae898334bf06126cef1af14e31c316a596351c4ec8daae71ada2ae06ab691306daae6783085f8c714ea596f17355ce33f52f) (br 170 (pk 6 11 0x15e5baae2ae7785f95f0459ae77a5e14681857ddb18937aab8ab8dea5eb6a660d155c99a6e0e35b4c717725e57d13081b2628e9989185b97e29d3b22632257c89a6e52ceb) (br 202 (pk 7 10 0x3bc7581c56d0fb116778eb1fb38689aae0ef334334b7a26236978ab92f56d3703dae618e3f5af103073206bd96f19aaf8c9897af6ad8d793324640c6693b12f5ed6d035cc748c1ae6d9911d62dabba6618e64c6f96f0ef3352f55d47) (pk 8 15 0x2be3bc1de66876e1535c538538d11932fe36ecd9ae3356d19319abba5e1ae56c3145b8959160b735d1b55c25eab9de24635ceb4ec44c3bd4b03533ead8ad889aae978adabe9b861864cc356c918ada0605f35263a6e2e62c656cd75dc5dc978a590325661ada0bf1de6d8d707d98e52ce315f17736d2b26e29636d030ab9b618e5f9be9886ba7633e5ecab876dc72f655c958c34ec2c42fd2f5b455d7733418e3e89da96276518cd17e1062fcb13ad4707192626e539831835dc668b1aae34a89830d7319f4dc819331333341ae1995b2ae06a66aee2664aceb0e49a533ab18b1a9664cb590284bb4aaba62a381627593351c67c89aae34a55cafa960c52beaba5e1330d4ef4ed85)))) (br 104 (pk 4 5 0xa3866b2a19aaa96d0de86a2b4c5) (pk 8 14 0x1610e31361be6784ba8a0bf2142669d9ee37cb70351d619e2fd9505561438cc2a960bf4bd453f47907112f5143f4b0923015ae613281a8e18551d370fc88b51c2dd373ac39c15a9992b1576154726e988ad8b9a9626e56c5cc9ba967584ea069d87e4b7a8e9280ad3b0c74bc1d66395a3927e80acf717318e97ac2495451e4c50408388c555c4ccef4ec2054507102f2b437456962a38088a396e0aa7789582fd333bc2090a0b71debb8af899ac60fecaa5e1de1de99a760c54bc99a8a5681ae998fb19b0d74ccef4ec1162a89795f52d8505508b4bc37475a66aa87b92f51561099ab65ec51ceb17755472545494793343ac4ec9b2da1571fd950791d6aa8818df33c26c759862daa284bc7912f30cfd1632da48c7594726e3120f2b08ad161157724eb4ec37c5687b92f5847ea8a1cf51c63545494c50ef0312b44ec928ad15726617ea29de15a4944bd453147933461)))) (br 76 (br 151 (pk 8 13 0xc735c8993b1470bf52d6d046cbf11b26d6d51435cb68b98bf0a76154b16d1132da6d8b999ea29fa2262aa0cf55d3b0c35149b0bbae62fca585f957514fd06f9572f6a293b2b4f10a3b5206644c37d470bf226ab85fa9656cfd05f57c51c1863f83f97e1fa3dc9b51430d9509b17eaa82fd5528a5aada13646c818f14ecdd01913b57c0323dd6d2be31c8505553b57cf1113276226b689d84cd5757c1ed6d26cc13440ac1dcc71be146116494c709d40c36cbb5141cc5d9034ec3526b85fada1469d86f97b1033f43dc6fadaa28a2a4a308638df2da4ec176b985f98e37d45304c5) (br 145 (pk 7 14 0x7f16e314a88a5abe1ae19f1dcbf0bf326ca8fb2de0452fd7f51c1823d9de1932de08a35da551ca883d8c719e57c77aaa04551c105513141ecb5022a8e1faa89ba0db35cf1226c485ab3619640c3f54b0eb09d31cc500098a16e429a23c4e7) (br 163 (pk 8 18 0x929951a532a49563062afe9d89283c9ba32a2c65fda5305311a92de066bf819aae0d70cc3f4f14cc4ac4dd6364c5bcb702298a20660a763ae276bfaa22ae2dc1155107b27655c5fd2b5b54512b0e8b522dc1153b12b5bd9d6142664acfd32e3bc4cc9dadaca864c7b206aa862a4abb8228518c1a6e2ee9586e5574c41ec9b90365464c40d770a34ecb6aaa0f608a758989631d66d83db0628d85304114758df1465a88187e8b73c426ed6aa26e81f63d8cb304a88208518bf1be60b0a494c56241461ae4e85f9be6282c69997e17e518951f66e831c518118cb3dc5446597e4e9a21332fcb50fb01dc5d1fcd715e3bc6f817c679a226ca30cf254c130c2969b8c88f7136818c292b09585e7b84e80a8f26f8b798e1d631ccb31457c28d510011ee6284d87b96e2a25190a6884283095a12e5b8fd3c4e7) (pk 7 12 0x4655c67d370a8a6ea585ba2615f2a22dac79033743c44e9a20c22ecc53dc44c44c35a5f9a217e6e87598a9b816a6584d97e6e81dc9d1462ec2ecbf3142fcd13dc7b0bf0518b52fc57d130c552d370d11453c45a9ee6185a9de0b73dc26d0307310307597e3097617652c52d030d58c22be3b9ee4e98a03217ea880098a2da429a22aa1864e8ad3c4e7)))) (br 151 (pk 8 13 0x6db0e3261821fa494c50613bc17d7b05a9de5eccd58d471931a52be6687e95f0a73bc5a87795f16a66ac6a5831c5a99a494afaaa0713742ae9999a19a608389032d4bd85a97b2660fe22c9983f93aab8a58cf40cef133146266ad8668f130e3524eaae494c54ec1ce56873ac23826941c41fcad55cb09631854cc116c29033141064ed5708b52cb19330cf266639827786bd631af1d16346bda537ab09255ec2742bc6291618e35cabac617e315253f5451570fd51513) (br 145 (pk 7 12 0x214629253ac5dc5898e1621552c4aba76678305552a24945cc4954716b24acf94b57c2c4608c513367c2dd9113b52d5735c16e0f12c4c54eca8895a967386293b3bc0c1674c29252b6a38bfa961336b4314c718552d5f06398a18e60aae98913) (br 163 (pk 8 13 0x544eb2c636e5bc5ecb7b2ace8ad866a622c675a4a2b624a988629d6bf86557f0cd4ec366628fd4ac4cc7d87d9de2667eac61f61facaab60cf114296d2afea88cb97332a0f6bf9570ef3ed5503dbae56c1ed512aa1facaa4abb8ab9831314ac32c4ccd73ac4acdf0999ae33cf113726615a7b8569e21854cc959be1ee5bc7884cceb37d253148d08b14e3ec2b53313b0c15559702913b266d29451335557b1570cd4c43342deb5982ca9550c169467cdb85be09654d2b3aaf8519a501518e538638cd3ec33c8b015514c50c510365440c6552b3ac054818b1a66a29fa27616e6b87898a0395ec58c7259557c6299a9296207595a1c65b98e33c6b84e8cb1163ec02aa59be2765152531440c31537374e7) (pk 8 14 0x40c759732620b55443ac998b096a4955f0c3a4a545770bbabe33cf115b06557ca88ed9335dc5bc46d5f1ec174b094e6e857cad15f5842b54524a629ee17e256678989ae256bd867abe2260cb3dc6babe1ee44d516fc1967b852ceb0093343ecf12c4c50d72260626289591357c44d515dd570bf1ae33c544af8cf075abe5dcdb3043acb515b2ae24aaf85aaa2668538b50eb23655cb70eb57cdd14b2fe296b5822cb155c2d6a5858aaec2858a8a2be9298a9b8ad8819360e2af84d95f5842543b88b09d11675875976116818a2a4a6284b8cf08b314f139c33c514a598a28a52c2d49f06b937514bd8f64cc25d57334ef))))))) (br 132 (br 145 (pk 8 14 0x58d73193554274b99253146943ad730d28c157c25cb75544cc75a4a16e58ca334408a468971554cce30c52ee38ccd0b116f25623cc514e0b15f49297e14e2fceb16f17e28678862463334e31551632aab78b18b157c5f9a26384ad8519b5843f55b0b355419abd85fafe2621e23359555c0c7194abae6b1864cb78c738c5bcbf14e1461d631cb134426ccd5542bc7e95515555c3f56356d4733c5cc2bc63aae2f62bc3f4c756c344ada9618e18eaf95b19501f62c4588734429d4b50d2f0ab96f554b0806ab652c20cb712f296a1856d470771a2a194b3c4e7) (br 151 (br 161 (pk 8 15 0xf713b24a5a8b19be31c344c50ab18e24a5a99a2c64cca386595e06663861881a7609722cc73442c63f8af9b731a60cb78d7b0ea285387731cdf1952f64cccd30430c52ca71872665bcc70d118a3047e9452e631cdb1de1565bca59be6343046541e2a396f4949d9a20db51cdf1950b54cccd58c5bcbd9a50d14ec3ec3eda5335615dc1fa6f86754b0db1debd86296331c0caed8628ef715330ef2d433ad88638ef5ec3bd33654cd0d10e758d3b06f99a1be628b79332f658c1ee1196f1775ecc58d7ac6638639be68831cdf0b198e5ecd165436d8d4955b) (br 176 (pk 7 10 0xcf0cf19934473abe33277877877ab632ec2aae18d4ec56d2513316362427699abec2aa61571b637cc50cd0e756c5ec778a7305a50ef15b316afb0aa58c39770cf5fcb987b8c71b639c5cccf18b5dd7b17706097ebf8bbae6af8c39571a5176678b198d3066f8bb8cf15f37cc53bd45) (br 173 (pk 7 13 0xda15ac68b515e33e6f86d8af4cc638478b552c1ee688344f71ce4d9530d152d7b04b9465ec21d332ae31c57c4ccab8abb0a4296a0c328c65d3306955c6398277867c519be2e66d87b9a21ee67c3dd3354c33c694f715e3266f8c751c3bd570db1a22667786d8ef55d3b31413312e4d9b631c51c7b8c719e1f600ea39be629fa19e3346d8cb15e37c3453318e276628fd2f62c62e639d7b51d25) (pk 8 13 0x17b1fa3bc33c36cef2f6c681fcef52c1be7e8cab125ec31cb30a318e654a29de1fa0fa77b5ea383dcc51931fa3267797b6543f464d7b5143067797b52d570d12ee2ee17eabb2630a17e5dd936349dabe0db1fca3866aae20628aab99e18752ca39be1be344668cb3dd531d716f52c52ca38cf14719e628a399a779890cf197614c684a8cf0b528e326cb99a7783bcdf16333c6898aa986f8cd18a18219a315833bc3347789d98acbaae0c57b42e66f8c72de6087887ba765cdc50c9b3e58c39c58ccf635530628cd1993453b55d5f4dc206c9867afe18d3157304eade3c5850c998d5cc32d8b2f63f477ac60a733c64cb196f03c92e9997b3344dcd10df0cf5fc33d730cd1a233d373155306fb260ca6bc9b877b165ed6351d25)))) (br 163 (br 98 (pk 8 16 0x632860f29588198e3bc5f85bdcf041b9e8199e28656ca587b94b4dc52cfb1534acdf05cd575dc5f5530fb1be1f67793717e6099a17d304f10f70c9ae6bb8c3063362be8305cf6b45f9a20c63c473ccd0afa566f818ccc8c26885f8cf1de2bc73ccd0d15bc57cb19bece8d8afa9284dd4b01ba96d88ad867ac6518959d61375dc57d8931c37c679fad28dd8e799952ca9861dcf15f665ad30615373c5acaf9be1a9304d15fc36d8b0632ae49591514304234958bba866d8eb0a31433dc5dcc71252fcd14cc2de959031032b47e836a4a14631c4acc113318e494bf36c20c5f9a20d17d43c865334b1) (br 102 (pk 7 11 0x33cdb17e26e6f837d3725620620631d3717e4cd5512b133555572dc4cc5ec999572de7b8ad9632ae2eeb78db31c55cad95e12b31cab9bea185f8df18e2b605ebd8c70712d434533133304c304b9c62ae6d86896e0e2578c709b33cb109993764c7245ec99b4a98b12af8e787daf601540ca300bc7130cc480ad0354cb518e55c4dc3125f997554ab83baa62a6d08b1953189695314ccef) (pk 8 14 0x136999de12e4ac999552fc28a95973051a66aa8a285fb4a4ccc70109b628ca59de718b185a9a51d631d2b05b9d69b877a066789b8ab881abea585144aa566d84b8d2a565f9be19e1031b6429890db16f33d252dc6242dd250cf0ba6191a24a30d430df0b72fc1eea18b731cad1370afa564684cc9b97e26e4a84a94e5b838cdb50cc13c41c611a5fb265dc2fd250bf5cc2ee46a5611a39c40ccf18ead88185f88b07125c234df1332d430cc164c5ed771932665ed532ae5b89b85fd332562666099d24a5f85ed731c62fe1622b42b5a564d373dc5cc5cd2b36ca588182d5933dc6d94b56d5f0850c7494c18a995b2ae5bc56d5f3dc056af9b62ae3dcdf50cd1))) (br 157 (br 119 (pk 6 11 0x55c55ccf0b18ca2be998aa8b0aa6ab9b607daae608bb19e628b794b17758c13754cada062beb189ba965a8cbaf62de2aa5ba6626615a38c6792e2b657caf0830692624dc57cc9aaacf8c9b22c489b8b1a66a997755ccd) (pk 8 14 0x629b6185624bd8c2abe3c462a561b69884daaa1faad87d8aa92b2dc6299a0db1fc1c430c9b16e998ad84d9c6ab856c6308f54c4f96a2fc0ad30d5f2ae0b126cdb12b2b6679e22ae274518eb0cf2345f85f9570a32aead9e2628ab8959732b66285855729654caa9735ec13a1535847132c2a6b09c628a54d730db04bafa618cf09b32c7586596aadabe3fa31a19629ccb9d61d632ec6ab655d5f0afaeeb7a86689ee0ad57c5ac56d25286618608495031933dc67ceb2ae3055f2fc2c42c5571465b864d530eb554ad875abe1e21d6c4aae08557c332429573441e25198a7b99e17e0862aeb796e14655ccf3353716f08d33c54c5195716f2ae5fd7b15316132c09426cb556c2b422cc34dc2b640d250429d65696226e13a929612fca5abe1d655c55c2041dcc30972b4ababe15a30d6f3dd43344e7)) (pk 8 12 0xc519a1a218a6f9ee1ee738419de0c51d6a58608a298a18a654cd55c62455d5f33c0eb2eea19a229631aa1837cfd514c5157286669ee95856c8f0cd55c2f6688bd8fd38d7f0688e2186718c997d07b33e71ab6af830ec2843aaa56c13e4b84b96eaf99a2aa0972c660abe6d84e81c4cd18a98898ac6ab9de998a585b95f33c16e2ae7780c4ef60ccf304264a58cf871132624f712a07928d25023ac66043acb10eb3dccf314302678cf96e16a588f70459eea183acad9eeaf94b3442cc4cc60d572dc0e4ad8a30c185eab9be2ae57ccf0b50c52ecad825cbb18656d332c616aa581894b55cef33537))))) (br 196 (br 68 (br 110 (pk 8 13 0x3dcb50614bcc282d55f00c96a97aaa15526c2ec5a8711841f47d9e2ab84c8ab983554334064b730216ec68b1b06a98214f13322aac0abe9b86b5371030af96f2d45bd7b0cf55d3b0af3acf70b560c2d4b68184b54ec4ed7b0cd58d2f50c2ee0c8caada0b68c64ac2dae7b321f59508b06340c40d9955457c3eb4a308309430f72dc33418cb7214f151c1f49d89da6e18695866a8644c60cab99f0eb206a3861a7648c37d2b0c344d8507b8ab99a9d8b5a46246c091355551) (br 120 (pk 7 13 0x6b87ba8617617628c28d6333c4bcc74941d66789d8b735c850c725e32a998308caa66b689987daae48c1f6998cb9834dd530679f6a396e0614cd510eb00d3ec99a8628e2769b8758b18615b43ad370e350d33214157185432aa615610b698e3ac2fc5ba662767b8679470e350d2f0a318e28e58ca8867aa675a6e9299a146544a18a38c715760ceb2761d626e495511372dc38d43334ad) (br 168 (pk 6 12 0x9992313b4dc66cc585ba6626e0f662d3351c3365a877a669d923226c289d86fa6e2fe998bb93b246a1b4a04ea8e3dcab9374ec4dd810c31bebb8ab899a8e5dd23226aa84dd631375dc266bbaa60615dc2fceb48d25) (br 192 (pk 6 11 0x2d5252da2eeca9a526632e7596327a1ae2765dd2f17b1d616a3ad430eb4cd5f13d4dd551372661ee57d6d0d718b26eaf857d935b457d7755428664c75937266e296b65553) (br 204 (pk 6 11 0x2ee51c4dd57173075ae6ab851ddd5b43ac1c4b50eb37d3d65460c97913018b9a44c37d3157da50eb276286d2ac215f2d4978e31863ec316a382d55f4eceb22615751d6d5541ec978c1a6e58525) (br 48 (pk 7 12 0x39ea38aba8625ea980655728699ada1632ae05e758aba66a18759534f455ca18c5a8e4cd6d65454c7599515f1d654c2d5435b52513b13b1d6a38fb30e50c4bc7daae16d64c35ceb16d37c7d9434cd551432be2aa99b4a18b26658c4cd576546556d12f18b266a98a9ada92857b4a01fcbf4cd6d555b1) (pk 8 13 0x638eb2ae4cc51ca195f1434cda51872ae2ae7d933554266aa899abe286b186f93355c1c499adaca8b193b0caac61d64ed570712fe26671aa6b689dac20f655cb68b096d715430a9b2a9e8388979be0e2998fb16e0e34bc5dd5f266c389793b1a328699aaeaa96a1ee3bc276c3ada15f54d310a305fc3a998b698e50d630f73ad2506bdf961c32aa3af61d69985793313b64d6d0190191762867b97b5dc62ceb1850a13ac30a5baee999131332eeb6aa61d61950655526e2ee4ed43097a7615e9194300c90a99ada44d570c2a4a26e62d830c2a4aa98b9aae25e173215851854956d1571bd5b54358db1))))))) (br 98 (pk 7 12 0x1c91632661536b53728624a9586ba4626e2ed3b2744cc918c8a8e4dc3ac5dd3735c6a45cdc94ec3bcaf87ba860f764d3b28eb69311472a214635217e519d63f439cbb4ec55d316945b4cc875aa2928c226e634d2840cdb4ec28e5f833d914dceb0b797e0c22785189b97e819ae2be35c9b9311b61312fd4737c48c9d92a08b37cd293b4bcc1) (br 110 (pk 7 17 0xfd362061654f10414dc654644ab92b2da1265b5990df12b3ac2fcfd6946110a13b55c2fd630615b4f151c1fc3accb1864bd43075a86b086447f16e1362daa39bd31a309b154c4dcab85b4b19570428d275a8e78b0a2062a69b881a5e1d605b26d034ec60d135541ae44c28cc361448c89aaaa882aeafa8e1eea18759035542a69d8caa8625eaab622da4dca192f09b9d6aab321d61ee9d89da5648c28d55544b5) (pk 8 19 0x12a0d61be368610b718537d532fc2bc9798617e9d84b933099a76778789314dc1f6349372062065f89b9460d29e8a99034c4cf0d290336cc71960ef28cc30a30fd17eab8af8418a30974f54740c19463557061b2257d6d15758457cb6aaa0bf57d3d4cc2c6a98208c72666d82692a32255c3d97e4f5370a316307b57cb6a8e18eaa8aaaa20d29ea466b84accf1332fc26ccb081a8e05bada5f8834ccd70bf19e0b72fc679b69b9d62a6322d298d055aa61dc419d62be4c4aa8aa8cbb2260d371314ac4c464d550c8a6208275a6e34a95a8e5f836d3313751ca19a5193554951314f4df1572a61beafa262762c6a181c9131ae4dd5303d937286b18d7adaa389d97326eab855d3b0414dc9e8b196d51d851370c351c4ed4369426c26cd713744c55cc7a76aaa5e6085f85198613740c28e81863a6e48c99a7a4bcd7051cbf25e6b9be13618e1b4871061ec26ca33acb5)))) (br 204 (br 76 (br 98 (pk 7 13 0x2745f81b9be4954715f1be3d85ccad9255dc206bba466b8a587e92551d6d055dc55dc5dd23147495311031ee2ec24a6b8f69d83ddad03731c7e8afa0637c2fd3b5140544e89592a2565b54b09d32c52c2fd03056c77274f71fa0b32062ae9897e3bcbb4ec02a5f8818c752d2339c2764586f9031d61d69d9462ec3ac4ecf70ef28c184bf27417e818fd13337c5d8a3154c3) (br 90 (pk 5 8 0x1332ee1ae2fd950bf5b42fcb6aaa13657d450a59ae91850d6d0d75542fc0cd935152f) (pk 8 17 0x5f9b644c1ecb6899852da9125544eb5dc002af95114b27a2be9b80048540ce7000aae2e65b5515dd451951513ac57ca89ee2a28189b0f11ee3d85181794b3ac13a0a9ee26c28c4ea0673826c28c7140c39c5f9d6598758f12b43c4b74ec08a31c2fceb5dc40c638eb39d2322622622619e22cf70f717e7584ecf11d65187b8a331c6d05b09daa2818a385f9467581198e15f1fc4ed433dc9d30c35c1160c97d52cb780090a44c0044cd5f08b50c26cd72266f8a293b12e3264ec4ed430c71fc9d10a7b80655f1434ed0305555f4ec899e2979a20bf6542fd3109988a3c40d5030cb1512fceb1fa08a56d951512daa2aee1314ac3449b9d640c7e9ce28a5b4a18158a897e758a5a061460ca5f93a08a2dcbb96d286788fd30c32a758a591b35ccd8cf0a19d64c4e748c44c03340c6fabea2863d3328e1864e8898cf21405f585453dd6d14550c4cc5b55716d51ca195b3f444ca14bcdd))) (br 110 (pk 7 10 0x39c26eaf8b9aaa28a6756d0c30af18666a869783199515716e54577061abe2dd450688c23356d51c2bea387b92f50c24638aaa1235556d33a1762dc334b6b62a28ba29639c0d77142bccd28abb8e751c37c6956d1ae2e65ec3356d286a29134bc85066a460b5335432aa17601a4ccaf861a866f8cd806b4a5b4cd51561) (br 120 (pk 7 12 0xad81c83ac3950d5509daae1bf51d555b4ce8b68004bf4ec48da513b4bc8982fd550bf4bccd03191629c99962428068978759574ed430f725e44d555840e33353b22627616e66b2a5684cd6d15133450c5b8bf15a0b72daa382aa6e66a7648c19aa19554bd25) (br 104 (br 146 (pk 6 9 0x633dc0c695a8a30c30ccd07597e30d330a30852dc6189b97e13e1065f99a9d85f8cd48c30c9d8a19472764cd6d0b699a2669dab65852f) (br 176 (pk 6 9 0x978739662de5f93a13a1932753b3ac0049198e0f74ece287ba8a18e9796a1432bea291337c46c064619ee0ba154514d291b5dc6955b4bc57c0652f48ccd) (br 206 (pk 6 8 0xc595f02347156d3b13b55c35a4bd3b07b25e66a8607b4ec4eccd1cea8848ceb17730c1c52f0b708b3acb10710a317e978fb335a5) (pk 8 14 0xf70b71868186199a9d92325e27648c75cf2a5eb681060c96d3346fb2a25e5b43dca3aa2a284e8eb18e37c185454cc39c6b80c8351452ccf70733ac13cc70c737c0547382dd034ec16c739461d6514b10bda8a1ee9da5e5a8538999461453dc6fa5e1469e851986308af8831232c41ee598af9be28c63a5e03ba5e4198666b8a1862fc1c4d7059a062965f9ee16d52ceb07117e6380fd4737c57c3dc75a662aa0e2999460eb4cc9192f13725e8197e1d635cab0eb37c898c20a360451d6d17e09628c18c97830d4725e41b62aa99a2e8a3858a860969795718d54416e362a881edb140c35c5449f1620aa9799a9d80ad430e757ceb1230e751c0c266a5eb6aaa14b4dc19ea19ee33eab91b05faa2045544b6aee2da58a8e0020e2b991b0715ec555430b15b52f5144bc28e5fa8a02a335770afa5ed491369485)))) (pk 8 13 0x13a0b64dcb114532a26ebb8ab8ad96127a778a5ada362a18779432da2365fa8a979be07f4bc0fe7b83ba8e718a58af3bc33c7b9d628e6544bc9baaa28e3bc5b8bbaa25697e1d631c3ac1ccef2b4a10ef17eb09861be13d4bcb30b30092466393715f00931d2f35c0c69d831d432ae51d95035256a29c601587e9799512f2aea29de0df5dc19e718478c735c9b9620720e2ad9472ae07157d450715542cc6f8c71a15156d4bc8505b1620e2aa87b8a196d4bd45584b514726e37c26d2f13b25e55cef13b1574bcad13b1cd1c34eda52aa1a54bd45584fb16f26e3bc0c60c95115e1de37c7b51c1de3da460df56c65ca395b5b4bd8ef4bd25))))) (br 98 (pk 8 15 0x561ae998730e714735d031851474c432c5fa760ee6b9ee0d752c3bd0328c13ca288181ba969898e13a13633c7315f40c1cc959434cc929d61de24a2a6989ce1ee7597626605ea3943256266266a9a626f8b08999031769d84ada51be34a999d60bb1bed2a6215351d250919ae2c25cc28c4cceb1763bd574ec55c48ceb50c37c518a58df3ac37c77a66a9875a4a1ae1d6928ab9f625e6f8374f70bfada6ba66a2b922661ae51ca1a5e48c4bc64ca9a662daa3a8ad88c22c651451cb6a6650c39cb68a586fa8a1beb7aa630cafa560d252c52c8197e2ae518bb0612e650cf74ec0aa52c52cd731c5d87794691aa21f63ac4cc6897e0615b451d2315f40cd70c70d740ccf06ba4654c40d3b3bc26299945099a62256a2a8e6f8998999be2e640d3b0bf0fb35c6385b54737d454bcc1) (br 110 (pk 8 14 0x6625ea28818f228e44cf119e226514d10a592f226309860bf1e4b50bf0b328c214eb05980210aa99e232c22c5198600228e3dd5f00130cb526c2aea38c31472963dccaa5e082186979230f727625ea98a990a4d89196ad885f819aa62be618a993678ada11b4eca286f97751c004b781c9bea980f27ba760f29992326ed88515a5145584a98a295308551d6d3c4b716d1630f12c6bb8e716d4bd4712f1314cd4b098aae14e2fd4733c5145cd471ce5b80a54b0b6a5e16d72547184c305fa8e1ae2fd572d45cc2da97a96d89fa2fe2464ed730cb05a9ce9da562ee0b7274eb0b74ec5aa6e1d608a3f8409fa0e6518959372d4c3226183226618959ce1ee0f77b52b226a9a8a1235dc4ac3453739c674c369551) (br 90 (pk 5 10 0x4d818e22a662768182689eabe9b8a5a466b8cf0229ae19e28cc33bc1065f820936284df) (br 96 (pk 8 16 0x26212e4c48981157733d570d719e286544a5aee07f35c679869b83f8afa6655cef1451fa50c778df173286a883d94b1932969b8fb173296958b9878a56c289b9431432e6ab96d65464d3d5dc0c74cc9b90335c578ef1be0b73444d94603535c6fa7a1064a986a3851ca889eabe6b8ef05b99e3bd9b48c65c9996f2a22c6af8ab99e2fe2de898988515514ad5737ca1837c6ec30cdf5fd6d0df1d665c6156d4ac0e4a8a0650d470cf93d57c2966b8618eb37c6d8cf54455d434dc0eeca89da0677aa62e62e654c9d9de2663ba9eabe0c70e49da861ae2c6a19473f430ca986fa8eb68c993755c2e660d4b0d726e1be30d6d51c18e688df0db4ed436940e4276d29de2961aea3ada28e099ada6ba961ae9e9fac28b981c800a365ccd2abe1f644c5386f936b680cc3593b04f30cd11961864d97350c2bea180ccab8b9ada5f89b36c5cc1756d35cfd5152f) (pk 8 15 0x54ceb4dc2fcc30c3286979130e72461869798e0af2262865d8c74bc37c978bf54cdb02aa4a4ec4bc9dae60aa9b892a5644c4ac89b4a2ae1331ec61aa630aa58a38c9aae52c52cc34ec89ada1d625eb189d92f51428a97b4aa1837c851131834bc8b12313754c978c328c9b0155534cca18a9a6e48c3dc999570a19ee55d6d4ec8996e226032998065574ec30a5f80ca76a3863a5e15328a788a2859aa64dc8526c0cc515531454bc9180ca76a18a393724626e22d3b22627614351553214b76c44aca18c18c296d52c1ccf72866181f545143275ad1c930a34ab69ad05fa6692aee28e1ae29675a6e26e4cc8189b9d69283dd330eb4ac3ad43515530bfa661d63dc6da6e52c95abe15f37d1306d9e231e7b82a9d61d64e89b8a32061ae0c69b9733ad854ec0ee2fd770bf39d23544d1))))))))))) (br 115 (br 157 (br 132 (br 110 (pk 7 13 0x3ec176a9a6e56c5eccb09b0718e265abe3162aebf8b38c9a8e57872c810b19464ba5e25e28c10a688e314626cf70af9a27599615e15e519861ee2fe5187b84a8db5852f2ed4314717f17eab96f1f60a996a718214b534451855ce32fcf725e14608334457cb09c654c519ee4bc97054d6f15e7b937044aa6979765b81e5672de2ce5bcc32be2bc28ccf15715306f2d56f14304f54d5f051996679ee0af30d2f14b04f9535bc21ccf3dc56d2f2ecfd) (br 104 (br 86 (pk 7 10 0x19e2cc458ab89788750c4bd271e510a3884296e57802428ac8a867b8048b1a8a1f6aba5e24ea592e08d6441a80d46921436850c6111a1289398113762c4dc0254324e348aa11a28a614251c4a30929431d64b8a302515f61428d25214b1) (br 176 (pk 6 9 0x1f62a628cf70b79ee4bd7b1bf0f75bc97a861962a65b8a9a5eaf85a825d854bc146718b32dc1ee718979661865fa4a0aa8aab3255c5509f1c4a319f0721c41c5c515f55cb532d27) (pk 8 14 0x7b8971c51bf56c51c93aae59caf1272cebf8518f72ce2ceaf87d8a32ce3dd570db17f28c552dc24e5a87b92e2be758bd84fa4e5199638a57cb1851a6e5e4c28eb99d1c9714715432beada5e1ee59c9b855c9b0ab946939960cb6b428d910579ee04f2bcdb0f760cafaaa2ce1d65bcf7515430712b615f7154502d24e38aafb0a9790a2fe2ae57857ade10a38c6bcad9572ce57861ade7b8b397f2de8185195b4bc59ca18a9ade11e28d570bbb767b96e19f3069b858a8e5fc2152317f16f3dc97aae25ea9af619350c5ec5b8cb30c5bcab865ab6718fe86dab659c64cada6e26e5b8b79931375ec850b70af4bcb38f681abe08f194979830a32cc2d4cb1950a333ec69832c413e4dc5f8b304f32d9318b5dc13c0cac9962adaaa1963225181ca5e16e28c97b06a98718f708732c5f865a5eaf8178979621627184bcb532d5749d25))) (pk 7 10 0x16f0bb27c21cef2be2de52c13a279ee3b821c970ef2ecad16f13e3bc9b05b0873dc9383b9d62ce56cbb14704f1d6ad95f6943ac59cbb58c2ecb333c48c166618bf0b7a862b6978ef1362fcb936c49c2ed2f02b655d2738c55c9b494b133cf1))) (br 188 (br 120 (pk 7 12 0x1a232a554ada5e17e2345b8ad93657c59c9788197e6b84689b03b92e26c5990a6784bc6d0c22ec4e98a9286b8ad12f31455cbd85cada57c7785c8970b951c779ae09b48c818459661364bc5f8f62b4c54947903dc91ada49c144b71369281ca5e16e3bcad0ad394644b092f34499) (pk 8 16 0xbf1ee0f225c588f72b41e4588678831867b8bb32c2aead8a5a069785981bc4532c0ec5d9272b4076c19ee0b30833dc790d28f2cc93a06a0f202aa59961867b8c2b085799304094515a56cbb12e49ceb14540c0f6ce98d04bb522aeb6818b1a515c91a90311765cb323685140c5577241eeabb320b32463c9996347e48185c9a96659d274352ab8a3b5a2bece98d28a30a4a0cb25e418b08cb0b74bc349c62c216e4c94630a1ee314bf04a93212e67c790610bf1e4c52beb09d60791324d8c540cdd16b0eb1364c87196e0cb2e4ca95a40c6548183888513ad88d88c22d52f0eb10a1a5613445bc2356704157c2fd2706895a0c23481b84d96e28c024710a70bf2be6d8cf2b4790b70cb1b64d859ccf1b6568d1265571452ce15749d4b1b60de7b8a30b714b306938f70bf28c79584e5)) (br 196 (br 120 (pk 7 13 0x25e1626182152f2e41d62566d95550c978b58c309b36c3dd612ae4bce526412f30cb904db0e32a61932568958b692b2e4fd0599460fe428714cf30625e6d893ada4ac30c6dabe51c61c5199f1835ec4dc939d6aa9722a612ac695a928978af947494c5) (pk 8 16 0x1dc61d3d72459c6153d6c4b1865b06362392c69635b430e30a561364ac7159560449c664eb0c33dcb1abe15f27459da50a32dab1a8e12b72432a65b3235d570b554449c5693d12f02f15f50da516d2ce50d631666181fcb70ef15a1665ba5e1624bc7b9fa5381784d9fa2c656826dbb2c64b858d432ae519f617e0ee0fa9e89b3f4b50012aa2be554b693600237a4aac20bb59c155612b457cb0891aaa9e89eb622ae09b25426dc950caa80d5c958450cc2a7a308918cb0a331a19e3bdad1ad67440da92c669543059a8655d555449913d0994bc2cc7785794e56855c469662fc4d9461b14f42043b89b3dc1fc938b19762c4ad14338a978a330c2ec428a335c893942ce61826c614bc4ac2d4f71f65b8388a19ee286818fd0cb0f757c2d4729363624acfd1846949b9432aaa89326e81a92f0c09513f49792e14e5d85d8eb0f757ca3a4a1616f4928a387baaecc83dd4313a3f551264c5)) (br 92 (br 146 (pk 8 19 0x1e225e8183b9033dc40c7b96a17e7585f94615f4ac5f89b07725e6b83ac850f628c72450c4bd27664519321321ec2065f8cb02d97e7587892728c851040321481f87b1046d0f725e2643accb146288604cb25e11a6d853a060324d82a9462c8538db0db28c3922a8a326c13628c65b92938c210a589a20ee5bc3dd5f0b127c6b9fa15727caf8c30e4a56b38308eb09b40c5d9b60ee56d2f3149d0fb04dbce2fc959762560ee59c59d6f13e5d8939466583c50335c1ec26c9d0cb3dc48cf106593648ca3344206689b60ab25c25cf70951b63dc979766290e16a2a65185bc939467885552f15528d031311034bcbb0951b6759661e226c5b87f15f30c9384d84d9b630cf70550553dc56cf128c5d828d032d45fc344bf12733ceb04d9b64bc264bb31537) (br 126 (pk 8 14 0x7b95b29697853abe2ce2ce3bd4b14357da50a5a5e28d6309b2cc64ccc92b0f70f725c58c4e946618438eb0412ec5185193d49c21cf715f4acb509714613e3bcad3eccb15b0b7a0658c0b6bf8eeb38b795f06b49c51cb79f630e5ac938eea583ba5e0390b329d7f14b2beb584e96349c58d2f4f4d70a70a9a063dc7d807e1e5032de55d670c33dda50fb1364392e16602a4d8a8856b32b584d897ac66197605321cb183ba5e3dc29c4389396658c66453b2a9e96a6785989594e1664c87b92b30c2a64389b2560d62c47b92f12f3eca713200d16c26c952564bc4e9864b85449916f30c7792f2ecc5) (pk 8 12 0x2c61689b1b60f728c1ee3f9ca0eb5449d34413a75817d273943449b1de6585189d2dc2864b8308658ee4e98a13a0a33942be4e9b612e678ef50cf109714b3941665a86d8fe308c501ca6e05aa184d99e072ad9e29783c4990eb1b62cc4d89396f28cd113d33c1cac38d712b2064dc394b3344b70a313a2c649c50c8d3ac28c7b836a4e3bce532c32c5187046133281867d6b0b3344e50db19e56cf14bc850bb14626e58c5fc779761e25198626e58c635450e5654d10f733c28c67829ceb1b614326ea894668aae12e28c28cf71d62eccb072a6e33c30c4b8bb146ad9854bcad))) (br 204 (br 68 (pk 8 14 0x8515a2aa166a5877ab61573bccf0b535c1fca30d721420655cb31361d642848c550f726ca30bd95e13d1547f0bb2d42cceb14661a8616b264518a71271271dead94b0b0af61ee49c7f0ab2ec2bceb50c51986569ca0b318451cb50aa0367287b89eaaa0a2729670af154851e25841ca5987d9ee4c87b83b96728cc3033c6b40c28c155032cc71833cb315f56d9f02a88193a4c8818f128cc34bc3dc2c2429e21462aa81897a6e5a96e0554bc7b8d697b0c0ab655d2767c49c054f72cea3897849dcf274c3494d1) (br 98 (pk 6 9 0x2546d94b17e2be33c5f8f215f36c05459d252fc9d0db15b495030758de55c1cc81a4a17625c2ed432063c864c7320631a55cafa8630c9d3dc002b38458c68ee02a2285525c004bb0db02108a16477274fd) (pk 8 16 0x4d8c26544bc2acad0a28dda8616697a7a08228a9e8d2ace27aa1824ec6ab69794b2b43f49b18d09ea4e24e7d8f71fc49d451d628d6130c2ce1f69e9fa14b14661a5e6b851451449d552b697859a869e855cb31deb08a193d15728c7b9360ae24e7587b89ba4e618b30b38768195a6783ec7b8bb5144f449ca195a0de4d8da1ee7583885999e5444d946659ca1fa4bc2067799e2c20e297897a7a6b81c5230714bc07c5b9ee65865881abe082779365a836c970bf49ca58399272960de1fcbf274001105271271fc8512f15b49436d511250010012cd4313d5449d40c49c4b800a4a28c2063887d9271161fc519861865f93a00228c4b8a1a8e544853dc14755cad861aceb68cb8bf29640c97aaa3222ceb6897aaa2a8084978aaca9e21270cf40c514b30b31f6b0a7a15aa580a4011361032bc711031fc27a2a96e5184f46d10a7b8169570de0aab094b1032152f394d1))) (pk 8 15 0x14e2ae1667e92f35c4f4568d28b32dc48c9b1de6583dd0325e15a146599fa1faab87b936584cf0cb0f72066783f8b74bc55cef1633f5b103f8aa1964d85a8beb623623adc91c96545854512f1ee36c26ccb186d2a8603b136618a189b33c30cd73f4610778f750c61d571574dd5103095e26e4bc779762fc30cb087baae1ae979ca7889785f85f9ee5849780c85f9eed89512dc1ae3c81dcb516e0c261ace061694caa62544959fa6e85b943043a86759030090abafa928b094b1436f5450b765430c7b89b0f750c5bada7889587ba86a89a21231b652c97097837a864e92540c3f44385f9251251dc9d3dc1ee36c9720652c5f9253ac4bc3dd252ec1e4246e4891aae4c455d2b3f43f52f05db920771bceb0b340c26d4550c186e48a18c33dd610eb1231573adc94946112b0f70f74acfd0db1a53dd43544c5)))))) (br 145 (br 146 (pk 8 13 0x25e0a2a390f05d99736cc183445b58f19ea886255160c344c78cf65d6723e19e23e23e6d8bf3442eec98bf2da62818e5c9b619e519673c5473ac0c525c0b128d571671a2314eb3c54735c3ac25cc71932de07e5bcb396e68859cb73c425ea38cb0eb16f2ae639e230e15ec98f110f60c0fcc998355c28c5796f59c28e638ad95e978878a30cb31c5796213e09e2144b8b72bc979b668a86848b69470bb17e31d570af09b2ec1e4b4a0616f51cc731531) (br 126 (br 132 (pk 6 8 0xab859ce32c2a18ca9a516f59c1d63c97ea384c9c516f32c264bf1672ed4b15715b23e2fc31d6751c55c1dc2b4cb59d4316f05155c55d6752cb9) (br 180 (pk 6 9 0x2ce988b3ac6a3893a7a2c6a88ab875a861d6a3b2a1472a62d6b186d8bf55c50ceb1e42d450cfb08727a6581f97e33261972728759271474c4c5) (br 92 (pk 7 13 0x177654eb21e5bc30d5b058b064bd570105a95b4ad90f15b1f63ac65842946b38ad9e2b18b6963014ace2ce3ec61b92256c0a62a98ad858aae32632eb79571473ad6750c5b40fe778b7a863165f92b12b286d4814c95ab651cb7ace638779572de59c21cbf2562da4acc316f5accb0a71c9264c552c714c28ddb2a07e33ceb2c60c332ab1b5218130c4c8a72dd3d0bf0c397959c256c998958cab96d61459c28c5f8264bf30d6d71551) (pk 8 13 0x1952ae1e2b18618f10eb2d472a962ae3c4184c550c3145b4e50c3ace34695b0aa893d14b32a0f262a620ee1863acdd0db31416ab38e5167315471c55442dd3d66406137478a8e30aa893d62432cb38b10b386a6e858cad9671e46eb0a08b19e1310fd851e4e51031670bf36ce5654326b39850db3943b63c98a4c84586193278825e5fc8b1e424e3ac7913a13185493b0a4c80d4790611d64c9853745a85bc7781fafe2ce5f98b1b63c8993941d64c9e2a5851d6354579)))) (br 176 (pk 7 12 0x12e30c2864c9d6cc97916a1848785b90f1a921e978c696f59c28cdb0b3a8615e1c6c1a4ea5a1234a52c52c52cb7aaa29659cbbb4a16e59ceb50c31d6d37424ec698316750c60c32d7952c49c2f23ca9624ea498e2868798a2da25e938c50d4a5e2deb3a122aea58b1856a4e5b4694c5524f1) (br 86 (pk 8 13 0xb785f94b49c0fc0cc759273ec59c2c5491725a4c308f15e5fca585453d49c9907f13d49ccf50c62456c63a922ce56d634bc5242e452d4949c49d430fb0b75e430a621f650d6915b2ce50d5155c26484893a5e24e0a359d0950c39426c525272c69798625e15ea19b6788394970b110a758a194616233c9798e0d22dc5ad515e449c50d951633956905ca4e24e18ea19d64c81f9670c287ea581f8eb02531c1859550d093442f25241e44ca62638a59492d6079265433ac2c450c793c4c5) (br 98 (pk 6 10 0x172196308f1029d5714950c978f23447105ac93a862929798e067a8ea19d643c1d665852ceb50c9790f27452c59cbf8cf50c8190f18499) (br 120 (pk 6 9 0xa486d9a2077ac64255b1c61ca4254b292978848c30ef19e30c30c8496f1de6d93216e3064c9671b61c6978a3a126883e849c9930c30cd139543) (br 104 (pk 8 13 0x2ae4397242447c9e884838b262f25a4e349c206428b92f2b6a5e24e3ac2ce7590a10f1c493ad21d643cb906d8a238c52c638abb2ab390f17f0db63c5792f35238c2bd670c59468790a84a8603f31c0d21f9ca08549cbc96a43c07eab85192f03f59c6d80a81f95728c6d8af2154312f146a9a125b89385bc5fa4e6389394b2d67580cafe1965b8a58a58b706b15152ce549c2bc00460ca395e33d670af19ea89d6a18008005270012dcb398e29664c1acb739416e31d2750d2f14343c99) (pk 8 12 0x6151c2dca897e5c89386b95e0c31f6a18a1aae519120d209f52452c9b30a1969e8abaf23c897849cb6a5e618578bb35c891c450c2e4b708922c29645af242826d4b067a4e9e88794b1830b959c6d94b3ac26c2cc5bc33d6b18b61d514f413661a9693a860a31ae36c5bd4b26c52c8955c2ec6b8cb1896142e4aaa7a1a932ecc8c28f2b684494b1a94f5634bc990d70994c42fd090712a252410a52ceb14b31c87932424cb04c986296b18524b74252f0c709918914b2652b1367585bca593298813cc717625e2aeb394b132214890c312f2dc9b01f97632c32cc738d0950cdd)))))))) (br 151 (br 132 (pk 8 16 0x1be51c37cb3aa656ca584d85d8ee0772ecc750c47c234fb1692a6495031672c220628c4b8b39bea98bdaae5b8a98715372a681abe49c1f425cc30af8aa5b90f10359c14637c2bc87abe59d93195186645690fcb2a13ae4ab6928b589b18b15e58cdb0f721e6590a13630c578c70f7061655252ce2b6438369565682dcb3585431270af1b657cbeab60b6c98a18a1b26a2855d276154b34451417ec28aface31c524cf40c1ee5686752531c5144955b345430ef04d97224a68a860d150c614ef56cdb3c40ea4289929256c694a2ac21f655cb0b122c654ca5862ca9a6e2d6b3a06af8154cb0bb26c254638619322148907118643cb39a20ea59d6150c2c2524bb1b110a1964c840b125855304c91210a6886198b585432dc16a30c514bb3ec30d4b0a332ea18bf3f4dd) (br 177 (pk 8 12 0x11f1de13628e47cfd37421e3098a21e688779433c443c3bc8f86f90f3146110324e28aa19e214364c36c5ad5f24ec2843cd1514850ef17b4dc36d670cf50c50d5b2b463ca388fa86286a59fa5c87182ad6740c40cf10bda069b831c7e92760c40c638fd1ba345a552c6c4bd8156eb99b3f5670d89fa2ce5cada1fa10a36cf114b2e4ef515790819de32c6c56d23e2f6306a99574dc0891ed9310f374628449e21a9394b950d8915b23e1831892f6a3a069b83455f15f1de72a7a0bb1be448f291f2e46886e8729a21a206623ed49fa5cb2aa1836cef0ef59c62cc886896b6ac3bc68b42a191f51569) (br 147 (pk 8 18 0x5b464c3f465d250c33455b0c9932aaa862a650d0315b18355cfb0d118a5b416d64d8517e7e8a195aa58ad99318d17b5842dccb0b731c5845699e64d430c995aa5861a0627a1ae16d31cc352c33c63a860b68191218e112b08a1a062867184ca967882a8850cf2b62147b8f14940b5930cb0e528ac9a9606d00428a369ee12e1fc2cc8b394fb14728631cafa060b73ec718274c730c40c71871ab63ed4715b4f4ab8728459862aa71a96449a21431f6c99572be1973441a2a19ca5543453d56c30ca18554d156cb6a965cb32306554b0856d7b306a3824c1a4d10c35555b0689f6c285b4c50c334478b26a58789c62d681af20cf4f432d5307299ea1b122fe33e5855b0306adac261a860f22fc19e4ca8606aa59960b35845f9f619e8186182ccfb2fc40d97145584c516115b52c162619c6186819e2a48515430a4a8a3062b4a2a4a6285ac5ed4750c28e71ab609ec195734569) (br 107 (pk 6 11 0x14514515b14554c599faab81e428c992dc54cef0993f4bb09e9fa578108618b0b46778bc83cb526043ecb93f54b1c62967890f) (br 162 (br 180 (pk 7 12 0x24a2c86295a2be718578b93f41a4688cb3940408b2628d13ec1ee2c8db15a30d4337c33c73c17281a4a6284b8df3449b0d121459c928b386f98a818e30af84b8b93522dd432ce818a19c66898e0b21a920438d4307959cfd10a6e91f) (br 92 (pk 7 14 0x73ca307dc0e6f8bb0ef3c4314fd0629361f62fcfd16436c3c4cc9a242811d430c559c37d5f2ae5e58d0751a25e457d992c421450cad019ada7ea9647c37c2ec6597b2d6a185d877af22cc6fa060599be4d9f66782ad832aa5b4af96b1972da3bc37cfd54c25c6f87e8b21533f49b31a7d86a56d52d85) (pk 8 13 0x50cb68429ba0fd52c878c72062a60973dcfb0fb40cdd1432063ece51e426cb091f0f716740c60cfd21e6e83f86e91f3f4e518459ca584da86788d084b9ba32660c59d432f61ba7e9f616b50c65c3454359c1b6c598d32e32eb5abe8181fc26da93745b59352d9904cada0fe7187196e06a55cfd081ad6b38bdac21ee37c37c6584c98664d4b0618af59d0331410ad886134418a8194b1672964c9e2bc81e4ad081b264c8cb91f0a5b2647c790511c437c5d86796b40c87843d931e49906113231a3c8b12b431c87ac26287246116b0cf3ec7914b2062d46a418ae4a0643c610e51b140c878f24c8a18a19beb09ba01c9de569613c549))) (pk 5 7 0x6e8d2312448a195b2965c840ce50e50dd0ef3954b2645cb321fa52c47da90fd66443d890c552581)))))) (br 146 (pk 8 15 0x1d656c2fd5328647c23c5f95f1450af9965f9be2866386f9869586d861850d7b0c319e31d5b38d270469433ac3acbf14308938cc70ab1d667831d5130c36c678ad98658a56788a287b827c578bf3ac2e5453c432ab397b17e2cea894564c0a2b38bf193514df4ac3ac658891432e416675861ab61669589589932c719ee2565fa4e1b6878b11930eb43c1445ec32a58ab6718bf49d0934418e3c83c92e2de24ecc93a21e24ecc8c216d26c658658959ee4e86d98e0834ac9719359cb9059ceb17d64d2b0c99ee2fd275e47e40c5b12625b58907b9721ee2fcb38f27882e47915e3c43c5892c4c5) (br 171 (pk 8 16 0x292196146ad8a4aa6758478a30d1962b58265c35ec22cbeac67d82c47d9632a6689c618a1962dc424b13443c4e350c734a285996228c5f84598a3443ec22468afe2fceb0589a271b061a231460cfd06bab67585f8518bf2d6c99b30519326895332c848849c6a580845f8109b62a6a5932126196598cc9621b652c1d6274639ee36ccb1530551d66d92e4c875b12628308358db0013dc32654d4524ea8932688198b714524e3083acf7544264c50539621965f8a9a967e9721936541e46f8b930a3153124eb48a587d162448938b10b13ac54ca187ea8a6d8e33c52b) (br 126 (br 120 (pk 6 9 0x13230c52cc516b0c728c5b4ada965c8b58db2b650c7196239e2c422ce317e172a5a4e0c70bbb265ac6f98a3c8638c32642742ac619be1be30cc72e52b) (br 132 (pk 3 4 0x5a9f647cb9) (br 92 (pk 8 13 0x72437c5dc638df56ceb0bdab658cfb05e5855f4306adb26a593d13d50c2ac54c5592e0b26283b98e0ee6b84d8b398e2d66b94631e58c5fd770af96b6156d1674c42b55b136a582b414ccf3ec3ecc314e26cb10779ca2c63bc4d8b3a866381987596b59cad99e1676e4bd9632b62d6a59ae9ea0643c5e41f6398ab40c544628cb24c1ac0a24b92a13a5898634628ac399554c5ec59c40d955a4a8b120734c46182756917d6652734a5ec59c084b140d6b17b2d254543049cb394b17e27cdf16a6583dcb394b37cc564d2b) (pk 8 16 0x8f99e306296b19532860ee0a72ac5199e8191f1e436c9e89b146146678a18f709b254a584f4952966384a93d33d2723e15e2dc58ca5a4e6b9321461c61dc0bc9b08f1364c98e13615b6145189b264c305f98528a3c8a18bf09d30c994ac879ba16330615f59d0325615f4ac4ad8513d395691e41e4728bf1634f54914b0f71461ee639360ee47c30d2b3741e46a54b24e4f4d717e4c96a2063dc5145912a35a2554912717f4c45acb3a8a2da4c493893b4aa48e78a59961f612ea580a8c9a8a02ac2ace8187593132624e64d85167326a2a56bc8f228a28a28a9591f544054d48b1931167514959b60827b8bf18437c0544da0601537c678bf3ac4ad4507549c8f85f8209451d46f01524e6b8f21671e43ec64d2b312c28aa25647c0549596708b185a5254993143ec538c715b1f6628c30c549c514cca56624b1)))) (br 161 (br 98 (pk 6 14 0x2889703737ceb24e1be49c9d1049a93ac610d48c25c81dc98a0649d4915131658c9896d6242b4b121e5a42b4f1) (pk 8 15 0x6d8990cb1b6cb84ca7a07949c2a293b925684490f0eb21e30836d5527a59cb196d6c415a7b8db545890cf1f619e8196d1932069887584d88927a2c4c30449861327599e0394f4cb49d9904a8fb49cb387d9b6a481c5951671b64f5630dfb3a206caa62b485182dcf727a2c52716721e032545272c65c8b38df0554dca88a8a4e58cad0cb0af36c5183959559cb685187296e9389eac60e506d3acf70eb36d5121e4c813d630db05c8c256b2a2ee655555a436c4f8df0818a27183ecb52dc878b197759c6a47b8b10b74dc60d270df43c3ad67214146ca851ace3065595a849a20c71c41c4cb0893442a2958388e5344990bb9a24284c9895b459d630394715a44ac994c41c681861a1e19540c28cd159d0937416259c6d8518ad34431d6340c162638568b6946688cf3ac31ccb8e315504b1c67b9a2938759674acf1)) (pk 8 14 0x2ce628629ee1a2314514988b69f6b3884862a625b55b40c136ad8628ad963394fb49c2da6da3e17e0fa939311932a22a23c579151172cca8a18573d694ac2a256c394a895f0f75b46296615a53a0618e28a6296d3ec57cca8a98bf186b6862a621ba15a628a88c53c5452d29583dcb316d3ac5f8a582dcf73445f8a598a7d85a8c72d22967d860cb33ac5587d18695a4ebf82b52723e18a49cfb0db0a32cc4d8fb09b3743ac989691ee62a060c557c54d932a25a52b6246646195b02914b0d132eb6af22963dc31cd10f717e72b32b59692921532925f8b5a7ac484c8c51832a63c8a2ad20c73758905aa4e16a5a42e4b4a8a6f82fd2731d6b4ac59c588db43ccb)))))))) (br 145 (br 97 (br 132 (pk 7 11 0x78826c36cb731ce317b3ac37412e718dd31c1322c4bf1c6374cf3f43742c4b39c61c61e2bd9b62ce75a8616e0b71466e8bd9b60af36c5ecdd5242e65a4b3a06a39f69781c94720633c14e32d4b0b4b222b6b394b50c2d450d672967e9c693851ca19d636d0f) (br 92 (pk 7 14 0x12f12f3ec3eca192f33c3ecd72261fa16f286b3a4e2fc147745274bc2c454c5ba5e25e5fa061f66b91315128e50d0f3943ec40d2528646c879b61b60eea1829d3d17327a2b4659626786797e2d652c2753d14b27a33d4349c25ca1a3e7589e81cd6d28c1ec28cb552c1fcbf05d27a13a5f8a332c31c10cbf33c15b51c64d5339416ebb8cf40c519330a107b3c4c716d2aa2da56c999caa5a5e0c7394296729662743c4db50cef) (br 68 (pk 8 16 0x16a2c2788179ca7784f5270008c74f4518b6a963c4ef2648782cc8f21e24e7d8668a598e35c33431ca59ca939c60e259c5b4a32660fe5b41eca3394ef05d26651c4cd5b29624ea1849da5584b182c468a4e58ca33c45dc3750321e0b5004638cca9677856d272a652ca19e24ca5e21e34428e758518b798e06a57899a5e0325bcccac27799a093ac2668b1028b4a2744ca5e7896e18e52c27c284c716252ceb12738c525610a318e4ccb48e34bc0c76ed4316318f38d2f3c41d63d94b19d2924f4a5a4e1f658c2923da4e979ca5691b16d0b3a66a98b7a862a26c4b68b7b32a38065470314cd3b0c715151ce31531672c60a299a8e758669a22a20fe9983ad670b18de99a8e28e67828e329de5187196209958d2f3c525) (br 76 (pk 8 13 0x1d613a28cef1034bc87828ceb32c1de7e99e35c50c5f8d70194bc8787e8eb21e3085f92f21e5a9ba18e0da47c28c5fa4e759a216d0952069384a91333c46cd704f47f2ac50c9e81aa5e5a9de43c61063d3d226938af889aaa2aaa1a5e1d61ba7e881a5ea388d92f52c2864cd2f1770ab10693a7a28c4d94b3bd990a321e24e13d49c28d4b3bc87a8614b06b1465a8a5906146b69de47cfd544e504aa4e292978978fd16e26d0322643c44c6b90f36c1dc4d8288831424a8398584cf49c58d034bc1fc4184d9caa5858ccf09d5542544bd633953d08314252c879b6778679612561a25184191f36c2c277a967598209b35c26cef0a70772c226c3ac9995a778779ae6d872a960fd31c0faada4e1ca49d532961a2a1a5e44cf1) (pk 8 16 0xdd11b1fa308938588db0679de38d2f0db1d692a8e0eb2c46d899a5e44d5508da4e18e978db1d61b658436c1f4e34bcef0d706b3bce508da4e4bc758719613bd5552cc10fd0ef4948daa224a28c29cd70eda5e44ce31d622624ab19b64ac11331ce311f3acd10538db1c6978938af8cf3ac29d5550c2b52b1771774bd253341d6335251ae6283a9cab487782d2939c61551c4ef4bc3bc5896e2a2184dd18a0ba7281447109eb12668c50b73746909b034a4e7182e96e136519e204087218e7581a4811ded299a0cf0e4e50ef0e34bcf12b43ac6e83099a0cd1a44bca30c52dc569e2b091b0ef21e03f35d770cf1ae3941b46396938c38d7949c5cc52c9b18d26671871af2b686b90f5ac3bc24e979c615e66871a9616e3bcdb0513ac87a8646c0d4899631132c6ad8b6b1a47d6130549))))) (br 109 (br 135 (pk 4 5 0x6890919318a1ae77a4a10952561) (br 119 (pk 7 13 0xa5898aee4bc695891632de326a5af25a41a4654a58a5ac2bc8bc9614cc54c2aac99515e4b4a4a758b49432964ec25c5dd472a62f2a584cd490a352d611a550c12ea182ca8e929d66283483daee2c6a992f19562417751c9da4a5849794b5e41e499a921333aca495a788b18eb2e41674ccaa829d634bc2bc75a86b481e435cc15b4a58caa8636258d61524cd) (br 107 (pk 8 15 0x348c50a9a9252c9b04294b1765f84fae613e09a214a597e4da660d62eea39531555a4d103b8a60851a45f8bb26426ca72dc25c5f8c496957c5b8a71a27181fc1fc9d93632c970628fe6381fd9f15e33ccd0cf8fe2dc26ccf0c4a76579e27d8788cd15e16e5dcbf2764c45ec688b90bf3142649718e13a28c6383ac773045ecb10b138c264d13c466a8e2762d231ce357d251332961336942c5632eea484cc99292c4852c998999792dceb57d610c11ca266136788e525c55ca313d2bc6042dcbb04dada639c69791b) (br 151 (pk 6 15 0x52c07b2ae16e4f4ad95e33cfb0c094738cb097715a53a9226640c50caf1cab496333451c073334bbae65a45bd672b620616eab84aaf6a98628a71572fc56da552457857a867d86dd572de54ca19fa84913) (br 163 (br 95 (pk 7 10 0x12e38c578628e331c4ec4ecb79f6728688ca8c542431460a567583c834830ac67d825cfb5a44c86285cc794cc694bb8c4a66182ca953264eb0b39d62ce4c83ac7931452c01c02573654d28b194b00935ecaace608304c52c5093f40d60e325d093046888495e2e4304c701cc3150910ab3b26326344973ad25) (pk 8 14 0x993ec1ca4b8654973ec92a620589822b4fb24a668668cb8fb3046245b8669f6aa8c50cd18a57d250e315e7ea121e21e2335251963f563045af229c4c84ca768181fa314668b74956719519554c55c21d534952b09db1231e25c29ccd65458a867586699f2da58c4c4b19620cd26d7703c8dd19a0fb266c49829882dd95424e309b3ac40c22ce518a2c46b4bb83cb2a608654c162455c5bce514eb48654c126426c65458ccaace539d62de11e26c9715612e2ceb798a375093f42ee7d85dcfb19a9886687192e2ee78a121e226408666b2a1e2849d6a186289f10938c758851722c614e27ceb0b738cf10478e3424cd494c7)) (pk 6 11 0x1e431c286639822ec728a492533531066a92b184b8cd0a99c609738d5518aa4a121721fa84832e4ba120fd2aa608d284a95e7884d85996e669f6c4a760c54ac26c53a921a24946259550ceb)))))) (br 119 (pk 8 16 0x9e8938eb50c4f56109393632c75aa61530c15843954949d2f1430c50ad3349e89e85b8ad3359516728654c9eac27583ad2713d58c13e4bc26c8b51ca1b2a7e8ca83358950c2ce9389eac69798e53854ce50871b70eb2c654d954f45f9720b954c990e518e0f24f4eb146a19610b099656c2e4b31ae2ce4f4ad96158d2f0b096e2f656cb1a5e6696a1d62c6ad85c8eb54c0c2b393d50c58d6104aa8e52454d433c42a6a199a28e2ce5bd4316d584c725e7d82fd630c99d6b39510f15842b6608a318a3c40fa5ed2731c304aa8d75252f5e41790c51e2335633ac63a8e0893ad43066ad250ca3a6218228658ccd4ed25) (br 120 (pk 8 12 0x5847ea4e54431425c2dcaf19a7d82dd0938c42438cbc8b9494b10e30b718260c588cd3ed8955c4ac4245b9c631212a2c4c11327d83355716d31c12eab8c738c18ab38a319a75a4a063ace08f58c1dd3b2c4fb058ac6538bc9c67ea8e20614e09b304e303496260c669090cd07919ab69092dcfb55c59cb59091632da7dac2a48928fb02c4c4aae7da763a24ec3ed892a60c16954716d2ae929d6161694688758fd1a271a4ea18a38328b72bc54d0324e015916a49c624e6b9630d150d2f) (br 110 (pk 6 11 0xb105892f3f4af0fd2ec4244484c5572ec224af08923ccd0cd31c39451d0919a16e4bcc738c4bc2c4fd40c87913) (br 114 (pk 7 13 0x3ea862b48d84bc896644c489ad225e40c60cb391f3ac4f4d707d58c40d31226a4840c104eb3f416e35c9885fac62c693982a48519125a82152f0349d644d69344182a494304494602f1a49562415d3d0b39433ac9393d54c2926590f4bc89932058982ab8a89fa18255c16a1c96d0b155d471e41893ad575241a4ab93244d79) (br 113 (pk 8 16 0x1a40f2aba4e236a889396d18955c24e34aaa65547056c7949d2f5e455c51c5b5573ac30ea18b51832ce2aa55c3f8a716a31d2f5e527226a483adbb22663c3ac939135556912f4941faab8a9a4e0ad5bc31d2509893b4942144b93b2deaaaae15a0c70c7644b3aaaaba4e588184aba8e2764b89da4e5fa1225e18e3ac89ad218e448af92708524aa3a126881e49b15749c7d8c293b0fe13e2045893684818d6d27607955ca39d62bc3f8ab96949c54c3f845a4e8498206093610a63ada05b2d5274bc212ab85898e28e75a4a46ccd) (br 102 (pk 6 11 0xa387db122c426c2c55f18aa18065495842dca30791693ecad041893a7a26c254ad29c9594702ba920d22c5473ecc123615151d25) (pk 8 18 0x47c26c5baae10e08e2545691326c62450d2728e44cb729c3062dd573ec164939470872dcb55241064384294928e0b2ca97e25489826c6966c554ca963226a993210e44cc08a49436556915f07db12ab86255752459c2e639aaea38136b6973276ab8c1ac244d5515727651d955e455c2153b0c9ace10aaba8e84859c5b9512daa394349412b25449c5b97eab8b3abe12a3f5510bf06097e468b3957097494494cb27d470bf54c5b458c8496751ca99623122c54322618246cb1a7a5c8469511514949e9130428325885c91b24acc88d8dda86495691570ad51c2b551236bc89293b424286a99326880e63485185f8e60b915c976240f24b8c498258aae0d2424304b10bc8b3a12589fa08d1a52551c5b418484a4aa986955715326455d891092b42d6b1ac2a48c48b104b9329da8617955ca494349cc5))))))))) (br 157 (br 109 (br 132 (br 151 (pk 8 13 0x1a52de58429d430a754c3f499ab630a54cc984cc5f4adb2654c97314146b0b1219e136609faab94b065aae153184518328c4aae52c52d533ed611770cb1faa58d2abe09ea9ae610a181332999960391c432c51b5e62813ad798a7e95756c2e4375450dd3f41fac9aa614612ea28cb97b5dd610c51722ec334628b926cb08d119932651ab6a19ee06514e998c984b9934cc20cb355c2744b8bb07ba66658a583292e7e87e89992e2b65d94b09755c9931425c12e328bf59c2fd7b29618d56ca99674cc3564585e48b64c1fcb3aa665c65457ca58bc98f3ec5fb0a998c2ab6ab98204c93a788bb1af2ae60972778494fb0c4b266bc26d5f0f11bab396350d03) (br 119 (pk 7 11 0x612642345fa660f2ab8194cb17755d4b04c8f22fceb0fd16e2649707b9325d8b0878b1254c54c970fe11e55c3c4b984d92e5b825c7932d333345140eea195e28ea586798328612eb18b09632862bd770678625bca598354d570c495357c0c5670aab266254716728e28eb994b0b3ac25fb062aa614654c28c7aaa4b87597e2aa6155f09886258cc2aa6aba6660852cc10533ec5dcbf0fb50cb9) (pk 8 14 0x1c64ac7d8a315f54c65c0bd671534ac71aae0a3554b09570cd07116e6895e16e1b4bd9570995156f1610c6aeeab8eb0c51724cabea1827c4acb715726ccd17b18612e578a196e688ad8478aab12c789f2e42cea286197756cab98a1451dc55c9b0c6a86538344b738d5f4942ac5b8970a19f61b4a283692eb786e83c8b11865b95e2c255c0e268883172618b157ccb053abe0d24789f00e46d25cb11762be2bc1e4c51531532964f9766e9fa2be2dc0c225c6698a57c2ae4189b2dc7e8bb953162659ee163013132628cb16e16213632d890832dc8b0c518f304fd55c49454c658589fa4b85b99a7b8608b72bcfb0fb1c64950333c51c6241e26094b51c579f640cbf))) (br 92 (pk 8 16 0x6083047f146ab86255714652d2f28617e4dc1465ba5e25ea19ca2be33c7d8bf028cb74dd2516f28a13e518cf50c2eea18b7a6e1762aacc8728c15b4bf0609f66782eeaa8cfaa6032a18a9a6e286b194b394a74bd0309ba8624ac98a1ab60d118a2aa4da4a1a229c850619062867893218a5b826c6d14b2343c9964e83ed250c51893c4a991e0c23c49f0ada861a23ed575bc5583c462aae30a2f2adada9794615a314bb0b719634a2be27d3750c16ca19374bce53dc35c16e2fc67a6e2da11e628b73dd250ad0538c533c4f95f0732dd2b0a716e5faae15f28e959370cf0b757cf750ceb0990bb29619556d3328a11e1f65b85f93215a5daae1f6a19e217655c2b697a6660817ec4a6650ceb3bc4dc54ca895535c5f8599433951b) (br 60 (br 188 (pk 8 14 0xb089ba4a19e3141c65396e0c515a29cb111a65816e4f85dd5757ccd15f315253dc5dc3dd250f75ac2bc2bd7755c5ac92855ccf334c507297e16e578304b133c7b87b93e15e16e394bf0f7495775b4fb0d713e2ce18a9b95f495030672c62eeaa95f05bace57c1d67baeeb08314f732c20c4980995e1962b432cc53dd573bc51438d570bbb2e9981ae65d5714e9999a19755c76d3331438d6d0a586e06ebd83189b1c63f89285689b197584fb0fb29c25d6d4cc52c20cd185dac638d571572b6305333c4ef03714e28a5ec26d3314e6584d87db2612a9989994e5b87197b28a2ae9995a0b126c1c6ab9450e32ecad3c46bcab86593229c55d7b0e35b44cd5f37451452daf19316130e57ca5a66ab89994e04755ca294b5b4c53dc314b694b0b7554afa06978aa897aae4dcbb897af625e5dd6d078aae5dd5f1775451b) (pk 7 16 0x5b9fa1ee24a8198a15e1ae819370973bcc115739433d1b05692b26e7b86296d3ec314ef06798a4dc77a861cab089b8609de9291b54c2fc2b45d8cb0850fb584b73945b468cb089b55ca99432962869b832a061870649ba362964ccef3041ee5b844cb71667e9ba18f13a2cd57296266778a585198f4cc9285845cd4b2863b8318ca4e9ee1f68198a97850cbb0cb1032dc5d8219430bb56c33ca2ac252cad39599)) (br 76 (br 151 (pk 8 15 0xad9de226296779760c25785797e19629c1c4d71434dc35c67a262be554a5a062ae1cc8194b3ec58481b6207129c2bccb15a1fa5589e8cf1965087e84a8fe7d8c217635c2ecad3c4e505b9fa0af3dc85143051b527e8c2189184e509d1572bc6188d97e789ba15e1250659907db328191b0851455ec2aeca94557c555433c4d114b28a2a655ca303b9464e825da91891de29c9d3f43dcbb0b194e8198a1464ccd7825d3318a2667eaae1a955d6d0fd52c6bc6881c98a26c314bf40c2665b8bb9fa8d87e878892ac6176a9aae52c5b40e44b8bf55d333bcc1) (pk 8 14 0x689e22a26289b8a39373ec77892a06608a19573943946096124abc867a360b72363f4dd0d72367288187eaa26287d82bcf10fd25c8995f35c1ae818ab8ab99e2fcfb51c40c8d8eb4dc1167e84b863cfb55d333bcc16243ec182788af92e4945f83f88f1995ac6592517e7d91b35c1d63ed25163146a18368e546d3706583894e4b80c9060af2b4f10ccada57c3c4b7a86544d10a184d9462863f8c2274c53dc4cc1847d98a0fe1613c533304ef30c2fc2fd1b0b757c1e27d91b33c2be818fb4dc33caf8c484e98a2ec78aae1cab085bcfb2567e9ee12e21104c7d9373045ecc53bd53)) (pk 7 13 0x1031610c549411c71a5e3bccd0fb1d66e91b1ca0c52043951b24a308928668af09b2fc314cf55c55d370d1133296628a5ada9786b9251554bd0305b92f1caab94546c4942bc5b8bf4aceb08b06bac25cc4ccad1c64b8c183f92511638d5720c55ceb3bcc10d70ef0831a27baae46d51))))) (br 132 (pk 7 12 0x4d9862e655cad862aa66585b8ad9fa55c3dcb519a0791667e95e1532dc24c6558955cf13ec3eca98dd40c5cc9b9672fe26ebd963081927304b51252ce7e8818628b093757ca99eea28c68599fa2d41cc5a9ee16a1767eac6ad8c68fd1994dcbc8a999608b334b355cef) (br 92 (pk 6 8 0x618619fa3142cc5d9631791f61fa618b1a06608c53bc26c0f705cb1986778ad95315355cfb092b761debc8428ef5543454340cf1) (pk 8 17 0x2a655cc514326e16628a58c598a350d030fd44ce511b1ee1573f4fb2066e82ec550f72ae7d8b3868a86819e22da2c67e85d83f9f62cd573bc2f659c2d55b2be24a26e2ccfb55cef056a0628c8d9c631a1ee40c8d8bb00d2bcc314e55c234a19462da49c458a71de429ca05706b38d031ee3ec8d9a20459a25b88190a16130c819467883b86952732c30c939ae4dc3f45a9573bc1dea19672aa8187ea2611320616740c830012ace534440c4dc7d903344f1265990939c60fe1373ed573bc22655d6b1030f75ac5383eaae568a33940c24d8b737430c28ca1a06206718ef0af3ec3ed573c461c78840cfb30428644ce51ba20678ad64cb120c331430cd10599030b5214568f20568f26698a1932f6515271452ec2ed57206609de2ae0d2515671452ae779032360720f23f89b1273bccd38c1ee7d8334fb206629ba1ee40c71871877903304fb0bb1f628a818bd9573bc993c579)))) (br 109 (br 132 (br 143 (pk 0 0 0x0) (br 119 (br 92 (pk 6 10 0x9994b17755c28a998aba961bea98a9ab62c656d431dc14ea594507b3ec55b0a18251ca982ad8552cad93614558c3053317652cbf) (br 98 (pk 7 11 0x7316e1931941dd4b28c20cc28bf37c1cc3b92e44262cb185cc5167c09ea5b0a3887b9571450a352d8514533c50d7758428e50c772c228e5fa4a28e08317ea3ac62eea583bab628e92899b0a17752c5dd2555c99143032aa656ca19be12e2b6bb8ada8ea58a38b3a8a0ee2eea58a5a8ed7ac633e58d330cf14b266cf8adaee28ab1aae2ae52c52cabac613a58d332fcc1) (pk 8 13 0x18717e28a2d2a381fd452ce136a3aa628ead94337c62c5dd7318d59c0cad795b50c6a41064db5e2fd4758c1dc17dc52fa17e5d83f95b5dc5145dd5b51d4b08d12e2fc186329631962964d80f97e0a258c9733eed8b095328e56dc54cc19ea294704b93a37d5302fd856ac33d8d17351d6317356c352929692b624acf9854cc2b69994552d570b30a32543284d92e28e29251d6914755c8309d0b729c55c951532c655c429027885a4df0a3b5eb183297728ea58a38bbab62b6a58a3aa658d570510f126c51c67d572c657cbe985194144cf96325d3330450c5a4c2a66266598bb1e4cd))) (br 123 (pk 8 13 0x24a65892aae2f60c532d3317b1573143ed775cd6117b2be37a35e55d7b1573f57352c166279570a5b0ab0aa60cf0c35a4bb8ab9a52f659ae662d471772be2e67e83c4a59a22964d855d7b314374fd51c57c584c50dd3f55356c1b11c456d2533431c1c4cd374132bb98a0973345c95b0f12bc770970afaeed283f86c4715a41c4a36542ee2ee62ccaad2af86555f12eada4a2ee49545344042b526546ea6631ca2abe17233a388fd18d494a2ad234a106374688b91faca8ca93233657d2556c9b0a589762c2f67daee1ba5dd4558543) (pk 8 16 0x17704b9fa3054559c304b3a92292b0826ca754cad82dcf109b33418a1894cc9b3348b04310608628e30a374fd312999364b826dc70fd12e5f8e626616e609892f6bbaae2ce28a09a5ec4ba8eab94632e1773147eae61895a4b3a8e2ce33eb5855d6b3f5490fd56c67c5158b3121731e4fd54cdf0fd0619fa17b55cc11a2a295e17718c01cbf14e15e2c253af61535ccad8a71862c45f8ab9827ea9612e304668b093628ca58a48cbace584ad94b193296326b794726cdf0650c132c334dd0ad8e26886694e57a8606557c16ed295f59c2667d9732cea984d84d9ba32a6686f899314314314bf3054917b0a2ad2b98688a70fb3156751c2f6b9a961f61f606e5399a077314c102b3c40a6b386fabe52cb91ba14725c334428a39821064b96e046539a20cd29c2d24b8ab3446e95e10616937ca762c494a28a2864c6137d5302f07f28a31cdf57ca593628a0ee6386284db1a5bc31d4737d6350d03)))) (br 92 (pk 8 15 0x1ca31c6f837cb707550cfb21e05e5dc4cca59be77820cdf0c13ec4ccef21ef882fd9702b296a1815ab4a867b81581597e1be569f60a1979214f13bca707db2647c2348fabe072b394b17706788e7894b725c50f12f62f67b864cf11827791f0fb5dd570bba8610aaf86f9f60c2214f70f70bb8724c8639432b4e51decc8b988190f30c47cbbb520eebc8a3b1221e4c842861053a8a818234f70b72fc08281a4a3da4c9be688a284d83b9867790f30430c14cfb23e2fce55b432c24a7890a2e6628518e514b3dcfb028d452667885d957266609de43cd709b0d79e2638a199e0c25f8bd82967295a1e24d8d101c9ca9ea86538a294b2f21caa3ada09e30ab693313355c234c50c151411c51c37d3755c11653a8a789deb18635451452342669e95328a0b14ccf12dd13) (br 180 (br 137 (pk 5 9 0x2be18e072619fa0bf514df1450790ceb1aa491f57c0f2538a49867e9ca1864ccdd15327a55cd1) (br 177 (pk 6 9 0x17b51c26eafa7a0ee8a26259524aa1850ca718628657cdf24a1c668a8a01b9bea286fa4a1bed79570c307e8b2a298a12e21437ca292514e2c8418c290a51479334ef) (br 162 (pk 8 16 0xfb0df40c63863a4a2062ec6f8c72b40ca3c8328bb06540c638e34946a4d09952b44299a0c31033ecfd3742067e8ad394176328afa661331944cc26d4337cfb23e608164df05910a8190f3443f41ec4291f1ba18e7e84947b0c75ad370651fa4e8929663c8629730df50cbd91f0df0654ccef0ef2141be3d9fa2cbe23b60ca26d4324a0f25687783bc79039615250ef214314e095a66859c38d433f4429ba1033f450c998c7102569ca32e24a2c8e31ba3dcd129c4942f657d030ad3ec7908182cace7e9ba0a1aee568819fa7283dd2534599) (pk 7 14 0x1ee2a8779be1f672840d954dc266caace1993ec778ce9cab98ca8ef57c30c07250b2a00326c00d733ec2ecef524266b9aae4f41eed78ef2ae9283ecc11471733ec68b620b240c5ccfb49440c206ed9f632632ad88cfa6e92b2e13d50cef0370f70373ed9710362c4947dae655cd587da7ac4aaa21e362bd899abe266778c524a3f42bc7790f1552ae999822ee2ee7b90f344d7)))) (br 164 (br 137 (pk 6 12 0x1623624c85684c8a71be14e37cbf176c98f218e35c38c7e9160d759c47d6b2de55d330e51c66182fc639fa4c83f8bf1450feaf831c7727a2fcb737cc10b73342345b85ecc6abe0265bb263f4f1) (br 102 (pk 8 16 0x1330211c7039684a38cf5cc719a90a11ae6a4a58ab94b2664d8679c6608999a91c6684c0b3a37a605891a15856d1953125b42dacaaae32abd8c514b312aaaee0355b41ec5dd571a15b4c11a51a15b5615146a47196719f65c2dc63ae615e5ed4718635228e71842b2ece8cab120b71dccb89b1c6608f28c095f1822b5950a718eaaaee2da1735b4851952b54540c0fe2e6ab854c853120bad084289b305332f60ba684554c152c055615b45b41be4cc9b296608ab8a5ada2666090a34a568c09b106ba9660b4258545056d573ec296ab8a194b514df5dcef) (br 107 (pk 7 13 0x1322dabc8c08bdadad284e80f84cb5219e5f89b25c12e3b84b936518ab94b09325cc09166282646192e2662dca315e6e838cc0b4a296618af0672fc1e48d16e4dce50a308b1464d85187195e5b8305453f4f114b2ae4cc55c5d84ba66628ab9e27790f) (pk 8 16 0x7e8e51c910337443ce5184395810ef23e38c43c9930425c188638255a535a35abb8c2508a59570bf136818a59de136678de899b5a55d7718e3c85186797737c37d0321e36233cbb90317631c878f24c8308018f20f27795a14321e3087958429c29c31d6b1675e4fd1860152fc59ca726425c5b8cf16f2bc1dc718cf15e819f643cdd0371431e431c3c9fa0722c44cc9b8f25685dc795840f22a8538fb3f4ab88fada4c9ca17e1fa2b4a71861862b5a50395e436261a6e16e072618bf0dd584fb0391435dcef3c4714b38bcaee2969b826d4337c59c37d7726e3d89994b15330e19ebb96737d6d04b96e19e5bcdf0cf2bc5cd7755c2ae7d8c30fb0cb8d2a994337c69ccf8cb96e61cb3a667790f30545)))) (br 196 (pk 6 11 0x44c2043083ed572da60a8e15716d4ccc155455c998a389986190f304584e51baa986ea86b6837cc30c12ae7890358c394c2860a6e1532dd3d44c99) (br 204 (pk 7 11 0x667b9ba2f62f68194b0c9aae52d773342dc4296107dace7e8ee85dd616944956d335450af96d5543f54544c1fa7d94b1de14b3dc18452cd73943ecd15b450ca586187f1fa2dcfb0b72aa52c6a55f1773f50307f16e12e7e83f43314212e5b9ee18e26c2bc61833d732fcfd40cdd1430fe2740024ea060b316e4284b8da7b9a2a2818e6e857cfd395450729baaa93d44c99) (br 188 (br 137 (pk 5 8 0x99099aae15732a99abe5b555032b4a55c1671a4c1132b697b0c716d59c0fa19aae2ce55cc13f545) (br 182 (pk 7 13 0x7e9c6336b38a29ee0d21faa29f630c24a3c82067d9631e5451a952cc506915b6c40d2fcb2a0f292861c6f5336c5551a1058cef64c4cd776c5451b11450d2d4a96668a286bd472660771e54b6a42359714b1934ccbf1330df266a3899aaa56c0d2a2a96296619f60bf1a43354b0ada6615535d4b3ece30668d28198219510355452d45304d11470d755cad80ba9613368cdf061296296514dd1a27b830d4b3bc99) (pk 8 12 0x1cc1deabab62aa1de668d2b26a587b96715b52d331552be818608ab9e21571e4cd0c29fa29c788cd52c3f44dd4b40d63066ae61975ccdf0cb8f22ce60a66069184264c10ab98232e4cc79334c506694e1933c5575ec0094cc5396b59c12e3c83c9ba15e788de977305573f45cc5ec5cd775841e5550b732e3f45cd6b0f15ec5ec7e97752c1a4e355cf70628929fab18694b703d8f211e788a73f5671a51a2aaa0613a12e2ae7b8bb1e40fb52cb19331e4cd0bb0c297734a5699a78899822e291935ec68c1a5930335dd4b1c611637d6355cc13bd45))) (pk 8 16 0x26c628a39fa0bb3c46bc3f933304ef1572960fd3c4998c558c879ae3ce394304bd9861333ec7b90f0c137d470ef0a3b4a58cd718e6845cc7d9ba34435c35cfb30472a961f61f6608e550d6d06f8c219e788e50653740cab08a1aa67b8a185f8d719e16e6eace1e23046f87b584fb23e2864dc1bb0eace26654cf70728818af375670df584fb29c0ebb46b99fa65cbd87e9972f61faa59533dc8faae0d628eab835cc517e3054b1d1166728688e50af136609be1ae69ccf8d2aae2e6af84cd7361c4cd7b31e50ccb9a13dc8fadaa2837d6d0c12dc31c59cab9ba0c24285f9827e9372a64f513)))))))) (br 137 (pk 8 18 0x49c3a8b48c7182214a121e01cb0e142468c39faa48524c7224a70ad0815a42ee4dc7f17631c878a3224c309398e26e3f86586395a4b849d87284879322a627acc9693444f40cd2717d6342daa984f92e18c7f1851275556904fb1a68c429610b75e4b485b83b94225c995140feb692716e6390f0b32da15f52463863a8a938369b128a43c43d892d2469ca1825e4cc8afad243cd10aab1211a938a2abe5c826ca109731ccd37c6245cc5f863ad2a284685b94e30d4916908508d14e31cdf0bf30d490c324e9e9ca2e631c5199a2f2689c616e57c65cbd8d8ada0df2155f16d1363f41ccb721e4c85b56b1fabc81a4fd5a54515554cdd) (br 113 (br 125 (pk 5 8 0x2d83c95e40c2922b4df206a183c4790af304fd0b735c1cc5784d99a0b9982a48a38f26f81fccd40d6d) (pk 8 17 0x66dab0ad072aaea3ab61360b728ead90a11a568c71672a62864382148b2ce21d5b17328654c6556758c58c5ccafab6639820b515ea1842ac616730492ab666ad227a6ac65b1210e05f5cc65c9b37c65cc38228e9ace55a860b61822b4df0a70a759c63a8600954d730609be5ab362ce0871e5530b9b7a304a19ca658c08c19ca584302e2827b1a584638c6b06126abae619f6947955766c59d5f031cc137c3f4b32d43f405e2798260cc356d490038cd20c166abae66647885995631c2ac32ab9aae60d490693062ac65ac6bc83f8638b596714e4585381f95e558bc96951c1e4cb5142d23c87f58c634cc9890b5524bc8788c10b32d4928d118328ebc9560c1164304bca9265a4e81820d2712758cab8b19361452c62cc58d7949c6195624a5e45e54928a24e728c332c33428e45855ac6bc8458b49823345a83c56331cc356cef)) (br 125 (br 107 (pk 6 9 0x49b260c626465ae626ea9824ccd22c2e6a28ccade2ee292b9aae54c5256d2ec54c2a66299618a4c83c8b93f4f715b09924c11627cfd5ccaf) (br 182 (pk 6 8 0x5dd450432c2628bc8c3206608b09891452b6bc999334584292579fa1ee4c8009863320d24799a6e86e8c10b5932bc859b321995dc604cc82e9824d9720a1374104c152430451561312292bc999334df) (br 119 (pk 7 12 0x848568789fa19ab4a8a2eeaa84394554c2e42a6a292e2d456ca98224b55dc554b4953514cd3dc2aab485a8fd0b354d0901ca9212e61d6706085e2e6bc8b3584a9a8a5d86083099933e668f112e1961e22dc9b33e2f24985d966126bd8c985c976c19535142d42e6a29761a5514975dd57) (pk 8 13 0x29c5b8c52ee18a5ed470b70a75ed532aa0c218a57831866af6bbaae18232e55d731a540c26d530bf0af2eeab95313221216ea48d0af2b0af63ba58415e0198262a8a043ac22c215e60a922e54550c26c3044d9775242e6bb89b5e426cb93f42e454cc116a0d12645cc1a5491775a4c109b1675dcb950c1266084dad252404c0264a9824c8a99432e4c51491323c41535cca19365c9fa30650c6282dc892d4ab818a50d770c5286b08d213644a8a668a387ba8a2ae54cb70cd664514af043a8ad28a98ab96951d8905517316751c7917317351c0fd5315356cb93f50937c28e848bb97b18c334b30df54c51c6f85b92e2ec5ed7726c6244c98a17316615e1026f98a0b32dd7b58431499514584b48448790df332b08098b52654550c352628b3b4a16a16e6fa8e16e16e264df1092ec06659c5b8b31e42cc992bd453f4dd)))) (br 129 (pk 8 17 0x619451430c314e568a301fd9949c8523e448518850bba8ab48f228614e568fd06114e6687e8c105f8f2224a749c47c11ac0962304c352428ecc9432a616660c2b4a75240e45b8a71fa0b732c8714316e3f4b323ea28618a1b12b19321452c6558a2ad60cd1cc618c72125dc5b4af8fd2ac5ac62a8e58cb30b918d2d6a2865c66aee2bc59c3f4a758cab50c8f846805c8f972265450c3292132a298a1065150932cdf03cada085514b18d1132a1837c993142d63c8b593223ea39530bd8bb1675ad455245cd433f4dd1091765ec59c3f4c35245aca3865d6b524aa8bfaa628eb197b29c32e2e5450688d62ad270a39732e4c4ac6a19e210e5e4668b9986424a385e4ab10e32d45084a8e28e21d455a417772cc197624e6594316d0cd5dd9b55422c6593d009996a2866a860b35157b57c2126183946121d531692860d23f5450fd1bb2125a87f28a1fa6396d0651874f4bc96d2e6bd80994532d4758cef) (pk 8 13 0xd70c5172d49892d24242d41e4df0831be6e8f114526420c7897213625c1365c8993145a8b089b33422c234ad1465a42d44b932728a284d84da8a4c8939467898628a1325a4d105aa4e51415a938f25a4e5099374cb50c2c6608b1862a124b821cc528c5d84c9ee1867283347898e0d61064c8b19e273d610c756c132728b51613045184c84c9823c4c72ac514939631fa2d230525041872156518fd182618608beac649c990f12e4bb043a922c62b49ead20a496a939ca132314f717265a867790f))))))))))

end Mirror279

open Mirror279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) part3
  · exact close_prescribed hq (not_goal hs ha) (pk 0 0 0x0)
  · exact close_prescribed hq (not_goal hs ha) part4

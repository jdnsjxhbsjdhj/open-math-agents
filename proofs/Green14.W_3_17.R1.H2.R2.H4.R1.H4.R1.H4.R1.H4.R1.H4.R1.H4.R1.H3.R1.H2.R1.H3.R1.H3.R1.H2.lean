import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1

namespace Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
private def Bit (m i : Nat) : Prop := m.testBit i = true
private theorem bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp only [Bit, Nat.testBit_or, Bool.or_eq_true]
private theorem bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp only [Bit, Nat.testBit_and, Bool.and_eq_true]
private theorem bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp only [Bit, Nat.testBit_shiftRight, Nat.add_comm]
private theorem bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp only [Bit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
private theorem shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
private theorem shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
private theorem shr_shr_eq (v a b : Nat) : Nat.shiftRight (Nat.shiftRight v a) b = Nat.shiftRight v (a + b) := by
  rw [shr_eq, shr_eq, shr_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
private theorem testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; rw [Nat.testBit_xor]
private theorem bit_zero_false {i : Nat} : ¬ Bit 0 i := by
  simp only [Bit, Nat.zero_testBit, Bool.false_eq_true, not_false_eq_true]
private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
private theorem low_mul_eq (k m : Nat) : low k * m = m * 2 ^ k - m := by
  change ((1 <<< k) - 1) * m = _; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
private theorem low_lt_pow2 (k : Nat) : low k < 2 ^ k := by
  change (1 <<< k) - 1 < 2 ^ k; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos k) (by decide)
private theorem bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
private theorem join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp only [hi, hnot, and_true, false_and, or_false]
private theorem join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp only [hi, hnot, and_false, true_and, false_or]
private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 280 n))
private theorem tiles_shift_eq (n : Nat) : Nat.shiftLeft 280 n = 280 * 2 ^ n := by
  change 280 <<< n = 280 * 2 ^ n; rw [Nat.shiftLeft_eq]
private theorem tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 280) : tiles n m < 2 ^ (280 * 2 ^ n) := by
  induction n with
  | zero => simpa only [tiles, Nat.pow_zero, Nat.mul_one] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (280 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 280 * (2 ^ n * 2) = 280 * 2 ^ n + 280 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
private theorem tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 280) (hj : j < 2 ^ n) (hx : x < 280) :
    Bit (tiles n m) (280 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst this; simp only [tiles, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    rw [tiles, tiles_shift_eq, bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 280 * j + x < 280 * 2 ^ n := by omega
      simp only [Nat.not_le_of_gt hlt, false_and, or_false, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 280 * 2 ^ n ≤ 280 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (280 * j + x) := by
        have hbound := Nat.lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp only [Bit, Nat.testBit_lt_two_pow hbound, Bool.false_eq_true, not_false_eq_true]
      simp only [hzero, false_or, hle, true_and]
      rw [show 280 * j + x - 280 * 2 ^ n = 280 * (j - 2 ^ n) + x by omega]
      exact ih hh
private theorem pow2_le_pow2 (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
private theorem pow2_lt_pow2 (a b : Nat) (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) h
private theorem one_lt_pow2 (n : Nat) (h : n ≠ 0) : 1 < 2 ^ n := Nat.one_lt_two_pow h
private theorem low_lt_280 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 280 := by
  change (1 <<< N) - 1 < 2 ^ 280
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (pow2_le_pow2 N 279 hN) (pow2_lt_pow2 279 280 (by decide)))
private theorem one_lt_280 : (1 : Nat) < 2 ^ 280 := one_lt_pow2 280 (by decide)
private theorem shl1_lt_280 {k : Nat} (hk : k < 280) : Nat.shiftLeft 1 k < 2 ^ 280 := by
  rw [shl_eq, Nat.one_mul]; exact pow2_lt_pow2 k 280 hk
private theorem or_eq_add_of_lt {a b k : Nat} (ha : a < 2 ^ k) : (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm a (b * 2 ^ k), Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul_add b ha i]
  by_cases hi : i < k
  · have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
    rw [if_pos hi, Nat.mul_comm (2 ^ k) b, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
  · have hle : k ≤ i := Nat.le_of_not_lt hi
    have haf : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    rw [if_neg hi, haf, Bool.false_or, Nat.mul_comm (2 ^ k) b, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [hle, decide_true, Bool.true_and]
private theorem tiles_lor_add (n : Nat) {m : Nat} (hm : m < 2 ^ 280) :
    tiles (n + 1) m = tiles n m + tiles n m * 2 ^ (280 * 2 ^ n) := by
  rw [tiles, tiles_shift_eq]
  change (tiles n m ||| (tiles n m <<< (280 * 2 ^ n))) = _
  rw [Nat.shiftLeft_eq]
  exact or_eq_add_of_lt (tiles_bound n hm)
private theorem tiles_shl_eq (n k : Nat) (hk : k < 280) :
    Nat.shiftLeft (tiles n 1) k = tiles n (Nat.shiftLeft 1 k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tiles_lor_add n one_lt_280, tiles_lor_add n (shl1_lt_280 hk), shl_eq, Nat.add_mul]
    rw [← shl_eq (tiles n 1) k, ih, Nat.mul_assoc, Nat.mul_comm (2 ^ (280 * 2 ^ n)) (2 ^ k),
        ← Nat.mul_assoc, ← shl_eq (tiles n 1) k, ih]
private theorem tiles_le_tiles (n : Nat) {a b : Nat} (ha : a < 2 ^ 280) (hb : b < 2 ^ 280) (hab : a ≤ b) :
    tiles n a ≤ tiles n b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    rw [tiles_lor_add n ha, tiles_lor_add n hb]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
private theorem tiles_sub_eq (n k : Nat) (hk : k ≤ 279) :
    Nat.sub (Nat.shiftLeft (tiles n 1) k) (tiles n 1) = tiles n (low k) := by
  have hk280 : k < 280 := by omega
  rw [tiles_shl_eq n k hk280]
  induction n with
  | zero => rfl
  | succ n ih =>
    change tiles (n + 1) (Nat.shiftLeft 1 k) - tiles (n + 1) 1 = tiles (n + 1) (low k)
    rw [tiles_lor_add n (shl1_lt_280 hk280), tiles_lor_add n one_lt_280, tiles_lor_add n (low_lt_280 hk)]
    have h1le : 1 ≤ Nat.shiftLeft 1 k := by rw [shl_eq, Nat.one_mul]; exact Nat.one_le_two_pow
    have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 k) := tiles_le_tiles n one_lt_280 (shl1_lt_280 hk280) h1le
    have hmul : tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n) - tiles n 1 * 2 ^ (280 * 2 ^ n) =
        (tiles n (Nat.shiftLeft 1 k) - tiles n 1) * 2 ^ (280 * 2 ^ n) := (Nat.sub_mul _ _ _).symm
    have hadd : (tiles n (Nat.shiftLeft 1 k) + tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n)) -
        (tiles n 1 + tiles n 1 * 2 ^ (280 * 2 ^ n)) =
        (tiles n (Nat.shiftLeft 1 k) - tiles n 1) +
        (tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n) - tiles n 1 * 2 ^ (280 * 2 ^ n)) := by
      have hle2 : tiles n 1 * 2 ^ (280 * 2 ^ n) ≤ tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n) :=
        Nat.mul_le_mul_right _ hle
      omega
    rw [hadd, hmul]; change (Nat.sub _ _) + (Nat.sub _ _) * _ = _; rw [ih]
private theorem le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  have heq : (a ||| b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases ha : a.testBit i with
    | false => rfl
    | true => rw [h i ha]; rfl
  rw [← heq]; exact Nat.le_trans Nat.right_le_or (Nat.le_of_eq (Nat.or_comm b a))
private theorem testBit_ge_false {m k i : Nat} (hm : m < 2 ^ k) (hi : k ≤ i) : ¬ Bit m i := by
  have hb := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  simp only [Bit, Nat.testBit_lt_two_pow hb, Bool.false_eq_true, not_false_eq_true]
private def AtBit (j m x : Nat) : Prop := Bit m (280 * j + x)
private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
private theorem fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
private theorem fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
private theorem fact_zero {N c b j} : Fact N c b j 0 :=
  fun _ _ h => False.elim (bit_zero_false h)
private theorem fact_bit {N c b m x} (fm : Fact N c b 0 m) (hx : c x = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 x)) := by
  intro y hy h
  rcases bit_or.mp h with h1 | h2
  · exact fm y hy h1
  · have ⟨hle, hbit⟩ := bit_up.mp h2
    have h0 : 280 * 0 + y - x = 0 := by
      apply Decidable.byContradiction; intro hne
      have : (1 : Nat).testBit (280 * 0 + y - x) = false := by
        cases hq : 280 * 0 + y - x with
        | zero => exact absurd hq hne
        | succ k => simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
      rw [Bit, this] at hbit; exact Bool.noConfusion hbit
    have hyx : y = x := by omega
    rw [hyx]; exact hx
private def StateOk (g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact 279 c true j s.1 ∧ Fact 279 c false j s.2 ∧
  (∀ i, Bit s.1 i → Bit (tiles g (low 279)) i) ∧
  (∀ i, Bit s.2 i → Bit (tiles g (low 279)) i)
private theorem stateOk_lt_fst {g j c s} (hs : StateOk g j c s) : s.1 < 2 ^ (280 * 2 ^ g) :=
  Nat.lt_of_le_of_lt (le_of_sub_bits hs.2.2.1) (tiles_bound g (low_lt_280 (Nat.le_refl 279)))
private theorem stateOk_lt_snd {g j c s} (hs : StateOk g j c s) : s.2 < 2 ^ (280 * 2 ^ g) :=
  Nat.lt_of_le_of_lt (le_of_sub_bits hs.2.2.2) (tiles_bound g (low_lt_280 (Nat.le_refl 279)))
private theorem clip_sound {g j c r b} (fr : Fact 279 c true j r) (fb : Fact 279 c false j b) :
    let M := tiles g (low 279)
    StateOk g j c (Nat.land r M, Nat.land b M) :=
  ⟨fact_and_left fr, fact_and_left fb, fun _ h => (bit_and.mp h).2, fun _ h => (bit_and.mp h).2⟩
private theorem no_ap3 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d : Nat}
    (hd : 0 < d) (hbd : a + 2 * d < 279)
    (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
  apply hn
  refine ⟨true, a, d, hd, hbd, fun t ht => ?_⟩
  have ht2 : t.val ≤ 2 := ht
  have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases this with h | h | h <;> rw [h]
  · simpa only [Nat.zero_mul, Nat.add_zero] using h0
  · simpa only [Nat.one_mul] using h1
  · exact h2
private theorem no_ap17 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d : Nat}
    (hd : 0 < d) (hbd : a + 16 * d < 279)
    (hall : ∀ t, t ≤ 16 → c (a + t * d) = false) : False := by
  apply hn
  exact ⟨false, a, d, hd, hbd, fun t ht => hall t.val ht⟩
private theorem force_false_of_ap3 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d x : Nat}
    (hd : 0 < d) (hbd : a + 2 * d < 279)
    (h0 : x = a ∨ c a = true) (h1 : x = a + d ∨ c (a + d) = true) (h2 : x = a + 2 * d ∨ c (a + 2 * d) = true) :
    c x = false := by
  cases hx : c x with
  | false => rfl
  | true =>
    exfalso
    exact no_ap3 hn hd hbd
      (h0.elim (fun e => e ▸ hx) id)
      (h1.elim (fun e => e ▸ hx) id)
      (h2.elim (fun e => e ▸ hx) id)
private theorem force_true_of_ap17 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d x : Nat}
    (hd : 0 < d) (hbd : a + 16 * d < 279)
    (hall : ∀ t, t ≤ 16 → a + t * d = x ∨ c (a + t * d) = false) : c x = true := by
  cases hx : c x with
  | true => rfl
  | false =>
    exfalso
    exact no_ap17 hn hd hbd (fun t ht => (hall t ht).elim (fun e => e ▸ hx) id)
private def force3_md (md d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let rd := Nat.shiftRight r d
  let rd2 := Nat.shiftRight r d2
  let rm := Nat.land r md
  Nat.lor (Nat.lor (Nat.land (Nat.land rd rd2) md)
                   (Nat.shiftLeft (Nat.land rm rd2) d))
          (Nat.shiftLeft (Nat.land rm rd) d2)
private theorem force3_md_sound {g j d : Nat} {c : Nat → Bool} {md r : Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (hd : 0 < d) (hd2 : 2 * d ≤ 279)
    (hmd : md = tiles g (low (279 - 2 * d)))
    (fr : Fact 279 c true j r) :
    Fact 279 c false j (force3_md md d r) := by
  intro x hx h
  unfold force3_md at h
  have hmd_bit : ∀ a, a < 280 → Bit md (280 * j + a) → a + 2 * d < 279 := by
    intro a ha hm
    rw [hmd, tile_bit g (low_lt_280 (by omega)) hj ha, bit_low] at hm
    omega
  rcases bit_or.mp h with h01 | h2
  · rcases bit_or.mp h01 with h0 | h1
    · have ⟨hrr, hm⟩ := bit_and.mp h0
      have ⟨hr1, hr2⟩ := bit_and.mp hrr
      have hbd : x + 2 * d < 279 := hmd_bit x (by omega) hm
      have hc1 : c (x + d) = true := fr (x + d) (by omega)
        (by rw [bit_down] at hr1; simpa only [AtBit, Nat.add_assoc] using hr1)
      have hc2 : c (x + 2 * d) = true := fr (x + 2 * d) (by omega)
        (by rw [bit_down] at hr2; simpa only [AtBit, show 280 * j + x + Nat.add d d = 280 * j + (x + 2 * d) by change 280 * j + x + (d + d) = _; omega] using hr2)
      exact force_false_of_ap3 hn hd hbd (Or.inl rfl) (Or.inr hc1) (Or.inr hc2)
    · have ⟨hle, hsub⟩ := bit_up.mp h1
      have ⟨hrm, hr2⟩ := bit_and.mp hsub
      have ⟨hr0, hm⟩ := bit_and.mp hrm
      have hxd : d ≤ x := by
        apply Decidable.byContradiction; intro hlt
        have hlt' : x < d := Nat.lt_of_not_le hlt
        have hjpos : 0 < j := by omega
        have hprev : 280 * j + x - d = 280 * (j - 1) + (280 + x - d) := by omega
        rw [hprev, hmd, tile_bit g (low_lt_280 (by omega)) (by omega) (by omega), bit_low] at hm
        omega
      have ha_eq : 280 * j + x - d = 280 * j + (x - d) := by omega
      rw [ha_eq] at hr0 hr2 hm
      have hbd : (x - d) + 2 * d < 279 := hmd_bit (x - d) (by omega) hm
      have hc0 : c (x - d) = true := fr (x - d) (by omega) hr0
      have hc2 : c ((x - d) + 2 * d) = true := fr ((x - d) + 2 * d) (by omega)
        (by rw [bit_down] at hr2; simpa only [AtBit, show 280 * j + (x - d) + Nat.add d d = 280 * j + ((x - d) + 2 * d) by change 280 * j + (x - d) + (d + d) = _; omega] using hr2)
      exact force_false_of_ap3 hn hd hbd (Or.inr hc0) (Or.inl (by omega)) (Or.inr hc2)
  · have ⟨hle, hsub⟩ := bit_up.mp h2
    have ⟨hrm, hr1⟩ := bit_and.mp hsub
    have ⟨hr0, hm⟩ := bit_and.mp hrm
    have hxd2 : 2 * d ≤ x := by
      apply Decidable.byContradiction; intro hlt
      have hlt' : x < 2 * d := Nat.lt_of_not_le hlt
      have hle' : 2 * d ≤ 280 * j + x := by change d + d ≤ 280 * j + x at hle; omega
      have hjpos : 0 < j := by omega
      have hprev : 280 * j + x - Nat.add d d = 280 * (j - 1) + (280 + x - 2 * d) := by change 280 * j + x - (d + d) = _; omega
      rw [hprev, hmd, tile_bit g (low_lt_280 (by omega)) (by omega) (by omega), bit_low] at hm
      omega
    have ha_eq : 280 * j + x - Nat.add d d = 280 * j + (x - 2 * d) := by change 280 * j + x - (d + d) = _; omega
    rw [ha_eq] at hr0 hr1 hm
    have hbd : (x - 2 * d) + 2 * d < 279 := hmd_bit (x - 2 * d) (by omega) hm
    have hc0 : c (x - 2 * d) = true := fr (x - 2 * d) (by omega) hr0
    have hc1 : c ((x - 2 * d) + d) = true := fr ((x - 2 * d) + d) (by omega)
      (by rw [bit_down] at hr1; simpa only [AtBit, show 280 * j + (x - 2 * d) + d = 280 * j + ((x - 2 * d) + d) by omega] using hr1)
    exact force_false_of_ap3 hn hd hbd (Or.inr hc0) (Or.inr hc1) (Or.inl (by omega))
private theorem md_shrink (g K : Nat) (hK : 2 ≤ K) (hK278 : K ≤ 278) :
    Nat.land (tiles g (low K)) (Nat.shiftRight (tiles g (low K)) 2) = tiles g (low (K - 2)) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := tiles_bound g (low_lt_280 (show K ≤ 279 by omega))
  have h2 := tiles_bound g (low_lt_280 (show K - 2 ≤ 279 by omega))
  by_cases hi : i < 280 * 2 ^ g
  · let q := i / 280
    let r := i % 280
    have hq : q < 2 ^ g := by omega
    have hr : r < 280 := Nat.mod_lt i (by decide)
    have hi_eq : i = 280 * q + r := by omega
    rw [hi_eq]
    apply Bool.eq_iff_iff.mpr
    change Bit (Nat.land (tiles g (low K)) (Nat.shiftRight (tiles g (low K)) 2)) (280 * q + r) ↔
           Bit (tiles g (low (K - 2))) (280 * q + r)
    rw [bit_and, bit_down, tile_bit g (low_lt_280 (show K ≤ 279 by omega)) hq hr, bit_low,
        tile_bit g (low_lt_280 (by omega)) hq hr, bit_low]
    by_cases hr2 : r + 2 < 280
    · rw [show 280 * q + r + 2 = 280 * q + (r + 2) by omega,
          tile_bit g (low_lt_280 (show K ≤ 279 by omega)) hq hr2, bit_low]
      omega
    · have hnr : ¬ r < K := by omega
      have hnr2 : ¬ r < K - 2 := by omega
      simp only [hnr, hnr2, false_and]
  · have hge : 280 * 2 ^ g ≤ i := Nat.le_of_not_lt hi
    have hf1 : (tiles g (low K)).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have hf2 : (tiles g (low (K - 2))).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    change ((tiles g (low K)) &&& ((tiles g (low K)) >>> 2)).testBit i = _
    rw [Nat.testBit_and, hf1, hf2]; rfl
private def gatherF3_up (r : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, d, md, acc =>
    let acc' := Nat.lor acc (force3_md md d r)
    let md' := Nat.land md (Nat.shiftRight md 2)
    gatherF3_up r k (Nat.add d 1) md' acc'
private theorem gatherF3_up_sound {g j : Nat} {c : Nat → Bool} {r : Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (fr : Fact 279 c true j r) :
    ∀ k d md acc, 0 < d → 2 * (d + k) ≤ 281 → md = tiles g (low (279 - 2 * d)) →
      Fact 279 c false j acc → Fact 279 c false j (gatherF3_up r k d md acc)
  | 0, _, _, _, _, _, _, facc => facc
  | k + 1, d, md, acc, hd, hbd, hmd, facc => by
    rw [gatherF3_up]
    have hd2 : 2 * d ≤ 279 := by omega
    have facc' : Fact 279 c false j (Nat.lor acc (force3_md md d r)) :=
      fact_or facc (force3_md_sound hn hj hd hd2 hmd fr)
    cases k with
    | zero => exact facc'
    | succ k' =>
      have hK2 : 2 ≤ 279 - 2 * d := by omega
      have hmd' : Nat.land md (Nat.shiftRight md 2) = tiles g (low (279 - 2 * (d + 1))) := by
        rw [hmd, md_shrink g (279 - 2 * d) hK2 (by omega)]
        rw [show 279 - 2 * d - 2 = 279 - 2 * (d + 1) by omega]
      exact gatherF3_up_sound hn hj fr (k' + 1) (d + 1) _ _ (by omega) (by omega) hmd' facc'
private def force15_280 (t1 d b : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let b2 := Nat.land b (Nat.shiftRight b d)
  match Nat.beq b2 0 with
  | true => 0
  | false =>
    let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
    match Nat.beq b4 0 with
    | true => 0
    | false =>
      let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
      match Nat.beq b8 0 with
      | true => 0
      | false =>
        let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
        let st17 := Nat.sub (Nat.shiftLeft t1 (Nat.sub 279 d16)) t1
        let f1 := Nat.shiftLeft (Nat.land st17 b16) d16
        let st16 := Nat.land st17 (Nat.shiftRight b d16)
        let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (Nat.shiftLeft (Nat.land st16 b8) d8)
        let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (Nat.shiftLeft (Nat.land st8 b4) d4)
        let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (Nat.shiftLeft (Nat.land st4 b2) d2)
        Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (Nat.shiftLeft (Nat.land st2 b) d))
private theorem bit_run2 {b d i} :
    Bit (Nat.land b (Nat.shiftRight b d)) i ↔ Bit b i ∧ Bit b (i + d) := by
  rw [bit_and, bit_down]
private theorem force15_280_sound {g j d : Nat} {c : Nat → Bool} {b : Nat}
    (hn : ¬ Goal 279 c) (_hj : j < 2 ^ g) (hd : 0 < d) (hd16 : 16 * d ≤ 279)
    (fb : Fact 279 c false j b) :
    Fact 279 c true j (force15_280 (tiles g 1) d b) := by
  unfold force15_280
  have hd2_eq : Nat.add d d = 2 * d := by change d + d = 2 * d; omega
  have hd4_eq : Nat.add (Nat.add d d) (Nat.add d d) = 4 * d := by rw [hd2_eq]; change 2 * d + 2 * d = 4 * d; omega
  have hd8_eq : Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) = 8 * d := by rw [hd4_eq]; change 4 * d + 4 * d = 8 * d; omega
  have hd16_eq : Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) = 16 * d := by rw [hd8_eq]; change 8 * d + 8 * d = 16 * d; omega
  dsimp only; rw [hd16_eq, hd8_eq, hd4_eq, hd2_eq]
  split
  · exact fact_zero
  · split
    · exact fact_zero
    · split
      · exact fact_zero
      · let b2 := Nat.land b (Nat.shiftRight b d)
        let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
        let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
        let b16 := Nat.land b8 (Nat.shiftRight b8 (8 * d))
        let st17 := Nat.sub (Nat.shiftLeft (tiles g 1) (Nat.sub 279 (16 * d))) (tiles g 1)
        have hst17_eq : st17 = tiles g (low (279 - 16 * d)) := tiles_sub_eq g (279 - 16 * d) (by omega)
        have hb2 : ∀ i, Bit b2 i → ∀ t, t < 2 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl
          · simpa only [Nat.zero_mul, Nat.add_zero] using h0
          · simpa only [Nat.one_mul] using h1
        have hb4 : ∀ i, Bit b4 i → ∀ t, t < 4 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          by_cases hlt : t < 2
          · exact hb2 i h0 t hlt
          · have := hb2 (i + 2 * d) h1 (t - 2) (by omega)
            have heq : i + 2 * d + (t - 2) * d = i + t * d := by rw [Nat.sub_mul]; have : 2 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
            rw [heq] at this; exact this
        have hb8 : ∀ i, Bit b8 i → ∀ t, t < 8 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          by_cases hlt : t < 4
          · exact hb4 i h0 t hlt
          · have := hb4 (i + 4 * d) h1 (t - 4) (by omega)
            have heq : i + 4 * d + (t - 4) * d = i + t * d := by rw [Nat.sub_mul]; have : 4 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
            rw [heq] at this; exact this
        have hb16 : ∀ i, Bit b16 i → ∀ t, t < 16 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          by_cases hlt : t < 8
          · exact hb8 i h0 t hlt
          · have := hb8 (i + 8 * d) h1 (t - 8) (by omega)
            have heq : i + 8 * d + (t - 8) * d = i + t * d := by rw [Nat.sub_mul]; have : 8 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
            rw [heq] at this; exact this
        have hst17_lane : ∀ i, Bit st17 i → ∃ q a, q < 2 ^ g ∧ a + 16 * d < 279 ∧ i = 280 * q + a := by
          intro i hi
          have hlt : i < 280 * 2 ^ g := by
            apply Decidable.byContradiction; intro hge
            have := testBit_ge_false (tiles_bound g (low_lt_280 (show 279 - 16 * d ≤ 279 by omega))) (Nat.le_of_not_lt hge)
            rw [hst17_eq] at hi; exact this hi
          refine ⟨i / 280, i % 280, by omega, ?_, by omega⟩
          rw [hst17_eq, show i = 280 * (i / 280) + (i % 280) by omega,
              tile_bit g (low_lt_280 (by omega)) (by omega) (Nat.mod_lt i (by decide)), bit_low] at hi
          omega
        let f1 := Nat.shiftLeft (Nat.land st17 b16) (16 * d)
        let st16 := Nat.land st17 (Nat.shiftRight b (16 * d))
        let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (Nat.shiftLeft (Nat.land st16 b8) (8 * d))
        let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (Nat.shiftLeft (Nat.land st8 b4) (4 * d))
        let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (Nat.shiftLeft (Nat.land st4 b2) (2 * d))
        have hst16_inv : ∀ i, Bit st16 i →
            ∃ q a, q < 2 ^ g ∧ a + 16 * d < 279 ∧ i = 280 * q + a ∧ Bit b (280 * q + (a + 16 * d)) := by
          intro i hi
          have ⟨h1, h2⟩ := bit_and.mp hi
          have ⟨q, a, hq, ha, heq⟩ := hst17_lane i h1
          refine ⟨q, a, hq, ha, heq, ?_⟩
          have h2' := bit_down.mp h2
          rw [heq, Nat.add_assoc] at h2'; exact h2'
        have hst8_inv : ∀ i, Bit st8 i →
            ∃ q a off, q < 2 ^ g ∧ a + 16 * d < 279 ∧ off + 8 ≤ 16 ∧ i = 280 * q + (a + off * d) ∧
              (∀ t, t ≤ 16 → (off ≤ t ∧ t < off + 8) ∨ Bit b (280 * q + (a + t * d))) := by
          intro i hi
          rcases bit_or.mp hi with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, hq, ha, heq, hb16bit⟩ := hst16_inv i h1
            have hb8hi := hb8 (i + 8 * d) (bit_down.mp h2)
            refine ⟨q, a, 0, hq, ha, by decide, by simpa only [Nat.zero_mul, Nat.add_zero] using heq, fun t ht => ?_⟩
            by_cases hlt : t < 8
            · exact Or.inl ⟨Nat.zero_le _, hlt⟩
            · by_cases he16 : t = 16
              · subst he16; exact Or.inr hb16bit
              · right; have hbt := hb8hi (t - 8) (by omega)
                have hidx : i + 8 * d + (t - 8) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul]; have : 8 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
                rw [hidx] at hbt; exact hbt
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, hq, ha, heq, hb16bit⟩ := hst16_inv (i - 8 * d) h1
            have hb8lo := hb8 (i - 8 * d) h2
            refine ⟨q, a, 8, hq, ha, by decide, by omega, fun t ht => ?_⟩
            by_cases hlt : t < 8
            · right; have hbt := hb8lo t hlt
              rw [heq, Nat.add_assoc] at hbt; exact hbt
            · by_cases he16 : t = 16
              · subst he16; exact Or.inr hb16bit
              · exact Or.inl ⟨by omega, by omega⟩
        have hst4_inv : ∀ i, Bit st4 i →
            ∃ q a off, q < 2 ^ g ∧ a + 16 * d < 279 ∧ off + 4 ≤ 16 ∧ i = 280 * q + (a + off * d) ∧
              (∀ t, t ≤ 16 → (off ≤ t ∧ t < off + 4) ∨ Bit b (280 * q + (a + t * d))) := by
          intro i hi
          rcases bit_or.mp hi with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst8_inv i h1
            have hb4hi := hb4 (i + 4 * d) (bit_down.mp h2)
            refine ⟨q, a, off, hq, ha, by omega, heq, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 4
              · exact Or.inl ⟨hlo, hlt⟩
              · right; have hbt := hb4hi (t - (off + 4)) (by omega)
                have hidx : i + 4 * d + (t - (off + 4)) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul, Nat.add_mul]; have : (off + 4) * d ≤ t * d := Nat.mul_le_mul_right d (by omega); rw [Nat.add_mul] at this; omega
                rw [hidx] at hbt; exact hbt
            · exact Or.inr hb_ok
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst8_inv (i - 4 * d) h1
            have hb4lo := hb4 (i - 4 * d) h2
            refine ⟨q, a, off + 4, hq, ha, by omega, by rw [Nat.add_mul]; omega, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 4
              · right; have hbt := hb4lo (t - off) (by omega)
                have hidx : i - 4 * d + (t - off) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul]; have : off * d ≤ t * d := Nat.mul_le_mul_right d hlo; omega
                rw [hidx] at hbt; exact hbt
              · exact Or.inl ⟨by omega, hhi⟩
            · exact Or.inr hb_ok
        have hst2_inv : ∀ i, Bit st2 i →
            ∃ q a off, q < 2 ^ g ∧ a + 16 * d < 279 ∧ off + 2 ≤ 16 ∧ i = 280 * q + (a + off * d) ∧
              (∀ t, t ≤ 16 → (off ≤ t ∧ t < off + 2) ∨ Bit b (280 * q + (a + t * d))) := by
          intro i hi
          rcases bit_or.mp hi with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst4_inv i h1
            have hb2hi := hb2 (i + 2 * d) (bit_down.mp h2)
            refine ⟨q, a, off, hq, ha, by omega, heq, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 2
              · exact Or.inl ⟨hlo, hlt⟩
              · right; have hbt := hb2hi (t - (off + 2)) (by omega)
                have hidx : i + 2 * d + (t - (off + 2)) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul, Nat.add_mul]; have : (off + 2) * d ≤ t * d := Nat.mul_le_mul_right d (by omega); rw [Nat.add_mul] at this; omega
                rw [hidx] at hbt; exact hbt
            · exact Or.inr hb_ok
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst4_inv (i - 2 * d) h1
            have hb2lo := hb2 (i - 2 * d) h2
            refine ⟨q, a, off + 2, hq, ha, by omega, by rw [Nat.add_mul]; omega, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 2
              · right; have hbt := hb2lo (t - off) (by omega)
                have hidx : i - 2 * d + (t - off) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul]; have : off * d ≤ t * d := Nat.mul_le_mul_right d hlo; omega
                rw [hidx] at hbt; exact hbt
              · exact Or.inl ⟨by omega, hhi⟩
            · exact Or.inr hb_ok
        intro x hx h
        rcases bit_or.mp h with hf1 | hf2
        · have ⟨hle, hsub⟩ := bit_up.mp hf1
          have ⟨h1, h2⟩ := bit_and.mp hsub
          have ⟨q, a, _, ha, heq⟩ := hst17_lane (280 * j + x - 16 * d) h1
          have hqj : q = j ∧ x = a + 16 * d := by omega
          rcases hqj with ⟨hqe, hxe⟩; subst q
          exact force_true_of_ap17 hn hd ha (fun t ht => by
            by_cases h16 : t = 16
            · left; rw [h16]; exact hxe.symm
            · right; have hbt := hb16 (280 * j + x - 16 * d) h2 t (by omega)
              rw [heq, Nat.add_assoc] at hbt
              exact fb (a + t * d) (by have : t * d ≤ 16 * d := Nat.mul_le_mul_right d ht; omega) hbt)
        · rcases bit_or.mp hf2 with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, off, _, ha, hoff, heq, hall⟩ := hst2_inv (280 * j + x) h1
            have hoff_le : off * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
            have hqj : q = j ∧ x = a + off * d := by omega
            rcases hqj with ⟨hqe, hxe⟩; subst q
            exact force_true_of_ap17 hn hd ha (fun t ht => by
              have htd : t * d ≤ 16 * d := Nat.mul_le_mul_right d ht
              rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
              · by_cases ht0 : t = off
                · left; rw [ht0]; exact hxe.symm
                · right; have h2' := bit_down.mp h2
                  have ht1 : t = off + 1 := by omega
                  have hidx : 280 * j + x + d = 280 * j + (a + t * d) := by rw [ht1, Nat.add_mul, Nat.one_mul]; omega
                  rw [hidx] at h2'
                  exact fb (a + t * d) (by omega) h2'
              · exact Or.inr (fb (a + t * d) (by omega) hb_ok))
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, off, _, ha, hoff, heq, hall⟩ := hst2_inv (280 * j + x - d) h1
            have hoff_le : (off + 1) * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hoff_le
            have hqj : q = j ∧ x = a + (off + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
            rcases hqj with ⟨hqe, hxe⟩; subst q
            exact force_true_of_ap17 hn hd ha (fun t ht => by
              have htd : t * d ≤ 16 * d := Nat.mul_le_mul_right d ht
              rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
              · by_cases ht1 : t = off + 1
                · left; rw [ht1]; exact hxe.symm
                · right; have ht0 : t = off := by omega
                  have hidx : 280 * j + x - d = 280 * j + (a + t * d) := by rw [ht0]; omega
                  rw [hidx] at h2
                  exact fb (a + t * d) (by omega) h2
              · exact Or.inr (fb (a + t * d) (by omega) hb_ok))
private def gatherF15_280 (t1 b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let v := force15_280 t1 (Nat.add n 1) b
    match Nat.beq v 0 with
    | true => gatherF15_280 t1 b n acc
    | false => gatherF15_280 t1 b n (Nat.lor acc v)
private theorem gatherF15_280_sound {g j : Nat} {c : Nat → Bool} {b : Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (fb : Fact 279 c false j b) :
    ∀ n acc, n ≤ 17 → Fact 279 c true j acc → Fact 279 c true j (gatherF15_280 (tiles g 1) b n acc)
  | 0, _, _, facc => facc
  | n + 1, acc, hn17, facc => by
    rw [gatherF15_280]
    have hnd : 0 < Nat.add n 1 := Nat.zero_lt_succ n
    have hn16 : 16 * Nat.add n 1 ≤ 279 := by change 16 * (n + 1) ≤ 279; omega
    cases Nat.beq (force15_280 (tiles g 1) (Nat.add n 1) b) 0 with
    | true => exact gatherF15_280_sound hn hj fb n acc (by omega) facc
    | false =>
      exact gatherF15_280_sound hn hj fb n _ (by omega)
        (fact_or facc (force15_280_sound hn hj hnd hn16 fb))
private def step280 (t1 M md1 : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherF3_up s.1 139 1 md1 s.2) M
  let r := Nat.land (gatherF15_280 t1 b 17 s.1) M
  (r, b)
private theorem step280_sound {g j : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (hs : StateOk g j c s) :
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
    StateOk g j c (step280 t1 M md1 s) := by
  dsimp only [step280]
  have hmd1 : Nat.sub (Nat.shiftLeft (tiles g 1) 277) (tiles g 1) = tiles g (low (279 - 2 * 1)) :=
    tiles_sub_eq g 277 (by decide)
  have fb1 : Fact 279 c false j (Nat.land (gatherF3_up s.1 139 1 _ s.2) (tiles g (low 279))) :=
    fact_and_left (gatherF3_up_sound hn hj hs.1 139 1 _ s.2 (by decide) (by decide) hmd1 hs.2.1)
  have fr1 : Fact 279 c true j (Nat.land (gatherF15_280 (tiles g 1) _ 17 s.1) (tiles g (low 279))) :=
    fact_and_left (gatherF15_280_sound hn hj fb1 17 s.1 (Nat.le_refl 17) hs.1)
  exact ⟨fr1, fb1, fun _ h => (bit_and.mp h).2, fun _ h => (bit_and.mp h).2⟩
private def advLoop (t1 M md1 : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let t := step280 t1 M md1 s
    match Nat.beq t.1 s.1 with
    | true => t
    | false => advLoop t1 M md1 n t
private theorem advLoop_sound {g j : Nat} {c : Nat → Bool}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) :
    ∀ n s, StateOk g j c s →
      StateOk g j c (advLoop (tiles g 1) (tiles g (low 279)) (Nat.sub (Nat.shiftLeft (tiles g 1) 277) (tiles g 1)) n s)
  | 0, _, hs => hs
  | n + 1, s, hs => by
    rw [advLoop]
    have ht := step280_sound hn hj hs
    cases Nat.beq (step280 (tiles g 1) (tiles g (low 279)) (Nat.sub (Nat.shiftLeft (tiles g 1) 277) (tiles g 1)) s).1 s.1 with
    | true => exact ht
    | false => exact advLoop_sound hn hj n _ ht
private def adv15315 (t1 M : Nat) (fuel : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (gatherF15_280 t1 s.2 17 s.1) M
  let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
  advLoop t1 M md1 fuel (r0, s.2)
private theorem adv15315_sound {g j : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (fuel : Nat) (hs : StateOk g j c s) :
    StateOk g j c (adv15315 (tiles g 1) (tiles g (low 279)) fuel s) := by
  unfold adv15315
  have fr0 : Fact 279 c true j (Nat.land (gatherF15_280 (tiles g 1) s.2 17 s.1) (tiles g (low 279))) :=
    fact_and_left (gatherF15_280_sound hn hj hs.2.1 17 s.1 (Nat.le_refl 17) hs.1)
  have hs0 : StateOk g j c (Nat.land (gatherF15_280 (tiles g 1) s.2 17 s.1) (tiles g (low 279)), s.2) :=
    ⟨fr0, hs.2.1, fun _ h => (bit_and.mp h).2, hs.2.2.2⟩
  exact advLoop_sound hn hj fuel _ hs0
private def diffuseFast : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuseFast n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
private theorem diffuse_bit (n m i : Nat) : Bit (diffuseFast n m) i ↔ ∃ w < 2 ^ n, Bit m (i + w) := by
  induction n generalizing i with
  | zero =>
    simp only [diffuseFast, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by decide, by simpa only [Nat.add_zero] using h⟩
    · rintro ⟨w, hw, h⟩
      have hw0 : w = 0 := by omega
      subst hw0
      exact Nat.add_zero i ▸ h
  | succ n ih =>
    rw [diffuseFast, bit_or, bit_down, ih, ih, shl_eq, Nat.one_mul]
    constructor
    · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
      · exact ⟨w, by rw [Nat.pow_succ]; omega, h⟩
      · exact ⟨2 ^ n + w, by rw [Nat.pow_succ]; omega, by simpa only [Nat.add_assoc, Nat.add_comm w (2 ^ n)] using h⟩
    · rintro ⟨w, hw, h⟩
      by_cases hlt : w < 2 ^ n
      · exact Or.inl ⟨w, hlt, h⟩
      · exact Or.inr ⟨w - 2 ^ n, by rw [Nat.pow_succ] at hw; omega,
          by simpa only [show i + 2 ^ n + (w - 2 ^ n) = i + w by omega] using h⟩
private def hasAny280 (t1 m : Nat) : Nat :=
  let m8 := diffuseFast 8 m
  Nat.land (Nat.lor m8 (Nat.shiftRight m8 23)) t1
private theorem hasAny280_bit {g j : Nat} (hj : j < 2 ^ g) (m : Nat) :
    Bit (hasAny280 (tiles g 1) m) (280 * j) ↔ ∃ w < 279, Bit m (280 * j + w) := by
  unfold hasAny280
  rw [bit_and, bit_or, bit_down, diffuse_bit, diffuse_bit]
  have ht1b : Bit (tiles g 1) (280 * j) := by
    have h0 : Bit (tiles g 1) (280 * j + 0) := (tile_bit g one_lt_280 hj (by decide : 0 < 280)).mpr rfl
    exact Nat.add_zero (280 * j) ▸ h0
  simp only [ht1b, and_true]
  constructor
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    · exact ⟨w, by omega, h⟩
    · exact ⟨23 + w, by omega, by simpa only [Nat.add_assoc] using h⟩
  · rintro ⟨w, hw, h⟩
    by_cases hlt : w < 256
    · exact Or.inl ⟨w, hlt, h⟩
    · exact Or.inr ⟨w - 23, by omega, by simpa only [show 280 * j + 23 + (w - 23) = 280 * j + w by omega] using h⟩
private theorem hasAny280_sub (g m : Nat) : ∀ i, Bit (hasAny280 (tiles g 1) m) i → Bit (tiles g 1) i :=
  fun _ h => (bit_and.mp h).2
private theorem bit_shl_sub_self_aux : ∀ (n m : Nat)
    (_ : ∀ k, Bit m k → k % 280 = 0 ∧ k / 280 < n)
    (j' y' : Nat) (_ : j' < n) (_ : y' < 279),
    Bit (Nat.sub (Nat.shiftLeft m 279) m) (280 * j' + y') ↔ Bit m (280 * j')
  | 0, _, _, _, _, hj0, _ => by omega
  | n + 1, m, hm, j', y', hj', hy' => by
    let lo := Nat.land m (low (280 * n))
    let top := m.testBit (280 * n)
    have hlt_lo : lo < 2 ^ (280 * n) := by
      have : lo ≤ low (280 * n) := Nat.and_le_right
      have hlow : low (280 * n) < 2 ^ (280 * n) := by
        change (1 <<< (280 * n)) - 1 < 2 ^ (280 * n)
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
      exact Nat.lt_of_le_of_lt this hlow
    have hm_eq : m = lo + (if top then 1 else 0) * 2 ^ (280 * n) := by
      rw [← or_eq_add_of_lt hlt_lo]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases hi : i < 280 * n
      · have hlo_i : lo.testBit i = m.testBit i := by
          change (m &&& low (280 * n)).testBit i = _; rw [Nat.testBit_and]
          rw [show (low (280 * n)).testBit i = true from bit_low.mpr hi, Bool.and_true]
        simp only [hlo_i, Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
      · have hlo_i : lo.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_lo (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)))
        rw [hlo_i, Bool.false_or]
        have hle : 280 * n ≤ i := Nat.le_of_not_lt hi
        simp only [hle, decide_true, Bool.true_and]
        by_cases heq : i = 280 * n
        · subst heq; rw [Nat.sub_self]; dsimp only [top]
          have : ∀ b : Bool, b = (if b = true then (1 : Nat) else 0).testBit 0 := fun b => by cases b <;> rfl
          exact this (m.testBit (280 * n))
        · have hm_i : m.testBit i = false := by
            cases hb : m.testBit i with
            | false => rfl
            | true => have ⟨hmod, hlt⟩ := hm i hb; omega
          have htop_i : (if top then (1 : Nat) else 0).testBit (i - 280 * n) = false := by
            have hlt2 : (if top then (1 : Nat) else 0) < 2 ^ (i - 280 * n) := by
              cases top with
              | false => exact Nat.two_pow_pos _
              | true => exact Nat.one_lt_two_pow (by omega)
            exact Nat.testBit_lt_two_pow hlt2
          rw [hm_i, htop_i]
    have hlo_inv : ∀ k, Bit lo k → k % 280 = 0 ∧ k / 280 < n := by
      intro k hk
      have ⟨h1, h2⟩ := bit_and.mp hk
      have hlt := bit_low.mp h2
      have ⟨hmod, _⟩ := hm k h1
      exact ⟨hmod, by omega⟩
    have hlo_bound : Nat.sub (Nat.shiftLeft lo 279) lo < 2 ^ (280 * n) := by
      cases n with
      | zero =>
        have hlo0 : lo = 0 := by
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
          cases hb : lo.testBit k with
          | false => rfl
          | true => have := (hlo_inv k hb).2; omega
        rw [hlo0]; decide
      | succ n' =>
        have hlo_small : lo < 2 ^ (280 * n' + 1) := by
          apply Decidable.byContradiction; intro hge
          have hle : 2 ^ (280 * n' + 1) ≤ lo := Nat.le_of_not_lt hge
          have hne : lo ≠ 0 := by have := Nat.two_pow_pos (280 * n' + 1); omega
          have hlog : 280 * n' + 1 ≤ Nat.log2 lo := by rw [Nat.le_log2 hne]; exact hle
          have htb : Bit lo (Nat.log2 lo) := Nat.testBit_log2 hne
          have ⟨hmod, hlt⟩ := hlo_inv (Nat.log2 lo) htb
          omega
        change (lo <<< 279) - lo < 2 ^ (280 * (n' + 1))
        rw [Nat.shiftLeft_eq]
        have hmul : lo * 2 ^ 279 < 2 ^ (280 * (n' + 1)) := by
          have hgen : ∀ a k x, x < 2 ^ a → x * 2 ^ k < 2 ^ (a + k) := fun a k x hx => by
            rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
          have heq : 280 * (n' + 1) = (280 * n' + 1) + 279 := by omega
          rw [heq]; exact hgen (280 * n' + 1) 279 lo hlo_small
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmul
    have hsub_eq : Nat.sub (Nat.shiftLeft m 279) m =
        Nat.sub (Nat.shiftLeft lo 279) lo + (if top then low 279 else 0) * 2 ^ (280 * n) := by
      change (m <<< 279) - m = (lo <<< 279) - lo + _
      rw [hm_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul]
      cases top with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      | true =>
        simp only [↓reduceIte, Nat.one_mul]
        have hlow279 : low 279 * 2 ^ (280 * n) = 2 ^ (280 * n) * 2 ^ 279 - 2 ^ (280 * n) := low_mul_eq 279 (2 ^ (280 * n))
        have hlo_le : lo ≤ lo * 2 ^ 279 := Nat.le_mul_of_pos_right lo (Nat.two_pow_pos 279)
        have htop_le : 2 ^ (280 * n) ≤ 2 ^ (280 * n) * 2 ^ 279 :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 279)
        rw [hlow279]; generalize 2 ^ 279 = P at hlo_le htop_le ⊢; omega
    rw [hsub_eq, ← or_eq_add_of_lt hlo_bound]
    change Bit (Nat.lor (Nat.sub (Nat.shiftLeft lo 279) lo) ((if top then low 279 else 0) * 2 ^ (280 * n))) (280 * j' + y') ↔ _
    rw [bit_or]
    by_cases hjlt : j' < n
    · have hhi_f : ¬ Bit ((if top then low 279 else 0) * 2 ^ (280 * n)) (280 * j' + y') := by
        rw [← shl_eq, bit_up]; intro ⟨hle, _⟩; omega
      have hm_lo : Bit lo (280 * j') ↔ Bit m (280 * j') := by
        rw [bit_and, bit_low]
        have hlt : 280 * j' < 280 * n := by omega
        simp only [hlt, and_true]
      simp only [hhi_f, or_false, bit_shl_sub_self_aux n lo hlo_inv j' y' hjlt hy', hm_lo]
    · have hjeq : j' = n := by omega
      subst j'
      have hlo_f : ¬ Bit (Nat.sub (Nat.shiftLeft lo 279) lo) (280 * n + y') :=
        testBit_ge_false hlo_bound (by omega)
      simp only [hlo_f, false_or]
      cases htop : top with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact ⟨fun h => False.elim (bit_zero_false h), fun h => by rw [Bit] at h; dsimp only [top] at htop; rw [htop] at h; exact Bool.noConfusion h⟩
      | true =>
        simp only [↓reduceIte]
        rw [← shl_eq, bit_up, show 280 * n + y' - 280 * n = y' by omega, bit_low]
        exact ⟨fun _ => htop, fun _ => ⟨by omega, hy'⟩⟩
private theorem bit_shl_sub_self (g h j y : Nat) (hh : ∀ i, Bit h i → Bit (tiles g 1) i)
    (hj : j < 2 ^ g) (hy : y < 279) :
    Bit (Nat.sub (Nat.shiftLeft h 279) h) (280 * j + y) ↔ Bit h (280 * j) := by
  have hdiv : ∀ k, (h.testBit k = true) → k % 280 = 0 ∧ k / 280 < 2 ^ g := by
    intro k hk
    have ht := hh k hk
    have hlt : k < 280 * 2 ^ g := by
      apply Decidable.byContradiction; intro hge
      exact testBit_ge_false (tiles_bound g one_lt_280) (Nat.le_of_not_lt hge) ht
    have hmod : k % 280 = 0 := by
      rw [show k = 280 * (k / 280) + k % 280 by omega,
          tile_bit g one_lt_280 (by omega) (Nat.mod_lt k (by decide))] at ht
      apply Decidable.byContradiction; intro hne
      cases hm : k % 280 with
      | zero => exact hne hm
      | succ r =>
        rw [hm] at ht
        have : (1 : Nat).testBit (r + 1) = false := by
          simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
        rw [Bit, this] at ht; exact Bool.noConfusion ht
    exact ⟨hmod, by omega⟩
  exact bit_shl_sub_self_aux (2 ^ g) h hdiv j y hj hy
private theorem firstPerLane_uniq {g : Nat} {p : Nat}
    (hp : ∀ i, Bit p i → Bit (tiles g (low 279)) i) :
    let t1 := tiles g 1
    let guard := Nat.shiftLeft t1 279
    let pg := Nat.lor p guard
    let m := Nat.land p (Nat.xor pg (Nat.sub pg t1))
    (∀ i, Bit m i → Bit p i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m y → AtBit j m z → y = z) := by
  dsimp only
  let t1 := tiles g 1
  let guard := Nat.shiftLeft t1 279
  let pg := Nat.lor p guard
  let m := Nat.land p (Nat.xor pg (Nat.sub pg t1))
  refine ⟨fun _ h => (bit_and.mp h).1, fun j y z hj hy hz hby hbz => ?_⟩
  have hsub_bit : ∀ j' x', j' < 2 ^ g → x' < 279 → Bit p (280 * j' + x') →
      (∀ w < x', ¬ Bit p (280 * j' + w)) →
      ∀ u, x' < u → u < 279 → ¬ Bit (Nat.xor pg (Nat.sub pg t1)) (280 * j' + u) := by
    intro j' x' hj' hx' hpx' hmin u hu1 hu2
    let lo_pg := Nat.land pg (low (280 * j'))
    let lo_t1 := Nat.land t1 (low (280 * j'))
    let rest_pg := Nat.shiftRight pg (280 * j')
    let rest_t1 := Nat.shiftRight t1 (280 * j')
    let lane_pg := Nat.land rest_pg (low 280)
    let hi_pg := Nat.shiftRight rest_pg 280
    let hi_t1 := Nat.shiftRight rest_t1 280
    have hsplit : ∀ v k, v = Nat.land v (low k) + Nat.shiftRight v k * 2 ^ k := by
      intro v k
      have h1 : Nat.land v (low k) = v % 2 ^ k := by
        change (v &&& ((1 <<< k) - 1)) = v % 2 ^ k
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      have h2 : Nat.shiftRight v k = v / 2 ^ k := shr_eq v k
      rw [h1, h2, Nat.mul_comm]; exact (Nat.mod_add_div v (2 ^ k)).symm
    have hpg_de : pg = lo_pg + (lane_pg + hi_pg * 2 ^ 280) * 2 ^ (280 * j') := by
      rw [← hsplit rest_pg 280]; exact hsplit pg (280 * j')
    have ht1_lane : Nat.land rest_t1 (low 280) = 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      change (rest_t1 &&& low 280).testBit k = (1 : Nat).testBit k
      rw [Nat.testBit_and]
      by_cases hk : k < 280
      · rw [show (low 280).testBit k = true from bit_low.mpr hk, Bool.and_true]
        change (t1 >>> (280 * j')).testBit k = _
        rw [Nat.testBit_shiftRight]
        exact Bool.eq_iff_iff.mpr (tile_bit g one_lt_280 hj' hk)
      · have hf : (low 280).testBit k = false := by
          cases hb : (low 280).testBit k with
          | false => rfl
          | true => exact absurd (bit_low.mp hb) hk
        have h1f : (1 : Nat).testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 k (Nat.le_of_not_lt hk)))
        rw [hf, Bool.and_false, h1f]
    have ht1_de : t1 = lo_t1 + (1 + hi_t1 * 2 ^ 280) * 2 ^ (280 * j') := by
      rw [← ht1_lane, ← hsplit rest_t1 280]; exact hsplit t1 (280 * j')
    have hlane_le : ∀ q, q < 2 ^ g → Nat.land (Nat.shiftRight t1 (280 * q)) (low 280) ≤
        Nat.land (Nat.shiftRight pg (280 * q)) (low 280) := by
      intro q hq
      have h1 : Nat.land (Nat.shiftRight t1 (280 * q)) (low 280) = 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        change ((t1 >>> (280 * q)) &&& low 280).testBit k = (1 : Nat).testBit k
        rw [Nat.testBit_and]
        by_cases hk : k < 280
        · rw [show (low 280).testBit k = true from bit_low.mpr hk, Bool.and_true, Nat.testBit_shiftRight]
          exact Bool.eq_iff_iff.mpr (tile_bit g one_lt_280 hq hk)
        · have hf : (low 280).testBit k = false := by
            cases hb : (low 280).testBit k with
            | false => rfl
            | true => exact absurd (bit_low.mp hb) hk
          have h1f : (1 : Nat).testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 k (Nat.le_of_not_lt hk)))
          rw [hf, Bool.and_false, h1f]
      rw [h1]
      have hg279 : Bit (Nat.land (Nat.shiftRight pg (280 * q)) (low 280)) 279 := by
        rw [bit_and, bit_down, bit_low]
        refine ⟨?_, by decide⟩
        apply bit_or.mpr; right; dsimp only [guard, t1]
        rw [tiles_shl_eq g 279 (by decide), show 279 + 280 * q = 280 * q + 279 by omega,
            tile_bit g (shl1_lt_280 (by decide)) hq (by decide), bit_up]
        exact ⟨Nat.le_refl 279, rfl⟩
      apply Decidable.byContradiction; intro hlt
      have hz : Nat.land (Nat.shiftRight pg (280 * q)) (low 280) = 0 := by omega
      rw [hz] at hg279; exact bit_zero_false hg279
    have hprefix_le : ∀ k, k ≤ 2 ^ g → Nat.land t1 (low (280 * k)) ≤ Nat.land pg (low (280 * k)) := by
      intro k hk
      induction k with
      | zero =>
        have h0 : low 0 = 0 := rfl
        rw [Nat.mul_zero, h0]; change (t1 &&& 0) ≤ (pg &&& 0); simp only [Nat.and_zero, Nat.le_refl]
      | succ k ih =>
        have hstep : ∀ v, Nat.land v (low (280 * (k + 1))) =
            Nat.land v (low (280 * k)) + Nat.land (Nat.shiftRight v (280 * k)) (low 280) * 2 ^ (280 * k) := by
          intro v
          have h1 := hsplit (Nat.land v (low (280 * (k + 1)))) (280 * k)
          have hl : Nat.land (Nat.land v (low (280 * (k + 1)))) (low (280 * k)) = Nat.land v (low (280 * k)) := by
            apply Nat.eq_of_testBit_eq; intro i
            change ((v &&& low (280 * (k + 1))) &&& low (280 * k)).testBit i = (v &&& low (280 * k)).testBit i
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
            by_cases hi : i < 280 * k
            · have h1' : (low (280 * k)).testBit i = true := bit_low.mpr hi
              have h2' : (low (280 * (k + 1))).testBit i = true := bit_low.mpr (by omega)
              rw [h1', h2', Bool.and_true, Bool.and_true]
            · have h1' : (low (280 * k)).testBit i = false := by
                cases hb : (low (280 * k)).testBit i with
                | false => rfl
                | true => exact absurd (bit_low.mp hb) hi
              rw [h1', Bool.and_false, Bool.and_false]
          have hr : Nat.shiftRight (Nat.land v (low (280 * (k + 1)))) (280 * k) =
              Nat.land (Nat.shiftRight v (280 * k)) (low 280) := by
            apply Nat.eq_of_testBit_eq; intro i
            change ((v &&& low (280 * (k + 1))) >>> (280 * k)).testBit i = ((v >>> (280 * k)) &&& low 280).testBit i
            rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
            have hlo : (low (280 * (k + 1))).testBit (280 * k + i) = (low 280).testBit i := by
              apply Bool.eq_iff_iff.mpr
              change Bit (low (280 * (k + 1))) (280 * k + i) ↔ Bit (low 280) i
              rw [bit_low, bit_low]; omega
            rw [hlo]
          rw [hl, hr] at h1; exact h1
        rw [hstep t1, hstep pg]
        exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ (hlane_le k (by omega)))
    have hlo_le : lo_t1 ≤ lo_pg := hprefix_le j' (by omega)
    have hhi_le : hi_t1 ≤ hi_pg := by
      have htot := hprefix_le (2 ^ g) (Nat.le_refl _)
      have hpg_lt : pg < 2 ^ (280 * 2 ^ g) := by
        change (p ||| guard) < _
        apply Nat.or_lt_two_pow
        · exact Nat.lt_of_le_of_lt (le_of_sub_bits hp) (tiles_bound g (low_lt_280 (Nat.le_refl 279)))
        · dsimp only [guard, t1]; rw [tiles_shl_eq g 279 (by decide)]; exact tiles_bound g (shl1_lt_280 (by decide))
      have ht1_lt : t1 < 2 ^ (280 * 2 ^ g) := tiles_bound g one_lt_280
      have hhi_step : ∀ k, k ≤ 2 ^ g → Nat.shiftRight t1 (280 * k) ≤ Nat.shiftRight pg (280 * k) := by
        intro k hk
        have hdown : ∀ m, m ≤ 2 ^ g → Nat.shiftRight t1 (280 * (2 ^ g - m)) ≤ Nat.shiftRight pg (280 * (2 ^ g - m)) := by
          intro m
          induction m with
          | zero =>
            intro _; rw [Nat.sub_zero]
            have hz1 : Nat.shiftRight t1 (280 * 2 ^ g) = 0 := by rw [shr_eq]; exact Nat.div_eq_of_lt ht1_lt
            rw [hz1]; exact Nat.zero_le _
          | succ m ih =>
            intro hm
            have hq : 2 ^ g - (m + 1) < 2 ^ g := by omega
            have hsh : ∀ v, Nat.shiftRight v (280 * (2 ^ g - (m + 1))) =
                Nat.land (Nat.shiftRight v (280 * (2 ^ g - (m + 1)))) (low 280) +
                Nat.shiftRight v (280 * (2 ^ g - m)) * 2 ^ 280 := by
              intro v
              have h1 := hsplit (Nat.shiftRight v (280 * (2 ^ g - (m + 1)))) 280
              have h2 : Nat.shiftRight (Nat.shiftRight v (280 * (2 ^ g - (m + 1)))) 280 =
                  Nat.shiftRight v (280 * (2 ^ g - m)) := by
                rw [shr_shr_eq, show 280 * (2 ^ g - (m + 1)) + 280 = 280 * (2 ^ g - m) by omega]
              rw [h2] at h1; exact h1
            rw [hsh t1, hsh pg]
            exact Nat.add_le_add (hlane_le _ hq) (Nat.mul_le_mul_right _ (ih (by omega)))
        have := hdown (2 ^ g - k) (Nat.sub_le _ _)
        rw [show 2 ^ g - (2 ^ g - k) = k by omega] at this; exact this
      have := hhi_step (j' + 1) (by omega)
      have hsh1 : hi_t1 = Nat.shiftRight t1 (280 * (j' + 1)) := by
        dsimp only [hi_t1, rest_t1]
        rw [shr_shr_eq, show 280 * j' + 280 = 280 * (j' + 1) by omega]
      have hsh2 : hi_pg = Nat.shiftRight pg (280 * (j' + 1)) := by
        dsimp only [hi_pg, rest_pg]
        rw [shr_shr_eq, show 280 * j' + 280 = 280 * (j' + 1) by omega]
      rw [hsh1, hsh2]; exact this
    have hlane_ge1 : 1 ≤ lane_pg := by
      have := hlane_le j' hj'
      rw [ht1_lane] at this; exact this
    have hlo_lt : lo_pg - lo_t1 < 2 ^ (280 * j') := by
      have hlo_lt' : lo_pg < 2 ^ (280 * j') := by
        have : lo_pg ≤ low (280 * j') := Nat.and_le_right
        have hlow : low (280 * j') < 2 ^ (280 * j') := by
          change (1 <<< (280 * j')) - 1 < 2 ^ (280 * j')
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        exact Nat.lt_of_le_of_lt this hlow
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlo_lt'
    have hlane_lt : lane_pg - 1 < 2 ^ 280 := by
      have hll : lane_pg < 2 ^ 280 := by
        have : lane_pg ≤ low 280 := Nat.and_le_right
        have hlow : low 280 < 2 ^ 280 := low_lt_pow2 280
        exact Nat.lt_of_le_of_lt this hlow
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hll
    have hsub_de : pg - t1 = (lo_pg - lo_t1) + ((lane_pg - 1) + (hi_pg - hi_t1) * 2 ^ 280) * 2 ^ (280 * j') := by
      rw [hpg_de, ht1_de]
      have h2 : 1 + hi_t1 * 2 ^ 280 ≤ lane_pg + hi_pg * 2 ^ 280 :=
        Nat.add_le_add hlane_ge1 (Nat.mul_le_mul_right _ hhi_le)
      have h3 : (1 + hi_t1 * 2 ^ 280) * 2 ^ (280 * j') ≤ (lane_pg + hi_pg * 2 ^ 280) * 2 ^ (280 * j') :=
        Nat.mul_le_mul_right _ h2
      have h4 : (lane_pg + hi_pg * 2 ^ 280) - (1 + hi_t1 * 2 ^ 280) = (lane_pg - 1) + (hi_pg - hi_t1) * 2 ^ 280 := by
        have hm := Nat.mul_le_mul_right (2 ^ 280) hhi_le
        rw [Nat.sub_mul]; omega
      rw [← h4, Nat.sub_mul]; omega
    have hbit_lane : ∀ (A B C : Nat), A < 2 ^ (280 * j') → B < 2 ^ 280 →
        (A + (B + C * 2 ^ 280) * 2 ^ (280 * j')).testBit (280 * j' + u) = B.testBit u := by
      intro A B C hA hB
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add]
      have hmod : (B + C * 2 ^ 280) / 2 ^ u % 2 = B / 2 ^ u % 2 := by
        have h280 : 2 ^ 280 = 2 ^ (280 - u) * 2 ^ u := by rw [← Nat.pow_add, show (280 - u) + u = 280 by omega]
        rw [h280, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos u)]
        have h2 : 2 ∣ 2 ^ (280 - u) := by
          have : 280 - u = (279 - u) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        rcases h2 with ⟨q, hq⟩
        rw [hq, Nat.mul_comm 2 q, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
    have hbit_pg_u : pg.testBit (280 * j' + u) = lane_pg.testBit u := by
      have hlo_lt' : lo_pg < 2 ^ (280 * j') := by
        have : lo_pg ≤ low (280 * j') := Nat.and_le_right
        have hlow : low (280 * j') < 2 ^ (280 * j') := by
          change (1 <<< (280 * j')) - 1 < 2 ^ (280 * j')
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        exact Nat.lt_of_le_of_lt this hlow
      have hll : lane_pg < 2 ^ 280 := by
        have : lane_pg ≤ low 280 := Nat.and_le_right
        have hlow : low 280 < 2 ^ 280 := low_lt_pow2 280
        exact Nat.lt_of_le_of_lt this hlow
      rw [hpg_de]; exact hbit_lane lo_pg lane_pg hi_pg hlo_lt' hll
    have hbit_sub_u : (pg - t1).testBit (280 * j' + u) = (lane_pg - 1).testBit u := by
      rw [hsub_de]; exact hbit_lane (lo_pg - lo_t1) (lane_pg - 1) (hi_pg - hi_t1) hlo_lt hlane_lt
    have hlane_mod : lane_pg % 2 ^ (x' + 1) = 2 ^ x' := by
      have hdiv_ge : 2 ^ x' ∣ lane_pg := by
        apply Nat.dvd_of_mod_eq_zero
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases hk : k < x'
        · simp only [hk, decide_true, Bool.true_and]
          cases htb : lane_pg.testBit k with
          | false => rfl
          | true =>
            exfalso; apply hmin k hk
            have h1 := bit_down.mp (bit_and.mp htb).1
            rw [show k + 280 * j' = 280 * j' + k by omega] at h1
            rcases bit_or.mp h1 with hpk | hgk
            · exact hpk
            · dsimp only [guard, t1] at hgk; rw [tiles_shl_eq g 279 (by decide), tile_bit g (shl1_lt_280 (by decide)) hj' (by omega), bit_up] at hgk
              omega
        · simp only [hk, decide_false, Bool.false_and]
      have hbit_x : lane_pg.testBit x' = true := by
        apply bit_and.mpr
        refine ⟨bit_down.mpr ?_, bit_low.mpr (by omega)⟩
        rw [show x' + 280 * j' = 280 * j' + x' by omega]
        exact bit_or.mpr (Or.inl hpx')
      rcases hdiv_ge with ⟨q, hq⟩
      have hq_odd : q % 2 = 1 := by
        rw [hq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos x'),
            Nat.and_comm, Nat.and_one_is_mod] at hbit_x
        cases hqm : q % 2 with
        | zero => rw [hqm] at hbit_x; exact Bool.noConfusion hbit_x
        | succ r =>
          have : q % 2 < 2 := Nat.mod_lt q (by decide)
          omega
      rw [hq, Nat.pow_succ, Nat.mul_mod_mul_left, hq_odd, Nat.mul_one]
    have hsame_u : (lane_pg - 1).testBit u = lane_pg.testBit u := by
      have hpos : 0 < 2 ^ x' := Nat.two_pow_pos x'
      have hde : lane_pg = 2 ^ x' + (lane_pg / 2 ^ (x' + 1)) * 2 ^ (x' + 1) := by
        have := (Nat.mod_add_div lane_pg (2 ^ (x' + 1))).symm
        rw [hlane_mod, Nat.mul_comm] at this; exact this
      have hde1 : lane_pg - 1 = (2 ^ x' - 1) + (lane_pg / 2 ^ (x' + 1)) * 2 ^ (x' + 1) := by
        have hsub : ∀ a b, 0 < a → a + b - 1 = (a - 1) + b := fun a b ha => by omega
        exact (congrArg (· - 1) hde).trans (hsub (2 ^ x') _ hpos)
      have hdiv_eq : (lane_pg - 1) / 2 ^ u = lane_pg / 2 ^ u := by
        have hpow : 2 ^ u = 2 ^ (x' + 1) * 2 ^ (u - (x' + 1)) := by
          rw [← Nat.pow_add, show x' + 1 + (u - (x' + 1)) = u by omega]
        have hlt1 : 2 ^ x' < 2 ^ (x' + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        have hlt2 : 2 ^ x' - 1 < 2 ^ (x' + 1) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt1
        have hL : (lane_pg - 1) / 2 ^ u = lane_pg / 2 ^ (x' + 1) / 2 ^ (u - (x' + 1)) := by
          rw [hde1, hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt2, Nat.zero_add]
        have hR : lane_pg / 2 ^ u = lane_pg / 2 ^ (x' + 1) / 2 ^ (u - (x' + 1)) := by
          rw [hde, hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt1, Nat.zero_add]
        rw [hL, hR]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq]
    rw [Bit, testBit_xor', hbit_pg_u]; change ¬ (lane_pg.testBit u != (pg - t1).testBit (280 * j' + u)) = true
    rw [hbit_sub_u, hsame_u]; cases lane_pg.testBit u <;> decide
  have hpy : AtBit j p y := (bit_and.mp hby).1
  have hpz : AtBit j p z := (bit_and.mp hbz).1
  have hmin_ex : ∀ k, (∃ v ≤ k, Bit p (280 * j + v)) →
      ∃ w ≤ k, Bit p (280 * j + w) ∧ ∀ v < w, ¬ Bit p (280 * j + v) := by
    intro k
    induction k with
    | zero =>
      rintro ⟨v, hv, hpv⟩
      have hv0 : v = 0 := by omega
      subst hv0
      exact ⟨0, Nat.le_refl 0, hpv, fun u hu => by omega⟩
    | succ k ih =>
      intro hex
      by_cases hlo : ∃ v ≤ k, Bit p (280 * j + v)
      · rcases ih hlo with ⟨w, hwk, hpw, hmin⟩
        exact ⟨w, by omega, hpw, hmin⟩
      · rcases hex with ⟨v, hv, hpv⟩
        have hvk : v = k + 1 := by
          apply Decidable.byContradiction; intro hne
          exact hlo ⟨v, by omega, hpv⟩
        subst hvk
        exact ⟨k + 1, Nat.le_refl _, hpv, fun u hu h => hlo ⟨u, by omega, h⟩⟩
  rcases hmin_ex y ⟨y, Nat.le_refl y, hpy⟩ with ⟨w, hwy, hpw, hmin⟩
  have hy_eq : y = w := by
    apply Decidable.byContradiction; intro hne
    exact hsub_bit j w hj (by omega) hpw hmin y (by omega) hy (bit_and.mp hby).2
  have hz_eq : z = w := by
    apply Decidable.byContradiction; intro hne
    by_cases hlt : z < w
    · exact hmin z hlt hpz
    · exact hsub_bit j w hj (by omega) hpw hmin z (by omega) hz (bit_and.mp hbz).2
  rw [hy_eq, hz_eq]
private def pickOr280 (t1 M m1 m2 : Nat) : Nat :=
  let has1 := hasAny280 t1 m1
  let full1 := Nat.sub (Nat.shiftLeft has1 279) has1
  Nat.lor m1 (Nat.land m2 (Nat.xor M full1))
private theorem pickOr280_props {g : Nat} {m1 m2 : Nat}
    (h1sub : ∀ i, Bit m1 i → Bit (tiles g (low 279)) i)
    (h2sub : ∀ i, Bit m2 i → Bit (tiles g (low 279)) i)
    (h1u : ∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m1 y → AtBit j m1 z → y = z)
    (h2u : ∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m2 y → AtBit j m2 z → y = z) :
    let m := pickOr280 (tiles g 1) (tiles g (low 279)) m1 m2
    (∀ i, Bit m i → Bit (tiles g (low 279)) i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m y → AtBit j m z → y = z) := by
  dsimp only [pickOr280]
  let t1 := tiles g 1
  let M := tiles g (low 279)
  let has1 := hasAny280 t1 m1
  let full1 := Nat.sub (Nat.shiftLeft has1 279) has1
  refine ⟨fun i hi => (bit_or.mp hi).elim (h1sub i) (fun h => h2sub i (bit_and.mp h).1), ?_⟩
  intro j y z hj hy hz hby hbz
  by_cases hhas : Bit has1 (280 * j)
  · have hfy : Bit full1 (280 * j + y) := (bit_shl_sub_self g has1 j y (hasAny280_sub g m1) hj hy).mpr hhas
    have hfz : Bit full1 (280 * j + z) := (bit_shl_sub_self g has1 j z (hasAny280_sub g m1) hj hz).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_280 (Nat.le_refl 279)) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_280 (Nat.le_refl 279)) hj (by omega)).mpr (bit_low.mpr hz)
    have hxy : ¬ Bit (Nat.xor M full1) (280 * j + y) := by
      rw [Bit, testBit_xor', show M.testBit (280 * j + y) = true from hmy,
          show full1.testBit (280 * j + y) = true from hfy]; decide
    have hxz : ¬ Bit (Nat.xor M full1) (280 * j + z) := by
      rw [Bit, testBit_xor', show M.testBit (280 * j + z) = true from hmz,
          show full1.testBit (280 * j + z) = true from hfz]; decide
    exact h1u j y z hj hy hz
      ((bit_or.mp hby).elim id (fun h => False.elim (hxy (bit_and.mp h).2)))
      ((bit_or.mp hbz).elim id (fun h => False.elim (hxz (bit_and.mp h).2)))
  · have hno : ∀ w < 279, ¬ AtBit j m1 w := fun w hw hm1 =>
      hhas ((hasAny280_bit hj m1).mpr ⟨w, hw, hm1⟩)
    exact h2u j y z hj hy hz
      ((bit_or.mp hby).elim (fun h => False.elim (hno y hy h)) (fun h => (bit_and.mp h).1))
      ((bit_or.mp hbz).elim (fun h => False.elim (hno z hz h)) (fun h => (bit_and.mp h).1))
private def spread16_280 (u d d2 d4 d8 d16 r : Nat) : Nat :=
  match Nat.beq r 0 with
  | true => 0
  | false =>
    let m1 := Nat.lor r (Nat.shiftLeft r d)
    let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
    let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
    let m8 := Nat.lor m4 (Nat.shiftLeft m4 d8)
    Nat.land u (Nat.lor m8 (Nat.shiftLeft r d16))
private theorem spread16_280_sub {u d d2 d4 d8 d16 r i} (h : Bit (spread16_280 u d d2 d4 d8 d16 r) i) : Bit u i := by
  unfold spread16_280 at h
  split at h
  · exact False.elim (bit_zero_false h)
  · exact (bit_and.mp h).1
private def two15_280 (t1 u b d : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 u2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 u4d)
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 u8d)
  let st17 := Nat.sub (Nat.shiftLeft t1 (Nat.sub 279 d16)) t1
  let r2 := Nat.land st17 (Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16)))
  spread16_280 u d d2 d4 d8 d16 r2
private def twoAndThree280 (t1 u b d : Nat) : Nat × Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let t2d := Nat.shiftRight t2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 t2d)) (Nat.land u2 u2d)
  let h4 := Nat.lor (Nat.land t2 u2d) (Nat.land u2 t2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let t4d := Nat.shiftRight t4 d4
  let h4d := Nat.shiftRight h4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 t4d)) (Nat.land u4 u4d)
  let h8 := Nat.lor (Nat.lor (Nat.land h4 b4d) (Nat.land b4 h4d)) (Nat.lor (Nat.land t4 u4d) (Nat.land u4 t4d))
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let t8d := Nat.shiftRight t8 d8
  let h8d := Nat.shiftRight h8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 t8d)) (Nat.land u8 u8d)
  let h16 := Nat.lor (Nat.lor (Nat.land h8 b8d) (Nat.land b8 h8d)) (Nat.lor (Nat.land t8 u8d) (Nat.land u8 t8d))
  let bd16 := Nat.shiftRight b d16
  let ud16 := Nat.shiftRight u d16
  let st17 := Nat.sub (Nat.shiftLeft t1 (Nat.sub 279 d16)) t1
  let r2 := Nat.land st17 (Nat.lor (Nat.land t16 bd16) (Nat.land u16 ud16))
  let r3 := Nat.land st17 (Nat.lor (Nat.land h16 bd16) (Nat.land t16 ud16))
  (spread16_280 u d d2 d4 d8 d16 r2, spread16_280 u d d2 d4 d8 d16 r3)
private def gatherP2_ov (t1 u b : Nat) : Nat → Nat → Nat → (Nat × Nat)
  | 0, acc2, ov2 => (acc2, ov2)
  | n + 1, acc2, ov2 =>
    let v2 := two15_280 t1 u b (Nat.add n 1)
    match Nat.beq v2 0 with
    | true => gatherP2_ov t1 u b n acc2 ov2
    | false => gatherP2_ov t1 u b n (Nat.lor acc2 v2) (Nat.lor ov2 (Nat.land acc2 v2))
private theorem gatherP2_ov_sub {t1 u b : Nat} : ∀ n acc2 ov2,
    (∀ i, Bit acc2 i → Bit u i) → (∀ i, Bit ov2 i → Bit u i) →
    (∀ i, Bit (gatherP2_ov t1 u b n acc2 ov2).1 i → Bit u i) ∧
    (∀ i, Bit (gatherP2_ov t1 u b n acc2 ov2).2 i → Bit u i)
  | 0, _, _, h2, ho => ⟨h2, ho⟩
  | n + 1, acc2, ov2, h2, ho => by
    rw [gatherP2_ov]
    split
    · exact gatherP2_ov_sub n acc2 ov2 h2 ho
    · exact gatherP2_ov_sub n _ _
        (fun i h => (bit_or.mp h).elim (h2 i) spread16_280_sub)
        (fun i h => (bit_or.mp h).elim (ho i) (fun h' => h2 i (bit_and.mp h').1))
private def gatherP23_ov (t1 u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat)
  | 0, acc2, ov2, acc3, ov3 => (acc2, ov2, acc3, ov3)
  | n + 1, acc2, ov2, acc3, ov3 =>
    let (v2, v3) := twoAndThree280 t1 u b (Nat.add n 1)
    let p2 := match Nat.beq v2 0 with | true => (acc2, ov2) | false => (Nat.lor acc2 v2, Nat.lor ov2 (Nat.land acc2 v2))
    let p3 := match Nat.beq v3 0 with | true => (acc3, ov3) | false => (Nat.lor acc3 v3, Nat.lor ov3 (Nat.land acc3 v3))
    gatherP23_ov t1 u b n p2.1 p2.2 p3.1 p3.2
private theorem gatherP23_ov_sub {t1 u b : Nat} : ∀ n acc2 ov2 acc3 ov3,
    (∀ i, Bit acc2 i → Bit u i) → (∀ i, Bit ov2 i → Bit u i) →
    (∀ i, Bit acc3 i → Bit u i) → (∀ i, Bit ov3 i → Bit u i) →
    let res := gatherP23_ov t1 u b n acc2 ov2 acc3 ov3
    (∀ i, Bit res.1 i → Bit u i) ∧ (∀ i, Bit res.2.1 i → Bit u i) ∧
    (∀ i, Bit res.2.2.1 i → Bit u i) ∧ (∀ i, Bit res.2.2.2 i → Bit u i)
  | 0, _, _, _, _, h2, ho2, h3, ho3 => ⟨h2, ho2, h3, ho3⟩
  | n + 1, acc2, ov2, acc3, ov3, h2, ho2, h3, ho3 => by
    rw [gatherP23_ov]
    have hv2 : ∀ i, Bit (twoAndThree280 t1 u b (Nat.add n 1)).1 i → Bit u i := fun _ => spread16_280_sub
    have hv3 : ∀ i, Bit (twoAndThree280 t1 u b (Nat.add n 1)).2 i → Bit u i := fun _ => spread16_280_sub
    let p2 := match Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).1 0 with
      | true => (acc2, ov2)
      | false => (Nat.lor acc2 (twoAndThree280 t1 u b (Nat.add n 1)).1, Nat.lor ov2 (Nat.land acc2 (twoAndThree280 t1 u b (Nat.add n 1)).1))
    let p3 := match Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).2 0 with
      | true => (acc3, ov3)
      | false => (Nat.lor acc3 (twoAndThree280 t1 u b (Nat.add n 1)).2, Nat.lor ov3 (Nat.land acc3 (twoAndThree280 t1 u b (Nat.add n 1)).2))
    have hp2_1 : ∀ i, Bit p2.1 i → Bit u i := by
      dsimp only [p2]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).1 0 with
      | true => exact h2
      | false => exact fun i h => (bit_or.mp h).elim (h2 i) (hv2 i)
    have hp2_2 : ∀ i, Bit p2.2 i → Bit u i := by
      dsimp only [p2]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).1 0 with
      | true => exact ho2
      | false => exact fun i h => (bit_or.mp h).elim (ho2 i) (fun h' => h2 i (bit_and.mp h').1)
    have hp3_1 : ∀ i, Bit p3.1 i → Bit u i := by
      dsimp only [p3]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).2 0 with
      | true => exact h3
      | false => exact fun i h => (bit_or.mp h).elim (h3 i) (hv3 i)
    have hp3_2 : ∀ i, Bit p3.2 i → Bit u i := by
      dsimp only [p3]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).2 0 with
      | true => exact ho3
      | false => exact fun i h => (bit_or.mp h).elim (ho3 i) (fun h' => h3 i (bit_and.mp h').1)
    exact gatherP23_ov_sub n p2.1 p2.2 p3.1 p3.2 hp2_1 hp2_2 hp3_1 hp3_2
private def first1 (t1 guard p : Nat) : Nat :=
  let pg := Nat.lor p guard
  Nat.land p (Nat.xor pg (Nat.sub pg t1))
private theorem first1_props {g p : Nat} (hp : ∀ i, Bit p i → Bit (tiles g (low 279)) i) :
    let m := first1 (tiles g 1) (Nat.shiftLeft (tiles g 1) 279) p
    (∀ i, Bit m i → Bit (tiles g (low 279)) i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m y → AtBit j m z → y = z) := by
  have h := firstPerLane_uniq hp
  exact ⟨fun i hi => hp i (h.1 i hi), h.2⟩
private def pickMaskP2 (t1 M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let (pool2, ov2) := gatherP2_ov t1 u s.2 14 0 0
  let mid := Nat.sub (Nat.shiftLeft t1 190) (Nat.shiftLeft t1 90)
  let guard := Nat.shiftLeft t1 279
  let m_o2m := first1 t1 guard (Nat.land ov2 mid)
  let m_o2  := first1 t1 guard ov2
  let m_p2m := first1 t1 guard (Nat.land pool2 mid)
  let m_p2  := first1 t1 guard pool2
  let m_um  := first1 t1 guard (Nat.land u mid)
  let m_u   := first1 t1 guard u
  let r1 := pickOr280 t1 M m_um m_u
  let r2 := pickOr280 t1 M m_p2 r1
  let r3 := pickOr280 t1 M m_p2m r2
  let r4 := pickOr280 t1 M m_o2 r3
  pickOr280 t1 M m_o2m r4
private def pickMaskP23 (t1 M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let v14 := two15_280 t1 u s.2 14
  let v13 := two15_280 t1 u s.2 13
  let a2_0 := Nat.lor v14 v13
  let o2_0 := Nat.land v14 v13
  let (pool2, ov2, pool3, ov3) := gatherP23_ov t1 u s.2 12 a2_0 o2_0 0 0
  let mid := Nat.sub (Nat.shiftLeft t1 190) (Nat.shiftLeft t1 90)
  let guard := Nat.shiftLeft t1 279
  let p23 := Nat.land pool2 pool3
  let m_o2m := first1 t1 guard (Nat.land ov2 mid)
  let m_o2  := first1 t1 guard ov2
  let m_23m := first1 t1 guard (Nat.land p23 mid)
  let m_23  := first1 t1 guard p23
  let m_p2m := first1 t1 guard (Nat.land pool2 mid)
  let m_p2  := first1 t1 guard pool2
  let m_o3m := first1 t1 guard (Nat.land ov3 mid)
  let m_o3  := first1 t1 guard ov3
  let m_p3m := first1 t1 guard (Nat.land pool3 mid)
  let m_p3  := first1 t1 guard pool3
  let m_um  := first1 t1 guard (Nat.land u mid)
  let m_u   := first1 t1 guard u
  let r1 := pickOr280 t1 M m_um m_u
  let r2 := pickOr280 t1 M m_p3 r1
  let r3 := pickOr280 t1 M m_p3m r2
  let r4 := pickOr280 t1 M m_o3 r3
  let r5 := pickOr280 t1 M m_o3m r4
  let r6 := pickOr280 t1 M m_p2 r5
  let r7 := pickOr280 t1 M m_p2m r6
  let r8 := pickOr280 t1 M m_23 r7
  let r9 := pickOr280 t1 M m_23m r8
  let r10 := pickOr280 t1 M m_o2 r9
  pickOr280 t1 M m_o2m r10
private theorem pickMask_props (usep3 : Bool) (g : Nat) (s : Nat × Nat) :
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let mask := if usep3 then pickMaskP23 t1 M s else pickMaskP2 t1 M s
    (∀ i, Bit mask i → Bit M i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j mask y → AtBit j mask z → y = z) := by
  dsimp only
  let t1 := tiles g 1
  let M := tiles g (low 279)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let mid := Nat.sub (Nat.shiftLeft t1 190) (Nat.shiftLeft t1 90)
  have hu : ∀ i, Bit u i → Bit M i := fun _ h => (bit_and.mp h).1
  have subM : ∀ p, (∀ i, Bit p i → Bit u i) → ∀ i, Bit p i → Bit M i := fun _ hp i h => hu i (hp i h)
  have subMid : ∀ p, (∀ i, Bit p i → Bit M i) → ∀ i, Bit (Nat.land p mid) i → Bit M i :=
    fun _ hp i h => hp i (bit_and.mp h).1
  have hmu := first1_props hu
  have hmum := first1_props (subMid u hu)
  have hr1 := pickOr280_props hmum.1 hmu.1 hmum.2 hmu.2
  cases usep3 with
  | false =>
    dsimp only [pickMaskP2]
    have hg2 := gatherP2_ov_sub (t1 := t1) (u := u) (b := s.2) 14 0 0
      (fun _ h => False.elim (bit_zero_false h)) (fun _ h => False.elim (bit_zero_false h))
    have hp2 := subM _ hg2.1
    have ho2 := subM _ hg2.2
    have hm_p2 := first1_props hp2
    have hm_p2m := first1_props (subMid _ hp2)
    have hm_o2 := first1_props ho2
    have hm_o2m := first1_props (subMid _ ho2)
    have hr2 := pickOr280_props hm_p2.1 hr1.1 hm_p2.2 hr1.2
    have hr3 := pickOr280_props hm_p2m.1 hr2.1 hm_p2m.2 hr2.2
    have hr4 := pickOr280_props hm_o2.1 hr3.1 hm_o2.2 hr3.2
    exact pickOr280_props hm_o2m.1 hr4.1 hm_o2m.2 hr4.2
  | true =>
    dsimp only [pickMaskP23]
    have hv14 : ∀ i, Bit (two15_280 t1 u s.2 14) i → Bit u i := fun _ => spread16_280_sub
    have hv13 : ∀ i, Bit (two15_280 t1 u s.2 13) i → Bit u i := fun _ => spread16_280_sub
    have ha20 : ∀ i, Bit (Nat.lor (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) i → Bit u i :=
      fun i h => (bit_or.mp h).elim (hv14 i) (hv13 i)
    have ho20 : ∀ i, Bit (Nat.land (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) i → Bit u i :=
      fun i h => hv14 i (bit_and.mp h).1
    have hg23 := gatherP23_ov_sub (t1 := t1) (u := u) (b := s.2) 12 _ _ 0 0 ha20 ho20
      (fun _ h => False.elim (bit_zero_false h)) (fun _ h => False.elim (bit_zero_false h))
    have hp2 := subM _ hg23.1
    have ho2 := subM _ hg23.2.1
    have hp3 := subM _ hg23.2.2.1
    have ho3 := subM _ hg23.2.2.2
    let res23 := gatherP23_ov t1 u s.2 12 (Nat.lor (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) (Nat.land (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) 0 0
    have hp23 : ∀ i, Bit (Nat.land res23.1 res23.2.2.1) i → Bit M i := fun i h => hp2 i (bit_and.mp h).1
    have hm_p3 := first1_props hp3
    have hm_p3m := first1_props (subMid _ hp3)
    have hm_o3 := first1_props ho3
    have hm_o3m := first1_props (subMid _ ho3)
    have hm_p2 := first1_props hp2
    have hm_p2m := first1_props (subMid _ hp2)
    have hm_23 := first1_props hp23
    have hm_23m := first1_props (subMid _ hp23)
    have hm_o2 := first1_props ho2
    have hm_o2m := first1_props (subMid _ ho2)
    have hr2 := pickOr280_props hm_p3.1 hr1.1 hm_p3.2 hr1.2
    have hr3 := pickOr280_props hm_p3m.1 hr2.1 hm_p3m.2 hr2.2
    have hr4 := pickOr280_props hm_o3.1 hr3.1 hm_o3.2 hr3.2
    have hr5 := pickOr280_props hm_o3m.1 hr4.1 hm_o3m.2 hr4.2
    have hr6 := pickOr280_props hm_p2.1 hr5.1 hm_p2.2 hr5.2
    have hr7 := pickOr280_props hm_p2m.1 hr6.1 hm_p2m.2 hr6.2
    have hr8 := pickOr280_props hm_23.1 hr7.1 hm_23.2 hr7.2
    have hr9 := pickOr280_props hm_23m.1 hr8.1 hm_23m.2 hr8.2
    have hr10 := pickOr280_props hm_o2.1 hr9.1 hm_o2.2 hr9.2
    exact pickOr280_props hm_o2m.1 hr10.1 hm_o2m.2 hr10.2
private def unres280 (t1 a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (hasAny280 t1 (Nat.land s.1 s.2)))
private theorem unres280_bit {g j a : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hj : j < 2 ^ g) (hs : StateOk g j c s) (ha : Bit a (280 * j)) :
    Bit (unres280 (tiles g 1) a s) (280 * j) := by
  unfold unres280
  apply bit_and.mpr; refine ⟨ha, ?_⟩
  have hno : ¬ Bit (hasAny280 (tiles g 1) (Nat.land s.1 s.2)) (280 * j) := by
    intro h
    rcases (hasAny280_bit hj (Nat.land s.1 s.2)).mp h with ⟨w, hw, hwbit⟩
    have ⟨hr, hb⟩ := bit_and.mp hwbit
    have h1 := hs.1 w hw hr
    have h2 := hs.2.1 w hw hb
    rw [h1] at h2; exact Bool.noConfusion h2
  rw [Bit, testBit_xor', show a.testBit (280 * j) = true from ha]
  cases hd : (hasAny280 (tiles g 1) (Nat.land s.1 s.2)).testBit (280 * j) with
  | false => rfl
  | true => exact absurd hd hno
private theorem nonzero_mask {a i : Nat} (ha : Bit a i) : Nat.beq a 0 = false := by
  cases h : Nat.beq a 0 with
  | false => rfl
  | true =>
    have ha0 : a = 0 := Nat.beq_eq.mp h
    rw [ha0] at ha; exact absurd ha bit_zero_false
private def active280 (t1 n : Nat) : Nat := Nat.land t1 (low (Nat.mul 280 n))
private theorem active280_bit {g n j : Nat} (hj : j < 2 ^ g) (hjn : j < n) :
    Bit (active280 (tiles g 1) n) (280 * j) := by
  unfold active280
  apply bit_and.mpr
  have h0 : Bit (tiles g 1) (280 * j + 0) := (tile_bit g one_lt_280 hj (by decide : 0 < 280)).mpr rfl
  refine ⟨Nat.add_zero (280 * j) ▸ h0, bit_low.mpr (by change 280 * j < 280 * n; omega)⟩
private theorem active280_step {g a j k : Nat} (hk : k = j ∨ k = j + 2 ^ g) (ha : Bit a (280 * j)) :
    Bit (Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 280 g))) (280 * k) := by
  rw [tiles_shift_eq, bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl ha
  · exact Or.inr ⟨by omega, by simpa only [show 280 * (j + 2 ^ g) - 280 * 2 ^ g = 280 * j by omega] using ha⟩
private theorem unres280_sub {g a : Nat} {s : Nat × Nat} (ha : ∀ i, Bit a i → Bit (tiles g 1) i) :
    ∀ i, Bit (unres280 (tiles g 1) a s) i → Bit (tiles g 1) i :=
  fun i h => ha i (bit_and.mp h).1
private theorem active280_sub {g n : Nat} : ∀ i, Bit (active280 (tiles g 1) n) i → Bit (tiles g 1) i :=
  fun _ h => (bit_and.mp h).1
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat
private def K0 : Nat := low 280
private def K1 : Nat := low 560
private def K2 : Nat := low 1120
private def K3 : Nat := low 2240
private def K4 : Nat := low 4480
private def K5 : Nat := low 8960
private def K6 : Nat := low 17920
private def K7 : Nat := low 35840
private def K8 : Nat := low 71680
private def K9 : Nat := low 143360
private def K10 : Nat := low 286720
private def K11 : Nat := low 573440
private def K12 : Nat := low 1146880
private def K13 : Nat := low 2293760
private def K14 : Nat := low 4587520
private def lowTab : Nat → Nat
  | 0 => K0 | 1 => K1 | 2 => K2 | 3 => K3 | 4 => K4 | 5 => K5 | 6 => K6
  | 7 => K7 | 8 => K8 | 9 => K9 | 10 => K10 | 11 => K11 | 12 => K12 | 13 => K13 | 14 => K14
  | k => low (Nat.shiftLeft 280 k)
private theorem lowTab_eq (g : Nat) : lowTab g = low (280 * 2 ^ g) := by
  match g with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl
  | k + 15 => exact congrArg low (tiles_shift_eq (k + 15))
private def T0 : Nat := tiles 0 1
private def T1 : Nat := tiles 1 1
private def T2 : Nat := tiles 2 1
private def T3 : Nat := tiles 3 1
private def T4 : Nat := tiles 4 1
private def T5 : Nat := tiles 5 1
private def T6 : Nat := tiles 6 1
private def T7 : Nat := tiles 7 1
private def T8 : Nat := tiles 8 1
private def T9 : Nat := tiles 9 1
private def T10 : Nat := tiles 10 1
private def T11 : Nat := tiles 11 1
private def T12 : Nat := tiles 12 1
private def T13 : Nat := tiles 13 1
private def T14 : Nat := tiles 14 1
private def t1Tab : Nat → Nat
  | 0 => T0 | 1 => T1 | 2 => T2 | 3 => T3 | 4 => T4 | 5 => T5 | 6 => T6
  | 7 => T7 | 8 => T8 | 9 => T9 | 10 => T10 | 11 => T11 | 12 => T12 | 13 => T13 | 14 => T14
  | k => tiles k 1
private theorem t1Tab_eq (g : Nat) : t1Tab g = tiles g 1 := by
  match g with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl
  | _ + 15 => rfl
private def prefixSumAux (maskAll : Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | k + 1, step, v =>
    let v' := Nat.land (Nat.add v (Nat.shiftLeft v step)) maskAll
    prefixSumAux maskAll k (Nat.add step step) v'
private def routeStage (t1 : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → (Nat × Nat)
  | 0, _, _, r, bl, _ => (r, bl)
  | rem + 1, bbit, sh, r, bl, exc =>
    let mb := Nat.land (Nat.shiftRight exc bbit) t1
    match Nat.beq mb 0 with
    | true => routeStage t1 rem (Nat.add bbit 1) (Nat.add sh sh) r bl exc
    | false =>
      let M := Nat.sub (Nat.shiftLeft mb 279) mb
      let Me := Nat.sub (Nat.shiftLeft mb 16) mb
      let rMove := Nat.land r M
      let rStay := Nat.xor r rMove
      let r' := Nat.lor rStay (Nat.shiftRight rMove sh)
      let bMove := Nat.land bl M
      let bStay := Nat.xor bl bMove
      let bl' := Nat.lor bStay (Nat.shiftRight bMove sh)
      let eMove := Nat.land exc Me
      let eStay := Nat.xor exc eMove
      let exc' := Nat.lor eStay (Nat.shiftRight eMove sh)
      routeStage t1 rem (Nat.add bbit 1) (Nat.add sh sh) r' bl' exc'
private def compactSWAR (g t1 a : Nat) (s : Nat × Nat) : Lanes :=
  match Nat.beq a 0 with
  | true => ⟨0, 0, 0⟩
  | false =>
    match Nat.beq a t1 with
    | true => ⟨Nat.shiftLeft 1 g, s.1, s.2⟩
    | false =>
      let dead := Nat.xor t1 a
      let maskAll := lowTab g
      let inc := prefixSumAux maskAll g 280 dead
      let lastOff := Nat.mul 280 (Nat.sub (Nat.shiftLeft 1 g) 1)
      let totDead := Nat.shiftRight inc lastOff
      let liveCnt := Nat.sub (Nat.shiftLeft 1 g) totDead
      let actM := Nat.sub (Nat.shiftLeft a 279) a
      let actE := Nat.sub (Nat.shiftLeft a 16) a
      let exc := Nat.land (Nat.sub inc dead) actE
      let (r', b') := routeStage t1 g 0 280 (Nat.land s.1 actM) (Nat.land s.2 actM) exc
      ⟨liveCnt, r', b'⟩
private def laneVal (v q : Nat) : Nat := Nat.land (Nat.shiftRight v (280 * q)) (low 280)
private theorem laneVal_lt (v q : Nat) : laneVal v q < 2 ^ 280 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (low_lt_pow2 280)
private theorem laneVal_testBit (v q x : Nat) (hx : x < 280) :
    (laneVal v q).testBit x = v.testBit (280 * q + x) := by
  unfold laneVal
  change ((v >>> (280 * q)) &&& low 280).testBit x = _
  rw [Nat.testBit_and, show (low 280).testBit x = true from bit_low.mpr hx, Bool.and_true, Nat.testBit_shiftRight]
private theorem laneVal_eq_of_ge {v n q : Nat} (hv : v < 2 ^ (280 * n)) (hq : n ≤ q) : laneVal v q = 0 := by
  apply Nat.eq_of_testBit_eq; intro x; rw [Nat.zero_testBit]
  by_cases hx : x < 280
  · rw [laneVal_testBit v q x hx]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (pow2_le_pow2 (280 * n) (280 * q + x) (by omega)))
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))
private theorem laneVal_land_low (v n q : Nat) :
    laneVal (Nat.land v (low (280 * n))) q = if q < n then laneVal v q else 0 := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · rw [laneVal_testBit _ q x hx]
    change (v &&& low (280 * n)).testBit (280 * q + x) = _
    rw [Nat.testBit_and]
    by_cases hq : q < n
    · rw [if_pos hq, show (low (280 * n)).testBit (280 * q + x) = true from bit_low.mpr (by omega),
          Bool.and_true, laneVal_testBit v q x hx]
    · rw [if_neg hq, Nat.zero_testBit]
      have hf : (low (280 * n)).testBit (280 * q + x) = false := by
        cases hb : (low (280 * n)).testBit (280 * q + x) with
        | false => rfl
        | true => have := bit_low.mp hb; omega
      rw [hf, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
    split
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
    · rw [Nat.zero_testBit]
private theorem laneVal_shl (v s q : Nat) :
    laneVal (Nat.shiftLeft v (280 * s)) q = if q < s then 0 else laneVal v (q - s) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · rw [laneVal_testBit _ q x hx]
    change (v <<< (280 * s)).testBit (280 * q + x) = _
    rw [Nat.testBit_shiftLeft]
    by_cases hq : q < s
    · rw [if_pos hq, Nat.zero_testBit]
      have hnot : ¬ 280 * s ≤ 280 * q + x := by omega
      simp only [hnot, decide_false, Bool.false_and]
    · rw [if_neg hq, laneVal_testBit v (q - s) x hx]
      have hle : 280 * s ≤ 280 * q + x := by omega
      simp only [hle, decide_true, Bool.true_and, show 280 * q + x - 280 * s = 280 * (q - s) + x by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
    split
    · rw [Nat.zero_testBit]
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v (q - s)) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
private theorem laneVal_shr (v s q : Nat) :
    laneVal (Nat.shiftRight v (280 * s)) q = laneVal v (q + s) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · rw [laneVal_testBit _ q x hx, laneVal_testBit v (q + s) x hx]
    change (v >>> (280 * s)).testBit (280 * q + x) = _
    rw [Nat.testBit_shiftRight, show 280 * s + (280 * q + x) = 280 * (q + s) + x by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v (q + s)) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
private theorem laneVal_lor (a b q : Nat) : laneVal (Nat.lor a b) q = Nat.lor (laneVal a q) (laneVal b q) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · change _ = (laneVal a q ||| laneVal b q).testBit x
    rw [laneVal_testBit _ q x hx, Nat.testBit_or, laneVal_testBit a q x hx, laneVal_testBit b q x hx]
    change (a ||| b).testBit _ = _; rw [Nat.testBit_or]
  · change _ = (laneVal a q ||| laneVal b q).testBit x
    rw [Nat.testBit_or,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt a q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt b q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]; rfl
private theorem laneVal_land (a b q : Nat) : laneVal (Nat.land a b) q = Nat.land (laneVal a q) (laneVal b q) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · change _ = (laneVal a q &&& laneVal b q).testBit x
    rw [laneVal_testBit _ q x hx, Nat.testBit_and, laneVal_testBit a q x hx, laneVal_testBit b q x hx]
    change (a &&& b).testBit _ = _; rw [Nat.testBit_and]
  · change _ = (laneVal a q &&& laneVal b q).testBit x
    rw [Nat.testBit_and,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt a q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]; rfl
private theorem laneVal_xor (a b q : Nat) : laneVal (Nat.xor a b) q = Nat.xor (laneVal a q) (laneVal b q) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · change _ = (laneVal a q ^^^ laneVal b q).testBit x
    rw [laneVal_testBit _ q x hx, Nat.testBit_xor, laneVal_testBit a q x hx, laneVal_testBit b q x hx]
    change (a ^^^ b).testBit _ = _; rw [Nat.testBit_xor]
  · change _ = (laneVal a q ^^^ laneVal b q).testBit x
    rw [Nat.testBit_xor,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt a q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt b q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]; rfl
private theorem and_low_eq_mod (v k : Nat) : Nat.land v (low k) = v % 2 ^ k := by
  change (v &&& ((1 <<< k) - 1)) = v % 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
private theorem laneVal_zero_eq_mod (v : Nat) : laneVal v 0 = v % 2 ^ 280 := by
  unfold laneVal; rw [Nat.mul_zero]
  have hz : Nat.shiftRight v 0 = v := Nat.shiftRight_zero
  rw [hz]; exact and_low_eq_mod v 280
private theorem decomp_pow2 (v k : Nat) : v = v % 2 ^ k + Nat.shiftRight v k * 2 ^ k := by
  rw [shr_eq, Nat.mul_comm]; exact (Nat.mod_add_div v (2 ^ k)).symm
private theorem decomp_lane (v : Nat) : v = laneVal v 0 + Nat.shiftRight v 280 * 2 ^ 280 := by
  rw [laneVal_zero_eq_mod]; exact decomp_pow2 v 280
private theorem shr_add_mul_pow2 (k : Nat) {x y q : Nat} (hx : x = y + q * 2 ^ k) (hy : y < 2 ^ k) :
    Nat.shiftRight x k = q := by
  rw [shr_eq, hx, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hy, Nat.zero_add]
private theorem shr_lt_pow2_mul (k m : Nat) {v : Nat} (hv : v < 2 ^ (k + m)) :
    Nat.shiftRight v k < 2 ^ m := by
  rw [Nat.pow_add] at hv; rw [shr_eq]; exact Nat.div_lt_of_lt_mul hv
private theorem laneVal_add_all : ∀ (q a b : Nat),
    (∀ i ≤ q, laneVal a i + laneVal b i < 2 ^ 280) →
    laneVal (a + b) q = laneVal a q + laneVal b q
  | 0, a, b, h => by
    have h0 := h 0 (Nat.le_refl 0)
    have ha := decomp_lane a; have hb := decomp_lane b
    have hab : a + b = (laneVal a 0 + laneVal b 0) + (Nat.shiftRight a 280 + Nat.shiftRight b 280) * 2 ^ 280 := by
      rw [Nat.add_mul]; generalize 2 ^ 280 = P at ha hb ⊢; omega
    rw [laneVal_zero_eq_mod, hab, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
  | q + 1, a, b, h => by
    have h0 := h 0 (Nat.zero_le _)
    have ha := decomp_lane a; have hb := decomp_lane b
    have hab : a + b = (laneVal a 0 + laneVal b 0) + (Nat.shiftRight a 280 + Nat.shiftRight b 280) * 2 ^ 280 := by
      rw [Nat.add_mul]; generalize 2 ^ 280 = P at ha hb ⊢; omega
    have hdiv : Nat.shiftRight (a + b) 280 = Nat.shiftRight a 280 + Nat.shiftRight b 280 :=
      shr_add_mul_pow2 280 hab h0
    have hstep : ∀ v i, laneVal v (i + 1) = laneVal (Nat.shiftRight v 280) i := fun v i => by
      have := laneVal_shr v 1 i; rw [Nat.mul_one] at this; exact this.symm
    rw [hstep (a + b) q, hdiv, hstep a q, hstep b q]
    exact laneVal_add_all q (Nat.shiftRight a 280) (Nat.shiftRight b 280) (fun i hi => by
      rw [← hstep a i, ← hstep b i]; exact h (i + 1) (by omega))
private theorem le_of_laneVal_le : ∀ (n a b : Nat),
    a < 2 ^ (280 * n) → b < 2 ^ (280 * n) →
    (∀ i, i < n → laneVal b i ≤ laneVal a i) → b ≤ a
  | 0, a, b, ha, hb, _ => by rw [Nat.mul_zero, Nat.pow_zero] at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.zero_lt_succ n)
    have hsh_lt : ∀ v, v < 2 ^ (280 * (n + 1)) → Nat.shiftRight v 280 < 2 ^ (280 * n) := fun v hv => by
      have h280 : 280 * (n + 1) = 280 + 280 * n := by omega
      rw [h280] at hv; exact shr_lt_pow2_mul 280 (280 * n) hv
    have hstep : ∀ v i, laneVal (Nat.shiftRight v 280) i = laneVal v (i + 1) := fun v i => by
      have := laneVal_shr v 1 i; rw [Nat.mul_one] at this; exact this
    have ih := le_of_laneVal_le n (Nat.shiftRight a 280) (Nat.shiftRight b 280) (hsh_lt a ha) (hsh_lt b hb)
      (fun i hi => by rw [hstep a i, hstep b i]; exact h (i + 1) (by omega))
    have ha_d := decomp_lane a; have hb_d := decomp_lane b
    have hm := Nat.mul_le_mul_right (2 ^ 280) ih
    generalize 2 ^ 280 = P at ha_d hb_d hm; omega
private theorem laneVal_sub_all : ∀ (n a b : Nat),
    a < 2 ^ (280 * n) → b < 2 ^ (280 * n) →
    (∀ i, i < n → laneVal b i ≤ laneVal a i) →
    ∀ q, q < n → laneVal (a - b) q = laneVal a q - laneVal b q
  | 0, _, _, _, _, _, _, hq => by omega
  | n + 1, a, b, ha, hb, h, q, hq => by
    have h0 := h 0 (Nat.zero_lt_succ n)
    have hsh_lt : ∀ v, v < 2 ^ (280 * (n + 1)) → Nat.shiftRight v 280 < 2 ^ (280 * n) := fun v hv => by
      have h280 : 280 * (n + 1) = 280 + 280 * n := by omega
      rw [h280] at hv; exact shr_lt_pow2_mul 280 (280 * n) hv
    have hstep : ∀ v i, laneVal (Nat.shiftRight v 280) i = laneVal v (i + 1) := fun v i => by
      have := laneVal_shr v 1 i; rw [Nat.mul_one] at this; exact this
    have hge : Nat.shiftRight b 280 ≤ Nat.shiftRight a 280 :=
      le_of_laneVal_le n _ _ (hsh_lt a ha) (hsh_lt b hb) (fun i hi => by rw [hstep a i, hstep b i]; exact h (i + 1) (by omega))
    have ha_d := decomp_lane a; have hb_d := decomp_lane b
    have hab : a - b = (laneVal a 0 - laneVal b 0) + (Nat.shiftRight a 280 - Nat.shiftRight b 280) * 2 ^ 280 := by
      have hm := Nat.mul_le_mul_right (2 ^ 280) hge
      rw [Nat.sub_mul]; generalize 2 ^ 280 = P at ha_d hb_d hm ⊢; omega
    have hlt0 : laneVal a 0 - laneVal b 0 < 2 ^ 280 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (laneVal_lt a 0)
    cases q with
    | zero =>
      rw [laneVal_zero_eq_mod, hab, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt0]
    | succ q' =>
      have hdiv : Nat.shiftRight (a - b) 280 = Nat.shiftRight a 280 - Nat.shiftRight b 280 :=
        shr_add_mul_pow2 280 hab hlt0
      rw [← hstep (a - b) q', hdiv, ← hstep a q', ← hstep b q']
      exact laneVal_sub_all n _ _ (hsh_lt a ha) (hsh_lt b hb)
        (fun i hi => by rw [hstep a i, hstep b i]; exact h (i + 1) (by omega)) q' (by omega)
private def deadPrefix (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => deadPrefix a n + (if a.testBit (280 * n) then 0 else 1)
private theorem deadPrefix_le (a : Nat) : ∀ n, deadPrefix a n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by rw [deadPrefix]; have := deadPrefix_le a n; split <;> omega
private theorem deadPrefix_mono (a : Nat) : ∀ {m n}, m ≤ n → deadPrefix a m ≤ deadPrefix a n := by
  intro m n h
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    exact hm ▸ Nat.le_refl (deadPrefix a 0)
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [deadPrefix]; have := ih hmn; split <;> omega
    · have hme : m = n + 1 := by omega
      exact hme ▸ Nat.le_refl (deadPrefix a (n + 1))
private theorem deadPrefix_diff_le (a : Nat) : ∀ {m n}, m ≤ n → deadPrefix a n - deadPrefix a m ≤ n - m := by
  intro m n h
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]; exact Nat.le_refl 0
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [deadPrefix]; have := ih hmn; have := deadPrefix_mono a hmn; split <;> omega
    · have hme : m = n + 1 := by omega
      rw [hme]; omega
private theorem deadPrefix_diff_lt {a m n : Nat} (hmn : m < n) (hm : Bit a (280 * m)) :
    deadPrefix a n - deadPrefix a m < n - m := by
  have h1 : deadPrefix a (m + 1) = deadPrefix a m := by
    rw [deadPrefix, show a.testBit (280 * m) = true from hm]; simp only [↓reduceIte, Nat.add_zero]
  have h2 := deadPrefix_diff_le a (show m + 1 ≤ n by omega)
  have h3 := deadPrefix_mono a (show m + 1 ≤ n by omega)
  omega
private theorem pos_strict_mono {a q1 q2 bbit : Nat} (hq : q1 < q2) (h1 : Bit a (280 * q1)) :
    q1 - deadPrefix a q1 % 2 ^ bbit < q2 - deadPrefix a q2 % 2 ^ bbit := by
  have hle1 : deadPrefix a q1 ≤ q1 := deadPrefix_le a q1
  have hle2 : deadPrefix a q2 ≤ q2 := deadPrefix_le a q2
  have hmono : deadPrefix a q1 ≤ deadPrefix a q2 := deadPrefix_mono a (by omega)
  have hlt : deadPrefix a q2 - deadPrefix a q1 < q2 - q1 := deadPrefix_diff_lt hq h1
  have hdiv : deadPrefix a q1 / 2 ^ bbit ≤ deadPrefix a q2 / 2 ^ bbit := Nat.div_le_div_right hmono
  have hde1 := Nat.div_add_mod (deadPrefix a q1) (2 ^ bbit)
  have hde2 := Nat.div_add_mod (deadPrefix a q2) (2 ^ bbit)
  have hmul : 2 ^ bbit * (deadPrefix a q1 / 2 ^ bbit) ≤ 2 ^ bbit * (deadPrefix a q2 / 2 ^ bbit) :=
    Nat.mul_le_mul_left _ hdiv
  have hmod1 : deadPrefix a q1 % 2 ^ bbit ≤ deadPrefix a q1 := Nat.mod_le _ _
  have hmod2 : deadPrefix a q2 % 2 ^ bbit ≤ deadPrefix a q2 := Nat.mod_le _ _
  omega
private theorem laneVal_broadcast {g h K q : Nat} (hh : ∀ i, Bit h i → Bit (tiles g 1) i)
    (hK : K ≤ 279) (hq : q < 2 ^ g) :
    laneVal (Nat.sub (Nat.shiftLeft h K) h) q = if h.testBit (280 * q) then low K else 0 := by
  have hlt_h : h < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt (le_of_sub_bits hh) (tiles_bound g one_lt_280)
  have hlane_h : ∀ i, i < 2 ^ g → laneVal h i = if h.testBit (280 * i) then 1 else 0 := by
    intro i hi
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 280
    · rw [laneVal_testBit h i x hx]
      cases x with
      | zero =>
        rw [Nat.add_zero]; cases h.testBit (280 * i) <;> rfl
      | succ x' =>
        have hfalse : h.testBit (280 * i + (x' + 1)) = false := by
          cases hb : h.testBit (280 * i + (x' + 1)) with
          | false => rfl
          | true =>
            have ht := hh _ hb
            rw [tile_bit g one_lt_280 hi (by omega)] at ht
            have : (1 : Nat).testBit (x' + 1) = false := by
              simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
            rw [Bit, this] at ht; exact Bool.noConfusion ht
        rw [hfalse]
        cases h.testBit (280 * i) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        | true => simp only [↓reduceIte, Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt h i) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
      cases h.testBit (280 * i) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      | true => exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
  have hsh_lane : ∀ i, i < 2 ^ g → laneVal (Nat.shiftLeft h K) i = if h.testBit (280 * i) then 2 ^ K else 0 := by
    intro i hi
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 280
    · rw [laneVal_testBit _ i x hx]
      change (h <<< K).testBit (280 * i + x) = _
      rw [Nat.testBit_shiftLeft]
      by_cases hKx : K ≤ x
      · have hle : K ≤ 280 * i + x := by omega
        simp only [hle, decide_true, Bool.true_and, show 280 * i + x - K = 280 * i + (x - K) by omega]
        rw [← laneVal_testBit h i (x - K) (by omega), hlane_h i hi]
        cases h.testBit (280 * i) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        | true =>
          simp only [↓reduceIte]
          by_cases hxeq : x = K
          · subst hxeq; rw [Nat.sub_self, Nat.testBit_two_pow_self]; rfl
          · have hgt : 0 < x - K := by omega
            have h1 : (1 : Nat).testBit (x - K) = false := by
              cases hq' : x - K with
              | zero => omega
              | succ r => simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
            have h2 : (2 ^ K).testBit x = false := by
              rw [Nat.testBit_two_pow, decide_eq_false (by omega)]
            rw [h1, h2]
      · have hxlt : x < K := Nat.lt_of_not_le hKx
        have h2f : (if h.testBit (280 * i) = true then 2 ^ K else 0).testBit x = false := by
          cases h.testBit (280 * i) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          | true => simp only [↓reduceIte, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        rw [h2f]
        by_cases hle : K ≤ 280 * i + x
        · simp only [hle, decide_true, Bool.true_and]
          have hipos : 0 < i := by omega
          have hprev : 280 * i + x - K = 280 * (i - 1) + (280 + x - K) := by omega
          rw [hprev, ← laneVal_testBit h (i - 1) (280 + x - K) (by omega), hlane_h (i - 1) (by omega)]
          have hnz : 0 < 280 + x - K := by omega
          cases h.testBit (280 * (i - 1)) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          | true =>
            simp only [↓reduceIte]
            cases hq' : 280 + x - K with
            | zero => omega
            | succ r => simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
        · simp only [hle, decide_false, Bool.false_and]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ i) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
      cases h.testBit (280 * i) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      | true =>
        simp only [↓reduceIte]
        have hlt280 : 2 ^ K < 2 ^ 280 := pow2_lt_pow2 K 280 (by omega)
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt280 (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
  have hsh_lt : Nat.shiftLeft h K < 2 ^ (280 * 2 ^ g) := by
    have hsub : ∀ i, Bit (Nat.shiftLeft h K) i → i < 280 * 2 ^ g := by
      intro i hi
      have ⟨hle, hbit⟩ := bit_up.mp hi
      have ht := hh _ hbit
      have hlt : i - K < 280 * 2 ^ g := by
        apply Decidable.byContradiction; intro hge
        exact testBit_ge_false (tiles_bound g one_lt_280) (Nat.le_of_not_lt hge) ht
      have hmod : (i - K) % 280 = 0 := by
        rw [show i - K = 280 * ((i - K) / 280) + (i - K) % 280 by omega,
            tile_bit g one_lt_280 (by omega) (Nat.mod_lt _ (by decide))] at ht
        apply Decidable.byContradiction; intro hne
        cases hm : (i - K) % 280 with
        | zero => exact hne hm
        | succ r =>
          rw [hm] at ht
          have : (1 : Nat).testBit (r + 1) = false := by
            simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
          rw [Bit, this] at ht; exact Bool.noConfusion ht
      omega
    have hle_low : Nat.shiftLeft h K ≤ low (280 * 2 ^ g) := le_of_sub_bits (fun i hi => bit_low.mpr (hsub i hi))
    exact Nat.lt_of_le_of_lt hle_low (low_lt_pow2 _)
  have hsub := laneVal_sub_all (2 ^ g) (Nat.shiftLeft h K) h hsh_lt hlt_h (fun i hi => by
    rw [hsh_lane i hi, hlane_h i hi]
    cases h.testBit (280 * i) with
    | false => exact Nat.le_refl 0
    | true => exact Nat.one_le_two_pow) q hq
  change laneVal (Nat.shiftLeft h K - h) q = _
  rw [hsub, hsh_lane q hq, hlane_h q hq]
  cases h.testBit (280 * q) with
  | false => rfl
  | true => simp only [↓reduceIte]; change 2 ^ K - 1 = (1 <<< K) - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
private theorem prefixSumAux_spec (g a : Nat) (hg : g ≤ 14) (ha : ∀ i, Bit a i → Bit (tiles g 1) i) :
    ∀ k s v, k + s = g → v < 2 ^ (280 * 2 ^ g) →
      (∀ q, q < 2 ^ g → laneVal v q = deadPrefix a (q + 1) - deadPrefix a (q + 1 - 2 ^ s)) →
      let res := prefixSumAux (low (280 * 2 ^ g)) k (280 * 2 ^ s) v
      res < 2 ^ (280 * 2 ^ g) ∧ ∀ q, q < 2 ^ g → laneVal res q = deadPrefix a (q + 1)
  | 0, s, v, hks, hv, hlv => by
    have hs : s = g := by omega
    subst hs
    rw [prefixSumAux]; refine ⟨hv, fun q hq => ?_⟩
    rw [hlv q hq, show q + 1 - 2 ^ s = 0 by omega, deadPrefix, Nat.sub_zero]
  | k + 1, s, v, hks, hv, hlv => by
    rw [prefixSumAux]
    have hstep_eq : Nat.add (280 * 2 ^ s) (280 * 2 ^ s) = 280 * 2 ^ (s + 1) := by
      rw [Nat.pow_succ]; change 280 * 2 ^ s + 280 * 2 ^ s = _; omega
    rw [hstep_eq]
    let v' := Nat.land (Nat.add v (Nat.shiftLeft v (280 * 2 ^ s))) (low (280 * 2 ^ g))
    have hv'_lt : v' < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_right (low_lt_pow2 _)
    have h2s_lt : 2 ^ s + 2 ^ s < 2 ^ 280 := by
      have h1 : 2 ^ (s + 1) ≤ 2 ^ 14 := pow2_le_pow2 (s + 1) 14 (by omega)
      have h2 : 2 ^ 14 < 2 ^ 280 := pow2_lt_pow2 14 280 (by decide)
      rw [Nat.pow_succ] at h1; omega
    have hlv' : ∀ q, q < 2 ^ g → laneVal v' q = deadPrefix a (q + 1) - deadPrefix a (q + 1 - 2 ^ (s + 1)) := by
      intro q hq
      dsimp only [v']
      rw [laneVal_land_low, if_pos hq]
      change laneVal (v + Nat.shiftLeft v (280 * 2 ^ s)) q = _
      have hno_ov : ∀ i ≤ q, laneVal v i + laneVal (Nat.shiftLeft v (280 * 2 ^ s)) i < 2 ^ 280 := by
        intro i hi
        have h1 : laneVal v i ≤ 2 ^ s := by
          rw [hlv i (by omega)]
          have hd := deadPrefix_diff_le a (show i + 1 - 2 ^ s ≤ i + 1 by omega)
          omega
        rw [laneVal_shl]
        by_cases his : i < 2 ^ s
        · rw [if_pos his]; omega
        · rw [if_neg his]
          have h2 : laneVal v (i - 2 ^ s) ≤ 2 ^ s := by
            rw [hlv (i - 2 ^ s) (by omega)]
            have hd := deadPrefix_diff_le a (show i - 2 ^ s + 1 - 2 ^ s ≤ i - 2 ^ s + 1 by omega)
            omega
          omega
      rw [laneVal_add_all q v _ hno_ov, hlv q hq, laneVal_shl]
      by_cases hqs : q < 2 ^ s
      · rw [if_pos hqs, Nat.add_zero, show q + 1 - 2 ^ s = 0 by omega,
            show q + 1 - 2 ^ (s + 1) = 0 by rw [Nat.pow_succ]; omega]
      · rw [if_neg hqs, hlv (q - 2 ^ s) (by omega)]
        have heq1 : q - 2 ^ s + 1 = q + 1 - 2 ^ s := by omega
        have heq2 : q + 1 - 2 ^ s - 2 ^ s = q + 1 - 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
        rw [heq1, heq2]
        have hm1 := deadPrefix_mono a (show q + 1 - 2 ^ s ≤ q + 1 by omega)
        have hm2 := deadPrefix_mono a (show q + 1 - 2 ^ (s + 1) ≤ q + 1 - 2 ^ s by rw [Nat.pow_succ]; omega)
        omega
    exact prefixSumAux_spec g a hg ha k (s + 1) v' (by omega) hv'_lt hlv'
private def RouteInv (g a : Nat) (s : Nat × Nat) (r bl exc bbit : Nat) : Prop :=
  r < 2 ^ (280 * 2 ^ g) ∧ bl < 2 ^ (280 * 2 ^ g) ∧ exc < 2 ^ (280 * 2 ^ g) ∧
  (∀ p, p < 2 ^ g →
    (∀ q, q < 2 ^ g → Bit a (280 * q) → q - deadPrefix a q % 2 ^ bbit = p →
      laneVal r p = laneVal s.1 q ∧ laneVal bl p = laneVal s.2 q ∧ laneVal exc p = deadPrefix a q) ∧
    ((∀ q, q < 2 ^ g → Bit a (280 * q) → q - deadPrefix a q % 2 ^ bbit ≠ p) →
      laneVal r p = 0 ∧ laneVal bl p = 0 ∧ laneVal exc p = 0))
private theorem routeStage_spec {g a : Nat} {s : Nat × Nat}
    (hg : g ≤ 14) (hs1 : ∀ i, Bit s.1 i → Bit (tiles g (low 279)) i) (hs2 : ∀ i, Bit s.2 i → Bit (tiles g (low 279)) i) :
    ∀ rem bbit r bl exc, rem + bbit = g →
      RouteInv g a s r bl exc bbit →
      let res := routeStage (tiles g 1) rem bbit (280 * 2 ^ bbit) r bl exc
      ∀ q, q < 2 ^ g → Bit a (280 * q) →
        laneVal res.1 (q - deadPrefix a q) = laneVal s.1 q ∧
        laneVal res.2 (q - deadPrefix a q) = laneVal s.2 q
  | 0, bbit, r, bl, exc, hrb, hinv => by
    have hb : bbit = g := by omega
    rw [hb] at hinv ⊢
    dsimp only [routeStage]
    intro q hq haq
    have hdp_lt : deadPrefix a q < 2 ^ g := Nat.lt_of_le_of_lt (deadPrefix_le a q) hq
    have hmod : deadPrefix a q % 2 ^ g = deadPrefix a q := Nat.mod_eq_of_lt hdp_lt
    have hpos_lt : q - deadPrefix a q < 2 ^ g := by omega
    have hres := (hinv.2.2.2 (q - deadPrefix a q) hpos_lt).1 q hq haq (by rw [hmod])
    exact ⟨hres.1, hres.2.1⟩
  | rem + 1, bbit, r, bl, exc, hrb, hinv => by
    rw [routeStage]
    have hsh_eq : Nat.add (280 * 2 ^ bbit) (280 * 2 ^ bbit) = 280 * 2 ^ (bbit + 1) := by
      rw [Nat.pow_succ]; change 280 * 2 ^ bbit + 280 * 2 ^ bbit = _; omega
    rw [hsh_eq]
    let mb := Nat.land (Nat.shiftRight exc bbit) (tiles g 1)
    have hmb_sub : ∀ i, Bit mb i → Bit (tiles g 1) i := fun _ h => (bit_and.mp h).2
    have hmb_bit : ∀ p, p < 2 ^ g → mb.testBit (280 * p) = (laneVal exc p).testBit bbit := by
      intro p hp
      dsimp only [mb]
      change ((exc >>> bbit) &&& tiles g 1).testBit (280 * p) = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      have ht1 : (tiles g 1).testBit (280 * p) = true := by
        have := (tile_bit g one_lt_280 hp (by decide : 0 < 280)).mpr rfl
        exact Nat.add_zero (280 * p) ▸ this
      rw [ht1, Bool.and_true, show bbit + 280 * p = 280 * p + bbit by omega, ← laneVal_testBit exc p bbit (by omega)]
    have hmod_step : ∀ n, n % 2 ^ (bbit + 1) = n % 2 ^ bbit + (if n.testBit bbit then 2 ^ bbit else 0) := by
      intro n
      have h1 : n % 2 ^ (bbit + 1) = n % 2 ^ bbit + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := by
        have hpos : 0 < 2 ^ bbit := Nat.two_pow_pos bbit
        have hm1 : n % 2 ^ bbit < 2 ^ bbit := Nat.mod_lt n hpos
        have hm2 : (n / 2 ^ bbit) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hlt : n % 2 ^ bbit + 2 ^ bbit * ((n / 2 ^ bbit) % 2) < 2 ^ (bbit + 1) := by
          rw [Nat.pow_succ]
          cases hq : (n / 2 ^ bbit) % 2 with
          | zero => rw [Nat.mul_zero]; omega
          | succ r =>
            have hr0 : r = 0 := by omega
            rw [hr0, Nat.mul_one]; omega
        have hde : n = (n % 2 ^ bbit + 2 ^ bbit * ((n / 2 ^ bbit) % 2)) + ((n / 2 ^ bbit) / 2) * 2 ^ (bbit + 1) := by
          have hd1 : 2 ^ bbit * (n / 2 ^ bbit) + n % 2 ^ bbit = n := Nat.div_add_mod n (2 ^ bbit)
          have hd2 : 2 * ((n / 2 ^ bbit) / 2) + (n / 2 ^ bbit) % 2 = n / 2 ^ bbit := Nat.div_add_mod (n / 2 ^ bbit) 2
          have hmul : 2 ^ bbit * (n / 2 ^ bbit) = ((n / 2 ^ bbit) / 2) * 2 ^ (bbit + 1) + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := by
            calc 2 ^ bbit * (n / 2 ^ bbit)
                = 2 ^ bbit * (2 * ((n / 2 ^ bbit) / 2) + (n / 2 ^ bbit) % 2) := congrArg (2 ^ bbit * ·) hd2.symm
              _ = 2 ^ bbit * (2 * ((n / 2 ^ bbit) / 2)) + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := Nat.mul_add _ _ _
              _ = ((n / 2 ^ bbit) / 2) * 2 ^ (bbit + 1) + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := by
                rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 ^ bbit * 2)]
          omega
        exact (congrArg (· % 2 ^ (bbit + 1)) hde).trans (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt])
      rw [h1, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      cases h : (n / 2 ^ bbit) % 2 with
      | zero => simp only [Nat.mul_zero, Nat.add_zero]; rfl
      | succ k =>
        have hlt2 : (n / 2 ^ bbit) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.mul_one]; rfl
    cases hmb0 : Nat.beq mb 0 with
    | true =>
      have hzero : mb = 0 := Nat.beq_eq.mp hmb0
      have hinv' : RouteInv g a s r bl exc (bbit + 1) := by
        refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun p hp => ?_⟩
        have hno_bit : ∀ q, q < 2 ^ g → Bit a (280 * q) → (deadPrefix a q).testBit bbit = false := by
          intro q hq haq
          let p0 := q - deadPrefix a q % 2 ^ bbit
          have hp0 : p0 < 2 ^ g := by omega
          have he := (hinv.2.2.2 p0 hp0).1 q hq haq rfl
          have hmbp := hmb_bit p0 hp0
          rw [hzero, Nat.zero_testBit, he.2.2] at hmbp; exact hmbp.symm
        constructor
        · intro q hq haq hpos
          rw [hmod_step, hno_bit q hq haq] at hpos; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos
          exact (hinv.2.2.2 p hp).1 q hq haq hpos
        · intro hnone
          exact (hinv.2.2.2 p hp).2 (fun q hq haq hpos => hnone q hq haq (by
            rw [hmod_step, hno_bit q hq haq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hpos))
      exact routeStage_spec hg hs1 hs2 rem (bbit + 1) r bl exc (by omega) hinv'
    | false =>
      dsimp only
      let M := Nat.sub (Nat.shiftLeft mb 279) mb
      let Me := Nat.sub (Nat.shiftLeft mb 16) mb
      let rMove := Nat.land r M
      let rStay := Nat.xor r rMove
      let r' := Nat.lor rStay (Nat.shiftRight rMove (280 * 2 ^ bbit))
      let bMove := Nat.land bl M
      let bStay := Nat.xor bl bMove
      let bl' := Nat.lor bStay (Nat.shiftRight bMove (280 * 2 ^ bbit))
      let eMove := Nat.land exc Me
      let eStay := Nat.xor exc eMove
      let exc' := Nat.lor eStay (Nat.shiftRight eMove (280 * 2 ^ bbit))
      have hs1_lane : ∀ q, q < 2 ^ g → Nat.land (laneVal s.1 q) (low 279) = laneVal s.1 q := by
        intro q hq; apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.1 q &&& low 279).testBit x = _
        rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.1 q).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.1 q x hx280]
              cases hb : s.1.testBit (280 * q + x) with
              | false => rfl
              | true =>
                have ht := hs1 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hq hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.1 q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have hs2_lane : ∀ q, q < 2 ^ g → Nat.land (laneVal s.2 q) (low 279) = laneVal s.2 q := by
        intro q hq; apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.2 q &&& low 279).testBit x = _
        rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.2 q).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.2 q x hx280]
              cases hb : s.2.testBit (280 * q + x) with
              | false => rfl
              | true =>
                have ht := hs2 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hq hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.2 q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have he_lane : ∀ q, q < 2 ^ g → Nat.land (deadPrefix a q) (low 16) = deadPrefix a q := by
        intro q hq
        have hlt16 : deadPrefix a q < 2 ^ 16 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (deadPrefix_le a q) hq) (pow2_le_pow2 g 16 (by omega))
        change (deadPrefix a q &&& ((1 <<< 16) - 1)) = _
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt16]
      have hmask_lane : ∀ (v K p : Nat), p < 2 ^ g → (Nat.land (laneVal v p) (low K) = laneVal v p) → K ≤ 279 →
          let mv := Nat.land v (Nat.sub (Nat.shiftLeft mb K) mb)
          laneVal mv p = (if (laneVal exc p).testBit bbit then laneVal v p else 0) ∧
          laneVal (Nat.xor v mv) p = (if (laneVal exc p).testBit bbit then 0 else laneVal v p) := by
        intro v K p hp hvk hK
        dsimp only
        rw [laneVal_land, laneVal_xor, laneVal_land, laneVal_broadcast hmb_sub hK hp, hmb_bit p hp]
        cases (laneVal exc p).testBit bbit with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : Nat.land (laneVal v p) 0 = 0 := Nat.and_zero _
          exact ⟨h0, by rw [h0]; exact Nat.xor_zero _⟩
        | true =>
          simp only [↓reduceIte]
          exact ⟨hvk, by rw [hvk]; exact Nat.xor_self _⟩
      have hlt_step : ∀ v mv, v < 2 ^ (280 * 2 ^ g) → mv = Nat.land v (Nat.sub (Nat.shiftLeft mb 279) mb) ∨ mv = Nat.land v (Nat.sub (Nat.shiftLeft mb 16) mb) →
          Nat.lor (Nat.xor v mv) (Nat.shiftRight mv (280 * 2 ^ bbit)) < 2 ^ (280 * 2 ^ g) := by
        intro v mv hv hmv
        have hmv_lt : mv < 2 ^ (280 * 2 ^ g) := by
          rcases hmv with rfl | rfl <;> exact Nat.lt_of_le_of_lt Nat.and_le_left hv
        change ((v ^^^ mv) ||| (mv >>> (280 * 2 ^ bbit))) < _
        apply Nat.or_lt_two_pow
        · exact Nat.xor_lt_two_pow hv hmv_lt
        · rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hmv_lt
      have hr_lt' := hlt_step r rMove hinv.1 (Or.inl rfl)
      have hb_lt' := hlt_step bl bMove hinv.2.1 (Or.inl rfl)
      have he_lt' := hlt_step exc eMove hinv.2.2.1 (Or.inr rfl)
      have hv_ok : ∀ p, p < 2 ^ g →
          Nat.land (laneVal r p) (low 279) = laneVal r p ∧
          Nat.land (laneVal bl p) (low 279) = laneVal bl p ∧
          Nat.land (laneVal exc p) (low 16) = laneVal exc p := by
        intro p hp
        by_cases hex : ∃ q, q < 2 ^ g ∧ Bit a (280 * q) ∧ q - deadPrefix a q % 2 ^ bbit = p
        · rcases hex with ⟨q, hq, haq, hpos⟩
          have ⟨h1, h2, h3⟩ := (hinv.2.2.2 p hp).1 q hq haq hpos
          rw [h1, h2, h3]; exact ⟨hs1_lane q hq, hs2_lane q hq, he_lane q hq⟩
        · have ⟨h1, h2, h3⟩ := (hinv.2.2.2 p hp).2 (fun q hq haq hpos => hex ⟨q, hq, haq, hpos⟩)
          rw [h1, h2, h3]; exact ⟨Nat.zero_and _, Nat.zero_and _, Nat.zero_and _⟩
      have hinv' : RouteInv g a s r' bl' exc' (bbit + 1) := by
        refine ⟨hr_lt', hb_lt', he_lt', fun p hp => ?_⟩
        have hmr := hmask_lane r 279 p hp (hv_ok p hp).1 (Nat.le_refl 279)
        have hmb' := hmask_lane bl 279 p hp (hv_ok p hp).2.1 (Nat.le_refl 279)
        have hme := hmask_lane exc 16 p hp (hv_ok p hp).2.2 (by decide)
        have hmove_hi : ∀ v K, (∀ p', p' < 2 ^ g → Nat.land (laneVal v p') (low K) = laneVal v p') → K ≤ 279 →
            v < 2 ^ (280 * 2 ^ g) →
            laneVal (Nat.shiftRight (Nat.land v (Nat.sub (Nat.shiftLeft mb K) mb)) (280 * 2 ^ bbit)) p =
            if hp2 : p + 2 ^ bbit < 2 ^ g then
              (if (laneVal exc (p + 2 ^ bbit)).testBit bbit then laneVal v (p + 2 ^ bbit) else 0)
            else 0 := by
          intro v K hvk hK hvlt
          rw [laneVal_shr]
          by_cases hp2 : p + 2 ^ bbit < 2 ^ g
          · rw [dif_pos hp2]; exact (hmask_lane v K (p + 2 ^ bbit) hp2 (hvk _ hp2) hK).1
          · rw [dif_neg hp2]
            exact laneVal_eq_of_ge (Nat.lt_of_le_of_lt Nat.and_le_left hvlt) (Nat.le_of_not_lt hp2)
        have hmr_hi := hmove_hi r 279 (fun p' hp' => (hv_ok p' hp').1) (Nat.le_refl 279) hinv.1
        have hmb_hi := hmove_hi bl 279 (fun p' hp' => (hv_ok p' hp').2.1) (Nat.le_refl 279) hinv.2.1
        have hme_hi := hmove_hi exc 16 (fun p' hp' => (hv_ok p' hp').2.2) (by decide) hinv.2.2.1
        have hstay_zero_of_move : ∀ q, q < 2 ^ g → Bit a (280 * q) →
            q - deadPrefix a q % 2 ^ (bbit + 1) = p → (deadPrefix a q).testBit bbit = true →
            laneVal rStay p = 0 ∧ laneVal bStay p = 0 ∧ laneVal eStay p = 0 := by
          intro q hq haq hpos htb
          by_cases hex : ∃ q1, q1 < 2 ^ g ∧ Bit a (280 * q1) ∧ q1 - deadPrefix a q1 % 2 ^ bbit = p
          · rcases hex with ⟨q1, hq1, haq1, hpos1⟩
            have h1 := (hinv.2.2.2 p hp).1 q1 hq1 haq1 hpos1
            cases htb1 : (deadPrefix a q1).testBit bbit with
            | true =>
              rw [hmr.2, hmb'.2, hme.2, h1.2.2, htb1]; simp only [↓reduceIte, and_self]
            | false =>
              exfalso
              have hpos1' : q1 - deadPrefix a q1 % 2 ^ (bbit + 1) = p := by
                rw [hmod_step, htb1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hpos1
              by_cases hlt : q1 < q
              · have := pos_strict_mono (bbit := bbit + 1) hlt haq1; omega
              · by_cases hgt : q < q1
                · have := pos_strict_mono (bbit := bbit + 1) hgt haq; omega
                · have heq : q1 = q := by omega
                  rw [heq, htb] at htb1; exact Bool.noConfusion htb1
          · have h0 := (hinv.2.2.2 p hp).2 (fun q1 hq1 haq1 hpos1 => hex ⟨q1, hq1, haq1, hpos1⟩)
            rw [hmr.2, hmb'.2, hme.2, h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
        have hmove_zero_of_stay : ∀ q, q < 2 ^ g → Bit a (280 * q) →
            q - deadPrefix a q % 2 ^ (bbit + 1) = p → (deadPrefix a q).testBit bbit = false →
            laneVal (Nat.shiftRight rMove (280 * 2 ^ bbit)) p = 0 ∧
            laneVal (Nat.shiftRight bMove (280 * 2 ^ bbit)) p = 0 ∧
            laneVal (Nat.shiftRight eMove (280 * 2 ^ bbit)) p = 0 := by
          intro q hq haq hpos htb
          rw [hmr_hi, hmb_hi, hme_hi]
          by_cases hp2 : p + 2 ^ bbit < 2 ^ g
          · rw [dif_pos hp2, dif_pos hp2, dif_pos hp2]
            by_cases hex : ∃ q2, q2 < 2 ^ g ∧ Bit a (280 * q2) ∧ q2 - deadPrefix a q2 % 2 ^ bbit = p + 2 ^ bbit
            · rcases hex with ⟨q2, hq2, haq2, hpos2⟩
              have h2 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).1 q2 hq2 haq2 hpos2
              cases htb2 : (deadPrefix a q2).testBit bbit with
              | false => rw [h2.2.2, htb2]; simp only [Bool.false_eq_true, ↓reduceIte, and_self]
              | true =>
                exfalso
                have hpos2' : q2 - deadPrefix a q2 % 2 ^ (bbit + 1) = p := by
                  rw [hmod_step, htb2]; simp only [↓reduceIte]; omega
                by_cases hlt : q2 < q
                · have := pos_strict_mono (bbit := bbit + 1) hlt haq2; omega
                · by_cases hgt : q < q2
                  · have := pos_strict_mono (bbit := bbit + 1) hgt haq; omega
                  · have heq : q2 = q := by omega
                    rw [heq, htb] at htb2; exact Bool.noConfusion htb2
            · have h0 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).2 (fun q2 hq2 haq2 hpos2 => hex ⟨q2, hq2, haq2, hpos2⟩)
              rw [h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
          · rw [dif_neg hp2, dif_neg hp2, dif_neg hp2]; exact ⟨rfl, rfl, rfl⟩
        constructor
        · intro q hq haq hpos
          dsimp only [r', bl', exc']
          rw [laneVal_lor, laneVal_lor, laneVal_lor]
          cases htb : (deadPrefix a q).testBit bbit with
          | false =>
            have hpos0 : q - deadPrefix a q % 2 ^ bbit = p := by
              rw [hmod_step, htb] at hpos; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos; exact hpos
            have h1 := (hinv.2.2.2 p hp).1 q hq haq hpos0
            have ⟨hz1, hz2, hz3⟩ := hmove_zero_of_stay q hq haq hpos htb
            rw [hmr.2, hmb'.2, hme.2, h1.1, h1.2.1, h1.2.2, htb, hz1, hz2, hz3]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.or_zero _, Nat.or_zero _, Nat.or_zero _⟩
          | true =>
            have hge2b : 2 ^ bbit ≤ deadPrefix a q % 2 ^ (bbit + 1) := by
              rw [hmod_step, htb]; simp only [↓reduceIte]; omega
            have hdp_le : deadPrefix a q % 2 ^ (bbit + 1) ≤ q :=
              Nat.le_trans (Nat.mod_le _ _) (deadPrefix_le a q)
            have hpos0 : q - deadPrefix a q % 2 ^ bbit = p + 2 ^ bbit := by
              rw [hmod_step, htb] at hpos hdp_le; simp only [↓reduceIte] at hpos hdp_le; omega
            have hp2 : p + 2 ^ bbit < 2 ^ g := hpos0 ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
            have h2 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).1 q hq haq hpos0
            have ⟨hz1, hz2, hz3⟩ := hstay_zero_of_move q hq haq hpos htb
            rw [hz1, hz2, hz3, hmr_hi, hmb_hi, hme_hi, dif_pos hp2, dif_pos hp2, dif_pos hp2, h2.1, h2.2.1, h2.2.2, htb]
            simp only [↓reduceIte]; exact ⟨Nat.zero_or _, Nat.zero_or _, Nat.zero_or _⟩
        · intro hnone
          dsimp only [r', bl', exc']
          rw [laneVal_lor, laneVal_lor, laneVal_lor]
          have hst0 : laneVal rStay p = 0 ∧ laneVal bStay p = 0 ∧ laneVal eStay p = 0 := by
            by_cases hex : ∃ q, q < 2 ^ g ∧ Bit a (280 * q) ∧ q - deadPrefix a q % 2 ^ bbit = p
            · rcases hex with ⟨q, hq, haq, hpos0⟩
              have h1 := (hinv.2.2.2 p hp).1 q hq haq hpos0
              cases htb : (deadPrefix a q).testBit bbit with
              | true => rw [hmr.2, hmb'.2, hme.2, h1.2.2, htb]; simp only [↓reduceIte, and_self]
              | false =>
                exfalso; exact hnone q hq haq (by rw [hmod_step, htb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hpos0)
            · have h0 := (hinv.2.2.2 p hp).2 (fun q hq haq hpos0 => hex ⟨q, hq, haq, hpos0⟩)
              rw [hmr.2, hmb'.2, hme.2, h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
          have hmv0 : laneVal (Nat.shiftRight rMove (280 * 2 ^ bbit)) p = 0 ∧
              laneVal (Nat.shiftRight bMove (280 * 2 ^ bbit)) p = 0 ∧
              laneVal (Nat.shiftRight eMove (280 * 2 ^ bbit)) p = 0 := by
            rw [hmr_hi, hmb_hi, hme_hi]
            by_cases hp2 : p + 2 ^ bbit < 2 ^ g
            · rw [dif_pos hp2, dif_pos hp2, dif_pos hp2]
              by_cases hex : ∃ q, q < 2 ^ g ∧ Bit a (280 * q) ∧ q - deadPrefix a q % 2 ^ bbit = p + 2 ^ bbit
              · rcases hex with ⟨q, hq, haq, hpos0⟩
                have h2 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).1 q hq haq hpos0
                cases htb : (deadPrefix a q).testBit bbit with
                | false => rw [h2.2.2, htb]; simp only [Bool.false_eq_true, ↓reduceIte, and_self]
                | true =>
                  exfalso; exact hnone q hq haq (by rw [hmod_step, htb]; simp only [↓reduceIte]; omega)
              · have h0 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).2 (fun q hq haq hpos0 => hex ⟨q, hq, haq, hpos0⟩)
                rw [h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
            · rw [dif_neg hp2, dif_neg hp2, dif_neg hp2]; exact ⟨rfl, rfl, rfl⟩
          rw [hst0.1, hst0.2.1, hst0.2.2, hmv0.1, hmv0.2.1, hmv0.2.2]
          exact ⟨Nat.or_zero _, Nat.or_zero _, Nat.or_zero _⟩
      exact routeStage_spec hg hs1 hs2 rem (bbit + 1) r' bl' exc' (by omega) hinv'
private theorem compactSWAR_cover {g a j : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hg : g ≤ 14) (hj : j < 2 ^ g) (ha_sub : ∀ i, Bit a i → Bit (tiles g 1) i)
    (ha : Bit a (280 * j)) (hs : StateOk g j c s) :
    let z := compactSWAR g (tiles g 1) a s
    z.count ≤ 2 ^ g ∧
    ∃ k, k < z.count ∧ Fact 279 c true k z.red ∧ Fact 279 c false k z.blue := by
  dsimp only [compactSWAR]
  rw [nonzero_mask ha]
  dsimp only
  cases hat1 : Nat.beq a (tiles g 1) with
  | true =>
    refine ⟨Nat.le_of_eq ((shl_eq 1 g).trans (Nat.one_mul (2 ^ g))), j, by rw [shl_eq, Nat.one_mul]; exact hj, hs.1, hs.2.1⟩
  | false =>
    dsimp only
    let t1 := tiles g 1
    let dead := Nat.xor t1 a
    have ha_lt : a < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt (le_of_sub_bits ha_sub) (tiles_bound g one_lt_280)
    have ht1_lt : t1 < 2 ^ (280 * 2 ^ g) := tiles_bound g one_lt_280
    have hdead_lt : dead < 2 ^ (280 * 2 ^ g) := Nat.xor_lt_two_pow ht1_lt ha_lt
    have hdead_lane : ∀ q, q < 2 ^ g → laneVal dead q = if a.testBit (280 * q) then 0 else 1 := by
      intro q hq
      apply Nat.eq_of_testBit_eq; intro x
      by_cases hx : x < 280
      · rw [laneVal_testBit dead q x hx]
        dsimp only [dead]
        change (t1 ^^^ a).testBit (280 * q + x) = _
        rw [Nat.testBit_xor]
        cases x with
        | zero =>
          rw [Nat.add_zero]
          have ht1b : t1.testBit (280 * q) = true := by
            have := (tile_bit g one_lt_280 hq (by decide : 0 < 280)).mpr rfl
            exact Nat.add_zero (280 * q) ▸ this
          rw [ht1b]; cases a.testBit (280 * q) <;> rfl
        | succ x' =>
          have ht1f : t1.testBit (280 * q + (x' + 1)) = false := by
            cases hb : t1.testBit (280 * q + (x' + 1)) with
            | false => rfl
            | true =>
              have := (tile_bit g one_lt_280 hq (by omega)).mp hb
              have h1f : (1 : Nat).testBit (x' + 1) = false := by
                simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
              rw [Bit, h1f] at this; exact Bool.noConfusion this
          have haf : a.testBit (280 * q + (x' + 1)) = false := by
            cases hb : a.testBit (280 * q + (x' + 1)) with
            | false => rfl
            | true => have := ha_sub _ hb; rw [Bit, ht1f] at this; exact Bool.noConfusion this
          rw [ht1f, haf]; cases a.testBit (280 * q) with
          | true => simp only [↓reduceIte, Nat.zero_testBit]; rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]; rfl
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt dead q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
        cases a.testBit (280 * q) with
        | true => simp only [↓reduceIte, Nat.zero_testBit]
        | false => exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
    have hlow_eq : lowTab g = low (280 * 2 ^ g) := lowTab_eq g
    rw [hlow_eq]
    have hinc := prefixSumAux_spec g a hg ha_sub g 0 dead (by omega) hdead_lt (fun q hq => by
      rw [Nat.pow_zero, show q + 1 - 1 = q by omega, deadPrefix, Nat.add_sub_cancel_left, hdead_lane q hq])
    rw [Nat.pow_zero, Nat.mul_one] at hinc
    let inc := prefixSumAux (low (280 * 2 ^ g)) g 280 dead
    have htot : Nat.shiftRight inc (Nat.mul 280 (Nat.sub (Nat.shiftLeft 1 g) 1)) = deadPrefix a (2 ^ g) := by
      have hpos : 0 < 2 ^ g := Nat.two_pow_pos g
      have hlast : Nat.mul 280 (Nat.sub (Nat.shiftLeft 1 g) 1) = 280 * (2 ^ g - 1) := by
        change 280 * ((1 <<< g) - 1) = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [hlast]
      have hsh_lt : Nat.shiftRight inc (280 * (2 ^ g - 1)) < 2 ^ 280 := by
        have h1 : inc < 2 ^ (280 * (2 ^ g - 1) + 280) := by
          rw [show 280 * (2 ^ g - 1) + 280 = 280 * 2 ^ g by omega]; exact hinc.1
        exact shr_lt_pow2_mul (280 * (2 ^ g - 1)) 280 h1
      have hl : laneVal inc (2 ^ g - 1) = Nat.shiftRight inc (280 * (2 ^ g - 1)) := by
        unfold laneVal; rw [and_low_eq_mod, Nat.mod_eq_of_lt hsh_lt]
      rw [← hl, hinc.2 (2 ^ g - 1) (by omega), show 2 ^ g - 1 + 1 = 2 ^ g by omega]
    rw [htot]
    have hcnt_le : Nat.sub (Nat.shiftLeft 1 g) (deadPrefix a (2 ^ g)) ≤ 2 ^ g := by
      change (1 <<< g) - deadPrefix a (2 ^ g) ≤ 2 ^ g
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_le _ _
    refine ⟨hcnt_le, ?_⟩
    let actM := Nat.sub (Nat.shiftLeft a 279) a
    let actE := Nat.sub (Nat.shiftLeft a 16) a
    let exc0 := Nat.land (Nat.sub inc dead) actE
    let r0 := Nat.land s.1 actM
    let b0 := Nat.land s.2 actM
    have hsub_lane : ∀ q, q < 2 ^ g → laneVal (Nat.sub inc dead) q = deadPrefix a q := by
      intro q hq
      have hle : ∀ i, i < 2 ^ g → laneVal dead i ≤ laneVal inc i := by
        intro i hi; rw [hdead_lane i hi, hinc.2 i hi, deadPrefix]; omega
      change laneVal (inc - dead) q = _
      rw [laneVal_sub_all (2 ^ g) inc dead hinc.1 hdead_lt hle q hq, hinc.2 q hq, hdead_lane q hq, deadPrefix]
      omega
    have hinv0 : RouteInv g a s r0 b0 exc0 0 := by
      have hr0_lt : r0 < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_left (stateOk_lt_fst hs)
      have hb0_lt : b0 < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_left (stateOk_lt_snd hs)
      have he0_lt : exc0 < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hinc.1)
      refine ⟨hr0_lt, hb0_lt, he0_lt, fun p hp => ?_⟩
      have hactM_p := laneVal_broadcast ha_sub (Nat.le_refl 279) hp
      have hactE_p := laneVal_broadcast ha_sub (by decide : 16 ≤ 279) hp
      have hs1_p : Nat.land (laneVal s.1 p) (low 279) = laneVal s.1 p := by
        apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.1 p &&& low 279).testBit x = _; rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.1 p).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.1 p x hx280]
              cases hb : s.1.testBit (280 * p + x) with
              | false => rfl
              | true =>
                have ht := hs.2.2.1 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hp hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.1 p) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have hs2_p : Nat.land (laneVal s.2 p) (low 279) = laneVal s.2 p := by
        apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.2 p &&& low 279).testBit x = _; rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.2 p).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.2 p x hx280]
              cases hb : s.2.testBit (280 * p + x) with
              | false => rfl
              | true =>
                have ht := hs.2.2.2 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hp hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.2 p) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have he_p : Nat.land (deadPrefix a p) (low 16) = deadPrefix a p := by
        have hlt16 : deadPrefix a p < 2 ^ 16 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (deadPrefix_le a p) hp) (pow2_le_pow2 g 16 (by omega))
        change (deadPrefix a p &&& ((1 <<< 16) - 1)) = _
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt16]
      constructor
      · intro q hq haq hpos
        rw [Nat.pow_zero, Nat.mod_one, Nat.sub_zero] at hpos; subst hpos
        dsimp only [r0, b0, exc0]
        rw [laneVal_land, laneVal_land, laneVal_land, hactM_p, hactE_p, hsub_lane q hq, show a.testBit (280 * q) = true from haq]
        simp only [↓reduceIte]; exact ⟨hs1_p, hs2_p, he_p⟩
      · intro hnone
        have haf : a.testBit (280 * p) = false := by
          cases hb : a.testBit (280 * p) with
          | false => rfl
          | true => exact absurd (by rw [Nat.pow_zero, Nat.mod_one, Nat.sub_zero]) (hnone p hp hb)
        dsimp only [r0, b0, exc0]
        rw [laneVal_land, laneVal_land, laneVal_land, hactM_p, hactE_p, haf]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.and_zero _, Nat.and_zero _, Nat.and_zero _⟩
    have hrt := routeStage_spec hg hs.2.2.1 hs.2.2.2 g 0 r0 b0 exc0 (by omega) hinv0
    rw [Nat.pow_zero, Nat.mul_one] at hrt
    have ⟨hrj, hbj⟩ := hrt j hj ha
    have hk_lt : j - deadPrefix a j < Nat.sub (Nat.shiftLeft 1 g) (deadPrefix a (2 ^ g)) := by
      change j - deadPrefix a j < (1 <<< g) - deadPrefix a (2 ^ g)
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hlt := deadPrefix_diff_lt hj ha
      have hmono := deadPrefix_mono a (show j ≤ 2 ^ g by omega)
      have hle := deadPrefix_le a j
      omega
    refine ⟨j - deadPrefix a j, hk_lt, ?_, ?_⟩
    · intro x hx h
      have h1 : (laneVal (routeStage t1 g 0 280 r0 b0 exc0).1 (j - deadPrefix a j)).testBit x = true := by
        rw [laneVal_testBit _ _ x (by omega)]; exact h
      rw [hrj, laneVal_testBit s.1 j x (by omega)] at h1
      exact hs.1 x hx h1
    · intro x hx h
      have h1 : (laneVal (routeStage t1 g 0 280 r0 b0 exc0).2 (j - deadPrefix a j)).testBit x = true := by
        rw [laneVal_testBit _ _ x (by omega)]; exact h
      rw [hbj, laneVal_testBit s.2 j x (by omega)] at h1
      exact hs.2.1 x hx h1
private def widthAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if Nat.ble n 1 then 0 else Nat.add 1 (widthAux fuel (Nat.div (Nat.add n 1) 2))
private def width (n : Nat) : Nat := widthAux 24 n
private theorem widthAux_ge : ∀ fuel n, n ≤ 2 ^ fuel → n ≤ 2 ^ widthAux fuel n
  | 0, n, h => by rw [widthAux]; exact h
  | fuel + 1, n, h => by
    rw [widthAux]
    by_cases h1 : n ≤ 1
    · have hb : Nat.ble n 1 = true := Nat.ble_eq.mpr h1
      rw [if_pos hb]; exact h1
    · have hb : Nat.ble n 1 = false := by
        cases hq : Nat.ble n 1 with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hq) h1
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; change n ≤ 2 ^ (1 + widthAux fuel ((n + 1) / 2)); rw [Nat.pow_add, Nat.pow_one]
      have hhalf : (n + 1) / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at h; omega
      have ih := widthAux_ge fuel ((n + 1) / 2) hhalf
      omega
private theorem width_ge {n : Nat} (hn : n ≤ 2 ^ 24) : n ≤ 2 ^ width n := widthAux_ge 24 n hn
private theorem width_le {n m : Nat} (h : n ≤ 2 ^ m) : width n ≤ m := by
  have hwle : ∀ f n m, n ≤ 2 ^ m → widthAux f n ≤ m := by
    intro f; induction f with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ f ihf =>
      intro n m hnm; rw [widthAux]
      by_cases h1 : n ≤ 1
      · rw [if_pos (Nat.ble_eq.mpr h1)]; exact Nat.zero_le _
      · have hb : Nat.ble n 1 = false := by
          cases hq : Nat.ble n 1 with | false => rfl | true => exact absurd (Nat.ble_eq.mp hq) h1
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases m with
        | zero => rw [Nat.pow_zero] at hnm; omega
        | succ m' =>
          have ih1 := ihf ((n + 1) / 2) m' (by rw [Nat.pow_succ] at hnm; omega)
          change 1 + widthAux f ((n + 1) / 2) ≤ m' + 1; omega
  exact hwle 24 n m h
private def trailSplit : List (Bool × Nat) → Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, a, _ => Nat.beq a 0
  | (usep3, fuelNext) :: tail, g, t1, a, s =>
    if !(Nat.ble g 13) then false else
    let M := Nat.sub (Nat.shiftLeft t1 279) t1
    let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
    let mask := if usep3 then pickMaskP23 t1 M s else pickMaskP2 t1 M s
    let tL := advLoop t1 M md1 fuelNext (Nat.lor s.1 mask, s.2)
    let aL := unres280 t1 a tL
    let tR := adv15315 t1 M fuelNext (s.1, Nat.lor s.2 mask)
    let aR := unres280 t1 a tR
    match Nat.beq aL 0 with
    | true =>
      match Nat.beq aR 0 with
      | true => true
      | false =>
        match tail with
        | [] => false
        | _ =>
          let zR := compactSWAR g t1 aR tR
          let g' := width zR.count
          let t1' := t1Tab g'
          let M' := Nat.sub (Nat.shiftLeft t1' 279) t1'
          trailSplit tail g' t1' (active280 t1' zR.count) (Nat.land zR.red M', Nat.land zR.blue M')
    | false =>
      match Nat.beq aR 0 with
      | true =>
        match tail with
        | [] => false
        | _ =>
          let zL := compactSWAR g t1 aL tL
          let g' := width zL.count
          let t1' := t1Tab g'
          let M' := Nat.sub (Nat.shiftLeft t1' 279) t1'
          trailSplit tail g' t1' (active280 t1' zL.count) (Nat.land zL.red M', Nat.land zL.blue M')
      | false =>
        match tail with
        | [] => false
        | _ =>
          let zL := compactSWAR g t1 aL tL
          let zR := compactSWAR g t1 aR tR
          let tot := Nat.add zL.count zR.count
          let off := Nat.mul 280 zL.count
          let rM := Nat.lor (Nat.land zL.red (low off)) (Nat.shiftLeft zR.red off)
          let bM := Nat.lor (Nat.land zL.blue (low off)) (Nat.shiftLeft zR.blue off)
          let g' := width tot
          let t1' := t1Tab g'
          let M' := Nat.sub (Nat.shiftLeft t1' 279) t1'
          trailSplit tail g' t1' (active280 t1' tot) (Nat.land rM M', Nat.land bM M')
private theorem trailSplit_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List (Bool × Nat)) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g →
      (∀ i, Bit a i → Bit (tiles g 1) i) → Bit a (280 * j) → StateOk g j c s →
      trailSplit rounds g (tiles g 1) a s = true → False
  | [], g, a, _, j, _, _, ha, _, h => by
    rw [trailSplit, nonzero_mask ha] at h; exact Bool.noConfusion h
  | (usep3, fuelNext) :: tail, g, a, s, j, hj, ha_sub, ha, hs, h => by
    unfold trailSplit at h
    cases hg13 : Nat.ble g 13 with
    | false => rw [hg13] at h; exact Bool.noConfusion h
    | true =>
    have hg14 : g ≤ 14 := by have := Nat.ble_eq.mp hg13; omega
    rw [hg13] at h; dsimp only at h
    have hM : Nat.sub (Nat.shiftLeft (tiles g 1) 279) (tiles g 1) = tiles g (low 279) := tiles_sub_eq g 279 (Nat.le_refl 279)
    rw [hM] at h
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
    let mask := if usep3 then pickMaskP23 t1 M s else pickMaskP2 t1 M s
    have ⟨hmsub, hmuniq⟩ := pickMask_props usep3 g s
    let tL := advLoop t1 M md1 fuelNext (Nat.lor s.1 mask, s.2)
    let aL := unres280 t1 a tL
    let tR := adv15315 t1 M fuelNext (s.1, Nat.lor s.2 mask)
    let aR := unres280 t1 a tR
    by_cases hred : ∀ y, y < 279 → AtBit j mask y → c y = true
    · -- Witness goes to L!
      have hsL0 : StateOk g j c (Nat.lor s.1 mask, s.2) :=
        ⟨fun x hx hi => (bit_or.mp hi).elim (hs.1 x hx) (hred x hx), hs.2.1,
         fun i hi => (bit_or.mp hi).elim (hs.2.2.1 i) (hmsub i), hs.2.2.2⟩
      have htL : StateOk g j c tL := advLoop_sound hn hj fuelNext _ hsL0
      have haL : Bit aL (280 * j) := unres280_bit hj htL ha
      rw [nonzero_mask haL] at h; dsimp only at h
      cases hR0 : Nat.beq aR 0 with
      | true =>
        rw [hR0] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          have ⟨hcnt, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haL htL
          let zL := compactSWAR g t1 aL tL
          let g' := width zL.count
          have hg'_le : g' ≤ g := width_le hcnt
          have hk' : k < 2 ^ g' := Nat.lt_of_lt_of_le hk (width_ge (Nat.le_trans hcnt (pow2_le_pow2 g 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) zL.count) _ k
            hk' active280_sub (active280_bit hk' hk) (clip_sound hfr hfb) h
      | false =>
        rw [hR0] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          let zL := compactSWAR g t1 aL tL
          let zR := compactSWAR g t1 aR tR
          have ⟨hcntL, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haL htL
          change zL.count ≤ 2 ^ g at hcntL; change k < zL.count at hk
          have hcntR : zR.count ≤ 2 ^ g := by
            dsimp only [zR, compactSWAR]
            split
            · exact Nat.zero_le _
            · split
              · exact Nat.le_of_eq ((shl_eq 1 g).trans (Nat.one_mul (2 ^ g)))
              · change (1 <<< g) - _ ≤ 2 ^ g; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_le _ _
          let tot := Nat.add zL.count zR.count
          have htot_le : tot ≤ 2 ^ (g + 1) := by change zL.count + zR.count ≤ _; rw [Nat.pow_succ]; omega
          let g' := width tot
          have hg'_le : g' ≤ g + 1 := width_le htot_le
          have hk_tot : k < tot := by change k < zL.count + zR.count; omega
          have hk' : k < 2 ^ g' := Nat.lt_of_lt_of_le hk_tot (width_ge (Nat.le_trans htot_le (pow2_le_pow2 (g + 1) 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          have hfr' : Fact 279 c true k (Nat.lor (Nat.land zL.red (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.red (Nat.mul 280 zL.count))) :=
            fun x hx hb => hfr x hx ((join_lo (by change 280 * k + x < 280 * zL.count; omega)).mp hb)
          have hfb' : Fact 279 c false k (Nat.lor (Nat.land zL.blue (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.blue (Nat.mul 280 zL.count))) :=
            fun x hx hb => hfb x hx ((join_lo (by change 280 * k + x < 280 * zL.count; omega)).mp hb)
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) tot) _ k
            hk' active280_sub (active280_bit hk' hk_tot) (clip_sound hfr' hfb') h
    · -- Witness goes to R!
      have hblue : ∀ y, y < 279 → AtBit j mask y → c y = false := by
        intro y hy hmy
        cases hcy : c y with
        | false => rfl
        | true =>
          exfalso; apply hred; intro z hz hmz
          rw [← hmuniq j y z hj hy hz hmy hmz]; exact hcy
      have hsR0 : StateOk g j c (s.1, Nat.lor s.2 mask) :=
        ⟨hs.1, fun x hx hi => (bit_or.mp hi).elim (hs.2.1 x hx) (hblue x hx),
         hs.2.2.1, fun i hi => (bit_or.mp hi).elim (hs.2.2.2 i) (hmsub i)⟩
      have htR : StateOk g j c tR := adv15315_sound hn hj fuelNext hsR0
      have haR : Bit aR (280 * j) := unres280_bit hj htR ha
      cases hL0 : Nat.beq aL 0 with
      | true =>
        rw [hL0] at h; dsimp only at h
        rw [nonzero_mask haR] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          have ⟨hcnt, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haR htR
          let zR := compactSWAR g t1 aR tR
          let g' := width zR.count
          have hg'_le : g' ≤ g := width_le hcnt
          have hk' : k < 2 ^ g' := Nat.lt_of_lt_of_le hk (width_ge (Nat.le_trans hcnt (pow2_le_pow2 g 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) zR.count) _ k
            hk' active280_sub (active280_bit hk' hk) (clip_sound hfr hfb) h
      | false =>
        rw [hL0] at h; dsimp only at h
        rw [nonzero_mask haR] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          let zL := compactSWAR g t1 aL tL
          let zR := compactSWAR g t1 aR tR
          have ⟨hcntR, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haR htR
          change zR.count ≤ 2 ^ g at hcntR; change k < zR.count at hk
          have hcntL : zL.count ≤ 2 ^ g := by
            dsimp only [zL, compactSWAR]
            split
            · exact Nat.zero_le _
            · split
              · exact Nat.le_of_eq ((shl_eq 1 g).trans (Nat.one_mul (2 ^ g)))
              · change (1 <<< g) - _ ≤ 2 ^ g; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_le _ _
          let tot := Nat.add zL.count zR.count
          have htot_le : tot ≤ 2 ^ (g + 1) := by change zL.count + zR.count ≤ _; rw [Nat.pow_succ]; omega
          let g' := width tot
          have hg'_le : g' ≤ g + 1 := width_le htot_le
          have hk_tot : zL.count + k < tot := by change zL.count + k < zL.count + zR.count; omega
          have hk' : zL.count + k < 2 ^ g' := Nat.lt_of_lt_of_le hk_tot (width_ge (Nat.le_trans htot_le (pow2_le_pow2 (g + 1) 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          have hfr' : Fact 279 c true (zL.count + k) (Nat.lor (Nat.land zL.red (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.red (Nat.mul 280 zL.count))) := by
            intro x hx hb
            have h' := (join_hi (by change 280 * zL.count ≤ 280 * (zL.count + k) + x; omega)).mp hb
            have heq : 280 * (zL.count + k) + x - Nat.mul 280 zL.count = 280 * k + x := by change 280 * (zL.count + k) + x - 280 * zL.count = _; omega
            rw [heq] at h'; exact hfr x hx h'
          have hfb' : Fact 279 c false (zL.count + k) (Nat.lor (Nat.land zL.blue (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.blue (Nat.mul 280 zL.count))) := by
            intro x hx hb
            have h' := (join_hi (by change 280 * zL.count ≤ 280 * (zL.count + k) + x; omega)).mp hb
            have heq : 280 * (zL.count + k) + x - Nat.mul 280 zL.count = 280 * k + x := by change 280 * (zL.count + k) + x - 280 * zL.count = _; omega
            rw [heq] at h'; exact hfb x hx h'
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) tot) _ (zL.count + k)
            hk' active280_sub (active280_bit hk' hk_tot) (clip_sound hfr' hfb') h
private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  rest : Nat
private def collect280 : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => ⟨1, s.1, s.2, code⟩
  | fuel + 1, code, s =>
    if Nat.beq (Nat.land code 1) 0 then
      ⟨1, s.1, s.2, Nat.shiftRight code 1⟩
    else
      let pv := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 pv
      let l := collect280 fuel (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect280 fuel l.rest (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 280 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.rest⟩
private theorem collect280_cover {c : Nat → Bool} :
    ∀ (fuel code : Nat) (s : Nat × Nat),
      Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 →
      ∃ j, j < (collect280 fuel code s).size ∧
        Fact 279 c true j (collect280 fuel code s).red ∧
        Fact 279 c false j (collect280 fuel code s).blue
  | 0, _, _, fr, fb => ⟨0, Nat.zero_lt_one, fr, fb⟩
  | fuel + 1, code, s, fr, fb => by
    rw [collect280]
    by_cases h0 : Nat.beq (Nat.land code 1) 0 = true
    · rw [if_pos h0]; exact ⟨0, Nat.zero_lt_one, fr, fb⟩
    · rw [if_neg h0]; dsimp only
      let pv := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 pv
      let l := collect280 fuel (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect280 fuel l.rest (s.1, Nat.lor s.2 bit)
      cases hpv : c pv with
      | true =>
        rcases collect280_cover fuel (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) (fact_bit fr hpv) fb with ⟨j, hj, hfr, hfb⟩
        change j < l.size at hj
        refine ⟨j, by change j < l.size + r.size; omega, ?_, ?_⟩
        · intro x hx h; exact hfr x hx ((join_lo (by change 280 * j + x < 280 * l.size; omega)).mp h)
        · intro x hx h; exact hfb x hx ((join_lo (by change 280 * j + x < 280 * l.size; omega)).mp h)
      | false =>
        rcases collect280_cover fuel l.rest (s.1, Nat.lor s.2 bit) fr (fact_bit fb hpv) with ⟨j, hj, hfr, hfb⟩
        change j < r.size at hj
        refine ⟨l.size + j, by change l.size + j < l.size + r.size; omega, ?_, ?_⟩
        · intro x hx h
          have h' := (join_hi (by change 280 * l.size ≤ 280 * (l.size + j) + x; omega)).mp h
          have heq : 280 * (l.size + j) + x - Nat.mul 280 l.size = 280 * j + x := by change 280 * (l.size + j) + x - 280 * l.size = _; omega
          change Bit r.red (280 * (l.size + j) + x - Nat.mul 280 l.size) at h'
          rw [heq] at h'; exact hfr x hx h'
        · intro x hx h
          have h' := (join_hi (by change 280 * l.size ≤ 280 * (l.size + j) + x; omega)).mp h
          have heq : 280 * (l.size + j) + x - Nat.mul 280 l.size = 280 * j + x := by change 280 * (l.size + j) + x - 280 * l.size = _; omega
          change Bit r.blue (280 * (l.size + j) + x - Nat.mul 280 l.size) at h'
          rw [heq] at h'; exact hfb x hx h'
private def ClosedState (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
private def collectList280 : List (Nat × Nat × Nat × Nat) → Lanes
  | [] => ⟨0, 0, 0⟩
  | (h, code, r, b) :: rest =>
    let z := collect280 (Nat.add h 1) code (r, b)
    match rest with
    | [] => ⟨z.size, z.red, z.blue⟩
    | _ =>
      let tl := collectList280 rest
      let off := Nat.mul 280 z.size
      ⟨Nat.add z.size tl.count,
       Nat.lor (Nat.land z.red (low off)) (Nat.shiftLeft tl.red off),
       Nat.lor (Nat.land z.blue (low off)) (Nat.shiftLeft tl.blue off)⟩
private def ClosedList : List (Nat × Nat) → Prop
  | [] => True
  | s :: rest => ClosedState s ∧ ClosedList rest
private def itemsStates : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (_, _, r, b) :: rest => (r, b) :: itemsStates rest
private theorem collectList280_cover {c : Nat → Bool} :
    ∀ (items : List (Nat × Nat × Nat × Nat)) (h code r b : Nat),
      (h, code, r, b) ∈ items →
      Fact 279 c true 0 r → Fact 279 c false 0 b →
      ∃ j, j < (collectList280 items).count ∧
        Fact 279 c true j (collectList280 items).red ∧
        Fact 279 c false j (collectList280 items).blue
  | [], _, _, _, _, hmem, _, _ => by cases hmem
  | (h0, code0, r0, b0) :: [], h, code, r, b, hmem, fr, fb => by
    cases hmem with
    | head => unfold collectList280; dsimp only; exact collect280_cover (h0 + 1) code0 (r0, b0) fr fb
    | tail _ h' => cases h'
  | (h0, code0, r0, b0) :: hd2 :: tl2, h, code, r, b, hmem, fr, fb => by
    unfold collectList280; dsimp only
    let z := collect280 (Nat.add h0 1) code0 (r0, b0)
    let rest := collectList280 (hd2 :: tl2)
    cases hmem with
    | head =>
      rcases collect280_cover (h0 + 1) code0 (r0, b0) fr fb with ⟨j, hj, hfr, hfb⟩
      change j < z.size at hj
      refine ⟨j, by change j < z.size + rest.count; omega, ?_, ?_⟩
      · intro x hx hb; exact hfr x hx ((join_lo (by change 280 * j + x < 280 * z.size; omega)).mp hb)
      · intro x hx hb; exact hfb x hx ((join_lo (by change 280 * j + x < 280 * z.size; omega)).mp hb)
    | tail _ hmem' =>
      rcases collectList280_cover (hd2 :: tl2) h code r b hmem' fr fb with ⟨j, hj, hfr, hfb⟩
      change j < rest.count at hj
      refine ⟨z.size + j, by change z.size + j < z.size + rest.count; omega, ?_, ?_⟩
      · intro x hx hb
        have h' := (join_hi (by change 280 * z.size ≤ 280 * (z.size + j) + x; omega)).mp hb
        have heq : 280 * (z.size + j) + x - Nat.mul 280 z.size = 280 * j + x := by change 280 * (z.size + j) + x - 280 * z.size = _; omega
        rw [heq] at h'; exact hfr x hx h'
      · intro x hx hb
        have h' := (join_hi (by change 280 * z.size ≤ 280 * (z.size + j) + x; omega)).mp hb
        have heq : 280 * (z.size + j) + x - Nat.mul 280 z.size = 280 * j + x := by change 280 * (z.size + j) + x - 280 * z.size = _; omega
        rw [heq] at h'; exact hfb x hx h'
private def rejectSplit (g : Nat) (items : List (Nat × Nat × Nat × Nat)) : Bool :=
  let z := collectList280 items
  let t1 := t1Tab g
  let M := Nat.sub (Nat.shiftLeft t1 279) t1
  if !(Nat.ble g 12 && Nat.ble z.count (Nat.shiftLeft 1 g)) then false
  else
    let t0 := adv15315 t1 M 2 (Nat.land z.red M, Nat.land z.blue M)
    let a0 := unres280 t1 (active280 t1 z.count) t0
    if Nat.beq a0 0 then true
    else
      let z0 := compactSWAR g t1 a0 t0
      let g0 := width z0.count
      let t10 := t1Tab g0
      let M0 := Nat.sub (Nat.shiftLeft t10 279) t10
      trailSplit
        [(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),
         (false,1),(false,1),(false,4)]
        g0 t10 (active280 t10 z0.count) (Nat.land z0.red M0, Nat.land z0.blue M0)
private theorem rejectSplit_closed_one {g : Nat} {items : List (Nat × Nat × Nat × Nat)}
    (hchk : rejectSplit g items = true) {h code r b : Nat} (hmem : (h, code, r, b) ∈ items) :
    ClosedState (r, b) := by
  intro c hn fr fb
  unfold rejectSplit at hchk
  dsimp only at hchk
  cases hgd : (Nat.ble g 12 && Nat.ble (collectList280 items).count (Nat.shiftLeft 1 g)) with
  | false => rw [hgd] at hchk; exact Bool.noConfusion hchk
  | true =>
    rw [hgd] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases Bool.and_eq_true_iff.mp hgd with ⟨hg12, hsz⟩
    have hg14 : g ≤ 14 := by have := Nat.ble_eq.mp hg12; omega
    have hsize : (collectList280 items).count ≤ 2 ^ g := by
      have hs := Nat.ble_eq.mp hsz; rw [shl_eq, Nat.one_mul] at hs; exact hs
    rcases collectList280_cover items h code r b hmem fr fb with ⟨j, hj, hfr, hfb⟩
    have hj' : j < 2 ^ g := Nat.lt_of_lt_of_le hj hsize
    rw [t1Tab_eq g, tiles_sub_eq g 279 (Nat.le_refl 279)] at hchk
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let z := collectList280 items
    let t0 := adv15315 t1 M 2 (Nat.land z.red M, Nat.land z.blue M)
    have ht0 : StateOk g j c t0 := adv15315_sound hn hj' 2 (clip_sound hfr hfb)
    let a0 := unres280 t1 (active280 t1 z.count) t0
    have ha0 : Bit a0 (280 * j) := unres280_bit hj' ht0 (active280_bit hj' hj)
    rw [nonzero_mask ha0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have ⟨hcnt0, k, hk, hfr0, hfb0⟩ := compactSWAR_cover hg14 hj' (unres280_sub active280_sub) ha0 ht0
    let z0 := compactSWAR g t1 a0 t0
    let g0 := width z0.count
    have hk' : k < 2 ^ g0 := Nat.lt_of_lt_of_le hk (width_ge (Nat.le_trans hcnt0 (pow2_le_pow2 g 24 (by omega))))
    rw [t1Tab_eq g0, tiles_sub_eq g0 279 (Nat.le_refl 279)] at hchk
    exact trailSplit_sound hn _ g0 (active280 (tiles g0 1) z0.count) _ k hk' active280_sub (active280_bit hk' hk) (clip_sound hfr0 hfb0) hchk
private theorem rejectSplit_sound {g : Nat} {items : List (Nat × Nat × Nat × Nat)}
    (hchk : rejectSplit g items = true) : ClosedList (itemsStates items) := by
  have haux : ∀ l, (∀ x, x ∈ l → x ∈ items) → ClosedList (itemsStates l) := by
    intro l
    induction l with
    | nil => intro _; exact trivial
    | cons hd tl ih =>
      rcases hd with ⟨h, code, r, b⟩
      intro hsub
      exact ⟨rejectSplit_closed_one hchk (hsub _ (List.Mem.head _)),
             ih (fun x hx => hsub x (List.Mem.tail _ hx))⟩
  exact haux items (fun _ h => h)

private theorem br2 {p r b : Nat} (h1 : ClosedState (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState (r, Nat.lor b (Nat.shiftLeft 1 p))) : ClosedState (r, b) := by
  intro c hn fr fb
  cases hc : c p with
  | true => exact h1 c hn (fact_bit fr hc) fb
  | false => exact h2 c hn fr (fact_bit fb hc)

private theorem not_goal {c : Nat → Bool}
    (hav : ∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hall⟩
  refine hav b a d hd hbd (fun t ht => hall ⟨t, ?_⟩ ht)
  cases b
  · change t ≤ 16 at ht; omega
  · change t ≤ 2 at ht; omega

private def B278 : Nat := Nat.shiftLeft 1 278
private def T (h c sr r sb b : Nat) : Nat × Nat × Nat × Nat :=
  (h, c, Nat.shiftLeft r sr, Nat.lor B278 (Nat.shiftLeft b sb))
private def R (g : Nat) (l : List (Nat × Nat × Nat × Nat)) (h : rejectSplit g l = true) :=
  PLift.up (rejectSplit_sound h)

private theorem mk_cube_fact {c : Nat → Bool} :
    ∀ (lits : List (Nat × Bool)) (r b : Nat),
      (∀ x, x < 279 → AtBit 0 r x → c x = true) →
      (∀ x, x < 279 → AtBit 0 b x → c x = false) →
      (∀ p ∈ lits, c p.1 = p.2) →
      let st := lits.foldl (fun (st : Nat × Nat) (p : Nat × Bool) =>
        if p.2 then (Nat.lor st.1 (Nat.shiftLeft 1 p.1), st.2)
        else (st.1, Nat.lor st.2 (Nat.shiftLeft 1 p.1))) (r, b)
      Fact 279 c true 0 st.1 ∧ Fact 279 c false 0 st.2
  | [], _, _, fr, fb, _ => ⟨fr, fb⟩
  | (v, col) :: rest, r, b, fr, fb, hall => by
    dsimp only [List.foldl]
    have h0 : c v = col := hall (v, col) (List.Mem.head _)
    have hrest : ∀ p ∈ rest, c p.1 = p.2 := fun p hp => hall p (List.Mem.tail _ hp)
    cases col with
    | true => exact mk_cube_fact rest _ b (fact_bit fr h0) fb hrest
    | false => exact mk_cube_fact rest r _ fr (fact_bit fb h0) hrest

private def s0 := R 7 [T 16 0x17b2345a9c61324e9823c42643498a1c92eac4992a585bd4b4cc0c952cabb1230c5ecb597539cb2a8e15f2fe282b7a961c63c4b7a7e1e25f54756c36c9c867a9655d2b074a6651ca5a920af9ee21ca59922966b86183c4c116a6b83b98e7486fd6f0eaabe5bcc734c5bc718c736d43 121 0x220020c81 117 0x4010452d00601,T 3 0x12629c59cb3 103 0x41800806000101 109 0x1d00615f3] (by decide +kernel)
private def s1 := R 7 [T 12 0x2585f06e0be0dcbbb1667cb183dd9f2ee58c730e70c1206518c199f2fc58864a0a26616e27d0317716e6f86faae6d882965192749360dd1b25484f98a1822c45f4c920a5956d0448cb1ee649410df41460c5f8bb59589055d952ca5f4c923a415511de4382750317630436c749b23dc91 121 0x10000a0420081 82 0x2028228682310040108001,T 3 0x33c648f5 128 0xc02403 107 0x3401856f5] (by decide +kernel)
private def s2 := R 7 [T 13 0x2963d82947b0a51bc438b732c5983a95116e4d8a88b72ec1363d89910e1365e8b720c26c5d85548f8b92ec4db320de2dd7f08e29ea594214f2ec284668b726ca596a29e092d485a4aab3252ca11770c53a6a7aa217650c544a09992cac596e0c3b761d2d597b53c6ad7714f27257cb694137a5958b59cab 99 0x18008060102001 97 0x1d0061151041,T 4 0x5f5632da1c23d509 64 0x10000104204010008000000000001 99 0x400010034818224001] (by decide +kernel)
private def s3 := R 7 [T 13 0x11a1a4292494530d2d982983d0d2ce8a4b0e5c4324688a49393344148882d8871669a9861962e2a593527270ada1d22dcbd87490d624708a4a6a282282a4b2a29a52459cb99494d59f0b3a9a5242de5ec70ace525356cc3049c8c716a344658e1192b6a1226a3cc3949a8b3ade6d459d7d0cd4349705b8b5554a1a3611a3845b9d60a736ca58cd0c11412dd672bd3b0c9282384f5 103 0x100000840802000401 107 0x1010111350191101,T 3 0xc74fc4d533 113 0x6002008001 109 0x20004000043d4567509] (by decide +kernel)
private def s4 := R 7 [T 15 0xb10c9206304cd1b615e5f838c34c6e8b51c6f38a68b519e38dc70cecf871b5623ab785882d8d90fe2d47599a2625f8db61c3645a8eb69c970730b622c222b48b511d3656f13d40c06e16d6916a365ab06b15b2fceb2dc5348e816a58478aa65349a91d67c7314d11d1cc1bb160a123c418b316521a56cbf3ac3345893d30cc7 111 0x1000000c008020401 83 0x11114515741190100000001,T 3 0x14d59cbf 109 0x60020980041 117 0x10000d04655] (by decide +kernel)
private def s5 := R 7 [T 11 0xc14ec9c8c71c23d55129a29614b29ac59812da708bc9333d4b1ab62962a25357130a68c68c325713d41666dd9930a2dad1a76346b1aaa0abb6e72c8b13327c544b698e1df36e4585f8b727c3563d55f1c21eab698ecc8a896d68c1c132eb494d3845a4b1aa218e2dd6d63d4f 113 0x6012008801 109 0x4000000040d6561521] (by decide +kernel)
private def s6 := R 7 [T 13 0x5ace12a257c22cdb89f6642364587713ed186baf60649ae3ac619ee2f618a2ec5b9953dc4e492b5a2f6cf99a0bb2aebd97e11a50cbbb06868684d9926161684d99021c23357d0e12be1eed185d8cf6b4c297b5ac35a6699f1932865acf730664a0617b46cab8bc9695ac60d6116b5d549 121 0x408020420081 126 0x92292286823] (by decide +kernel)
private def s7 := R 7 [T 12 0x16ecb8e10b72eeb6830e548539a62dd971875ecb699e1d6364748a916e5ec604605b734e36e1d6bbaf61eacb9a62ca524c0969222b682d48317e7098e1c21a6385ad0e15d49e8c39771312aa5b87a98e668668e13a4ef06e96e2a420d7b0b71bab682ac8f10611a574bf384f7 121 0x1400020120081 126 0x220228a2a6823,T 5 0xb0a864448d94d 104 0x424401008101 97 0x4081400d0060040001] (by decide +kernel)
private def s8 := R 7 [T 11 0x3046298635c2045499a8286184992328eb289c89913d4257d127212c497a1ae4246285e57717953c8499a08d334629eaa0838cc4866aca6545a4c499520462c719951758f0548de2aa40b4219a29e56cc748c15531d8b51ce1 119 0x8000000000180080205 109 0x8000080010042002d2168101] (by decide +kernel)
private def s9 := R 7 [T 13 0x1b769c435870cb19f30e6dc6712eb38db98729c524a996e2565ad6f0b72de67c2dceb34c0b569c97179196304888a48e53a56752c10d61ccb92e29c5ba3618215c4b8a716e2864d44d5bf27c3948694910d292468a68dd27d9b16116d5e4b4aca13e1160ed8f0eb1ba50d2b30c2cec389550557 103 0x10000840802000401 99 0x101113505d510101] (by decide +kernel)
private def s10 := R 7 [T 12 0xa989a90509114a1223ca52b160dd4f5951496044e49eada7585f8e91112a69e86655d30e4945756d2eea59c20e9524a88358d331216a5345385a96d18a4d4c361c614a4abaa5a3a22229634c6faa61d682a6227a1f25354b3d55f 115 0xc00802041 123 0x1111451574119] (by decide +kernel)
private def s11 := R 7 [T 11 0x2fa44569060b525ccc5aca1beb086782d8ab37c254558c134c23c255c91562c2c38c160cb116d165604a09692c21a613e594df0c5374950b0aca384875d42aab793f0eb31c1fcb783f96f65c4fd8318f2de4fdad1695d49f0d333c5a48e9512c211d204478ab2cc6393f0b4b3e27ec19753e4df33427c364504f133c14e284f909f16a594b337d05 121 0x1010024020081 101 0x4802414d006449001] (by decide +kernel)
private def s12 := R 7 [T 16 0x3062823d4708608b896f2c65045b9c2d69832ea5f81bea494f4741bea494f3e436453cc72aea6824db306f126d0858cb512229e58c5f8bd5ec53cb18bf18e2f4cbb3e29ed68b1b065d4b7504cd0a094d3347a81ac668bf31cbb9573854b06f99a18a7a8ab9c26d88882fd4f474e9 119 0x100000080480205 126 0x228a2a6823] (by decide +kernel)
private def s13 := R 7 [T 11 0x20c53ca316629e618418971ec2dc229791713d454ca894f17e76d6317717330654d4f18621a394548c158dbb0a1aee182b18a991d2a2534c314d1c24454f5ec67c394868e15dcb1b3655808e1ecb2afa664ab16123c2d46097215242425c5f8e629e30cab11e2e5530e1434cb 103 0x1800806010001 69 0x1000001d00611510001000001] (by decide +kernel)
private def s14 := R 7 [T 11 0xa996150c8f8a78b9a3e2c2434304848c331cb78d610657c8791623e59c29d4f16d6b0639ab2d6a78358cd9068f85b8a1b5666c4f4a8ad6538b599b2ccab16b2862a2be9a71675bc286cc8b3ade5f4ab2c20e614a4d4b914f2c630cab54c384848c3434cb 103 0x1800806000101 109 0x10001d00615f3] (by decide +kernel)
private def s15 := R 7 [T 11 0x20a6c8e9030c830dec38b895b52ce107a9866985ddef39e1c2c08e19ad302268a517b5ac3a43a4eb1c2378748e117b20652cd323d7f1030a761c65d5718b2eea580be5887b14b5dd970d30d365d1391e29653b3e17329634cb10b51322ae5a4450ae1a57705f11e61852d992fa62d656bc1bc6994b5fcaf 99 0x1000c008020400001 95 0x10101014515741191110101] (by decide +kernel)
private def s16 := R 7 [T 14 0x958718f90b099a34c57cc71c65b82aca7132648b399e1ae2a68f871afe55cc35242a4a98598ab96731c54a922d695a9a0b7424292679f629261a8e1671612a6c399331aa494b1492c2aba6a32254cc09491495ac57caa9575e53f 116 0x424401081 115 0x41103401891] (by decide +kernel)
private def s17 := R 7 [T 13 0x9a98a212688b49092f47a86e48e965264212688dd14931449cd95c42942ec81a825f4b2b0624e2928e89f94f424bd05fa7e53c9e9c25b83bcd314b29e49c40ceb3147a85a48f9332fc629c223a3ac708f537427a5c4be97a2944f4e126a6c9e614f3146e84fc54b32624b49c227e33ca79273651118b2da0f5664b4a9e42525 64 0x10000004204010008000000000001 99 0x400210034818224001,T 4 0x3bd1d29a0ef2a4e1 78 0x4000001081004006000000001 64 0x20000801a40c102000800000001] (by decide +kernel)
private def s18 := R 7 [T 13 0x9c90519e18b2b69f99220a39c56ca899233cd71710c71ce59d5317118b1962ceb5b129f8b08cc98f40c2d6638a743410e63aa62cab3a860d154cb890354440d391432a655d35384434558a19330385d71056dcd398e39c7b95754d8b15115154d6b14332cc3 113 0x200000006002408001 109 0x1000000040d0063501] (by decide +kernel)
private def s19 := R 7 [T 9 0x6585a9562cc2d4c30a096626c3945a8c130c7304795330c670cf18219e788558cb1666c82fc5a94f1d26199a3f82748695332c384734aa96a31a364bd9ca304ab0b917e334b325c1e2658b19272cc53c939561ce2b69394730c8b 119 0x400184080201 81 0x51001d01651110040001] (by decide +kernel)
private def s20 := R 7 [T 13 0x262554e32563ec67cc793e09ab1e6bccf9c61f638cc72bc54ccb9a32562a6d78585351872ee95b7e2a6cf89a95363cbf0fb37c42411ccb8a70bd1bc3d48f0c72bc4f9c60c315ead83d86b62cbf0e11863d4cb047a065245242fd614d4d70d73ed6f 115 0x4800802041 119 0x101114115341181] (by decide +kernel)
private def s21 := R 7 [T 12 0x14f2de2c2bb8a7aca29e29ecc8a7b1eafa0631e5bcaf863acaae8ef15f2e22baa788185e8bf574b89d60b2b326b5032e266a960a5aee6684e96115731ceb14b2ae98a5614b2065757714b5c5331610b29b533263a621ae5856316553d3f 121 0x20028481 126 0x12492296803,T 7 0xb684f4baabe20aabae21732de55c8f9922f551 120 0x80068040103 119 0x42149043401a1] (by decide +kernel)
private def s22 := R 7 [T 15 0x17116213516256829a30885122578f72122a4a50a51625a9a20b11a45a4790b52642c4888cb15a54939314093a924f4a55c415d6254b1675245254f47449c9c94f5942c6b390f29ea684757516a59c6da6a608618c50d11b68e9712ca4442c434a6a6e8608c30c11522d4d724e424e9 71 0x200000084080200100000000001 64 0x20000801a40c103000840004001,T 4 0x1924fc9a8db 107 0x4080080216001 113 0x451d046001] (by decide +kernel)
private def s23 := R 7 [T 10 0x40899584b482be6b8e74e4b09622da5d45b581066adabc866ad27c8b48bc874ad2be9920c957c186adafa2fa664d69850c3206bdad219abc8619a531a2f6beac2a08778af96d286b08af96d5e4325811435a565 121 0x400060022081 109 0x10052000d0060109,T 6 0x29625416a3059d34a668b1 82 0x8000000400121100408000000001 126 0x82412086803] (by decide +kernel)
private def s24 := R 7 [T 13 0x2f4628f51671ae3154f0cd17a9e91f05c89909910413b8e3f62d88f0ea0b621ab18b32a42f4638b516f56c9f9670bd17235c5a88f152c582a5674742a5630a953cb75842c64cd3d0db16e17f30693a962ee5bd63266b08584ceaeead86b58b21a3145d4d753d1b 112 0x1004204010081 97 0x2108420d0061040001,T 3 0x2a644438535 111 0xc008020401 115 0x1111145157411901] (by decide +kernel)
private def s25 := R 7 [T 11 0x31e4f8df99f31e5784d495b5e17c62c7b2b65f8df13d24a0862d21c87556c36cbd95350c32c594b58f920a374749923352b5bc18f30c6b8df0a5324f905a8e930c668dd0b9af664a1a1522ca7c8bd94b2f55315b4d41525e8c936d5f 113 0x102002008501 126 0x2020228e823] (by decide +kernel)
private def s26 := R 6 [T 13 0x7c86d96b5c42a4448d95041cc364f799f16d2f6bb8b5ac64d8595890a95b47790e2ba488b6965295310db1ee34c6f8d916a7082da9986c9be5ad890df16ac08b5ac21755dc98a8266837cb5ae230a574baa82584f5 121 0x1004020420081 125 0x4010550d057] (by decide +kernel)
private def s27 := R 7 [T 11 0x15b5b42fcbaac61ee5d54f30215728ec48a7a92544c09413c41ee2fc6db165f458ca78a094f15c324755bc7893a26616a3dd9735a2c62c65ed4f5ac2fce71392942d5812ac3a406e085971ce1b63dd6b302398294c118a364f116b14a604ab0a927561 107 0x881080204001 112 0x240a08a1a08c001] (by decide +kernel)
private def s28 := R 7 [T 14 0xb088696110d2c2bf99615d5bc869614ac5bc5b4ab95529a36c6099a424708f550c5ac23d6f0e12828686c9e2302644ba8e920ab0a9e29e23c4249d85b8a0aaea79e20b72aea7ac214153d0d33c53c53c810db27434c2823f8e48a670a1a2de1c2869561c24247a94f584bf 128 0x80420401 99 0x1113505d114101] (by decide +kernel)
private def s29 := R 7 [T 17 0x2662ae37c99ab629614756c928b4aaa4e89286695156c364b4aaa63b162962964e8ab05e8d756c9293d31d7d07aafa26614633d635342648288106b97520ad48cd15f16a35c8297968442499b8a528c397963c335230bc94a5045e9055f54b14b5549eac20f516d624d49520f52a43caf21c2b489391d364e314114156c8f899aaa4f51b 119 0x20000000180080205 109 0x8000000010042000d2168101] (by decide +kernel)
private def s30 := R 7 [T 12 0x8f93716d2a249c5b94e0cd54cbf17326613ec28aaae229e56da30b4a9e5ccadaa64d820ca7083053106a997e5d8c483f89b5b459d270b695b17658cc19532d4b4aa249853ca38a794726c3fada0772d4b4aa215b51ce132c28e5456716347c49d5b0e14dcb3 111 0x18048022001 99 0x3485854c521] (by decide +kernel)
private def s31 := R 7 [T 13 0x56c8f31e33c30e6fcc7b165ccad92b2fc6f830ec296d4ac67cc68b6ad2ad886ae619734ceb97330ea1ade073b0a65cb6a560df2fc65b161bea1aae0cb8ee3763246f94ea183345d97b5549885ea7a09d0e6c9839b3a4e55b2e65fabe0cb56d3f 121 0x1001020020085 113 0x4000451d046081] (by decide +kernel)
private def s32 := R 7 [T 13 0x16d27a16d31d55038cef286aa84ed4f286b6af214f2b6b68b79b516f665556042ea708ef1dd312654beada9c8c485488d5b477862c8da9e4cce10b9963236a794749d690654bcab647ca196a2d258c458610c917e304a391b36a5a8638d71f54f16327650ca70b5182324df0e126551 121 0x40000000000060020089 109 0x1080010042000d2160101] (by decide +kernel)
private def s33 := R 7 [T 13 0x1f23751b2223a41864f8689491ca434cf0cb98f27c2b4cf31c65c878ae85d8cd1a6a490d2a66797f26c16e87830d9f19763cbf93e31c771530d31864f8b70a99a22927290d33c0fec789f087162334cf31c8f0bd1a20fe18e47b1e32e1d2c793e19a444829492a6678525a531e5e57f29d43 117 0x250200801 95 0x10010001003401d5141041,T 9 0x18b2fa4e90d18e3c5470f153442535 111 0x2000000100000c008020401 115 0x1c5157411901] (by decide +kernel)
private def s34 := R 7 [T 11 0x8712ab38cd0e50bf3e45942dc878cf57cc1ace0c75d466d6754d4f068ace2fc66a7615353cb08b08dd18e25465c5297e16e32ca98f2335675042f42e2b39f229e30cbf15329c29e648e117a30cc717b0d117ab397133d4b 113 0x2502808001 115 0x1003401d53,T 6 0xa319652cd914b2f4614c5 119 0x200900a0205 126 0x86012086803] (by decide +kernel)
private def s35 := R 7 [T 14 0xb68bd8b4aea2d25f53908f3022956157c5bc5dd7b5ac37ebe95f3060b7afa2dda7081abe60d871ef5dc8f17d15f2dd9717f2ead68a51510b095171d6f0b52de5b4619510b48be0bef39af71ccb8d2aeebd9032aeb5a3a16d60c5d4b08549d23ac6c8e159432465ce91d62962fce15dc0926d45891e162cb85894a2f6c0abe1573a4718e15ad11 99 0x10000c008020400001 111 0x4914d1574119111,T 5 0x1866498e9a90d 113 0x41006002008401 109 0x10010043d4563501] (by decide +kernel)
private def s36 := R 7 [T 12 0x2a42c8695a4848709f218634d791a13165d4e90c51a6544b68fb0bd3947a8e903c8895a4534a91922ee5ccb59672ea52ce93851b0ba9e63049294d1d22f23a57d0e91f68d93a1c23a43aca59e61413851b15118a385110da99f15467cd5ae61f68d8c35ac3ac618c11d23e5250e1534c7 107 0x1000084080600001 92 0x1800080889ac0c88800001,T 6 0xbf9be55c7b861d892d2b394f 115 0x48040c00802001 113 0x8450d447109] (by decide +kernel)
private def s37 := R 7 [T 12 0x15623414631c9b17e648c11432be688a198a0c58a5b2eb093d32c5a4b18af1be15625cb709b31d430d12e6296b698508d5851f0b294d32c29a5796329d673842e2648a1a822be50d4d3d4132b284e88d18a7093509d534e9 109 0x60020980001 115 0x40003411955,T 3 0x2e629a958e3 121 0x44000020120081 119 0x114515341191] (by decide +kernel)
private def s38 := R 7 [T 15 0x1e72d267c1eab998e658b98749de2aa3e4f396918e67ccb0418ab30ea197336dbb073ac65b4bb8a317312228dc306ba865cd6933e286558b499f17731ccb1b6d588496d2ee1ce34d4f0d71de29e739360a33bcab0f916e30c868cf1bb1eeb999636d7b09e8d19552927aa865fc22c5585e94e0d622cd70e70b622c5590619e65a9eb594b 121 0x4000040020020081 126 0x28aaae823,T 4 0xad94b4342d49d 89 0x6102008004040001 77 0x11001d016551101110001] (by decide +kernel)
private def s39 := R 7 [T 13 0xd95a4a88baae26042a45d4b30e93e56d171302c586fae65541822ed652ba55427c4a8929521c2598708e93e45ead20df3343c4f71d2a886fac21663e58150c5acae89f0f119a4089516b0e9494ae9521653348296619a5ea6216b1be575890f96045ad710608e95acae8df5853f 121 0x1000024420081 119 0x1220904340181,T 5 0x6b9672561a25f8fb 123 0x4000000010008408021 112 0x10840000020885a10c489] (by decide +kernel)
private def s40 := R 7 [T 13 0xc096d5ac2da6d4c71555bc5950d0a53c54704e8c75bc50ce30c894b1b65eac23c54d071a9e1de296d08bd8e717e37c99b66bb824cb78cf5dc849635ac2de594718f158c58492aee6d94750453c664ab1810b5ade6654f31c5ac2a44784498ebb855ac66056144453cad90d18158535 107 0x10080080244001 126 0x86286823,T 5 0x16d35c1d2b698b384304f5 113 0x2102408005 126 0x220002206803] (by decide +kernel)
private def s41 := R 7 [T 11 0x1c235c619920d19722ae5e9ae10639c26c28ce12d4d11a332c3da274a5172649f20b69862f45bb1e5c4828659f27287c8669928686182dbb60b52ae1585b6ac5a4d58b4b0e55cbb05b94a2e47094652d53 113 0x106002008401 109 0x40043d4563501,T 7 0x324f10f104257b30e64cbb3a535 97 0x10060020480000001 101 0x1011011d016151101] (by decide +kernel)
private def s42 := R 7 [T 11 0x1d2818b597b4fc574db0e91f24d4ae8db0e90cb4fc6d95d26ab0858ca795f40c6db164e8504c896233e644bf141133282dd8a894167c505913344d4648b11c27485e8e15d45045745e9254ccdb43429e758d32662d653d3f09999a2bc698b54344cc69afa1ed234d585fbae1b6b483e8b528d61027b1e09ebd8db62cab 107 0x85080204001 115 0x1103501931] (by decide +kernel)
private def s43 := R 7 [T 11 0x12b444ab8928ab92530d6d0d12d628e55cc3056cdb196a696b2e563041461a9a186929a60a55f430cab0cd31c30c828f92e4cb53c50c53cb594d286558534cb1b640cb921a9d8bd9671b614f444a19250a7a8649453d4d5f429e88925664ab092afa62ccc972186494bb861a9e24ab698e434d7 114 0x1081204001 112 0x881a00ccbb] (by decide +kernel)
private def s44 := R 7 [T 15 0x31ccb0618a3434be8c717220a14f1c42d9633342f57532c16d53c4ecb694f62cbe9562ce554ad94f14f66459da72fa5c8c744432c608668d15b42ad81276a182acd128230c5f5810d15b49da7214f5f55735c276282668c31ae888b193b55c2da4ec6b9a21ae619414e4db 128 0x420481 112 0x881a00ccbf,T 8 0x16709c8e959cb5a961ee43c9d92756ca8963 115 0x8000000080840802001 78 0x2040a0002006903040800200001] (by decide +kernel)
private def s45 := R 7 [T 11 0x50ca882bac599931cbe91b52c16d2c2bc95d52ca8ae20cd584aa9510cd5f4574a895760c2d25b4b09d2185584cd2ea2f2664b69511b55858353c5dc6b9714fd1d06645bcbe91e38ccd50c9f860ca305288d16a6c88d98b2fa608e152cbaa2217d2f4608cd41565 119 0x90080205 126 0x86412086803,T 4 0xc89622a6a593d 115 0x100000c008020c1 123 0x1451574119] (by decide +kernel)
private def s46 := R 7 [T 13 0xbc8c55dcb68b09c226a8491d1d738610d3348e9a661d7f1490a493632d6f1313c48683045d8f1534869352bab0a861534c454d1d1c2ad8a683045a95d47470ab623a38498b2e30ebf9c619b4d4bb8b08e353416d335812625855353c34c4f4748d31771dc36c6991ea189e95b0a996b21dc709ab066eca197f2b6578699432febb99628209628cbf85f6cc579c611e2b634c830e91a6658e353cc7 121 0x4020020081 95 0x41553415c1111001,T 6 0x1362355f2a250c2ca585432a253535 113 0x6002408001 109 0x21000000040d0063509] (by decide +kernel)
private def s47 := R 7 [T 14 0xc88f70d72da4f45bc5bdc536233ec997f5c417e3dd655e42fa958f95a55b16f0e317b6cc810e11625b8b7a8e1c22c57d05d8c318a3ad8305d8eb624609714f4c95741c667cbf0bead25053d1eeaf8b48678e335a5f870b221c27baaa0324bd166ae93f1cac48b297d5e4a0a963125a4a08a08b1146c189b8305712d25059f35a5f8c594152d53 115 0x40900802001 111 0x401000010435118421,T 7 0x9910f24650c7197229a7c8e9 109 0x800000000062020080009 117 0x21000011002d08621] (by decide +kernel)
private def s48 := R 7 [T 14 0xb51ea22c958c714d26a4f8a69112c2524b10c71492d258863986192334a691adf8589251864ac4f8618b131de30f1179434445990ab9b759d61236b285248daa2cd89aaa63025e454d612a21323345e8b15f45850515f3022cebc9491835854d14d2c255d351672be5445ba22fa8604b0979292a68ae9534142c461a22172524529814d5c9 74 0x200010810040000020000001 85 0x4000000000040000000040444d4175450400001,T 5 0x364668a19ee26e818f3 109 0x40000100060020080009 117 0x8021000011003d08621] (by decide +kernel)
private def s49 := R 7 [T 14 0xc599119716b6445ed9d4dc325251051929eaba0c94349eada1533848eaaac489b98924a5b49e88eaaac08192c4aba16b56ca595d4d4aaaf21f21f2648788b5ab615f5fd374d5511891375ac9287089b89d5f45f58b1c69589b8e33e44ac548f954d69 115 0x40900802003 121 0x410d4461,T 5 0x19e63c5f8b6b4627a2fd8b 107 0x100080480204005 126 0x28a2a6823] (by decide +kernel)
private def s50 := R 7 [T 11 0xbdb4e65cc3a3e2cabfa862e663c29aa1afea98624a99554e4a493504a87f27ccf90f2fe1925e4cf50d6715309b2721a6324e91e65854911f53433d350c31672f2574950bc9721ba4d4690cf1863f8ae979255c90b3af21c6aeb66186654b58458712ea3cd5d2f2ce865cb3b6e26ae28584a732e59def1675fd8750d5f 123 0x200000000008408021 107 0x108000104110b42189121] (by decide +kernel)
private def s51 := R 7 [T 13 0x618bb2f42ecb29b23842ce5d4c19462ce588ba9673065f86c9b62564fc939ee1c2176544bd4f4b70e10a79092f4708f61c2518848d92dc3ac708f521229aa79329285a8a50a50892d4d103d8992a4c51793126e85a94f365110698d72f47082c57512b52c7b98a29e3ec959ba14b3bc95935364f3 115 0x2000000840802001 64 0x20010801a40c112000900004081,T 4 0xaea86272b0967 112 0x100000000044204010801 107 0x108000004110b42189101] (by decide +kernel)
private def s52 := R 7 [T 13 0xb51ba1d2a58a5ad65dc1f64acb0982444658e90f72965ec2bdb52c22965ed8b5356714d0bda9aad869c5ba9ab394b5bc2d6a495516b18b32d674fc2ce4ad1105bc65b120e6ba9f64cce90b3b165bd4d51c136584be8518fb2d2b7ab632c33cc49792a269cb097d4ac0e93149a90e36a5bcbeb3e14636caf59d57 99 0x8408020010001 97 0x4000440d2860918001,T 3 0x19e182698df 119 0x4000090080a05 102 0x24012086803004001] (by decide +kernel)
private def s53 := R 7 [T 12 0x60cb8ac22ac2c28e85b8cf1b637ccd0f14c46bad62c23c48dabea48b29510b5584a48b296b5b4524594608c9334618d75dc3e4aeac6a18c58cf1e2584585830f95f42c2958f957c3c4548678e74ac5bcf95ac1ce958f95954f 121 0x20420281 126 0x92692286823,T 6 0x55430c6f8c5535790aa9de2964d51f23641d71 104 0xc04401000031 117 0x10000d08601] (by decide +kernel)
private def s54 := R 7 [T 13 0xbd85f8ee2c238c9f0cf1e2598db0cf1661e2b185f8a596aab92e13e2cc6d86dac62d6ab95e0af5ac2f4b193918a444b0a4a2961cc4b8af42427a3849a8970e62bce317758432a52cc926a8696a9f89f8db0624c119a2d50d0c116a334e32c21b6788fe34656ca78ce1b627c554b0b465fc4d55b25c34656cdb2bd33 107 0x100000084080204001 99 0x11135059150041] (by decide +kernel)
private def s55 := R 7 [T 11 0x2a62f661c3254b2d68f8595432d619263d535fc0c718754ca70c398e41a86236192748b738c5249e9612fc1722d4ad1d23cd1f0e935d5f05f8bd8e326a1f85a8d315dbf0ab0db09c5ec3f0c915da707f11a34c414c526ac78889392363a55f0bf2dd67 123 0x4000000000008408021 112 0x10840000820885a10c489,T 4 0x698c714f29a99957 107 0x1000000840a0200001 91 0x1113505955000001] (by decide +kernel)
private def s56 := R 7 [T 12 0x305755242ed810f7585350bb175604b49615b413c3f8f757ca18534ba96b5a43dca696b5241ee29c5b9a633c6fac28e8534a49692c26f8cf1b25284f837c6710ebb86c8c58bb34c6f96e0c93a41fc5557b34c6f9ee24a5b4a197b51ccd 121 0x1400020420081 112 0xa18a1a08c401,T 4 0x1470bd96b53d41 121 0x4020422081 125 0x810010550d057] (by decide +kernel)
private def s57 := R 6 [T 12 0x17e2642e434460af2302a48518cb16eb4a9a0c51ae6585e858caf16a31cd118a2926696e17214abc982b080996a4dc972b08b78d321e3ad790eb1a6b4a861612e45485caf20af1ae688c55a511 119 0x1000084080a01 97 0x440d006b0c8001] (by decide +kernel)
private def s58 := R 7 [T 12 0x538ad96d26c43c8b17681865a6616d2ce8e9052825349a96620620a5352b2f64d4c317b1a22dc40d512da2ce9a9460ad8b71ae9a9822f6574b386b8b693629d030b14ac9a99210f36c2cccb18135cbd0b69252cc56c6b8bd29e4d4c32663162ed033145b48e89cc1a1b95e4b4aae18a4d4871792d2c590934440c5992b3a57d 78 0x81001024002000000001 85 0x4410d0061810000001] (by decide +kernel)
private def s59 := R 7 [T 12 0x55ca693d13d2c626c24e27cbf1ae519030c52ac12335c5faa2099544b8a7aca8a595327ac396a20654c2f4830bb1ca558bf16a272272265511675349eb2a1962fc31cab68c28c2dcbb19624e55b7e29a55c9e95361cd10b095b0a516eb3a9a2a69e8b48b5544df 112 0xc024010081 103 0x10204003401844441,T 6 0x9b18670874a6a47433505 119 0x8100000480080205 126 0x80222822a6823] (by decide +kernel)
private def s60 := R 7 [T 12 0x2d62d428c889864cce115137c324f502f5512da7b8649e20b7324f502d44eb721952d47ab32548ad93727a6489ead27084585191f16630d511632661614e4649360ee22ca30712ccb50d1973246518b6966146619ee17317e2dcb19927a8528998b747427c4d84e89f116558c3324f15ecd1 107 0x180480200001 109 0x4000000000d2061531] (by decide +kernel)
private def s61 := R 7 [T 11 0x2e638d711095948294d0b1b522ee58d7918d33a848939090d72f43644c9093858920a3025dc37d63535d70c48c4b3e849811331bebb86fa4ee28708c39091beb290529ad98c4854aee3525b45e57b2964ccb1ae21be286849772dab28b1a9a415a1 82 0x400020300100408000000001 109 0x400000010002000d0060101,T 4 0x3168f83d8bb1094ed37 91 0x1800806000000041 101 0x1d00615f701] (by decide +kernel)
private def s62 := R 7 [T 12 0x1bc5795f21e5fc5ec28c7998e176a98d186f19f61cdb23c1b69f94e14b444928e90ab1a636d5b59c5bc5786892519f1f25fc9f8a62362ecbfab661c8f0b0a6a5ec9f9360d20b5344638f9674c394ea187983955b2ce55d390e94d45553f17b0b71d2a993f50d1f 112 0x8000000004204010801 95 0x8000004150b42189101001] (by decide +kernel)
private def s63 := R 7 [T 11 0x1562dc6181fd6d05fa9e59d5f1695445b9f21f230c5ba3a0a09723356323a4ec1ac4d8c51695454f32432ccf1732c215619251c9b0c520d4f07f2d22d451cb896531d3714f59c4dcb99672cc67c29462ad2222c68c732ce1 111 0x18048060001 107 0x3481854c5] (by decide +kernel)
private def s64 := R 7 [T 13 0x51851b8616ad88425772c653d8d0cd1c24747a94f67c3bc5f8e74cc4e42a47c9095c4a082d4cd1c2425891943623f84d97729e998999b1244474a796a17a5193a1764747c8b526a5045ccbf97e3bc23a5f8ef56ca18739cb2b65ad4f20432c7388e8698b533470a3e1c2778b5a9e50cab 121 0x1004020020181 71 0x2000041543491c0000000000001] (by decide +kernel)
private def s65 := R 7 [T 10 0xbf8bbab657c46c5452515b444394a99d2a585fc5f8d71f69286b8fb55455c888bead26055b51c31c3451b13a38c2225c89d236d18678b49793946d8b79f2bd8cc8b5952346654b59f21667284f86f19e68aa61812d6555890d16555d50c2742b44eb462be2becca061f2c785d8cf1a64446295b61539 97 0x2000000021020084000001 115 0x204910b421891,T 5 0x53c2c2a7a0a44452d35 103 0x940802012001 97 0x400d0063048001] (by decide +kernel)
private def s66 := R 7 [T 13 0x7a8b89c22ba5c4b295f0cd34216a3dca50abaee53cb71b62fe28d6b0a494f5acb88b5abe5959907acb737e3356b2beda98e1775aca796d16b574b28e39775c56f039b662d657caf16b67ca79c62da2d657d5d15729657d713c51d 121 0x4030020081 125 0x2410450d867,T 6 0x1661553847a8eb32c5352b 103 0x840806000001 107 0x110101113501d5101] (by decide +kernel)
private def s67 := R 7 [T 13 0x22232c74b163661fc4a863d111734e4ab8e920429e21dd10e92ae648f51cc1f2928e92ae4eaa631612e55d530f91b63946887c8e51a2d98a617a3e4958db0b39552f4728929f216e6db921f239495b66155282544b7196ef8fe2a262cb995716d2d257cab90519a7c8e51671510f4444273459d02385959c50955254b9 117 0x210200801 85 0x40445d6075440444001] (by decide +kernel)
private def s68 := R 7 [T 14 0x18e5bc68452ac22ea185335615f41d2b4874ac23027c90557c2ba5f415d63d8b2fa638e32365bd7918f2fa10562cbe98e2ea414e32de46d690bb18e46c71b0216936a5bcc723638d491d50f49522f440af60c12d2bd92b68cae9495854d 119 0x1000480080205 126 0x822922a6823,T 5 0x2aec18649d24143a4f7 97 0x10000a0420081000001 82 0x2028228682310040100001] (by decide +kernel)
private def s69 := R 7 [T 13 0x21e196187345432668f8524a69c335a3181b8998c6cb82d4998fa16a488690a72e4d1040dbf34e1f88db1e1d737a1b86b10a438b7294534b2aaab381a5a91222922caf29bd0cb6a4a51392e5470910d12e43e4a557c2443e8690fb2e4d681b82165c2ca744de9a92443488d8fa26a274b934446c494db0873647284e8b932ca51390bc972888b0aca37a7457155577 94 0x108100402800001 97 0x2008001004000442d0062048421,T 5 0x28631626aa99c23342e563 93 0x1600202804000001 97 0x10001d0561111001] (by decide +kernel)
private def s70 := R 7 [T 12 0x1ae14e35ca30d72ec2bc9f91f2de49cb318612729e29ec19912c423a8f94f52c21c3c86394616e53c6092b1ae3d4b159c5253d028c6da3a56856962146634759921523241f456a125e8c55d4cb08e93d0c61443aae227a2c4688d92642ec6295160c36c7b93d2f40db16e8e95a2f2524549092f41eac4962314cb049cbd5c4c49650c496f2ce49d4b29e8e93530561 115 0x840802021 113 0x42000420d006109,T 5 0x7185d90f17e728ef 92 0x2000000c00409000020001 102 0x100000080016843108401] (by decide +kernel)
private def s71 := R 7 [T 15 0x669762ac2d47498618e06893228c5baa63e42dd3509a94b1764c8b7146639c22a64d4e90c321e1865c8ab18e7289a8e5374b30c90e12126389e9252725048784e4a09355bc424b5aa616a55ca0ac2708e90b717a314a690f282728569ba598ab11d21249cbb23c0f6664a59c237418e708dd1e21992125a4e11ba3c57b344384688dd4d4384688cd3e49b 123 0x4000018408021 107 0x44400740585445] (by decide +kernel)
private def s72 := R 7 [T 16 0x1a426c536cc31ca88cd16e26c2dc668aeb1e5fda90c72a6e383448890e5e5bd0cb67d870d167421c2f478af2324950b719a3a4aa8688aa85c9a229b662aa2f21e8aa8a6ce814c14e052944941e976345875b41a434426c6909b14db306487a23a30cc48a62f23246967469446cc931ec3b2a19a2e47891b21a9d8a08a08b15f4f5 103 0x100400840802004001 107 0x10101113501d5141,T 5 0xca94e494206708c92d4324c3 107 0x100000000084080210201 115 0x8000004110f421891] (by decide +kernel)
private def s73 := R 6 [T 12 0xb7a9257543075af2292a795d52c316654b69813ac30d3119a9593f0b727e31c0b16256d0db58cbb99a2860fa2d53f35c4ac639860db52ca19d627ea7ad628629ea592b14f4fd65 121 0x20020481 126 0x12492296c03,T 4 0x658ef0e953c5855b 71 0x4000094080200100000000001 50 0x20069030408002000010004001] (by decide +kernel)
private def s74 := R 7 [T 14 0x17d048864b2a6a467c754d896a244bd95738468c9a9774755d1472be54c59d575942ba37c92ace5954d62458cb59250bdb162f6b3b1212238679cb52f6b28384b52f69e858d7b535810c49574748288291d192b286997b53433c6594d4d579 115 0x40c00802003 121 0x8008008450d4471,T 6 0x619a24ac2d4468c540c9a8ef 71 0x200000084080200120000000001 64 0x20000801a40c102000840004001] (by decide +kernel)
private def s75 := R 7 [T 10 0x3225d42c54b0fb4f45f85f93d0b6b125c4b4aee2fa3326395360415e3654b09eaf652cc71a637d8b38415e4c8fb18618e81829c61b0e3ed4b1a61e2544589be9885458b0bf1be1cc328b68e11be4eaa619e2f4708c531c2cc32cc52627886a4990996247c969434eb 115 0x1000c00802041 122 0x22028a2ae8233,T 5 0x3347087aac22eaa0931 121 0x1404020420081 125 0x10550d057] (by decide +kernel)
private def s76 := R 6 [T 11 0x224569731c62ba58c33474a7e1895e4ae866a82a5ac21792825754b2ea0a1ac258d4133474a922ba16a2c666a829e827c8e8f95f462c7d8ab60ca383e4c11b2335650a197a2d45d4c519aa0a9e31259555 119 0x94080205 97 0x400d0062048001] (by decide +kernel)
private def s77 := R 7 [T 12 0xc720a5d45d4b6a720c756cb28cb8e75b4b1af22b655c5e5632caa882ed9b17f11ac586394d56c33ccb58432d811750caaea18b58cb995f5f42fd6d4e46ec244d4b162c6ad86e8639b2bdac210310368d630e95ed5116d30e6dc7b905873bae3586e8e341c4faf23761cec597b604c3 121 0x400260020081 82 0x2168430084a000001,T 5 0x26a61ac62825ec62a120e94d54f 108 0x42840120001 107 0x110350195509] (by decide +kernel)
private def s78 := R 7 [T 11 0xd323c624990f61661768186d9a65686998229e5b8618b39a62a2c19be29e092194ad16e1a6608818d337c2ce55d892f25a49d0729822dc6f956c582ae398493041cc3285737c34c36cb71961626f84897b3048f1691d132abc93a2ad7d0c90b39922a5890990bb19e30ca91671ee64af2364f1 115 0x8040c00802001 113 0x10008450d447109,T 7 0x65d5336e63c4dd9311d212c3963 128 0x200c00401 97 0x1011011d4565511011] (by decide +kernel)
private def s79 := R 7 [T 16 0x36c7986d86253324a7991a19e3cc624678f35c4b294a0c0b7e6b4be971234604b08a3afa2d2b8aa60cb2b647c6b8e52fa9c8b9594bd1892ca54c5a9331a28289c8499d23cc59d1b3e42c25b91b14a23428c584b7161172434cb2365e8b794705f8bd16a2e4ba8d32de434bfac252d6733c7c85853f3cd41 102 0x8000001081004020001 97 0x420004000442d0062048001] (by decide +kernel)
private def s80 := R 7 [T 17 0xb49410c32821572d65a45d8d7414b38db00c3449d5e42ce889571414944ad43324604b6b1e12b2ce888b399628292ac626a16e29cb3a562ce604b193b36d4d0ba94d32c59ca1a224943446293229e50cb75f420aba8ba989105265430ae95f50c40c95a9e2ee2c56744432a624c917a505251554e599 92 0x420481002000001 85 0x100000810000440d20664d8000001,T 5 0xd330c34d091ea17e34ce1 71 0x5000084080200100000000001 50 0x22069030488002000010004001] (by decide +kernel)
private def s81 := R 7 [T 12 0x3741d2bd93f5dc38e6cc870e626c578b09535b430ea993f26a2f63786396e2d63db1627e5ed7738415e678f90c5af64d417ac08dd1115a4b0aa67085a5532f664a9e1615ec9f90d0b49552a2cd8cb94f34eb98cd96b31616e435612a25558754d27 123 0x4018008021 97 0x1011011d4d61111411,T 4 0x1575f4b2935 115 0x2000020840802001 64 0x20000801a40c112000900004081] (by decide +kernel)
private def s82 := R 7 [T 12 0xb38b30cd11120a534af4cc2c2504b515e3353f0b3aea15559d6908f17e14d5c5c705bb8e739b708b196b3ade34e59d3f04791626c65b0e638868a0aea584af8aaae2a5854ca693f0e761cbb1671764cc9f95e14e59ccd19534649450d6b14329ac3859cb095f554a6a660c916ec596b17632d3f31d81 112 0xc004010003 109 0x20004000043d4567501,T 7 0x32661cb7a9e0e115a74905306b1981 121 0x80200220420081 126 0x80282286823] (by decide +kernel)
private def s83 := R 7 [T 12 0x2f48e9351532dc19e53d4b17e0af19e2aaa7a9614a5f9822dd571751612aa1ae5554f52c52ca7a7a3dcf30b097514f55d4b1572fc5d4689614f4cb0b50a49612b43e4b54d43124ecad1b28e85a99216a709d21a21963a5610d156c3bca9a9e50511 113 0x2502008005 126 0x2006803] (by decide +kernel)
private def s84 := R 7 [T 11 0x37c55c156b49be668a195118a0c228c4697f62c2f457ccd1d2ca9d62ea16a5a4c31d6192594cd58c32437cc31d61f2324b299ab682fceb0b718a2aeb89512d2504af0c5a825accd0cd1b62c65f9be708a89490e92eab486b45ed9f3345f9835054f 121 0x40020422081 120 0x240a48a1a08c1] (by decide +kernel)
private def s85 := R 7 [T 11 0x3442d468a6a09f4d41f4309ca1d263a0a1a231cc91432a218a50ca88e22140c959cae8f62152508495531c5c9960ee0d213a2acc9282b385793e5b97a2a231c688c79ca1a22f4639512daaea2209f16232450cab3a450cb6a4a1565b431d5144411159cab2dcf9 107 0x1000084080200401 113 0x400040444d417545] (by decide +kernel)
private def s86 := R 7 [T 14 0x2ca5a42664144fb3e63cbfaee17e33d630b72ce58c5c90519a345811055b42fe9285758b2fe9e823d8f2fe18e5f8af56c19e5fd5d50c17e928474bf4cc5a85fd770b52c48e9a2b39c232e6149e82bcc9344f10e52927482c4c31491a26486c8dd384394668af36cf5 107 0x84080200001 115 0x1110101113505d55,T 6 0x16f0c73e42c2708cf19286863863b565bd53 101 0x1006002008000001 109 0x1011011d4165511] (by decide +kernel)
private def s87 := R 7 [T 11 0xa796f0db14f28c53d7d2de62cab051ab653caa93a30628c7b8db43453c5549d14f14f2ac4eafa5bcc10b313a5bc60d0d2a614f434b79532b427abe89e89eb165bc9d1831b64f50d32c26abe8bc89aafa5bc9d2a660aae2fa5bca981464dab626aa792b5ac40c2757d09d102b785b53d306415535fc17d4f52b624df 115 0x40800902001 116 0x4010821a08c21,T 7 0xb92be56c6685844ccbf1aeb397316156d0f 109 0x100000061020080009 117 0x20000010003d09631] (by decide +kernel)
private def s88 := R 7 [T 11 0xb59470bf55d8b18b29656ca9878aae8e8a995728e7587095d24a1c253aee0e719e37cc519217a3c4584c54743145e845861324eb02a4e71be628f1192528748df1c62fa584a99a666875c75c6b1a6b49613854f 121 0x200030020085 126 0x28a2ae823,T 8 0x55c3958932e6ccc51055b415a4f4db1a25b935 123 0x100000408408025 113 0x100100540d006245] (by decide +kernel)
private def s89 := R 7 [T 16 0x6e8e106395e16a4d98b1d629a23aa097e29d73064a9252ca08a59412fc53afe0b516e708dd1be1533846e8df2fc5249b56c36662d4928252c708a0a625b4e30e11ba18e16a4146f8cf2e662c1cc3775c4283355320631c6b0c72f6aa97e36e16abd86ea064d86f94e0c93e4a495d38d4f 121 0x40000020120085 119 0x114515341181,T 6 0x2dea883dd6f2f6ae874aae19a3a55f 113 0x103402008101 119 0x42109043401a3] (by decide +kernel)
private def s90 := R 7 [T 12 0x15215e7091d09a98e5eca9a4e688849ba0c70b522c35b16316a5831caf56cbf09eb160f5116c597b2d6b394e2b652c55c639062fc54c5b8b528e4f4a753c31c8494f1ea8f852c2d48893956d8f0fbab6bd8bdace4fcd7 115 0x1840802001 77 0x11001d016551101111001,T 6 0x5596a304304579b634452c2f45aa223a4d3 119 0x84080221 97 0x4000442d0062148421] (by decide +kernel)
private def s91 := R 7 [T 11 0x3169e8b486f98754467c5b5692f6aea5636e326494a696b40c40caeaf631a5ed3f1874ad4f09296a12e192828ad63440c958db67c4ac424db5a55b06d8df6bc2563788370c5ec2d8424bd15a368818951ae56cb534c256b498d61d43 71 0x10000004080080214000000000001 64 0x200008a3a48c102000000000001,T 7 0x4e4748b9072a2253474afa16a4f46dade2725ad8b 123 0x4000408409021 115 0x401103401891] (by decide +kernel)
private def s92 := R 7 [T 18 0x1944ea9ac087096d5c459cb695b2aaa88bd8bf26629a33d5705ea86554a89571a42aa558aaae233ca69f2bc817a554608cd1a429a2062f5c742a7845b11e30c88b5217a385c9332b08e096d26abc815adc8d23e4408e1544b90ef1c233ca68a6b5272429a5285d1c20bf68cc39336e571099ac2cc8349711c2a88528695e4a905e8e117b5358115519e2f45ed4d5e42b4678bd1c21575e54d544c9 104 0xc04401000021 108 0x20001a10c0201,T 4 0x11618257899976212384c7 95 0x1000084080200140001 116 0x40881a00c01] (by decide +kernel)
private def s93 := R 7 [T 12 0x5c4c920a1f254c6247c9536040d2c48b89f234e65cc38658960ae2dc9b54ca0b16708528dd0cf1926682dcc91e64a8e90e12fd090b716b5241e6cb9d75543a5670db09d3a4554cd50d1d0a593d254474709d22da6687097e4154f 99 0x1008408020004001 107 0x1113505d1101,T 5 0x59c59cd71673bc5cd1f05d9865cd37 109 0x40000000060120080009 117 0x8021000011002d08621] (by decide +kernel)
private def s94 := R 7 [T 12 0x3b85f11e1c21bca58d36bc34c30ca98de2bc47afe19a40c828539c2b786057f30a5b55f0db31e0a75a488ade30e15e69afe0db2bc618539d6afa8616b4acc58c5b5e0f51bc478af5fcb79962627d82f4cd146414196558fb2be748648cd1967585a498aea64442498b06414d3083256314748a7169262554cb3854f 121 0x40120020081 95 0x14115341181111001,T 5 0x14324a5d5410e30b935d11 94 0x2010108100402000001 97 0x1000440d026b048061] (by decide +kernel)
private def s95 := R 7 [T 12 0x2a4d10d731c1ae638d127c31c2c2688c74142d4788bf1ae8e96e14f57c5495116d2a24f821463aa22a4930f52c60c117e2d45c8c757ca6a9e5b9f214d53c9d89c8f9694c48b185a59753ca911d2c6302a7aa208895e474668b953c5553b57cbd0cb9892dc6c4a7aa214d2d2a793b57cc9 113 0x40000006012008001 109 0x40d4461509,T 8 0x2b621a43c435a910d664a90b72e46c8e9 112 0x4c804010003 100 0x1a00d220201] (by decide +kernel)
private def s96 := R 7 [T 12 0x35c4c89e94b4442ad4308d1261ae559d227a2fcf30b6a9650d1b18b2c246c14e2bcc51b21e646cd719e468638b316e33c5a4c09711142cc678b708433c8d54c286638d93e44fd1d61c16d56d3904511a624a9a7a4fc0a62ac6b95b6ecc78f550d95 90 0x1081004020400001 97 0x204081420d0060040081,T 5 0x57c312b6aa62daa8955 112 0x2004604010081 97 0x207081400d0060040081] (by decide +kernel)
private def s97 := R 7 [T 12 0x890cf1c2414394678f12925e45d67471438421092175750351551242eb1220a3622e824b1219a315752dc674175750aa86a1b6334490bac49961123d49e89e8f57645e5ef09e9ca32c6d94a16e3c4790ec99d544196a5882b3a20ad8af220aa49a22da3847a8709495d43845e9b64f58113d55499 97 0x10021020080400001 86 0x4010042106c030060000401,T 6 0x70b2a2663853b0e167c3125c4c91f23856d 113 0x400002102008205 126 0x20002206803] (by decide +kernel)
private def s98 := R 7 [T 12 0x1862dc8f0e62740af18eb093d1b12f2aab165f8478f109d0c53c57b06491e27478a6a0c942470851986868688c91b27c887aa60bf2d254c9e8a5b16604e10bc9a3165654d10bf18a5a96b186938b89352f68e84023a9a924a5f57b14d5bd0931d5b 77 0x6102008004000000001 93 0x4011005d01655114101,T 6 0x1731862dc3855b0a39c28f82dc70a7658d67 111 0x18048020001 99 0x3485a54c521] (by decide +kernel)
private def s99 := R 7 [T 15 0x7f30ea78a793e9a8ab8c318a4ecb38b3949124168448c90c52649d1e20bcace54c9a8fe61c6b9725e821eb893e2363c4cf3442ce8d9531791ea5c9ca0a50e92c4cf0cf17e7085ac5b8b52f24c8b92f50d04f97e1c93be3f8d753cc7 101 0x2502008010001 113 0x400d007545,T 6 0x2fe5b52527a2daa195b 100 0x30000c004010200001 109 0x2000d0060101] (by decide +kernel)
private def s100 := R 7 [T 13 0x9b90f2362463751f20e20e47c5cd5b10d0cf19251ccc9a9312bd93f50cf704d8a6996a0859c9c96e57ca894334448c555030f750ca711f4ccf90cb2e65ac8d9332b60ab11a325031eea19be1962b63e8ad8c218a32d2526637cf3 109 0x60020080001 107 0x8400004000b42189421,T 4 0x2342d474aca29628d41 103 0x10000840802010011 97 0x442d026b048021] (by decide +kernel)
private def s101 := R 7 [T 11 0x28e2daab9672be31218a57d672f45b42f4a5ae229ebd8598ab196b39a21be1465d89e8b1ace574bd96629e999ca183326598748afb862a2e998330c3a25f4b317632c75ac6958425331fb0e618a3645701f0ae1a23247377cda899b323225ed8b2cc558bd96d32d3f 115 0x40800812021 113 0x6410d006101,T 5 0xf90d11f2bd8bd9814d43c53f 107 0x40180080210001 97 0x1011011d4d61111011] (by decide +kernel)
private def s102 := R 7 [T 13 0x21a16b62cc09092c6b085b4c0854caf98634462b163465056358458d3d0b4b1658d553bc58c2ec55b160ab176c59632cc344629deb385357b13554ca58a9868cc35ed81030cd12ac57ca99362ec5d4648f916aa5b1619f2d4b485a8c918a3e57b58d37 112 0xc004030009 109 0x4010003d0061111,T 7 0x5a5776b457cf90e162418e5e5774443dd65 97 0x2000821020080400001 115 0x8001003401803] (by decide +kernel)
private def s103 := R 7 [T 11 0x5442d49998215316a4d96b31c2acbf15132c15f2e460aaa59c545434745445458115f67c2a2558b7126c58a1a3a1512ac6596b5dc544a3ada6686591d0bf0ab32cb910f2d22d4cd58c156d589a95132c5a422d5f2a2c58a895f5ad4f 111 0x18008062001 100 0x20003a00c2bf609,T 6 0x558b91e21d23cce30f32fc3ccd7 123 0x14000408408021 115 0x401103501891] (by decide +kernel)
private def s104 := R 7 [T 16 0xab93b2962965fafe32c7d8ef18b1f652c99939171535550b18ae9632cd7f18b2fe658ef1f69e8749392da22243c7496b29a604b6877aee206b19c20e952c65d4d4743e64f8f996629a81874874a9a4e4db4ec1969a8d11b65750913b49d5b084ab62125b54b0ef58d1f 115 0x100000000840802001 64 0x9028000801a40c102000800004001,T 6 0x62ca9132c48729112c26c8e9 112 0x40004604010081 97 0x204081400d0060040081] (by decide +kernel)
private def s105 := R 7 [T 12 0x29c689413946e85e4991732f2654a73a4b30a19ca384c31550869c21a72e45dcad957434f92ec146444f91d23d4b306294d1ba7290d30cd7058c9eaf62e4e504ccd72e456cab3e408d1366b9f23940bd2eeaa957624b89413850d088aaa56d3f32c16f26e5985597632cf90a19562e49b9ca0cf1f25d862caf9333e44dd0519e598c354cdf 128 0x20c00481 109 0x1d0565151,T 7 0x14d2ca56d6f2ee55c6055f 123 0x4488408021 115 0x10000001103401891] (by decide +kernel)
private def s106 := R 7 [T 11 0x1731b20a620d530c716a365232c607f48ca99360430360bd5b15b1ac3f8629ee51814a628df2ac2d243466ba663a0607f086cb854c6b6ac48c5bab66586048882888520d7319b09d29ad994630264cc5a061562dd6308114a142888b754cbb 112 0x8000c024010081 103 0x204003401844441,T 8 0x2a48f0eb29e428c49412b4624c1196648e1 113 0x2102408201 115 0x1103401911] (by decide +kernel)
private def s107 := R 7 [T 13 0x5a451ade3862955706b4e18c61e452a1a3c4eb09d08f5bc789a62de5ec7581e251ade08f5bc789a63ad4702bcb58c51466d8579d23ad0d05b12e28ce30c91b62c49e85f94625c759e233e4f55355ccf 121 0x1030020081 111 0x1011474159011,T 7 0x2960a89925486498ea98708a09929f8e5 113 0x6002008601 109 0x41d4561501] (by decide +kernel)
private def s108 := R 7 [T 12 0x5d834d9f0d31beba9620ab9062aa558d32dc20cb98d31566f84d9b71ad30667d970a11ba3bc65aee236a395725c2aeba93e66812e9999a2664d4bb13334c584b53a455c20c6e8d32dc7786994e14e106628b337cdb 112 0x200004084010201 95 0x1014114341198000001,T 5 0x654316b0a823e45bd4d 109 0x821420082001 107 0x1103501d5501] (by decide +kernel)
private def s109 := R 7 [T 15 0x5453529a1652ce5e4cb17e31c6f82d2b98ad10251ccd172a79630f71be9d82e54f27658837cb39472ee58ccd2765b81222d6639695445a57b53c2d2d488b31eb18288c19a721c5ccc59072accaada14b3345bcb18bb3946ea7661a220554c708d32cb953c5542dc52caa956b69630b988115a55a9e6682fcdf4ecf9 116 0xc00403001 100 0x3a00c2ab201,T 5 0x2bd431432c25a8b094329c584d1 102 0x2000000001081014020001 97 0x20004000442d0062048001] (by decide +kernel)
private def s110 := R 7 [T 12 0xcb90d07b56c678559051a63b8e990d2b633c6b14b1d23343a4b50ad1d23d4c91a615d3150523c3345686090d3147a9060d34142c2bc87113a324e92965381ac4aa963a4524aea0a334e31731b35fcc78608a75ec2c4da98169c314708d36dc02c21a030c156c75b0e153214aa8d365cbf 99 0x10100008048020400001 119 0x10114515341191,T 6 0x5b493836cbb1a68e90906795223426a5d98a274e1 64 0x10000004204010018000000000001 99 0x400010034818204001] (by decide +kernel)
private def s111 := R 7 [T 11 0x598b70a996125c2acb090d0972e4af09f12e878a990d09112e5594e1420a167cda8aa62454d470d125cb732c14a2c4ab0b31426689d98a0a5142334ab031a8e4d4b932cdf14f11f29ea984088f2aa4f4b3ade2d28689c8a9584cf 112 0xc004030005 97 0x1d00615d1001,T 5 0x6256d2b61811716ccb31714cd67 115 0x48800812021 113 0x4410d006101] (by decide +kernel)
private def s112 := R 7 [T 10 0x1b22f56b074ad6ae95707199ab28be8ae96d5dc584b6abe15f2dabc98716d575711872ba192305795954b16d30619b0df2ac73ad215639d612dab58cc9813421cebc83a5692c25b5bf16160d5f0c10c11b24a8b093e105324668d9182638a95954f 121 0x34028081 119 0x63149043401a1,T 4 0x24a2e25e55b05b99238555 113 0x506002008401 109 0x43d4563501] (by decide +kernel)
private def s113 := R 7 [T 13 0x10519226a272be9712c4236494749c23cc828a1a223257713519220a324451351a43247b0c927c3249a91a2fa4d4b16fc1d2a5888a8e4d59b1111351032924d56b32a5e4a707d0deae82a4f3081992384e92365a82e4749c25c488a4a2227db121722c48893520a32565 107 0x8000000084080210001 97 0x10442d086a440001,T 12 0x5fcd995b30ea99032f6688bd0993945ad710b0afe57d5d 112 0x100000040004204010801 107 0x108000014910b42189101] (by decide +kernel)
private def s114 := R 7 [T 12 0x2ea518478b72c48283e45e94e2565b99a1562bc53ace2ce162414668828cd14dc90b912b23e23cd113629cab0b39462c43450519ace83358109b62c9dab66982a630c8731e11a64ada146335812766788282b6c897531ca316d59cd7 112 0x2004204810001 101 0x440d00664d001,T 8 0x4d46995a3ca6e44298d26a5b85d8d332c36cc1 113 0x20103002008005 116 0x108a1a88e21] (by decide +kernel)
private def s115 := R 7 [T 12 0x2d664c5fcc9c025689eb3a212ba98916733a5d4c48ce97510959ca795a3cd570b395b4eca78c49c23d45c4c4a129288e8e124e0d9664bc96953d1109eac62b69d82fcadada2d6b193b384848a09ea9c8aa957169272ad88496953ce9 64 0x800000004204010008000000000001 99 0x20400010034818204001,T 5 0xa0ac256c9e8a68bd2823854f 119 0x400000000180480205 109 0x8020080010042000d2168101] (by decide +kernel)
private def s116 := R 7 [T 12 0x27a23a4d4cb0baa3a292a69ae13935c8491d36cc10a68d21644e4c10a51e4294a9060a3a534993144442c5b90c160c304698b15c45f48e9322d24254d3444d4dd09a9d13ca528518c14745f5810b52728497a099152cc85e8ef16a2a5690a962459d091354e4e1 78 0x4000001081004002000000001 64 0x20000801a40c112000800000001,T 8 0xae9555e4c49690cd5054314329e52d1b 92 0x420401148000001 97 0x400d0060048001] (by decide +kernel)
private def s117 := R 7 [T 13 0xa783882e8716744286d98b32e192b3b1218618628c4e8b5324ad0a997e53c56cb8a7e65aae0a79522a6539922f4688325670d153cad96e1552f453cd132c53cad864ace56a9a1a22d25e85e9c292830cbd0a513a0d62046197a2b4d1135375390c3196324e9 113 0x102002008005 121 0x550d4571,T 4 0x34c5486e97616129c9d 109 0x21420080089 107 0x1103501dd501] (by decide +kernel)
private def s118 := R 7 [T 10 0x18f2fe57c44474aa220a6455d2ca17155c3047d8bd54467c6faba35629d5f15f2a255d8b2742be698dd18719d30e5c55d13d57c5c5570dd544811872be2e2254d315d2ca57cd90c3aba544e923d6f 121 0x1034020081 113 0x10842410d0068c1,T 6 0x1391d2a58b1a8e54458d4d 115 0x8000000000850802001 78 0x2048a0102006903040800200001] (by decide +kernel)
private def s119 := R 6 [T 10 0x18e34d4728230a62cb6a622222222954327e2d2a3814a5d9b231460a624a85186292aba8594a8b162a2c296d18b2da958ab99730a5b531059b5e67480c4b8cb62c3046598ab08718f51611eac58c4b2e17a30d735554b 119 0x4000090080205 102 0x24012086813004001] (by decide +kernel)
private def s120 := R 7 [T 13 0xaf18e14e2fc678c70bb9472ae578cf185256584a718e47a7211a314728578c72142bc5386488331c7b0a71572bc3025f8d31926391e928668a91b21052d2554651952d22e4d114726c5352b0b9584af0558b92bc4597e33c07e364a395620c828dd31ccb 109 0x21420080009 91 0x1103501dd7010001] (by decide +kernel)
private def s121 := R 6 [T 10 0x11d11d1111d2d196f172be8d68f923aaf864ca19d20fa18453aeaa982fd110a737263cd5aea0e22742298f3a57716f1b52aa2ded691a07f1ae3d86966c46cb7a3a31a26c29cc754d4d 112 0x100080004204010081 97 0x808080400d0060040001] (by decide +kernel)
private def s122 := R 7 [T 13 0x638f71513e463d0319f3225d4ef1692f2ae87481d2df86696114acd8b68cf69cc74ac3ec748cd3bc264bc96940c5a4bc8608cd1c2a89f2be8748bd0bc9ae8183a5692a25e4f90cf19735a294c74ac2ea668638cd3a4ef5dc19a3a4c71ee2d2818334c71ee7c87b94b5256b 121 0x400020320081 126 0x229268a2a6833] (by decide +kernel)
private def s123 := R 7 [T 16 0x35a5043d5530e12ae2d4a893d296334889410a59a2a18b729c22246da303b0d614dd30a08cd1ea52d8f16e59c63b762d2324bca86478db87706b3ae60c8b0a72ae4f8a098e3367cc66c6b0d167d5326c2d4324ad24a4448304f8bd1a25c8f123654ccb 103 0x100000010000840802000001 107 0x101113505d5141] (by decide +kernel)
private def s124 := R 7 [T 14 0x13d50cb99530910af5a450ca98f331c3864887285fb8679cc70770ca26d9f21e4cb0e15f2c2b98cd85f11f21e1cc43c5f62c14c21e2dc5f0963b886ac2cf8878ef23e4daa63cc51ca8a3632614628eb999343c7b8ef1e6ad83bca331a18732aa99ad2ceb48c750cdf 109 0x800000000060020080009 97 0x31000011022d0862100081] (by decide +kernel)
private def s125 := R 7 [T 13 0x46c434a30b398750cd78a197363c9f18f11b26637e14c99b3e196d788db1eb383b6b3b3e1eac7a865ccaf07f12e31c31e2989db7e4cd6706f2662dadf9af0a363d8b2e65f82ce5e8d146c2ce5e8f91a25c8f121abf88d8f1172434cf 107 0x84080200401 115 0x1110101113505d51] (by decide +kernel)
private def s126 := R 7 [T 15 0x6983accb17b1462d45dcad9732e2848eb186698588911526b84884892e34cdb2f42ae9c95d051a72624bd0adaf21326256d4d4265710c4a6224484a82628bd8b50bf1967585f8b535c6d99a1b15e42624cb124e4dd0b515a3345b57d0b15942a45a8ad4d4e9 121 0x1020022085 100 0x200008a3a08c102001] (by decide +kernel)
private def s127 := R 7 [T 12 0x1862ae5acaf864b2615f624ce96b58cb30c19572c65d8af0a89666f86186496675a560af2cc758c33442c65d8eb0cf18a37cb339427c2ed5f0c50eb54456d5f37cdb0c51892f42b652d712c42f452aca16552c74983074b2a4086d9832963a449155274c90bfaa22fe53d7b53503 115 0x50800812001 113 0x2410d006101] (by decide +kernel)
private def s128 := R 7 [T 14 0x16a544c917a2a282861a9a1722d4b08bb186ab835a6698317e5d52b0c75746b4b2941336b38b382ecadad2604b09c2302af96d54d1109e8bf2f457cc3151384504a8992928d385f93d29c2f2828a499aab84f8708ae29c3849759c639960cd2f46185445a9251b2528dd186334c930418e3ac5c8d732466c31d53384e9 113 0x40002102408001 115 0x1103401991] (by decide +kernel)
private def s129 := R 6 [T 9 0x4d4b91a61625389a91d1626388e8b12fc2861cabe962534162a7858ada65535135474cf0b29621ca5254d23a2ee2d6639574d4c304090d0771366d93529c4d4970a5a1a4ac9a97e0ab3146e8cd15129a4e8b531ce1 116 0x428401003 100 0x881a80da88083] (by decide +kernel)
private def s130 := R 6 [T 11 0x2caa395717713929a33e9d88ea96ab8bf98b2daa3a560cf27632e634e10e12f4b8a96276ae89c8cf97f4ec4f86b13b1c2c4aae109494425391093a5470578d34ecb18bc9ea3ac2f50953567 115 0x8000000000840802001 78 0x2048a0102026903040800200001] (by decide +kernel)
private def s131 := R 7 [T 15 0xea9522f25e8b19de31e31e29ef495214f2a5d517729e5ea560ef1b6b48a90ef3a47a8c49822f42447a9b2ae8c19772d62562ec818ef15f36df30d0be67f55d06d99aea81e4698e93146083a59d3345ebd23122be8e85d8b71a62f56329e3ac8f0c11b2162504c499a558a7a360678a3334759895dcb18d298d53c815240e15dd330d958d71 121 0x80200020420081 126 0x80292286823,T 7 0xbd0a89731828e94f33c524a08ab8e9474db 120 0x42840121 107 0x11035019550b] (by decide +kernel)
private def s132 := R 7 [T 12 0x1823c43e43d965324a523a424524cd12b26a296a489590d2926689aa12748b096f2ae52c7c8474d99973145b95f52450cafaba16f5e4a09614d4d90628fe61c2d2588c53a43e4a499a12b2847489a97e649d632a28c28c870e62de4cc8d94b2bc6549e855ad2758b48a3424d3 99 0x100008408020400001 103 0x101113505911211,T 5 0x1531523725c8534b723644569 52 0x4204010081010000000000001 97 0x4081402d0068040001] (by decide +kernel)
private def s133 := R 7 [T 14 0x34e64cbfa8e1f2a59330f953c4745e93505c8e52d2638a594e2bd8b15114b5045e9352ca8682d26d8b119a52cc714e2bda70bd3c426a594cf0cf1724d48e9652f56150c5e416d4d45b543136649790c317a2da9ab6a6386d89a99e1a25ea1a19a3d46d8c31632f5610bd19278aae1a736a638b914158539 86 0x10a10040080000001 81 0x2000440d40654c04100001,T 6 0x2aa52429aa493d62c1a67c8c756c14262caa9f231d4f 95 0x10008048020c000001 107 0x14515341180001] (by decide +kernel)
private def s134 := R 7 [T 13 0x26c8d1062fccd18a17e6c8638f52c635cf90bf18a18143440aa614a2dc9a89aa1a19a31481584334658d72745c812d8b05ab164389b1ae639c20b70f632ce10d9474bd0f523a0815844e862c7310e639c235ce70a99c258d05 89 0x16002008040000001 93 0x10001d05611110011,T 6 0xc929a638cf05ba124c4db0f118e196425890f1214eb 82 0x200180100408000002001 111 0x1451574119111] (by decide +kernel)
private def s135 := R 7 [T 16 0x4183791e26d4f26e282598b70479a22d410d3441bc3e8b5132508b918a418a98cd2ca314a68a31761ec8f53c1ec17a324c596a264830832ad1f048c7d1a21925a89953c9b1412ccc708f09b0c723d4f0c70c723c614b09322dd1f05e94116e8f9666184b85a54729a52ca08a3a9e30caf0559a20de18a4ca9e504c71672dccb 112 0xc024030001 103 0x3401856d51,T 12 0x16e2d4a48dd1b2c497d32470821ac497d32470aa60e321aaf9533e44c511 111 0x100080c008020401 115 0x145157411901] (by decide +kernel)
private def s136 := R 7 [T 12 0x18e19a305572362a226a17e5b97a14d2dc4c8ad196628cd3ac59c524b10c12549e9e2292162b294126a444dd1570b7152314a8a5616f2c2604c754ca48314568b13ac5d9570a1b0e55cc74d4e90959532ba435430cb4d4d9 103 0x10000840802400001 107 0x10111350595101,T 6 0x1352921623a482a7e2cc4ccdb 107 0x85080206001 115 0x1103501911] (by decide +kernel)
private def s137 := R 7 [T 12 0x3d8588ae1ba504629672dc618498b71862783147184f83ccf94b1bc4f48295e1336ecb3871b3e1c6a591e266504538e328e1bc3185889915cbf0708c93a429c419624f42b45b99a15a3a488a0a1d24441623355f2a28d8a89612d25e5430e9162334b777c69 99 0x100008408020040001 63 0x100000000101113505d510110000400801,T 6 0x5d426c758af36c262a994929a5f85f8b52223e53d 83 0x1000000c0080204010000001 115 0x111145157411901] (by decide +kernel)
private def s138 := R 7 [T 13 0x2645695665828ca515a5b85a52527229e8d97e15613a27c28cab34c24e558b738c6b9820b717e6c815546c99156b382aa8d96f2a65f49915528255a9669821d6717e156a59965a8b896914929e52d1b0c150c2acaf9954e4d116f2fa54c29c9994f46ccd 119 0x84080229 92 0x801a00c00900021,T 5 0x7f52c474b796328c17a7089aa3a424c7 77 0x6142008004000000001 93 0x4011001d01655114101] (by decide +kernel)
private def s139 := R 7 [T 10 0x7095f54cb394e18154cb71ce1352dac08534e12be5b5691675e4434b3ac29982aab4961384b695f1432be1c25b59b1533364d8a9886b562dacd97618b336b39852a665b0e63863cd19f2434585351330db8af22c584bb66c5e56b59d57 113 0x40006002008001 109 0x1000041d4567501,T 5 0x28629e59ccd18229e59cbf 111 0x418008062001 100 0x3a00c2bf609] (by decide +kernel)
private def s140 := R 7 [T 14 0x2d4b39462c453d3d0a30a359c9e8608a91d6ba9960f92069e8a3a5647c6c4c98b4aea256b5a9e798b38266b8ada58cc30d13ac938c49992d2708b498328e5ac2dd4153d110eb9910cb1823d55d2b6554a8ae214f3247cb2a444212648c56241a2ca8f5505250c92221828e87c92b384e9 115 0x840802001 99 0x81020480010034818204001,T 11 0x6888f16b2ba2f4688cd1b63746ca1a15eb78b389595e3acf1 103 0x100040840802400001 107 0x1010111350195141] (by decide +kernel)
private def s141 := R 7 [T 13 0x5a8c496f2aa608a31a634e65452d7119eb68b39751031ee3a54b27a4d434c7b90321ec58818d360434d770ab9ca43c6990358ce11572722ae5849c96a2a428cc10c9167534709a63dcf50f70c11d28f8fb1960db2d65985e996b38b78f756d09 71 0x4000084080200100000000001 50 0x200022069030488002000010004001,T 7 0x1050a1166648829d21be3a4cd1053145dca58a518a334e1 99 0x20000000001000d008020400001 119 0x100042149043401a3] (by decide +kernel)
private def s142 := R 7 [T 10 0x18f2ee5bc53c584a8ade2c25f4b7b1e16f4243a54f5ec15631d8b10914e53d6f6b5030c70d312e31d7b206778c19bf0db20ac78c0abe18e40d4f11d2c63d4a7adeae8bb8c795f2eeb08c79c617a33c649812ee58d6f1813c549 121 0x200020020481 126 0xa69aaa6803] (by decide +kernel)
private def s143 := R 7 [T 11 0x6696727a2821259d1e338a176108a08ba1f224aea1f21f22e8492eac482a4e10b8a925a45497ab0853caf98e1921726197e1f22ea5e94e3d82e24ecbf27a5d4504b2ac25e8af8a798e35c5f99217e708e217a16a344c90b91ea324729f238485 113 0x2502008001 86 0x2006c03aa60008421,T 7 0xef0a516e5ad5327e4d4344c9 123 0x4018008221 97 0x1011011d4561111011] (by decide +kernel)
private def s144 := R 7 [T 12 0x4889f98e17226d572f63ac0b22a5991ca15e7c9491f452ca19490e11ba38c524eb5ac1513e454a862566153927e20a32549654a71612362b42ac708c93a450ca4ad61f2525871891d2ca96a20a1d6889f634218a2d4b0b121ca889651895c525 102 0x100000001081004200001 97 0x10442d0862440481,T 13 0xcb05ac6194117a4d5a71356d4c70cd54cb7aae26a74939 110 0x10a10048001 107 0x110350195501] (by decide +kernel)
private def s145 := R 6 [T 9 0x18b3442acc53bc5845a50d08b54c9b8ab29c15630cd10c329c7485598a4785acbd9a21766e8ef0c9314830c19636ac6acdd9762ea584b196962c504b2a9618631c648c55ec9b 112 0x8000c004030009 109 0x10003d0061111] (by decide +kernel)
private def s146 := R 7 [T 13 0x3cc8d88390f2361ee43c8d8fa23653ad61692ca5c4b10a91d210f624b93848885289d3e443c2144e98e64a4a2220cd3e43145c8e94d4888c922c52d2514ebc82e535077b126549a9c213d26a384dc989332549795c48885f4668c118e7991f21e64a6607b91b2bc3e4c1294192b88e1274384c5111334d1 107 0x8000000180080200005 97 0x10002d0862100001,T 6 0x555092c617a385310c49c2b694f 119 0x100480088205 126 0x2822a6823] (by decide +kernel)
private def s147 := R 7 [T 12 0x8d94d14d5443868148f0f229ac08a6a7eb088eb221612a2628b51712c25485358109916ab0972d4850d112c2147286e19811614fcaa9321ad444b89612a45c4b0912cc8cc8a6ae23864fc4fda9332b09b220a286c0851d43544f9 112 0x4000004204010081 97 0x80008004081400d0060040081,T 9 0xd93d43e4698c90b11f2578d93848eace0c3282728af1823658b 128 0x420401 99 0x101113501d550111] (by decide +kernel)
private def s148 := R 7 [T 13 0xa68a1a224e49286d9d214e25c4d55729a2ce6589ea224e4928e90c3a8657ca985e8c959d810a89552e65c4569251965e8c9186c59d624a3a430c50c99a2208f222668db4942bab39962664fce962c2868885aa4a186658e9604e1 113 0x2102408001 115 0x80010001103401991,T 9 0x1822e4999611753064a88e8e13a44ac658ab2fc8293d 91 0x10100840802000400001 99 0x1113505d110101] (by decide +kernel)
private def s149 := R 7 [T 15 0xbd14323e7c85e9a25249582ea625431bb3fa695612725b84fd432b659c4f4fb44450cca8d111f30c7d95a2726242b4b949450d1b36c2dc5691b24a444e51ba143504929e60b50ab29c21c559867c8538c3324e9 102 0x2000000001081004200001 107 0x8000004110b42189121,T 8 0xa195b0b915b5bcbe8f113f31d771231e641c31d0362c40d63 100 0x100c004010400201 117 0x10002d08601] (by decide +kernel)
private def s150 := R 7 [T 11 0xb68b51becc9a316d63c68c6358f05110a6f4c74d43e4e50c943431c31d990c768c5b58f031b4611618d8f0b56dc2d429d9f2ae6dc605ab31d350f93942d264a1ab58c29a331e0c92946b8c30e93853521a3954b 113 0x40006002008401 109 0x10110043d4563501,T 7 0x2cabc9910cdb1e654b297d5a54f 119 0x8000000000180880205 109 0x8000080010042000d2168101] (by decide +kernel)
private def s151 := R 7 [T 16 0x52c17eef9cd10965c7c44e60f32ec28f50bfa764d44d5392962724454115d535fb18515a2fc7a8ea1a21865f8f56fc36ca593528226a9c94d2c55b0e12e244458d4d55432e56d3b2123d52504cada1d29d9271413d4324659c29e8c08a695e27a324a514d1d28e86d8dd1a232d090659a24f4e11393d567 78 0x200000001081004002000000001 64 0x1028000801a40c102000800000001,T 6 0x1812d213a2f45aa722868d925 104 0x420401108101 97 0x4081402d0060040001] (by decide +kernel)
private def s152 := R 7 [T 10 0x1eebc858d571512f2b794756c2c6ab8ada8e2763d53f4ac58c9f8b1aae3dd492c21d61763945ed794ec32abc8a58af0b72ea5bcc9624f51791b22bac4a3a312524624b705895a2f4d30d75ec9aa12b385d4c8946149302ba9912c41ae518b159d4f 115 0x8000840802021 113 0x400d006009,T 5 0x15ebb850c9caee27261c32cc35b4f9 102 0x10a1004000081 107 0x1103501dd521] (by decide +kernel)
private def s153 := R 7 [T 11 0x23e0d75845351f48c2ae5ed1f09732c366bd899196b9a960afa824f49cb0a28e534a5ae219f2e630d4108f51c9e8b896108d5e54d5ec2cc5bd734fc26c5f58532e21a3c4d14d55b 109 0x60020884001 117 0x10110000d04615,T 9 0x1393ac70b162d25251d12b18e1332e463b165f47896f60452563 97 0x240021020080400001 115 0x10001003401803] (by decide +kernel)
private def s154 := R 7 [T 15 0xbf0c1534335e90a09964cc30470a9a0c1534a0bfa29a594a08a793928270bd25489388e9b526608297620a33c91b0e31ccb9773346c8e1535d507094f27247cc496d3346286692a2a5e92044946c8bca9a5f4a08ec9c317d39ccb8be97629a52baa11f5f4499230cf2724089e94afe86b81a8c0912668e17a4bd 119 0x400200000180080205 109 0x8020080010042001d2168101,T 8 0x1551b2334609a71971c25ec27d5f64c9296b 121 0x14000a0420081 122 0x2822868231] (by decide +kernel)
private def s155 := R 7 [T 12 0x186322588ab9df3a2bb87d8e9624b285a4649ce3ac2d258965384264649be0c52be588cd2a22e650ce119274afa0e92c43a4c30fb1d232d890cb595a70668df2d2be8ca8d6b12648bd0658695a45a4c8aba544e10e9415b515d2a20c8aba544b291e16d624d69651bd7f0a5afe2cad795e1831d2c496557c1b2ae9572a2594df16553d8b 99 0x1000d008020400001 119 0x20000100042149043401a3,T 8 0xa89391866084a992149304254c935c52ccf17520a1823c4628c952ce7 82 0x2001100102408000000001 117 0x10452d00601] (by decide +kernel)
private def s156 := R 7 [T 11 0x3e461839463b1213b3256513e3e4618325892ca3e4850c71973169f9571ed251752ae52c5f8a587315725c4fcd318e6489d98123a5e899899b022869d90936c52c5b49d86f11e6d863a7a618a585a8bd2a2ab8af33cc1 107 0x100000084080200001 91 0x1113705957000001,T 7 0x14116e50ca58a5aa608b62c5856b19652d3f14116e374e5 113 0x6002008201 109 0x41d4565501] (by decide +kernel)
private def s157 := R 7 [T 12 0x2962dea894705a58b2fc5bd071deaa84cc4ccb1956c585ed512aa51d6f0ef17e6397d59c2a22a25a4ab62c5e437d510ef17b26d9934e26659c6294b1822d6a88b59555a58b31c27463afaa782f6c196531e5f4b5a9e099152cc98917b5e4b4aa217a35268a9a17a57c5fcbf20e2aa3154f52d61 115 0x1808806001 109 0x1d0061111,T 5 0x3856f1695f42c470aa629a384c7 111 0x1000c008020c01 115 0x110145157411905] (by decide +kernel)
private def s158 := R 7 [T 15 0x29c15ec595b2fc1ca9a9532cea789f9ae27a51caa87a8312708f5554a38f615eb597b59c274478c756c6b9660b691e2a65f8d756ca798616656c296538bf53c6b9762120970fe548b5062a6a608bb274304848e523c4d4f107090921c3854f31ccb 115 0x5800802001 109 0x10005d4561515,T 6 0x2acc596b47c35662c9d936a782ad8b0b74ed37 97 0x6002018000c001 100 0x3a00c2be60b] (by decide +kernel)
private def s159 := R 7 [T 12 0x29e728d119a1ca2c66697a19529a5c4cd0811791522e46914a1724c9a215529e66851cab17e689861962ec424448991726897a8e85ecd116e2f415a688bd05a4d11ca5594aa785a49e98e1562fcd11be2c27282c2468ab394688df58c2f25a49e9562fc748df1613956d30c2864fca38b717a30cd147511 119 0x180080601 103 0x7401845641] (by decide +kernel)
private def s160 := R 7 [T 11 0x1d655cbd9f22da5c52b0eb1a66d8ab9de2061be58c371032ae206eb86d90382c6b04b8fb82ceb8a20e91b6818df68c2c6494a08ef2ba6f8aea06c483852b1b640c779a635664c4ac6db3e34cbd9630e91b634d0323d7d 121 0x40020420081 85 0x12052451d2460800000001,T 7 0x71abebd94b0c68eb2f6ba8baade57d53 121 0x80224020085 126 0x4000002086803] (by decide +kernel)
private def s161 := R 7 [T 12 0x25658cbdad25441eaa8b0619a3a41ea6b4c6b9a2eac29914742eac28bab6a828bc9815b43a4a591d0c5b1e82aa2b585ed810c71923d5790ccaf220ac0ada19934663d6b18b1c69586b9a10d76d475d795ecb1ad22963dc304cd1c139a614e95455f 121 0x400024020089 119 0x804328904340181,T 6 0x4d8b494928c5348e95a29a748c1 102 0x20001081004020003 97 0x440d026b048001] (by decide +kernel)
private def s162 := R 7 [T 14 0x56c81877b1e2ee192af95b2d695870a6a1eaae8b1ae21923ec659632662ee61ca3a062be58c53d031dec78604bb9c23d52b179302625350f557458d712ac1de7c8a78a79f23bd8f0699ea1a670a56574b8a360fa12b334748c909ca564d4e16d43242c4e11d2ce832465ac6282a798a4949d 121 0x200000200020420081 126 0x204080282286823,T 6 0x604b6826d552ce8e89d9632e4504f5 91 0x1800806000400201 103 0x107511855241] (by decide +kernel)
private def s163 := R 7 [T 11 0x1ee1b69f8be8a79c63c49b9822c61e264c4dc78ac65982ed371e2618b89512d2a984298d1ba4d4e30c31662ce3dd530851ba4d4e32dc274868598c33c42bac49712a25a5531c6658b396d2ca4f416e6d9675c4989510bf2ce4157930557 115 0x40c00802001 111 0x80211c3511c421,T 11 0x2de58c658e924a364b29812e20d1186a18b08b72ae5954f5a449589 112 0xc804410003 100 0x84001a00d220201] (by decide +kernel)
private def s164 := R 7 [T 11 0x18d2660872eca589b31c33c59cb28cf31c7b0c71c429c5e82d4e714d17221caf14e688a78b393716726e2d54f39c1fc378b590e14f5ac9d89b1eca73240de5399a14e59ccf14f0b92821ec0f6a7976b585db1607cc0e15847286a589b31ca3 112 0xc004030003 66 0x20ea230ac080802000021,T 10 0x53ca0947196282928a3a722da364aa8b524a4e4bd98f0b74ad43 92 0x200000000000420481002000001 85 0x810000440d20664d8000001] (by decide +kernel)
private def s165 := R 7 [T 10 0x5f48d8e30688bd46c11e5e8e138c3c48d8e36bcaf05b9b61e2698e30e327c2fa46cdb1c657b3e1720e929c3ba3638667cc39c63c55f05385f0a323c3246693e0ee15a3748f14e579b615e718ce95b34d6f0d71c2179664b91413c436c518d35bccf 123 0x100004408408021 115 0x1103401891] (by decide +kernel)
private def s166 := R 6 [T 13 0xa1a4e424b1850ce11435947cada4f45b5550df1ee0df33455cc35b462cf511f58c5552715b42571082a7a1f2aa8828f95b43a484acac084254317b196a7884ab6b48ad8bea9e9c82f5250f550d51 121 0x1040060020081 100 0x4001a00c020201] (by decide +kernel)
private def s167 := R 7 [T 15 0x1222d413a9b8ab28c4dc8f08f132598688710f616629c4d9370b39652a64e46294b20c5389b53ca30a89b9352624a909b9521a244ad22ce57cb48c529e9c8689924284386f13e21253c7b23c14f5ac7b0b352c29c5995621e5449b264c7 110 0x300100c0005 97 0x1d00615f1051,T 7 0x2ec608f71ce206678628aa9631ce30cc137c36cd9 82 0x8000502100408000000001 102 0x20282286823100401] (by decide +kernel)
private def s168 := R 6 [T 10 0x9f9470beada5054b0b90bc95b5049f96e1e256aae1414940ab1c2bb91d0c362d412dd611932ae2645847b18b23c1765c8ab2c25685394633e40c56d6f27e55cb753428c29a384d31764fcb70d333c2aeae93f2bd43 109 0x21420082001 107 0x21103501d5501] (by decide +kernel)
private def s169 := R 7 [T 12 0x2c21322a474a7a5244f59732c51c5549aad655cfb0bd1ca4d4c194716152ca99de2ea2faab8679835843a43a5df1a4584ab833d612ae2987d8d2d982b5570e51551e6ae8ef2a68889a9d24a8a58b59f628e1f4438a494a65982a78849791692ca424bc99611d3c6519bb34e27a6589e96e3a5610a7b4e5f41f29aadeab82c29a8f92a6a793d5ad5b 99 0x9408020010001 113 0x400d206081] (by decide +kernel)
private def s170 := R 7 [T 13 0x18f173296578a586f11e2bd7f1632daaf8ad8628c118628c53ad61c25057b53cd70af17f3466b84dab62b65ad4f39c06b1166b8e75ac6d8eb1311863accb33c22c4d8669d62be39d5b1b66f82d55b1cf36abd8cb13952cef 121 0x40020022081 85 0x40010051555d0460000004001,T 9 0x28e53c3124e56d12b54431d552c2698eb16120631cd7 90 0x1081204004400001 113 0x440d006645] (by decide +kernel)
private def s171 := R 7 [T 11 0x5b89b624324a0af65b429ab3a6a16b5243a5670e95551d0dd192192474c13d427a59c5f96e21a554f319616a749c217f29627ab59822d65b8f314d19e749ae2ce05f8db3041924a96e32c74acea68b69675745ecbf9675553b 113 0x402102008005 126 0x220002206a03,T 9 0x9a8b194b0878762cd7b15b1dc31a1a3e462d3f 77 0x6102008004040000001 93 0x4011001d01655110101] (by decide +kernel)
private def s172 := R 7 [T 11 0x6fb12595433243245298a18f34c6797a3a42da71c870a3b025b59f1570dd1d22fd7f62c5bcc797f17ebb9c218b0e167d7f052b2a384b896555c385774c416155d0918b1435dcb518b37ccd 121 0x1000030020085 117 0x6053457d06601,T 4 0x15d0cf55c31ca985a8cf5854f 117 0x2300200851 126 0x1028a2be823] (by decide +kernel)
private def s173 := R 7 [T 15 0x3e418e3e4d713d2a261ada13f6a46897309d1beb08324390c341a7646d089284584bb60420a6a4cb936344b08711351517444d5fd2746487c9bec59c219e21a4d49f967384748b39be3162ac869f2b182fab095b0c7594e50e91c2b385a4b09c23250d49c14d31cbd9993e438464ace4fcf5 101 0x1006002408000001 109 0x1011011d0161111,T 8 0xcb9772ae4d825c5b95726c47ab62922ec5595b53c31ce3 111 0x1008008020401 95 0x41553415c1101001] (by decide +kernel)
private def s174 := R 7 [T 12 0x6ed6128656d411615345345c49a95b5059f14d6542c25059f13d654f51611712c2aa9431612aa50dc714365446c5855b67d1d07091d1c7186b8aa62a6828d08ad96e36d414c458456cb0aa61f2535550db50d81 119 0x100000480080205 126 0x1080222822a6823,T 6 0x6d88d93924a708568b74142a651d691854e511 102 0x100000001081004200005 97 0x10442d0862440401] (by decide +kernel)
private def s175 := R 7 [T 13 0x3487b66cd69412ca698a096513e6e8609c60e352ccf038ce920a9985e8c952ce7074af61ce8f855ce319e3745bcbd9a6a185d54905e8c963ccd9835e45b5811835853330c12a28d7513f2867b864a0a18208d2223e8912da5a8c93a46a44896d52cd7 121 0x400220020481 82 0x8229684300800000001,T 9 0xd2bc9914d5090c11b28e85a9861612ae544a696e4d4618ad8d72d4e1 113 0x4000210200800d 126 0x2206803] (by decide +kernel)
private def s176 := R 7 [T 14 0x28e5bc8f872cd399526444460ae233d6d02db7621c6488f92b58c2a2929111d2b68b392b604494748a362ce10b39552ae584b70bb1a6928959674e42c47c8c9304f50f70c11d28f85bcb323eb38fb4244ac28cbf1f67587d86294a4247a8eb53c53d27 115 0x40000840802001 50 0x20069030408002000010204001,T 5 0x1332ca2f42e4bc98941436d35 96 0x100000042040100800003 115 0x8021083601803] (by decide +kernel)
private def s177 := R 7 [T 14 0xb68eb0d318e29ef4892534425ad14f3165bc4c4a7a1a3c4385530d308689d5bc7895e14f29a4d45a911274789533adc3062a622a666878a12d68c61bd153214eb07da62425d90a99d6e183c4eb6b47914b18910a15f08e19c439c236d6f2bc2f664d7d0955bca98f134c34c2c4e131c8f 95 0x1000c0080204000001 82 0x4000000028a2ae82322220000001] (by decide +kernel)
private def s178 := R 7 [T 13 0x2ae54ca88b88c725618a729350c73e4234588f929d870eb1e62b6a18a1a362ce544648cf16e4d47cb0e143625952d411ac48c5aa63e430a4d4b898e30a5c49a966136548e51f24c8368cc9fd2a4729350d33e47d161143624b50b990531c16a2358920a698b898a2e24d4c929d6b 112 0x400000004204010801 97 0x200010462d08624404a1,T 6 0x748649628d85accb18b50db714767c4149e87715d4454b 63 0x100000000000000000100008408020040001000000001 74 0x200000000202226a0baa20220000801] (by decide +kernel)
private def s179 := R 7 [T 10 0xb297128230264850ca5992b6877833c62a86c3877a8e0730b2ef9ab182ab8748a08c33bc324df5dc3e450ca59922c56d33416d56cc90499472f45299a1de67833462a82286649be3a509 121 0x60022081 107 0x5014800340180425,T 6 0x2622cc57c57d5d15f2aeb89b60d72f46e8c940c5bd49 121 0x8020420481 126 0x229a286803] (by decide +kernel)
private def s180 := R 7 [T 17 0x30c36c4fd5729a5e85f8e333c28e32c2ba394a98cf17e51d7120a4c4854ceaf260aae3a45e4bea7218d3045c45f8c319e1c654cc1196ab87c90523a748aaa72c49521a914142459c95af2ab86ba4a2f2a68534d11823753905f9823dc659d214d2565e838c72aae5349c8df30415eab9391be6e8414c118632ce96241965e86f8e33046e8e9694b7 115 0x40800802401 98 0x100040012286a230800001,T 6 0xc38a396f3ec5a8b09a219e2f541 102 0x801091004020001 97 0x4000440d00630c8001] (by decide +kernel)
private def s181 := R 7 [T 9 0x6c96918961450c8d8a896552cadb3206ca9e5045a97a28250c2d51b2b663854857dad2822becaad268ace0a1b12605650888a5246a58b2a9eb08ca8548d118ea793b5a416eb0868ace56c5bd2554553 112 0xc804010003 100 0x100000084001a40d220201,T 7 0x678e731d7914116d544f9179282868e5 113 0x50006002008001 109 0x41d4567501] (by decide +kernel)
private def s182 := R 7 [T 11 0x56dad342654332d68b5b42aa856d955b44f454cb38a9a4a2d6a18a9a7ab6840c7bad630c58cdf266aab122da4f4aab021993525486f96b4e4664729b2172364724c893d2a58958424a2a4214f911f4e59507795217e234b962551 109 0x60020082009 88 0x100004120005a10c020001001,T 6 0x2d49893a1424c4e30b527a134474a531c62d53 119 0x10000000100000c0080205 111 0x1451574119011] (by decide +kernel)
private def s183 := R 7 [T 12 0x1be19a53cd91d20af1be3345a97e708385692e21eaa88c89832ea4156d4ac414504b31f21ae5eaba16d0e11a6c89832c4ba8a30e11ae748cd40c175335633021f25054f1055b54918b2da334324f506f97e7087a8bf35cdb 121 0x40020520081 120 0x240a48a1a48c1,T 6 0x2d4c3a223e450d1d19d0d261ce1 116 0x20000480401029 126 0x24012086803] (by decide +kernel)
private def s184 := R 7 [T 15 0x15d4ec57a8618e4442ca6e4fd90a1bc63831d5d2921923d55321a4d8a490d20c574a994ea18bd81d254cedb3e638ee0ce25cdb8af18e53ace21a21a54d672e65f8ae8b8863aca9294d0c516e324829d24452b0f12362da58d0d32ceb 103 0x840802000001 107 0x110101113505d5101] (by decide +kernel)
private def s185 := R 7 [T 11 0xcf04d94e2fc5b976172544478b39964445b95e0af10e1f87308b26634492b2210d26c5794e296a198e0af1672a2639c233c14e50cc7324cd05da7e52c52cc70638e916e708c9222999ae14b31c16e50cc754c294e521a14b71cf39574d4c3 113 0x200000006002008001 109 0x4000043d4567501] (by decide +kernel)
private def s186 := R 7 [T 14 0xd49992a4c4838a504ae99109d9d070b92674691532d658cb79565c4364bc9821891b2a9831c75af23654f1855246a55725583054aa658c35254854b3218a305492f251837da90c5182a497925575189332181305791a90c75b453ca536505 121 0x80000224020081 116 0x821a00c81] (by decide +kernel)
private def s187 := R 7 [T 11 0xdf89f19e2ca6247c82b85eb1e6fc34c9f19e4784ecc917a3846d8f69285048e99a2f449453455a124ccc90b2b5a67c828bf08d152a593d2d44f4e13cc36c3245e8db0b91b6df87e08d14a798698c73244f4bd14336d8f0db14d32436dbf31e2b84d5ad0b995d1fc5786492eb2852935192c491d33cc1 107 0x10084080200041 91 0x1000001113501913000001,T 6 0x51c2a6758a553c9882d4d31c636ccd 121 0x30020285 126 0x1029a2be823] (by decide +kernel)
private def s188 := R 7 [T 13 0x15b3bc6985489b1c23bc6985b8d31de4aaea1824442d6608cb2224381a6b598229a5b911255670cb0a712625cc12220d20a6c395b0ab96b5e4a8961292608d721c35c2a4779823c8c38d70d31de608d624a1de799112554b 113 0x40002102008005 95 0x8110340180200001,T 9 0x11a2dc709b20a31b255c4f533384679112a44f4e097b32e62569 107 0x20000000180480200081 109 0x4000000000d2061511] (by decide +kernel)
private def s189 := R 7 [T 11 0x33d4327e4a82ca5ec9550c9faea2865049f85e91d282678639be668cb84ac47b1e256af94e2ba392192ce895494a098e19214eb999725667a960294a94c495943324668bd1867b84796f27e33ce9 113 0x100002402008101 101 0x4802414d006040001,T 6 0x1022ea33452dc53425283dd2b23e38cb7 121 0x8001080024020081 100 0x904821a00c000001] (by decide +kernel)
private def s190 := R 7 [T 12 0x17ea78beab626a2bc848e14dc366694d314f5b43244f571302504bcabe3152503855529e57c4f5514dc1022754f2b65456f0a8a6e1d23048f1512757d13d2625c4a8aa6bf8bf8b28bb96357462d532a20a52fcc2aaa1c29ea6e0c118a5386297e2cd67624316a78a71672cd6b 111 0x408008060011 121 0x2008550d4471,T 7 0x2e4a88ee47c9b8b304089728ea1866a3e4dc9b 91 0x1800806000000101 71 0x7401857dc144000001] (by decide +kernel)
private def s191 := R 7 [T 10 0x1c2296a19511511d65dca394d2ca6385e858aca32434c639c210a494b0a82868a08a68ab2c238cbd10529a4f90d11d282534c752438413ecf95d34c182be98b27447827cd315e4ccab1c630e55ca593331cf9 107 0x1000084080204001 115 0x1000109113505911,T 8 0x2d21aecf866b0e58cf90545ad0ea5294726a708c3 101 0x1006002008040401 109 0x1051011d4165111] (by decide +kernel)
private def s192 := R 7 [T 13 0x1e20d34c49295529ea987884d35a35a3c88f14a1c27386e8559c25483c53119a424954ac262374748d7324588425712d206365c52955624e11495050d070a5652425486a9e9a84252b086ad2a78b492b2a6988d69052ea3354914d554bd 95 0x100480080204000001 99 0x1411534118100401,T 6 0xd313e5bc9f85999e27e2ccdf 121 0x1010024020085 101 0x4802414d006049001] (by decide +kernel)
private def s193 := R 7 [T 12 0x748bf83612d9b0d0a4e62ca7b061616ac4fd8b2b6d9820858c971064ddad21535a2d866cd598b61cb193f444c98c62822845ecb19062c2534a89373165ec9f96325cb70d5b0e5ec56d2727c19abb94f0318a325c66cb9906939930a14fc7b 112 0x200c004010081 85 0x1011011d4765111051001,T 7 0xe51a2558cf49c19e5ca9e17517a5dd251a253ce1 101 0x10006002808040001 97 0x11011d0561111001] (by decide +kernel)
private def s194 := R 7 [T 13 0x156708a68cf1f241439c6f5f45c44948494f0a9ac2d98b8bae212d09c21b328c5996310954ce71992a6828bd9712fa1562e59912554ccf29421236470ab6212a183c4cf1f239c70a9e9a8344e10cf20a9396d1051ae60c51aee58d47 101 0x10006002008040001 97 0x11011d8561111001] (by decide +kernel)
private def s195 := R 7 [T 10 0x9e85d54954c2c2a08b897d2f4b2a960a11ae5e5412ca5f54f0bd10a10e2cca30e51a22ce5d51d2ca1a25e9321795845a4c72362ac594c490552cad50c2d2638b51ca13e5e859d41314264338b395a6ca2215626ca18b28bd46c58c5e989444c1 103 0x940802010001 97 0x400d00630c8011,T 5 0x2961be8d8a591b23456c17d4325c46d23 109 0x60020080401 107 0x8400004000b42188421] (by decide +kernel)
private def s196 := R 7 [T 15 0x30c4384d9921a2c092750cb38bf3842fc5e9ca1ca7a862cb998e13a13a534c717ab381b2b896951c584bb9635050d0a6ac22a2535672869a8b68abaee2c2c585ad6158d3f0c721a14143450cb7999316558b49732da4d4a698e7088699a2da5acb490514d2f4b918672834a5a4ddb1630ebb868ada1722ad63384f905dcc7384669273a44fc728f93d4cb 128 0xc20401 107 0x4400740595545] (by decide +kernel)
private def s197 := R 7 [T 13 0x9e9571f2234e123a49c474a761c4dc4f49bb4627aca96a2964e4a68b091f21a538991392d57911d1c249c5345e9ae6885ed1d1c23e43a4888e11f2bb87490d2f2ca85a4bcb0a2e6cc9035944746b8cd0bd2957d06b9795ecd1a9a1bb2c65356927221a3a56154d4f 103 0x1804802010001 109 0x80000d0061111,T 6 0x132204b50991026282fca48c4939584810bf1d4cd 119 0x2008408020d 97 0x402d0068048001] (by decide +kernel)
private def s198 := R 7 [T 13 0x2e25943a55105b8eb624c087b94b544b2861d4b276b88a59575d58b0c48c4a9655d5d0f71d2a89655fc62452c74aa25c4c0ae614757441474aae2caa585b8e95459116f0e954433660d5d0c759462d5f52d79 121 0x224020081 126 0x1040240020a6803,T 11 0xef91668c52cc70534628b523e45b9668c30c5f91f31d350a598731cf906ca4e31d53 77 0x40006102008004000000001 93 0x11001d01655110101] (by decide +kernel)
private def s199 := R 7 [T 12 0x828f934c2dccb1252f24ccdb0b59a63045499e1692d657cb68b512b27a544f919520a534c934c17d5e4b19f2324cb53c2065b8ab05a97327a958e5414434cf0e51472e458855c9e972659f236c54c5347c9031b65c8ab324eb0a39a621a658db19e0f91926985d93932c6d8cf2e436c679221992e4be90d3ad3b 116 0x420481001 102 0x2206803322c21,T 6 0x5a8678b4951324810c91540e9325332822d589 91 0x1800806000600001 109 0x41d4461501] (by decide +kernel)
private def s200 := R 7 [T 13 0xd19733dc8f8ef1a30de346689252d60c93dc77986ad827a5857b1614fc325353dc838ef50c23c928a09de41d4b1a324664cb98749868d831c9f8a61f476cd1853494539e629a3e4748a6a3e23e56ca19e646d33 107 0x180080200005 112 0x10042000020005a10c421,T 7 0xa91516b42fcb49575945451d06ba9e4cd4d14f266264bd 119 0x180480205 109 0x8021080010042000d2168101] (by decide +kernel)
private def s201 := R 7 [T 13 0x8eaa257c52ca8ada2da474c71510b499a29457cb953c2be668c11a29d8bd16e1434ecb68a1a9e6789c96d1d253ce716d0b2b3263cb88a896d53ca50aa9432a2b696316529aa799a29e5b4b9324554b683259931ea185a55f2da5454f47503 113 0x6002048001 109 0x4000042040d4061521] (by decide +kernel)
private def s202 := R 7 [T 13 0x2a616152cd70849272cc49ccb03146c91117e9fac23c4d75fc29ab18848c354d1f0a0a1a3c430cc72a6ad8b18d985b8a9b12b18af4245f51d09ea1a13a435611e26bace10d1e221a3c47772c434728f963c58432d630cb61d6718f09b55c63d4b09b61cc718f1690f1605631812d2c399354d4f 93 0x610200800400001 109 0x11001d0165511] (by decide +kernel)
private def s203 := R 7 [T 12 0x5f49f95f28ead84d8bf11ea78d70c92fa4d53715f1c10bf27ad38890e128d3713735c4d4e30c51c21692c62dc6095e64acec486f4f099b2da4f4b49652c47c8655892625a4c94942cc6b89f9c62beb386b8e353d6b 115 0x40800806003 111 0x10000008021543511c401,T 7 0x26a13526d9b1533765d8d38e121a6d8aaaf62825351b 119 0x500000480080205 126 0x222822a6823] (by decide +kernel)
private def s204 := R 7 [T 12 0x3325744f8889052ca5f4950b51c66648127e31a1ee3a57d17d352635e91751d2c2888aba39261d992a408e38c690e93522fa50482b9220afa92a1fc314c59552ac414c131c334828709d27784a84249560c2244c9093dc5887799a414bd 121 0x81400024020081 126 0x4012086803,T 9 0xb09372dc598bb20c468a99372844dcb5 102 0x300100c020401 97 0x1d0061151045] (by decide +kernel)
private def s205 := R 7 [T 13 0x3849d09738ca985185a95e13233cc70a30e32bc6370c274678e32a61461c657b86316584a98e37bc791e731e2747a9950a399a364679f62ca5357929e13a26a534e30a354c4f45a8bf1093347098f0284e8849c634e57ca398e54dd90708b531c534e32a6f784586193d19e51ca30e32bc2fcc770ca5 119 0x100000c0080205 111 0x100000000001451574119011,T 8 0x51c999d25a828e5c8b52dc5299616e2ac5298e16e294c5 117 0x210202805 94 0x200022168031024a309] (by decide +kernel)
private def s206 := R 7 [T 12 0x29a364bf14652c4a85b4cb95254432cc51753bc6990e12a1762dcc516a3985a4e90ad17a374a312a52c7d0a5a22206b085b9551a25445a94b55c52d6b1975349b0798609965b4a90a9136a88608cb1e69a84a8a32dc5d45556124a1672545fa9a778b38ba92a1325f8b1314a5 99 0x100008408020010001 87 0x11034a18246000401,T 4 0x17243458c58dbb2ac21cd98b498d58d9b 69 0x600201804000400000001 93 0x1000001d00611510001] (by decide +kernel)
private def s207 := R 7 [T 13 0xd11e23d4828e1181074b8265cb6ad220abcb1e1772d624a3145aa8e534e105d8d3384d10e139414d34c6586c9767097ab386296d0ab8b719e664d11ca0c916a4f56931ce11e23d55d0c91ca3a41d2b49512c227aa09c28688e96b29a50549 107 0x1000084080200001 113 0x400040444d417555,T 8 0x14716734459d3517a28250cc71492d655c2ce2fcab18e889ca3d4524e9 101 0x2502408000001 113 0x400d007555] (by decide +kernel)
private def s208 := R 7 [T 12 0x5acc38bca723a56f12551c1c23a43449d1251d25cafa1673be7d49508f13ace84789d5c56f0b8b0a59c3cc92ada5e4e31e2ab85b823d6f2fa3c4719e61c292aba13f62c1cac4afa2ce718ab9673c54d 123 0x40c408021 115 0x400401103401891,T 9 0x59ccb8ef2f62f655cb38bdac6a893726a20658d3f13f0d95bc5857b0f358d43 83 0x200000000180880200004000001 97 0x10000011000d0860104081] (by decide +kernel)
private def s209 := R 7 [T 10 0x10929e2f253c53cab1813124e49d19513958ca790220a52c8e94f31d6f0c923a58ca788e94f5bc2925549299ae888494f6d4e31630468813346c87b8db2f5090b13d45ac39c58af6a7ac20bd53cf1 121 0x204020020481 126 0x2492a86803,T 13 0x2366494d0d2c488d9112fa5343ed893a21f6d6962236b2a7621a31c8d9d60d68e8afa589892ca95a1208f5bcf5 103 0x840802040001 107 0x11010111350191101] (by decide +kernel)
private def s210 := R 7 [T 11 0x2ae5ec1e239ca306296928c4592e0c528c598c33dc25c5f8ab37c39c6f8f72ec3c45c5614fd5b05cb163267897d04eafa2e478ace4941714d55704d94637d470b2ae659d414342ce12ab8a820bd6242e4ada8212ab8a7e0b8c1e5d85c8e933cada9ab085f5414f563 109 0x60020880401 117 0x11111000d04601,T 8 0x2aea094d36c6186d8c738436c6399229e4ccf9 71 0x8d080200400000000001 81 0x8440d40654c04100021] (by decide +kernel)
private def s211 := R 7 [T 10 0x2fe4d89d966ad8544b314eb385e91d4ac314b2a9e09d966b385fc9b11e35d5b1512c64746c8c32cea796e0d135c538b29532ec35cc31510f559cb0949256598959b660829e438648f21ad4b06290e1e56715b2ce53ca316f27e6d85745b8c729e5256d1ea29253d092c4cb 115 0x100000840802021 113 0x2000420d006109,T 7 0x2645b8ab1672e6b78c721a16a26a479111462dd61 89 0x6002018000004001 97 0x1d00615f7011] (by decide +kernel)
private def s212 := R 7 [T 12 0x3c486ab626e26e728e70d726e71a1e17b4dc71a361691693946f8af9d29b86fae6818998a303a89d28e1fca32666081325e8d11823a4831e20992f4264c5234bb0e91826f9de30a2c2b88e91de38d07 97 0x100000060020080001001 92 0x40000020005a10c42100401,T 7 0x1a25b8535812f27c8c49613842dc9a99e2ca58511 101 0x1406002008040001 109 0x1011011d4165111] (by decide +kernel)
private def s213 := R 7 [T 10 0x590e6156469c50e31a6608398590c51763ecb1b5623438c788c7304950b895f087146b69c62be5b4c716d312788b9aa6a58b197307398ab68b697331c3046488495a2545b4b538c33ab697354c53c61ca7b76312d69835bce9 121 0x80224020081 123 0x8020000010434019,T 7 0x5d94d1461321ec478b747c2bc5d8a332c5ccb3 103 0x1804806000201 107 0x3401856d5] (by decide +kernel)
private def s214 := R 7 [T 9 0xb39222ceab96932c7584347c9961766d8eb0eb15b32e156a799636d9320c4dc4e44dd8313764cd997608f56c9b9b627e65cad94f15b32e26ab394f68c21a5495160c5bca389aace53db332ca3 115 0x40800802001 97 0x10000550d4571010101,T 13 0x10f1d23165f81a2334648f11babd8db206c588dae66b8ae874abe718fb 123 0xc08408021 115 0x10400401503401891] (by decide +kernel)
private def s215 := R 7 [T 12 0x17716121e5fcb7870aee7b849c6f31a584594b0aee8286b96f36d4316f16d2c635c70aee9e86382dcbba861a2aa95b3dc644bf15525656d7516d2c69ea8e2da068b1e61cbfac2554ada4e5bc49c3e4b89895b4b1a8e09917adc90519938431d715dd4b 97 0x21028080400001 115 0x18021003401803,T 6 0x1310a913ea4850d5d2e26386ea061ea4c4ef 121 0x8120020481 126 0x2292286803] (by decide +kernel)
private def s216 := R 7 [T 11 0x1962fc604444be8659372a2b29352e54f02fcb91516054f1112fa4d56d30c55431cb4aa2534774b297d11ab69630b69f22a2b28a8afa5354f33426c5a4b18dd0c1234578a79362e4bf1ee3125f4b294d30d3b 100 0xc004030010001 109 0x1d0061559,T 12 0xbb2665447294d14d1ec2f4648e11c4428648e13a43947ca4a2ce5747ca221862f4c1 99 0x100008408020004101 115 0x1000101113505d51] (by decide +kernel)
private def s217 := R 7 [T 10 0x157504a3831cabacea685ecafa822f6a394d56c1c2b095f29a998708b096d5ec2be738e16142be7385d9c22f657cf15c54b0df173316ab8b0a660bd384cb95f5341ceb6873ac22e6b8a96a98a58f11d22c26f8788e11eabd85bcc754d43 109 0x60420880001 117 0x10000d05655,T 8 0x9a97e16e30c2ec6190625c5593a2e23445499a15240c8d 112 0x40004204110801 94 0x8221680312200041] (by decide +kernel)
private def s218 := R 7 [T 11 0x5593b08513228d730ab13b22c5d86890611628c5594e0a096a28c639ea21cb191ea184c83448513228c830b096a28421cb918a23a544a59633d48f0ab14653a9e1162ac5d8638bb2642ac5d91e2dd1f 103 0x1800806000001 89 0x1d00615f701101,T 7 0x9597f1f6ab8658929332fd6721e22232d4f 71 0x4000084080200500000000001 50 0x22069030408002000010004001] (by decide +kernel)
private def s219 := R 7 [T 12 0x1ad03498a2f4638cf192739651f218a324718df19e5285d42555d2ca17553d8105999d55d710b68df1a6a7af26485f4b795337c5bcdb14729e6998a1812d618cb794716553cd31b65e8568b518a74a121432de55ca3b16272b68629092722cab0a9e2c23e45f9712de2c2a7947604e1 121 0x230020085 117 0x2051457d04601,T 8 0x2fa5590d0559d2444b905e8a532c7494324a444c7 107 0x1000084080221001 97 0x440d0062048021] (by decide +kernel)
private def s220 := R 7 [T 10 0x5f77c4f482afe29c778bf0c521a5e42ccbc90d65443462aee2be37c594828c729a5fb167585c4b2aa60c531c71a220c531c788e34153106f9912fc54d3d1872baa58e93842f2544d398b2fa6385f4b295f52d611513c51d 115 0x100000c00802041 122 0x2028a2ae8233,T 6 0x4d87718b2e65f82fcc72a69589594359c50cfb 123 0x200000010008408021 107 0x108000004110b42189121] (by decide +kernel)
private def s221 := R 6 [T 11 0x27e50435c7d97351c2be504e31f62826ba961822f4759570b2afe644b68b689d1853225b48f5f427447b1616934c708d95bd471792da2f23ed711791f6a8a964fd2b 121 0x24020089 119 0x5248905340181,T 7 0x5ed7d31654cb10eb2f69e8a99512e24c54b 115 0x1000c008020c1 123 0x1101451574119] (by decide +kernel)
private def s222 := R 7 [T 14 0x11b0db434788f50ca9d634a5e4d98a497b2dc4983dcb9a1a46cb79b60db4348d96f324cd07796e3ae6d8c93847aaee0db33436ceb0db17e708f562c1e2a485ecf10bf2e68d98b36c2ac829de988585492063bd1d 121 0x40008020420081 126 0xb2292286823,T 6 0x1d12de18ec793e16e9f84398f166324cf 116 0x20200480401021 101 0x4802414d006041001] (by decide +kernel)
private def s223 := R 7 [T 13 0xdf99b7a4e8a3a109384718d917323e6f8d88d92d26a4cc9097747646c8bab5217e32d992d2424390849c2364304939be2d22a4e36fc2fc6091d23e58ae213317518aee8750c56fd692a24148e86c9692121b2425dd0d9212dfae2d68e08ceabe0815a49c9516b41be6c9095c54d 82 0x8000300100408000000001 100 0x4000100904000000804001a00c020201,T 6 0x35c7084a8a35d463cbf0248d95ec2fc7194631ccd 119 0x1800080480205 126 0x228228a2a6823] (by decide +kernel)
private def s224 := R 7 [T 13 0x9313d1422d45f94a27a2fc2d45f94a17e8e8508950591425f9722226697a0b919a4f85ac6c9752c28d8cb2225e82a51b0a932c8894a828748458d121c52c9b08f09eace52486a361437447890d2b4608a8a4a5288d89295557c2aeb3949544b68a9a866682b86890e0ad22c5a8a71fc3a49f17e5c8928bb424c9 99 0x100008408020000001 91 0x101113505d55211041,T 8 0x3841525c8c50dd55cb096e0cf534ab95a1c236d1b 122 0x10910043 100 0x881a00c088001] (by decide +kernel)
private def s225 := R 7 [T 11 0x18a32437c65c9f98135d7314b2be838b682d56550435c6fb023165ec5f56d2ca2fab1af26454f0c11e231c2cc868a6af230a594bea82648548a118a3c43c46398227e5e4a09926b8bc9d20c73046486396f2a651c5f8c3092629be18e18ebc9413655b 121 0x260020881 109 0x100040d0060109,T 7 0x5596121a16b1924688494f294a910d28c234bb 101 0x6002018000005 97 0x1d00615f7001] (by decide +kernel)
private def s226 := R 7 [T 11 0x26a51c56c6d902196478bd85788729ed38ad94f66432d6f31c504505bf14169c2ecad97b1b6af9c619d2ea535810e1262c4826dc70ab96e36d9f09eb2eb1ae25055314728286866ca98e75349a8848f550561 119 0x10080080205 107 0x41553415c0001,T 7 0x2b441d6b2f253866ce31c2929330a71722b4df 100 0x40000000c004010000205 97 0x10002d0862100401] (by decide +kernel)
private def s227 := R 7 [T 12 0x79c23886b4e416694b08578ee21a2b8db92eb38a990d51c4349596e25620ab394732e6dc8d94b31c21ad38cf9b715e19a2b87712eb3886a8e2823345d8f52565b89596728e65cdb91b29663b922564341dc4bace36e5b8b1a8e28e6dc8d94b31ddf 63 0x100008408020000010000000001 74 0x200000000202226a0baa28200000801,T 8 0x7c8e95443e5410e960429aba94b10f59c74af242459d69 78 0x200020001081004002000000001 64 0x1020000801a40c102000800000001] (by decide +kernel)
private def s228 := R 7 [T 11 0xb8aca1c2b68b29732f25b51f0bcaca535250b894143417ab89413c45c5991715f55b0f79c726c61cc31ae1ce1ce4d8c31aed98b29411c21b2b8851a9ac5829c738fe1ce518b897d0d15cc9767c3856d18758d61 109 0x100060020880401 117 0x110000d04601,T 6 0x59c46c35d992e469cda8b3973664c715627a59d7d 123 0x10008408021 115 0x42108004004110b421891] (by decide +kernel)
private def s229 := R 8 [T 15 0x7c9a31b640c36cd19431a362c0db3968691b18ecb98b6bc2c65f4cc91b36c8188db4650cc5b3e5785e8b51d644452c2787ab5e73cc720614916a444c9af668c574628b51f626aa598e40c8f0cd1d22daa58de2bd7f04786f15e2dad49bb26c555851252aa524f55bc17136d310f55542c56d14b5fc5a4608b51ba504819352dad189aa86af8524b118b30c206ba8e9322bb8888c73e54f 107 0x100480080204001 95 0x14115341181110001,T 8 0x24a544619763dc14e5e84193a17e5298e33423c518678bf2dcb5 112 0x10000000000c004010083 109 0x1000000042d0063101] (by decide +kernel)
private def s230 := R 7 [T 13 0x3d4c519634470aae51c13e2bdaf0c163c778709952123d57f14129a87ab621e55c77a4a24a4e43854d1d28f8b89412761d2a384ed4b26aab855ce14e43843450953567169070ace5ad4b1691d2ad832c759a64ed632a29e85e4c11d21092f4608e932c3a4d311129a688659c20795e4b48e93154f 78 0x10000000001081004002000000001 99 0x1020400010034818204001,T 5 0x5783791129c2d4c705a94e31cc9 112 0xc004030013 91 0x107511854040401] (by decide +kernel)
private def s231 := R 7 [T 13 0x2da0db50ca49552da8482f4bbad65eca58db35c36cca8424c9162b894d2827a8b58b6a566194f06baee0c150c9e9492aa1555a573424654b894d2827a8c491120a5956d0608bd1ce819491dea795616d35c58cb699a282848535032723bd4f1ea4e84ac6d9632da668544a097129ac49492727a85b45e94d6242f571282848bd96b53c81 121 0x4000040020020481 120 0x2040000000248a1a00c1,T 6 0x3156121ab98a6a3e0c32cc67c3991e47d5b 109 0x1000060020884001 117 0x110000d04615] (by decide +kernel)
private def s232 := R 7 [T 13 0x11f12b56c0d92d2538bf62cb68a096b5dd6711f0c596d29c3e45e97eb38a9a5675834d6740c55c1a2494a091ead8688c34ac494a08c32fc68c929871775056736c16731d810c35b49d99e2c22ce2d6adb162b6c08b3ada4ecd7 112 0x104204810001 101 0x2100440d00664d001,T 10 0x14331c5598b2c25bcbe8b79790bb5a4b0a9a0d751ca6ae229a584e1 94 0x118104420000001 86 0x822168031220004001] (by decide +kernel)
private def s233 := R 7 [T 10 0x7d2b45286c97e1412b45288d94d3c411e5e41e447b0e539333a4266c49752220b7234698ab50c8d9f25c8bb8ad0ab2943e49d14d12a274529722fcd114d20a5c451d4105b955236b395f28eb1860d412e2415771715b4c5 109 0x21020080501 94 0x2000221680310242309,T 5 0x2e2544b4857c8f102b78b495117f5c4e3 121 0x3024020089 119 0x4220904340181] (by decide +kernel)
private def s234 := R 7 [T 12 0x30c758f12c60d926aaeace1812d2b3a8e30e162cf8c59bb35a67cdb1874f440d6757c9f8a79670b318616a67cb493ac58b394f1692ac5a49d5f4364f126eb5853c2c49d5f4326a394f2a29b8c68d93c459d535fc5f49f9311e226e11ebe8729e26185d9930bc91e2757d3161627896627a59c32cf754d57 111 0x40c008020011 116 0x40108e1a88e21,T 8 0xe52ac584688b50b3b123e55d6cc24a3cd5d29a312b0b9216a8186a5251e653571 112 0x100000000804204010801 107 0x108000004910b42189101] (by decide +kernel)
private def s235 := R 7 [T 17 0x1350cb68cd89954e432d250cb50c2bea1a3614320a6a4a91954e44e56911417a2753915f1b65c89c8b92642c65b8872a419a51c9f8f51ca5347b8cb13a9c85b8cb2a45c8829322b8275390bf23e2dca90b723636cb91392e24c8421614e44e56911553 104 0x420401008101 52 0x8102805a00d008000200000000201,T 6 0x17211e2e57d1b531c48cbe91158458d53 103 0x4001800806010001 109 0x1d0061151] (by decide +kernel)
private def s236 := R 7 [T 11 0xb92fa8f97f50c26a958bea3e169312ae93550c5048d8335d136a71a92ab816aae9512caa18a8a7a0bf31c8f98d53438cbea6a2366654959c1895356716726a575430cd0b71ae3a4e31432ce8d9995245ac5a8e11e63a4a19394f55f 123 0x8408021 115 0x42108004104110b421891,T 7 0x1920ad55c9c92539440a7bc8f0f228e4cd810ad2ece9 109 0x21420080001 102 0x2216a43baa421] (by decide +kernel)
private def s237 := R 7 [T 14 0x2f47a8fb6255d2ea2be5ad712a25b43127086756934c34c458b312a6f85785a8af39c254df0b514612ab49a62ba5a4e923d7d0c320a52c708e897d36a664248578df15c4789d2cc624a89692045c4b49652543646e8e12a434c708d92f51b 121 0x40034020081 85 0x40010852410d0068c00004001,T 7 0x37614c4d8aab4632c35cfb0b6a623852b 95 0x100480080204004001 119 0x14115341181] (by decide +kernel)
private def s238 := R 7 [T 16 0xf791e1e9124e799b3445298102bd052964f4d119e3843acdb264292c797914b29e33c6b87921a23caa98121c344aa98116c624bb93a3d4a30a788294a6885c51d1a71635c54120a668d70a91052747a8c516a7096e10e27a52c1e4cd49c5bca796e2061d64388196e2b693aee35ccb 97 0x80000021020080400001 96 0x4010841b00c0180001,T 6 0x132152274e10bf12e6c85499a12a274d1 109 0x800000006002008a001 88 0x120005a10c020001001] (by decide +kernel)
private def s239 := R 7 [T 12 0xd72c62c6e587887bb967bcbd0418f11ce3a8ab17aca8a59515c446ce11631357743dc2ec6bb967bcbd0751562865eb2a1672c2818b09ee70831c5daa252d7129c2ec7c83a8ab6543dc789ef151654bd1033844fc83ae23e8a185c55529655ca9a3e46d33 109 0x1000000060220080001 97 0x10000d0860104081,T 5 0x2e213ac586d8d35bc3657d0669b64fd61 121 0x21420083 107 0x110350191121] (by decide +kernel)
private def s240 := R 7 [T 13 0x16632c5f94f30c2949d85e8790d22a4c499a2fe5cc2d2b185a5514ed370b6a72664b4a9e61a2210d5cc8f96d086a72664b48a990d2943325590d2bd4f05f90d10d1a42fcb08f2b485ed630ab5dca795266850c2fc9295529630d992de5595314f4353b0295893324c9393d4cf 114 0x300100c001 109 0x1d00695d9,T 6 0x4749d88e94d53cc504788353cc70a793a31cc9 115 0x1800806041 109 0x10042000d206010b] (by decide +kernel)
private def s241 := R 7 [T 11 0x648b717b2be17b2a45b95f59cbd08e98237425453cafa9619eb39923a5030b71392b62a45bada296415512be68820a5b83a482ace554a96242963a5555ec2941765eca7a9659c749924156d03c89559c7490557d3f 113 0x102002048005 109 0x2410d0061001,T 9 0x16727ab885fad25344f447c4f49d0e2e886246ca824f49fb4a32e62450c9fb326f8bd96953561 109 0x40000000160020080009 117 0x8021000010002d08621] (by decide +kernel)
private def s242 := R 7 [T 13 0xb99250f326640d6114d0c51be63d612a257d43185185584788b89ad30accab627223c4e86295629a5c829656c991b255852972cc8ad93d17b50d6f1233c43ccc709990318a3954d1e6beaee0a356ca18a19de41c59cada460cd18624451b6267cbd8c740c55c628c73cd8b 109 0x8060020082001 100 0x4000002000020005a10c020001,T 12 0x1552fe59ca7833472ae253c5c852b122caa095149459c9297532c4acb9aae151384e9 117 0x210220801 85 0x40444d4075440444001] (by decide +kernel)
private def s243 := R 7 [T 11 0x15524a4f43169e95b2aa1d2152384a89926386053d2aa53cb48a92f55d0aa95b27abb9631692a2a7853caf1be7096d4346047a831c37b5e2d66bc8317b61c3a4669a6a78c08f516529aa7aaa29e58d3d0a79621525a4a55b503 107 0x100080480204001 109 0x851454d0460001,T 8 0xb08df0b93c4669de27e7990304b9b240d07 109 0x100008060020082001 100 0x20005a10c020001] (by decide +kernel)
private def s244 := R 7 [T 11 0x1550baaee5bcb3aa62e207765cb986d97e38d5516d2e2a98b8862ca9112365895853f0b896154ca882d5772c6afa7a08f5bc5450d0690695dc469560ae3e4c706da1e2e23949e9d63163acc754d47 112 0x4604010081 97 0x207181400d0060040081,T 7 0xb38d296e5b43cc6c8e917e708ab94d4d426cd3 99 0x100008408220010001 113 0x440d206091] (by decide +kernel)
private def s245 := R 7 [T 10 0x3d5430c5a4a212a191f59415f62cb19c22c6668f55544cc3e463a4a2668691f0c527ea1ada2da9e85ccb19756247c849d4f2b647ca1aca18e04531d9930a2fa5950d0669be7cada3123853d0f49ad254372a79332125e8f953581 100 0x20000c004010200001 109 0x88008002000d0060101,T 7 0x1460a32f46caea2fc32d670d30a69523144fcad31ce9 103 0x10000848802010001 97 0x440d026b048021] (by decide +kernel)
private def s246 := R 7 [T 10 0x28d5b28652c1eec786bafe2b6d3831cad11e30465b0e8f83ad531871aeb1a1e17533e7a82dceb1c235d8104c8b73ac708d762c2dc4ca3a16e61c6bac6af8b48c4b020992aa28cf719f2ea5b9ea1ee31d1d18758d6f 97 0x200021020080400001 115 0x11001003401803,T 10 0x5949e9613025c525031c5b9952a5891b23a4b51a22c259d41 112 0x80c804010003 100 0x4001a00d220201] (by decide +kernel)
private def s247 := R 7 [T 15 0x1c25b54b14b2caa782b4b12caa18264718e95841b2be874ad60d26cc2f4951822ad8350c2965ed7d2be2f61827db06a7a3a06197b16e748bd2de5c46f8d919257d3d0c096957c36464acaa7a0a14b35c658fb0e118b35c7d8cb4f46b45eca59ae17a52cbd9963ed5503db1230c3d4b12caa18b291b0c3196bd98353d47 99 0x8000009008020400001 119 0x42309443401a1,T 6 0x19707ab2e624b714f1eaaf833ca518f2e282833d4f3e56d 113 0x6012008003 109 0x4000000040d6461501] (by decide +kernel)
private def s248 := R 7 [T 14 0x2ac789771d6b582eac297f5dc3d47c9032f6b5aba23a5247a8818cb88f1766daee1eab5ac217e1ae6d8c39a70e762ceb17b1ae18a2fc829493de17d5ecbb2d6668f786d97639cb59c2bb8b786cafa0e75ed611e28e8818db1de988be8b598b2fa5584e4815bc36d613d55b 121 0x8020420081 126 0x22b2a92286823] (by decide +kernel)
private def s249 := R 7 [T 14 0xbd44416455d6716726a25456af2554869ce1b22a26089296a7c8bc9694146782ac344bd4442ec9b94b2ae2342ecbf1562d4f90cb0bd0a12945b98e8285554b33cb9099b562a648c99b162465e45090d56c16a568c1196a59861862a659d0514b33ccd 113 0x6002008041 109 0x21000000042d0063109,T 7 0x2ae534b724a4441a6549961032d4e9 50 0x800010810040024000000000000001 64 0x801a40c102000800004001] (by decide +kernel)
private def s250 := R 7 [T 15 0xc935c668bb833462abecf9b702b396c38738f61de4e4bf8b29495d44b0a119a2ee7c8d6ad8738a18b99bb33e5ecc39ae2cc5b0cd1f25446b5ac2cca78629ae29ceb0b517320c6989732c25c648d336c4c54b 99 0x200000000010008008020400001 85 0x20400002040010051555d0460000000001,T 6 0x59caf9473442be51cd131c39458cca977364b7 117 0x210200805 94 0x200022168135024a309] (by decide +kernel)
private def s251 := R 7 [T 15 0x16118e46c0bb2ca3048f951246a694117ab082fcbb0f66391b334186638584811333e4cd0b194f3349d992748a1855b560fe2347784cc9d2c22049b116c58a1b360c553c77a364ecdf 121 0x60020181 109 0x10042000d206014b,T 9 0x33e2be32c989b133e48861af63265acbf96a06f346374c3176186458f715337d57 115 0x20040c00802003 121 0x8000008450d4471] (by decide +kernel)
private def s252 := R 7 [T 12 0x3e4e30a08c943429cab9f216e554b68bd0e92a47caa640d4f02ec8296f5ccbf0c90eb3343243250d2ba54cdd1030bf3e4e153c1928682d470986324f91b6719ee0a88f95fcbf0cf01dc27b1e68cbd9f2434bf53d470b69511a63854f06693629c5fcbf40c5983dd7336cdf 121 0x1020120081 107 0x114341180001] (by decide +kernel)
private def s253 := R 7 [T 16 0x11132e5385258f36e54d470a320a3a49291159c2a68696e136638d3825db729c292c79b72a6a38a18a18a73a49291159c2a68696e14e2824d88331df519714e2a6a38928e929a4456716e2ce584a895516e504668b52964245d88331dc904459f36e0ee3f8af12eb38b394e51c4d4b714b2a25046694716e26cc782c31c4d85d8b523630c8f10629ddf 85 0x400021020080000040001 107 0x100000000101113505d5141,T 7 0x2f6608c55e43145ea722da43431d4f324304f9 107 0x2000000000980080204001 109 0x40d0860109] (by decide +kernel)
private def s254 := R 7 [T 12 0x1c2629755a4a8867cdf5c4b28594cf0a737d731c116f382794b311e20a5d59d1053156d0cf9bf37cc7b161875a4a89712ca1bec583047ab3a625732da9d857d712a2574b2827d9f16b33cc78669becb8c787b9bec586b4c199f33caf8df5cc3dc669055b531 121 0x1000034020081 101 0x5902414d006041001,T 9 0xca8751322acaf87c8995945f4bd05a9f22645dd79312828ad8d718153d35 96 0x20042040100800003 115 0x2008021083601803] (by decide +kernel)
private def s255 := R 7 [T 11 0x1923e5470b0ace2caa3a82192a7864ccf97b51ccb8bdaeea182ce58d7d2ac5c8b2ac29c825cab2fa31669cb906dace65d615341765448e8db13a2e57d06d95a50d0d0a8965172a19253c42e2678bb96d36c4d4c358557 81 0x214200801000000001 101 0x440d40654c041,T 6 0x4f4414c4ac25c44f4a3ad21e64955d 112 0x8000000006204010801 95 0x8000004110b42189101001] (by decide +kernel)
private def s256 := R 7 [T 13 0x16950c4cd3d0db88d9de15f214f889f31d6911b13b5e49c9815b54f28e03a5256256d272a589e96f14317d53c9ead213b53ca1adaa88654a51021764147a8cd48c605c50c732435c7a8cd5f46054756c53c4755f173296c4871a7651d55 121 0x800000000000060020089 109 0x421080010042000d2160101,T 5 0xb993d0e94ac31aa6ace15f74423cc915f53543 123 0x400008408021 115 0x42108000004110b421891] (by decide +kernel)
private def s257 := R 6 [T 11 0x1616cc2a6d6993294204334a563c2645ea6a11a2f44c84d4815844e8a798e14a63c9a972378342295693025854f0be0a0b166ccbf1cc7b14f1364f8b095318e1ae5086395320c6b42d95f25cb7 93 0x1600200804080001 97 0x10001d0761151001] (by decide +kernel)
private def s258 := R 7 [T 16 0x294b38a896950c8f90d0a3a0609b31c6ca862e26254b0e358c2ce3bd2311f1e63bd4b14746c3bcb3ac61eea1932c38222099624889651b43c8d92e4588c923415643c5f97272846c9c8c927a5442d9962c6538368791b24d8b316315f46cbf2942e4658c913f31c9d0a19113425c48d14a2e24e535314df 109 0x2000000060020080009 97 0x10000011022d08621004a1] (by decide +kernel)
private def s259 := R 6 [T 12 0x29e06d21d870870ceb389da6e13b50c5cca5a9e14f2764387b09b2ad9704da862a4a8b0e1ea9b8a1951152b394e14d53c17a5ccb8ad22d4cd16d2e42a2a7a3a1523345a9ea7b852c8d07f57c28d511524d4bf 100 0xc004030002001 91 0x107511855241101] (by decide +kernel)
private def s260 := R 7 [T 11 0x1411493647588e9d217e708554b29923a426c5f94f384504a99ba0bb16e4346ea9e5b4989c61c66d9ee1d619258cb311d14e1d65fae623a16554ca09114c4fb14b29a95835ea0a625b4e311d29a2da31c5eaba336504a6a922a27c90d53ccf 121 0x4000020120081 107 0x100114515341181001,T 10 0x10d2aa14d731552a25b4849532244249b099b325fca58a994a3146685593aa793d 80 0xc00403000000280001 91 0x7401857dc1041] (by decide +kernel)
private def s261 := R 7 [T 15 0xb88a902cce9584c08a7ad28e89909395639c4c9f22725a453c6e94323e4946c8ea1b247c5f9691692724685f8eafa8b88a7ad2d699516231219ab49f20b6a9eb4884ac28e850c929555a458d890748e11b2ea8a95844257153481 121 0x1000060020081 82 0x201000000201000680300808040001] (by decide +kernel)
private def s262 := R 6 [T 12 0xa4a661ea5dd430e11eaad8458b31de40d6309f16b40d4f06ca3a2ee58ccd1c217e7a8bba9e478365631c22baa7a3623a384a784cc519a340cae97126a2b87c8ef2ba4d47511d29ec18ae9712c49d 121 0x4000200020420081 64 0x10200a08a1a08c000000000000001] (by decide +kernel)
private def s263 := R 7 [T 10 0x518b194f2fc5886499a16753c2ce5c95351ceb09b1672fc1a28f8b39732fcada8e07b16e5fa6616356c2c65facea09b62da60459d47282678554af9570d95853f15b316172365635042a46c8c953cd7 112 0x4604810001 101 0x2108440d00664d001,T 9 0x2b652c870a326d8b16747459d090e5897584aa93d0b49a25acbc90956d271350e527a3858724e52d4f 99 0x18408020010005 93 0x11001d01655110001] (by decide +kernel)
private def s264 := R 6 [T 9 0xe720a2d667862d3f2ce6488285e99e1be2d4c92e450c5e8558bd414156af88693f2cea19921366799a1374d48684d58b1375ad5330c2829f8b89532ce5e8b39a227e50ca0a1a1412a45a8d94d42d4b393740ce1 113 0x10000006002408001 109 0x40d0063501] (by decide +kernel)
private def s265 := R 7 [T 13 0x2123127a94f0c917a534212648f550412a648cd0cd1ea698e71d295850503166302424bd57457c8f8758cb1a6304bf36c19a5e9de4e85f8b305e9ae17a594d31d28183345e9a63a52b1311ea30c669de03e97a365091ae1b27a853509334db23c5ecb594b0c93ac324e91ce0de2bc8f8e91ce9595d07f19f2be5bc8f23e2fcdb0db3bcab 121 0x200000040020020481 120 0x248a1a00c1,T 7 0x51c2dc3ecc71ae82843895146ba8bf0c7ad2524cd 97 0x600021020080400001 115 0x1003401803] (by decide +kernel)
private def s266 := R 7 [T 9 0x33e3ac53b4e17e36c38c7714ec38b78e32dc29c5ba9e0adb3e5f93d29e738cf8b5146162624738cf91ebe85459f0db12ab48d90a316a1b6255692746442e2b4b3e40ade3c547 111 0x40c008020401 123 0x1001011474159,T 7 0x1671ee36c82a862c29e8a187aace5854d 112 0x104000004204010081 97 0x4081400d0060040081] (by decide +kernel)
private def s267 := R 7 [T 14 0x1d24246c86f8cd13d365710e9212c083bccd17ab485eaa22129c80e4b89862ac684751712342887b9391e26554d0b314f2a50513219a7c84ec939b238c24e778d9334bd1bc49c2fcc708698a7382ecc10613ce1ecc537c7187c8c736430c468b13344b 121 0x200001000060020081 64 0x804001a00c020201000040001,T 9 0xa69a235c6cace2fcba857cb2ac2292a699a19a31ce9 119 0x1000084080201 94 0x2206c1358240209] (by decide +kernel)
private def s268 := R 7 [T 11 0x13d2e22b65dc2b65b8a557c56d6b47436a7186d8eb9d229eba8a7b76b78f105f8b167cc887096b3a41c6468a336d615345ac65cbcabe58cae94916f56c2fed99a116e5ac2ee314ae8f1234638a336d61504584254584a35d46245b5613a4584db15f2fd35 107 0x10080080204001 125 0x410554d857,T 11 0x56c2b6868f10af2ac58d8f3463b86318b2b6bd8cf97b2964f93f 105 0x400000210200810005 99 0x11135059150001] (by decide +kernel)
private def s269 := R 7 [T 12 0xe91ee52c3dc2c66190929e7494b2043dc5a4b099a52c3347b94b1bc3dc674b099a52c8163c3ae6ecd69d229e7b96e19a52ca505a8cb3466198732ac48a58dc8a5b8a2e8669020de205a10c117a5bca191f29e38cb714b294f9 121 0x1080024020081 100 0x100000904821a00c000001,T 9 0x33d4717d1e2ab9771692f23525ccbc8b295d7d45a4bcbbe4a8aeb3a61d6f 123 0x440c408021 115 0x10000009103401891] (by decide +kernel)
private def s270 := R 7 [T 10 0xe1434729350cc9f2574a49350e920ad18c61d217634cc122246c1ec748c122246c4f0e526a31b1e0eb2ae4ccb709da9634c999824440d2444bd1923851b59c50ca896d0f94947488293b29a5b8759334449f 107 0x1000084080200041 99 0x1000101113505d510001,T 7 0x3bd832544448694729a588af9350c7534bf0c914730c31c649c24c4e9 115 0x10000c00806041 123 0x40001041451574119] (by decide +kernel)
private def s271 := R 7 [T 12 0x15e46a9a4d4a09b61362bccf1923025b42d43989b15ec59c20e61a617c39b1626c424658db2bd1d0a09b61929e8bf3d43a4172aea560b5594a095f0748954246894153455d5d59c55caeada1572fc2aecb98b36c384e9109266575675553b 91 0x100840802000400001 99 0x10001113505d110101,T 7 0x888f118a4146d8888b719646cbd0a494d59c2f54726657d95 107 0x84080201001 97 0x8421004000442d0062048021] (by decide +kernel)
private def s272 := R 7 [T 10 0x14b36428ca91925e85b864905282548325552da5986c8b899a3746593e0aa952bd8b72be5ea7e1522725e89f0679522cd6d05eaaead9434d433c52c294bb1eeaf84f8cf55c27c67b1e2ba424929414fcdb 113 0x102002048101 126 0x2286803,T 9 0xb9ac29382f6bc94d5cc535a353c19a2dd3d0d79732febd9a32e2b08bd9a353d63 103 0x201804802010001 109 0xd0061111] (by decide +kernel)
private def s273 := R 7 [T 14 0x6ca960719b23254b444254518b10ab23638d3d07089d102b797d15638d4317547c50c3654b083b062127b8bfa964f56b17558d615045cc316c497952c589550719eea182056f2361b2544658c938d3d4ec2865549b15a1892d25c44e8815bc5591b4f4544b4a9ea383154316953c3653d0d958505 94 0x100000120100408000001 99 0x42109443401a100001,T 7 0x7743a8a1957654132a18afa362dd050628d750c654e932458571 97 0x2000080021020084000001 115 0x4910b421891] (by decide +kernel)
private def s274 := R 7 [T 11 0x14913f5841615ad3f0c11d2a989ca8e8f82bd470b52aa324a3aae2f65b470a3e0a0936d396b2ae3cd6f56c0ad2a42bcb726a7d834d5b23c4d4708d316e59ace0bdace5f42f9523842deada6a26cbf05face2ce54d6f09f09b5bc5faae07b62c62d674fccb 99 0x8408220010001 113 0x4000440d206091,T 8 0x11a28613a9e99217350c5cd5347c50c718bb9062c238c8d0e33250315f46c2b659d5320638d0f 109 0x801000000060020080009 117 0x21000011022d08621] (by decide +kernel)
private def s275 := R 7 [T 13 0xc4afe5bccf8a999e16533c5e8c91c23e48509f33e5bc578f617a414708f91c41763149f96135c344e11ca15e71a221d620c5385793f38c0b6bd8619221c6b487f2cc394ae9491f24fc9b2dc15327e688a917a3e4e11e209b2f4dd1491f24fcd728c38c4fd8922219eb28bd20a3e4ad 123 0x4009408021 76 0x801a00e298000000001,T 7 0x17b2d28187c8c926a8791b0bb1be3e4889653bc32507 109 0x2000000060020080001 97 0x10002d0862108421] (by decide +kernel)
private def s276 := R 7 [T 13 0xaf97246c7186dade1a73165c91b68c2faa38bc8bcafaab836d8131234667d7957c3447c8e50a308f14eb48628bd55cdb5bd5d0bbb3e33c5f50f0c319e38c624bc8cb979255df15d16b19a43cab8dd19e5dcd11ca3e59d5bd7b 123 0x4408408021 115 0x10000009503401891,T 6 0x32223615a5187959cba8628bd1772b4db 108 0x20042440100801 97 0x4000440d00630c8021] (by decide +kernel)
private def s277 := R 7 [T 11 0x264630f627c3d4a68de0de0de5e84e90e2ee3d8a791f27c3149920c18b332434a517a3787a86b14f13c2e8f60f953c9f0544a553c8f85291159c8725c29e23e53dfb3c271c5b139212265ad0689091ac2e8a307d334a9099444ab 99 0x18008060000005 80 0x3a00c2bee0820801,T 6 0x3b665855b5616a3045c4e519aad85a54327a5057b 97 0x65020080400001 99 0x41440074059444401] (by decide +kernel)
private def s278 := R 7 [T 12 0x51c314db1853846e8584e106eaca50470a8605d86ada8708fa2554d28c1ba9c84a8c51a6375432645245243ad6755c1c24d8891a2a1869426c5fb665dd412e25f425cf0acab08708f11d6a696e28e524136698db1aead8ad96916a5245d8f150c2de5a45a9b350434d770fb92e5cd65584f3 94 0x108104420000001 86 0x823168031220004001,T 9 0xae925030cd91c28d96f55c62d5f0bd91e0cd614bf96d46c27447b16a393f 121 0x24420089 119 0x5248904340181] (by decide +kernel)
private def s279 := R 7 [T 13 0x17b5bd7f0655892a2b78305a91c6b896917126a54c5a57729633ebdb1617b5c45ed695fc2f6b495d6442fea88b8b122de9a8688e35ed794dc2e25a53728eaa837cdf99f4dc4d4a8ade51d5b 115 0x8040800806001 121 0x4004000550d4471,T 10 0xa794b49c53cdb9872dc3043acf29cf1bc3846793647ca5a8e0a9384434cd5dc3c4d7 97 0x21020080400001 115 0x2008421083601803] (by decide +kernel)
private def s280 := R 7 [T 14 0x19e62c535613847882ccc339431c828146b595b2f6708e51ba5984c8b71463c4748e530c1ba59472a4e5b4375092ed530638cf26c2aa584e11ba394b31272125da7e161282709094d40a09662ecd10a3166639c2394f9 123 0x4018408021 107 0x4400740585445,T 7 0x24e688df0b19a27085e57b24e37c9f9ae15a2dccd 119 0x40180080a01 97 0x1011011d4565111051] (by decide +kernel)
private def s281 := R 7 [T 14 0x54d9916b0929b1342af8c39a959cb5afa2ce5f4baa9a0b5b5a685992ea615554e413d6e4d49995bc5bcafad629ab39550a5b32ae87494d6442e6d699561427aaf9475f5510a68b7973544ba9554945a8c316f2ce16723dad1254fc50c928f35555d0bf8648dd57cb7a7a192a193f5ad89 112 0x2000000000004204010801 115 0x212a200004110b421891,T 9 0xc72be56c618b7153141664d49521532a58913d282b48d9 112 0x100000000c804010003 100 0x84001a40d220201] (by decide +kernel)
private def s282 := R 7 [T 11 0x8d102548619092b4684c48624d70c332c6c91a5a8849321551e647cb515a7c8be8c4aca19e4ed352c41369385a9ae32a21c4c93b30cc90a89520bf2a4584b12142c2698a91924684fca5ad6424a7995274e1 115 0x840882003 113 0x400d006081,T 7 0x2be5b47785e8c95f437464a820c95ec77a9a0c11d2638df16b32535 115 0x10001800826001 109 0x10003d0061119] (by decide +kernel)
private def s283 := R 7 [T 11 0x2b61764e4a5b6a35a2f44cc4cc93aae2f2a598e2c62f25d54b2ad8b0bd15b296638a591e17a55afa23a414a688e9e925453455c9c8c123e2ec62baa7a4a90a6a9658cab8ab8a6a96fe83349c91f124414be91d25cda94d754335e92f561 119 0x180080205 109 0x8021080010042001d2168111,T 11 0xcd17a3147c9872fc738479bead813529c479d2098b3e648c52fc9e9ce37c3349e99ea7943 121 0x1001020020181 123 0x11474119] (by decide +kernel)
private def s284 := R 7 [T 11 0xc395b2c6b89535242ea335651615f54f1492e2a585d54f062a9654cb1ac2a085847116123c4286c8584af1412ac539a251827a5293f364698a48f9344ad0aa9b23441d682cef92a2aaad9a64ca862f2604a48a4a36302244528cd584c1 94 0x128100402000001 97 0x400d8063048051,T 9 0x17332ca184587d38c6343783246299337d7347c2345ccb895f374664c93dc59c71a1e16e3151b 109 0x3000000060020080009 97 0x11022d08621004a1] (by decide +kernel)
private def s285 := R 7 [T 11 0x22c598a595b31c11631d4f63c544a093d68c2cac0816eb297d50d690166d198f2d55527a2c6a1b128684f4a5a1a017b9e66c6594a1732de5a9c227a545810a721eb69a215f68c9282045682498130d5b236a8941024bd266d4b31d71 100 0xc804010002001 109 0x4010042000d0061101,T 7 0x5d8d95a4bc8608d916a1ae66a221ee3355f1512d260505 121 0x200400024020089 119 0x4328904340181] (by decide +kernel)
private def s286 := R 7 [T 9 0x6b84ccd713937d4709c8e935c3a4629ce37d4f09e9ae39c2723a4d71be18a3a4e753c27a6b86699e18a334df51c8f04f5972fe56cd705a94b0c55fcd714333d470b6b2e296bf92b2b69f8a593d17f1d23349e9ae2fc4f4cf53d0d 121 0x1020020181 123 0x4001000400011474119,T 13 0x39cd082ead99a12e254ccd1434742c62fc8e9433346c8c54247096e286be8b0a6a23a3d4db 119 0x20480080205 126 0x22222822a6823] (by decide +kernel)
private def s287 := R 7 [T 14 0x869530bf06d9c605f99a2d5912964f50d1e26b87c9351e21624f50d2de15515567cc89b64f49729622ccf0a99b63e49a9beab8be8ae8db5bc78863cbf96f35c738cf435470e716f1c67c8be8e31e29a83349e9ae33c73a1a54d4f 121 0x1020020091 123 0x1015474159,T 6 0xd70d762c62c71ac21575849eae60cd3446fa6e1be4cd67 109 0x100000060120080009 117 0x20000010002d09621] (by decide +kernel)
private def s288 := R 7 [T 12 0x5d8f92a63a4c08c0ada2822c6c29731535b51f0c316a37cc8837c6cb26284d48e35c42dec29651852cac5963504186c59635455b05f8c29c154d752da2ca5d541061ada595813222c65955153c1635d4a696560543 112 0x4c004010201 109 0x800000040d0060101,T 9 0x1532fc26a4156315e11d26ab597b196d785796356ce315b15b2fc5349a99638d4f 115 0x100800802041 107 0x41553415c1001] (by decide +kernel)
private def s289 := R 6 [T 11 0x3066245c55b2c654c26455a9650454d4f0559462b41b25598227a3045a8a58f73446c932a1834c6ba8628ead86c8d753d110d318e35c4f82b45489a94b2d4c7264e9 119 0x94080221 94 0x200680318240209,T 7 0x1570bf5dc11e27c67bce11e33c5f99263d7f 117 0x10000300200851 126 0x3029a2be833] (by decide +kernel)
private def s290 := R 7 [T 12 0x34c6d8b18bf2aa18656d6d5a43a47cb021d2b083a444ac2605350658bd5a47c8e91b2a68c095150c55ccb8f70b71ee4786d8dd1f2364748ca1b637c6c90229a5843dd6b2ad490d31be2f47885b9352d636cdd0db36541 121 0x1000020620081 102 0x20286286823100401,T 9 0xc297d50446cb595b5a4b08a89810aaaea16a74ad27c855d692c25352b0518aa97e5e8998a719638c9d13d2d45a4c557428d35 99 0x100008408020402001 103 0x101113505911011] (by decide +kernel)
private def s291 := R 7 [T 11 0x2be578a90b718a4d4e514d19274856cb3aa21794dcb3a6a57cdf1352be718b38b72f61d24e4718f91bea88c52be8d8b387c8e543d231351372867c80be5594e2825f9ca31a18a57c6183c8921b43fad21a257d0f37c5a4cf90f38d03 92 0x2000000c00401000020001 102 0x100000080016863128401,T 8 0x2ee53c53c474c094f5bcab0a7ade664c70b595623cc08668b51be23c63aee53d61 107 0x100800a0204001 125 0x410554d057] (by decide +kernel)
private def s292 := R 7 [T 14 0x6998a05b9492be32c3e9522b4c73a415a748a33643147184a94b27a6c95e16a364414c51113042aaa591d20a5e9ae0c7304304d71c62ea322518e8a964f4d9294364332b09512928e85a4bd14ab28af94b18282831d495346e46c8548d9664a4969504cd 119 0x1000084080205 97 0x440d006a048001,T 8 0x52437c698d94744e5631393d44d4b89c22ba4d54f 64 0x800040004084010200000000000001 126 0x4080282286823] (by decide +kernel)
private def s293 := R 7 [T 12 0xa798ec597d2de32a574c289585d4a719a2cd731ae2f671b1215635cbf863ae634e5ec7b8e138d710a7af65ac95ad2af8ba96d0fb18e5bd5d09d14b31d7109d2de2d63ecc75a547 121 0x2024020089 119 0x4224904340181,T 6 0x66cab1432c65d88499f2c6a586b92530e5e57b1792ca4155b 121 0x40000080004060020081 109 0x10002000d0060101] (by decide +kernel)
private def s294 := R 7 [T 13 0x1410ad0b5bae469ab32a28d1d0c0a9a504cd14d3843da75c8d38265451a9e0b89795349a96b282998999c328c504b51555ec9d0b597b474534e10eb96ea78f523c2f4698c517e2ee58cb699a3d4708bc94153c81 121 0x4000004020420081 120 0x1020020aa1a4ae1,T 6 0x2de3c4654c735c59429e63af2504d90ab17656cdf 121 0x10260020881 109 0x40d0060109] (by decide +kernel)
private def s295 := R 7 [T 11 0x30e24c5b8ab2d4604558b72b4e90724ce8a661cb896a1465c9961952645b4ab04a9322acb934c1714948d94a272498568952641465a8b918e2fcab3445dc2dc8f92b156b18528b5654d9 117 0x210200885 94 0x200022168131024a309,T 8 0x6396f5dc8ea220e95f43a57746c2dec1874afa2223a57750c3a46290d19e2d525 112 0x180004204010081 97 0x800080400d0060040001] (by decide +kernel)
private def s296 := R 6 [T 11 0x2a2638999411512824ccbd14126668ace18955431d434345a4b08c395b2ce5853905f98e146494d11672f5511692c299aa62822aab88614a921a345614fc21c64c9face5cca18b591131eb0a062a655c54d672e650d35 112 0xc004810003 109 0x8021000000040d0063501] (by decide +kernel)
private def s297 := R 7 [T 14 0x10e2fcbd1f20c752cb38bf32421c2e4b08c732669cab97e708538c713e6d8bc9890950f2b39832ea0b91365789f14e18a639b60c73c21043a97914f2a23ec648d318e3db7629616a52c6714b1eda706294b4342ecb093329a3ecb964c392298950c75c5572fc990a197a18b2e4788c73242e436d6118e708648c73e485 117 0x234200801 71 0x2110350195301040008401,T 7 0x57cb18c4979302aa88491d56c21237d6529aa193d 120 0x80c0040103 109 0x810002000d2060101] (by decide +kernel)
private def s298 := R 7 [T 12 0x15f2feae96115d2c23485856b24a5742d43248f93a374728a615d2746e8e509c3946967430c2feae87a15f574691112ba59c536cc21e5bcaf8cf54c57c87aba19e57d6761c2aad18b58c354cbd96717f5755b 112 0x100000002004204010801 107 0x108000814910b42189101,T 7 0x793844697211a9c8314e512a2726893219a344f9 109 0x800000200060020082001 88 0x1100000120005a10c020001001] (by decide +kernel)
private def s299 := R 7 [T 10 0xc31ae634c8995035d676545ecb3aee0e320e35c92aceb18654d89be4958b6245ecb3991167624beaa231e5ccb797b0b397b61c9293358c3466c5a917b2dedc98962c5f43c46b8c7644395895dd61 109 0x200060020082001 88 0x11100000120005a10c020001001,T 8 0x4389b71c5ac2f84b10e26d9f18d58c61d4f 71 0x4010080080604000000000001 125 0x800010550d247] (by decide +kernel)
private def s300 := R 7 [T 11 0x5842a42eab4989175504b094615d624625611615049950c1a65c823c55ad26241b4b928c624995342e4cc9712820bd96b34cbba560a32e4db62462561494344585411411865b8a094d2645852516f156282a996128d39 112 0x4204010c01 100 0x887a00c088001,T 8 0x31c67d6132ce10c59561b23049a82accb39468ac26b8c3 115 0x5800902001 109 0x10001d0561515] (by decide +kernel)
private def s301 := R 7 [T 14 0x7c8a493513d8f06258f2e268cf90a952463cd187bb6e9a91628651caf9b616b4cc7ba560cb3dc5acafaee818ef02788b1b6c782be5ba3a51c57d4f1d63852b1de2d658caf8a7b1e68c95a061413145e88e8c33041a436d8114f17aca992ae8a78eb1c29a8b18e15c49d 121 0x200020420081 126 0x1020408028228e823,T 7 0x1352861261ec6547296921ce10b394b21c5f8b48b92c423aa8943334bd 99 0x8508020040005 107 0x110350195101] (by decide +kernel)
private def s302 := R 7 [T 10 0x3ac4d8d70558cb59c9f850d672ba5c54b67c2722dc65ace51c5856f58c264568b097532d270eb1561326594b53c2b45c85b85c946494569021a22b462cbb963314234a69724c82dd4d0ad50c928cb294db 119 0x20084080209 97 0x402d0069048001,T 12 0x17e28c1ae4d4af1966d97a15f2da56cb1943196698d71b6628a193f1433ec4fd4113f4cccd08d9b6334d9 119 0x84880205 97 0x4000440d00620c8001] (by decide +kernel)
private def s303 := R 7 [T 11 0xd31c22c25a4cf1be2d2324bc9ee34a0c92f254af637c334d30d7385030d32f61ee709f20f720ab48c09923e43c57957465cc38df0c7aea414d7069aea334c70c53dd49 121 0x600020120081 119 0x114114515341181,T 8 0xb296d3021c2c4939032d89324624e12caa38604d7073af26054f1c29a8a79652f221253cc91ba2f2594c499a38541 121 0x4020022181 125 0x800010550d047] (by decide +kernel)
private def s304 := R 7 [T 12 0x4389929a15a2e44c85c94b18332a438992e25289f14f2c635cb73e42c67c8554cd17116e6ba3a5e829415a528b726a5ea1208731c78a3a0f9534a09ea13a3c4d739c2e458cb694f33505 101 0x16002008040001 89 0x10001d056111900111,T 7 0x664c8975296798e90be9465d4a588dace3a4e1 107 0x201000084080600001 115 0x1000101113501911] (by decide +kernel)
private def s305 := R 7 [T 14 0x4e8c517a2d421c4d8af05f9b321c4d84d95e1f84389b15e128958e613f38e4389f8870e6d984fc5f13521c39b3ed586892564428d0f087a5659d5d5b42fc2d43a45f8becf83d8c907b332325c715b67c4fdb321c4ac7314714756c9b1672bd81 99 0x8408020012001 97 0x100400004000440d2860910001,T 8 0x8116520a4a89f18f2c63d4a90c90d963cb197a1433dcba9051d27c8ef 121 0x4000801400024020081 126 0x4004412086803] (by decide +kernel)
private def s306 := R 7 [T 11 0xc59730b913a23c788638f15c4d1055b322d6c582a4689c24142e65597ab08f14fc494a08d10e930ce505188f1d2ad874a8611e28c74ac29a826cc70bb2e429c929412acf9 107 0x184080210001 109 0x11001d0161511,T 7 0x29e29253d6b47456ca7a8223a385350e116533547 121 0x4020420081 120 0x81020020aa1a4ae1] (by decide +kernel)
private def s307 := R 8 [T 16 0x2ce92933078ac65dd550c2a9650c615335b49e8638638c31ce3c483aaa4f43b248d330f13454d6047a4534610c51ced889e96d2642b429ac49b935215af485229a30857cb6952254990548952658714d6c4c30628c26c458c8b13d30c62cb69632656b0b696b19655cf70a92da57829a54af657cf134431c81a4ab882daa5ae223e50cad8bd97162c31cad9071e230cb39715dc30c738c720e3358153579 100 0xc004010400201 117 0x8090002d08601,T 6 0xa1957394394639353ac46c3949fa866c85453509f4fce9 125 0x2502029 115 0x1003401a51] (by decide +kernel)
private def s308 := R 7 [T 11 0xb89852e6a9858ca9a9a4fc47c779734cca8aaa0a71962fd0315146c12a6cd632a64ccef59c4d4a69515840d93bc314f754d371530594b9624a89792c2818708544b91b2559de3cd43 109 0x60220080005 104 0x20001a10c02001,T 6 0x618baae218e828ba9051eea68d6874aea4f5890baac653d41 107 0x300080480204001 109 0x51454d0460001] (by decide +kernel)
private def s309 := R 7 [T 10 0xcd20a5d43766b4cd1ee4146d465aea0bd3dc669051cf1626d5751a420acd8baabe2ea7387cae629b923420ca7b5650f91522f57d0be99a3a4828e7aeafa8302d6a224145d51d20b3e275c288929a627d7d72495 121 0x801400024020081 85 0x40000800882410d0060000000001,T 9 0x57c554a9a722be68c346bf95f5749597b2a6a1866ca99a230c23d5d1535ad4d 112 0x2000100000004204010801 115 0x2108000004110b421891] (by decide +kernel)
private def s310 := R 7 [T 14 0x1530cb59c1566894f0bd5e45dcc356c20b3e645b6e6ac6ac56ca379c1ecd99656c46ac51b3e196e1b020c327a3954f282c68619412f2ba860d8b1962f230d5b5a414728c4d8414a313645b161ae28ec59560b551cc19960f9306282708d723a558cb6ad3f 99 0x18408020100001 109 0x41000001011001d0165111,T 11 0x5693514d26a74856ccf9953162fa468a553455cb1143504cd09f8a55c456d35161504c5 121 0x21020885 94 0x8221680312240041] (by decide +kernel)
private def s311 := R 7 [T 13 0x16f2ae4d454ca48a1a6a748c50e918a504cd1353442c462c5893513a0972dca53445c4a18694c493223c5b9435042ce9c9434d4c512514d2825b99a165264dd36c2d45f4b114a19a3454d05f8d759c95a6a504cf 123 0x8408221 94 0x822168031a240041,T 10 0x1652ee1a2604b29772a68284aaea16e5dcbf1771f65546ba7a2ca5dd4b 97 0x400021028080400001 115 0x8021003401803] (by decide +kernel)
private def s312 := R 7 [T 14 0x1471712d2a98718cf55459d410bd0b39b2524db075ace524cf0ab13e1b23346897a2de1a2b39b612b31c7899e5186285bcdb2ce2fcd905c9f64cc5bd413342aa57ca38d7172594bc9b2152639a23c4b713f28e1d631d6732d4d 119 0x84880201 97 0x804100441d80630c8001,T 8 0x3d45b48e90e11d2da5b936e38738d38e7624b8b3e30e39cc31493125c563 119 0x4000480080205 126 0x22226822a6823] (by decide +kernel)
private def s313 := R 7 [T 13 0xa530265469cca8751112645fcabae2b68ba8bf27aa798616e2fc29a5face3ec59cab9962daa79d615b5ec325892da2b653d354243bc3a54f49c0d15c4b10b75047c9ea2220eb2567b93d1625b89c9461a62ec7599608a1b4548f93a4e1 78 0x80001081004002000000001 64 0x801a40c102000800000001,T 7 0x16e57c2fc619ca1625dc5c4b59866886ba0628638c6b9b611e2fd53 112 0x4224010c01 100 0x885a00c088001] (by decide +kernel)
private def s314 := R 7 [T 9 0xf6624a98c49532944942e50923466cc4884aa64ca9a2d2584b8857d5d16949468909534b113924a0b359cad8e32dc15323d9f15347c5785b89915b28d6f50d41 122 0x10810043 97 0x442d0060448049,T 10 0x2c652c346b19234f45a42f2c298f3468d94b2c6a782ed63276b3943 113 0x806402008801 100 0x1a00c220201] (by decide +kernel)
private def s315 := R 7 [T 10 0xb71860a8abe4ecc30b091a474cf4d48885f85a96e0b557c9d9867c84d46249aaf24584d57913553c3359529c19aaf93b30c172af9832763e431c7cb2a4d4b53241532746688d53c84854ccd30c4fc7c9352d4e1 113 0x2502008009 115 0x1003401d51,T 8 0x3357710d34a16cbc94d53c2a62e56931a2a6bdac616a2acc3 93 0x600201804000401 109 0x1000001d0061151] (by decide +kernel)
private def s316 := R 7 [T 10 0x52c61818eb297d0bb1bebaa822eac08b1aa20c70c759431d6d52cb99632f6bca9e3162824fca795758c504abae619662d5306ba8255ca98cc8e91b25e54f5ed61 121 0x264020081 109 0xd0060101,T 7 0x2dccb0e12466187c97e1c23349d8668519521fc708c553ccf 114 0x300900c001 107 0x340185655] (by decide +kernel)
private def s317 := R 7 [T 11 0x990a5162595711272f44f4e10b39d653c624b89513847a83ed894252516707aa563ecb395a2ce92aae1672c6708ca9d63d43d5094e45b462cb696338459ceb24e1c2a7a2224e4240b32ecc5384e9 64 0x200004204010008000000000001 99 0x10034818204001,T 7 0x222222304929f23945d4889c213e30c4d4c9162384e9 92 0x8000420403000008001 115 0x3000101113581911] (by decide +kernel)
private def s318 := R 7 [T 9 0x5cafa1aeaf98317d26a2fa60c7b1832359b0aa95e18a2f48298e3345aa3a38a6e45d42d4e96845bd1d0e94d468c3a4b95f43a5055dc17e335750a716a7486659737e4ccc6ace41553 112 0x10080004204010081 97 0x80400d0060040001,T 9 0x5dcb5a220b72ba8294b2ea10d2c2578e13a5350a598e3c51d09d1c63c54d 115 0x110000c00802041 122 0x28a2ae8233] (by decide +kernel)
private def s319 := R 6 [T 10 0x27a50cb38528b48a9334344b953c29c5f8f74ecb182a4cd17214e3dc5fa7658cbd16e0bd0ab1262f4b90539963446085b4b531ca553c16e608bf09994112627c5b96a639ea0a73042d4d14ecf9 113 0x6002018001 100 0x87a88c2a9209] (by decide +kernel)
private def s320 := R 7 [T 13 0x1be0dd93623cdf1ee1d667a860cb97f37c9b0e71be47ab60f523c7b8cf32c30c18613c3f88f384758bd95b1966998e18729c4d9ce2865acad8eb37c3ac6599ea7851851aea1c29e8709d217a504cd13152cef 121 0x1040020020081 126 0x20000028aaae823,T 10 0x1a6274728cf32213a2ad790ab13aa788189d156ad8adade0e953caa85fd5156d53 115 0x8040800902001 121 0x410d0461] (by decide +kernel)
private def s321 := R 6 [T 13 0x18e33c14a2dcc719e5a85c9e20fa4cc5a8438731362364cc3ea9e29c5a98e33c6197a0f753c31d331861725a9c205696a7c8638bb0d21e5791612a2444b93445e4165690f22e4cd 113 0x6022008041 108 0x81a00c6203] (by decide +kernel)
private def s322 := R 7 [T 12 0x16ea19ca286286649ea0991423443348f0ab29d4338428ea796b15341488854c9b172334c913b384e90e10a4a86584b70e51ea60853c53d8b2fa558b397231c70829ecc95631ce54440bb57cbea9e2d4e935c0b313635d432ae5ace50b738429cbc96b3a4cf 128 0x4a0481 101 0x400d007555001] (by decide +kernel)
private def s323 := R 6 [T 12 0x1b64fc634b491e2064fcbf56c2e2ab8b4ab62f61c2b4aba1c2375514ac2d2544cc9352ba8189a8f95ec56cc3a561924ac7095d4fd4f0aea564fd7317b0db20c5749a867af64788194e29e55cae9514ad43 64 0x800000204004010a00000000000001 113 0x10000451d246081] (by decide +kernel)
private def s324 := R 7 [T 13 0x21e1ba14a628d11be8189a8a78df11659c530df26a3989a8c61be81a661be2ec818cb1b65189f8a3a1e37cb314715b4d4c30548b1394594a0854a3a414d114123a41456d35314186449091392a4bd1353a599 85 0x1020020480040000001 113 0x2000000004410d006181,T 13 0x16127a554584aaafe1611823d48895337e0c11b2c195368c5449ab2a6889aa122a2b58a59355e55b 89 0x6502008004000001 77 0x11001d016551141110001] (by decide +kernel)
private def s325 := R 7 [T 12 0x624b8965384a094d20a2f650c50db30bcaca1824f58917b5c4afa4e20ac08b89055b42f66b9431debb8bfac6918938f52120f142424e5ea8224eb290529ad989388d1621096242fc719031bab897a53482b8a0b51e92344ca822c4a690568493 121 0x80004060020081 64 0x800000020004001a00c020200000040001,T 9 0x29e27a50d8f0a557c5557704696950c48d3d62452c9eae259418ec597729e58d41 112 0x1000000c004410201 109 0x10042000d0060101] (by decide +kernel)
private def s326 := R 7 [T 14 0x1490591355dc83cb3a86c081796116eb4882b1a5742d68293d17e18a664c695d2a2f38525812a2e7a361762dc658cd18a5dc62d6705b8cd71432ca70b75ddf30cd1865ddff0b718a3c4b0b9e2c2dba662d22a21286286290917e82cd2bf218a695c516431451df938a39858a8620aaeb3e1612e43b93d15d4454b 63 0x80000000000000000000100008408020040001000000001 74 0x20000000000200000000202226a0baa20220000801,T 9 0x2965047c8759860de0661bd732be52cb50db29250cad94f34c29636cd714f29cc91432b632c97 99 0x10000000000010008008020400001 85 0x40010051555d0460000000001] (by decide +kernel)
private def s327 := R 7 [T 14 0x2aac88a48a4b062aac8962149664b28c90f221c51ace2ce5254b16f27e9e82aac89832c421c518b159c644c19672fc5fc5f96f52c6daae27651c54c62a7e2a2a5a4a1092f436cc516727e52c9e9353856105b8bf1b6424bd0bf27a274e118a32575 101 0x2102208004001 113 0x400d006189,T 9 0x3a4869052fc6b8cb0ab97e2b45d8b53343e4bc9392f4256c49572d6534c9 113 0x502002008501 126 0x228e823] (by decide +kernel)
private def s328 := R 7 [T 14 0x26a3c4a9858d8909b1ae604b69b32c6b48c7af22de18ab9ae2aa85e4c096947c5e4c09693cc3c4ef56c1de5b49aa8e1a323e31d892e2aa95359c664b885ca6a32e33ed49991722c6b48e954c5c54b05dca95eca98634a95c54d5841c63e5031892f2584f30f13bd43 109 0x160220080001 97 0x10000010000d0860104081,T 6 0x3646084c9ba23a49c7098a0c14749390925430c848cc935384b5 115 0x2000000840802003 64 0x20000801a40c102000800004081] (by decide +kernel)
private def s329 := R 7 [T 13 0x50c5cca994317c584b486cae22a63cca18961c654ca18bec58b09372862c24dca186e286258a18bebb83dc73b525b4c08b6bde3025a58b12329650d7714b286e39360a51725d87c99a3c42aac49692e26cac62e648cb19432bc1533bc5451b13f29a81ace20654d1f26e165624c095150d95 83 0x180880200004000001 97 0x810000011000d0860104081,T 10 0xcf0ab1622ec7d0c2a78648db4cc13a5c8cd17653909105222324b5 107 0x100000084080200601 91 0x1113501911000001] (by decide +kernel)
private def s330 := R 6 [T 10 0x13f06195d35d4f14329ea3864c9296b29aa7851ab67382ba6ba9e29e9f94709294d53c16ecfab67393a15b39ca38a19332f2a7a1a27e1bea382fd5b17f2d64954f39c81 121 0x4000001020020181 123 0x4000000400011474119,T 7 0x51cc35b418b2e4b795330d630b7aae5354f 114 0x10a1004801 107 0x11035019750b] (by decide +kernel)
private def s331 := R 7 [T 16 0x3843343046c90511e1bd7f0a5b1667cbf8b4b5e57831466b02302708f51655b55f0e137d2b15f1be1c23d42bd6d2cc15f1be54c5a9411b262ca11d2314e116d3348f56c34c37c6b0be0de61c4155f0f534c8f0cd15a12a7a87098a4185585a9a653a9e0d353cfb 99 0x10008048020400001 95 0x14515341190001101,T 14 0x1531725949c8bd16eb093d0b095e43c4d4a75cc2a25a4a996529a2bcd397729c4b8b090d27a5bb1613327466a3e0ab29d4f 97 0x60020180000011 109 0x1d00615f7] (by decide +kernel)
private def s332 := R 7 [T 13 0x43463c6d91154c54ca0b4e4b84f55355c4f4a990d51c25ca385e91120a535611560d918a2eccf17e12e34c5d9de37d5321a0e931453543028cbd14aa39de63aee1615342c263aa618ea0a9e0b298e435470d91713027c8e954d6d 102 0x201001004880001 107 0x4314343180001,T 7 0x1e29f878a6a0b32ac788b93941726791110939cef0ef222474c7 101 0x10006002048000001 97 0x11011d0161111001] (by decide +kernel)
private def s333 := R 7 [T 10 0x1466d9050549b6568f9051b060b52dc7c87599eb3846caf1a63acdb0d327e829a22ea18e56c3e5672ea4a859cd119e518b0a0a0af1a65c8a936cbd051b0617a179292624eb18e67ace1a63ad050eb36cc5 119 0x40084880201 97 0x4000440d00630c8821,T 6 0x62d6718b5545550d07718732e59ca70d125d61 101 0x6002418000001 91 0x7401857dc1141] (by decide +kernel)
private def s334 := R 7 [T 12 0x18b296478df14128cb517a5584b8b51565d8b093709c96a28cab1725b9a214a21a3785449aa9e4f825c41a9e5dc7b0b48a353c68ca796a424689562be51c9b9512cc3449996e37cc5 112 0xc004030081 97 0x1d0061151075,T 10 0x2a64dc868b925c2cc6588f2342a64d4af8bb5cc9d94f06694e37d372ac4dd0f 97 0x60020180028001 109 0x1d00615d1] (by decide +kernel)
private def s335 := R 7 [T 11 0x63aba1093c4b78e359457c196cc9a731c2f56f070b12594e35549e8b297f1772caa183a46c96a42452d4135c13a4f8bd17331ccb0d71ba3a4fb0baa8214a2f56538d610604f12de2965ad611c6b28b297916f2c6ba85e54b3225d5615054f 121 0x4025020081 115 0x2009003401a11,T 8 0x5b4d716e2f29b8b6ac24f45b5550c59c22a28e98113d5b4c7 113 0x6012008001 109 0x4000000040d6569521] (by decide +kernel)
private def s336 := R 7 [T 13 0x1af12e06dada3855323a5349aa5631656c70c4f4a994a9597e23a4c4fb1c60dd5248e93550c18e7c90d2064d419aa994d2ae16a3c53d4ac0a555d2b2fc69c2da4c49b2562fcb705f9d630cc706d93623c5faeead87c8c738d5f 121 0x120020081 107 0x1114115341181101,T 10 0x679331e231cad16a3142d2698cb16e27c302758912d231ccf2e4156698c747419e27cb91822d4d7 116 0x8000420405009 97 0x440d006b048001] (by decide +kernel)
private def s337 := R 7 [T 15 0x649715b45c4b096d4240c72fccbada4d417ac497126ab09c23d418e2f46eaf2314788e52da1ca1866397d5a43369a89aafab0a9e2e21cab6a963121765b46ea3a3e467cc096d5c5550b098154c384cbae218135c70a6aa6941 115 0x5810802001 109 0x10001d4561515,T 10 0xdb2ae4e4ad0a08fb2f46d8e51a2888af8e146c1c234464a9a1b6ab96e1ca3ece9 113 0x40000102102008401 115 0x400401503401891] (by decide +kernel)
private def s338 := R 6 [T 12 0x9f8a693527a6f8b994616e5d8f718b2c637c9f8b397627a7b9062c25c4f10f72ac58c2f53327e12a2cc749767386293516e5cc56c56c5f67c58468b161be30e99936187584b393d58c97 109 0x1000060020880401 117 0x1110000d04601] (by decide +kernel)
private def s339 := R 7 [T 14 0x4c92a234b90a490d34c7284c98e568c111120a264234e12d40caa990d18e668394b91491ca18e7c95a18931c659052222647096a3046689a18e4f49393311d1f2568a1105222384b50a1334414c10842e4608828e12d4384a699a1b84cc6d86554c558f10e52e479 97 0x800000000021020080480001 71 0x8000100340180100000000001,T 7 0x31c538e89e727c31c614a757c316b093163cd785395d24a424cf 121 0x1100034020081 101 0x4902414d006041001] (by decide +kernel)
private def s340 := R 7 [T 14 0x55c6287a96a1ba49470a1239468cb383e49a9f33be599a32ceb79610a914f2a229e9396a29e29e9398229e49ce554c8f09a8d716e2f47496a30455c55d0913527e879524e8708d71860bd2d233cab8c32b6938d72d417eab8a596a2964fca342472a1a0b395355c9f92e122458938f523a3f8a996728cf1 101 0x6102008004001 93 0x11001d01655110041,T 7 0xa88a88b587b2941ecb953c26cf513514f26d1d 99 0x18008060004003 91 0x107511855241001] (by decide +kernel)
private def s341 := R 7 [T 12 0x524a18a18a1ac20a9172638cb1b24cb0e063acea69492aa17e31d3f0b0a8616731d492aa172a693229250ca693f29d7902a4ab0c51525b8aa8f12363ccb799e638cb0a696e292678f33346d9f6063aaa584b71f22c22fc8d9353cd33 116 0x424401009 97 0x4000440d0062048001,T 10 0xb598b2ac2fcd398b2e4524a891d1435b4c085aca596d5445ad6969c654604b91435a58b0a4ad650d9931c31cf1 100 0x4284010030001 101 0x440d406544041] (by decide +kernel)
private def s342 := R 7 [T 10 0x1635ac2eea185ed6b57ca7b323065acaf874874ad619aaf85745ab422aee8b065c48118917b5acab5bc2d6c18e91ee36c2f46246258515f6d4cd15f3a48f06db061d65ed6b2e257cab05d9573dc6d86d97a3a42be5ad9d189614cd20561 121 0x80020620081 126 0x92692286833,T 8 0x658d11865d84e4b717e2c22e4cf1865a8528b511a6c8cd 112 0x2000000c004010083 109 0x42d0063101] (by decide +kernel)
private def s343 := R 7 [T 11 0x2a2aa9790bf14eb9884a6e0a34248e96350c31c9b9531537943025e4a898e2d4999691344dda153c19a424711431432a2a79362ce5b82944dcb5344544b29632824fc43c9b96a4d9c214f58c53cb3aa61c25b49aae626e5f454dcb3722ca58ca8967385436ecab 100 0xc004030000801 101 0x10100010000010001d00615f305,T 9 0xd912b1b234ccc859d4d5f4ab14323e59c504651952c65b4811672ad530d11b234cb91893025b561 103 0x840902080001 112 0x881a00c88b] (by decide +kernel)
private def s344 := R 7 [T 9 0x1ca11b3253d05a9f238427cc90b530ce907f0de37a2e48f13e66830c7091e1612ca8d91120c5385a8f132cb11a72ae2ae568a8a2218a8d827c9b1c65b85b86284e0f42987f32d05 99 0x1000000100008408020040001 74 0x202226a0baa20220000801,T 9 0x32a1de34c365a716f1a6ca90e1de5443bda70d972cca93216a4acab99e2f4382698aba6a3bd4d 97 0x400021020080040005 112 0x881a50c123] (by decide +kernel)
private def s345 := R 7 [T 11 0x2da49c21a7091d20a53561029ce153ca693b5a42b673ccb9c25ec654a68f920a594ef4e417a55d9520a534b28b4a3a3e55106294329647c55ca599a828604a89860d246a3a2641b2618cd2125e86c8cd3e46f 121 0x40000001000060020081 64 0x4000000804001a00c020201000040001,T 9 0x6486494135c738dd40c958324d71ba9a81fc37abe63c40c244bb2fcdb 121 0x1020020481 113 0x2000000000450d006081] (by decide +kernel)
private def s346 := R 7 [T 10 0x6c8c49792d2365710d91521de54d7d17924ab88744c0aaa4f5892f44fd1d03454b5c418ea7aa6888b08688b505a8d14fca8af2ad8bc8e91b2a7a6a0b8ac253d4b1352e24f4a7ac64ed41 113 0x6402008005 100 0x1a00d221201,T 10 0x2beb29552e20aa9922957117a296b2a8e0c51beaa96d2569d82656b1be53d050b29634c48f8bc97553d41 120 0x8048040103 113 0x810802410d006841] (by decide +kernel)
private def s347 := R 7 [T 12 0xd913d2c230a5fcb0a3e55426469cca90e10e58d710cb24a67ada13233ca6a9e618438dc9a7264ca8cf29a75829446a9a29a589411572727c9ea0cb1b6608e91b237468a121de0f93a54f16156d27 50 0x800010810040020000000000000001 64 0x801a40c103000800004001,T 7 0x5ec8f0669be36469a3619d60c748a79ee5d55317b2363ecc7 121 0xc0024020089 126 0x412086803] (by decide +kernel)
private def s348 := R 7 [T 12 0xad9610bca3e1952d4999411bead8bca86286434718b50529b23a5332f25046fac2b1830ab1a723165ec17ea58f71be5ed5b2ca1c6b1af229656cb197b5442f608431b2e2f6478579ce3427a4a55854f 107 0x980080204001 109 0x8020000000040d0860109,T 7 0xdb2562923646497a14152495a6221a52455cdb35c5254f 120 0x80040840103 126 0x90292286823] (by decide +kernel)
private def s349 := R 7 [T 12 0xc715e2c218e1ec35ace2fc5bca5ab6c58638af6042b65a8d914d2bd6304fd615fc3164597b2d6b3863a3e0c91b231d3503f0b2644e111aada1208113ab797d2c22ce47c21d5b31d1d0a990229647862925274f5 89 0x6102008004000001 77 0x11041d016551141110001,T 7 0x8f9370d10a723e569560b6aa658d1f0e117d47457d092c6a18b19094dc9b 100 0x20000000000000c004030000801 101 0x100010000010001d00615f305] (by decide +kernel)
private def s350 := R 7 [T 13 0xb8a7a2ce57472872afa4754f2821635045fcab9472ce58d715242c2388851652fa4789f9461ca4ca8628252457459d6523a5f5430bf19aab86889e9ba3346bac25b85051b0ba92a5c5570d92d25048ea865686e85f9d61764d4629ca658365712fa474c1 94 0x128100480000001 115 0x1003409a51,T 11 0x5bd7f29a2deba98e3268682fcc117a364e35e42da638e35242be6390d0e138d81069b0664460ca695f3a561 119 0x1000c80080205 126 0x822822a6823] (by decide +kernel)
private def s351 := R 7 [T 12 0x2963343dd890ab18e46c71b065dd1d08d3365dc1e25993f18ec49921c62fe1bf33d431774fca7ac25a45dc65d7514f60d5717b0cf2f49f85d8b52cd6350413d2d484863a826b8cb1f60c717a2ec9f95757ce35c41a68d88d98b31c35c6c8c738cf9 121 0x80025020081 115 0x9003401811,T 7 0xb395b0f35ed4d1631635ec639b1544364d897b17b31d4308da9a4fc3245e91f4dd57 109 0x60220080001 83 0x4000004400342180410204001] (by decide +kernel)
private def s352 := R 7 [T 11 0xaa91f3e4548aa9b24242da5d4e129a212b2b122122aa7cb0217527a849890cd6641c2595d533219ab89b2b0850c32cef0a938ccd0a735650cd90a9212708738c719650c868e13156914f0b4a9e584e129a59539 82 0x40000000008000300100408000000001 100 0x4000000804000000804001a00c020201,T 9 0x33e0db67cc68fe1471fc24af60c51ce3746795213a5e8db55c26a5490d1b62f491 101 0x102002008580001 107 0x114741180041] (by decide +kernel)
private def s353 := R 7 [T 11 0xa31a632c6886c8d12dc15ca98a591a1535849ca6a0a3b126b48d16754d4d1555940b7236469b23154136c34417e5a5672ee51cdb14a16515c36c8d2dd05086a82282198575892ca10321ab3a822b86c9691a42d2a6941234cf 119 0x84080201 94 0x2000221680350a42109,T 9 0x714d8881a4ab884f4b597929c2b4c3163495891710b8b165dd79302a685e4a71863457d 100 0x10000c004010400201 117 0x90002d08601] (by decide +kernel)
private def s354 := R 7 [T 11 0x1712c432c2d4999aea08698d75342727582ac5a4b593f54d390b750cd30ab9721a655996143272559ae7c835d4312566411e204d3196b7811e92943167534d314d3ad530d1125196534d32e4c9 122 0x10812041 103 0x1103401911601,T 13 0x64873cd391e1ec2ed6b3e411e5ace92227082ee304b996529acf8bf0b6ad87b14f52c494ae93336cf3 99 0x10000008408060000101 115 0x1113501915] (by decide +kernel)
private def s355 := R 7 [T 9 0x1725bca997d55c31d430ae979282345430aeb125c4a889f9432a2bcaae1992e4c4979584f109b31630e654a7021c9b31c538a696e9984394d30ce9 109 0x21620080001 102 0x2206a43baa421,T 8 0x2822dad09021416cc182b2b8a2d25b5a1294434c90a8ad25b57d10d1cf62d6b 115 0x10041800806001 109 0x3d0061111] (by decide +kernel)
private def s356 := R 7 [T 12 0x19a33c638d71471161d228651caf9162a63daf60b5302535950e968cbc94156c38456caaa4e16ab697752cc3153063af63d85a9161a217930cd756ca30b091f5ec2aaaf93f28ec58cf863af649d5b030d612aa9397752c9b 119 0x184080211 85 0x11001d0161111000001,T 10 0x16e494749362fd5b19710f56ccb07b2b652cef03888713a65ace11e314c59671693a52b 99 0x10000000008408020012001 97 0x4000440d2860910001] (by decide +kernel)
private def s357 := R 7 [T 10 0x51c2644490907d1ca32d712942b6555272c653cbd14f24e58c84a820bb56c9b94f4d4424b1a9a1892f4a69a10da97a0a32f4a690229a25afa1552f4a694151c5849b94f189212b884256515f504b8b321095c4a6aa6528a79434d4cf 97 0x100060020080400001 109 0x11011d8361119,T 8 0xcf0e51ba658a796eab86c8d3196196264bd1812da6785b89930d430b1a8253d25 117 0x210260801 112 0x1020000881a00cc9b] (by decide +kernel)
private def s358 := R 7 [T 13 0x29e504c51920812926244c98a0a5264524911125e8f90b53a50d0b691d66417eeb9950356ac468a362c3145e8c95f4ab036c7b9923e58b05eb162ad9904c98a3e464afa4e8524bd18a324749e2050486b326a499292624c508931653cb197a18a2d4e90db36561 117 0x2204200811 107 0x4814114341180021,T 10 0x1090e9212b08884ca99a5b453d1d212b48788bd29ac485eaa218e42539 64 0x4000020000c004010200000000000001 82 0x201000680300808040001] (by decide +kernel)
private def s359 := R 7 [T 11 0x53c9e9e629a7485356714b53c53c36d8b4f430ca3ab613d3cc708e92757d052cbe98b494609f23844cc5a89e94f5f453c2745b9392fda70488b56c436d9f2f65a58b3a4b902c59f1b627eba94b27a79831252c9a96a648e13a42d2648b11d2395254342964f4f31c20cd23c5c89d3a561 107 0x100000084080600001 99 0x11135019150001,T 8 0x9c83fa762bea78d72ac5b85b8668c763cb397141435c4e4b194b4eccf 113 0x6002048003 109 0x42040d4061501] (by decide +kernel)
private def s360 := R 7 [T 13 0x19a3242c4a58afa7a7085a4b695d2c2434b12964f4d303255326a534a71967498e1912c431ccd27a6f8cf9312ba5bc24c29ccbafa5bc9d15d19f2ba4783b93ab087594b31cd7 121 0x400020020081 119 0x114555741191,T 9 0x2c44a96720a2ca6548295a28d4303f8828cd2ac4a98e20a53a361a209531d670a705599a639f239511 65 0x40002502008010000000000001 95 0x1003401d5141041] (by decide +kernel)
private def s361 := R 7 [T 14 0xc998a34c2ecdd0c492a52c9e9b21613bc6e8d31d6668668c738c33a4a8b10c497a37462a9611f27e4246997a3147c9ee4f416a37c678c71d634cde9a5584c499d3342542c25e8b098aa58629ee4f423ab089eb12674cd1bda1 121 0x88024020081 73 0x402410d0060000008040001,T 8 0x625691651895a54715b09dab655c5cd635c462569099594c9 112 0x100c004410201 109 0x810042000d0060101] (by decide +kernel)
private def s362 := R 7 [T 12 0xafaaa15f434be8aa97ebf8664ab2fa838b4865484ae218a384ce9855a5532961c52945b8bc9925f55116314b5c454cb1ad2aa8b285f57b5a42f2bdadea6a6e0c526eaa85382b4a52fd530e153567 115 0x41800806001 109 0x4000003d0061111,T 11 0x17a3ac8d87b11acd859c7994b29a2ce9fb160694fcaaac66058913516762cb68b3ac6a981d2b3aa65351d 112 0x10000024204010081 97 0x4080400d0060040001] (by decide +kernel)
private def s363 := R 7 [T 13 0xb595b2861a214b2cc4585bd512ca534a598e3e5710d10c39a214eb590e0e75ac5f07b1d22dcc354c02f73ca6ae29f8b58e916a30cb09434d41645e8d105917a33e0be21d8b18668aa616b324c49695c435c5aca19a27c935604e1 113 0x6002008401 109 0x20004010043d4563501,T 9 0xa194e2fc132c394124a4ccaf05e8c529c579b23342fcdf 109 0x100000060020081009 117 0x20000010003d09621] (by decide +kernel)
private def s364 := R 7 [T 14 0x2bea18cb0e12fc63c1bc47ade2fc3756d0f90a6ade5b82f6c49d255ca194d36c6885e9ba8e85bc4f8bf36c5ea120b516e1bc3fade27c2dc3f89b23cc33ec01b6535af33e5796f32d6713929aad8afae62be5352b384384385093a503 99 0x8408020000001 103 0x10101113501955011,T 10 0x5d8db28c2ee53cbdaba5945c55b2be8186d8df19336e7597b17155cc30a58eb1be2e2abb462aed982e2c8aba5e59315f40cb3 115 0x58800812001 113 0x410d006101] (by decide +kernel)
private def s365 := R 7 [T 12 0x54439c1ae39cc55ec50462d472967095f0649c21927aaa2ad8a59515b44ccbc89197d5045ec628e15356115b06fab646d5129a2a2312c38265272dabca9619655c609072da99aaa17b56caa96124e1c23d55f2da2f62d2ad95f5453d 121 0x60020081 109 0x10042000d2168501,T 5 0x624a90a90f2bc8bc9613643345e8c596138569 113 0x6002008141 109 0x8021080010042001d2168101] (by decide +kernel)
private def s366 := R 7 [T 14 0x1c233cb08a182c4af12e0a5ace4ac871752c2b197e708a094333c25ca398612e27c678389bb34a58cbc8920b42aa4b83e5ea1a1c20cd25c4249f2f46493a2ce0fea395703187b324af16725640c9719d2066788187f27cb90c90972f4f1 101 0x2142008010001 99 0x11035019510101,T 8 0x558668b29a62a462b2e2fa3e42de6999b5954315d39e704a19c22925856d 121 0x1400030020085 126 0x1029a2be833] (by decide +kernel)
private def s367 := R 7 [T 9 0x11a24a5e4494812a42ae41cc0b2e18ac497b2641992f2689522f22b4728c526418a5585691a1e64b9b2528c49b914b6646246e4a93324c8528c5364e1 109 0x8000000060020082001 88 0x120005a10d020001001,T 8 0x1ea17a8e9110831422ace102f54f1ae7c9110a796e20c508d69112ace15ec38527 99 0x4018008020100005 109 0x1051011d4165115] (by decide +kernel)
private def s368 := R 7 [T 13 0x2865b40c75549eb1260450d9509daaa50d8707c91d554a195b5e4b514d13b0c95b4b1b1260457ca695b5c5250b6b125e44ecb69635c5330ab1764ecad9be2c656d41 113 0x406002008101 109 0x810002000d2060901,T 10 0x5546f96d1eab48c197b69c624b48d95f44f4829755bc2a4849891b2c584f4aa97a36599 85 0x40024020081400000001 126 0x84012086803] (by decide +kernel)
private def s369 := R 7 [T 10 0xaf3847aab63165b54b0e11863d55307310e16e5782587310e2bd0919f05a89621d8b15e708a69ea17b34c5d9330b69823a54b35c15e60836d4b4e43dc6997b534534e94ed67 113 0x2102008005 126 0x200220202206a03,T 9 0x171184428910af2a4a50a91925a49c9ba1f5174528889396542e464a6a4e8c5 104 0x40000000c00401000121 97 0x10002d0862100421] (by decide +kernel)
private def s370 := R 7 [T 11 0x23ec4878ae21d638cb70698eb54c5c96f1672de788558b91c23c4718eb2dc2e2b392b2b6524ad5340eb23c40aa62e4788a09c608154c2826d8599c25c8f128c11e205531412e4789321090ea234a68a5624525952b543 100 0x4204010c00001 115 0x1107401811,T 8 0x14a39cbf0f12c41e45c4a52d666b3e1393345f49d1c63c5911691695bcbe9531c63c53d 111 0x100040c008020401 123 0x1011474159] (by decide +kernel)
private def s371 := R 7 [T 12 0x1d211abd96d2a2314169314b10a92f57d09917a57ca896d5942a274883af29a8bc96953457cb58bd1ca37541062b025b4c90a88e2234548bc9693bc16a6885e8b531c5545a50d3249b1532fa4d45a54d314a5 115 0x10001800806001 87 0x4000f4218446400001,T 7 0x1031b6668588c31b66886d98a189334b68a79470d117aa186d8bd4942f4cb62c9d 117 0x210240801 85 0x810000440d20664d8000081] (by decide +kernel)
private def s372 := R 7 [T 11 0x1330ab29c274628a534429e345390a5142648891c43145a8b3a66136538aa96718aa78f617b07b94eb58f607b0de27d4f31621cbb07d18a0f953ca72ac29e43453c86bde814d694a14f4cd551512ec324d126c85 99 0x18008060000001 71 0x7401857dc144100421,T 9 0x15b2f61d29f8748e350c3a4baa661652eaa08519c12fe33d912920778a938cc109d2f4628c95e54b 121 0x400220020c81 82 0x8229680300800000001] (by decide +kernel)
private def s373 := R 7 [T 16 0x14f15b29eb78a798b2de4e8ab16f27e57ca79c606dabe1b6698b72f41025e8b13945bca78c093d2963e4678e5071136b4abe34c264b716b1ca574758cf21a52d6d34434c5b9822b62fc5bc9b94f60c6d8aa8b7af24c4a0a960b491ab695f1a615e5bace6482f464b121623257131525 115 0x40800806001 111 0x8021543511c421,T 8 0xa193f2aa5357905baaa5358914d13f55571056a9e53569 108 0xc0440100821 109 0x40d0063101] (by decide +kernel)
private def s374 := R 7 [T 12 0x2de344132b395326a524dd1c61d616a374718eb59c305532ba1d2364759560b93a4b14441627284a8a327a6e88d91109527a5b8c138c3666284fa864d4d92f413e47426a4f8b72e4e91ca0a92dce30529a532e6293536505 99 0x100008408024000001 97 0x40444d416d440441,T 9 0xc78c91430e226c54b3223a23c4ec815bc2823254f46c3249d14f29650ca8850d1d162b285451d3125e866a825c561 110 0x300100c0801 109 0x10042000d2060109] (by decide +kernel)
private def s375 := R 7 [T 10 0x17259424651c6491a294a917b17128261cbb9674cc9d25c4cc435770aa94f4cc53d770553125cd9721c5ac6243597321c284558a51924445759c2e4b78b48c527a86a8e1691b462c1b8250da9989125caf 101 0x6002018000001 83 0x7501857dc114101,T 9 0x28e21e3dc7791f54c5ec57d8b19615529d7323e8189ea361ee47c77a861953dd5b 97 0x800000000060020080009001 117 0x31000011022d08621] (by decide +kernel)
private def s376 := R 7 [T 10 0x56ccc8364e920a3357b0b59095ecdb0638eb584b29510cf55d2b08499a2c4424db40c0b595a2746298e7485ea0a3061b2be96536d5d11f2de0b7b766690557c5bd770c71d65ecab96f60d49 121 0x10020220481 126 0x1a692286803,T 12 0x161282314db97732e55d3306da66494a097614d2c2b895b0fe6983e4989352944345998a26655ccd37c5044945a5833763a5471814d4b5 95 0x4000081080204020001 122 0x202822868233] (by decide +kernel)
private def s377 := R 7 [T 11 0x18f0baac2b8aaa3465745fd7102bbde0ae1bdd713e04e17c2ec5a92e56cb766c185335912ea2c69e90569c70c62cbb0c765c73b06a0836c738e94248e8b09c236669cd74d42dccd98f25616f63cb8aaa5254d 119 0x10000480080205 126 0x20a22822a6823,T 7 0x9994357ca39570cbb0a11a695790d95c4beab61791f21ee5cab650d51 109 0x200000000008060020082001 100 0x2000020005a10c020001] (by decide +kernel)
private def s378 := R 7 [T 11 0x31d4f29c29c2e49b4dc59828462a6e2cc7b1370a78aaae647c9d0a921a4683449d1766294e26c18eb991f26e599321550c721aa794e18e2de594a706b0b526d8b05094ea585bc8894e2bd3b4dca3 97 0x60020180000001 71 0x7401857dc040100001,T 8 0x1051055b434e6548717a5354305c8b51828d9330b916a4cd4b57c55d35 97 0x400021020080000005 91 0x101113505d55211001] (by decide +kernel)
private def s379 := R 7 [T 12 0xa091136c3443a4a39727c8a395b161254286929411612557505ca225c4585414f417288847a4a46cf70911523045c9b615d46c554ee9b92be92a965e856c7b8bd2d4584fb2ba345050a597a414304f90c516aa087d8b5294f3 107 0x100000000084080201001 97 0x8021004000442d0062048021,T 12 0x625491513a2654b48d9204cc8a94141be184bfa921be40d473e42aea39310b55249999228e4c565 102 0x100080001021004080001 112 0x20080a08a1a08c401] (by decide +kernel)
private def s380 := R 7 [T 12 0x12314f4cce120a1666486f8544b518e09d2bc4e4b528c2d4b316b16e5d9c20a3324f1344133314ab16e29a37c5954f2d62c2999c216e829ca14f3850d13318e364584b293b2d45ac689332ec598cb133394bd 107 0x1000000180480200001 109 0xd0061511,T 9 0x6507196e25c5f838da529a324c75041c6a58f34941c65b8f70e331d6b07790f23ea991b2063ccdf 57 0x600200800090000000000001 77 0x8421000010002d086210040100401] (by decide +kernel)
private def s381 := R 7 [T 11 0x16b16b67cc68fe1c253cb51464cc50432ca58cc8c1754425c32d42b6ea9c328c27a4459b2d6998c68ad96a16a519332042b63125756b35c7545ad8d3dc56cb728e478669091c22965ad4f2ad6f 121 0x4020020181 125 0x810010550d247,T 9 0x3587b5ac20c444a716655817250426ae62bea1b560b35cc57d4366c294888b762c9b 99 0x18008060003001 97 0x1d00615f3059] (by decide +kernel)
private def s382 := R 7 [T 11 0x2be56c133304324f735c3257d2741ae2788b1663bc1ce7b8bb24ecc86c8e91ae13335ccd5f4ab0d90d717e4e87b9272ac40ade29a24a4cd3d16950c0f51cc1bb1667cbb8d756c51cad9732be0a52144fad22be5a58b1696d44e4c09695f54f31c08f31c5f8cf53c166638bf56d1b 121 0x100000000060020089 109 0x10042000d2160101,T 8 0xb791e274789a61695bcaf0c5953274789d61a618a708758e1084268594e123cc7 95 0x20000001000c0080204000001 82 0x28a2ae82322220000001] (by decide +kernel)
private def s383 := R 7 [T 10 0x17d306594bb9530a9aba594b68a997d5a59316555c5a4bcaea0e92f29a8bb97d5eca88e98cb3cab6ac235e19ac58788cd5e4334659d226a1095ed612925442b5693156b 121 0x400030220085 126 0x1028a2ae823,T 12 0x2eeae965624304b98bf2ca52c6795d5c431c71a920db2723056b2666681e2afa6618e3c471ad69885b4b0ad65954f 121 0x4030020281 125 0x2410450d847] (by decide +kernel)
private def s384 := R 7 [T 10 0x5f82bcb31572966b8ab94b2fd7314b16632c296b997e35d250b49ee05497aa694129c65cc59961575ccc597e14b2f6cb98b0bf5ccd75841762fc304b35cc658468e135d3d 109 0x60020881001 117 0x100110000d04605,T 7 0x2b6b78e314f14f2a5530a7ade54cf914f4d42b6718d717953d3f 115 0x40800802041 111 0x1547415d001] (by decide +kernel)
private def s385 := R 7 [T 12 0x494a184d58f18f23c30cbf013b7e63c5b95e20a3cc9f09aaca30ccf5b431e6d8578bf1d2335910db1d2335bb20a0e15542d47593520ab6a9613e37e63caf1332fc25ccf59d3b0f90cd654b687c8e167cf503a46c91a9a9410c49713045b99238509 107 0x10000084080200041 115 0x1010101113501911,T 7 0x36663cd39530d398e61c6ba9e19a4f4a5abe153282668889d252d77 119 0x80080205 126 0x228aaae823] (by decide +kernel)
private def s386 := R 7 [T 13 0x2c2544cba1e3bcd98c31575cc654545250b88b7b0aad961504619870b09ae56cf70b795e30e5da3e27e77a460b08b2af65d8df47c0b647d7b27e4d4f716119961c6f8f727e77a860610fa2654114117361ca716121a928ad94337cf3 109 0x40000000060020080009 117 0x8021001011003d09621,T 10 0x32c2da2d5812d2648604b49925c89a96d30c3026499a0689922e47c8e96049c86ead2186554a18e9584e1 113 0x140006002008401 109 0x10043d4563501] (by decide +kernel)
private def s387 := R 7 [T 13 0x296548a59922ae59816a3c4b12ca504594c91c2a784f5892a24e5471791d2aba1a2de1524e4bc82f4f717e4f5690e13a439275cdd9ee2ca434bc9d252cc953c32233474a9e4f54740c1a34c4aa93d55c17ecb98b51cdb 107 0x4080480204001 126 0x2286823,T 8 0x2e2a68a6aaa1523145b95f5242a670a7a1ae38d5b15d0c0abac48e10d153543 100 0x4224010c00001 115 0x1103401811] (by decide +kernel)
private def s388 := R 7 [T 11 0xa692516a29a5ac5349296b28c5ab8629a3ccb587996b28c38c848dd1e65ac9116b2d59f0bf15620a478f10ab11e3c5fb08f1e22b878962c68192d3a224e49296b5a42fc798e308f08b25638c4d93e366579b630d57 123 0x1004000408408021 115 0x1000401103501891,T 10 0x56d870bd2d65ecc595b51c20cc88bf33e33c6faee13367c0a6e799f33c6face34629a424a0a065ec33d6753c2cc47484a0630d5f 85 0x200000001020020480040000001 113 0x4410d006181] (by decide +kernel)
private def s389 := R 7 [T 12 0x8e8a98c73840f61bce107b0de6497235c2ce54cf90e39c24d4a19a21c73850d15529e1ea35c750d729e29ed685a9412b63ab8e286505791ba639560d159c345530e11ce639962a6434728b88a7a6a6398616e2fc5d87a9f216147454d811352a6b68a9ac6708a994141454ca694139cb3 111 0x58008020001 109 0x10001d4561511,T 7 0xf32ca1e69a83146096a345050c528e88831cc1172344f9 107 0x8000000084080201001 97 0x4000442d0062048021] (by decide +kernel)
private def s390 := R 7 [T 9 0x14f35c6c87285b94935c1ca639b216e71a8605f9c65687196e10d2fa6b8d91c660aae19a0a497e668a78a797e639ca0cd524a094329e6c8524a797e71a361491512924c85ad4f2924f84c88720a6185ad4f2dcc70b7334e9 124 0x4a04013 115 0x1003401851,T 8 0x15d0c0a6a0e52829abbe4f8ae9351cad188896b24a3a4a6a0619652d67 115 0x100010000840802001 64 0x1020000801a40c102000800004001] (by decide +kernel)
private def s391 := R 7 [T 12 0xb98b32866b8649d21926e82ad051f21b753ccf3942b68491d29e23a1a254d091ae53d1f0d996b0992e241467926d182f4678c96fcb58b5b4626ad996627eb189282ec5f8dd222b095565d5349ce7 101 0x10006002008000001 97 0x11011d0561511001,T 11 0x5a45344e5671675849e90d50417e4cc8696f2ee43d412ca198698d923446c52d4d1414e469 94 0x108100402000001 97 0x4000442d006a148421] (by decide +kernel)
private def s392 := R 7 [T 12 0x5f46645ead61795f46256b5745f5570cd594a880e95f55d2cabc8c29a71936fc6158f2ca3861be738a560c6355f0c69d22cabc8c697b326ccad6b08ba8c29ad2eab588297559419ab084a9d25d57d5a43dc2a4cd5454f 121 0x34220081 119 0x47149043601a1,T 8 0x5dc2125e94120a17aa6b6614129a415b37142343a86c8c5504588b1a9a415a1 64 0x1000080c004010200000000000001 82 0x200000008001000680300808000001] (by decide +kernel)
private def s393 := R 7 [T 9 0x15b0f750ca39570e713a1432ac4eafa17e868524a89ceb78a89432aeb0ac60d956caf8ba8b09d22c2594ad9b6a18b59990a30a32ac40ade1d2b0a920db56caf9635441be205610d91d27889d55d1d 121 0x220420081 107 0x5814114341180421,T 13 0xb497112315b18e5bac2a982dc6cb1e57ca98a313632cc096153c56cb0a9a2ae58d41 112 0x2c024010081 103 0x3401844441] (by decide +kernel)
private def s394 := R 7 [T 11 0x29e739470b517e334bf888b4e2127386c8d119a2fd8725c2f45a8c519e39c474344c392558c9755c2fa4454f0428c3136bd8731a316c51a8e302664c49514d52711d0bd32a61cb50cd49419a5192734433c7091d4253f 119 0x180080201 93 0x1111011d01651150041,T 10 0x2c62ec9985b899a8657cbd0a793b2ac5b85b94d33c738b4a3a172334c940c4ccc7 113 0x40000006002048001 109 0x42040d4061521] (by decide +kernel)
private def s395 := R 7 [T 13 0x574b896d16d24a50c2f54f2aa31653c268790f56b470d029ad294738b6aaa408848f512558cb691eb785b49294329e4c49d13123d7d03487b6241eac58af29e738c597b296618a79f2504c7 119 0x100480080205 126 0x802822a6923,T 12 0xa481fceb0d5ac2c39570a35bd4305945c8e561cab90e2ac3a49920ab68aa8c11723a482aa230e55d35 97 0x400021020090000005 103 0x101113505951011] (by decide +kernel)
private def s396 := R 7 [T 10 0x2065dcc1a3a1834ac384f90d352481a9a1830bf2dc3e4d365c2d258597169704e110321ab6aa62d20b73accdaba17e3352b1692f27c90d15b40d5f15311d2545184a8a360cc884f8f918e828649492fd35 111 0x100048008020401 107 0x114115341181001,T 8 0xbd3648185f96a14f27e868b191e38c5dc93ac2668e18a78370c6cb9ad11e4fcc7 112 0x1004204010281 97 0x2008400d0060040001] (by decide +kernel)
private def s397 := R 7 [T 9 0x538bf3242d4c30c714e2fcbd14f33c47411aa091d33c29c21cc719e6484a85e56552c9e97a3e54306690f14e2fcc917519a2fcc308d14a3249a99e2962e24a8bf2f557 86 0x12810040008000001 91 0x1003601d53000421,T 10 0x5b4cd05b91e1e4cb9c20cd23c3c9557a40b73848f0f91e4aab6a11e1e4529552c42925e8709f21c263b021f25254d 95 0x1100080480204000001 107 0x14515341188001] (by decide +kernel)
private def s398 := R 7 [T 13 0x5d4c1aaa1d721c4f8424fb0e12fcb70810bd99a5d48296e5f46db3618e35c2b47196117e5b8c39025f5bf07096e61c73b0617a474b18f50bf3858f5345243854d16d52d35 119 0x480080205 126 0x22a26822a6823,T 9 0x5bca38c4ace56caa8a594726a7986253d46c624625470aa98e38d3f4946254d 112 0x2001000000004204010801 115 0x210a200004110b421891] (by decide +kernel)
private def s399 := R 7 [T 11 0x37c3241be5b8e72ae5182ccdf2c58306e92a28c37cb15d41a6548709f25f82ac5b8c919e6c8418ab17e6f817c43aee62c399760aaaee5394716e699b60d950437c778db3e410e19d770952dcaba9a324cd 121 0x1000020420083 126 0x282286823,T 10 0x12a2c46cce2aea33a0bd7bc5d93f60cd687d875b66ba99a0b358d3d14314f54cf7 91 0x2200900802040000001 100 0x804821a00c000001] (by decide +kernel)
private def s400 := R 7 [T 9 0xa9935064a1a4fca9ae627e1b64fc9b1352fd5b0a69535dc56ca89535bc9f8848df55d2b0bf13526c9584d883256ab84d92b5ac9289aa9aa7836c9b1472ae3b89a91e4ad43 120 0x204004010b 101 0x451d046001041,T 7 0x1250ccac25e5650cb0d949421a528d150d411434d42ee57ca50d12e511 94 0x2800108100402000001 97 0x440d026b048061] (by decide +kernel)
private def s401 := R 7 [T 11 0x494a1aca57c5b493aaa3025b55b0e196a15b32d3312317e2f4a315b5ec2b6708659b205496a4cca506c9052f47c99251cd723c5cc5b50709eb12604bca860c12945b4c956cab05e91d20a2fd731411ee8394318f3663255b2056f 121 0x4060020081 99 0x20400080034818244401,T 10 0xb682eca697e176598cb1aeb382a431c9b5ec17e52ca6ae25e49c9414d45c4ca8995b55b 109 0x60020880001 117 0x10004d05655] (by decide +kernel)
private def s402 := R 7 [T 11 0xbd94b196a794307b8a71cea794327a29e5549d62c1bea1853a3eb786586b4c797b5cc3b8f550c57d3d0bd94b196cc8bd8cb6d4594595df0d211d8b53cc714d09b10623c77a9e4f51b 112 0xc004030201 109 0x810042000d2060101,T 8 0xb096d16d5f4bba3a2c2474324f90c74455f0baabe574b6a6a2c25e565 115 0x14000c00802041 123 0x1001451574119] (by decide +kernel)
private def s403 := R 7 [T 16 0x19d14c584a9ae2254125314318b705ae68af19219abf8624c516e544708d216e3c4435910f1222bf9492f22f25fc690639f723c5e59738e1923c57f14db30b091e31c7890d15318e3c48687a18e3c4868a61e2434696743d49d92a21a3c463ae295867c8297554c63830c889472fe2aace8a9b66298a9ae2254bf1610b898aa495529d73 103 0x100000840802004001 101 0x4004140444d407545041,T 9 0xaa9812e25a5530a117e868508b531c624a097234248c2745a96e4d561 97 0x160020080408001 109 0x10001d0561111] (by decide +kernel)
private def s404 := R 7 [T 10 0x6247c9795bc604b7aa60b52cac49532a2585570bf97754d31071ad654c17ac1953063b865a4bdad6b7862d5355c0e216dbb10e5e4c7aeea48b797717f2dec385f57f5754b 121 0x30220085 126 0x3028a2ae823,T 7 0x1c30a9ad2365ab0c72d2365870a31535a46cb261511c2a98448e12c59f 111 0x1002c008020401 115 0x110145157411985] (by decide +kernel)
private def s405 := R 7 [T 12 0xad9610a3ace56caa96123c56cb094611f16959caaaae1894fc2fed9977505612dc56ca5895a8e0bb95f2aeb08c2aaac49ad4fc9a9d22ba5a45055b1892e2aa8a5941584f30b895f2ae574b0a7e2de2ad4716152d25 112 0x4204110801 94 0x1088221680312200041,T 11 0xf31de3a47a89e96d2b62f64eafa2e44740b9754811522f468a9a5045ec5ec73102b8ac231a3656f 109 0x100000060020c80001 117 0x10000d00601] (by decide +kernel)
private def s406 := R 7 [T 11 0x24b9e19a2f4970fa2c2625b50d32c418250d6114331c8d8e324c09c4f9ad2e22c25e8748da96d30a575613126748109f9d32d4bd8f729e49b4205586933ad99020e931c8d8e324dc5 121 0x1000000080024220081 82 0x200000008241208680300000000001,T 10 0x716c4374990db2b4604e913d2f25c4a0ad62be1aeadb3a2bec48618afb124c4a0a8631216e2d4ad8bd2cabc86ba8215b724cf94b5c557 100 0x204004410a00001 113 0x10000451d046081] (by decide +kernel)
private def s407 := R 7 [T 13 0x584db21a192688bf96d52436c59cbd21a31c314d13ac17f644dd9052ceb18b3a761624156d17f5dce516714126651d631674ec37459d895b463cbfaee708868e5292748534c314d36c344c90d9384f5 107 0x10000084480200001 113 0x404040444d407545,T 10 0x2061123925d4a91828e8b395735c34d4f1393843047ba4e1a62dc548b39c249d09 71 0x200000084080200100000800001 64 0x20000801a40c102000800004001] (by decide +kernel)
private def s408 := R 7 [T 12 0x132374296818db12a648574a6975314c28952f41ae6288e9ba2f4294c914315147c22d4f62cab06b98a2f4648628c923c1b6254c92757d0c90e93146e8649492f4f106296557cab8314e91b6a185fa6614f1dd4b31c3a495846a864cd61 117 0x2200204811 126 0x82286803,T 8 0x2d587127167654df893b0e6892505299e39c70a12062a9a2758724e0f16ccb297f58d4f 93 0x600200804000001 109 0x1111011d0165115] (by decide +kernel)
private def s409 := R 7 [T 12 0x55c9f92b28618e34c4ea960a59322965490934c6b8e707936cc50a93161562056f2c238cdd0595432e260509161069a8684889132c48b0a926085ecb98ef2ae9582de568c531caba8615b12a314c71c69f8c494952ce9 121 0x220220481 117 0x10450d00601,T 11 0x1e92059d5a46c460aaa5445ec5eb120df5a5050bdb3a2d6156afb0a089192c2949625410c496b5a45acad9735057d1252d637d65 102 0x80005021004080001 112 0x420080a08a1a08c401] (by decide +kernel)
private def s410 := R 7 [T 10 0xa98869535cc0bc328775849e8f50b4ac254c830b388113ab08b093d434a992e14d2e4608d105f2c630cbd3c452cc588696158c29c5bb3e35cab 109 0x10060020880401 117 0x10000d04601,T 13 0xcd344849250bd2d2534629e723e37e5fd4734e75d7b11d1ab53c7ab0e136ab8738a39c22f527 99 0x18008020100001 93 0x1111011d01651150001] (by decide +kernel)
private def s411 := R 7 [T 10 0x28ca58bf364056ace529b235c7298a1b2608c18a193f282b38bf09f52cd10e90d150c1325c95332c2c26594a1a20ad34543182143344cb2ad05 119 0x94080201 94 0x200680358240209,T 8 0x6291123a5557f0db27a5558b15f2da5ec4e468bf62ba344b11bab387247f1752fa7245460b2554f 117 0x211200801 85 0x40444d6075440444001] (by decide +kernel)
private def s412 := R 7 [T 12 0x31d4f19307b0d6b586390f22d8b09724e3165f8a98e521a8f8d729ea582ccc7063ae263ce50b796123c4e8f114f31d3516f0b31aea585aac68695356c18e08b144d186b3be16ad7893afe47ab62fc62c28d5b35d7b 97 0x61020080040001 77 0x11001d016551101010001,T 8 0xb58b5a220c75e45ad613029a8b08f11c6a68b195b2e65ad4109caa61b23c5350d9534a5 121 0x4020020091 102 0x86286863000021] (by decide +kernel)
private def s413 := R 7 [T 9 0x60d9315367cb78c185799a186588bf07f31a2a6b48b521d87038db718369c644ba98365d9306c99156cc18e361c2fc868f524a54d6f2dc21c1a6cf9912c4518af9532fca7 111 0x10000c008020401 99 0x1011451574119010001,T 8 0xd13c433ceb0244b333c62857986728ca9650b52ca5e8c937416a444c09895745bd510d1584e1 76 0x2004a04010800000000001 115 0x1003401c53] (by decide +kernel)
private def s414 := R 7 [T 11 0x3162224945dd3929a958ab8ab97e27a53ae60cd5d48293d0c397f31e5394762c5d49eb0227ab6a862561032f46794e1d333ca397eb387444e85b992a19251815354f 117 0x10000210240801 112 0x1000000881a00cc9b,T 8 0x1795b50d15117952cb195353c55c1723854129eb195359c346b895113f2a20bf31d4f5e55b 100 0x4c804010002001 109 0xd0061101] (by decide +kernel)
private def s415 := R 7 [T 11 0x54c6297e2d659ace1727195b05acbd1693455d1ca2a6b0852cd12a6aa8c594b0c597338d5f2a6a48c09692961a23953d1711f2a4ab61ae55417e5545eb1a1ba35cb552c2f4728d14f41d6344c917a3e54959d1b 123 0x9408021 115 0x401003601c53,T 9 0xd916a2ba5ac5ac5307ace8628d223a2443e92a39a254ccb0e2da474c1 116 0x1020004480401021 126 0x2086803] (by decide +kernel)
private def s416 := R 7 [T 16 0xc72ba34cdaafe56c4f4c8862afe18aadb020c7604ab87914a2baa495b27a5558b0cd155302294c35b418630466a924f47d95b58c5b4c0837cb19394f4a6b1605e97b29a36c628b727a4787914ac582dc8f1ba2956d0df13230d814ac65c3c8a50f917a31d8156ce1 95 0x100080480204000001 107 0x1014515341188001,T 10 0x3bc0cd2dc5e9de8e8334ef1ae828cd9ab0f116a49cc996359c1a24186b9564dd7b26a678c9 128 0x200c00409 97 0x1011011d4161111011] (by decide +kernel)
private def s417 := R 7 [T 11 0x6e8e10f52123847491d58450c9d88f9435f4306a0ac2478628c11960df50c8f9255f4b7847488a964f4152628dd5056127437c62cbf9ae2cab991f1f68d88e86f95f50447d472ac1923853b23a0c94f498961504e3 121 0x20000024020081 94 0x8421288680342000021,T 10 0x14120a10934c6b8cb1b65e8e906b8db4245299214f1f41f56d3743aca492b1b64fccd 121 0x40020020481 120 0x2040800000248a1a00c1] (by decide +kernel)
private def s418 := R 7 [T 10 0x8f97f27e14e50468828e688a7384828c328d390bd1f23842fa5c4bd1f21567091e1c23d870946928a193d1672aa2be9e94331c664d398b13f2863386d91e20a519720b94fca094358511 107 0x100000000084080210001 115 0x8000004110f4218d3,T 9 0x6f8d90e11922545a45197b22c548b366434c738df1b2c58698e709537d7d 85 0x40034020081000000001 99 0x100042149043401a300001] (by decide +kernel)
private def s419 := R 7 [T 16 0x3285327a2fc2c2798648b921a52d2328626e50d9529c36455cb39761c66390f206a085bcb291b27a544a38a1ad2192d88aa9652a24f4a38b761c375953dc818ada1e6888f8b095f16e544749de3123e45c9ee43d250f314d27e324728e919631c8f90f54c5a54323640cdf 109 0x60020080009 47 0x2108400004000b42188401004010040000401,T 9 0x518e530c2ee136c59c2474c70a59352ca5e4b514b494a09ae2f652ccf 85 0x61020084400000001 109 0x11001d0161111] (by decide +kernel)
private def s420 := R 7 [T 16 0xcc8e55a4c083a8748d91626449e8f69d531b068704a9332395dd0997d48d09d1742a42fc8d9676643250d1ca52b12286888a993f2864f4b49116542a6b09814d40bb17e31d992646c85f8c72a4434a98e332571 109 0x2000000160020080009 97 0x10022d08621004a1,T 8 0xa70a126c5994a23e2e4156a78af29c5993a16610f5ccd39365a85d8ab15126cc5 76 0xc004030000000800001 71 0x7401857dc144100001] (by decide +kernel)
private def s421 := R 7 [T 17 0x50c296a4a3616916a46ca88e10c6cb8a52d6296aa8ba94b52465d5b1492eab9a1a0db26a3989d17529686ac230a5cc4146dab60c55d48294b524a18cb8a5584f11611612bc146d798f33e4f8ad8fb2fcc7 107 0x10000084080204001 113 0x404040444d406445,T 8 0x30c5d9051632da6d86d865aee58ca79b20954ac8190d1b66689c85f965196888c316d33cd104c98636cdd 117 0x800000210240801 112 0x881a00cc9b] (by decide +kernel)
private def s422 := R 7 [T 15 0x3227c9652fab48beaf22a6a085885f8b160c3e5915c4314728bb0c52822fc719530c56cc5a5c52943c5470a0b0652c16a5990d4f4c919120a9a95a15367c38cb1a7a2fec19052dc2ba4ac9e9556242c42c59115b60c1929ba96b88414c31f6a88c185d95f1ba3154b20abc9822a62d2504b10a09462d258b2252c39486a7a414cb 115 0x100040900802001 111 0x400000010435118421,T 7 0x1c65b8c56242bc6b9a61c134433c7c9c670862cf8a0334433ce30b72fd7b 115 0x10008040800806001 121 0x4000550d4471] (by decide +kernel)
private def s423 := R 7 [T 11 0x17eb3856d3515b30a5454143417e1aea394159c4342d659cb498a57c8f1672754f5f42d2a785f94f59d530ad97f4fc3049a96d57c16e7094159c16a3e49f9532da9a8e153ce3 115 0x60800806001 121 0x2000550d4471,T 8 0xd69890c712a2be669f228e5dd110995940f72a49518a2c231ccd47453d4d 97 0x2000021020080480001 115 0x1003401801] (by decide +kernel)
private def s424 := R 7 [T 18 0x349a2364718a09530b395b28e5cc5a93d5042556511a54cd914b3947194a16a17e5d4d91d238d1d0539413322cebc8aeac26c8568408a52d4d11c65c828cb91a231ceb0e91ca34427eb3975314d7 119 0x10000840a0201 91 0x1103409ac1201049,T 10 0x1823646e814d26ca198e2a55314318b59c9ba064fcc90b0865ace146a986cae263823d5314d266324a1a7e548658c940ce1 113 0x6002408201 109 0x40d0061501] (by decide +kernel)
private def s425 := R 7 [T 13 0x2062d4868d90c49524d4294c50f35b53b29e17a8483a4f91e62f4cd09a9b226a3745e8c52ce2fc196788d12c474a1218a1b23a5632da6682a643b0e28265c38d8725c5349a94159c4d4a0aaea7850488971141624a90f13149a96d4eccf 125 0x402102009 99 0x11135019110101,T 13 0x2d22ea888b4a0a1d217ebc9812c2a682dd992f25a416a2dd993025e4b4a2253482aba1c25348ea060e919ab4866b027c90d 99 0x10100048008020400001 107 0x4114915341181011] (by decide +kernel)
private def s426 := R 7 [T 14 0x2ba554594ae971444828614bc85bacaa795d2bea0823e6c97b5cc7da8e09d9d53ce5a89e9b21f651aba16527ab5a9e5542da95abe1822aa889050c29792eaa7a8251cab07e4aeb86754b51d53865197b2741411c24f4d95745e48397357caa94f2056f 121 0x4024020081 99 0x2042009043401a304001,T 9 0x718f11b237c3e4f5161474624b28adae2848594ba99d5845a55549c5a54f 82 0x1000000000000008000300100408000000001 100 0x804000000804001a00c020201] (by decide +kernel)
private def s427 := R 7 [T 12 0x5e8db1ba4944945eaa2554b0a861952d4b582ad1d20a312649be3ed490b9961312ce8bd9572a2c28ce9615f408add89d10e37d755041b255c546010c524a6fc67bce308605bd11227c7b92a1b255d7f0f73254d0d317e584534b496162425d7b16957d33 102 0x2000080001021004080001 112 0x420080a18a1a08c401,T 9 0x1572b61c556d3f15b4f41a237d1b1762ac3446fab64f55105a8d156d4b 113 0x800000006402008801 100 0x10000100001a00c220201] (by decide +kernel)
private def s428 := R 7 [T 10 0xe11b21b634c296578d323c36c7d8d32ad7d055a963265ecd362c36c6986d8d91a6558318790f56b45290230276c2d228e033b661851b1620a3ec51aee47ade061946a58b794b34d53 119 0x1000c0080205 99 0x1001451574119011001,T 8 0x3c57b2e658c5746749527a2c5830b1b12674cd0408cf31c758758c719abdaea2a650cf7 121 0xc8024020081 100 0x4821a00c000001] (by decide +kernel)
private def s429 := R 7 [T 13 0xb0932b28468584a317e5ea9a2a69a834a221462fd410691612a25041962d4a6aca505790b716a16ab2953664991411416e4cc831d4d5e4a90b3a8216abc85e9dd0b524ae89bd352b09b227a5d56914d524a5 103 0x10000840802010001 92 0x885a04d60908421,T 10 0xc52123dca095147c1c24586b05395a344ab50c50caa96732c20c2d2709835cc2da544619671fc2b5350a71967095657d4f 100 0x20000000c004030000801 103 0x40007401857cc1] (by decide +kernel)
private def s430 := R 7 [T 10 0xa78a794a30c31cc91492f467819ac491d179594c91f203c5652faa5af2524bd50c5c49a8c30a5b12276b88aeaca2a29a9921722d42fc9319230cf901e2b297d5e4b8a96334bd55c4749a82d4a526a4f4c30d92f561 96 0x4a040100020001 91 0x1003601d53000401,T 12 0x6d4c716543478a622ca165664da98e5bc869c20b726640c5a8bd62474878ae22da5c4e102f59126286aca848f5 121 0x44030020081 125 0x2010450d047] (by decide +kernel)
private def s431 := R 7 [T 18 0xaf93528616e5843e49e90d1c62fcb08b770c50c2896179c4446695f28705aea20ac68af9435a450d5d062a0a2fc534d8872bf25a4c695173c664c69512baf3a3616e3146694734e5dcb383951b11e32c5bbe619a30cbbbfe332e785e54d6dd3316b2da54459d8d0c35a4aeb3e0e14454b 63 0x100008408020040001000000001 74 0x10020000000000200000000202226a0baa20220000801,T 10 0x4ec9194b554ad8b495153cf90b315f16e544bd0b71e232ca898ea981e25856b53ca994b4d456d3f 113 0x6022008401 109 0x41d4563501] (by decide +kernel)
private def s432 := R 7 [T 13 0x192698a68cf17a728f90c70d318e478b484cc5718921d672ee51c52c488b0a666345849c8c9156b494e33c59c5854b25c0af59ca590e28e588a6961334c732c30c7a8cf0c719e13332c7959c4e47a96129a5884ad4d141584cd2dce1 128 0x428401 107 0x1103501d5705,T 8 0xc29710cb19a31d2308f8c5312535b307519ad09021165446683a95119a409230cd1758f 112 0x1000000c004030201 109 0x10042000d2060101] (by decide +kernel)
private def s433 := R 7 [T 12 0x1cc458af13b29e31a1965a97b61c2bca7b4e4b8192b298923a608e917b1161cc2d49e9051c2578ce0f5304658e91dc4eca792eb384889d96a5eca704d86d95e848f50b38e621a4b8b395e9d8b294153d57 103 0x100840802000401 91 0x1113505d11010101,T 10 0xa895732215f2caa08afae2604a8b0a1633c42757d1575bd7f1710a312ac19912ea3a573074aa24fd79 121 0x224420081 126 0x104024002086803] (by decide +kernel)
private def s434 := R 7 [T 15 0x9991a2665f8ab0a08a72ac4cc8d17e6c817e33cbb987584a8a6a5945854d05291628d413c42222648d17e1d2264539565d8b294d28214e16e5a48d9552be54c9f9416cc4a965234364398c32665f8428a89692a657c9c8c2734b28952acdf 92 0x2000000c00401008020001 102 0x100000080016863108401,T 9 0x1ae38c2d4628b750438d4b27e2ce1c6688e50b519ea594727eaa8a582e4d74fd610e528e52d5b 123 0x940a021 115 0x401003401c53] (by decide +kernel)
private def s435 := R 6 [T 9 0x2ce434a38be8beace3e42d53521a4b851d050a507aaf6be94733c59ccc95344470a4e29e2d46b85fd6721ab1833c9705b2dd870cf49cbb 101 0x1006002008040001 99 0x41440475059445401,T 7 0x46c31c8dada595810cd1ee16b2e6639d2a8847874a365bc724d98d731d69 121 0x440024020089 119 0x4228904340181] (by decide +kernel)
private def s436 := R 7 [T 10 0x14d2a629a4d467d530d7604c596d5bc58426cb0a8253432d535dc3025dce109b424584d757c534535bf14d0d32e6a0ad6222535770b557c16a3e4af9a6374708df54d4f 121 0x20020085 119 0x114555741181,T 11 0x4cc29e52c9c96529ac390e59caf0b094f65c2442ad3361c6256729c13e21ca11672ca504a693520cc7 101 0x6002018001801 91 0x107511854040001] (by decide +kernel)
private def s437 := R 7 [T 11 0x2debc9512921a637c67ac21951463ecdd082992304df1051613a4ba9b234c604b090d33caf0d917a3244e8a196b0c95f42b6ba9432d6c59561d2302ba8bf16b3dd0d16b5bc37c60cd9584c305b8f11926f8cf175364a5 121 0x400220420081 107 0x4814114341180421,T 9 0xaa96123e24edf9a217756cb091f50458cbba4a16121a608f10b91ea6caf219e19ecb8e71ae5dd4f 81 0x1000610200804000000001 99 0x1440074059444401] (by decide +kernel)
private def s438 := R 7 [T 12 0x709652e20e953c06296a5ccb799a36d835251d15529253d4d0d99a71b32ee69dc318c3346ccd3bb219af78f216e6ccc189eb4ecb870823579334bb5041c24d84c4bb5dc334708db58d53 119 0x10000080480205 126 0x200228a2a6823,T 8 0x2ea64c64c9313e748ba9e62d2505431512925051b 102 0x20001081004420001 97 0x440d0062048001] (by decide +kernel)
private def s439 := R 7 [T 10 0x4b8ab2942ac8793a1f21565ac4d93b4e42ca3d8ab2e4b50424ab29c2dc588ab16a4d8558b52cc1021a444ad2424a133450c2c69b85aa8613ea78a193766c9b0378b726d8b07b5ac2129b94f4ecc5 111 0x18008060003 97 0x1d00615f305d,T 13 0x15e14a4fcc717643d4109713d2c257caa9112864fcaf17643cd10b0af65d4b89674941c68791f14746d6b 107 0x180080200025 97 0x8421000010002d0862100001] (by decide +kernel)
private def s440 := R 7 [T 10 0x2d62dc649ae176334cf1be18a334708c931c2d66b8a89ba1ae34cbd9513242a26b8df1a6668b58c93850317b1be17e334c70e13dcf90d998a18e6984f8c72dc2eab599b5ed49 121 0x408020120081 119 0x114914515341181,T 11 0x18a6d8bf058d4b17e5e8c914336c7b0558b919e26a648f950c9c94d28c266558a11621565c8589b626a678c93a418e4345c97a324cb 107 0x85080200401 115 0x1103501951] (by decide +kernel)
private def s441 := R 7 [T 11 0x5945f4b78b78e364c38d7f10e8c61f465aeabc83a56b2aea885d983322176255755041f2bab0231259457d510e893e1d28e96553cab87ba82b087d8a30e32c2748ab9635d431c71a963dd49 121 0x225020081 115 0x1003401811,T 9 0x8e8c18618e13a429461a0a1c2588bf31c2fc589053ac3a4828758e12c4d3 115 0x4000010000c00802041 123 0x1041451574119] (by decide +kernel)
private def s442 := R 7 [T 11 0xd94946f8a71a208b266344a90f2365710df1e60f34e5652e25882cab089284ba66c495221a584b89b232a62569068aca6553938459cc29530b38c72a4bc8d95c44f4a19393dc2a46c9692727084cca92d24e4e515b37d11 102 0x100000003001004000081 97 0x10002d086a100409,T 8 0x1de2fcf307b08717e458b792b19e399f626a2dc56ca59de518d30679462fc9b 87 0x100008408020010001001 97 0x440d2860918001] (by decide +kernel)
private def s443 := R 7 [T 12 0x1be4148888f95526a618b095547426a7389e99e2d264a120b4a8e4d45f55156c316a88ad98b4d5611475552705358b23e3143e5551d2c08424e71be15231ce91ca3756907390562c8f8679d2555610ef26a9ca9e0b15c4a68cf23a324f5 123 0x18008021 109 0x1111011d0161111,T 8 0x14133c1a25bcb6a767c8c495f16e64855caf9635049d8235692825854f14152ce1 113 0x6012208001 109 0x4000000040d4461501] (by decide +kernel)
private def s444 := R 7 [T 18 0xa089b8c62b651c679464cc718c30aa93f2ca4ccaf9fd1342e87d1850af5848d08f16e4e84d8bf2f44ccdd2a418ab09730b91f25f9ca1892a4b48f9192668b39371c66c82b64da6e2ce6581fca52fcdf 109 0x100000060020080009 117 0x20000010013d09635,T 10 0x16319f296cb87ab124d56108dac63d54927a20a2c6b8ada2da5c531 119 0x14000480080205 126 0x20222822a6823] (by decide +kernel)
private def s445 := R 7 [T 14 0x256708f532a0a490e63c4e99a3ac7aaee1f2444b29355b45a4bd8eb58c0c71f4da8e557c56ca5aee2b65254770c2a656cb194b5dc8783e9b51caaf85956d1ea58d477bc51c7585054758c7abb219a16eb18eb0adb165dcb19c23d5ad 71 0x2084080201000004000001 104 0x10000044000801a00c01801,T 10 0x23c55ac246c7885a8bd1d66384186938c4fc19ab091b1c6a59ad0bd4f42c25a4cd3dda113d2ea3ddc5 73 0x88024020081000000000001 91 0x1009043401800000201] (by decide +kernel)
private def s446 := R 7 [T 10 0x23616a364a18ab2cc56c33d7b15b2aac28a1aba6d82956d1651c2aa95b27a5cd0d0b52a22ac7890d52462c2bc5fa1a23cf9084af661c8d94b1851124f461ca5b1e4785cdaf14b63c50d9f2bc16abd91b26616a52d8f35e2ca574a68c120a56d9f2fcc7 107 0x84080204001 115 0x1110101113505d11,T 8 0xbc8f503ea664957729e1ea2f2a786094f744da9c62f253cf10c71de41450c5286c9793354f18138561 121 0x204030020081 125 0x10450d047] (by decide +kernel)
private def s447 := R 7 [T 12 0x5d42d45b9772aa3c4f70b53349e82ea408b31522f5530b31522f51b1e21d2334c70951621822f451aea3dc2d4659d23342f6aea7ac49922ea4f41eaba8f70c7334b118327a5d4c909e89e85a125ed0f727a408f12f571 121 0xc0024020081 124 0x104821a00d,T 10 0x30c37d8b33e1a6e385e98b6dc1b534d8b1652c22f59f65cb705e8b51b2999b713365c97054949504f714d0693922546518b32a67c8115127557 102 0x80001021004080001 112 0x8420080a18a1a08c401] (by decide +kernel)
private def s448 := R 7 [T 11 0xf90f52d257d3d1535542d48e83353f0c354c9a9c23a44d4dd58458426d8b14d1d239c6ea3a09b384668c35b454d092ee1ca7aa3e1ba0bb9567098e30c0b523ab09462c24c8a98f93a46e8e52cc54c788b547d73 123 0x18408021 107 0x40044400740585445,T 10 0x11a6d8b120a16241462cdb0ab9b6dd8b08a31622c282b4a2d88697d2d6282928a0aea4444156158c2345e99226a4ac4d57d2de5854d 92 0x420481000100201 78 0x2206803326800200001] (by decide +kernel)
private def s449 := R 7 [T 11 0x7c862c9d0db2fa62cab1355844d47ca1a3c46ac53ca1ad26545853d31cf30b394f27a27abe86db165589986e94e29e5a8d131c18e3447b0d1214479c60b55f450d9931631c3445a8f62c655c9c8d123c3e46890a5c8688d958511 107 0x100000084080200401 91 0x1113501913000001,T 10 0x1055b41cd335632123d54917149414a41458cbd1c2b89692da988708bd1f2aa85a5753264954f 119 0x4100480080205 126 0x2822a6923] (by decide +kernel)
private def s450 := R 7 [T 11 0x5eca9b1253455c5188f14d3a42ea518991d240862cba94623c68cc4955264748bac78b094d2ea5c41425188f1d24085188f1d232c6f6841a2594a693226e5548694632c534e951c28c544991963a535 97 0x100060020080408001 109 0x11011d8161111,T 8 0x5e8cb1a21f21d628cc317a7283e4cd3a416f26c54af6314c49b212e4ccdb 125 0x2102009 99 0x1011135019510111] (by decide +kernel)
private def s451 := R 7 [T 11 0x3a4c919a1662f55d0e74ac35d350d799f2fcc784689f162af9b60549ae39c16a30cb118a334e940c57456d8728e2f65758f0b113e5955f36c19a75a560bb3145e8c94d48f 121 0x200000001020020481 113 0x450d006081,T 12 0x28e5587f2b63ac8187c99621a6bad22da554a6b0221a3e5511cb12e41561 112 0x80004204810011 90 0x2206803322800001] (by decide +kernel)
private def s452 := R 7 [T 12 0x70cb52f655c36450c9e8d9146ea852cb5146365c31656c4b4866af60510d6eb9a33122d26993abe85a52b2f60bd1c21385d2222949d069a5662c7d97b2056f 119 0x100090080205 85 0x10802410d0060000004001,T 8 0xa58a5ade51c4ad5702656f56c958b0833cad16a74a3e2ea16a749deb6877887a5647ce1 97 0x21020080040005 113 0x4000440d286091] (by decide +kernel)
private def s453 := R 7 [T 14 0x35d4d17a1ae9a941017e5187f116788bb18e688e90b8aa62e2b08c73342ec659be8e8b69092c63125e91d0bb2b62c2152ad94f5ec624b4aa62c6b8a9a2c253d3505a9ea51c2ecaf94758d4139c286b1863ada53d05 97 0x160020080400001 109 0x10001d0561119,T 8 0x624ce8c18e91ee52d1b0d731c2f69e852a9616a748f738c5756f 121 0x80024020081 126 0x82412096803] (by decide +kernel)
private def s454 := R 7 [T 12 0x28e5546d93523a3cc19ac596d2c692859d5346ca6846cf91723a58115527a1522a6b895d0e35549ea4a16a798a994b27a17e18eb993d554e905c56754d1b05b8db494aaa9ac489e8a98b7aaa4f4e91e6063acea9a3653569 112 0x24204010081 97 0x804080400d0060040001,T 11 0xa688d0a69115d44c4c8ba226a535ad3c66184c5111c2a98b48a690240c4a96229254476ce0ad27c85d4ab2a643565 111 0x11000c008020401 99 0x1001451574119010001] (by decide +kernel)
private def s455 := R 7 [T 12 0x6cd692c25b4182b6a061c2ae8f90b7ad2584818b49795747c8ba9030d95747cafa1795747cb068e81c23a5b317d5dd692b6306b083a5692c21ce5dd790b09d2c0aba0ab106324e11ce81841466ad25e4c09f20e965c1d2cb9a52dc5dcd30d2b1e6ccc55254d 99 0x100048008020400001 107 0x104114915341181011,T 9 0x1b236c74a1233467c1b6478a55b42c58b19160452d0296b0c9294c0aee708648b114b384f5 99 0x100001000c008020400001 95 0x1014515741191110001] (by decide +kernel)
private def s456 := R 7 [T 11 0x3c5652e202a4c11b2528c497ab882f458b3e162d6acaa98638294c117a335531c682850c699b5332638638ef1be39d534445e435c4d88d5ec54c4d88d62431cd30cd3bd41 121 0x40a0020091 126 0x82286823,T 12 0xa790933413d2f47a8c132c638c539c1663bc5f99a2ca2724a98221a2724347b139254c537c2726689397a14f3e454939304e31093c427ac48a6ad21fd2f4b8ac24e4d9 82 0x1000008000300100408000000001 100 0x804001a00c020201] (by decide +kernel)
private def s457 := R 7 [T 13 0x6c93d2e6aa94b2d6266a78ae8499ab266b5882ada2aa52cb58cb93353d9931c2da554aeb020849922667c8e15545b4b9aae5758914b2babc8c4a9217953d41434296415491852da9285b8d324aa18cb86b0af33c99a9e4f4f1 107 0x10084080204001 113 0xc00000444d416445,T 9 0x3ba2342daccaaa594a6b1210d30aaa96529ac0842842b6216e3086288d10a2283696ab48cc887b0a4d551 100 0xc004030011001 109 0x1d0061551] (by decide +kernel)
private def s458 := R 7 [T 11 0x2d25595a38c6898e17e6c8a495134c09a1e49f9553644948d9a224a32cd32bc15a748d31b20fe658d13ac13318e608b538c2d4a18aaa4a46cd10baa822ce4f56929229625579364a5 119 0x1000084080221 92 0x881a00c40908421,T 10 0x236c29790afaf25b5971af32e1a668ccbaf22363ac788aeb5e65d6d38c4fc4fce362c0eb574bf1c6b98818b51d6574fb 123 0x408408021 115 0x10480481503401891] (by decide +kernel)
private def s459 := R 7 [T 10 0x504bc867c5b17929e35ab633656c51d8b26c13c3f854da70bf16a5fd672ee4b8738d72eecf9961e719c85cf38fe4585f8cf1e713c5dd9f0b994f69c305672ee4b8a39771fcab 81 0x610200804000000001 99 0x41441074059444401,T 14 0x2acc38d70cc98e15627463afa2963dc648c31ba2ec658e92ea7196f5e40bb1d632c6e9d2bc874a12c88828f70eb5d581 121 0x2000400224020081 126 0x4004002086803] (by decide +kernel)
private def s460 := R 7 [T 13 0x19eb394f0aaa8e4ecaf89d9052824f5731ae62c3923f8689c94164a8b995635d4f13b27a53d6746c32662d4f18359c306b394f55c53d612dc18319ea0ace584344638d19f239457cc1ace54d4f4442f23254f2ce674d982ecb989abeaa78fe35ce9 95 0x94080200400001 101 0x400d007545001,T 9 0x18a708b49413242c6b58bb2b69a8d59932dea98e504dcc94349a9ee058c9b3250d1ca4d50f 97 0x10060020080004001 101 0x1011011d056151101] (by decide +kernel)
private def s461 := R 7 [T 11 0x458ab0ab9335549e8c0a9e34ead9c635656c56ce311e1ee55afa19615632cb315527a50c8b0cb27d6f14f15f50c57d332e62a22fac0ab6638678a8a9e2da3bc53d515542da6394756d1b 121 0x60020089 109 0x8421080010042000d2160101,T 8 0xbc8ce975604c48a498955c2dc56ac21a2385390e18f21c65856b0c52ece9 97 0x2000000221020084000001 115 0x4110b421891] (by decide +kernel)
private def s462 := R 7 [T 10 0x3056d494316b49710d160555169302ad82daaab121735557152c6d4b68beab6a8819e31d692a29285a8f918e6f8385692a20c36c5813440e162d692a2c3a860e79b562c5b4beb3617e66d5b196b48be9550c759466d6d6054f 100 0x20000c804010002001 109 0x4000042000d0061101,T 9 0x10956cb5a3e2925545255b2c6545471492aa256b196b4fc524748658bd42434c84ad2b38ba874b02504c89790ef5a54f 115 0x8000840802001 99 0x81020400010034818204001] (by decide +kernel)
private def s463 := R 7 [T 13 0x1e63247488d534a08a685f9b315367cc5ab69a859d9f3661a24d40e43a9bf56ca596762c59d8138430c52c4d5532b670ada14d56c3a56715517f59d4b4743e43dd531b67a89e87b8d356c15e34d4d59d3b 113 0x400000002102008005 126 0x220202206a03,T 9 0x7c87c90a15631cb08b08e218e2acb08ce18e5847b44429c334708f14944fc6796a798928a716a30ce9 107 0x2000100000084080210001 115 0x108000004110b421891] (by decide +kernel)
private def s464 := R 7 [T 13 0x13f09d0c32e4d117a16730249cb694e29a5d95b31c16e2f53f282868cb8aa8abb2a5e4a715b1362cc5d8ab3442eead9572c6a09f20c74fc868f93a417a92893963504222559a230ce50ab2fa584f5 107 0x184080200001 109 0x11001d0165551,T 7 0x1794fc30d4f14f4ac1322a5990be98a375790cb2da4ac88b12b58678c5a9e1a68f8e30cf32d53 121 0x80000224020085 116 0x821a00c01] (by decide +kernel)
private def s465 := R 7 [T 13 0x494a18af947084979574b6a9e8186f97718f17937d5716929a4e4b6a9e9582f4708c953c57d432b69a837d770df55caf9b612b2624f58b28656c2b69595d5dc37c5e97723a1ceb595b2ca5b42ec8e96b2b6594b6a0623a414649030d72f55d0e723a5953553c8f 121 0x200000001020020085 113 0x40010000451d246081,T 11 0x1fc5e45944f5811655e498bce1f25949ab625a8a88c09516c42f2f389fb625a9462ca4d59f0c926a2a2b2af61f232569 115 0x10000000040800806003 111 0x8021543511c401] (by decide +kernel)
private def s466 := R 7 [T 11 0x14ea18fb07db2e59c2e26591b2ae0fe255436bc29c50cfb63c9f03b88350c5389b0b120a65829d2b196df832d6767cc795e35e05f6bccba8618b50c6057329c4ac62ca759d5f 99 0x8408020040001 95 0x1010111350191101101,T 9 0x14b31c8d8dc97138c19a638604c338c5d11b1c6498a18df9932a23356123636a25ce31875bc81 121 0x41000000080024220081 82 0x8241208680300000000001] (by decide +kernel)
private def s467 := R 7 [T 11 0x2be56c5855711b18e38c95835d5f2fe5dd5b0d72c231d5752418aa495d2b655c95a9a2922ee2f25a56f1495fd5b50456caa9490e361c5fcafaba504b5a962ba5348f8668c71c6a48638e35553f 121 0x21220085 115 0x41103601893,T 8 0x18a3757909560c18e5bd794145acf70a99462441de27ca3122cf86286b94641467cd89f9254c71533ad75 121 0x800000400224020081 126 0x104004002086803] (by decide +kernel)
private def s468 := R 7 [T 13 0x438930eb2ac304a394b64c3057f0638cd2b4558b31423d8c78c99a531e6ec5b14f21c5dd631495e4a694615151ca494d2dc5dc939960b958c7092723a11a4747c85c8a91824a8488a93142444d4b91c25a8cd135ad 97 0x21020080480001 60 0x10000040000801a00c0080000000000801,T 7 0x19530e5a8c88a728668846d892c2998c49612e25452508f16e32cc3 112 0x40000000c004010083 109 0x8001004000042d0063101] (by decide +kernel)
private def s469 := R 7 [T 12 0x70ad658caf85acb186380c37e78cc30c11768e8bd96b2c6738fa17d5acaf9837a465a9e30657d491bf3122c6c795f306ab8b18468709ce744c4ad65cd3f 116 0x1000004480401021 126 0x80002086803,T 13 0x2c2312584624b096e0c520a55ca996f624a8961265430c91523e4b49e618950d1b072b125a511 112 0x404000004204010801 97 0x10462d08624404a1] (by decide +kernel)
private def s470 := R 7 [T 12 0xcfa6e30e10d61cb99161ecad8584e52ad271370e122cad87b3dc1c216829ac39065cc5ccc39564dd6110523a16e708de0cd41458ca79c233d770e1424bb1692da2d49e8bd0559a235c668e94742845a4a98b51822f4ab4442845a8ab384c7 97 0x100000010060020080400001 101 0x1011011d016111101,T 10 0x4ccab11e62c5456f17d0bd584b7b1e1332ac35d6f6b45f4b7961574b8853cab14f2043346c8bd58549 121 0x200020420481 126 0xa692a86803] (by decide +kernel)
private def s471 := R 7 [T 9 0xa48a496a20631ca49322561c65bcdb1832ee57d494245f4b2957071afabf8beaee2225f55f57418eae81e599212818db15f2fe5bd495ac2a44c90907a98e2f55d16b5254f 121 0x100020220481 126 0x12692286803,T 8 0x6dc578419bb63c3459f2be2223a58b11b376222fa89291129ae4857c16a78339a732628d73 85 0x21020080100000001 99 0x101113501d510111] (by decide +kernel)
private def s472 := R 7 [T 8 0xc10f633662c8b0cf52c29c3782e58b1ec62c8b17952ca31610cbac2bd8b0a962c2c59360d931a2d4971631fc33ca30f122ccb 119 0x10184080201 85 0x11001d0165111004001,T 9 0x2b671cd399707f0cbb9282c952b61c94164a95b67ceb09ab024e4a48fa95b5a56f0e30e950c3246c8f517e70874a6a0c11c64f86f65d87 99 0x50000c008020400001 111 0x11451574119111] (by decide +kernel)
private def s473 := R 7 [T 10 0xb094d0b5a8647c26c25afe59d6d04d93a17626cb518ac085d8598a72ac29c9b62c1dc5385da6e26d7714d2ca2d42ce3346f96a3d81f46694e5584094726d4f 99 0x18008060022001 97 0x1d0061551019,T 7 0x1c22da16a5249b11ead85b4c519a3ad2b0708dd20c0c5384c71be4786e8df26d4f 121 0x40020120085 95 0x14515341180001101] (by decide +kernel)
private def s474 := R 7 [T 12 0xa3957071a3a3ac8498e1e223c7182556f29616a5755731d2b0d30a52a44f8a0ac2282788e3058a9a474a098ea48588c905fb025e4a8969594335414342d4a48fb1c62c2ab8a735a0364a50e428881744d693e0c75e4a89812c2b28718a598e8e86398750535 103 0x10000840802040001 107 0x10111350591101,T 11 0x5ddbb2ea5fd4115d2a25c54b15d2a22eab4a9e0c1574b4a86296ad816ab3a82306a793f0a552d610e31ae5c555 94 0x128140402000001 97 0x400d0063048041] (by decide +kernel)
private def s475 := R 7 [T 11 0x26a69c54c3bc870a2c199514b5c454d3b01bc6e96159c37c87aa66882b4d93bc31a548489b2728ad94b2a69a9560a91d2364e509dace18250c9daa65c4d126a31cb7 113 0x6402808001 94 0x1680348a48241,T 10 0x13d0a795352c9e8556a4574b884a8b160c254f70e318ebaa621ee4f5950ba98e7a82d47a83562456853c7a9d10d42e8ad5d4cd 100 0x11004804010200001 126 0x12086803] (by decide +kernel)
private def s476 := R 7 [T 12 0xd98468b962cbb84e87045cb165dc7f0da16d7b0b0b861eabd9221821828183689125d9f17d2ca1562745cada3165cc3bd7b584a3039ac22e4d9 109 0x100060020c80001 117 0x1000010000d00601,T 9 0x95963062a561113ec3652b5b4525633345dcb69d60d32be3b86b05b8bd3345291e2be34ca7037b5e61c4ad5f1a64d8668a53ed4f 103 0x1000804802040001 95 0x14515341180001001] (by decide +kernel)
private def s477 := R 7 [T 10 0xf51ca3c431c7b0f51ca1ea9293929a5187c868961286494f13041ea2b657886976ab9031772f655d3f16129a9996e162534708588c929a3852514e30c52ca6a66748ab8ab9771251d24e4656143c4558c726c18e708f1584cb 107 0x85080200005 115 0x1103501955,T 8 0x929410a11a217120e63912b484d4dd0912ac3348d0912fcd90aa9220ba5d47d1712ce668a52a4282544aaace4d4b9 94 0x320140400080001 100 0x5a00d229209] (by decide +kernel)
private def s478 := R 7 [T 12 0x27a18e2f26d836d972fe9e8444db56ca18364cfa122f6bbac2a0852d034743466b5032baa68575430668db6055505c4eb6545fcad9435dcb1a7a7c87495b2da58535 107 0x100000480080204001 115 0x11141153411811,T 9 0x151086932b99672cc2cc2ec8f50c2651f02659934e6395321a2ce58c53ac2a7851c649522eccb 103 0x1800806000281 97 0x1d00615f1001] (by decide +kernel)
private def s479 := R 7 [T 11 0x11b20c558c928c46c46c558971925182fd391f248b6223656c40c9191b28c3266f8da1f248b3e2b650c40c4f48890d46db104daa62cea1b0e11b4dc9e9476fc534a1b2ab4825c649ee2be818cd5ec21a918a88c521aad8cf89b54d0f 104 0x10000000000c00401000121 97 0x31000011022d0862100001,T 11 0x2fc5388244e881172648db18632a47484b6a6386385c97a14e172639b630d8b0f519a2ce52cbd18636d61 86 0x100010a10040080000001 81 0x440d40654c04100001] (by decide +kernel)
private def s480 := R 7 [T 11 0xa52364d459ca3a821652949a94136c294f317d2362e4b0a2229a5dc1526d93d2964685dcb39474f451d4b1b6a0846d4b2eab297a16a345050ab21a2e4f9 107 0x400000084080201001 97 0x8020004000442d0062048021,T 9 0xb08f92822eab48d18851a62c25a5b314c3a4e49b31a429ac09511535843a56956c2c49e85a9d2c38518f329a3a503 99 0x100008408020012001 113 0x440d286091] (by decide +kernel)
private def s481 := R 7 [T 13 0x5849b95633c4e4b72824145e853d6913d504b09c211a17236458c9da725b84cca50b1a8253c619332dc30c99a8e23e55d6b3840b72ae2ad6d2825a54f2c28882ae5a4689865cd4f29a67868cca8d12665055b48d7b 107 0x180480200081 109 0x400084000000000d2061511,T 9 0x19a364b54fc30d3314b26655c970998b5324828549c2698648e1186302424db31c30cbb 107 0x100000084080200201 91 0x1113705955000001] (by decide +kernel)
private def s482 := R 7 [T 14 0x4787110a03f0be67cbf90e16c2d4711663d4a30878cf1ee4f4e89fd21c53c7187188a16dbb1691f2624711663d4b70668af1d6744fe90e3a2388b31ea6585bcadafa16aae86d5992fa624c6ac25d499 112 0x3004204010081 97 0x2008420d0061040001,T 8 0xb083645cac25a565065ac28e84fd750b196e32d611691b292a822c216e32d693025254d 94 0x2000108100402000101 97 0x440d026b048041] (by decide +kernel)
private def s483 := R 7 [T 14 0xad83a5672b64785e8b728236c31e4797f13e2bd5b0e95245dd5517f15eb3a361a65945e8b52fe23c46caf19e1d246c2bda72faad955057b4e664bea7a5c8708bf95b2e679879aea3a50d0c515b2ce15b5b58f23c63c9f0708eb59cad9732bcc7 107 0x84080600001 115 0x1110101113501911,T 8 0x6c9a226a3bcc30c70d91726896e2f22c25e4a89892e45c4d904455319559d4f5a4bd 113 0x6422008001 100 0x1a00d229209] (by decide +kernel)
private def s484 := R 7 [T 12 0x153072afaad865b163025a4bc95f2ee54d371f62a662c2cc9aa6e3ed8917930626ebe8f118362ca9aae0ab62c788558f177c30c6e8f519e3be9591e1dc20a5989e90577ce795f4dd6b12b27e26a4fcf10b8aae26aa89554dc60c9a8e55f57f 111 0x409008020011 116 0x821a88c21,T 9 0x2f45a8a996126e2e4c519a13728c4c9921372226684387b344649662a61a231464a862ccb7 128 0xc00403 97 0x1d00615f7055] (by decide +kernel)
private def s485 := R 7 [T 15 0x29e708d31b615d16e544a695e2da3d4618b515e30437afe57c186314bd2a277c9a88b53cd70b51466f826c6bab653ce717b29677837cef32e5fc58d3d0db2d61debda8630258cb6ab61ce22c2d95b03d9ae39c67af61ee33ccb53c8f 121 0x40020020081 85 0x40010051555d2460000004001,T 11 0x384748708e90c4aaa52d8b2e44d4a08fb1d23943a4e143436c1b63989a93a23cf31d23d40b51a258c9d11e2e59314d272b38b738561 107 0x10084080600001 113 0x400000444d406445] (by decide +kernel)
private def s486 := R 7 [T 13 0x29e08d13e658eb1ae55869ccc9725f4a98c705696b30e5386396a0a75a4c094953c35c658c74ccab0ca94e2d499865a9e5b8a793e7c86385a93324a2c653c9d94e6985c8ab18e6b8eb324324cf 102 0x1081204004001 112 0x881a00cc8b,T 8 0x16b2ca16d5ac2a4b6aca638f70a88b194b5b56b151594f90a59115dc1f2a8acaae86f8e927a3ec694649ae0b20b2e28a731d49 121 0x400020120281 126 0x229268a2a6823] (by decide +kernel)
private def s487 := R 7 [T 9 0x5844d4bd973534a38534a3af62c2b99e626a18ebd99318b2c29f89fadead89f95b17631c4d4e91413d44fcef16f0c92e4639613dd43 109 0x60020c80001 117 0x1001010000d00601,T 10 0x162698dd40d4f05e88f156b7874ac2a4816b69ccc98e37a5dcb688f1562ee63ade1ba3a5615252b 121 0x20220481 126 0x1ae92286803] (by decide +kernel)
private def s488 := R 7 [T 15 0x282ad94b0e396e61d53074a6227a7a86d9c21f60bb2ea31c6294d1f25ba822d46f99a29a2229e82dcbe99a4f54156c29aa995b4ac3843854d0811b6a091152d77 119 0x80480205 126 0x222228a2a6823,T 7 0xe896f33216a53caeb062c64149895d5c429253d7b15d50cb6ad62122e2604b52ba5e55f 113 0x402022048101 126 0x12492286803] (by decide +kernel)
private def s489 := R 7 [T 13 0x5f8cf0b53cc27ca998907b13e54c810b18bf172554a726619a2fd2523462459d5326462453c81125234172554aeb12524c0846ac6654a7932678468813cd4d 119 0x84080209 97 0x80402d0068048001,T 10 0x2fe53d0d26a36c21a1a6478c38d332d5b0db1d2414ad97f38c19abc96d53c17154cb7afe09f16d61c9716e2daab9c62aea785bc334b710ecb8b6b0e55d5b2fd3f 121 0x1020020081 107 0x1547415d0111] (by decide +kernel)
private def s490 := R 7 [T 13 0xc9155384b28a1866aca888b595f29650cb694f2aa8e8af8cd2ca8289294f5042d4678df14b50ca786594329e8887d94f4145947d8cb51c2caa7a82d381b2ae955444a390515d505b515d2e25545ad1d14f414306ae9652aaa383254f5056f 99 0x1009008020400001 113 0x810802410d0068c1,T 9 0x304aa8bb046aa23149a9d628e3ecdd0d31a27a88891b39429a584cb236444e1 103 0x10000840806000001 107 0x10111350191101] (by decide +kernel)
private def s491 := R 7 [T 9 0x5cc574a09ae3ec16e4fd5d1f6504e30c71ae31e47871afe18e4f86c8d35bc9fa8627e09e9827195e1b25389f0fb15a11e748e30e929cc70c593a316558cb94714e638e335d4f 121 0x25020089 115 0x2009003401811,T 11 0xdab697b18aa7862a6e61a2219a32cf905ca9e4ec6699205589b53cc70a896147c9b8b330c5946492332ce1 116 0xc02403001 107 0x340185455] (by decide +kernel)
private def s492 := R 7 [T 10 0x748c09412d2658538c51d20b92962a83fae665ad61d22dac08baa8213632d6946c6642d5810b5aee47461aa21d2b4a2219a1368d8ae9963cc54ce958438257d691923a54d 99 0x100008408060002001 103 0x101113501911011,T 10 0x13f28c9e97f1ec7443a5bf1465fc5c9620b9b7e68cd130e5acaeaa61d93863c89c9a255454d6b30c27a9296b13f57589 112 0x2000010000004204010801 115 0x210a000004110b421891] (by decide +kernel)
private def s493 := R 7 [T 11 0x629d2254a5850c8dc1e2864ccc391b59c6dc8d8698be30e46c7f6ec334a4a965384ccb3a364941fc70a224182e68dc1e2ee46cc3b7628ecf888987266c1888a964d852ce48a3c1614c3db4e0f619dbb0e118a18afa8708c572457e0b46cbf 85 0x400021020080100004001 103 0x101113505d51011,T 9 0x2dc6bafa2c6d09650d718e2f65bb6617e5d49e86399ad385d8b71f24746f8cd66c70c5ed971792ed77 119 0x1020080480205 126 0x229228a2a6823] (by decide +kernel)
private def s494 := R 7 [T 12 0x9583c8b93145e85495d17a7085f9d615b256649c63c42ba5047d8c3314648eb1ae2b655495961384789461921522f4668c936c324e30db061ab64acd33c4ad 123 0x80008488021 115 0x411076018d3,T 9 0x61957182554595090649d653c33d092f45ec658a79312125e8558eb2cd49057d71292544eb2620bd34c67a129582da549ae4253f 120 0x80040040903 126 0x92286803] (by decide +kernel)
private def s495 := R 7 [T 8 0x3e57d4740e95a4c09793e55f0d1866af67c8bb95f40c3a54953410e28d751bf2be5f865c73b36534af9d252d35 107 0x1000480080204001 119 0x114115341181,T 8 0x9d97e0ab37c37ca08bda9e5f99a15654c15a5599a17d2aca9a9e2c62d2a7972658a996f2722ac2accd15e4eccf 114 0x300100c401 109 0x1d00615d9] (by decide +kernel)
private def s496 := R 7 [T 10 0xbaaa60f71d2a9957624b897905bd5d2bea385d5811052eac4aa61871f6c4873ae26446fcc195f5e54b1710f11bac8aae95861c625092d62fa38d7952c5d4c897155d07 121 0x2000000224020081 126 0x4024002086803,T 10 0x16911ec786395e57c3ac2aca70b70f65ec5591e0b516e58862a0a3a52b53c53ccb0ab1e26b8fb 115 0x1004800802041 95 0x14115341181010001] (by decide +kernel)
private def s497 := R 7 [T 14 0x1552cc99856c888cb1925b4b52d24cd8512768cc78b982d2599c2ad870a6e1333851f5c42cc2ccea859b62272e196a0a549c5c8599c2b485b9b22be2b670a66b38b98b712756c55462a9e1962da3853b2c649d670e147d53 104 0xc02401000081 99 0x3485854c501,T 11 0x4d85558b26a534ad97e161222639ae0d159c3b826ce11ea35cc713e658a996d15362cbb87c91135cbb06b9f2414739662e650cc3 111 0x58009020001 109 0x10001d0561511] (by decide +kernel)
private def s498 := R 7 [T 17 0x6388b0535b11693628144514d7a4ca98e3e4869030c7206458818c209198e5b8faa78578f920615e272a798e5a857d4f4cc2be5354f1ae13e294af005b8a16ad59912dcd1 112 0x8000000c024010003 109 0x40d4461501,T 13 0x5a45046195d1b634c57c9fb3227eda8b4b166389f9c63a22b616a56e133a259ade16f23c8f95f27ea982a4aeb1250561 112 0x2004204110801 94 0x1008221680312200041] (by decide +kernel)
private def s499 := R 7 [T 11 0xcd1b629ed29bb16c53c55c9cb7629ed289cba2388c4ac6272a68334698fe19ab88728d356c81ade2063446d82d96329a54ac22ae1b2b086d86db762d83645b08ad287c82fc66952265892d2365631691b23885f8db3250d 101 0x2102408000801 78 0x2206803326800204081,T 13 0x2fca68bd1c2364b08ab0ab6dc770eb1a62b638c4f0ee18d8f13368c52c758d32664f83b9951f628cc7 107 0x1000884080204001 115 0x1000101113505911] (by decide +kernel)
private def s500 := R 7 [T 10 0x6797a37464836c6797a374424c966419e5e8b7992375ad0af13e16a3dccf2ae32a62cb1abe32a474b18f55bd5d16f0f5664819de19e3bc654b1abe55c34e639611e2bb8b19775bd49 121 0x18020020481 126 0x229a2a6803,T 10 0x13e2dc254c70991460cd3e4828cf46c50cb096e3be255571672a631c6882accd3e51117d2be54c868bca6a5242ecf93a4a7 117 0x4000250200801 65 0x400d007545041040001041] (by decide +kernel)
private def s501 := R 7 [T 9 0x15f414296708294c753d110c99892c2b78cb8a553c5954347419731d8b15b5f440c69ac2a6828c4ba962be6bc5f8fb0a561c2954b31c6b4cb98134d53 119 0x1000000000c0080205 111 0x1011451574119011,T 11 0x5b42da88b220f398754c7196f5d4b6a920bf146ba90560469c30d930699a731eca95f5d4a6af232215f30c578e13a561 121 0x400320020081 99 0x11411534118101101] (by decide +kernel)
private def s502 := R 7 [T 13 0xa98e91be40c5adbf234ee8332548e91b2b098114727ab4b42081b32434c28aa9b53aa1cac69858348d0878d71b24348d0495531decc90d1d5f51251326643948691a21a3947510d175dd62427ac48a1ad21d2a888fa72ca85acaa8bb2a46c8e51393346eaca27260535 97 0x2000000060020080009001 117 0x80000010002d08621,T 8 0x2bc5d82d4e714e14a579a214e6682949a96a6782d43dad610e5d89b18952cc7 71 0x180080600060000000001 91 0x107511856040401] (by decide +kernel)
private def s503 := R 7 [T 13 0x2662f48e9470be95715758d511815b446c5f58b276b4a9e2d292853d7327658c99a7a02d4e123a638cd1ae918b69262da64947151282beab623638c3045eade19a169384b531d55 121 0x2000000000060020089 109 0x401080010042000d2160101,T 11 0xb3b1658ca79522a25cb522e215631c7191b72453de93640d117a58c5f99628d672c217e3354f5a41462dd6728658589 112 0x41004204010081 97 0x8400d0060040001] (by decide +kernel)
private def s504 := R 7 [T 10 0xaba622a257c2beb093d262b89b61a62be9895b2c2ae8382a79a6192af95140c62453cbb9630e223454abe18e36cd352417a315092620b518abe8db3d4ef 121 0x8020020481 126 0x2a9a2a6803,T 10 0x2861092044688496218132a4ed432563c26c48493b32ab3932a682b54d5c40b79b6a1b3e0b950d951434ed41 103 0x840802180001 100 0x885a00c089001] (by decide +kernel)
private def s505 := R 7 [T 9 0x71a9655432e5ccd71535fca3865cb99c6afa921472cc5f8e30e11926e8ae8bf947524d756c36c708324e31b635d490b51f6a38c395d52d67 123 0x84c8021 115 0x411036018d3,T 13 0xaeba21f4d48beb2a5e81421c4ce89931c698d7274468ba97a7082ecb596916e57c690953d4c9024aea2b4cd 121 0xa024020089 119 0x4200904340181] (by decide +kernel)
private def s506 := R 7 [T 14 0x1ee4fc47c16c48a06c394e0b4aa646ca59ee40c2ec4e49e8cb28e518cd6c42ec27a9c969335871512d2ca9a22b66dce398712e30e539472cea087b90f4940b740ca70b295b28e649ee43d6b0a515617e5382d9ad0ea3dc970ab28cdf 47 0x180080200024000000000000001 57 0x8421000010002d08621004010040100001,T 13 0xab19529a5087b86694e1422c4af2340a7ad2544aa98e2ec57942264589ba1026149a98a08f53c5985858f4dcb5 97 0x60020180088001 100 0x3a00c2aa201] (by decide +kernel)
private def s507 := R 7 [T 9 0x14a2fc5547a91d32c1667a92730432c5f9722725c4bc8a6a3a1552954f24e6c85b84e8952ac26c3e8914742acb90a89333d48e855a9e5282ad6729e939a20a791d24c5598e32ce9 119 0x180480221 94 0x6803088c8301,T 10 0xa79671ec4389f20c2f4628a525c14e4247b10e1bc4f99206b2962ec6f09b21ca1137142314ab 81 0x600201800000040001 71 0x7401857dc144100021] (by decide +kernel)
private def s508 := R 7 [T 15 0x728e93342bc444b08b931c554ad9615b413f2cec49692e2aa95b0d2a821763645f8b72ea2e555286b0b1605759c62cbf9670c716e9fac256ca6aee0de1ec59cab16eb19c21c2618584e119230cf5 128 0x2c00401 107 0x4000741585555,T 11 0x2d65e4ab8f91572de5ba3a42416ab69866385bcb596531c19534e439832dc4e4ab3e46199a0cd2ec9f855d1d31ccf 125 0x2142009 107 0x11035019758f] (by decide +kernel)
private def s509 := R 7 [T 14 0x15543478b2252c9e852c9e8e94343a4be96f1e22823c4beb4615e7195b36c2b6868e33e49aabe189262868f151c3e42fe3149a925604bca1aa784e8668bc9d28684d4e91b67886d8e938d3f 107 0x4080080204001 111 0x1547415d011,T 9 0x10518b13d4347889e8bf38caf15322d570af94f67cc885359f322589050b52d24946ea7a7584145a4b167cbd8608f553c11ebe8f151cd3 115 0x40c00802041 111 0x1011474159001] (by decide +kernel)
private def s510 := R 7 [T 13 0xc30d129c2226890d0e94d4cf0e98bb59c2ed532dc50cef882983254255871564f86786798317677c691552823345d8af9552a6334628bb7d4ef8fe20a2924f45f5ef40269caf98320afa8af9a7307059df254c7 71 0x1000094080200400000000001 65 0x400d007545041040001001,T 9 0x5b43c462ce32deab8c697b58c29e6283f99d156304a30d6a9e5cc7192a52c2b44a8c53a553 121 0x20000080224020081 123 0x20000010434019] (by decide +kernel)
private def s511 := R 7 [T 12 0x28eb29f21572a67c84fcb51d655cbd9921a556cae9536657103165e965264648d95741b6ae93d57ca9b120314db1ee59d712caab864ababc834c728d916a7c83d57d16d2ae2ec69aa6588af8d318a624bd07aa6e18362c9d167306a98e332569 115 0x40c80802001 116 0x40108a1a88e21,T 11 0x274294888c30bf28e628a391a1924e9be2ee30c3a4d72ec28e30c7191a12e3249d16b206528bd2bc2ac26c9717e324c70a69f2324cd 109 0x800000000160020080009 117 0x21000010002d08621] (by decide +kernel)
private def s512 := R 7 [T 9 0x1862485b5a43f8a321e2be544544b6868a863f8474ad12e5b823e4e8a5344e12ac133554bf15147c554a894d4dc212b28559c2a18c188e8e12be544ab15130c2d49353c9b 100 0x200000000000c004030000801 101 0x10000010001d00615f305,T 13 0x74a561bb32ee89b521aaa82fd9f37e5bcbfab61ee3a56d05f8b52aa434a08cb16e5289a97b42425c5d9ae018d9133a9a96d3045b95e38567 113 0x400102102008005 122 0x200022068031] (by decide +kernel)
private def s513 := R 7 [T 14 0xeb26646c292b69972864d430450d1b222db8ee0349412dc658c12f4828cf07197a888889f2b38a68af2c62ec18a5e8cf1868d87ca2221a424a363c444434b3a364cc9f15119630457511135414444609f230cc7 107 0x1000084080240001 115 0x1000101113505951,T 7 0x4fb3e05f0fe27cbb206af826d8919511aaf8aaaf65b53f 109 0x1020020480051 121 0x2410d0061] (by decide +kernel)
private def s514 := R 7 [T 17 0x2b6544929432d4868cd0f60c61ec594af9032aa544659ce5286591a2ac2145a96e14a48c5b8a71612d2998b524a3985b8f717c584aa9252b64d8689410b496131c66a664948708f16e32cc3 112 0xc004010083 109 0x8021004000042d0063101,T 9 0x49571125504a693906cae25045353965c54cb59251d217d505396cc27455852aa643416a30d5321a95886953494574b48958ad32ea6a6e55589 98 0x810010048020001 121 0x20008002450d4461] (by decide +kernel)
private def s515 := R 7 [T 11 0xa194b0a795b2a4b885449c9521b4b88bac788498923a5c4ca8a19956cc2e2a5943684810998b496a638cd48c584595431335545954f0adb1e18931c66a4671551294155274668a531d47 112 0x10000000000000c004010281 94 0x8021000690b40808001,T 9 0x30c4243d89f1864e8468e126a2e643c7b1862ca4f9721362124946194a29e30cb509f2b4ab04e8c53848488f98b30d0d 100 0xc004030000803 103 0x40000040007401857cc1] (by decide +kernel)
private def s516 := R 7 [T 12 0x2da708f12122ec3c426a2d460986424a31512ed632de18a1752ca494abada302b1a8e1c24743e56354458c61a6a2c25a54f37c1ab545251ab584aa8a893565c352b88b89812d2a393518130a5f55156c604664848e958431d6953d27 128 0xc00401 109 0x1111011d0165511,T 11 0x2de31dad31e2d2cc8c39471be3dc68cc794e31d0d0f71ae13d35cc75ec3c4b08c74fc1dc1dd731a91164da6a31626d53 109 0x10060020881001 117 0x10000d04605] (by decide +kernel)
private def s517 := R 7 [T 11 0x5541c6b89792d256823c4f93f38c6884fc3b8535cc594c09792d2958aa9792d2689462e62dcad8ba9650ee5cd892824c82d6aeb124d4ad50c2d25954726a16d5c4bca962de1fc478af27ea18b28cea82ad838d3f554f3 100 0x4204110800001 115 0x804110b401891,T 11 0x18614d2be47ce123a30c1ca528a196147411c53c2382d734e16ac5b4a093f24a4e447c16847147664e162cab177161474668c180fa8e1fd4f32c32c22d9b01cd9912aed88b62c9b 99 0x1000000000018408020100001 109 0x1000001011001d0165111] (by decide +kernel)
private def s518 := R 7 [T 11 0xb095129a57c26ebd96b3947a819ebd9ca1ca9a9ae105192708f10e12227283d86893228c5b88289ba22728f10549c2324e954c264518f10bb26e3c4e51ae3a5350cf434f7 97 0x10060020080000001 101 0x1011011d056151501,T 10 0xbb2da2dc8e92e27a4e85049717e868cc8bf2e45049e97929a7881632f5892e29f86947ab6667c5c5635041cebd97153561 109 0x160020880401 117 0x11110000d04601] (by decide +kernel)
private def s519 := R 7 [T 12 0x3bc5854d05ad7716e55d891de544afa9217f2c2739b71892a2585574d432a6058512562d470f71051053254904fa0a998c18f70e39ce6dcab8749eec48748c11b2b09814d42fc6c8518bf60cba8e951d6d 121 0x1000020420081 102 0x20286296823100401,T 9 0x16d2c612b3c4292a192b31d1d1633341d28685252b3c45056105aa5663a120bb33e64474a1a0e94acf12369d8f5 103 0x100000840802040001 107 0x1010111350191141] (by decide +kernel)
private def s520 := R 7 [T 11 0x8f870afe30e1e68f8c494d2ca4d57f50c3a4374678fb4e4a4867a864d56701bacf97f26d7b15b2ce708ad96734c59d510af19e5fd4351c38c554a4b3226ada8ae96b2cec58b29895853f 107 0x2000000000084080210001 115 0x108100004110b421891,T 10 0x322b5864a9657c1c635cc90ad3653d01744a9923653d2ea33e192bf8cf52c18a35e013d65f4b150c32c8394307a9b2a58548d95ad61 99 0x8002009008020400001 119 0x42109443401a1] (by decide +kernel)
private def s521 := R 7 [T 12 0x18e32c59a3a23a4eccf0b2a1218e8e8cd3242c2544ab0b2a1213650ccd03f935136558c74749d9922766784dd1113532431d1d30cdf0c485489b5c431d41324f5 110 0x300100c0001 109 0x1d00615f9,T 8 0x9b0958eebb814c67095182cf8af0b561ca70a90cd3e486857a565b85d87c90d2565b88294e5dcdf 121 0x40400020120081 99 0x1011451534119100001] (by decide +kernel)
private def s522 := R 7 [T 9 0x659434241960b55dcbf5cc604a596d0e95dd2b065b025b4bba86708332a496d1775e52b1950e91c23b8cf50d1d05251d19a748b088325632cd90af34c32c2d4bf3854f 99 0x1008408020000001 107 0x1113505d1141,T 11 0x23e41c345990469c25949a85291126a385a90178b3394688cd664a90c10c10e3394668c52a589088aa252c9aaf21ee18e6f8a990d18e7085d95517e7199217e41cd9 97 0xa000000060020080001001 117 0x10002d08621] (by decide +kernel)
private def s523 := R 7 [T 10 0xa6856ca91f218e458a6932b58c093b2c61523e462cc761c50ca6b2a5381962c4a9234668c54942a6b685cc5cd8b27658d89302aa94d0ccb12554a994d58533 112 0x4204810011 90 0x20002206803322800001,T 9 0x1b27386c8bb16a7c90519e1762d414655a224142d4cf2e43442ece719e1763946fa226185e8a517d33ccd 113 0x10000006002008041 109 0x20000000042d0063109] (by decide +kernel)
private def s524 := R 7 [T 11 0x3161d21d2608b08f91d22be719522d61f2a09ca878294c903498114a648b13c428699982798bd95116e3151b092982394344bb41c34474828d251a2236999823c4ef 109 0x100000060020080001 92 0x40000020005a10c42100421,T 8 0xafaaa5345a5514dc26c538a8a6ea78314bf0b729d6705594e1652aacc95326d43 100 0x20c004030000801 103 0x7401857cc1] (by decide +kernel)
private def s525 := R 7 [T 14 0x2caa38a39351c6a986c8a6925344788569d2b38748d157c0d2c485a4b92964f4aa91a0c25fca5a820d63ec65aa614e2dd5f23e21a54d4758c10d2e4569d22224d4d160459459d3520a4456d 103 0x840802014001 94 0x2000221680310242109,T 10 0x2d4b185a4c52ac60ccb936c585a58b2ec30665c998cf19c57dd315f5fc33ca8ac6a583148f10629d6b 87 0x100018008060010000001 109 0x10003d0861119] (by decide +kernel)
private def s526 := R 7 [T 15 0x15105b4b498a684afa9e16630d570618c153ca8861aae4e867cbda9e55afa17e414748a89573dc59caf93f36ce30ada6a5b4a882c54f2aebea1a2ae3dc17e2f4af8bb1b23a45a90d1ba5958724ab3834d6953d53 115 0x60c00802001 121 0x450d4471,T 9 0x14640c598818ab1662e8599030a32062cd8f0b3206eb84f58723e345b32942eead8adac62c258d4f48c2b6c594f14f58cb7 112 0x100c024010081 103 0x4003401844441] (by decide +kernel)
private def s527 := R 7 [T 14 0x811d734627c3288154c5a4b09993f61cc38488b1629ad39532e478828cf72ac52ca3893b4e1aebf8668d71ec3ac818f72dc32a5e4a790e58ca694615665b860ca2ac444b91e2ec819440aa62ac5a4a89723c5ad 60 0x42040100900002000000001 71 0x2000008000100340180100000000001,T 7 0x5dcc59810df32a5ad4d1812c29a82ccdf186988cc96917d2d6bb86d97d4c541 112 0x200004084010a01 122 0x202822868231] (by decide +kernel)
private def s528 := R 7 [T 11 0x4dc21aa795b26e4189364c4dca7b0617b3940d7664b93167c93f21ab982e6688df4dcad829c47ad24e54f54c3c4728f90830ee29c47aa643543 123 0x418008021 97 0x1d0561111011,T 12 0x6b2e65795f0e906291e28c889391d25cb320a32ac4e8678dd95763c8f5f416a4149d0db1465c8af8bf2ad8b1e20d137e6bcaf13e2fd1b 107 0x1000004084080210001 113 0x100100540d007245] (by decide +kernel)
private def s529 := R 7 [T 10 0xd14e44e4a1ac25a42867d8b096a13d352615392c268afa11b3ec688b53e414e34c87aea584152cc969495710be8b3b0ab0858429599372549691b2928ca97d1bb31ec2a721c340a479971612929f8a55d541 94 0x200000000108100402000101 97 0x20004000442d0262048001,T 14 0x63ce91b63c4c396f4748486c9392e65fc2862dc65ace60cbfb3e6dc54d8718f29abd9d640c3025b4eb46c3c46c8eb2060b5206a491110320a9e92546d63 103 0x840802400001 107 0x11010111350195101] (by decide +kernel)
private def s530 := R 7 [T 12 0x594b10c2b125f4c9139072afa888c90dd143395650648bb1a27b8ef4d40ef52ca8943594c48a5a6ae585f5110452c637d6510d325a7264624588a1a2220e40d351351d43a450d892725e4be872a222ae54d352659507baa66148696510d10d2d25e4c0afa594c915b21e55c4e4a5af22a6b09814d55f 97 0x2000000060020080001001 112 0x100000020005a10c421,T 9 0x56c609611ba5d45d431c3bb3e6684d88f36c9e8b78be8a6ade4e8a583bb2e5cc9e98e11e26a4e8c7584d7 121 0x20020081 119 0x1114555741191] (by decide +kernel)
private def s531 := R 7 [T 13 0x3154d1c2724554392ec98b534f933204e932be8f90f94f42467caaa11b2067c86688d2a54d62418635d890798639532864f5b92a431c5f8cf3922964dc679632ae334628cb624b95f43aa548658f31e23958953561 88 0xc004010400200001 100 0x100000120005a10c020001,T 7 0x17118c18d4d1321613346b97a07362c4d8b498153c57c92941172b185e8b735cf9 93 0x1600200804000001 97 0x10001d0761159001] (by decide +kernel)
private def s532 := R 7 [T 10 0x2929a8e109a8e12f6ad9492ceca817e3a49cab6525351c2d98c485b8b52a64e4182b893956ca4a6a16a70b3e1a211a608136e48795c4b49920dd32a69c8714b17eb88cf30c14a608c91a22d4d71a12ea4cc2fcaf3856d 113 0x400002102008005 122 0x200822068031,T 9 0x1770bf16f2666c8e90bf34d09069052ada15ec085193d62cb11813e433e63c8f2de18a56c9c8f92fd7718b504e1 99 0x8408020400001 103 0x10101113501915011] (by decide +kernel)
private def s533 := R 7 [T 9 0x2ca5745045d56907f23e1a66fb164e8698810d323d6f0b7aca2ba5451d222504ab1510cd44417a34cb11d2335470b286baf668ccd504c711d276504e3 121 0x10024020089 119 0x5208904340181,T 10 0x428990d723c554ad96e44433c6d8d728d6317d2a65bcb0b024ec5842dcd320635d4f 112 0x40004204810001 101 0x100440d00664d001] (by decide +kernel)
private def s534 := R 7 [T 13 0x1622fc2d47a8cb19238c20c3246b16124c7185a5cb35e5dc737cc2a6e586591d1c6ad9771771923987195b33654c4376c2a2304a68f5316a38438ef60c57ce370c0b521a32ca88c91ea13bce10c3849ab5e4598e1d934a28ec597e192588bc9651f25b4888d9414eb 115 0x100000010000c00802041 123 0x40001041451574159,T 12 0x3165cd3d19f2ae5a55b05e95b17e9a8e919a3e45ed0327ea78818a789f5ed430b4aba56ca78418bf55d2b 121 0x4000001020020085 64 0x200008a3a48c102000000000081] (by decide +kernel)
private def s535 := R 7 [T 12 0x36dc318c7bc790b73361ea58dbf34ecb8c5ad614b5c47ca3a444554a4a9a19b0bd16a67dbf34e1341bb2e2ea6446306db366fcd394a5ad35 107 0x480080204001 115 0x1011141153411811,T 10 0x52d9907f14629a6386687d30e5ac9289eb2ac489f94b664a90248316c4555813322a4f9 88 0x100000000c004010400200001 100 0x120005a10c020001] (by decide +kernel)
private def s536 := R 7 [T 10 0x1ce0832d626d373c46b86bae22de52c5b93714d1694dd7b1111373858f0d75c4e50a79c214b272418a194e296659ca1c23c4d10a728632cbd54c35c56ca79ce14f39c748d73250d 97 0x1060020084000001 109 0x1d0561111,T 8 0x314584658c74240b553cc72c28e85a4c097154c53cc70a534218a5b935584e10be93a3c4d7 93 0x1600200804400001 97 0x10001d0761111001] (by decide +kernel)
private def s537 := R 7 [T 12 0x17105111a295411952fa0570d217e4e5a93f22c6ca96e27c7516929232c8d91a16a16ab294a7988d9870f31d250c8d9f6139654d19872d450c8d93950431ca3821d952be9c91b344f9 102 0x2000000001081004020001 94 0x10002000221681310240009,T 8 0x1c219a1627a8648c53ac2c4e14ac23c5b52b15f2cd5b0669f227a3350321aa78fb 121 0x40020120081 95 0x14515341190001111] (by decide +kernel)
private def s538 := R 7 [T 12 0x718f121a1e2444668e321a21a54def1e41914d50926218e3c51d1ea1ea3c85188695e31b861b23ac474a69e21ea7194a1892ca54d091ea1e28e87890d3ad970830de2ee2d8b79162bc424bb8f531d6b 121 0x30020081 111 0x111451574119111,T 10 0xb519eb68bf9734942bec58cb8f74ec30d6d0c0ae6938f5554494998df4f41ee9d8738c71be848f556c3d51f 100 0x100020000c004010200001 109 0x8008002000d0060101] (by decide +kernel)
private def s539 := R 7 [T 10 0x2a547068932b28335771ea1d35dcb794758c2654f5042d2448cc9792c653c991525e8b49410bf2aab88b18fb1965e8c116a7c85e8990a3ae26e45c5992a42aa54b123e4e1 97 0x23020080400001 115 0x8021003601803,T 8 0x1f23a43e4a69055249886685e8c51c2ba8e920ab48c1870aea18e6685a91b3a561 119 0x5000480080205 126 0x22822a6823] (by decide +kernel)
private def s540 := R 7 [T 11 0x23ec59432e656c45849c8b14156cb3056d8b2da5dce123a282938d726c5b4f38cf8b095f5dd990f61368e8519ae2825e5272ac39c57c8b14726c33cab0a6b46654a09790b329a448289a3172498668fe2725e49d56cc3 99 0x40000000018408020100001 109 0x1011001d0165111,T 11 0x5f55d2dac482badf98f5f423ce18e714ac1884abeb08294d6a1261c304bb8e32be5b4618bd5747dae235262551 121 0x100034220081 119 0x43149043601a1] (by decide +kernel)
private def s541 := R 7 [T 10 0x528bd5ccc18cc9a71056d420c7d9731a6b7a561814aca197362c5cccb02f12b0f622c7d0fb6d4c08cb5ec4c44944acaaaba5058b0618fa7a465b326d54b 99 0x10009008020500001 85 0x10802410d0060000000001,T 10 0x22260cbe9350bca864e5651115c5671492c6272a9853a86bb8998c719e2666d8888ad3455f0aaa221f2a192527253547 94 0x4000000000108100402800001 97 0x4000442d0062048421] (by decide +kernel)
private def s542 := R 7 [T 10 0xca956156af868a9a16a4c86c8d719a5e8488a517217a20c468b53342ac5e9ae7c823a6c8d118e18f1f2bd93527e6b9561ae5b831c58c5d082254d72f511 119 0x40180080201 97 0x1011011d4765119051,T 9 0x1ca2da4253f26a1c27c90d3dc17d5e4c49513e4888a8868b324349b866951584e113714f5ec9f93533cef 128 0x2000c00401 97 0x11011d0161111011] (by decide +kernel)
private def s543 := R 7 [T 11 0x40c9893d1f21031f2c187cafa8e838c789614ac5ec69a921c27c90353420a628528f5212bd8bd9a62d265ce789eaf6708608bb16a5549e9251d240d6d54c22253482a5612a22c4f8b097a2a5530a998a38464a063e55f 121 0x400120020081 99 0x11491534118101101,T 9 0xc13e439cd90f919e4142be52cf920a33d632e44d4528a917226a294d11351791722a4a5304c305d94b186152528cf414cd 113 0x200000006002008041 109 0x42d0063109] (by decide +kernel)
private def s544 := R 7 [T 20 0x50cb685f97756c1c2b49572dada893849cd91c25d8a896916950c5a54f13929e5dc5f96916a2ee5a473abe55ca88cb28e30c6090556cb698e08112aea9ad1692a25e93ac586c8d70b4a9e50c6a55b27a5b4c7063ab65b48f0bd2757d 119 0x400000000180080205 109 0x8020080810042001d2168101,T 10 0x4f4848ba9672964384399f3064f4b386494952c950ad1e246c5ba0a09b2865699a14234c78854a0a324e9 99 0x100008408020004011 107 0x101113505d5101] (by decide +kernel)
private def s545 := R 7 [T 10 0xa182aec499274856d5f2da50ce3171171324dd0a50c55f45c4a0989324e70ab96d2f64d8c49412a43241c69997b2ae4d88d1412a55f141314d7 121 0x1060022081 109 0x10042000d0060109,T 11 0x8e9351b509273c3d4e51792d2f791e31e2ccbc8f518f166292bc8f5814524b4bde528a0864d6f34e282ce9b13dabc8ae98d524275693445945e91d0f74d581 86 0x8010810040200000801 96 0x1004010841b00c0180001] (by decide +kernel)
private def s546 := R 7 [T 10 0x2122563bcbd8ba93ac58324b19d21825589d5f430cd89a720e2f657cb2afe0c92fa749055ac32460cb9b4e62d7531c10a41d7f34e0d91ceb296364c58d7538c2d6749051ee5d56f 121 0x80000400224020081 126 0x40104004002086803,T 12 0x5eca58f62ec3d4878c523a6349b8bd26cb50b58d629ea58a58f62ec830a31361365d94209b18c5b84d8bb1ec97 71 0x180080600000010000001 97 0x1d00615f7051] (by decide +kernel)
private def s547 := R 7 [T 10 0x788e32c22c25e853cb7286638b093ea48324c717aae831cb09ae14f5bcb09d239d030528ab91a668a197a3a431e66ac618f292668d918a3a54f0813d4ef 121 0x200120020481 126 0xa692aa6803,T 9 0xa084a9921555ec5555f286624bd0659ce35c414749b23753f0af9513ac27a57897146ab86ea7e19e374f74ac53c5c55b28614b2cac49815b535 120 0x2040040903 113 0x450d006001] (by decide +kernel)
private def s548 := R 7 [T 11 0x13a2f6282c585188f52c658bb23415f2e4549ca2345e86f8cb1464e85198a558868318793022ed4f0c517a2e4b18472969b8b4999554a1052ddd08c52d8f116504b5 97 0x60020180408001 103 0x7401845441,T 14 0x63a725e4c510d0c55e4a89921963e47882f4a88c32c253463af24e4c1192718a58cb33c192cd8bcab66f8316664ab1c619e1ac4f98ebc8be98316d66ca68cb584d9 82 0x2001300100408000000001 107 0x10b42180425] (by decide +kernel)
private def s549 := R 7 [T 10 0x8888915f314264dd1d2334444ca8a31ab32a28cab15f0d92f6b89022756f05a84b67c398ad95e53c5943355f1bf16e3356b6645745b4aead61aeafb6a0a32bc6b94f5bcc7 121 0x4020220481 113 0x2492450d006001,T 9 0x2a4574d91d21721322a474adacc84c88894d17529ad48aab322aadc9720cd5d4929f208d5b4aa94d3a581 112 0x80004204010081 97 0x8808080400d0060040001,T 0 0x0 120 0x2068040103 119 0x42109043401a1] (by decide +kernel)
private def s550 := R 7 [T 10 0x52cf90b8a66344bca7e54c1655e53f14b1c29a95350c1352e263ade52d5b0a5aa64d56105db0e5bc2bc6b98b4fc2beaa9534cd67 113 0x6022008001 109 0x4000041d4567501,T 7 0x7c95d14d59c5047c8b0aa6658a095349459ca9a2219a15229c9d0c32d4e9 99 0x100008408020002001 91 0x101113505d55011001,T 7 0x5d9e23acd31a2a6935 86 0x10810442000000101 100 0x20885a00c488001] (by decide +kernel)
private def s551 := R 7 [T 14 0xf529a192544a68c116a4344349896b71c27c6795f65cd38ff9e351d9f14d28e73c69ca3b3e17edba0614716ce39035bc3248191116523a21d750a48f554c8e99a00b604528788c923cb11532fd87 99 0x10000c008020401001 115 0x100145157411901,T 11 0x9913d68458849ca5162b898905e8a5162a7aca2123d4a7a9a08f932424dc8aeb12a594d0b8acea48849b9292a7a3a1575d46d8a791d59d35 96 0x100000042040100080001 64 0x20000801a40c112000800004081] (by decide +kernel)
private def s552 := R 7 [T 12 0x18920acb8c49415fcb987d8b734a356c48dd8828b566cd5b2e3463ed7b286bb87d88296a495810c118e3ec929b310565c5ad430e94d54f0528e15c4829351055956d0b71ea5746c83aa821b652cbd14b38509 107 0x200010084080204001 113 0x400000444d416445,T 9 0x50c8d9a21c63accb0ad8931565a8a889316e639d20a89322ace908293d2824c8cb182a18558bd46cd3 92 0x8000420401108000001 97 0x440d0062048421] (by decide +kernel)
private def s553 := R 7 [T 12 0x2ca3523e4ec8b295571474b020716c4424ad1d2b494106e9d938a3a581038b622b474ad25054305b9c237d11070ad22debea720e12f6b494108f1cd3525549d6054d 121 0x1401020020085 113 0x451d046081,T 12 0x3a5c13521c2ae93d2aa2fab6b021bb334534d6881b767481fd7b1a616e334e12daba8baa0ab481c274aba23642492ad25553117b2daa481f6bd96d2bec19751113a561 99 0x500048008020400001 107 0x114915341181011] (by decide +kernel)
private def s554 := R 7 [T 11 0x1e239468acea48594beacea794107c953292255751751e22bca485e8f9254634848dd1e56718914f5053d50c21c19e4387959cc18bf1414f56104aaea11b82c358eb0e11f23c85e8cf255671532fd57 91 0x940802000400001 101 0x400d80754c001,T 9 0x1a11924b89996b24a2921f65ad4d65c1be469ab182db96e0df52458533262bb85d54929a4c5570a8b0a4c45acbaada49547 102 0x8080001021004080001 112 0x80a08a1a08c401] (by decide +kernel)
private def s555 := R 7 [T 12 0x2fd1d1393d433436c77a623ac70a361835f48d98b2f65c4ae8709f24e85c4ef0d95742048da92b08bd9712ba0bd4c475a92788324628bf2d6668c59953ac5ecbb9953850d 121 0x4008020420081 126 0x20b2292286823,T 12 0x2b684864a62192b694f19533e6cc2844b8c91ce988eb1655b45ad4f7ec53cad94b1512b652c6b135282758db196ef8758a78a88d63ad6b1b652dc3032b2e2b456d8527a53dd1 99 0x10008008020400001 85 0x20408002040010051555d0460000000001] (by decide +kernel)
private def s556 := R 7 [T 11 0xb390d53cbbb0e4fc3669a8d9ace4fd6308315625d27054d4f61cb193f24ecd8a78bca4e27e59d636ac1a2b09530952ca5fd630d15dc6b835c609511e23345a92e5cc3048353d7b 103 0x401800802010001 97 0x1011011d4565111011,T 9 0x17f15e15e3486890d0c71a2298c799f2fe1386967419a5e8b28c331c868d161c5945797f5c43a49a8be8f147495 103 0x100000840802404001 107 0x1014111350195141] (by decide +kernel)
private def s557 := R 7 [T 12 0x5c9230bfa4a37d650c719e3d232d2530e37d6d27a3120b918e33c65b12aa831c5a8e773c18e178497a4659675957912515b15b125e909289224a17b9e32cb3ae20b518e6f8569a25e467d8760459d41 100 0x80c804010002001 109 0x2000d0061101,T 10 0x11b2c25d42ce688d728c4a8bf1ee0a30b92dd4d2861492864cd672ee8d846cd932cdb051a9a0569d6b39751b6a18cb33c2d4f3 119 0x84880209 97 0x400d0068048001] (by decide +kernel)
private def s558 := R 7 [T 10 0x36c67a2241461cb592516a18e9999220a1a2649d606911a1b63db1266c4d56535c0cb4fca19396243a55338450c9c8a7135272ab8abb0e2de61cc70bf35cc3 113 0x200000002102408001 115 0x10001103401991,T 9 0x14f08f1ce65d4b27e0d23e539157296c48ab93f5c40cf2fe5ab464cc5ecb1a9e37d61 107 0x8000000980080204001 109 0x8000000000040d0860109,T 3 0x17b4ed43 103 0x100000840802000001 107 0x10101113501d5541] (by decide +kernel)
private def s559 := R 7 [T 17 0x624384a88d20d620c20c358d226a29b661160f42dca88d226a29b3a25422d710df97f1632da475cf17119a5acb493b16a5546389565cbd98a39e65cbd91a0d22c2574a8b3a61cb89c237e73cbf96e5382fece89ab66298951535c4bf 103 0x10100000840802004001 101 0x4140444d407545041,T 9 0xba94d0a1b6215672481a9a20656ce90a72ee50d755a42dc628d92fa5a4a6881aeaa08b49991d236561 112 0x280004084010201 122 0x2862868231] (by decide +kernel)
private def s560 := R 7 [T 11 0x7f31cd1818d4317b2349a8788b52a465c14d851125847f63c3e4222639b65f863d7520a67cb38b38fe2fc47afe0f614356cdb05dace36cb71265785f8d91ba1627885f8af36ccf 107 0x10000084080240001 113 0x404040444d406545,T 8 0x52c9f83ecdb0bf3844fca09ae28271ace1321c6a094b0e151d5b15f2961a62f454cc550561 123 0x848a021 115 0x41103401893] (by decide +kernel)
private def s561 := R 7 [T 9 0x8d15218c296a78a1a76152c390e14b53c9d854b0e156d394e19666c50c21d5f4ec53d6b59c0c92153b23a5b83d861d4f52cc7 103 0x1800806000401 109 0x41d4461549,T 9 0x1d218a32499b9e694e10bead26984787089b39e51864b262debf96b5ec17e3a57930264535 115 0x18040800806001 121 0x550d4471,T 4 0x3cc6052513f5ac36511 113 0x40202102008005 116 0x881a00c01] (by decide +kernel)
private def s562 := R 7 [T 11 0x6899e36c1791a267ace5182be414aa99e35cbd0791222e46d8d73143eca685bd672b616ab1a8216a3acafa66668524a693359cc8905344b70758c7266b38a49415dccb 119 0x200000084880201 97 0x4100441d80630c8001,T 11 0x5ac296d38b5b2e55dbf1876b49f0e114a3ac34c848a51c23ac9f0e91d63db3616e0bf2b4e91b28e85bd6b14a6041b2304789d2db874b0e0c95ad5730c3a4708c099236565 99 0x10008c008020400001 111 0x491451574119111] (by decide +kernel)
private def s563 := R 7 [T 10 0x23cbc8bb98a17e7d8cb55c32d4709f19e13e33cfb0e78f634e6ec8f2ae5f8384bf32d6708492527217e34c58996b38c5a9651d1f0c30c52c42c53d0c526a4a84a9032fd4f 99 0x8408020050001 113 0x440d206081,T 8 0x534314c717aae8a095114b2a2b095527a6d8296b5a3a2d63246d86d96ea08ba9051eea6a922d633e5249e94b3250d 107 0x10000080480204001 119 0x100114515341181] (by decide +kernel)
private def s564 := R 7 [T 12 0x5f95555ca69432c238e1362bc61b5219e18650c95aa6d98c2b2a286cfa122123446193324ac08848c324a2c299ada15b4cc4e8998728e22562d85e93ae888187107116c4ebce24a585a516124addaee18e2bc5853f16140d8b 91 0x850802000240001 107 0x1103501dd701,T 8 0x598a193d3e423a27cc90e32a67ca922c2424bc96b4fc14930cf916272838d492b658535 116 0x4a0401081 115 0x1003401c51] (by decide +kernel)
private def s565 := R 7 [T 10 0x364cc8a6a82199352548b90b5365610dc9522e47caa21e721c2d4af95327417531c8522219ab0b1e4dc63cb3a9ab485458b2aa59d39 112 0x8000c004010083 109 0x8001000000042d0063101,T 9 0x3dc5a46399a2e620a3dd6b0cf16a38d4b306c28192458773dc828cd68c17d12431bd22f2cd87d5ec5d53f 121 0x408024020089 119 0x4208904340181] (by decide +kernel)
private def s566 := R 7 [T 13 0x1892f218e2bcdb0554952ca6385b9692ce554b98cb2ec609d225615eb39613c43c44d42ecbc8d92ca788e91b65c86d8dd1d266878986b18334db1e219a74ada1d23643648b18e2bd09 103 0x100000840802400001 107 0x1014111350195541,T 11 0x7b85d63cbe8a5584ad89baee26e585631850e90ba096be8a563c9aa9e06f0babe8bc94a4d56d 97 0x100060020280400001 109 0x11011d8161119] (by decide +kernel)
private def s567 := R 7 [T 11 0x5b8c705b98e5a8b91712be21c56cb7156609f230c2ac638c31e20ab29a5c4a5304e714b33c14220c5f98e18e33c6196a364e1 113 0x6002008241 109 0x40d0061101,T 13 0xeb1891ec23c5555d21a16938475ae21a6a49622ba182b88a68f518237c698e12c434c570d31ed7709aa9e3ece704385f62c3857717f3ac5b49aa9ea9941 95 0x100480080204000011 109 0x50454d0460401] (by decide +kernel)
private def s568 := R 7 [T 11 0x19d1fc2963fb0e40cad9710bd1d26249d5f42062eeb891e29e40ade312594be8478bf29ec58478ae97e53d6f2ac52c6d9e33a239c5c5770c517ec48598bf594c7 112 0x6004010a01 126 0x9029a2be833,T 8 0xd68b6977212a38c59771636b437db72f6a18bb90918614a6fa7a1650ba215b10cd192748315775d54f 112 0x10000000c004410201 109 0x8100c2000d0060101] (by decide +kernel)
private def s569 := R 7 [T 15 0x15f1d6598bb18656c7d92b2b418a2ec648f533cb795f0a5966bf89e9812d25e55b13d1ee9585894b0c34f4d71f69289e8e53162be9b85ed3d5bc34cf13044349589593e0fe27d7f05996365c9599e18b4f4adade0a36447b94b4fccb 115 0x40000040900802001 111 0x10435118421,T 12 0x548bd364bd8bf14f33c6f8ae9712044e8ab8ab99e10936c749052dc738df38c4e4b695d4345b417a3146f96f2fd710df534f1 121 0x5030020081 123 0x11474159] (by decide +kernel)
private def s570 := R 7 [T 11 0x11b19917746ccb8928e91562723a4a697246d8b35c2f6af90f27e2365f85e8cf19a3747991b35d731993ec46c3d8f316e3a45ec1927c8db1a2395a30db65c7daae08f494748f3068b2e62cb74fce3 123 0x800408408021 115 0x10400481503401891,T 12 0x2f6548bd97a9a86dc6315f17e4942783b04ebd80ed7b63cf90b5af663d0d0cb16b29a648474bf3352b14329a4e553 113 0x40102002008501 126 0x20228e823] (by decide +kernel)
private def s571 := R 7 [T 13 0x12b0db0d3654c09773ac1debb98135c4945f9792e656c5ad9f15d654745810649b63bd773d45248195d1deb18b49793020c1254408bd15227d492065747ca9e31e40c2fd2b1de5c4e1 121 0x200020520081 126 0x10204080282286823,T 10 0x1664ac334ef14117a2fcdb0cd2ba212958db2042123d4748dd1ce958478b78fe47c5f9b615e779561092f43245e90529a958505852f6574db14d3bc9d 121 0x10000000040020020481 120 0x40000000248a1a00c1] (by decide +kernel)
private def s572 := R 7 [T 11 0x2fa9cb161726649cb020b4ae256c6bb1660426ab396f5b475b362d21ee335811ea2963dd8b0b919675aa61992646a4a911b2e42aad693516f0cd1962e5b13464957d15b6553913d21e40c585395a577 61 0x21020080408080000000001 52 0x8102805a00d008000200000000001,T 9 0x3a49c94d0df23d5b17d28e36c19e56a9a26a6f8e94dc59c9f8628e920a18a2ed4d5ed4f0f1156434cb 105 0x10200200800401 97 0x10000550d4571010001] (by decide +kernel)
private def s573 := R 7 [T 13 0x1a32827790758441d5514b1765ed370cf09eb165f8a98a526a778aaa0eb68a996d14d282b093d09a88f17126ac597f17165cb0aa617b5a54703164d8bf2f4c71a22a664a9a52d370d597662cbd96b59d09 115 0x1800806001 109 0x4010003d0061119,T 9 0x58c9f94b5e44d4a5868b3227e50cab8bea964ed7915b27e54c56d43276c08929436256d 113 0x6402008801 100 0x110010140001a00c220201] (by decide +kernel)
private def s574 := R 7 [T 14 0x2e62a62e2b9ac20ab96d32a6896b2825d8ab07d16a14b49c3e4af3443444c8b71d2619412cc53431d711413e49b56c52ca694147c2e2688619ca3e5370c797b3947c84191f54d4f 112 0xc024010001 107 0x340585455,T 11 0x51c32a5e4b50e12bea083255129a4eca39be1c299ab60828f756ca39be2c657d412669e84ecd19be2964ed8714d5e46049da66aa831ce127649d25 121 0x8000000060020089 109 0x1000010042000d2160101] (by decide +kernel)
private def s575 := R 7 [T 13 0x6785d8c90cf77c6904f8cf7bc3484f5a9302e88a51111f2e4846c9f18f05867bbe4a8638a999e3f88d87c9d25858705c8b53768d961153444ab 77 0x40002502008010000000001 65 0x400d007545041040000001,T 8 0x5f4d399918b0fb5dca78c35ec2627486199a365871db0f562c6057707a80b06ec08a553d6f0f520a3ecbb87aada4c54b 99 0x1000c008020500001 111 0x1001451574119011] (by decide +kernel)
private def s576 := R 7 [T 9 0x2e6aa99614d5851f0c91d2314b581b85f15e538c697b47d6705e93f0a61b5f306393617c57b1616129c3b976a186190d22250c2e4af98532e12e68b165cd37 109 0x40000000060020180009 117 0x8021001011003d08621,T 12 0x748eb1a62e2534889490b5605d13c61a6d696230e80ced87ab3e0d35ed8b18114a75b1214b34c6c85349a91e604e11d2618d697520a52d65 99 0x1001000c008020400001 95 0x10001014515741191110101] (by decide +kernel)
private def s577 := R 7 [T 13 0x3d45e92b21a394334849d20bd19a21c3baee25cf30c68b54ac59867c4898d19716159d33384728849d2658bf0d33cc2c662ccb0a717eb39b65b84aca78578a332ce11ca3cccf 128 0x80420403 107 0x1113501d1101,T 10 0x2fa554b691113d0a50d72d42345299a3156d16d5d4aab12163625511892da58d61 112 0x20004604010081 97 0x206081400d0060040081] (by decide +kernel)
private def s578 := R 7 [T 11 0xaf1e2304db09f9e26e85b89714e6985e8af8aa94d5bcc597d2ac504f13642827899e0a734c3c4d919e0cb2a23245f8b13742dc5394734c20ab09b2578584d92954f 121 0x21420081 102 0x2206a0332a421,T 13 0x1490db50c1d220a3146e8e922d6b07d116ae874866c3047d122748c523418e748c5414528c92d413ea58bf0b53a533027464a664ad570e91eea1823cb59d23dd4730d6d 121 0x220020481 117 0x4010452d08601] (by decide +kernel)
private def s579 := R 7 [T 14 0x4f8ab14f69c3526fca8956c388687514323e0cc248756a4509515dc53ccb9872ee3b82949a9112e4558b321c21c21ca5222b382ad990df54c86a8e176274b7 101 0x6002018040801 97 0x1d0061151065,T 11 0xa792b2b629e43aea1664ac56c9592a1e42cc6b8ba2b64ac6b52c31c53d750b360c35d4b28c24e4ed711095f44fcaeaca504b111f3dc1922f5712fa5053d 115 0x840802061 113 0x2000420d006009] (by decide +kernel)
private def s580 := R 7 [T 13 0x31c29e4fc8f93632c779a617e2c49e9ae5e86985998e14a2f4bf38438427eaa96d2b68484d89e9ae2fc56a9e64853caf0af1767085054723e53ceb37453c53ceb276384c5 115 0x840882041 113 0x400d006089,T 10 0xcf8bf62cb9af65ac2d69f866b0e5ec99956125212bd8258ab61c99ab62ba27e5ed0917b29c68cada666d8a78bb84b6ac5b4bb94f1dc5b4bb94f4f54b 99 0x10000008408020400101 115 0x1113505915] (by decide +kernel)
private def s581 := R 7 [T 9 0x2c238cbd0b0a966c8b099a31452c5ed632ae17b27eb08bd8f955cb19696848114f2ae58c53c39d572c6d08a793f71493 119 0x20090080205 126 0x10000086012086c03,T 12 0x1ce10f39c7885593705d99278ae259cd10d19731432ec598a7a66be8334bb1664cd991e24dc4cc9b9727281ce55b162e4176649053c53f 128 0x20c00409 109 0x1d0161111] (by decide +kernel)
private def s582 := R 7 [T 10 0x17e17a738cf054c6b116bd8bcab659839d8b2f619aad9360a315a688519ae2f66785e9e23942f6518ad1326c8678d9304ab 119 0x194080201 97 0x1051001d0165111015,T 14 0xd70d717d5fc2a2a98608b718a58caa8dd23c5f49d0c52ac714469914355b2cc0b34347285bd7d54d5b1ae618b197b06196356caaa1a3949f85f55b54ccb 128 0x20c00401 109 0x1d4565111] (by decide +kernel)
private def s583 := R 7 [T 13 0xc51f21652f65e4b7aae534e931c17aa498229a578594a69823442dcbd058ae2474a08bd315090af2125b4c315529a14955ca6a3a2fa5956d0af5dccd 109 0x21420090001 107 0x11035019758b,T 10 0x1831752ca2cabc951055afa5bd69074afa594c196b2beb0a562861aeb08b4ad6818678c58cf0b55f4b7ad2544f9 121 0x400020620081 126 0x96692286833] (by decide +kernel)
private def s584 := R 7 [T 11 0xa792716329e6685b933156266658b335c49c5c82ed4f1632ce584ab96a2c6a08d135d1105056324e2aaa799a7c8a78a79b22666b85c8d93451d 94 0x300900402000001 103 0x3401844641,T 9 0x6186d8b394327d9f14308f146d7881b3e578b09670c31fc36c688d2951384629892bc624bd93ec7850c619a240d7f 107 0x100000000084480210001 115 0x8000004110b421891] (by decide +kernel)
private def s585 := R 7 [T 11 0x1632da888af94d0c2956b18a6b027c82ec5582a4ab32d610b3ac2a181962dd6162c59d635042cec49712da604b1aaa302a69c21f205bb125ad5529a708a6992748a68e119230cf5 107 0x580080200001 109 0x10001d0561555,T 11 0x8695311123abb9470cb3561c258d7b5fc58c579c60b09633846e8e33765d8cb1775ed4f17131e16e31d5f0a7b2e31c38d8754d5b 95 0x10080080204000001 107 0x41553415c1101] (by decide +kernel)
private def s586 := R 7 [T 13 0x161296cc9a3078aca14b2e6b7a9a29ab0af62ca534385614fc0d192e234bd594a08c9434534594b6b1218a2f4618cb17257c5b8c72e6b48a6ac2a986a47713634535 109 0x10060020884001 117 0x10000d04615,T 9 0x2fd6724a50c27418ab394323d7d09d17213533cb890523d610db1a27882c4cf1f22f50d09f15e2fcc7 107 0x10000084080200001 113 0x404040445d407545] (by decide +kernel)
private def s587 := R 7 [T 11 0x2bc6b9623e450c50cf90db17ea08828f61462e4b4962c587cada1621b251d411f2a785889a8dd1a604a66c9ab76228958aaa9e25653dd10a793249468b762d856caf1ae26c5854f15529ed2855539744dd8e21052645053927577 99 0x8409020002005 113 0x440d00664d,T 9 0xbd0638b5584995940ae1a56514727d110bc89f96f59d612869a827d790eb36231d610c7604b4a9a10321c52c7912a2fd41 92 0x8000420401008000801 97 0x442d026b048421] (by decide +kernel)
private def s588 := R 7 [T 11 0x2c213e8695228c5d8a39351924e94e0b4ade474cc9561552c6c5899ade4e89a89a93a26a5a48f0972ad610aaa46324a3935434af1891b9352624a92d229e3453905ccb8ad64d58b1555dc51d4f26429eb5923424c715509f5850f 101 0x6002018000a01 97 0x1d00615f1041,T 12 0xda1841743e9521926c831d4727ab89613022e2a894a15e2ec2bc38d0f2a47b91a172728c5 109 0x2000000062020080009 97 0x10002d08621004a1] (by decide +kernel)
private def s589 := R 7 [T 11 0x2ce4fc868869351e579031d795c4624be9712f42c2b889dace4fd410618ef614b8967444156b19532969a9522ce3669f95314b4d4b909d97a17a688dd5a44d4e9 103 0x1900802000401 100 0x1a00d229201,T 11 0x16e3149a84e8ad34e15aca84383f0a2af8ab3e425416e3ed6d2c69a9412ca4c852d6d1ae58d110a593a334274c538428e758e12c635cbd 97 0x821020080400081 115 0x88001003401803] (by decide +kernel)
private def s590 := R 7 [T 11 0x1471ee32c629923841ae56ce1070ad6c59562ca312648a89c28683855b29eb7856c9ea061661c24e8588e12ad2b1b61b22545aa1abe85fd2b2b653d53 115 0x40800902003 121 0x2000410d0461,T 12 0xf90dd17a394358790c725443a9612aba83b94710e33c4f834cb918a374c70bd2ae374aa83c4849725546e95772465467aea52ca736c3e433c7cb12504a48664b9584b1 117 0x214200801 81 0x8460d40654c04100021] (by decide +kernel)
private def s591 := R 7 [T 12 0x102c78930c51823747597b2c65b8758c739231e356304b714add85d8d72e6d699a1c646cb99ee2daa58639ad16118e748f7296bb8d096918a30c638cb1763ac4fcf70c5b0e42438cfb52d71 121 0x80024220081 126 0x80000082412086803,T 13 0xb918718721c59cb728e0b516eb395f23e222a3bb20f9244348b96b4630b51f64cc1f4ca8691721b82165c2a6678db196528889391962be33d1b34459555 94 0x800000108100402800001 97 0x8000004000442d0062048421] (by decide +kernel)
private def s592 := R 7 [T 11 0x27a2ee425410a09c242493a7e2ce282c1a9e29e5d4c88951912c43ec75ace1f63acbf10936c6542e2b395b4ec16b32a5989b56c7da4e1754d4caa9e17a57459ca9992345092b557 115 0x840882001 101 0x420d006189001,T 11 0x1250c312216e5ed1d09d16a70a6e23a3842d4a793a1b655b160d3314588a916a12a2d5370b52ac34ca79772757d0ab9632bc7b9031a6718384df1a63dd53 115 0x20000040c00802003 121 0x8450d4471] (by decide +kernel)
private def s593 := R 7 [T 10 0xafa7a15a38c1b2828b153c52ca7ac20d9474b88e15541c2648991613653d0bb0b719e4ece314b554192718d94f43165fd4b27a1b2a0ac259812aba84aa962c54306b9923653d058afa51c52c608c91b2b287d8e360d4f31d5d 121 0x25020081 115 0x2109003401a11,T 11 0x7d94319614126c7a94f40cae8ef17b4ac37c1b733e3fad22d451a06206bd8538bd9b6574a49d6cc8bd9630db3ad8b 85 0x40020420081000000001 120 0x240a48a3a48c1] (by decide +kernel)
private def s594 := R 7 [T 11 0x34c34ccb9a729c40d8716f2dc5bcb28afb6e61c54cb78cd9656dcd385fb0e36e61c365a76b44d0a6a3a296b2953066a3a66cb29530dc474b29531359713513508454c0b06ec0876c45b0e40cbd94b294c7 119 0x10000c0080205 111 0x10001011451574119011,T 9 0x5e4b51be2ae6885a8cb1ea3c5431874f416d2d468b4661c2f468af2a885b58117d5a4595512f2a786e8f91a231d41 100 0x8000000c804010002001 109 0x42000d0061101] (by decide +kernel)
private def s595 := R 7 [T 8 0x16d17b53cb18a7963302eb8c09630ee0d5ab1870d94cc3654f0e91b25a8df54c2a42a44cb323a46cafe1862244c8a7952364a3 112 0x1000004c004010201 109 0x40d0060101,T 14 0x66cbb9059b32b6304648bf1ad31a6d42fc7d8eb60cadb8e2d2cb856d61316bbaf618b6dc73cbdaee81829cadb7e2f65fcb599e15b5edc732ecf8cb95b0e316565db30f119256d9b0fb60cbbb0e19b65c70ccd8fb5ad57 99 0x18000c008020400001 111 0x411451574119111] (by decide +kernel)
private def s596 := R 7 [T 9 0xab18e18e584850810db12a5c81dd6728e29c4b9560b96042ed6d32a639322ce62c5dc2d56717b2ceabafa1c230cb90c31c2b083745c9c236c7c8c331c8f 117 0x8214200801 81 0x440d40654c04100021,T 11 0x2347c91d2bc878eb32c2ac5b9b22b652c348829f214a4155323a638a988d23a67849cb1aa60d21157710d1722cc8d0d9474c5 112 0x4204010081 83 0x81020508340180100204081] (by decide +kernel)
private def s597 := R 7 [T 12 0xb32bc66a1a29e3345a9f2055ade578aea96959c214f434a492b3742b6578c136c17325653ce1141374658cd4348d86d97329e559d61b63164e84e85e94d27240ade14f3e45e8db46cd3 121 0x21020081 99 0x1011135019110111,T 11 0x17a474585411f223a2ea34cb19315047c8de2c252c98b1e0628d30f2b0a8250c98afa1f218e5e8e151c5c428509033906618df1612d4a5 102 0x800012010040a0001 116 0x9004821a00c01] (by decide +kernel)
private def s598 := R 7 [T 10 0x26a19aa6866a0b30e5f49a866a9a5e90598726a16b17e55d692921352e44eb02a69921861693255f2a22ce574a996e8885684f9d2444644bb95d2dd05 74 0x200010810040080002000001 85 0x40444d4175440440001,T 8 0x37c738659de16b53c50cdf1ce0a33145e9decc81923054337c738698df3bd7d02f87714ea18cb17328652cef0c12be1ce418ef0b529c334cb53cc7 85 0x40020020081000000001 126 0x20008028aaae823] (by decide +kernel)
private def s599 := R 7 [T 9 0xb297a414344f90af96e36c28e6588d94728c50caf96e5e9050db11b2864e4f90cb16e2ce5189ca4a5e90565429a5e88d9432727c905604eb 102 0x1081004020001 97 0x421004000442d0062048001,T 10 0x6b3ae6242daa895f0b500e5347aabac5867cba9023124e829c5d4b297ed585b1cd530cd4342c4a69e22fe32e5fc5f14e2fcc7 111 0x1000c008020441 115 0x110145157411901] (by decide +kernel)
private def s600 := R 7 [T 12 0x38623c57d975049c93d2965545045549b08d152bd85049b11a29654abe3bc504c558c1822825497a2725cc9293d2c416551ca5ae656c9e9928485c4b11f215b16a31463a8e52cc95b44f581 107 0x180088204001 109 0x14052000d0060109,T 11 0xbd98b0d717ead84345c8a9bce67cb52d21e2c68608f921a6c9961ce35cb310d0c2254b28309cd12a594d914f39408f9723157b33c5e9e2304ab 119 0x184080201 81 0x1051041d01651110040001] (by decide +kernel)
private def s601 := R 7 [T 10 0x264628d10bcace57cd906d8e318a2f2688b19b2b38628d11b2ada822aa1b230268ace56d471650639b235c678db59c2d45e4d15553f 119 0x848a0201 97 0x4100440d00630c8001,T 10 0x4f0f228c7483584f1d218c418a379c0b92a659d4f5ec9f888a4e3d89389f9ae26e6c86c9be17a68b321a213c53cc59463a565 85 0x10060020080408000001 97 0x1011011d4765111051] (by decide +kernel)
private def s602 := R 7 [T 12 0xab1329c8628cf18e88859c828db27e628cf19a11e639d221e29a7596e18e7989e89e9513a4888f315f0ab54c59d5150c50c4d56753595 83 0x84080201020000001 90 0x102040a106803002004081,T 10 0x14f1661663d831c57a6e2d24e51f13953c8f0a78da17329c4cd1f21e4e82cc5d10e638b526414e2d447a9e14e52c2bd8b2769b94610d2bc66843897274cb 97 0x6002018000a001 109 0x1d00615f1] (by decide +kernel)
private def s603 := R 7 [T 12 0x304a88b4b2a6b4b2ab6554ab85f49d18b2acb78aba1aa185b4b19773346ba922aa998b587b9334343343346c9562668688f5f43846ca3605b9927b98362d4f 121 0x20420081 126 0x92692296833,T 10 0x5d8c509c98b2742056f0b597553cab03bb565fd613dc2de4e8ab21a584db0ab1610ab2c2eb8ee0eee0886b2a5f82ac86aa2584e9 112 0x44084010201 126 0x90282286823] (by decide +kernel)
private def s604 := R 7 [T 12 0x42409f2a655a2213e24cf91921f2324b915126a26a4a8cd1352d4c32127484d83f89b57c69c1c56b0c3494b0aa24d4629d60c93a4dd 99 0x100008408060000001 103 0x101113501911211,T 13 0xb6a22c88cd94d2ea1d24145fabe37650cba97f5b4474618eb574b7af22da534ab830c5d8c517e52c7338a29c60aeaa48ba871a0a28c54cbf60417ec19910811b22b44a8b53a561 99 0x1000c8008020400001 107 0x114115341181011] (by decide +kernel)
private def s605 := R 7 [T 13 0xc24d8c51ba2cccd0dd18a2d4e916236c1334349599a157234bf8772d25885ccb0a82494999b6578654929412666d8ba8db2c41d6628c91a62ec5a9d25384fccd25c16a23d6f1411b353d0d14129eb0829cbb2acbf 112 0x4284010201 107 0x110350191101,T 9 0xcd94d0a79921c67888e93129eec8c61de3149a87a94f70c52498bde3c8409352e229aa48f9294312a394d18929a9a94929ecb84d85683533a5b86e98a4d56b 111 0x800100000c008020401 115 0x20000000001c5157411901] (by decide +kernel)
private def s606 := R 7 [T 8 0x2e25bc5dc7aaea2a61755dd4b59c2dec58cc989372bbaa227e54cb385a91b2debbac21515bcb383147aaa65bd750a95854f0dc952152225890b51ae7c8be96136563 112 0x1004604010081 97 0x2008400d0061040001,T 13 0x698ef1ce29e2be5fcbd87cb3e61cd716617a3e4669511ad6b1812aa29eb58a7af60c35acaaae660ceb0b1131264cb05388f50c6b8cb36c4c54b 99 0x800000000000010008008020400001 85 0x400002040010051555d0460000000001] (by decide +kernel)
private def s607 := R 7 [T 8 0x13e1d26787b9be2de27c678df4945bc7b89f1751ee6f88e99eaa8af82f4cf52c37c67a7eb08748678a90e931c5ea62296aa833d4b584a7 121 0x1000024020081 101 0x4902514d006041001,T 10 0xc3ae218f31660d612aa1a230d5b49c2a6689870c19a2938cd1ae2be61cc35b428c384ab15b30d770a51773846b83f8a719e4d85dd5b0fe658538cf28c1caad8cf30d4f 99 0x40018408020100001 109 0x11001d0165111] (by decide +kernel)
private def s608 := R 7 [T 10 0xbe860cb595f5bc5acafac23c5330beaba2ca55419e74abac48574ab0c117630c6693a3c58117d0a936d511b73aa63c40c77b322d61dcd58cf5ec60d5d58543 121 0x20620081 126 0xb6692286833,T 13 0x2965049a8b72cc698748dd28c658196258af136ad865a960d378ce78cb59d6f0e90e617c4acaf16f26d4714743c3bc95859c8eb0e1fccb17e9f85442c48732d1f 99 0x4000000000008408020012001 97 0x400004000440d2860910001] (by decide +kernel)
private def s609 := R 7 [T 9 0x1be1d2a9874a9e1d2abac22ae52d710c51cec086c46fac253cadaa2316584b29632b62fa17eb08e31872f663a9e2b69f85e8f954579 121 0x260220081 107 0x10342180425,T 14 0x50c9e9552c21725848f94327a11e445b516129acf8aa31647cb38831921532a25947a91127217483192148556242664e8af09d1e42748710f2aa4cc5d25c664b7850d9f38e58d5316d43547 91 0x1800806000000401 97 0x1d00615f7041] (by decide +kernel)
private def s610 := R 7 [T 11 0xcf2722ac65855ab6bd88e94f17361cc99761612aaa18619611ce5ed4f28e938585272ee2825f54f0ab13a5850952c2c27091d1ae99835cc71b23351b 94 0x400000000000030010040a000001 109 0x10042000d2168101,T 10 0x14a1796cc4a94b3e4a085c48da665044e4d114e5e92e0a92f4a685ea820a268cc49553e48315f1e633c9b9251652942c2554ada6665492a9a3e40bb695615048d 102 0x8000003001004020081 112 0x40000020005a10c421] (by decide +kernel)
private def s611 := R 7 [T 10 0x2ea644a30f94f423cb118114a5f8594c91692c4674569751827c8b4a2266830c608bf0c52c571031d5d15d2a6b6b122a6b885c4f48e631286ad2648648c11b29a8608d959509 111 0x1000c008020401 112 0x880a38aba08cc29,T 10 0x18b2c61f238482a9e24a9d8cba9a23a414a6ac20fa9a12345a49eb5a708b493d2c25e8c5963535890669955a453d752c29c8b0892ad25b551 64 0x800000020000c004010200000000000001 82 0x1000000201000680300808040001] (by decide +kernel)
private def s612 := R 7 [T 12 0xb193b15f2da2be5b4d739c3da2756d0828bb1b2b69362da604d71722ce2e48281525a8a7266c48929335c56d2c6266c099a6482d4b5b122da535790b75c51d 113 0x406002048001 109 0x2040d4061501,T 10 0xb91e212a15e2663181f93b0ecbd1cab3859cbd1cabd83d8731261ac32ec996b2f64d8be8dd1725854327c818a19952f25748484d9674ccdb 91 0x1000000840802004010001 115 0x1113501911] (by decide +kernel)
private def s613 := R 7 [T 12 0x15b38484a66534554ada761be4ecb68e10639be84a8619647c868cd37271482818a38b62494ba8e95f457c938c5a86b28cba9a14d29c31d433854f 100 0x10020000c004010200001 109 0x8002000d0060101,T 12 0x13d1962a21749c8c12224d88795a11a5c88688db32184578559be2a24fc9cb2a538ad93d27e1ee46cab11b23487ad60ad50ca5af22860c61455f03f0a2b88e110f2acd1 102 0x100000003001004400081 97 0x10002d0862100409] (by decide +kernel)
private def s614 := R 7 [T 11 0x1f2759095c4385892a20bd424584e14fc5947ca9614b316654eb17732a70a8205aaba56ca5ace2e2a38adade0bda12b89412f2aba762ca192a09812d25454f 115 0x8c0882001 101 0x400d006189001,T 10 0x1a22cea08c31252223a47982ac371532ae7587995e30c2f63c5843a479b1e2c2d288a2b6664da98b18f5bca987495617ab08e21e63a4c9 95 0x100000000084080210020001 107 0x8000004110b42189101] (by decide +kernel)
private def s615 := R 7 [T 12 0xb719e27e554bf18e548434850da1f446c8d2e420c4b83e8b314e26cab20a36c6b86049f955264cb2742e43e45c98e2fc4f45c9ae364b508d0a184d11ee18308914fcaa93208d4fcaa9ad364c5 112 0x1000004000004204010081 97 0x8004081400d0060040081,T 11 0xf328628640c40d9529c2ae31cf30c716e25d0313d46c87a82103264458a75ac12e7b91f0911468185a4dd1922fc4ba361c6879a221e3cd250ab12e2fcdf 87 0x18008020002400001 97 0x8421000010002d0862100401] (by decide +kernel)
private def s616 := R 7 [T 15 0x2aa4f4af8dd26a19c63c9f96f2be298ab866236e985d8dd5ccdb08d95d2ca2ece99b63a46e96e2be758dd98b34c2dc9a85591b384316558bc9651a28d8b93944d4729d2374bf 123 0x100000408408021 107 0x400401503401c9141,T 11 0xba8614c48a3afa5a56716956c4fc65d672deb0b1612523e332b3b0a2ce5457d2ea5a45d4b3ac2bb8adb2a1892ea5a5672b658563 112 0x1104204010081 97 0x400d0060040001] (by decide +kernel)
private def s617 := R 7 [T 13 0x54c27a3e8bc9221a45cace266af8a19332be54dc30b96b4631332be54c26640ca98fa1a45c86e0fa2e42165c794744408b91e2568a3951494868a8a7a528a694714d54c46d5f06595161c28cab50cd1 94 0x1000000000000108100402800001 97 0x8001004000442d0062048421,T 10 0x1392f410e578bb14e688a589b97626c10e5d94b136d7826dcb016f384d8f66382ce50ca794a4d4b533c39c678688b531cc9 66 0x300100c000c00000000001 71 0x10751185604040100001] (by decide +kernel)
private def s618 := R 7 [T 14 0x3464597b2fc32c68cbf56c5ec6d83c4b29321b6568a34942b451a9a26a36cdf05aa6a74a6e21a29a52ca08bb1922d47a9933a629a196c99d31ddcb06f93657c55c6309e1dda31df20b3be559875ed4f 97 0x1020020080040001 113 0x10000550d457101,T 10 0xcf0a954c2de5fd5b0af1d6b3a8216737471a9228e4fc4acb089b36c26cda96f0cfa9259d532c26e85f9d619e78829c618fb36c6d4b79532c26e8f12b557 123 0x8488021 115 0x80411076018d3] (by decide +kernel)
private def s619 := R 7 [T 11 0xa19a6394b92d2222584d90a52a4292a6865ac244492b060fb236578eb15615646c759b23942d4609a632d670789722948e8282a69432e48e9a632d75 81 0x4000210200804000002001 95 0x4081103409ac120185,T 9 0x19f2fc668db54c2aa7c8b9aa6415390e313156d4115311d1c29595d5342dc6385fb0627234c609ad306668b1a0a36d49 121 0x40000020120081 119 0x11114515341191] (by decide +kernel)
private def s620 := R 7 [T 10 0x614d4aea594332b59732de3063dd652fa195664325c10f9615755045945d4b2a12505911a93223323e464a96352828b59ee0c296a2b41a4c531c788e33a551 121 0x400224020081 126 0x44104004002086803,T 13 0x16a4a816c388876ec365d113a19a649520cb16a4145d97d0ab5ad85197352a186496b5cc2dcb5ac25983886c9662746497a1b2384f9 121 0x1008024420081 119 0x1200904340181] (by decide +kernel)
private def s621 := R 7 [T 10 0x14b0db2beab85e54b20a3a54f1571032aebf94f2beb685d87d10e1a46b8a58bb47452c5d95726652828cc68b552c4e5570dd4ccaf59c2e29f8b8aae4cd5b 113 0x122002048005 121 0x410d0061,T 11 0x5a8d904c21b56074bce634b52d2365630cf0e519a3645ab5637e33dc30d919ab18b605b086e18a794158c7f1790c126a59d4f2825188b 101 0x6502008040001 97 0x1051001d0165111005] (by decide +kernel)
private def s622 := R 7 [T 9 0xc78718d367c29a6bdc333e5f85f8c5b1e1e2cfaee31e67c5fa8e0b563c63c5f85a8e969c2fca08b51d2e19c60e315e2fdaf07491e38d8f5f42bccf98f3c557 123 0x4000408408021 115 0x101000401103501891,T 11 0xbd16a36c2785f17e0f62ae1ed6b27628655cdb1fc1acb589b1672ae6d8e62d662c9d8db2bc2ac2ad6b2766986d8e927a414bb 91 0x100840802000410001 115 0x1000001113501911] (by decide +kernel)
private def s623 := R 7 [T 9 0x5b9bb2ac7d86b8d31c68d8a09961563ec718a09ae23a69aea1ae1566c8e311b34c132698304e89a92945c9b2ba8998c116a3ec444d960c95 94 0x2000108100402000001 81 0x1020440d026b0480614001,T 10 0x3784b102be9a131e48c2fc2a231b2a11d266ca90e282c18a0ae217ea69262da266b88a09832e2318aa953141654c197121c1331bc4ccb891d2249b166af87b8c79062345fa9a5b82d5512aa504a5 102 0x3009004420001 94 0x6803088c8201] (by decide +kernel)
private def s624 := R 7 [T 12 0x4dca799a35c5349b8cc96953cd90ab0cb534172528c5264d10d11ca1826c8b08d115f58cb90304d91a23954f2825452705a9031a2a795147432a5954f2aa54458d4135c3645c91d0b19565c4d72dd11 119 0x180480201 94 0x6803488c8201,T 10 0x30c4446288f9867287c8c517a69825647cf92e457c8f98a23e5e9b61412f4dd09c9252366d84e8b92365e85c4b594b2aa628d330c2f6a1a22688478bf25647cc9 123 0x10000000008408021 102 0x100000082216843122421] (by decide +kernel)
private def s625 := R 7 [T 10 0x34c3a4db19629a1ec34d5b0a352cbd8cb38455c28d4d1d28e86598b2f67a8ad95d1d20bc982598cb55c5c45ed792d2a686595b4e53b 115 0x110000000840802001 64 0x1028000801a40c102000800004001,T 11 0x314554a694716b1161825593b50c29c59ace23e59cbf2dc3145a4b296323a2d46099a1a22be624a899a558b396e29e334264c530d11 111 0x18008060001 100 0x3a00d2bf609] (by decide +kernel)
private def s626 := R 7 [T 9 0x14ab293d0b993b286b2858d335549eb121435943a47c965312aa8d09894f5811632ae56c9d8998ab9034ed5516d2b65cd4b1a94f571 112 0xc004410201 109 0x88100c2000d0060101,T 21 0xc1176544304364a559415a364990ea18a52a820b38cf2ea5acb78c3176594868c72126989eaf613f36c724ccace4f56d18ab88a5af20a09652daf584ac12a5b1213d3ac6b94f544c904fd7142416754d09624b1 115 0x8c0802021 113 0x2000400d006009] (by decide +kernel)
private def s627 := R 7 [T 15 0xa49110749351929598f18ef1844599192e887ab5a66c4348d12b18e6185e50d18ea082ceb19ab25c2dd9f1356dc59cc754c3841ea628e116ed285b91157c18a554709a239486a8616e505511610c757c19a2ecc750c31d5177c69 103 0x10000840802000001 63 0x100000000101113505d514100000400801,T 11 0xab12e5e85598a4d8cb0cb166578599be09b27a3d4c90a9334434b098215e2a4bd13f314d705853f35c4798e0c75cc4d49717b51cbf 109 0x10000060020881001 117 0x110000d04605] (by decide +kernel)
private def s628 := R 7 [T 9 0x4d44d46b8aa96632d7f1351ca0ad5c50d0b313663ab61794d47290d53c0e168cc70e143431c31d8f21a2dab89ca2aa1cab68424d896b5b57116b5845b55154d1f 97 0x100060020080000001 109 0x11011d0165511,T 13 0x30c919221fc504b58c30b08b96244dd512865385592312e5b8b999e0921b43f9beb482dd431c659d8d1372ce2ce5b8cf5ec14759ccb26e38d0f 109 0x100000060020180009 117 0x20000010002d08621] (by decide +kernel)
private def s629 := R 7 [T 9 0xca98d0cd5f42d682cab16b77cc3b0a1af34662dc107c8ef62cd19af73464c64c4ac16316664c9b9277cc3b6a20b2acef98761575 121 0x1408024020081 126 0x4004012086803,T 9 0x2825342f431cc919e32e5baaa2c63d470a6e4f424c23aa895f2f40c7614ccabe2d2a899218e678578c5874ad6638cf3854f 113 0x6012018001 109 0x4000000040d6461521] (by decide +kernel)
private def s630 := R 7 [T 12 0x55ca8ad620a494b0abea082e6b590557d3d1651863045e8cb19e55c928bd9851ea5cd550659735a4afa7aa3833c8295f262585410b0a22505791c70d71ce1e235c618c11625986c996bf8cf98f5cd6b1473ed4b 121 0x24020081 119 0x842109443401a1,T 9 0xb294102ad5f53c939f215f18aa78cd13d1792d2a7a4e648a98b8899850ada49cbbad2a3821474ad25854f1472ee58c5854f504e1 111 0x18048820001 107 0x340185445] (by decide +kernel)
private def s631 := R 7 [T 9 0x12b12b6fc23d8f0f92565f8df18f1be2fd4705a91d3e435ca1a064d435cdb57c35c68c1aeb4af67c8bc96b40c342b496b4ac9aa9e0cb36c37c5fa564d557 121 0x1020020085 113 0x2040010000451d246081,T 10 0xa6861813bce25cadb0e638bd9a614d31c4ba0612e29c5b4988f531d4b0cd14b0c727a2dd534244d4a99c206698ea18828e9306a4a3a3d56f 119 0xc0080205 111 0x10001111451574119011] (by decide +kernel)
private def s632 := R 7 [T 14 0x1e6112b2817e3cc9d0d6184b71261e6468a51871a6272ca94e0a561c295a3139654b5060a8610e57d39344f90c4a863cc2dcad8bf18234c304d158505 102 0x100000001081004020001 97 0x4000442d0062048001,T 8 0x2b65f8709622c2534ba898a0a262589a61622fc4d4953ac2bcba9051621622fcdf0953ad93 115 0x10000c00802041 123 0x1040001041451574159] (by decide +kernel)
private def s633 := R 7 [T 9 0x16d29e2963ac6f4d38b529e40aa60a3206b7867cd3296a991e1d219a3a4eb4342ae5ed091054c429ceb0eb53cf1 121 0x40030020081 95 0x14515741191110011,T 12 0x830ef90624d731664cc24c18c49ae62cc99b0a63c4cda305fab61862cd3723e24eb9ae22e60b25b47aa3e1f23345f8c131e13620cc399b2e6af85c8c316e3d56d0b0b563d4e109b17632cc553d5313314f2ee49cab13332c4ccb99262cd67 99 0x18048020001001 107 0x3485854c5] (by decide +kernel)
private def s634 := R 7 [T 9 0x5fc37c38cad0992dc38cc155c37c0a93e48e9c660ad608d1367ca4a153414b291d04db12604b49f2748c49952ca14b2ae53cb15f539 115 0x80000040800802401 121 0x8002450d4461,T 13 0x56ca590318a2fcad14616e172568a32042b435ca329423e728d30b9344995345a4b086b91f24ab88a48a4b166049d88f9b63ac688d7534b10a19461a64c88f8e32dd41 97 0x21020086000001 100 0x885a00c089009] (by decide +kernel)
private def s635 := R 7 [T 11 0x2c2cb86eb1226c414c516550c1a27c9055b416214a2c5652825349a9b62ca504a693533c2864d4db19e374bd42458419e2d4869724253505a93d2f45e4cf2223e5430bd19e414c51055b54f 99 0x1008408024000001 107 0x111350191101,T 9 0x282ad8d49c726262cb6a961d6262604e10b520629d6d54c474b692b2962daa9ade10535c26c434d756ca98a994d4ad77 121 0x20120081 119 0x111114515341181] (by decide +kernel)
private def s636 := R 7 [T 12 0x16e31c7397b1ec3346084b0d616d5b0c722c384b694f52c1b23844344fc4b88b146c588291f5ecad99a5b856cb4b1647452d4f2da638708bd35c9b 119 0x580080201 89 0x10001d056111101111,T 13 0x14f14f3762d8a78a78b60bda50cd17a17a4d46cba2694dd8e232453c388bab4a2d6b18c914f5356f1750db4945451115b28e9c94362c1b66445b15d1c45d56314f5357d1411675acba9434342d2574b69052a256c6b9b611a2946695234561 85 0x21024080008010001 78 0x2206803326800204001] (by decide +kernel)
private def s637 := R 7 [T 12 0x5b9350df0b71cd5305297e2f45484b96e8687b4e989b2945e8439422a421c584ab96d2b64f4a9a9e26cb731c42408e644a196e638df2742c2728a689d1ea6389a94737cb9 101 0x16002008040801 89 0x10001d056111100111,T 12 0xc6a8842989172708429893144acd30b696562c16a37466b4e46c65acecf8315b311b1fc5046494b212314799575c44ab5e05a9692ca3245c94d1a68dace5cd8f084b16172434339a70b51725949c8d346d671575cd5f 95 0x84080200400011 103 0x10101113501911011] (by decide +kernel)
private def s638 := R 7 [T 12 0x588a93c4609723a46c8a88a19511d59508d8bf1ba648e90cd2a46c9c2032579302ad854ac2bd8b0aa640d4d15528654420e3e8c50e72b4a91b25e86291f26a5a43bc3bd5b26e47c1f4bcaaa41ca910736571 97 0x60220080001001 104 0x20001a10c02081,T 12 0x3ac708f516f58c3165f49d18b111182be9a72e433ca48fb1824d56111119630450d772c6a98e30608a628e35c7b0eb2dc33c6b94632dc30e51463ac7a8afac6ec828ce16b479 97 0x821020080400001 71 0x2000008800100340180300200000001] (by decide +kernel)
private def s639 := R 7 [T 9 0x8685a8e521a6899e19e6384f8e121e3b85b8c70e5111344cf23c0e923c4fb1e14327d7f0709d22225babe1d28786294316e44431ce933ca7 117 0x4000000250200801 95 0x10001003401d5141041,T 11 0x8f845a8624a1692823645ba9e888668b298926ac089eb2a1a2b687c9352cea7a86cc8a78a6ace2ce1a2328b394720cc8a86be8a794727211116ea7a4a3465ec29d8f50d8b 85 0x21024080100000001 112 0x1020000881a40cc9b] (by decide +kernel)
private def s640 := R 7 [T 9 0x15e2a44c8b13742bc29ca923429e48889153234444a89426689a98a17729e6390f05d096b58cca2221aa386a4459522dac290d2dc9d 101 0x6002018008801 97 0x1d0061551009,T 10 0xc58444cd5b47a8e10c4992444be8e14c45fc2f86690520c36c8f14e0c14ac818db26d4318b0a9a5662cab12b39c2c46690557c69a9e16d334989f618e40cd7 111 0x10048008020401 95 0x14115341181000001] (by decide +kernel)
private def s641 := R 7 [T 11 0x608cf52cb58bb0609352a2388609522344d94a16e3a4374910a78cf29a2a4d108515a648549825285b4d10a316a649369d8324b4aaa5842d2a893553d1d 113 0x6002018005 109 0x41d4461509,T 8 0x68831cb50b395624cc11a27c831d5f1610c753cb3aa218ea19352f4624a1863ace584b7 113 0x6022018001 100 0x83a88c2a9209] (by decide +kernel)
private def s642 := R 7 [T 10 0xbf7342344b8bf6cc2ac23c8d17e71852aca52c12e2fcbd14a266469b20618041065289d73425db32ca6f86ccb294b25c23c658df234cd 109 0x100000060020080409 117 0x20000010013d09631,T 9 0x4cd612fa2c25f452cab95f62c58478b023163c4beb2a758b58558d916b31d8b05498a3a466ac28e8408c916218ec58558c75f4f5 121 0x200030020481 126 0x2492286803] (by decide +kernel)
private def s643 := R 7 [T 8 0xc8ae233e6cd6919f30e5bca88ce86cb12445695b4162535713222ba64d890c75458b16f1563165bc9d19f54c6246196531d81 111 0x1000c008020403 115 0x110147157411985,T 9 0x1b2ae9430748d91ceb496d2c2a785b57930e57436464a7a074a365f4c5ad21b2b0a9eaf8648eb1ce364624b0a9650d65 121 0x34020081 119 0x4314904b601a1] (by decide +kernel)
private def s644 := R 7 [T 10 0x7b9051cf1056d465aea0ad2227b9050fe9c12f4548f930abac160f933418ada96d41473c65aeafa838ccd0ad3dc828c598f5d5c9 85 0x801400024020081000000001 126 0x200004004412086803,T 12 0xb10629ca17e2dc688bb3c54117a67810a3a54f05fb2a595472aeb49711576245c45dd692caa085dcb1a8253ca5ac2708528c5127152314f70c537c748748b896531c6c8df384c9 107 0x180488200001 109 0x4000000000d0061511] (by decide +kernel)
private def s645 := R 7 [T 13 0x2123a463cb392b0e394740c9596782c42474b7a2064acb3be2358959674ec33c658d118a4f8658f31823a5a30678c54946094d0c53a4d3 115 0x8000010000840802001 78 0x204080002006903040800200001,T 12 0xb55dc849812da1b22e42e25ac829f23746d98ecc8a68b50db2e436c5e98e0c5444a6956c582e4639b216d3346390910517a609b6b090d0c10cb36cf1 107 0x10084080200001 113 0x400000444d416545] (by decide +kernel)
private def s646 := R 7 [T 15 0xa3a4a21e688c31731de1513dc7396f21e4fcd10f949431cc356c56d6b1070594b92f23257b1693e49a9ee3bd431253cc2d6a894729a8d89e8c4864ae2aa9470b0af63e49a97153533 107 0x2000000000180080200005 112 0x42000020005a10c421,T 10 0x3dc31c7b83c8a527eca94e09716e8185fa1e68887881ca511e4fcc750443c43cd911f31d2508faa63cc2aab989bade57d0311f1e63dd4337c47d6b 77 0x6002008000900000001 87 0x2108400004000b4218840100401] (by decide +kernel)
private def s647 := R 7 [T 13 0xbd29e3356b1633020db4cc6f96b16b58cc099a2c65ad4f17729e604e11eaa68528b587497517eb18999571ee37ccda9e604d71c29a836cbd8bdad65cccd17b3845acbda9e0d32eacf94f3d541 121 0x80004020420081 125 0x10010550d057,T 10 0x189384b89650d9a122d6bb85bac632ea7a821335dc6b866a123d47094f5341aebb9630d753d110b69633026b8a796338535 121 0x80004020020181 125 0x10550d047] (by decide +kernel)
private def s648 := R 7 [T 12 0x3ca31c37d5b16311b24a56cb1b2a2cebe8c595b0b18df62cad99b2ed5311b63d4f1632b69e831c67aa659d430d10a52d53b 113 0x80000006402008801 100 0x100001a00c220201,T 10 0x5498f2e2b09992a62c236261c92b165dce10708e91cac78b0af62c2cca9e17d5ec395992e254d6d18f2e254d63 97 0x100060028080400001 109 0x11011d0161111] (by decide +kernel)
private def s649 := R 7 [T 11 0xa18bbaa651caf870ab658c2f47085ebba6e44449a8bd6548285babe1b85087a8fb2e43347a98210831c8795b5dc56d6f10557c4f54723c38457d052224d479 97 0x800000000821020080400001 104 0x44000801a00c01801,T 8 0x832e46c86fa725b8b98b195616e18e6f96628214a2dcd128c174a38b730ce11410a30bb2b661a9e4dcb0a220c32d65055b16953d23 107 0x100000000000180480200081 109 0x84000000000d2061511] (by decide +kernel)
private def s650 := R 7 [T 12 0x21a1ec54c6f8af95320e2f4a692531c37dab3165582becc98f21ac38a9a4e58c2fecc8b1a6a30ea98b096363dab11d1992a663d1109ab0e58ce162cbb1630b62c69b86395657d5b 97 0x10060020080400001 101 0x1000001011011d016111101,T 8 0x1c427c852f467a362861723d5612dc59c334d102c54f2acf91ca162414c74442dc33c3e47d0c2a785d94e2d4e9 107 0x94080200401 95 0x1003401d5140041] (by decide +kernel)
private def s651 := R 7 [T 11 0x1952d22e4889530c11332923783e9331fc3c47291e2bd67153222222b39832542e4568951ca2d4e916f30e4cc8da7a1872ae9595d26a16aa48c389559d05 91 0x10000840802000000101 103 0x101113505d55011,T 10 0x19e8e94106189f2045f47191b2345c4a51814148e99a2964f4a38a594729e2656508d132a091d364474e9 119 0x2000000000000180080205 94 0x8021000690b40848001] (by decide +kernel)
private def s652 := R 7 [T 10 0x5389b0d71ba37c8340c5ecf92562ea4f47494b3bc31c296a896d1c28195d16d3e411a2b4e92962fcba9deb285ccd70bd16a584a59060e131c6fa56155544b697b3e56b 121 0x400020120081 126 0x229268a2b6833,T 9 0x4d4889053047285293520a688a49390f722411a27d112e4bd05aa0a444e90639823a450cb9125344f9 107 0x2000000000084080201001 97 0x20004000442d0062048021] (by decide +kernel)
private def s653 := R 7 [T 13 0x1b22fc2749f0bf0eb15e33d870af17ebb90e27e2924fda708f0af2ac4eb8e6dc2666d8999ba34c6caee1a6b689fac613f34c6e8d953cb70d91a63ac9717d21aa384ac3a48113ab096f0db43557 102 0x10a1004080001 107 0x110350199121,T 11 0x37ca9951282b08d588d182ad9ce0658bb5fc5c58b584b98b0a86c38a195b51c3165ed610e356d570a190762454c2ed5758456ca5a721d24e4a5af26056d 121 0x260020081 107 0x1000010b42180425] (by decide +kernel)
private def s654 := R 7 [T 9 0x39474818e558cb35c7a8e932429e72a220f12c26585b4d11ba5585d8b3088ada559ae1de4d4c30bb1961614d4729672ad4f0c93d4e7 128 0x2c00409 109 0x10001d0161111,T 9 0x179424b691d56c5954305e543594af8b691d1ea49d550b8a123d451d6d56d9910714b50c63c649b356d6f16d16d2f26049caaa55db5 99 0x1018008020400001 109 0x810002000d2060911] (by decide +kernel)
private def s655 := R 7 [T 10 0x1b635c2a69a836cd717e9f8c59635043ac6ba9eb08574b3859d772c6b09554fc574a89570d756caaa7651c39430d030ab15f31cd753d11 112 0x4204810001 101 0x2108460d00664d001,T 11 0xd3947504468cc9552d24e57706ba82234619462ee51c0ee4c8c32bc6b8b72c416912b6ecc1967584a69524e4cd20a14716e25c6b9523340f66893316150423cc32bcdb 78 0x1081204000400800001 99 0x11034019934001] (by decide +kernel)
private def s656 := R 7 [T 11 0xd12624f415f59cb69a2574266b3a6a598c30a91823ac1b2304b337c37ca336c32658cc19661be2bcc30c91a275a5618212a2f4d105e95b2a42f5390b117a4c98a3a503 115 0x40800812001 78 0x220868030c0800000081,T 10 0x5b8a71661ee5e838d710fe638b887f16d2aa47ade0e932e50c7198e2dc73a7e02db7658c649522cc38cbd33c5cc3843f8a765c9f8b9ade33c9f 101 0x100002402008100001 119 0x1200905340181] (by decide +kernel)
private def s657 := R 7 [T 10 0x818c51e6144d098913f0d91a2ca9770adaf6c590219a2dc838e727e316654c0af659c8d059cba9072e5ad0a918a689321673644949f972344f9 109 0x80000200060020082001 88 0x100000120005a10c020001001,T 10 0x51972344f920a29650cc9064b124e4344f9151296b882e4b29a268d5326a7084fcb89c221a6499a050d6b32a548d154c50c50d0514a7284e55b14b50d350c9434c3 113 0x200000006002008401 109 0x4010043d4563501] (by decide +kernel)
private def s658 := R 7 [T 9 0x10e142638a75ac14e31d730ab624684d992e528a88628cd53d1105cb325bc314588ab186a98314a696553cc721aa384e8f918a29535 101 0x6002018000c01 100 0x3a00c2be609,T 12 0x21a3445cc395cf33e5fc4343d67415e5fd0d1a20b143472b3a0b7272df99f2fed98a62a65fc54d73058a1a394688bd05b9622a6e797f33e1385e87a2c258c8e8f51ca324a98a6b3b0e0bd2d6594c89751913065d5cf33e5fd0d1e246d71 101 0x400002102008010005 107 0x10501113501d5141] (by decide +kernel)
private def s659 := R 7 [T 12 0x13a31c9b8929e23846b8708f11aeb89a21d255cc68c712763c53cb6af618eb89ca19635ca193705a89bb8650cc98d60d600dbd13968d4f4d449cb68c94342ae2d49a8f517a7091d1614241d28fada49d53 97 0x100060020084000001 109 0x11011d0161511,T 9 0xc4ace2c2a98b58b5aa22a6ba96156caa823c678bf54cad8b895b0e954d6f0aeb121d2a9ace9e89297317e13617d3e4a991e2a65fab6166b38928e94ad47 112 0x100000000004204010801 107 0x108000854910b42189101] (by decide +kernel)
private def s660 := R 7 [T 11 0xb92ca54c6cc57b021f24d45ec6f16e2c23db1613610e3256d33c58426d810f962cdf3843248282d47714e7085e9ab2d65ec4d8b333c83a4e26a1c23e5810b718a2d4aa9071ba9389a8f95b4d7 128 0x200c00481 97 0x1011011d0161111011,T 10 0x20a39c678738cf16d324a50999672da534c919e5c8998648cf5b4c09ae15b4fc5854f2a252d1d0c714f4ccc3 113 0x26002048001 109 0x40d4061501] (by decide +kernel)
private def s661 := R 7 [T 9 0x52cb296218e7c85ad4f2c69a83154f2c6a698617e2e429a5f8c7334c90cb0cb18653832cb5b1629ac0853ada2d6534b0a9e638628b52dce1 116 0x428401001 107 0x1103501d5505,T 10 0x3946b84fca9a4e2a6a78d71ea678bd8b496d29ea99354141d2a993f0d74d4424b6a1a6485897706f972a785ccc096d29e5c8c735cf9 101 0x1006002008400001 109 0x1011011d4161111] (by decide +kernel)
private def s662 := R 7 [T 9 0x3c57b1ca1853465ecb91a32f6559f21f23465ecc943468c56ca6ae69f89e8cbaaa1ba37d430d121237d5b0628b72f6b493953d53 101 0x106002008400001 97 0x1d0561111001,T 10 0x505490b399268853d050b117e618c48d92926785047d1865e9ca0bd0bf31d5d14f434574bd9713445c4e5037aba2d4a78d159ce1068992384f510d1ca524e9 128 0x4a0401 113 0x400d407555] (by decide +kernel)
private def s663 := R 7 [T 10 0x51cbb96d165189272505633025b4d7055d893225e5652828482bec496555457cab8f92cab6a761651331beaa93d6240bf2b6998df554b2b02504e1 121 0x4060022081 109 0x810002000d0060101,T 11 0xa590305f9a652c254349d640c3924a86c98240d971b710367cb7b4e5383ed932f61a6b794b0a58fe2bc770af0d35bca716f20652c875dc2bc7597b0d35bcb70b594d38c5aca69e243557 121 0x400030020081 99 0x11451574119111001] (by decide +kernel)
private def s664 := R 7 [T 10 0x15b29e59c0f2b3863a963354307088717eb38708bd52c66aae0a921a4d4689c226a618a593d33c59c6693d2f5610a921a0b719e538c32f421c5e8b731d75 101 0x2502008001001 115 0x1003601d53,T 12 0x14329651c718d316a1562fc829110929726d8cf3940ab2b4888f331c679d214a414c50db1f638c9e9ba15a2d4314db1112c4594a999e688b58a19321c65a8a1911344c9 123 0x800000008408021 97 0x10442d0862448421] (by decide +kernel)
private def s665 := R 7 [T 11 0x14e35c2d4959bb16e16ad398eaf8b696323ab7870899a3a18252d6351c28c7594b14731c3ac5194b18ef7863b5a292c0aee27a52527 71 0x84080201200004000001 115 0x80001003401801,T 14 0xbf82d4a78a79a72be5ddc50e36cc9310236638cbf94f2dc53d115ec29e3ecbfa962c43146e8e13dc57c628b11966942ac63aca674cd20ab58c48cfad657cbbae61662a4414669752f563 121 0x8000c024020081 119 0x42009043401a1] (by decide +kernel)
private def s666 := R 7 [T 11 0xf15b43d5792c2a587c85f9055b5531612224147ca7a53413130c75aa6534314748dd23c3ac618af2fd5b13515565cd18cf8af56c3847aa567187c93516140cd7 115 0x1000004800802041 119 0x1114115341181,T 9 0x13e57c2e453d8f0db09c53c572bed383789f00f2be27c970ee2722bace1821823385e94927a36c608f617a1bc4f996538385090f913e594a0a7653d57 113 0x402102008001 91 0x1113505d11011101] (by decide +kernel)
private def s667 := R 7 [T 10 0x26e435712a22dc54c7185e8d928c5ba9a2a629e478b396516a424b707197d59ca34e459c54d4f32c2069b884aa66f816e2d5376245f5391331c6bc85a8dd544e9 115 0x48800802401 121 0x450d4461,T 10 0x62c7a96d0cd424545272c63165b47a88fac62a29389ea12ee82d45f9c2534751272121c8b1 82 0x40000008000300100408000000001 100 0x4000100804000000804001a00c020201] (by decide +kernel)
private def s668 := R 7 [T 8 0x16e16eb089f94729692829c63aca505430bd32c2f2524b49614742c260499162b28584950b09522c49d534e9 109 0x21420880001 102 0x2206a03baa421,T 10 0x19a295710df1b634cc917a1d2b2a122ba3164e8578cf17e639d62e259450ca48e92ca8485896537d310eb14a16d2c45eafa21a31d651493e54f 121 0x30020085 112 0x240a68afa0cc001] (by decide +kernel)
private def s669 := R 7 [T 11 0x1375a46245ca1e2722e51b20e21e40c8388790726c27a4dcaaa0eaf951286718bd90f1552ce4351b3e45a43145b95f43c8d9be28633c50450d330a3494d720e37cf3 102 0x8000003001004000081 112 0x40000020005a10c4a1,T 10 0xa5ae21792e2ad94f4d45c5410ccac26044fcb3af25a4172bc86c8b5584c0a6a2d25e57d1690a91b2bcae208f16e32d6116714327af69d90bb2d2b095a1725a575504bd 113 0x6402008001 100 0x5b00d229209] (by decide +kernel)
private def s670 := R 7 [T 11 0x41c6b9731dd11a2c427c58ba21ae738c2b12b5873ae214b3656512b286bb81b2739770cd6256b04a9b2b28b58df57d05 121 0x80004024020081 119 0x42209043401a1,T 10 0x2aa53c33c748d32fc6f8d70811e253cadade1872ee55ccf1be39d5306694b35c73a1a1d2364828dd0a96243e482ada4d4e3 121 0x5020020091 123 0x15474159] (by decide +kernel)
private def s671 := R 7 [T 9 0x654bc96a16d654bc9a21566f831cd1abe55c2f2abac631eb6a9e2a6a183845e95f46c2f4bb0bc96a37d5b0b52ad67 113 0x80006402008801 100 0x110000140001a00c220201,T 9 0x306b395f0639812d25856754c57c344344db17ab3a9a0f70d13355f0688cd2dc5545697a2ba344db59d4905bab652541 119 0x84c80201 97 0x4100440d80630c8001] (by decide +kernel)
private def s672 := R 7 [T 11 0xd694b59417a6d94b5c41622f5710b117ab2a8e18933436cbd1b211a2f4c55042de2ee39cb28df296b09533bc1b663a86a683a55b29e50d35 121 0x4020020891 107 0x4314341180001,T 10 0x46c2fa638eb5d43a51118b1756a4c2aca0f96c4889751d2b69556041d23dd5d183187334828f759531 121 0x1400024020081 126 0x44004412086803] (by decide +kernel)
private def s673 := R 7 [T 9 0x88ada47427cbfaee11e33c5f8478bf28c33cc796746d630bf98f27c5f8cf3ac5fc5fa66186236236cf9af27c143136c3879af6cf830d7b63c8f0cf98f5ec9991b2fcc7 107 0x84080240001 115 0x1110101113505911,T 9 0x19156c9e85f8b78488b52f64e90d35c274479beaf8a889294d2d64e8b5a1a23c5f430cae93a1865750d35c2be4e96f37d4f 121 0x10000000001020020181 123 0x400011474119] (by decide +kernel)
private def s674 := R 7 [T 12 0x324a9863a968f81c635c9d20c26c7191a25c28cc93dc17637c830df2345f9de1575842fd371474f51b0e343c5541a25388f1369b86ea3e32d03 97 0x60020080009001 117 0x8421000010002d08621,T 9 0x17b0db1cc36c2b66d8fe9986dc3705aaf64cc7f07f67c59ccba7e69859c6db0e1b6998bf95b2cebd823d972ce9f9572ec4f4828a694936caf 91 0x1000000840802000010001 115 0x1113505955] (by decide +kernel)
private def s675 := R 7 [T 9 0x143296b6833cd919a2965caaa2da1a2aaa720d15558114b2aabc837c54cb194e6682aca72e42acaf8cf34551 109 0x60020082001 88 0x100004120005a10c021001001,T 12 0x2be2ca54c6197761c4d56f0c35ece917b1695bcd90c51d22d2588a33840de2bd8718114ad78418a757ceb0871d228c3225d405b0233eb5962414d3 99 0x11000c008020400001 95 0x14515741191110001] (by decide +kernel)
private def s676 := R 7 [T 9 0x554ba884aca266b689e96d6046645350914d36417aea90d109665895845b44254d08d17b29ce2a9e4ed6918916d5a47caa219753d39 82 0x200000008000300100408000000001 100 0x4000000804001a00c020201,T 14 0xb6888a6234e3851d0c928ec58544be88d1f6628c11311c264851c7a94d3b270c7907909a2d2384ad94316a53c3765c29ecd89729a5287cad66683c84b94d294bf0b88f9294262af8e12863c96b2c59f 111 0x100000c008020401 115 0x20008000001c5157411901] (by decide +kernel)
private def s677 := R 7 [T 12 0x8e94d1352ca534b10a312e22cc90a8a6a524c11b24685889923a23a6492a29a2c46493a0ef2c28e9650a9292a695a27649cc5 115 0x840802023 113 0x400d006001,T 9 0x17b17b2baa186f4c4af618a475712bab186693d55c10e33d8337e5dc30c6b85e89960cdf99b1bc384584ba97a3345d1712054b 119 0x800000020090080205 126 0x86012086c03] (by decide +kernel)
private def s678 := R 7 [T 10 0x13528216551c55cae9652b6a0a621632e65ad5d0aeb125c4bcaae5544d4b5ab62ba56d414744749a8bc9755054f 120 0x8040840103 125 0x810010550d257,T 10 0x15b2065c4348a196717e13a46c7b0c72de5848d88a1a5770b4aee2d2cd9d12c4132a185fa362d288aa60912944e49d1252d4f9 104 0x40000000420401080101 97 0x10442d0862440421] (by decide +kernel)
private def s679 := R 6 [T 9 0x15616e828b983087d53c538a4a667c8999b605308a9986394e4941045c96a648cf 107 0x84090200201 102 0x2206803322c01,T 8 0x5e9650a31892d423cc719d5a4d30b10c73345a53d0d33dce10659655c42b569095624d90c3ad2544e9 121 0x4000040034020081 119 0x42149043401a3] (by decide +kernel)
private def s680 := R 7 [T 9 0x1b29391d17214a8288293921a0ea444a50cd1ea498ab3e42b62ed111f93be6ad350ab13ea39c228e55cc3 111 0x18008020101 109 0x1111011d0165111,T 10 0xdb62c664d197b292292584eb0f135d770648c5266364b0b162c2bb9c22c257419ab0a928e8a895d15d584f5 121 0x18020420081 126 0x22b2292286823,T 5 0xe313e1c67c9350bf29a304db 111 0x408008020401 123 0x1547415d] (by decide +kernel)
private def s681 := R 7 [T 9 0x629490c55850906ea9256d1d05d9651926386c9e238d310ba9a53144c4d29c134c77a9e0db31c2dc8f94f584f5 121 0xc020020481 126 0x2092286803,T 8 0xa712e5f49d0dd0db1a65e8b498a8683e91d09762c8697d2ac2ae578748db29c4b89f3c40b529c4395731436cbd16336561 117 0x214200811 102 0x2206a03322421,T 7 0x584be851d4317957cd2a9a4442dd35 74 0x200000000000000000200010810040000020000001 85 0x40000000040444d4175450400001] (by decide +kernel)
private def s682 := R 7 [T 10 0x668c312718633505046abe29e5b9273e449c6699e23e4dc294cb00d567142558c32fc18a504cf8fe6341b42d8495a4998c72cce1 111 0x18048020009 107 0x348185445,T 9 0x18632c32d893a41be9b95b1c12aa504b4a9e18762461d712d2b3a9a06f9962fd671690d35f54f4e40cf1d665ace0df30c758db4dd57 115 0x40040800802001 113 0x550d457101,T 6 0x5390919a30c3a4628a73ac2c4f5 99 0x1000c008020400011 95 0x10001014515741191110001] (by decide +kernel)
private def s683 := R 7 [T 12 0x2f654d4f2763d4d113b29e19a18a31caa8b330d110b348c7c8658b326e679ca21a063986888cf39429e638c919e29e659f27488e8868d1324dd 128 0xc02401 107 0x340585475,T 13 0x2d29886057330a1ae32c779eaad8cb8d597b5cc2a4f550c5a4a595f4f410618acf97b36e2fe0d31eae19e773c57d9f36e35ad629aad8b49652a2574a68e718629ceb0d332d4f 99 0x80000010008008020400001 85 0x400000040010051555d0460000000001] (by decide +kernel)
private def s684 := R 7 [T 10 0x14f087165474708cd0bcaca5ad4f15f2ba59430eb296b53d99070abada98e0e15dc18131d6553d6f05e4cd5dc5e4b296b53d61 121 0x4030028081 125 0x2410450d047,T 10 0x16217e5c854836d1b2c436c678bf2e48d0c70c71522ccbf19e5287c8bf0b72ee47c3d8f91626385899e5a8468a51715f4c5 112 0x400000004604010801 97 0x10442d08624404a1] (by decide +kernel)
private def s685 := R 7 [T 9 0x5a42c24789d0a94348d09d13d434a10f90de21a3d92e0870f627c9d32453ca69512ca52c8489a93912218965cbb8bda8e2d911274ab 83 0x180080600000040001 91 0x7501857dc1141,T 12 0xc18272558b913a658cf10e0ab13a658d719e51ace0ab13a2e4cb0b933cb10cb16e3e5750f91ae33c4fc478ab32cbf 112 0x4204810401 113 0x440d006445,T 6 0x2f6868f165c2f6558588cd32da30cb2d626d7f 107 0x110080080204001 125 0x10554d057] (by decide +kernel)
private def s686 := R 7 [T 9 0x5313f1495acae8fa0c21f42c25e8c519a3c45349452ca70ab0c931cb5 107 0x100000000084080214001 115 0x8000004110f421893,T 10 0x31ea196d2a26682b45a9d6151264588b72e4669d22ae19aa19ca20a20a5b8a517a718d9 99 0x100008408026000001 97 0x40444d4165440441,T 9 0x50cca82f48b0fab58a69554cc4e45c8c9344435251371925a8c3 112 0x10000000000c004810003 109 0x21000000040d0063501] (by decide +kernel)
private def s687 := R 7 [T 9 0x524a72accd18617e6d85f8a11624344e85c99a16b62c4d5b517910ed395a16b26c5a4e12d4c7 116 0x428401103 100 0x881a80ca88083,T 9 0x5245987198e043ace788e334409950ca793b5940ea2ac4ca92a08ad9632d655cba9615c432a4ece94d4c3 125 0x2502009 94 0x20068134a200001,T 7 0x17519d684e2857d871bec486b4cd1733dc31ce914f38a1a6c7aeaca847d832965d571 100 0x210004804010200001 126 0x2412086803] (by decide +kernel)
private def s688 := R 7 [T 6 0xa38c747c30e5394714b12e2d4c753c14ebd85db1618ea58c79114ed37 71 0x180080600000004000001 91 0x7401857dc0401,T 12 0xa9a7a5546b8aa9960a99d738a6ccb714a21abe8c92cc5d85590d32d5b 115 0x41800902001 109 0x1d0565111,T 9 0x16f11d2ee23a5dcdb0f52ee77af62de38c7895b02f5091ea7796f2feb0ae21ea50cad86c97f5855d 121 0x300020020481 126 0x2692a86803] (by decide +kernel)
private def s689 := R 7 [T 8 0x604bcaca57cb88254548668f72f5552565b53b0aea6253d41 113 0x402402008101 119 0x2042009043401a1,T 7 0x488a69252365787188d9b28e86294a0cb16ea68a694146c2aa6c8d1444b9 94 0x2000108100402000003 97 0x1020440d026b048061,T 12 0xe92121df3449598514b2825460b0e96f45b493be2358a394d68c504a894d34c49c9f10f1275fd3b 115 0x8000400000840802001 78 0x2040a0102006903040800200001] (by decide +kernel)
private def s690 := R 7 [T 12 0xbd2824748296e32c2bcc155c5fcab851ad66f882a721533e4e906da6e4ad4d 115 0x20040800802401 121 0x2450d4461,T 13 0xaf8bf23a3347a8e11963a43a57d0594c91c274a1a1c2192384e92e43a5610528bd19a7c852ccb384c7 107 0x85080200001 109 0x440d4065541,T 10 0xf12de5ec9a953056b125e53f50c3445f8b71321c63c4ad59c34456ab631660555 100 0x40004204110800001 115 0x4110b401891,T 7 0x58d4f0bfb2a614b69a237d51 113 0x206402008801 100 0x110000100001a00c220201] (by decide +kernel)
private def s691 := R 7 [T 8 0x1410e511117a3e4d949c504504d90d118a5a9c21b23c51d033cb525c1d25a8e628cd7 85 0x4061020080400000001 99 0x440074059444401,T 9 0x13718a1222d4cd0c52cc5b88795327e274448a11612d46b4c2935314df 112 0xc004030011 97 0x1d006155101d,T 9 0xcd1720bb172b59872f25395d0e11ca0bf23c519729284949d19a414d1 107 0x8000000084080230001 97 0x10442d0862440001,T 7 0xa89c23622145e5753cc3ec72982494384e9 107 0x1000084088600001 115 0x3000101113501911] (by decide +kernel)
private def s692 := R 7 [T 8 0xab1b61b6eb87e2d66fc570ab0ab96a648db63c2d49e8b92764f8b58708fe25ccf 107 0x10084080200241 91 0x1000001113501911000001,T 11 0x13d364728e32941c64ac468ad18a6c8c72e43065193d13d364728e32bc31ceb0ab17246cd7 91 0x10000840a02010000001 94 0x220681358240209,T 10 0x2e2a5828c3cace2ca5c54b27a41561179166a18828c4a9688975 101 0x2502008040005 97 0x400d00630c8001,T 5 0x74857ccd1d2a78af8c3ae25954b 121 0x800034028081 119 0x43149043401a1] (by decide +kernel)
private def s693 := R 6 [T 6 0x296504524668a4a96a185047d0cd1d67d875932ba87d8b515b182544d10eb26561 94 0x128100402000081 97 0x400d8063048041,T 8 0x14f0a356c4d4a0a1a17b17b2ac35c9d21aa7afa2b6b785554f0db56d53 115 0x60800902001 116 0x4000821a08c21] (by decide +kernel)

private theorem cube_0 : ClosedState (0xc0040100002000000000000000000000000000, 0x40000000000000000000000000000020001a00c0200000000000000000000000000000) := (@br2 132 _ _ (@br2 131 _ _ (@br2 177 _ _ s405.down.2.1 (@br2 165 _ _ s476.down.1 s487.down.1)) (@br2 119 _ _ (@br2 161 _ _ s410.down.1 (@br2 165 _ _ s228.down.1 (@br2 169 _ _ s338.down.1 (@br2 153 _ _ s518.down.2.1 s210.down.1)))) (@br2 121 _ _ (@br2 161 _ _ s516.down.2.1 (@br2 173 _ _ s627.down.2.1 s384.down.1)) (@br2 123 _ _ (@br2 161 _ _ s586.down.1 (@br2 169 _ _ s231.down.2.1 s153.down.1)) (@br2 129 _ _ (@br2 115 _ _ s4.down.2.1 s37.down.1) (@br2 143 _ _ s217.down.1 s401.down.2.1)))))) (@br2 142 _ _ (@br2 104 _ _ (@br2 108 _ _ s53.down.2.1 s92.down.1) (@br2 111 _ _ s308.down.1 (@br2 97 _ _ s638.down.1 (@br2 181 _ _ s239.down.1 (@br2 153 _ _ s328.down.1 (@br2 83 _ _ (@br2 188 _ _ s208.down.2.1 s329.down.1) s351.down.2.1)))))) (@br2 122 _ _ (@br2 100 _ _ (@br2 160 _ _ s149.down.2.1 (@br2 168 _ _ s353.down.2.1 s307.down.1)) (@br2 160 _ _ (@br2 177 _ _ s243.down.2.1 (@br2 202 _ _ s377.down.2.1 s242.down.1)) (@br2 88 _ _ (@br2 184 _ _ s535.down.2.1 s531.down.1) (@br2 184 _ _ (@br2 124 _ _ s238.down.2.1 s367.down.1) (@br2 166 _ _ (@br2 188 _ _ s657.down.1 (@br2 192 _ _ s298.down.2.1 s299.down.1)) (@br2 112 _ _ s182.down.1 s675.down.1)))))) (@br2 182 _ _ (@br2 97 _ _ (@br2 184 _ _ s522.down.2.1 (@br2 112 _ _ s502.down.1 s530.down.1)) (@br2 107 _ _ s146.down.1 (@br2 102 _ _ (@br2 100 _ _ s226.down.2.1 (@br2 124 _ _ s613.down.2.1 s442.down.1)) (@br2 112 _ _ (@br2 104 _ _ s369.down.2.1 (@br2 146 _ _ s588.down.2.1 (@br2 153 _ _ s420.down.1 (@br2 181 _ _ s284.down.2.1 s258.down.1)))) s275.down.2.1)))) (@br2 177 _ _ (@br2 112 _ _ (@br2 129 _ _ s628.down.2.1 (@br2 141 _ _ s287.down.2.1 (@br2 121 _ _ s363.down.2.1 (@br2 145 _ _ s87.down.2.1 (@br2 119 _ _ s642.down.1 s444.down.1))))) (@br2 102 _ _ (@br2 119 _ _ s610.down.2.1 s669.down.1) (@br2 92 _ _ (@br2 131 _ _ s70.down.2.1 (@br2 119 _ _ s434.down.1 s291.down.1)) (@br2 97 _ _ s212.down.1 s524.down.1)))) (@br2 112 _ _ (@br2 192 _ _ (@br2 153 _ _ s511.down.2.1 (@br2 146 _ _ s47.down.2.1 (@br2 181 _ _ s274.down.2.1 (@br2 97 _ _ s375.down.2.1 (@br2 104 _ _ s479.down.1 s124.down.1))))) (@br2 187 _ _ (@br2 153 _ _ s241.down.2.1 (@br2 141 _ _ s93.down.2.1 (@br2 165 _ _ s48.down.2.1 (@br2 129 _ _ s576.down.1 s386.down.1)))) (@br2 97 _ _ s674.down.1 (@br2 107 _ _ s439.down.2.1 (@br2 87 _ _ s615.down.2.1 (@br2 77 _ _ s646.down.2.1 (@br2 57 _ _ s380.down.2.1 (@br2 47 _ _ s506.down.1 s419.down.1)))))))) (@br2 107 _ _ (@br2 192 _ _ s646.down.1 s200.down.1) (@br2 119 _ _ s195.down.2.1 s100.down.1))))))))
private theorem cube_1 : ClosedState (0xc0040100000000000000000000000000000000, 0x40000000000000000000000000000000001a00c0202000000000000000000000000000) := (@br2 121 _ _ (@br2 154 _ _ (@br2 147 _ _ s316.down.1 (@br2 112 _ _ (@br2 176 _ _ s595.down.1 s288.down.1) (@br2 132 _ _ (@br2 161 _ _ s294.down.2.1 s225.down.1) (@br2 107 _ _ (@br2 192 _ _ s253.down.2.1 (@br2 182 _ _ s558.down.2.1 s348.down.1)) (@br2 142 _ _ s609.down.1 (@br2 167 _ _ (@br2 82 _ _ s548.down.2.1 s77.down.1) s653.down.2.1)))))) (@br2 169 _ _ (@br2 100 _ _ (@br2 168 _ _ s99.down.2.1 (@br2 180 _ _ s613.down.1 (@br2 184 _ _ s538.down.2.1 s245.down.1))) (@br2 163 _ _ s166.down.1 (@br2 190 _ _ (@br2 82 _ _ s456.down.2.1 (@br2 64 _ _ s358.down.2.1 s267.down.1)) (@br2 199 _ _ (@br2 82 _ _ s676.down.1 (@br2 64 _ _ s611.down.2.1 s345.down.1)) (@br2 82 _ _ (@br2 226 _ _ s426.down.2.1 (@br2 208 _ _ s352.down.1 (@br2 196 _ _ s667.down.2.1 s223.down.1))) s261.down.1))))) (@br2 159 _ _ (@br2 176 _ _ (@br2 199 _ _ s293.down.2.1 (@br2 82 _ _ s61.down.1 (@br2 64 _ _ s392.down.2.1 s325.down.1))) (@br2 134 _ _ s663.down.1 (@br2 120 _ _ s297.down.2.1 (@br2 113 _ _ s368.down.1 (@br2 99 _ _ s654.down.2.1 s401.down.1))))) (@br2 134 _ _ (@br2 112 _ _ (@br2 176 _ _ s325.down.2.1 (@br2 160 _ _ s361.down.2.1 (@br2 180 _ _ s568.down.2.1 s626.down.1))) (@br2 157 _ _ s545.down.1 (@br2 167 _ _ s23.down.1 (@br2 107 _ _ s600.down.1 s179.down.1)))) (@br2 129 _ _ (@br2 112 _ _ (@br2 176 _ _ s432.down.2.1 s402.down.1) (@br2 110 _ _ s374.down.2.1 (@br2 115 _ _ s240.down.2.1 s251.down.1))) (@br2 124 _ _ (@br2 189 _ _ s382.down.1 (@br2 184 _ _ s574.down.2.1 (@br2 199 _ _ s32.down.1 (@br2 194 _ _ s503.down.1 (@br2 204 _ _ s256.down.1 s461.down.1))))) (@br2 119 _ _ (@br2 204 _ _ (@br2 94 _ _ s610.down.1 (@br2 112 _ _ s515.down.1 s651.down.2.1)) (@br2 184 _ _ s29.down.1 (@br2 194 _ _ (@br2 142 _ _ s150.down.2.1 s8.down.1) (@br2 189 _ _ (@br2 141 _ _ s115.down.2.1 (@br2 176 _ _ s154.down.1 s544.down.1)) (@br2 141 _ _ s200.down.2.1 (@br2 113 _ _ s365.down.2.1 s283.down.1)))))) s365.down.1))))))) (@br2 113 _ _ (@br2 147 _ _ (@br2 100 _ _ (@br2 154 _ _ s414.down.2.1 (@br2 159 _ _ s557.down.1 (@br2 179 _ _ s594.down.2.1 (@br2 169 _ _ s462.down.1 s285.down.1)))) (@br2 124 _ _ (@br2 160 _ _ s314.down.2.1 (@br2 180 _ _ s648.down.1 (@br2 184 _ _ s427.down.2.1 (@br2 158 _ _ s690.down.2.2.2.1 (@br2 168 _ _ s671.down.1 s573.down.2.1))))) (@br2 112 _ _ (@br2 154 _ _ s95.down.2.1 (@br2 159 _ _ s246.down.2.1 (@br2 134 _ _ s163.down.2.1 (@br2 184 _ _ s281.down.2.1 s181.down.1)))) (@br2 115 _ _ s346.down.1 (@br2 103 _ _ s589.down.1 (@br2 142 _ _ s483.down.2.1 (@br2 136 _ _ (@br2 94 _ _ s477.down.2.1 s475.down.1) s669.down.2.1))))))) (@br2 119 _ _ (@br2 122 _ _ s567.down.1 (@br2 142 _ _ (@br2 108 _ _ s373.down.2.1 s321.down.1) (@br2 112 _ _ (@br2 177 _ _ s342.down.2.1 (@br2 192 _ _ s229.down.2.1 (@br2 167 _ _ s565.down.1 (@br2 182 _ _ s468.down.2.1 s514.down.1)))) (@br2 182 _ _ s543.down.2.1 (@br2 177 _ _ s523.down.2.1 s249.down.1))))) (@br2 135 _ _ (@br2 122 _ _ s424.down.2.1 (@br2 177 _ _ s264.down.1 (@br2 182 _ _ s18.down.1 (@br2 112 _ _ (@br2 192 _ _ s686.down.2.2.1 s296.down.1) s46.down.2.1)))) (@br2 131 _ _ (@br2 154 _ _ s660.down.2.1 (@br2 159 _ _ s612.down.1 (@br2 114 _ _ s359.down.2.1 (@br2 179 _ _ s394.down.2.1 s201.down.1)))) (@br2 141 _ _ (@br2 179 _ _ (@br2 112 _ _ s498.down.1 s95.down.1) (@br2 134 _ _ s443.down.2.1 (@br2 114 _ _ s247.down.2.1 (@br2 129 _ _ s629.down.2.1 (@br2 124 _ _ s5.down.1 s335.down.2.1))))) (@br2 129 _ _ (@br2 112 _ _ (@br2 91 _ _ s199.down.2.1 (@br2 101 _ _ s436.down.2.1 (@br2 116 _ _ s230.down.2.1 (@br2 71 _ _ s502.down.2.1 (@br2 66 _ _ s617.down.2.1 s164.down.1))))) (@br2 115 _ _ s641.down.1 (@br2 103 _ _ s561.down.1 (@br2 100 _ _ (@br2 91 _ _ s162.down.2.1 (@br2 99 _ _ s340.down.2.1 s259.down.1)) (@br2 142 _ _ s641.down.2.1 s319.down.1))))) (@br2 123 _ _ (@br2 122 _ _ s107.down.2.1 (@br2 142 _ _ s431.down.2.1 (@br2 157 _ _ (@br2 159 _ _ s112.down.2.1 s41.down.1) (@br2 167 _ _ (@br2 169 _ _ s386.down.2.1 (@br2 161 _ _ s35.down.2.1 s150.down.1)) (@br2 182 _ _ s657.down.2.1 s363.down.1))))) (@br2 122 _ _ s156.down.2.1 (@br2 167 _ _ (@br2 165 _ _ s181.down.2.1 s139.down.1) (@br2 142 _ _ s550.down.1 (@br2 182 _ _ s185.down.1 (@br2 112 _ _ s82.down.1 s3.down.2.1)))))))))))) (@br2 141 _ _ (@br2 119 _ _ (@br2 103 _ _ (@br2 160 _ _ s272.down.2.1 s197.down.1) (@br2 112 _ _ (@br2 153 _ _ s393.down.2.1 (@br2 160 _ _ s526.down.2.1 (@br2 167 _ _ s106.down.1 s59.down.1))) (@br2 94 _ _ s584.down.1 (@br2 124 _ _ (@br2 102 _ _ s623.down.2.1 s507.down.1) s624.down.1)))) (@br2 107 _ _ (@br2 179 _ _ s380.down.1 (@br2 134 _ _ s644.down.2.1 (@br2 114 _ _ (@br2 184 _ _ s188.down.2.1 (@br2 199 _ _ s649.down.2.1 s481.down.1)) s60.down.1))) (@br2 111 _ _ (@br2 134 _ _ s630.down.2.1 (@br2 114 _ _ s682.down.1 (@br2 129 _ _ s63.down.1 (@br2 99 _ _ s633.down.2.1 (@br2 104 _ _ s497.down.1 (@br2 124 _ _ s30.down.1 s98.down.2.1)))))) (@br2 129 _ _ (@br2 116 _ _ s491.down.2.1 (@br2 114 _ _ s316.down.2.1 (@br2 112 _ _ (@br2 103 _ _ s213.down.2.1 s135.down.1) s1.down.2.1))) (@br2 112 _ _ s574.down.1 s683.down.1))))) (@br2 129 _ _ (@br2 115 _ _ (@br2 142 _ _ s157.down.1 (@br2 157 _ _ (@br2 167 _ _ s355.down.2.1 s362.down.1) (@br2 112 _ _ (@br2 167 _ _ s145.down.1 s102.down.1) (@br2 167 _ _ (@br2 132 _ _ s282.down.2.1 (@br2 87 _ _ s525.down.2.1 s371.down.1)) s573.down.1)))) (@br2 119 _ _ (@br2 103 _ _ (@br2 165 _ _ s235.down.2.1 (@br2 93 _ _ s315.down.2.1 (@br2 69 _ _ s206.down.2.1 s13.down.1))) (@br2 112 _ _ (@br2 97 _ _ s548.down.1 (@br2 99 _ _ s2.down.1 (@br2 102 _ _ s204.down.2.1 (@br2 101 _ _ s579.down.1 s334.down.1)))) s159.down.1)) (@br2 116 _ _ (@br2 100 _ _ (@br2 112 _ _ s457.down.2.1 s216.down.1) (@br2 112 _ _ (@br2 97 _ _ s506.down.2.1 (@br2 101 _ _ s640.down.1 (@br2 99 _ _ s473.down.1 s691.down.2.1))) s109.down.1)) (@br2 114 _ _ (@br2 112 _ _ (@br2 97 _ _ s334.down.2.1 s111.down.1) (@br2 124 _ _ s495.down.2.1 s240.down.1)) (@br2 110 _ _ (@br2 112 _ _ (@br2 97 _ _ s602.down.2.1 (@br2 103 _ _ s478.down.2.1 (@br2 101 _ _ s588.down.1 s167.down.1))) s521.down.1) (@br2 111 _ _ (@br2 103 _ _ (@br2 157 _ _ s0.down.2.1 s14.down.1) (@br2 100 _ _ (@br2 157 _ _ s524.down.2.1 (@br2 181 _ _ s429.down.2.1 (@br2 101 _ _ s515.down.2.1 (@br2 197 _ _ s512.down.1 (@br2 205 _ _ s349.down.2.1 s343.down.1))))) (@br2 112 _ _ (@br2 101 _ _ s658.down.1 (@br2 97 _ _ s158.down.2.1 (@br2 99 _ _ s381.down.2.1 s439.down.1))) (@br2 124 _ _ (@br2 157 _ _ s139.down.2.1 s103.down.1) s625.down.2.1)))) (@br2 97 _ _ (@br2 101 _ _ s331.down.2.1 (@br2 91 _ _ s61.down.2.1 (@br2 71 _ _ s688.down.1 s378.down.1))) (@br2 103 _ _ (@br2 101 _ _ s225.down.2.1 (@br2 89 _ _ s211.down.2.1 s218.down.1)) (@br2 101 _ _ (@br2 91 _ _ s609.down.2.1 (@br2 99 _ _ (@br2 80 _ _ s260.down.2.1 s277.down.1) (@br2 135 _ _ s333.down.2.1 (@br2 83 _ _ s685.down.1 s375.down.1)))) (@br2 99 _ _ (@br2 71 _ _ s546.down.2.1 (@br2 91 _ _ s190.down.2.1 (@br2 76 _ _ s420.down.2.1 (@br2 81 _ _ s507.down.2.1 s372.down.1)))) s484.down.2.1)))))))))) (@br2 157 _ _ (@br2 131 _ _ s581.down.2.1 (@br2 123 _ _ (@br2 97 _ _ s536.down.1 (@br2 101 _ _ s662.down.1 s528.down.1)) (@br2 135 _ _ (@br2 115 _ _ s688.down.2.1 s105.down.1) s582.down.2.1))) (@br2 153 _ _ (@br2 131 _ _ s654.down.1 (@br2 119 _ _ (@br2 97 _ _ (@br2 112 _ _ s403.down.2.1 s453.down.1) (@br2 93 _ _ (@br2 130 _ _ s69.down.2.1 (@br2 115 _ _ s536.down.2.1 (@br2 112 _ _ s257.down.1 s531.down.2.1))) (@br2 89 _ _ s134.down.1 (@br2 101 _ _ (@br2 112 _ _ s637.down.1 s304.down.1) s636.down.1)))) (@br2 111 _ _ (@br2 135 _ _ s497.down.2.1 s389.down.1) (@br2 115 _ _ (@br2 135 _ _ s300.down.2.1 (@br2 143 _ _ s337.down.1 s158.down.1)) (@br2 107 _ _ s585.down.1 s508.down.1))))) (@br2 145 _ _ (@br2 119 _ _ (@br2 123 _ _ (@br2 85 _ _ s419.down.2.1 s356.down.1) (@br2 99 _ _ (@br2 165 _ _ s607.down.2.1 (@br2 189 _ _ s540.down.1 (@br2 195 _ _ s517.down.2.1 s310.down.1))) (@br2 159 _ _ (@br2 85 _ _ s691.down.1 s472.down.1) (@br2 165 _ _ (@br2 81 _ _ s437.down.2.1 s19.down.1) (@br2 147 _ _ (@br2 97 _ _ s277.down.2.1 (@br2 101 _ _ s621.down.2.1 s582.down.1)) (@br2 81 _ _ s459.down.1 s600.down.2.1)))))) (@br2 123 _ _ (@br2 107 _ _ s306.down.1 (@br2 161 _ _ s280.down.1 (@br2 173 _ _ s71.down.1 s448.down.1))) (@br2 115 _ _ (@br2 93 _ _ s202.down.1 (@br2 101 _ _ (@br2 99 _ _ s263.down.2.1 s340.down.1) (@br2 77 _ _ (@br2 167 _ _ s198.down.2.1 (@br2 107 _ _ s171.down.2.1 (@br2 143 _ _ s138.down.2.1 s98.down.1))) (@br2 97 _ _ s412.down.1 (@br2 89 _ _ (@br2 107 _ _ s38.down.2.1 (@br2 147 _ _ s324.down.2.1 s349.down.1)) s90.down.1))))) (@br2 107 _ _ s464.down.1 s196.down.1)))) (@br2 165 _ _ (@br2 97 _ _ (@br2 119 _ _ (@br2 136 _ _ s648.down.2.1 (@br2 112 _ _ s450.down.1 (@br2 130 _ _ s566.down.2.1 s357.down.1))) (@br2 123 _ _ s659.down.1 s628.down.1)) (@br2 101 _ _ (@br2 131 _ _ s332.down.2.1 (@br2 119 _ _ (@br2 136 _ _ s193.down.2.1 s194.down.1) s391.down.1)) s542.down.2.1)) (@br2 161 _ _ (@br2 101 _ _ (@br2 135 _ _ s173.down.1 (@br2 123 _ _ s661.down.2.1 (@br2 119 _ _ (@br2 159 _ _ s212.down.2.1 (@br2 111 _ _ s191.down.2.1 (@br2 99 _ _ s367.down.2.1 s435.down.1))) s86.down.2.1))) (@br2 97 _ _ (@br2 119 _ _ (@br2 189 _ _ s470.down.1 s650.down.1) (@br2 131 _ _ s41.down.2.1 (@br2 111 _ _ s460.down.2.1 s518.down.1))) (@br2 135 _ _ s660.down.1 (@br2 131 _ _ s416.down.2.1 (@br2 123 _ _ (@br2 132 _ _ s143.down.2.1 (@br2 107 _ _ s101.down.2.1 s81.down.1)) (@br2 119 _ _ (@br2 103 _ _ s556.down.1 (@br2 130 _ _ s280.down.2.1 (@br2 112 _ _ (@br2 85 _ _ s601.down.2.1 s193.down.1) s542.down.1))) s78.down.2.1)))))) (@br2 123 _ _ s443.down.1 (@br2 119 _ _ (@br2 111 _ _ s680.down.1 (@br2 93 _ _ s408.down.2.1 (@br2 99 _ _ s410.down.2.1 s394.down.1))) s516.down.1)))))))))))
private theorem cube_2 : ClosedState (0x42040100000000000000000000000000000000, 0x40000000000000000000000000000000801a00c0000000000000000000000000000000) := (@br2 115 _ _ (@br2 113 _ _ (@br2 147 _ _ s83.down.1 (@br2 167 _ _ (@br2 116 _ _ s175.down.2.1 (@br2 158 _ _ s561.down.2.2.1 (@br2 95 _ _ s92.down.2.1 s188.down.1))) (@br2 171 _ _ (@br2 122 _ _ s97.down.2.1 (@br2 157 _ _ s512.down.2.1 s532.down.1)) (@br2 135 _ _ s40.down.2.1 (@br2 159 _ _ s171.down.1 (@br2 183 _ _ s463.down.1 s369.down.1)))))) (@br2 120 _ _ (@br2 116 _ _ s677.down.1 (@br2 166 _ _ s152.down.1 (@br2 146 _ _ s626.down.2.1 (@br2 121 _ _ s579.down.2.1 (@br2 171 _ _ s211.down.1 s70.down.1))))) (@br2 134 _ _ (@br2 116 _ _ s282.down.1 (@br2 121 _ _ s580.down.1 (@br2 101 _ _ s327.down.1 (@br2 146 _ _ s614.down.1 s592.down.1)))) (@br2 99 _ _ (@br2 147 _ _ s169.down.1 (@br2 117 _ _ s563.down.1 (@br2 132 _ _ (@br2 167 _ _ s244.down.2.1 s274.down.1) (@br2 167 _ _ (@br2 112 _ _ s480.down.2.1 (@br2 97 _ _ s344.down.2.1 (@br2 87 _ _ s442.down.2.1 s206.down.1))) (@br2 97 _ _ s452.down.2.1 (@br2 112 _ _ (@br2 187 _ _ s356.down.2.1 (@br2 197 _ _ s608.down.2.1 s305.down.1)) s52.down.1)))))) (@br2 169 _ _ (@br2 64 _ _ s317.down.1 (@br2 78 _ _ s313.down.1 (@br2 50 _ _ (@br2 112 _ _ s249.down.2.1 s347.down.1) (@br2 71 _ _ (@br2 147 _ _ s73.down.2.1 (@br2 117 _ _ s218.down.2.1 (@br2 167 _ _ s80.down.2.1 s141.down.1))) s176.down.1)))) (@br2 176 _ _ (@br2 64 _ _ (@br2 116 _ _ s110.down.2.1 (@br2 156 _ _ s2.down.2.1 s17.down.1)) (@br2 78 _ _ (@br2 116 _ _ s17.down.2.1 s116.down.1) (@br2 71 _ _ (@br2 94 _ _ s407.down.2.1 (@br2 112 _ _ s74.down.2.1 s22.down.1)) (@br2 116 _ _ s328.down.2.1 (@br2 96 _ _ s551.down.2.1 (@br2 156 _ _ s81.down.2.1 s51.down.1)))))) (@br2 183 _ _ (@br2 64 _ _ s115.down.1 (@br2 78 _ _ (@br2 167 _ _ s227.down.2.1 s151.down.1) (@br2 167 _ _ s390.down.2.1 (@br2 179 _ _ s625.down.1 s104.down.1)))) (@br2 190 _ _ (@br2 78 _ _ s230.down.1 (@br2 167 _ _ s645.down.1 (@br2 158 _ _ s44.down.2.1 (@br2 173 _ _ s689.down.2.2.1 (@br2 143 _ _ s118.down.2.1 s130.down.1))))) (@br2 166 _ _ s462.down.2.1 s140.down.1))))))))) (@br2 119 _ _ (@br2 97 _ _ (@br2 116 _ _ (@br2 170 _ _ s423.down.2.1 (@br2 71 _ _ s665.down.1 (@br2 192 _ _ s339.down.1 (@br2 60 _ _ s527.down.1 s468.down.1)))) (@br2 166 _ _ (@br2 167 _ _ s265.down.2.1 (@br2 163 _ _ s153.down.2.1 s246.down.1)) (@br2 156 _ _ (@br2 170 _ _ s102.down.2.1 (@br2 104 _ _ s589.down.2.1 (@br2 192 _ _ s649.down.1 (@br2 71 _ _ s445.down.1 s638.down.2.1)))) (@br2 136 _ _ (@br2 167 _ _ s311.down.2.1 s215.down.1) (@br2 146 _ _ s539.down.1 (@br2 176 _ _ (@br2 96 _ _ s176.down.2.1 s238.down.1) (@br2 161 _ _ (@br2 96 _ _ s254.down.2.1 (@br2 86 _ _ s545.down.2.1 s97.down.1)) s279.down.2.1))))))) (@br2 112 _ _ (@br2 160 _ _ (@br2 156 _ _ s616.down.2.1 (@br2 166 _ _ s503.down.2.1 (@br2 121 _ _ s396.down.2.1 (@br2 146 _ _ s606.down.1 (@br2 161 _ _ s482.down.1 s24.down.1))))) (@br2 167 _ _ (@br2 176 _ _ s318.down.1 (@br2 168 _ _ s295.down.2.1 (@br2 180 _ _ s121.down.1 s549.down.2.1))) (@br2 153 _ _ (@br2 176 _ _ s362.down.2.1 s454.down.1) (@br2 104 _ _ (@br2 142 _ _ s7.down.2.1 (@br2 124 _ _ s151.down.2.1 (@br2 52 _ _ s132.down.2.1 (@br2 61 _ _ s572.down.1 s235.down.1)))) (@br2 174 _ _ (@br2 180 _ _ s266.down.2.1 (@br2 196 _ _ s615.down.1 s147.down.1)) (@br2 146 _ _ (@br2 166 _ _ s104.down.2.1 (@br2 165 _ _ s577.down.2.1 (@br2 161 _ _ s96.down.2.1 s244.down.1))) (@br2 90 _ _ s96.down.1 (@br2 83 _ _ s602.down.1 s596.down.2.1)))))))) (@br2 122 _ _ (@br2 124 _ _ (@br2 92 _ _ s116.down.2.1 s138.down.1) (@br2 142 _ _ s557.down.2.1 (@br2 160 _ _ (@br2 121 _ _ s197.down.2.1 s302.down.1) s489.down.1))) (@br2 147 _ _ (@br2 121 _ _ s76.down.1 (@br2 103 _ _ (@br2 116 _ _ s65.down.2.1 (@br2 101 _ _ s692.down.2.2.1 s195.down.1)) (@br2 94 _ _ (@br2 136 _ _ s474.down.2.1 (@br2 101 _ _ s693.down.1 s284.down.1)) (@br2 124 _ _ s289.down.1 s411.down.1)))) (@br2 167 _ _ (@br2 124 _ _ (@br2 102 _ _ s438.down.2.1 (@br2 107 _ _ s219.down.2.1 (@br2 92 _ _ s552.down.2.1 s458.down.1))) (@br2 121 _ _ s292.down.1 (@br2 130 _ _ (@br2 116 _ _ s336.down.2.1 s57.down.1) (@br2 103 _ _ (@br2 102 _ _ s161.down.2.1 (@br2 142 _ _ s245.down.2.1 (@br2 107 _ _ s100.down.2.1 (@br2 92 _ _ s587.down.2.1 s429.down.1)))) (@br2 94 _ _ (@br2 102 _ _ s482.down.2.1 (@br2 165 _ _ s400.down.2.1 (@br2 158 _ _ s94.down.2.1 (@br2 95 _ _ s689.down.2.1 (@br2 81 _ _ s619.down.1 s623.down.1))))) (@br2 136 _ _ (@br2 91 _ _ s692.down.2.1 s424.down.1) s267.down.2.1)))))) (@br2 142 _ _ (@br2 116 _ _ s341.down.1 (@br2 121 _ _ s302.down.2.1 (@br2 161 _ _ (@br2 102 _ _ s180.down.2.1 (@br2 108 _ _ s276.down.2.1 s333.down.1)) (@br2 136 _ _ s601.down.1 (@br2 141 _ _ s671.down.2.1 (@br2 176 _ _ s562.down.1 s312.down.1)))))) (@br2 102 _ _ (@br2 182 _ _ s632.down.1 (@br2 187 _ _ (@br2 130 _ _ s109.down.2.1 (@br2 94 _ _ s529.down.1 s537.down.1)) (@br2 177 _ _ s79.down.1 s599.down.1))) (@br2 107 _ _ (@br2 182 _ _ s389.down.2.1 (@br2 192 _ _ s652.down.2.1 (@br2 177 _ _ s480.down.1 (@br2 187 _ _ s379.down.1 s271.down.2.1)))) (@br2 117 _ _ (@br2 94 _ _ (@br2 192 _ _ s541.down.2.1 (@br2 177 _ _ s591.down.2.1 (@br2 202 _ _ s617.down.1 s69.down.1))) (@br2 103 _ _ s525.down.1 (@br2 109 _ _ s233.down.1 (@br2 130 _ _ s205.down.2.1 (@br2 124 _ _ s295.down.1 s250.down.2.1))))) (@br2 124 _ _ s90.down.2.1 (@br2 94 _ _ s391.down.2.1 s353.down.1))))))))))) (@br2 147 _ _ (@br2 121 _ _ (@br2 154 _ _ s441.down.1 (@br2 164 _ _ s351.down.1 (@br2 124 _ _ s491.down.1 (@br2 159 _ _ s335.down.1 s593.down.1)))) (@br2 125 _ _ (@br2 124 _ _ s390.down.1 (@br2 130 _ _ s307.down.2.1 (@br2 94 _ _ s350.down.1 s687.down.2.1))) (@br2 123 _ _ (@br2 116 _ _ s564.down.2.1 (@br2 161 _ _ (@br2 76 _ _ s413.down.2.1 s275.down.1) (@br2 136 _ _ s434.down.2.1 s415.down.1))) (@br2 113 _ _ (@br2 116 _ _ s315.down.1 (@br2 136 _ _ s34.down.1 (@br2 101 _ _ s664.down.1 (@br2 91 _ _ s554.down.1 (@br2 96 _ _ s430.down.1 (@br2 86 _ _ s397.down.1 s143.down.1)))))) (@br2 117 _ _ (@br2 101 _ _ s99.down.1 (@br2 95 _ _ s460.down.1 (@br2 107 _ _ s650.down.2.1 (@br2 167 _ _ (@br2 65 _ _ s360.down.2.1 (@br2 77 _ _ s575.down.1 (@br2 71 _ _ s510.down.1 s500.down.2.1))) (@br2 179 _ _ s639.down.1 s33.down.1))))) (@br2 135 _ _ (@br2 101 _ _ s207.down.2.1 s322.down.1) s662.down.2.1)))))) (@br2 123 _ _ (@br2 122 _ _ (@br2 100 _ _ (@br2 141 _ _ s387.down.2.1 s370.down.1) (@br2 142 _ _ s224.down.2.1 (@br2 112 _ _ (@br2 141 _ _ s313.down.2.1 s300.down.1) (@br2 103 _ _ s504.down.2.1 (@br2 97 _ _ s634.down.2.1 s314.down.1))))) (@br2 157 _ _ (@br2 161 _ _ (@br2 179 _ _ s165.down.1 (@br2 154 _ _ s105.down.2.1 (@br2 149 _ _ s269.down.2.1 s276.down.1))) (@br2 173 _ _ (@br2 135 _ _ s91.down.2.1 (@br2 175 _ _ s103.down.2.1 (@br2 183 _ _ s388.down.1 s622.down.1))) (@br2 149 _ _ s208.down.1 (@br2 179 _ _ (@br2 113 _ _ s337.down.2.1 (@br2 125 _ _ s88.down.2.1 (@br2 107 _ _ s528.down.2.1 s616.down.1))) (@br2 158 _ _ s214.down.2.1 (@br2 170 _ _ s570.down.1 s458.down.2.1)))))) (@br2 142 _ _ (@br2 116 _ _ s16.down.1 (@br2 136 _ _ s560.down.2.1 (@br2 121 _ _ s467.down.1 (@br2 141 _ _ s505.down.1 (@br2 166 _ _ s494.down.1 s618.down.2.1))))) (@br2 132 _ _ (@br2 100 _ _ (@br2 166 _ _ s690.down.2.2.1 s517.down.1) (@br2 94 _ _ (@br2 86 _ _ s550.down.2.2.1 (@br2 146 _ _ s232.down.2.1 s278.down.1)) (@br2 112 _ _ (@br2 166 _ _ s217.down.2.1 (@br2 161 _ _ s498.down.2.1 s405.down.1)) (@br2 121 _ _ s310.down.2.1 s311.down.1)))) (@br2 182 _ _ (@br2 97 _ _ (@br2 154 _ _ s461.down.2.1 (@br2 164 _ _ s273.down.2.1 s65.down.1)) (@br2 107 _ _ (@br2 124 _ _ s691.down.2.2.1 s113.down.1) (@br2 102 _ _ (@br2 104 _ _ s174.down.2.1 s144.down.1) (@br2 112 _ _ (@br2 104 _ _ s678.down.2.1 (@br2 146 _ _ s684.down.2.1 (@br2 174 _ _ s469.down.2.1 s178.down.1))) s664.down.2.1)))) (@br2 187 _ _ (@br2 107 _ _ (@br2 141 _ _ s584.down.2.1 (@br2 116 _ _ s72.down.2.1 (@br2 121 _ _ s686.down.1 s418.down.1))) (@br2 112 _ _ (@br2 95 _ _ s614.down.2.1 (@br2 149 _ _ s255.down.2.1 s62.down.1)) (@br2 102 _ _ s149.down.1 s624.down.2.1))) (@br2 192 _ _ (@br2 107 _ _ (@br2 175 _ _ s463.down.2.1 s520.down.1) (@br2 112 _ _ (@br2 154 _ _ s51.down.2.1 (@br2 159 _ _ s234.down.2.1 (@br2 166 _ _ s113.down.2.1 (@br2 161 _ _ s298.down.1 s659.down.2.1)))) (@br2 163 _ _ s220.down.2.1 s50.down.1))) (@br2 197 _ _ (@br2 112 _ _ (@br2 180 _ _ s309.down.2.1 (@br2 176 _ _ s492.down.2.1 (@br2 184 _ _ s398.down.2.1 s281.down.1))) (@br2 163 _ _ s39.down.2.1 s55.down.1)) (@br2 169 _ _ s256.down.2.1 (@br2 163 _ _ s228.down.2.1 s236.down.1)))))))))) (@br2 135 _ _ (@br2 113 _ _ (@br2 122 _ _ s106.down.2.1 (@br2 167 _ _ s128.down.1 (@br2 182 _ _ s558.down.1 s148.down.1))) (@br2 122 _ _ (@br2 112 _ _ s685.down.2.1 (@br2 103 _ _ s343.down.2.1 s354.down.1)) (@br2 116 _ _ (@br2 112 _ _ (@br2 90 _ _ s170.down.2.1 (@br2 167 _ _ s451.down.2.1 s523.down.1)) (@br2 102 _ _ s486.down.1 (@br2 107 _ _ s679.down.1 s199.down.1))) (@br2 112 _ _ (@br2 101 _ _ (@br2 99 _ _ s587.down.1 (@br2 78 _ _ s655.down.2.1 (@br2 92 _ _ s448.down.2.1 (@br2 85 _ _ s636.down.2.1 s499.down.1)))) (@br2 161 _ _ s114.down.1 (@br2 166 _ _ s533.down.2.1 (@br2 156 _ _ s232.down.1 (@br2 146 _ _ s263.down.1 s655.down.1))))) (@br2 117 _ _ (@br2 176 _ _ s421.down.2.1 (@br2 169 _ _ s414.down.1 (@br2 134 _ _ s357.down.2.1 (@br2 85 _ _ s639.down.2.1 (@br2 92 _ _ (@br2 197 _ _ s164.down.2.1 s80.down.1) s371.down.2.1))))) (@br2 114 _ _ s43.down.1 s44.down.1)))))) (@br2 107 _ _ (@br2 143 _ _ (@br2 121 _ _ (@br2 120 _ _ s136.down.2.1 s42.down.1) (@br2 117 _ _ s440.down.2.1 (@br2 109 _ _ s477.down.1 s690.down.2.1))) (@br2 175 _ _ (@br2 117 _ _ (@br2 91 _ _ s612.down.2.1 (@br2 116 _ _ s329.down.2.1 s449.down.1)) (@br2 129 _ _ (@br2 99 _ _ s354.down.2.1 s359.down.1) (@br2 121 _ _ (@br2 99 _ _ s580.down.2.1 (@br2 105 _ _ s268.down.2.1 s54.down.1)) (@br2 91 _ _ s674.down.2.1 (@br2 136 _ _ s55.down.2.1 (@br2 116 _ _ s481.down.2.1 s156.down.1)))))) (@br2 159 _ _ (@br2 113 _ _ (@br2 91 _ _ s622.down.2.1 (@br2 116 _ _ s692.down.1 s187.down.1)) (@br2 129 _ _ s485.down.2.1 (@br2 121 _ _ (@br2 176 _ _ s552.down.1 s457.down.1) s645.down.2.1))) (@br2 167 _ _ (@br2 129 _ _ (@br2 176 _ _ s304.down.2.1 (@br2 134 _ _ s691.down.2.2.2.1 (@br2 92 _ _ s317.down.2.1 s36.down.1))) (@br2 121 _ _ (@br2 154 _ _ s499.down.2.1 s191.down.1) (@br2 125 _ _ s513.down.1 (@br2 113 _ _ (@br2 99 _ _ s216.down.2.1 s270.down.1) (@br2 117 _ _ s85.down.1 s207.down.1))))) (@br2 171 _ _ (@br2 113 _ _ s385.down.1 (@br2 121 _ _ s421.down.1 (@br2 125 _ _ s560.down.1 (@br2 141 _ _ s407.down.1 s586.down.2.1)))) (@br2 129 _ _ s483.down.1 (@br2 125 _ _ s673.down.1 (@br2 121 _ _ s446.down.1 (@br2 117 _ _ s125.down.1 s86.down.1))))))))) (@br2 143 _ _ (@br2 121 _ _ (@br2 112 _ _ s605.down.1 (@br2 122 _ _ s239.down.2.1 (@br2 102 _ _ s653.down.1 (@br2 117 _ _ s681.down.2.1 s578.down.1)))) (@br2 117 _ _ (@br2 101 _ _ (@br2 99 _ _ s301.down.2.1 s366.down.1) (@br2 116 _ _ (@br2 100 _ _ s341.down.2.1 (@br2 124 _ _ s687.down.1 s129.down.1)) (@br2 81 _ _ s255.down.1 (@br2 86 _ _ (@br2 166 _ _ s479.down.2.1 s133.down.1) (@br2 156 _ _ s596.down.1 (@br2 146 _ _ (@br2 71 _ _ s210.down.2.1 s297.down.1) s590.down.2.1)))))) (@br2 125 _ _ (@br2 110 _ _ s144.down.2.1 (@br2 108 _ _ s77.down.2.1 (@br2 120 _ _ s131.down.2.1 (@br2 114 _ _ s330.down.2.1 (@br2 109 _ _ s583.down.1 s508.down.2.1))))) (@br2 109 _ _ (@br2 122 _ _ (@br2 156 _ _ s108.down.2.1 s168.down.1) (@br2 112 _ _ (@br2 116 _ _ s117.down.2.1 (@br2 91 _ _ s564.down.1 s120.down.1)) (@br2 102 _ _ s152.down.2.1 (@br2 132 _ _ s668.down.1 (@br2 142 _ _ s355.down.1 s236.down.2.1))))) (@br2 116 _ _ s661.down.1 s432.down.1))))) (@br2 159 _ _ (@br2 125 _ _ (@br2 99 _ _ s635.down.1 s425.down.1) (@br2 129 _ _ s577.down.1 (@br2 113 _ _ (@br2 99 _ _ s93.down.1 (@br2 91 _ _ (@br2 167 _ _ s148.down.2.1 s271.down.1) (@br2 103 _ _ s433.down.1 s666.down.2.1))) (@br2 99 _ _ s522.down.1 s28.down.1)))) (@br2 103 _ _ (@br2 167 _ _ (@br2 129 _ _ s490.down.2.1 (@br2 121 _ _ s474.down.1 (@br2 125 _ _ s136.down.1 (@br2 113 _ _ (@br2 99 _ _ s544.down.2.1 s9.down.1) (@br2 195 _ _ s123.down.1 (@br2 85 _ _ s253.down.1 (@br2 74 _ _ (@br2 239 _ _ s681.down.2.2.1 s48.down.1) (@br2 63 _ _ s227.down.1 s627.down.1)))))))) (@br2 171 _ _ (@br2 113 _ _ s3.down.1 (@br2 121 _ _ s519.down.2.1 (@br2 125 _ _ (@br2 157 _ _ s140.down.2.1 (@br2 117 _ _ s556.down.2.1 s566.down.1)) (@br2 117 _ _ (@br2 161 _ _ s72.down.1 (@br2 101 _ _ s658.down.2.1 (@br2 179 _ _ s559.down.1 s403.down.1))) s558.down.2.2.1)))) (@br2 121 _ _ s209.down.2.1 (@br2 125 _ _ s529.down.2.1 (@br2 129 _ _ s66.down.2.1 s184.down.1))))) (@br2 99 _ _ (@br2 167 _ _ (@br2 129 _ _ (@br2 112 _ _ s492.down.1 s604.down.1) (@br2 121 _ _ (@br2 112 _ _ s290.down.2.1 s132.down.1) (@br2 125 _ _ (@br2 97 _ _ s395.down.2.1 (@br2 124 _ _ s686.down.2.1 s374.down.1)) (@br2 117 _ _ (@br2 85 _ _ s493.down.1 (@br2 74 _ _ s598.down.1 (@br2 195 _ _ s344.down.1 (@br2 63 _ _ (@br2 239 _ _ s178.down.2.1 (@br2 250 _ _ s326.down.1 s431.down.1)) s137.down.1)))) (@br2 91 _ _ s651.down.1 (@br2 112 _ _ s550.down.2.1 (@br2 97 _ _ s378.down.2.1 s224.down.1))))))) (@br2 117 _ _ (@br2 95 _ _ s637.down.2.1 s466.down.1) (@br2 121 _ _ s532.down.2.1 s364.down.1))) (@br2 121 _ _ s597.down.1 (@br2 125 _ _ s450.down.2.1 (@br2 117 _ _ (@br2 85 _ _ s471.down.2.1 (@br2 134 _ _ s242.down.2.1 (@br2 141 _ _ s411.down.2.1 s67.down.1))) s147.down.2.1)))))))))))))
private theorem cube_3 : ClosedState (0x40040102000000000000000000000000000000, 0x40000000000000000000000000000000821a00c0000000000000000000000000000000) := (@br2 147 _ _ (@br2 154 _ _ (@br2 176 _ _ (@br2 116 _ _ (@br2 169 _ _ s415.down.2.1 s469.down.1) (@br2 123 _ _ s464.down.2.1 s186.down.1)) (@br2 164 _ _ (@br2 123 _ _ s160.down.2.1 (@br2 186 _ _ s510.down.2.1 s213.down.1)) (@br2 182 _ _ (@br2 167 _ _ s459.down.2.1 s496.down.1) (@br2 167 _ _ (@br2 192 _ _ s467.down.2.1 (@br2 188 _ _ s546.down.1 s620.down.1)) (@br2 143 _ _ s433.down.2.1 s198.down.1))))) (@br2 164 _ _ (@br2 160 _ _ (@br2 100 _ _ s475.down.2.1 (@br2 163 _ _ s428.down.2.1 (@br2 91 _ _ s399.down.2.1 (@br2 73 _ _ s445.down.2.1 s361.down.1)))) (@br2 163 _ _ (@br2 124 _ _ s347.down.2.1 s447.down.1) (@br2 169 _ _ (@br2 100 _ _ s687.down.2.2.1 (@br2 184 _ _ s189.down.2.1 s269.down.1)) (@br2 142 _ _ (@br2 193 _ _ (@br2 82 _ _ s23.down.2.1 (@br2 199 _ _ s466.down.2.1 s406.down.1)) s591.down.1) s453.down.2.1)))) (@br2 169 _ _ (@br2 167 _ _ (@br2 176 _ _ s204.down.1 (@br2 160 _ _ s629.down.1 (@br2 180 _ _ (@br2 195 _ _ s305.down.2.1 (@br2 85 _ _ s644.down.1 s309.down.1)) s672.down.2.1))) (@br2 119 _ _ (@br2 116 _ _ s183.down.2.1 (@br2 102 _ _ s597.down.2.1 (@br2 130 _ _ s52.down.2.1 s119.down.1))) (@br2 143 _ _ (@br2 160 _ _ s620.down.2.1 s39.down.1) (@br2 101 _ _ s656.down.2.1 (@br2 113 _ _ s189.down.1 (@br2 161 _ _ (@br2 116 _ _ s222.down.2.1 (@br2 123 _ _ s192.down.2.1 s11.down.1)) (@br2 149 _ _ (@br2 165 _ _ s339.down.2.1 s254.down.1) s607.down.1))))))) (@br2 119 _ _ (@br2 163 _ _ (@br2 85 _ _ s368.down.2.1 (@br2 99 _ _ s541.down.1 s452.down.1)) (@br2 160 _ _ (@br2 136 _ _ s34.down.2.1 (@br2 190 _ _ s677.down.2.1 s581.down.1)) s45.down.1)) (@br2 124 _ _ (@br2 158 _ _ (@br2 160 _ _ s505.down.2.1 (@br2 157 _ _ s233.down.2.1 s293.down.1)) (@br2 167 _ _ (@br2 160 _ _ s565.down.2.1 (@br2 163 _ _ s435.down.2.1 (@br2 178 _ _ s285.down.2.1 s161.down.1))) (@br2 161 _ _ s533.down.1 (@br2 143 _ _ s278.down.2.1 s221.down.1)))) (@br2 159 _ _ (@br2 176 _ _ (@br2 160 _ _ s665.down.2.1 s670.down.1) (@br2 113 _ _ s689.down.1 (@br2 120 _ _ s346.down.2.1 (@br2 99 _ _ s490.down.1 s426.down.1)))) (@br2 149 _ _ (@br2 157 _ _ (@br2 120 _ _ s549.down.2.2.1 (@br2 113 _ _ s89.down.2.1 s118.down.1)) (@br2 163 _ _ (@br2 120 _ _ s21.down.2.1 (@br2 183 _ _ s679.down.2.1 (@br2 99 _ _ (@br2 204 _ _ s141.down.2.1 s155.down.1) (@br2 85 _ _ s418.down.2.1 s237.down.1)))) (@br2 136 _ _ (@br2 168 _ _ s692.down.2.2.2.1 s112.down.1) (@br2 142 _ _ (@br2 165 _ _ s540.down.2.1 s392.down.1) s643.down.2.1)))) (@br2 174 _ _ (@br2 99 _ _ (@br2 160 _ _ s520.down.2.1 s247.down.1) (@br2 94 _ _ s273.down.1 s417.down.1)) s630.down.1)))))))) (@br2 157 _ _ (@br2 131 _ _ (@br2 113 _ _ s272.down.1 (@br2 120 _ _ s547.down.2.1 (@br2 190 _ _ s451.down.1 s345.down.2.1))) (@br2 141 _ _ (@br2 107 _ _ s387.down.1 s252.down.1) (@br2 123 _ _ (@br2 113 _ _ (@br2 159 _ _ s327.down.2.1 (@br2 167 _ _ s570.down.2.1 s25.down.1)) (@br2 120 _ _ (@br2 107 _ _ s22.down.2.1 (@br2 101 _ _ s352.down.2.1 s400.down.1)) (@br2 169 _ _ (@br2 167 _ _ s553.down.1 s31.down.1) (@br2 134 _ _ (@br2 100 _ _ s406.down.2.1 s126.down.1) (@br2 183 _ _ (@br2 64 _ _ s323.down.1 (@br2 71 _ _ s91.down.1 s534.down.2.1)) (@br2 190 _ _ s465.down.1 s631.down.1)))))) (@br2 129 _ _ (@br2 169 _ _ s283.down.2.1 (@br2 197 _ _ s673.down.2.1 (@br2 183 _ _ s330.down.1 s286.down.1))) (@br2 149 _ _ (@br2 159 _ _ s569.down.2.1 (@br2 111 _ _ (@br2 171 _ _ s370.down.2.1 s266.down.1) (@br2 115 _ _ s509.down.2.1 s107.down.1))) (@br2 125 _ _ (@br2 159 _ _ s670.down.2.1 s287.down.1) (@br2 111 _ _ s680.down.2.2.1 (@br2 115 _ _ s384.down.2.1 (@br2 107 _ _ s509.down.1 s489.down.2.1))))))))) (@br2 131 _ _ (@br2 154 _ _ (@br2 117 _ _ s408.down.1 (@br2 142 _ _ s409.down.1 (@br2 167 _ _ (@br2 82 _ _ s155.down.2.1 (@br2 132 _ _ s372.down.2.1 s175.down.1)) (@br2 132 _ _ s0.down.1 s578.down.2.1)))) (@br2 163 _ _ (@br2 120 _ _ s494.down.2.1 (@br2 190 _ _ s265.down.1 (@br2 197 _ _ s571.down.2.1 (@br2 183 _ _ s231.down.1 s417.down.2.1)))) (@br2 160 _ _ (@br2 159 _ _ s681.down.1 (@br2 153 _ _ s215.down.2.1 (@br2 143 _ _ s179.down.2.1 (@br2 161 _ _ s500.down.1 s504.down.1)))) (@br2 166 _ _ (@br2 149 _ _ s642.down.2.1 (@br2 159 _ _ s209.down.1 (@br2 165 _ _ s688.down.2.2.1 (@br2 143 _ _ s470.down.2.1 (@br2 153 _ _ s547.down.1 s142.down.1))))) (@br2 142 _ _ (@br2 159 _ _ (@br2 113 _ _ s488.down.2.1 s549.down.1) (@br2 165 _ _ s471.down.1 (@br2 161 _ _ s376.down.1 s487.down.2.1))) (@br2 136 _ _ s21.down.1 s73.down.1)))))) (@br2 159 _ _ (@br2 125 _ _ (@br2 152 _ _ s456.down.1 (@br2 107 _ _ s40.down.1 (@br2 132 _ _ s672.down.1 (@br2 102 _ _ s332.down.1 s412.down.2.1)))) (@br2 149 _ _ (@br2 166 _ _ s446.down.2.1 (@br2 163 _ _ s430.down.2.1 (@br2 136 _ _ s684.down.1 (@br2 130 _ _ s383.down.2.1 s66.down.1)))) (@br2 129 _ _ (@br2 176 _ _ s647.down.2.1 (@br2 134 _ _ s303.down.2.1 (@br2 169 _ _ (@br2 71 _ _ s299.down.2.1 s64.down.1) s381.down.1))) (@br2 143 _ _ (@br2 169 _ _ (@br2 167 _ _ s75.down.2.1 s26.down.1) (@br2 176 _ _ s647.down.1 (@br2 134 _ _ s56.down.2.1 (@br2 120 _ _ s678.down.1 (@br2 183 _ _ s294.down.1 s306.down.2.1))))) (@br2 107 _ _ (@br2 163 _ _ s685.down.2.2.1 (@br2 136 _ _ s291.down.2.1 s268.down.1)) (@br2 119 _ _ s226.down.1 (@br2 115 _ _ s288.down.2.1 (@br2 95 _ _ s585.down.2.1 (@br2 111 _ _ s173.down.2.1 s46.down.1))))))))) (@br2 143 _ _ (@br2 169 _ _ (@br2 122 _ _ s399.down.1 (@br2 167 _ _ (@br2 152 _ _ s154.down.2.1 (@br2 112 _ _ s559.down.2.1 s56.down.1)) (@br2 112 _ _ (@br2 123 _ _ s527.down.2.1 (@br2 95 _ _ s376.down.2.1 s108.down.1)) (@br2 102 _ _ (@br2 177 _ _ s554.down.2.1 (@br2 182 _ _ s379.down.2.1 (@br2 152 _ _ s409.down.2.1 (@br2 187 _ _ s427.down.1 s447.down.2.1)))) (@br2 152 _ _ (@br2 82 _ _ s167.down.2.1 (@br2 97 _ _ s68.down.2.1 s1.down.1)) (@br2 142 _ _ s290.down.1 s519.down.1)))))) (@br2 166 _ _ (@br2 176 _ _ (@br2 154 _ _ s82.down.2.1 s131.down.1) (@br2 183 _ _ (@br2 64 _ _ s292.down.2.1 s262.down.1) (@br2 190 _ _ s162.down.1 (@br2 141 _ _ s571.down.1 s301.down.1)))) (@br2 154 _ _ (@br2 112 _ _ s603.down.2.1 (@br2 107 _ _ s27.down.1 (@br2 117 _ _ s358.down.1 (@br2 167 _ _ s437.down.1 s393.down.1)))) (@br2 163 _ _ (@br2 120 _ _ s348.down.2.1 (@br2 134 _ _ s84.down.1 (@br2 141 _ _ s183.down.1 (@br2 85 _ _ s593.down.2.1 s160.down.1)))) (@br2 160 _ _ (@br2 167 _ _ s6.down.1 (@br2 175 _ _ s222.down.1 (@br2 171 _ _ s555.down.1 (@br2 161 _ _ s680.down.2.1 s248.down.1)))) (@br2 130 _ _ s53.down.1 (@br2 142 _ _ (@br2 164 _ _ s342.down.1 (@br2 167 _ _ s583.down.2.1 s608.down.1)) s603.down.1))))))) (@br2 153 _ _ (@br2 119 _ _ (@br2 163 _ _ (@br2 134 _ _ s146.down.2.1 (@br2 169 _ _ s449.down.2.1 s395.down.1)) (@br2 167 _ _ (@br2 169 _ _ s539.down.2.1 (@br2 154 _ _ s350.down.2.1 s68.down.1)) (@br2 175 _ _ (@br2 177 _ _ s203.down.2.1 (@br2 182 _ _ s59.down.2.1 s174.down.1)) (@br2 171 _ _ (@br2 169 _ _ s444.down.2.1 s377.down.1) (@br2 160 _ _ s286.down.2.1 (@br2 169 _ _ s312.down.2.1 s398.down.1)))))) (@br2 163 _ _ (@br2 95 _ _ (@br2 109 _ _ s237.down.2.1 (@br2 99 _ _ s567.down.2.1 s192.down.1)) (@br2 111 _ _ s640.down.2.1 (@br2 115 _ _ s496.down.2.1 (@br2 107 _ _ s229.down.1 s94.down.1)))) (@br2 167 _ _ (@br2 107 _ _ s495.down.1 (@br2 111 _ _ s396.down.1 (@br2 99 _ _ (@br2 154 _ _ s604.down.2.1 (@br2 169 _ _ s553.down.2.1 (@br2 175 _ _ s425.down.2.1 s455.down.1))) (@br2 154 _ _ s501.down.2.1 s543.down.1)))) (@br2 115 _ _ (@br2 175 _ _ s666.down.1 s20.down.1) (@br2 107 _ _ (@br2 175 _ _ s478.down.1 s535.down.1) s336.down.1))))) (@br2 141 _ _ (@br2 163 _ _ (@br2 107 _ _ (@br2 109 _ _ s49.down.2.1 (@br2 164 _ _ s308.down.2.1 s243.down.1)) (@br2 95 _ _ (@br2 122 _ _ s133.down.2.1 (@br2 167 _ _ s397.down.2.1 s416.down.1)) (@br2 103 _ _ s476.down.2.1 (@br2 123 _ _ s473.down.2.1 (@br2 99 _ _ s331.down.1 s537.down.2.1))))) (@br2 175 _ _ (@br2 119 _ _ s12.down.1 (@br2 123 _ _ s89.down.1 (@br2 171 _ _ s37.down.2.1 (@br2 167 _ _ (@br2 99 _ _ s110.down.1 s521.down.2.1) s619.down.2.1)))) (@br2 171 _ _ (@br2 119 _ _ s438.down.1 (@br2 107 _ _ s563.down.2.1 s260.down.1)) (@br2 167 _ _ (@br2 169 _ _ s7.down.1 (@br2 166 _ _ (@br2 119 _ _ s223.down.2.1 s303.down.1) (@br2 160 _ _ (@br2 119 _ _ s493.down.2.1 s440.down.1) (@br2 130 _ _ s486.down.2.1 (@br2 142 _ _ s122.down.1 s652.down.1))))) (@br2 119 _ _ s488.down.1 s635.down.2.1))))) (@br2 149 _ _ (@br2 123 _ _ (@br2 166 _ _ s88.down.1 (@br2 142 _ _ (@br2 167 _ _ s383.down.1 s404.down.1) (@br2 154 _ _ (@br2 117 _ _ s172.down.2.1 s219.down.1) (@br2 130 _ _ s187.down.2.1 (@br2 169 _ _ (@br2 167 _ _ s366.down.2.1 (@br2 117 _ _ s289.down.2.1 s172.down.1)) (@br2 112 _ _ s568.down.1 s668.down.2.1)))))) (@br2 115 _ _ (@br2 171 _ _ (@br2 122 _ _ s45.down.2.1 (@br2 167 _ _ s318.down.2.1 s220.down.1)) (@br2 167 _ _ (@br2 165 _ _ s402.down.2.1 (@br2 189 _ _ s441.down.2.1 (@br2 129 _ _ s270.down.2.1 (@br2 195 _ _ s534.down.1 s632.down.2.1)))) (@br2 163 _ _ (@br2 122 _ _ s221.down.2.1 s75.down.1) s10.down.1))) (@br2 111 _ _ (@br2 171 _ _ (@br2 158 _ _ s135.down.2.1 (@br2 200 _ _ s33.down.2.1 (@br2 186 _ _ s605.down.2.1 s676.down.2.1))) (@br2 167 _ _ (@br2 99 _ _ s551.down.1 (@br2 163 _ _ s454.down.2.1 s413.down.1)) (@br2 163 _ _ (@br2 117 _ _ s599.down.2.1 (@br2 122 _ _ s157.down.2.1 (@br2 152 _ _ s404.down.2.1 (@br2 112 _ _ s643.down.1 s611.down.1)))) (@br2 175 _ _ (@br2 83 _ _ s137.down.2.1 s4.down.1) s24.down.2.1)))) (@br2 119 _ _ (@br2 171 _ _ (@br2 203 _ _ s182.down.2.1 s205.down.1) (@br2 163 _ _ (@br2 99 _ _ s575.down.2.1 s428.down.1) (@br2 187 _ _ s501.down.1 (@br2 167 _ _ s594.down.1 s631.down.2.1)))) (@br2 163 _ _ (@br2 95 _ _ (@br2 82 _ _ s134.down.2.1 (@br2 192 _ _ s382.down.2.1 s177.down.1)) (@br2 99 _ _ (@br2 167 _ _ s675.down.2.1 (@br2 183 _ _ s455.down.2.1 (@br2 103 _ _ s682.down.2.2.1 (@br2 175 _ _ s576.down.2.1 s15.down.1)))) s633.down.1)) (@br2 167 _ _ (@br2 99 _ _ (@br2 169 _ _ s472.down.2.1 (@br2 166 _ _ s595.down.2.1 (@br2 154 _ _ s562.down.2.1 s35.down.1))) s663.down.2.1) s538.down.1)))))) (@br2 163 _ _ (@br2 183 _ _ s38.down.1 (@br2 169 _ _ s320.down.1 (@br2 85 _ _ s598.down.2.1 (@br2 99 _ _ (@br2 211 _ _ s326.down.2.1 (@br2 190 _ _ s683.down.2.1 (@br2 218 _ _ s606.down.2.1 (@br2 204 _ _ s250.down.1 s555.down.2.1)))) (@br2 134 _ _ s170.down.1 s485.down.1))))) (@br2 119 _ _ s385.down.2.1 (@br2 123 _ _ s436.down.1 (@br2 167 _ _ s360.down.1 s530.down.2.1))))))))))))
private theorem cube_4 : ClosedState (0x2040040100080000000000000000000000000000, 0x40000000000000000000000000000000821a00c2000000000000000000000000000000) := (@br2 131 _ _ (@br2 113 _ _ (@br2 154 _ _ s621.down.1 (@br2 109 _ _ s513.down.2.1 s241.down.1)) (@br2 155 _ _ (@br2 154 _ _ s364.down.2.1 s127.down.1) (@br2 120 _ _ (@br2 154 _ _ s111.down.2.1 s101.down.1) (@br2 85 _ _ (@br2 190 _ _ s388.down.2.1 s324.down.1) (@br2 78 _ _ s58.down.1 s656.down.1))))) (@br2 135 _ _ (@br2 166 _ _ s320.down.2.1 (@br2 116 _ _ s590.down.1 (@br2 156 _ _ s693.down.2.1 s87.down.1))) (@br2 147 _ _ (@br2 116 _ _ s49.down.1 (@br2 111 _ _ s484.down.1 (@br2 181 _ _ s569.down.1 (@br2 171 _ _ s422.down.1 s47.down.1)))) (@br2 125 _ _ (@br2 154 _ _ s667.down.1 (@br2 168 _ _ s690.down.1 (@br2 182 _ _ s634.down.1 (@br2 98 _ _ s514.down.2.1 s180.down.1)))) (@br2 149 _ _ (@br2 156 _ _ s526.down.1 (@br2 116 _ _ (@br2 180 _ _ s592.down.2.1 (@br2 168 _ _ s251.down.2.1 s74.down.1)) (@br2 166 _ _ (@br2 113 _ _ s114.down.2.1 (@br2 169 _ _ s36.down.2.1 s78.down.1)) (@br2 146 _ _ s511.down.1 (@br2 111 _ _ s234.down.1 s163.down.1))))) (@br2 129 _ _ (@br2 166 _ _ (@br2 167 _ _ s561.down.2.1 (@br2 179 _ _ s422.down.2.1 s279.down.1)) (@br2 156 _ _ s423.down.1 (@br2 111 _ _ s190.down.1 (@br2 116 _ _ (@br2 191 _ _ s465.down.2.1 s203.down.1) s373.down.1)))) (@br2 113 _ _ s117.down.1 (@br2 169 _ _ s682.down.2.1 (@br2 97 _ _ s618.down.1 (@br2 105 _ _ s572.down.2.1 s214.down.1))))))))))

end Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro c hc hav
  have hn : ¬ Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.Goal 279 c := Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.not_goal hav
  rcases hc with ⟨F, hF, hq⟩
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = false := hq (127, false) (by decide)
    have h9 : c 151 = true := hq (151, true) (by decide)
    have h10 : c 117 = false := hq (117, false) (by decide)
    have h11 : c 109 = true := hq (109, true) (by decide)
    have h12 : c 157 = false := hq (157, false) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.cube_0 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h1) h3) h6) h9) h11) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h0) h2) h4) h5) h7) h8) h10) h12)
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = false := hq (127, false) (by decide)
    have h9 : c 151 = true := hq (151, true) (by decide)
    have h10 : c 117 = false := hq (117, false) (by decide)
    have h11 : c 109 = false := hq (109, false) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.cube_1 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h1) h3) h6) h9) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h0) h2) h4) h5) h7) h8) h10) h11)
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = false := hq (127, false) (by decide)
    have h9 : c 151 = false := hq (151, false) (by decide)
    have h10 : c 145 = true := hq (145, true) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.cube_2 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h1) h3) h6) h10) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h0) h2) h4) h5) h7) h8) h9)
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = false := hq (127, false) (by decide)
    have h9 : c 151 = false := hq (151, false) (by decide)
    have h10 : c 145 = false := hq (145, false) (by decide)
    have h11 : c 121 = true := hq (121, true) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.cube_3 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h1) h3) h6) h11) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h0) h2) h4) h5) h7) h8) h9) h10)
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = false := hq (127, false) (by decide)
    have h9 : c 151 = false := hq (151, false) (by decide)
    have h10 : c 145 = false := hq (145, false) (by decide)
    have h11 : c 121 = false := hq (121, false) (by decide)
    have h12 : c 115 = true := hq (115, true) (by decide)
    have h13 : c 157 = true := hq (157, true) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.cube_4 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h1) h3) h6) h12) h13) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.fact_zero h0) h2) h4) h5) h7) h8) h9) h10) h11)
  exact False.elim ((List.not_mem_nil hF))

import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1

namespace Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3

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
        have haux : ∀ k, (lo <<< k) - lo < 2 ^ ((280 * n' + 1) + k) := fun k => by
          rw [Nat.shiftLeft_eq, Nat.pow_add]
          exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_right hlo_small (Nat.two_pow_pos k))
        have heq : 280 * (n' + 1) = (280 * n' + 1) + 279 := by omega
        rw [heq]
        exact haux 279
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
    subst hm; exact Nat.le_refl _
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [deadPrefix]; have := ih hmn; split <;> omega
    · have hme : m = n + 1 := by omega
      exact hme ▸ Nat.le_refl _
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

private def s0 := R 7 [T 17 0x17667c3a89d19633c548d115f324748688db176304658c908f19233e5ed6769cb595f15f62d3528226a34c2f633cc18d34243c8b5a92608dd17a16a2ecc90d336459c5858b2c6af857cc113e33c649d28e85a8d1192534a08558db17626a36d9b2d64fc5855f474b18648db0af89d14a608b51a23253520ab69ae2a22f24e4748a4b4e1ba33d5f2d69a8b28e91b28289a9510b6244af8d92ae3bd410ef4454f 113 0x10002002048005 121 0x11d50d4061] (by decide +kernel)
private def s1 := R 7 [T 14 0x16b1566f85fa223a426a6f89a9d21461d23245c8d12d4c696944451d2556c29e888e914726e929d628e4dc17e33ca79d626a54cc344474a960c30bf2ba30c67aa6494bba964c45ac2223d5692c24c55353c2965ad850688bf54d610e51be3ac54cb595f2cc5fae617ebf8618a3062aea5f4b0aa6a7a824f41ca54d5b074aa63954f51d1b 112 0x4804010801 107 0x44144350185141] (by decide +kernel)
private def s2 := R 7 [T 18 0x3954318e0a494a304d116659414b2d24e565127272a094d63c2daa791f26ebb8bd98915b32a53d2714f5b469ad6728639be0588b95ac889ca524e946c282544a69a23946393929234ca18bb8cb31ea59ee15d292a787291d55c6382dce50f723a4f8c74dc31c9a8b70a31ee2dc9a91d63d273ec16e4e4fb0608d150ca5a3e0df63cada4e7783445e93946c4d4688bd50d0703045c9cab598f1be3bd0f 97 0x20020280000401 109 0x400010410d0069059] (by decide +kernel)
private def s3 := R 7 [T 14 0x5591b23e3ec33474846c8f88f2c42d4c50df16a668f525423c8d93e3c52b0b08ab2a627cad0e90e9254c51e23653505889950c6f86f9092d41cc20c7d8b54dca98ab2b43c4cb0bf1628d9a218a2d4568a98c31266f8cd05598a12751c9a95a334e90a49531a67d92b2dc162668d146cc7 103 0x808802004001 94 0x202086c3b6a2c8041] (by decide +kernel)
private def s4 := R 7 [T 17 0x29a5ac8695e9b9571372ae6793f0afa2226e2a657c2ca5656c57d732ce5554d1413129c95719687854d973125eca895f13350c9ca3e0a71512be568d153457ca38cf18ea1854ca195f4dc9f8cf4441728f90f18e65a060ad1a25cd1f21e52c959ee15315e51ca31531a24ad572f64cc16e234af2669b8b39732567b8c714133d1b 109 0x20020088001 107 0x8401004114b4018d733] (by decide +kernel)
private def s5 := R 7 [T 18 0x869412ae29a8791f1d61728189286fa3e1d28795614d34a58d0f30c4dcab8eb0ad8e518655c5d8c72fa32c5ba9a4d4a0a3e163534a093543cdb07a9b62823d45cc7aa9a5550f1d629a52d031c6b583445ca9a4d4a09de08b296818ef1d634c40c758a79a62ecb710f1de47ca58e930c21ebb88790d30ac0887ac63d4db0bb8a6a9e3d50f1d65586d94f38d5f 107 0x480080220001 112 0x8208a1a00c209] (by decide +kernel)
private def s6 := R 7 [T 14 0x55aee57ca994126652ca39a231c6186194733430c9599e11a1762664fcc70ab18e51a9a2a62daa593349465c77863aa2181534aa9512da52d5f1512965b4bdaa62a22354746c2cc54c958a9a36418ab17e5b8678c90bb27e57c8e94127cbd9471a709b27cbd8de89f2f6418ab31d430c716b1a231c4d93f534a39414e4db 122 0x10210045 107 0x4114350584531] (by decide +kernel)
private def s7 := R 7 [T 12 0x2dd5b29a504a89550b32aa4f55f034cd126acc8af8df2d6c586fae6a38a398331613ec787295e0d159c9a89eabaafa8617a1a92f662caea8630c9a9a21a272a9e28e62c33450cd157c344c5a9ea58588c317e1625e8668bf18672827abd95d50c6985f9366897106896b28e2154314353cb1ace0b153cb38bf4d50f 85 0x20028080100000001 99 0x204000514740df516411] (by decide +kernel)
private def s8 := R 7 [T 13 0x17b2d62bc558d350c2ca5054f1414c48e96352c2ae5185595e37d3b17b1962ce2bab291d1674d4475711352e2c18b88e966c494a08d31891d24748f2aeafa961d259c324d11651d272a860cb2ae5ece50b92d22a4649a24d53b49c2a237c9b96960c60ca79372ae54460d4b5940c353ca598d60caba6a5c434ea7957296af858cbdaba55ca895f4ed2b 103 0x800a02000401 109 0x411d4379549] (by decide +kernel)
private def s9 := R 7 [T 17 0x18f0d75bcb39472be15e5cc5f8b88eb19763cb59832a66786b8cd1722fcb99de086a865ccbc9313bd7709999ab78df0ef17337d5f09e9ae37c5fa8e8d83345c9792e65bcb39de286a38d73ec54c7195f1531c62ce56cb926217a28e4e4b59966b9f69f81d6a391b2be634df17e4fd03 128 0x2000100400401 112 0x24825b9cd609] (by decide +kernel)
private def s10 := R 7 [T 15 0x59c59cdb0d919a20638c6dabe1b6a886d8e32a42c4d31360d118671818cd12ba30c38d5f0c12a40a72be27c5892a688bf1b2334d336c38c51c7194f34c34c6daa27595e9b85f94b0a928634cdb06d98f50caf9513ac24a5b4869c63ac2346d8e350d570bf2d62866da8e40c17e699030e929671a9e26ccf 124 0x204024011 111 0x11434019413] (by decide +kernel)
private def s11 := R 7 [T 16 0x788b91d231c5b85b8f11d2af8a698317354c5246c9511d22a6544a68e959d5f37c68ca599714e2dc59469ace3465444999714e31c5ecb72ceaf8d18a5b26bb831d7533e65c7485356159d531a718e326bb8ae9633265ed670c92dd8353c17231ca894d33ac08a6a92a38a4859cfb2e66ccaf8a62a2644c4977674a78b38aeaee2f65dd4f2555715f28e64571 117 0x2200200801 107 0x5115b72db4125] (by decide +kernel)
private def s12 := R 7 [T 13 0x40c5b8ab0a6aa62cc819962be53c41d1d11d15e5588196e63851d0313b2c29f89d863a9ea985353b28e54c9f89f95731cb73340ad16e578cd40c5986991d31cc90cb29a29e2b69d90703f99a3246594d51c9ba062cc29e50d1b26e41cc730c50c618cb2364eccf0678cb53c9f91d0c916a24465a7619e53cb08cb49d35 123 0x800a021 104 0x821a04d2afa9] (by decide +kernel)
private def s13 := R 7 [T 14 0x10e28659cb712629c599370cb9a726e4d956166619be1861ec37d3712e09767cb70ba9be59c9b95b16e5591e2b64dd5f0829371d2c087496720ab485d4cd20aa094953c12e61cc98ab0b696260c8297523c53a8612560cba9051d295874874ad2504a4a9e0b729c95ace1431d2494b5ace2868289b4dccf 117 0x10000240200881 95 0x4041043501d5161401,T 0 0x0 109 0x1320020080001 112 0x825b9ed209,T 0 0x0 128 0x80004002400401 112 0x184825b84d209] (by decide +kernel)
private def s14 := R 7 [T 13 0x8e96e6983149f1472f627cb6a621431a654c8713e8e8af1530a32bc574a9a620a316634d4713754d1d2dc16e694b68ad0b721c4d8af4c429a694bc96b53c9b8af474ab31c15353cb691d31c15250c4d961116958a68959614dcb384da8e818b3095a9e16f29aa7aa66396e6682bccd09907e2c45485445ba9e4dcad0449a72e6a796a12a664408a9334c71962fcc3 125 0x2002809 103 0x1043409b557f1] (by decide +kernel)
private def s15 := R 7 [T 14 0xd32a236cd106dac2608b58db2f4624c50c118abe8c947419e5e8a88ef34457ca795137416a5249d3254116f29229e55a6a0bd1d2848eb23a2aa64a9a16a28c534a093527a5b426a5a8a35bc9d06995f16e3045e8dd18a8e8a7a825349a9565853f 115 0x800816001 113 0x415550d406101] (by decide +kernel)
private def s16 := R 7 [T 12 0x84942244dd056a925a4848568f21412a65347da925a4913345f432ca69ea5c8658dd3c411a34c9a8b71468185198e07916e4d452a921036249a93f2e49530414b424a48a48b71a42895a114296849492941411445294614a4254b2d42365f45b8d2524950ad0d21822d4a52e4d1 103 0x808802000401 94 0x2086c1348648041,T 2 0x77927 91 0x808802002010001 88 0x20821b0cda2b209041,T 0 0x0 128 0x4002400401 112 0x80080184825b8cd209] (by decide +kernel)
private def s17 := R 7 [T 17 0x3ec4ecd32361125e464849cd32e55d0b797a3245f864a8e27c5b46298609d94d2d662a9e05798a5b4c9a9e3349ea8e18aa199e0cf53ccd9671512b6554ae8d34eca19472be5c8a385bd3b0cb2de2e5472f450ccf23c50d610c916251c2b69d98657d3740c4dc59d1b1565986795f2b662ca38ab0b931629a5756f4ed3f 107 0x800a0210001 99 0x9043409a55f421] (by decide +kernel)
private def s18 := R 7 [T 14 0x50cdf0e94dc146a3886aae35c5a4749574dc55d3f3ec51c9b93f4ac4e45682b5691328049c9a22d22ac9c8d73944e4869ba7b84dd2b1ee758b989b94714a4e46b8c324a5f8df46c32c758df1a23a4608e51ba4fd071812d233e6458915b2e69ca1e13f0bf2e68d8d28ad3dd892123acf1 88 0x40000004004010000000001 94 0x400010412096c1348240041] (by decide +kernel)
private def s19 := R 7 [T 16 0x56ca194d2fa5bd470c71430c12ad034dcab850c7d9392d4639574fc50c56ca49572867da6616e156a183ed9f54440cd395b2a63f8a88818c3196a1ad22a24e4b5065a86ab82d232d4334a624aba9a50416ec4aa699a3e26629a4f4cb8d356cab85f85c48294d3529b8bf0b72ae8f97f2e659d8954d0f060a6e33c2ad4327e2fc87abe15b2aa8f93d3dc34e15c53abe28261c594aaa862a25c4a0abe5a8a99674cd1b 111 0x8008022001 107 0x8401004114b4018d523] (by decide +kernel)
private def s20 := R 7 [T 15 0x28d4d0cd50c30ca396b4e4314648e519a09c8993146691eb0857c6f98a334648bd274504ae96b31e2ce63cab9352ba58d5f2e463c2f4ef1be5585dcb89de37c5f93d2be0ef534a49512ae32a56cb297757d730bb9de37cafa862beb18c78b1abeb5a6e0c95746f96b282a38628b918e334538c914119a4c4b69772c6af89f0b91472826285397a334ef52d07 109 0x20020280101 112 0x22a23a80d20b] (by decide +kernel)
private def s21 := R 7 [T 13 0xd31de30c678d11f42c86998923c4fcb30cf13f1ba648678d14143246c8f2b38a88414a96a42cc2cca96642a5891b22da6746e992a582a5a905293a2a58909b14e344468a513a3747199214a31cd94f42642ac7199d1ac54c31cab12638d6704c94a364264b52cc38c618ab23cbf 112 0x6005010009 98 0xc63869031842009] (by decide +kernel)
private def s22 := R 7 [T 13 0x7c9a92f25a4d109994f2fc6d895324264b49ba3124d4395511a234c2fe59c82b02af8624b495757cc1859cc91a23657120ab68b6a9ea981e44489912a2d4d11ca12a2d42ce2dc9e8b15b43493a64afa0d326a4f4d116a26a57ca78a7ada6c84c9693756104c8b52b440cbf1660a50feaf89b26a34cd10691124e42cc993945a4658b31222d49c899374c7 115 0xc00a02005 112 0x218a5a00c601] (by decide +kernel)
private def s23 := R 7 [T 15 0x51d031864ec30c6793b32c276818b31868d831c678d750c54c498a399e8d851cc719e6584a8a32dc52c8192b2762a252ca39493321355d55314731ccb0658bf1ae2cd470b357c2d2a49712aa6793b0c52e257ca8aa62a62ccb746c28c4997316627e4dd5355c19e8d8cb12b2dd613dcdd 94 0x101100400000001 96 0x821b04d3ab3001] (by decide +kernel)
private def s24 := R 7 [T 15 0x18a3446c8b399236c36cb70d116914d59cc51511a6438a695134e5f8d902a5993442cc9b967324c88d918aa58db44453ca88c49911b2324a4a9a292b59822be59435264482aba594ada8e16b5e54f05fcb3b12ae95b2caa586c84518231454a9a2be1f6b595b5242d630d3716b53c3143258b534a495b5a4e90d3b0629a56ca79694cc3a4b49a636a599960db26c21c6d98a1b65b9350db544df 99 0xc088020010001 112 0x40010800218a1a00c703,T 0 0x0 117 0x10000200202901 103 0x40001055047401a41651] (by decide +kernel)
private def s25 := R 7 [T 13 0xa19510afa8e4c52b29e196b385594f2be538af94f2dc1423a457468ab64f4aa94f0d3306b3a8e5f85995e0cd1d24f4aa8b293d2ba5ed4315663c16a74cd32660f629c2f8ab50cc1ace1565fa8e2e614351cab3465ac5b85594d16e61a9e6385e8c71ca0b397a534b8a8e4f8688699272a26ecbd1ca9d82fd4721c17ea38728c72665ac9da9e5585e8e52dcd7 117 0x201280801 103 0x40001043409f51741] (by decide +kernel)
private def s26 := R 7 [T 12 0x7ba3a12a989631d635c29e474d90eb23a688c11a635c9f08193721e5189397e1d69e82cc4a92721e759ee12b23617265a4e1c63654f07d93934c6c8e34c43651d10321e5a41f44a9992646c9393ac870eb06092528269a4e13734c4e8cb1c69887ba3a2e49f54c13917298927169474d31ca1f66c8a98b91032722547b98e7587592735d47 119 0x800a0201 85 0x410d0269049041041,T 6 0x50ca88d9146958d3 103 0x808802080001 94 0x202086c3b6aac8041] (by decide +kernel)
private def s27 := R 8 [T 15 0x1d2434394c30e51a22cc2ccab0e51923a48693f50ccb0a39a23949a8e921a6988e9430e94d49f931069ad24d4b28bf16533474a8e958af9252221512225855f2ca1ca4356b1961115a4b0aa6a78294508d11ca1051d2b49513e5530d94754307499f1fc2ac5f98e2a2684c49712d4166828e92561f2344b896216631cd197eb48d951c19aa99374c43447c8e52e2574658a395f19a2c4b30be8c916ea98a995d51cbf50418e344589771ca17130ab4b12a39414f51b 112 0x4804010001 107 0x4104350195541] (by decide +kernel)
private def s28 := R 7 [T 16 0x6389f5ac13e5c89108d97e31c31c9b93e66abe0ab2d624d8116b126b4831c698bb27a5586992616a4cc65a9266aa609331c728499a618e578638fb3342e466996a38e097b16b2ca58c5f9552962e4488554b531c668a957c44457d475b416a638a4a6e9a8bd8c7544c3 116 0x8000400403101 107 0x4114b4018c561] (by decide +kernel)
private def s29 := R 7 [T 13 0x55c928b094f50488853cb0a82444495ad2fc30a55d712d2624a4816e55cb1524649894d4212b09490c535e61d4f504324a08a51ba315115d429e5556b1415d4294cb9a329e3129aac21a21a2c599728253d113dc2c25b4869354fc4449a9de26a525970cf931192b597516b2eaa3a3ea581be425492c2544648e14d42a42d4c7444e9 101 0x100002402008004001 113 0x10510d027111] (by decide +kernel)
private def s30 := R 7 [T 15 0x34d39132628d11b2324748528bd1392f2688d90b997b2ce5acad162254e943453c61d430bb58cb595f0c50d32c44a9d2b082c4c89be2d6364cb0953a4f114128615f1920444f9d2302504cc9622fd8703145a9651de58d674e46f89717712ea18544619bea38b0aae4a9722c6176594789711925045aad628c26cdf02645d9722b4628c93a4588a350cab 117 0x2204200801 99 0x5114b72db412501,T 4 0x16b2b66f93f 112 0x1000200004004811001 115 0x100924d157401841] (by decide +kernel)
private def s31 := R 7 [T 15 0x83a6a15677843c3391e2ace51ee3c493a860993123a4b49de0c13bc32c699ca1ee59a3e12729255c4ba8687aa616b192a987ba925749aa6e1ca2cc4f859a0e2be54c2b6a995f4dcef4cc47c8395f11d19a5a4ef31c5b4a7857d4912754cb30b72225b45e54f2720d326e2dc7f06d2c41fca50b73059f14f6349996919a728a49392a62a25754f31d1b 97 0x20020280004001 107 0x41043401a4565] (by decide +kernel)
private def s32 := R 7 [T 14 0x2ba53cd30b93ac2ac6e99633c4dc559be19634c5b8cf1564585d8af15634c5f8cf1be264810d319633ca94ac2ac588a792b26e5a85799a19a5d8bf19e0b934c5d8bf19e6b8cb3e429c558538a9334648dd15e29a29cd31762665b85c9ae8189596529a54d3f 112 0x204004810011 109 0x410d2061041] (by decide +kernel)
private def s33 := R 7 [T 15 0x57d712822ee20a60c598cf4dd89057ca796d4f4c189b987334df1ca14e75a221be69c2d26f8d91ca33d871652a257482a6ea18678bf0d31b2c190508326666a9a10561cad8a8aee9c84dcd31822441764cc933343ac5f99226e679d21a633c9e95516656c5347497b4dcdb 124 0x200204004811 112 0x800008a3a40ca09] (by decide +kernel)
private def s34 := R 7 [T 13 0xaa9690d2688b517a31459c5a93d364608688689be3a46c8c514f14e65cc388dace1be9b94758cb90bf0a53445a8c48793045e82f4d12e4628518ae9712aa5b54b0df2b6304b697159c2e46297e6ca4e04d8992d4594b6969282529b212b14a5c4b49b234cbd0bf29659c6f9ca3dc2e4e90bf25640c5298a9885d45f967344718df11b17e5d4b39b22ce5bc698b7a5651c9b93f3a51d 85 0x1000020028080400000001 91 0x1000001043409a45241041,T 0 0x0 112 0x24404010081 115 0x1041157401841] (by decide +kernel)
private def s35 := R 7 [T 11 0xab16a63a861f614d2fcafaaa19f1fc5a86695131c6ca86a385a4a49795b41723245aad2698c69990c318ebc87498b5a55f28618e3345faa2a78a88a98b32dcc48b98b330651d5f0c71b2a1ace0c596630d5f0b32ce5b8748bf19a69831d492ce575430b71672d6574b195750c9a8679a67d8a190554d37 111 0x8088022001 107 0x1455534059d565,T 0 0x0 107 0x80880201201 88 0x821b04da09209049] (by decide +kernel)
private def s36 := R 7 [T 15 0x1ba2fc13628c7aade27c5f8cf2d42d46e89d2bc5d8b70619ee2c4a58bf14d2ca5743249c96a27a2dd6b0f7495672f41865dcf717e2c4a594127a4941867b8d327abd89296d27ab889e94d2e215e314c58b12eeb4ace1471663d4b184529ab3a726885ccb2a9e58c9384dcb789f28cb99433dc53c9ba0a29ea58c4a7a1a236e51c62aba2caa796b59ce5 107 0x4080480200021 109 0x1410d6161045] (by decide +kernel)
private def s37 := R 7 [T 14 0x1731836151f1652d22dd4310d30aad8778e30579b626636cef1c6cb9430ef2d650d7f15d2ea614b2ae633a1b260c86ad25955b4c45cc6996b0ef584ad9434744c436d852fe1b641466ae632e5fc819733bc3dca58ef56c2ea655531732cacca86bb82dcdb0b540c36cdf0bf1872ee6d94b3bd8b0ae9de62cbf877a865cd63 112 0x8001004024010001 115 0x11041143401841] (by decide +kernel)
private def s38 := R 7 [T 14 0xc50b52ec32462a0615529258cd11b2324609c61d260c5d47498356c778ad8bb59c29e5388287497517a28e58ab647c9b34c53cad91f1de9989c8638bb156889251d2719c214e156478146baa064f48293624a1763dcd347c5ecc190527a778b308f1827198613915a4c8751f2384648b3a9a24a535330648c1534e33d438c584928f747cdb 115 0x40000800902001 117 0x10550d00611,T 0 0x0 109 0x1120020280001 112 0x20084a21a80d209] (by decide +kernel)
private def s39 := R 7 [T 15 0xc4ada4d469ace55c0d157c9e8b4ada34d6729e8d83145a93559c59d5727218959d4d2361c623c574c397319630c30c9a9c634d6f50c334728d126a474df0b4a8617eab9390bf23a6f8cb86face8dabe2360df5a4a0a865349a8614e54e54f3dc2ae50c474df3dd371671570c793e37d432b64dceb1433dd27 128 0x20020400405 112 0x80a21a80d209,T 3 0x37c688bb 99 0x9009022000001 105 0x10410d00714d85] (by decide +kernel)
private def s40 := R 7 [T 14 0x27a3dd892dc53d6d1a6544624ba85dcc096729ea99370b51765945eafa9c85b93355d5f0d9206644af9710b69955247c8b89b23242f4b895f2dd570c099531255d0d2a62a636cc70528ad29e688b51b218157c6798a478b74e417565467aae2c24e4a8ace56c59c67aa62ea59d5f0cf53cdf05f8cf55c272b3aa652c33d4f32c5249c94b41d35 115 0xc00802005 112 0x48218a5b04c601,T 4 0x1531ca618fb 111 0x100000800a021001 109 0x410d0269459] (by decide +kernel)
private def s41 := R 7 [T 15 0xae9532c2524584aea965e454c54d932fe2a6b0a9e74828cc71723c5570b9166658b09531e2a68a89612ae534a49530a89572554f37c26a29e59ccbaf618a4d45a4138bf34d532e613530ca78d752c2bc5594f4acaf8639353ace902fcb39d25345aa563aca31532be30cdf4dc29e9594b1d60e954c759962dc28e53d2b37d27 103 0x808802100001 94 0x28208ec3b482c8041] (by decide +kernel)
private def s42 := R 7 [T 16 0xb18f715b53d390e13a4928a78e91c2a98a88bdaee5c49e95314b2b65ec3bca8aca0c5295530c0ab62ea4f4a557d4f02ccb515211e2cc9d1ca61826cb51ca38cd304d96a638a514b136648599552c659c9e8a797752cd10e9314e10e11512b6bb8a8ae216a2ec7193327a58ca7abe6b8bb9712b65f4a58ad96553c1bab28c1ad2384998998e15c5534c511 115 0x10800806001 121 0x2412550d4461] (by decide +kernel)
private def s43 := R 7 [T 15 0x16b47c92861cae96b604b892556c37c544d124a594b5ace23e5ec778f72ae61cae88f8eb1675b419e26c699a230c6faeeb48b69773b2a885fcb79671ee6f8679a230cae8d3605431772c61b6778b19771deb38b39773dd3906895d3bc818f71a6a586d82ee6f9571deb3ad2574a6a662ca5d45ace916b764a688285d1b535273499a9a1723bc5f8f72d633cc2aea2fa5ace95a41d2284b3aea17e2f54d05bb6a6157d4e54f 112 0x200004024011001 115 0x124114b401841] (by decide +kernel)
private def s44 := R 7 [T 13 0x18e2be4f4b68b693d345531ca2a257d490748c154c1922d46caa62a259c3655329454c7d3442cca097109f54c364b28fa294c70a796754c871472a65042dca19530bf1b59f0a5634639ca9384d94f05a9415e4648cf83989b14a5aa9216a2fc3498518a304d93441b2a48b189b54cb310e14f54c5987d90e4cc5b98e8e8524a395115f13d17e54478aba266a4a9e49cd10cf2ccaf 111 0x80480a0001 97 0x10410d0069159421] (by decide +kernel)
private def s45 := R 7 [T 13 0x56c7895d2921929a8998f13bc46ca598e0e55343bca1aca5c4605354dc4cc8d9be2e614f34e888e952c1923c4bdacaa1a4e24e34ca59ee14d24e504989724dd0f0998c3a86838648bf49c2c2594a0a4e4ac99a9e24e3dc7d91b55c176aba1e09aa1e49d431f658c27250d650b0a9e62d4d2925c49ea561be55c29a4aa9e99870cc0a4e37d1b2dd83 117 0x200202801 85 0x410410410410d0069059440001] (by decide +kernel)
private def s46 := R 7 [T 14 0x2ac4e9622365a88d9392865e841c999272ac8d98a11b2f42687b14d16614e878f724e46c999562665045e8b326a4acb72e42fc4f8b724e789a60e51662945883d97a2fa69ca693e5c8748bf46c2fc7489f54c27c2ccae9622f4f132c2825c9270b92fc8785faa614343c939564dcd9 117 0x400200202801 99 0x40000041043401a41751b,T 3 0x5247d91f 103 0x808802000011 94 0x202086c3b7aac8041] (by decide +kernel)
private def s47 := R 7 [T 13 0x5b431c55a86135604a09692e4156a199aa989f07b8c72ac4fad630634c9a9510b950c50ca89325354705acb90bf1ee5285f9a72e66695618ea386393d1a62365accd27d5f0951ee2225893d0ad182668af33c11b2b63dca3936af8a39a617e3dcb5a6a544c3 111 0x100008008062001 107 0x4114b4018c761] (by decide +kernel)
private def s48 := R 7 [T 13 0x18a2a255d35286618ab13b13517a4e4af19a4c4b71351962ec334b70a88c540c4a89f16d34458535166618b79532f50f11d15e26e43c21cc189a932a798629e4c4bd021c60a3a26a2f4c353cb38af2ac0e92d24e54f15e5599a6382d68d93753c5c5570d351c878639033341a6335374eccf 110 0x10014048001 107 0x101043409b5577] (by decide +kernel)
private def s49 := R 7 [T 13 0x1470af59c29c9591b63c46c4b8b71ea0fc3a58f0a316e3a4af38c1ea2746496e106518b5a223a48d8b395b5356f08d9c6122634cc8b52d23247aa86af87494d27216946c888bb8a0abea18b4a72236a683783f15657d6b2ec3a42f53934d4f04c8e92725354f0a329cc3 112 0x204004030001 103 0x111043501841111] (by decide +kernel)
private def s50 := R 7 [T 14 0x23e0b1296478b30cd0b53a42e85a9328f98613e65824c25c9f18114a55a9e1562cd6b0d997757437423ce91af32d4f1bc2ce56cb8aba5ac3a458a9e4f49905c4af136b691d1322d6bb82ace91624f466a9e5a85d4c8a9e4f5410b127a334648a30a319a559a20a326c5b428c66a9e4dc9591e2968f8b31ea6198e18615f50c9593d2ce638cb14147cb7 112 0x8004024030001 103 0x41143401941151] (by decide +kernel)
private def s51 := R 7 [T 14 0x1ca1cd371562a626e729351b60e53129b8a794354c7b4443145e8b913a136424ad8a9aaa53d4d0f91b69284d8cf2de53c9a9534e429c6b89f29e33c57a86518c587d14f3145093109b93e57ca78cf15ea193209b93a6b8a99ca17e9a84d8af36cdf05c89d2a6a78a98b92fcb715b29e15614b4dca98ab2d4f918a4d4e9 97 0x1020020084008001 113 0x1451d416105,T 5 0x13e2cd490fb2769a93f 88 0x4044010000080009 94 0x2086c1b48248641] (by decide +kernel)
private def s52 := R 7 [T 14 0x40cb595716f1a61a6d285f4abaee5acb8aa22deafab62ee2ee628b797734c5bc8faa20b95dcef063ba63dc5dcb79634e55f52c2c457427cde95616263b3233e5dcde9a92c6b0867cd495763ce09ad262574b1afa37a2ba59cf75bc5d4344529831ca375612d29c8ae93962d43 122 0x4010010241 112 0x8a6825b04d209] (by decide +kernel)
private def s53 := R 7 [T 17 0x8d9570cd12e34c4e46e8971e22ac8d95e2a646ccf0c49092d24e4c8a865cc4e5675bc46cab8e357cf702b44c95b3dc75a8619e2ae2acf71d65ecafa4a1d65b8c116f2be2be3ad2540c2bc61c608e333d1b4dc30e9b9472563ec8197e15f3dc758fb35c55c6b9532063ed3f05c8e311eaf8cf17e1ba2fcab92b4fd0708696f2a6ab855a0e4e50f 94 0x1000000100100400000001 100 0x4100004104825b04d209001] (by decide +kernel)
private def s54 := R 7 [T 13 0x13a7491116650c648d917a14650c5b98a0a993d2bec48812225c8bd0b718a6c8fa16d28e3984696d3dc4f96509b8c74e47b89f14d2625b4a1acabc85b9470ba2367b89f147286b2aba4c85dd430ef54c31c5f8b755cb384f8c09954e4b2abe2be2dd3715d51ca70bd19a2dcaf95715b2864f4274a491b57c3355741c6389a8bb9752e2594ef0cd3145ba6e157166a993743cc3 109 0x30020280101 112 0x22821a00d20b] (by decide +kernel)
private def s55 := R 7 [T 16 0x1ba2f4818345271f64dc474df29e24e3eca78dd5056710326e11a474a0a4e5f8838cb29e9e83946f1071f69a89b3a43241ec4f893967504d13dc1ae41ca7a3a2a2c493928259441c818f212728641c818eb31ca09332544dc55caa989282938d720e40d751271ae26e8197e1274ac999033a49e834cad97a3a49a9031ca1a6504a796524e688c73dd5f 91 0x800a02000400001 97 0x10000010000410d0269449041] (by decide +kernel)
private def s56 := R 7 [T 14 0x14117551c474a087ba8e4c8a79512862a218a2bc63a8617a759460f62ee585433dc5f9751610b914f2a599312a5a2226e56c4c4aa94129e585531531564349e89e8f751cada8619a4f52b37c4aca58688bd1be284ba8c5444a08f949461429656cb51f243466aa61d64aca5a8e29e554a3a3a0b7aa2424d096a16ab090d4d4e9 97 0x24020080408001 101 0x10411d006105041] (by decide +kernel)
private def s57 := R 7 [T 14 0xaf93f2de55ca9aba5ac6f8b08cb1ae618b58e516e1d232cb59914ac1c632cbe9d15747297156c4fc6b8e31cab0b022ce37cadac650c57cbb96b1692c26055353c1c11b45e9711ca584aeb02186594b78b3aa6b18758cb2d60e554cab9be2c255d5d1534941423152b30d7709c9862ce3956b2ee2c2af82eec397b2fab48aab025855353d11 112 0x40004004810001 115 0x124d157401a41] (by decide +kernel)
private def s58 := R 7 [T 11 0xa73ac2da61ceb31cab85399730e31c2c6618d12baab9de23a3443254f3dc4c4b194f0f728c888df1d29b853cb19f69f87d853d4d1be77a6627237c7486f8e96042ac23c4b8df30d8b055c998c72b4c30648c73341caab8c7166619be3a56d0cd14226e34d1129a59c6f8e958c59c5094d0cd1869c8688c91a66f8668df192a18e953d0f 113 0x100002002028001 112 0x20821a00d209] (by decide +kernel)
private def s59 := R 7 [T 17 0xa59531be1a23bc6c8e314f55c5b8588f71b26f85d4c885daf2568c53a4fb0434a493718e2e4a99d63bc718f155c524c48c8aae28e524ab8d93ec524ab9533dcdf05c96555c2fc6887516f2f4ef1be38d391652f238c1d638d49167624c895d1895e4ad14907a2f2524af8fe2ac8d1892ba5e4c53a44e4ab9830bc949234e93052b06f8e93ed3f 128 0x4400411 109 0x10452d8769049,T 3 0x1532861b64fcd3 111 0x100081080a0003 91 0x611c7401843000401] (by decide +kernel)
private def s60 := R 7 [T 18 0x2e659caf80f6166378fe1acd58c34dc2ac4f94f2cea397e0b30b927a68a6e5783953729e54cb705fa9e49cb994314f24e324cb0e51a29b99e1a230c2ce5bc7a8b91a657c668bb2d4928c32fc5b8378c31672fc5ba4e53c1432d4f914a344868cd33ce3036475ace928c313d1a238c1b2928d11865f82655d06c97e2e5250bf30c574a68912a21f22949ead26895e9b82e4628d14dc5f8cb1c61b228d7333cdb 112 0x204024010001 107 0x504350594111] (by decide +kernel)
private def s61 := R 7 [T 12 0x33d8f06692619a5b8c92fabb8bd95b2e650cdb5342b45b8fb08d19e36c698b72ce9c84ac679672dc3346d9de7482dd891a220a59d511052ce779be1b61b633cf70db2fab3a86a98698cf16e30c50c619b623650c9c8ae9552f2749ee1b130c30cdf1a25e52b0639562dc618db40d5f 117 0x8000000004200200881 107 0xc401104d15b4018c121] (by decide +kernel)
private def s62 := R 7 [T 16 0x26c8716e27c6195f16d2ce9d83f85b93b28c4ecbe98b4cc2c4b527450caa859c66a8e2ce3353b2865558911f2cea083ca621832be59d4716b2c69d94f13b2c6aaad20a36c4b4aa25c8528b71312ce47c5d4b3a862dcad0afa0e20c4ec5cada60c2f91f1a62dca89a213a2d45c8a51511726694e28630c9a95114a658af93f26a2dcbf0cd20e534a197526cab 100 0x4044030000801 94 0x8000208ec1358ad8021] (by decide +kernel)
private def s63 := R 7 [T 14 0xa895d2dc574618d12fd37062a6e51cd70a395d2beb393737c59c2bead8b595759c9ba2227a2beb3a362dc504a396916f2be73c324c490a2bed189b57433a35d6f5ed430af2de5eccb0bb94b5744dd7b1a91926245056959d4d069ace1c6a1a720b71a6b393737cf7 109 0x1020020280001 112 0x20086a21a88f209] (by decide +kernel)
private def s64 := R 7 [T 13 0x14d1572e68f95b36c14d43d530a6a1ea39f634c2aaa9a7e1b61862d4bb0ad21a658fb50c0af5346f9f629a4e4db0d350cafa6e143292295371eea58524c594b2e24dd471375342eaa487b85296a32d6914d604b8aa61a6afa560a728654c6d8cf5342f2674baa8656d410d357d1b 119 0x80080221 107 0x8401004114b4018c521,T 1 0x11b 94 0x101100402002001 96 0x821b04d30b3041] (by decide +kernel)
private def s65 := R 7 [T 14 0x5f85f95f19a5e8658bf29e5b8b495f2862cc2baa195f2964b824d4f2fccf46c16e8d8cb5bc1d614b25d1b27e40ccf11b27e40cb721e5ad610a3179141534439962b651c68ca38a353d1b093947334679d61d6a58a79310a799a33d3b40cab05d8bf4ec68849ca1a360a32ed3b33d370ab19e2dc8383346ba3620d4327e4dc8798e14f2825ac5999a29e17e5e8ae9272accb10f26e638938b734553 114 0x1001404201 97 0x410d026945d001] (by decide +kernel)
private def s66 := R 7 [T 14 0x17e3342a622cbf13e1a4b70b72cc534b88b328c818668bf1365ec959d20932347c84e8d14746245f89d21a4f84389f16e4d55332c17a2d4689461be2649a9092fc28c6f8cb3342345a8c526a7498616717a35c8490f24a1312e45490918a748aaa9a4690505490918a7484695326a474619be5f9b63123e4ae8cb29a3a54b 112 0x8024004010081 115 0x241157401841] (by decide +kernel)
private def s67 := R 7 [T 11 0x1532ba5b49f8649532beb38a8a7a2b627aafafe17e5042e25ed3d1eeaf8498c956ca98594b195f5e4b697f52d2509515f2fc2f2ad9ee644a086f84497b322ae9532fe5056716d28259cb89372a2a5a2217e0ad1826f8255892fe5392516a648568950c926a5a98618637c8892533ce9 113 0x102402008801 112 0x80200823a00c209] (by decide +kernel)
private def s68 := R 7 [T 14 0x648a91823a45e8cc89b1ae1be528912ac1623445e8c15f46e98b27430c2455f1ca0c957c5f9d60c517e29c4d992394688c12ae6f82fc589d6244e94dc2ec51859cad89f67c2ca5ed793024e55f17e7582c55f27e2fce51512b657c9c96715b2cecf8a6b1a2b659c5594655cdf2e42d63e8a71a230ce3 109 0x1220020480001 112 0x825b94d209] (by decide +kernel)
private def s69 := R 7 [T 12 0x1a632c34c6583c8a92b4f11091521e22a4691092f234c1e4df1e24086f8d31e24c86f8f11091727195a2121a45c8991222a430c77838ca346c8f93f3c4a50bc95214a5c9ea6884387914208120e84889344179344fb1962aa32ceb26410e5c48f8d73ec838cb2a4dd 91 0x800000000808802000000001 88 0x821b04da1930d1c1] (by decide +kernel)
private def s70 := R 7 [T 13 0x54caf8cf0c71772ae3447199e1672aabb96e2aea98c0abea185f8678933342e2335530cd57d671d2a48bb8b38cd1d2af83a5692923355353c2ce5dcaba8610aa49b60cf1a636d4d0cf12627c6d8d350c54c678db55c36ca99be0a7aee5b8748cd33c2aa5f4cc9a2574db46d37 119 0x80880221 107 0x11455534059c121] (by decide +kernel)
private def s71 := R 7 [T 18 0x58cb70b396e27d6b05acd318ebd96f0de21cc394b28653cb1a8e2de434b19571624149e8b1a96618758af33c52cab8b195e31cdb0b693516d27d6b0b59575cc31cb693526c9e8d117e38cdb09aa6e4347199e1b65b4c096351d3f16b29e4746d817a8e94f5ace30e9272494eb15f19e36c75a8652cf7 107 0x80080220001 112 0x228a9a82c209] (by decide +kernel)
private def s72 := R 7 [T 11 0x16e34d5f15730e57d4315f4e450c658bf1b236c698cf0bf19e68a8e19e4442d4829de37c1922d4df19e3955f0df1ee46c3249d21aa3a5613a2be59474a1a15a1b25289d16a2b6574b58b316a6485287d15a2d4679a2a9859d432ad0f 124 0x400000004004011 92 0x80a08ada02c60908421] (by decide +kernel)
private def s73 := R 7 [T 12 0x26e16124a3a54f54c2fcc59532c24dd7309b91f0b08d2a78a791f2ad5334c0d11d29b9a6414638f915313118e3a4d351d5b0b58bf54d630c71f243444456c8890554c1ea34553504d309f0f91ca2f55316e434eb141222678b58ab2b60cd344729d6a3a8623e4dca99732f658c11e5ed47282584888b08d11be3150550cc3 112 0x4804810001 101 0x10510d006145041] (by decide +kernel)
private def s74 := R 7 [T 17 0x1ee699511de24e3bd4302445098e334568d31e23245c8d10bf2963dc9f57c3dc6b9271a29d8498a50d719a3445a9926781fc0d8bf1a221c478ad2245c9868d85a8a18b92d210e3dca58cd57c9f0871ee52c294cd09f94f524448c91725a56b2ac5a45c8a68d13353b0cd33c334a48b930d07 94 0x101100400080001 81 0x410d82690498108401] (by decide +kernel)
private def s75 := R 7 [T 15 0x50cb38b392a56cbd3722aa59cada76256d38baae22b659c519561672dc59cab23d9f0d91d21723a5d10991723a49d0c315628c5b966131574264baa4a26a59cd1186504c92fc14eb98538b73069596763c1925b468a5655468d672e656d5f 117 0x10000240280801 103 0x10001043509f51741] (by decide +kernel)
private def s76 := R 7 [T 15 0x5a4b8b16604a196f2da5dca58b49652daa78c58cf3025acbb8c0a9ea68665610b096554cbb86994b1763bcdb0ab33c2ac69ad69c8bb9952fa5aca8991302684b8961534272be9652ba64434d6129a33c64a8626e2ac545532c26f8628b53a535 112 0x6004010801 115 0x11451df50d841] (by decide +kernel)
private def s77 := R 7 [T 14 0x1532fa5844ed3723626e4c48d969212588ab8959072364dc81947276b4902628a393f2a6504b08519692ae585510c489210242961095102162aea9a629720a9a6e2ce2dd3b27e5c8ad3c44c49593727651c54ca393b1fc2dca8989276ab99a29a4fcab90314d1562629594727ea98b695126a34d3b0c526a9b8a886d46cc9 109 0x20220084005 112 0x821b04d209] (by decide +kernel)
private def s78 := R 7 [T 13 0x524a589114d31a16ea49691e4294b591116e2ae6056714d5449905f8951b6888a5a0e32ca915114b2a25342fcba8b71b6dc95229e5349a9515e45ec698afa96545990db524d10db2ae2ea524828f717e36c5496e2968385f8db32cbd0b4a9e544a587d8b71b6a49ba296534a8853ca894d2a5a902f4a911263cafa961b6a695126ac48624b895f52c55cdb524c1 115 0x2000000c08802001 112 0x40000000218a1a00c713] (by decide +kernel)
private def s79 := R 7 [T 12 0x5e43a59b0e956c5d94b1921a237ccc8cb18a324a50b79b5534cd94708f1792ce3a4ab5dc292ca8749561c6585715b417ea48c9604d71771472b6b682eab78ef524c08828e92eabc96153cc30c0992624bc878a92292b09d60e95acab85e54b3221c6ba8e956c1c65bd4b1d2604baada3025b45ecab94d3a54f1413121d4ca8324e31e25bd711892ea2b4bd59d09 115 0xc800812001 121 0x10550d4061] (by decide +kernel)
private def s80 := R 7 [T 13 0x2dc538ab23c5047491157c29c4aca196b3062ac60c8f14e5ba9e18623c5aca094f46c6390d14f21a57cab27c4dcc194314749412a5c8cd1922c4e9222678344c48c351c51ce914b28e50511147494bf17129250428e5e54928219a2ee5b4e917e59d510b12ceae96a0b72e4414c91a229e5248894728658ad21692f2a78af91d52488941634df 105 0x240200880001 107 0x41043501d5161] (by decide +kernel)
private def s81 := R 7 [T 16 0xad96f2aa5848f9472be0c71a634465b060a526a608d09692fa688ad97aba8ad91f2fa2beb08d90af9691f658d612b6688bd36d090b495f4dc65871aaa17a3146c8992125d45f8cb2bead8afac28e8788c517e32ca38db3d4644b09690bf2c260d792aa3142948491d3ec5e4aa8c532d4f1751371e26d9ae1552824d4a796109d56ca314732ce1 115 0x8004800802011 116 0x2020ae1a8ac21] (by decide +kernel)
private def s82 := R 7 [T 15 0xe914660cab1de09b2ac448d10ab2e427cc509b1732ce53983324df0a710629e3d468a865cccb96714d286ad97b14326e3d4778a72ac3363bcb995b11e748a099a28c9b31c156b384d8ab3a416a748df3343a46f96269818e4da865ec698a18b13ac45983066a864449c94d1d2ad8a1ad65b8b98518cd50ccf 112 0x8004004830001 97 0x11455d0061041011] (by decide +kernel)
private def s83 := R 7 [T 15 0x6184994330630c6f1c31a22949f17f2ae50c5b8a18a732caf0ab96e444302ae8b52e6424498c33a55f18b04f45791a324989b62dc6197218a3345b8c343420c598c331c61c36c61ae6a99be18937cab8545252ae3a50d0b72e42cc6989f1b66397e1251d2868538d114a6386f925222344528b52e4cf 112 0x8006004010001 113 0x4055455d416545] (by decide +kernel)
private def s84 := R 7 [T 15 0x5c4a897a59431cc91f23843e4ad8b199359470a7216b2962fcb1a1a3c4639960b1192628e137c06daa234c628e156c5e4988a7ace5954b49429e32cc50f554432ce15ac384c48cb5841c21fd6b2d2594bb9950d398e18a86ab65853915b37d410c72ea292b08df47429e31d6b2c26245ac64ac61372ea5855b1752c2b19be29e0bab2a5b50d2c231d5b1672fa585634e535 115 0x810802005 121 0x402011550d4561,T 4 0x15b534888df 119 0x100080880221 107 0x1455534059c121] (by decide +kernel)
private def s85 := R 7 [T 14 0x29230454d370b494d34ca5a8e55ccf17e16b53c9b85a8a31830e2b4a8e176ab8b69633222fcc18c69715d451ca19d217126ecf96931ab38b899a8d9be3642ae6f83347d9be33d471570a396e34d1b4dcdb11b18754c186af8c18c313a2da5d4b4aa6a385c5532faab9be153236ab82925b4fb1be3451b51ccf14d2ae3a457cdf4dceb 124 0x6044011 107 0x1451534059d161] (by decide +kernel)
private def s86 := R 7 [T 11 0x13631d411111d25d4aba6a14b31a31d832e21431d2c1a3a29628631ca5b06a083a46f8b7aaec18ab4d4c3059d832faa18ba9be3a42ce6345f97506895a3954b594b8a2228646c2c65d4ae9674454b5044ac2ea959832e6ab94b4d4cf 113 0x2402008801 112 0x820020821a00c209] (by decide +kernel)
private def s87 := R 7 [T 13 0x1652aa29e58c6b97538a21a5545bcb590d53c9eb421752d6a79772c6b285ecb5a9e5b4b18b5aeebe8b98aea865d4c28a7ad6caad21955a4ba955185595310ca9652faae8b29756143685a8cd2ea2ba4e9f2c085fcb594b59453d7d16b65551 112 0x8004004030011 115 0x20000000817d557701841] (by decide +kernel)
private def s88 := R 7 [T 13 0x5254346c878544ab11b21e618a3865aa630c88ada6682dca3a5646ca59432a657c19a8d8cb33c2be8d8a9a3e43c54c9ca8661a9e18632c678618cb19e19e32c50cc31257b0c319e2fca395f05c87132c4c95f54c7f0b69532be618cf3122fc6d05b94330c9149c2dc6795f13930d31 114 0x1001014201 105 0x10410d006995d5] (by decide +kernel)
private def s89 := R 7 [T 16 0xaf2860b713723650cc315e7498e18e50c4fca39d26689f9961820a197327a5bcad2aa638bb30c468a994729a524cd039ac624c6195e678d10639574d45a4a0a8654420cb716d1372ae9a9432945b4a894333455c5b95e6f851d6d0c35ec9a8638df50cd9 124 0x80004004013 105 0x11452d41675585,T 2 0xa8893 124 0x80084004011 105 0x11452d41775585] (by decide +kernel)
private def s90 := R 7 [T 19 0x2da594674cc9a92ce06e8b153cca9a31be61d5319e57cb59675d4b69654e459cd387296533265d8317557cb58828cdaea5945946b9873dd6d0a9a0a60c2d6619651ae7b8c3aeac5ac258c65c5ac7185ad371ae65ca35d46647c9392c438c5e9c91926a47c8cb59c2a65d8eb1365acaf8cf1a635c618e33dd81 112 0x2044004810001 115 0x2000000001245157401841] (by decide +kernel)
private def s91 := R 7 [T 14 0x1869bae64ac256695732aa594c19772fe63d43151286ad85cd435ac4acb48c91835ec33c6d8ae9692ca56cb590f18c2646d8fea18b597323650d5111b0db17e334b913a46833cb918e77a8e3065cc9985944695a265432ea1795744ad652a251c434c6a924cce917326e69cc597d53412b3065ccc36c45f59511a11a5cd6b4e55f 117 0x8000000000204200881 107 0x8401004914b4018c121] (by decide +kernel)
private def s92 := R 7 [T 13 0x1ae3bccb2223a44441ca678ef32c748c58a0ab636c718b38e32acb708f0a599e3bccb06dad62a64acaaa72534b096e17262ca9a223a5b11fc1562e4a9961444534749f217a34c648e521a604b8a6a2c234c9c8869be2dd416341922e4db1562cc2ac599be2bc15629c438cd54cef0ab1c6434cf05c9b633cd70bd1413242cc971565b8b7877aa64345594d51ca3 112 0x804004030001 72 0x2a8aba80c2080000040001,T 8 0x10726647c4689388d25632c3f95338c31cdf 102 0x1011004000041 84 0x2000821b04da192090491] (by decide +kernel)
private def s93 := R 7 [T 14 0x56c2ce35cc5aeeb095f0748bf1c6b086f8e362c34c71afe56c2e56d05f9a638c2fcdb59d5315f1611ae3a57715d17a585815341862ec3a4b39c6a995f53c27c5b95f186a1859c9b8958a726e748b39bea994f1961c654c9b8c0ab653d4d1692ea5344f95f50d05 112 0x24004010001 115 0x1249157405a55,T 10 0x37cb59492960b92c6324df1823bca694b51c37d3f 128 0x4400413 109 0x10452d8669049] (by decide +kernel)
private def s94 := R 7 [T 14 0x9b86b8c11968392713d2b64dca19ee3ec1722ac8d8a0a4e4dceb1a63c42866b8f11a67b8ab93923a0af2d4a794141c5a51b26e4cce30e31b2304fb59c2364dc50c6299230c659d614f266759a62364cc83937102728f1047a0e34cd90ab9433dc186af8c08cb0af16eb3979286c4a0e4cc30d3738c1b2889f63055d 94 0x8100101400000001 104 0x20084a21a80d20921,T 7 0x13534a5cca085fabe1a2ab8d7 109 0x120028080101 112 0x821a04d289] (by decide +kernel)
private def s95 := R 7 [T 14 0xc73ac31c5f866824c3d94e628bd12e10e1ecc71372fceb106a98638928e92227599e14728c9e94b067946758678bf0cf3ad111471f254c9b8a38f94ad250bf2566f95614150c929351250cd1ee59cada8624a9584952b11150c9f0828f74ac13e5dcba96728c82a8655aa624a286888e933cbb 112 0x4804010081 89 0x10411d006105041101,T 3 0x57cb3903 109 0x1000020028080101 112 0x2823a84da89] (by decide +kernel)
private def s96 := R 7 [T 14 0xb496550cbd93f2560cf32e4d5431aeaf85ecc1a223a49c96b53c2ba4146c9aead89caee0bf5cc2ee5acd31525b4fb17f12e6586d9ae1861d2818d327ea78b98aba9e9e8af8bcaae958668a31ca3a4438d315f1466ba861ae12b26ac49be2561aead86ba9e88835d5b2562d6a78728bb38aaa9d20a712e2c4eb0cb3a472857d4737c9a8748a335d43664b9 124 0x204004811 112 0x2000800200088a3a40ca09] (by decide +kernel)
private def s97 := R 7 [T 13 0xa72b631c3a4ef1ee16b0c6b185595f31ea18c78a19925ad5333c50cbd8318bd98f50ca999ea3831e6795f0df18e6fd4750c9f05098b37e30ebb8e587f14eaf98f0f62ad430648cb5d432c559ee29257d6754cb70a3ada0e92cea99de544931470f714ea195f1472bea88bf0aa89f2ae5f88f2dcc3 117 0x4000200200881 105 0x15556d41630585] (by decide +kernel)
private def s98 := R 7 [T 14 0x7b8cf0d136cc1868abe1ae3456b1b51716742d69b9632ae57d8b0b5ad2624b8ae626e0df1a29bad658d910bda6e5bcb59632beb08585372de3bcab95f56c37c6895f2d6b3a9a29a374b28778df5dc36d832fe33c6186baae15d604ab8628c317a988aeb1241459d6157d4316b1ae55c55d4d0bb97f3bcab8c350d51 112 0x4064010001 115 0x55241143401841] (by decide +kernel)
private def s99 := R 7 [T 14 0xb0af60e95ed9b34e2eaaf85bc5faf61463ed5b2964cd7702fc718d31be469822b45885694a16e294bd059c5f94b3bc5694a1a62dcb134414b26d890d11692a656af615aaf992848325a932a234344a517a183322519751622c25544685918a74b022ce3147494b5dc0b76a49b15517a294728c52d2688e962ce1 115 0x8010800806001 117 0x4412550d44611,T 8 0x16b4dc37cb585b8cf17e688e911630d39 109 0x1000020024088009 115 0x20110924d157401841] (by decide +kernel)
private def s100 := R 7 [T 14 0x2e4699be43834c6887d1726f9562dc494cf0a7a4a444ab8ce9b52925a4a097d50c950a7941444ab9252fc624b497114f504254a08a536a344608f5524ab8594a790e302524c492aa1aea0c11ea2e467aea06f73c5a4c490a31d430df1a250557171445670688b95d453ca09672e288837c8713f2de5b8c350cf714122218b624a090d4954b 113 0x100002402008801 112 0x800020821a00c219,T 3 0x2ce20a36d43 112 0x9024004010081 115 0x41157401841] (by decide +kernel)
private def s101 := R 7 [T 13 0x14d17a689de3146996d086a6a29a524ef18a5282ac59d8916757c7d8ef29ea687498929a9aa12282434534a090d2dab38a090d2b64d88894129a598628e93bc2dc749c67085853514f2de0a3275611c6a694121a2d6889ae1be2a688a620aa94f444cc8df2743bcab14f1765946994d38d1d 115 0x100800806001 121 0x414550d4461] (by decide +kernel)
private def s102 := R 7 [T 17 0x1d23045c8788f726645824e4d4e918a304668cb37c7a8f10e919a34c34c8112a758fb4ac2ba504839352923dcdf19a3746b9661a650c54c6fa4e2c25f5350a11563ec7b9071be568c11e22944e8b51ea334c7028ea4899212628c11726f8a48d73d47d841d492c23044c9ba21275a060d70d7234629d23c4818609ea334a9 88 0x4044010000000001 91 0x1043609a41243209,T 6 0xb38f526e4fcb6943 112 0xa00004004811001 115 0x20100924d157401841] (by decide +kernel)
private def s103 := R 7 [T 14 0xa594f14f51cb298d2d213957cb596929e0d95b4b4a8ecc8c586f8b54f4196395670b31865dc759b55a4b2a8e1651c23bc699794fd5d0c355c1d6c1870a062be38533186a78b695d2f22ce55d7152cc7037c77ad2594b694b51c2d2b695d2e2ab8b69811693026655d1be3065babe0afad22beb88b8ada9985fd713a2595871715ad670c09695745a56553d53 115 0x2c00a02001 113 0x2000000010450d006301,T 3 0xe31b61b638d2b 123 0x1008088023 107 0x411534058c121] (by decide +kernel)
private def s104 := R 7 [T 15 0xa588787193d5ec62ad618e2e4594f105f9332dcfb1c63ac3ec659de3dc51c9f8e343d570af9532b6594f10d315b2ca9f9f63bc718b29692ae3bceb1ee1c6878a98c91532ca9f90f40d2514727e55c878f70cd1722c44c96e132698d9191196324878f73147795f37c0c9132a38bd40d43 128 0x101400401 112 0x2000024827b1cd609,T 4 0x2f5310cf1566693b 110 0x2010014048001 107 0x1043409b5577] (by decide +kernel)
private def s105 := R 7 [T 13 0x36259cb287baba4cc20a59d9d10a5d474ad205d63c5b97d066b426e4beada2fa29472aca1b22f45f85d1cd36a5b4b39855d4186c79a12fa5ace95a54f0b2b324ac5b4c3b1e59c59c3d4da9675d4b6850c46b6a5dcb6afaa781eaca9675b4ba96556d3916d0c35a459c81aca4cc5f55d624ab971 112 0x8000004024011001 115 0x6d24114b401841] (by decide +kernel)
private def s106 := R 7 [T 13 0x16725640c9992754c61947054a9a14659cba8a9322a1863a0e11e658bf0a914214228c4ab065d45f99146c17e548c72e4cf09517e2564fc998c895151ca313f099172a3a0e12a3024fca79555d440c4fb222ed4304993554c3dc5fa8e658c789f146254a48bf46cd3 94 0x101100402000001 96 0x821b04d30b3941] (by decide +kernel)
private def s107 := R 7 [T 17 0x19630c4396b08731d5326a13530e524b799e54c5ac30ca9a566394b53c2a6524b5a9e8d82bc60a56a18639632922cc9a8932a699829e6195331c2ee5ac98a5654c6393533d570b498e2a4a193527258c5b4c094916e302524d318250d1d067a5650d3151c262578c10b59864cca9827cc516e8e93131d3705c95353c22cd28d308b2a667a629f82c2638cb30c8e859943186b58598930d34ac9aa8e4fd27 128 0x400405 107 0x41043511b75f7] (by decide +kernel)
private def s108 := R 7 [T 12 0x2ad2b2660b71569589da7e19aa98c70548c91162cc6396e15d14e8e96d18e4d4c7956839a62d60ab2546eaba61c5393b29e1314ac9da1e6784c4b28ab9272a29b8679722ca534c2ac230e56d6f156958558811762d4548d34d42d42d53515726e534a8a5629a3353331cc3 128 0x400501 101 0x411d037d57d41,T 8 0x55a224e45e9571969a95f 97 0x500030020080040001 82 0x8629680318840000001] (by decide +kernel)
private def s109 := R 7 [T 13 0x15d2caa794315d167604989892a252c67c30cb29461a2bd8eb16acc97219a2d65cd672624f4a78c32963023aa2f5692a25749ab6a1a23dcbd85dd4f5acc18b2ae652c53cc3664c706ed432ac58ccb3361865745dd4f5ec2aa6149e97553d6b16b52d6f1432ce30c5d4c18cd27a59d4f13d2ce52cef0b52c6394988cd27a5445dd6737c2ac6194b3dd53 112 0x8004005030001 115 0x8175557501841] (by decide +kernel)
private def s110 := R 7 [T 18 0x9b4c48e9771862ccb1ae65fc19e658b359c6b84c98334e54d5b40d470558d72622d66185595f05593657d832c615159c748d72aa5bc98ad618aa986195356d4740d4f2ae14704d55b51cb12a60afab654cb127c35c9896e1362a24c55b30c2625b856d7730d8b0a897230ca79312ad034dc474668c91563062acb719e23ac68558cf28d3f 111 0x800a020001 109 0x11551d067d559] (by decide +kernel)
private def s111 := R 7 [T 16 0x13713713d51cbf8b5ace14b2ce27cdd9922a4618b927aa7a3626e2747189b9672d619259d4f46d4d0b588f1c655453d371727b83c8a359c9e89b9b688813a4d4a7324598bb12226e4345c88f1ba61933061a8e2ba52c4ea9e27a9b9352d4e91470b58e92965b41ed6746c4e874972a78e34e44f46d8748db4dcb7 107 0x4080080600021 103 0x1000101043501841101,T 6 0x3126d45a47c94b2ee6257d 112 0x48006004030001 115 0x155157501841] (by decide +kernel)
private def s112 := R 7 [T 15 0xe91ba364609851ca9b9472562a65bc1565fa8e4dcfb05fa6e818b68c28e5624a88eb0c140c3ac6ca366f82ae5f8df3ed3f04d9792545685d8a19727285b422b025e4b595724a4e4d10cb374f705c93f3946c8c11a237507 76 0x40000004004010000000000001 88 0x100004104825b84d209001041] (by decide +kernel)
private def s113 := R 7 [T 11 0x1d226a6f84f9962ae32d310cb1d255c55827cb317e2ac649beb3837d612a265498ab60a51924f834c9f63cd78669de37d430d9135262748989433254f14329e0b917e6c8a19929a86c8d31ee1be28ccd14329a6486f986598628568a517130ccd3bc364528cd0478a329aa1986728a79390cd1a6a19572f50f 117 0x10000200202801 103 0x40001055447401e41651,T 6 0x10328e8383c8d12b4658d9 84 0x40440100000040001 88 0x2000821b04da19209049] (by decide +kernel)
private def s114 := R 7 [T 15 0x1812f238c38d4319b2d65dcab981584ad8286b395737ca38c494d16f2ce5d4c18cb584ad9791612ea57cada8277a663165f4b38e330a67452c2d96b2f660c86af2604a886c8c18cf55cbdac29b86f97726e2ee2a26155f26e2caab9de958b595729a2e63125dd5729a5ad510b38e354c9f94d18355cbd8cb162b08b095f2a2bc94143c4dc4dd8d2f643d03 109 0x100000220020080001 97 0x10412d8a69148401] (by decide +kernel)
private def s115 := R 7 [T 14 0x51975322176748cd50c3065d4b28cd16a544989a6a98b70a39d22dc2cc1bca6866aae568a98b32c65ba6e0cd2b468a867d851ca317519aa1866aae13734c558a31763ac6196f1532de6384997d26aab8639571d6a39d21562ec7587595331c2aca32dd2b 103 0x808802010001 94 0x20228ec3b682c80c1] (by decide +kernel)
private def s116 := R 7 [T 16 0xad8b68bfaf2a58ad94b3a42ea95892a96ab8a58b4951292748a4aaea9856d4b1091f6ba82fc5d96f1c243c7daea2da30a5b4c152d710b717643d892a20b71c2848f9312c885e5753223dd6105e8c91c243d75179584cb033c6591a254a90b31b2254c10ca8ea33658c9595321c5455f19e568619922ba5443a8a8abe5a8e13a535 113 0x2402008005 121 0x90412d8061] (by decide +kernel)
private def s117 := R 7 [T 13 0x32c81aee1a45d474aca27ea084acc713e256b08b28b695552cba8bf27a8d85e46295527a8d8fb20e9b83c8a917a304e317314d50cb193f26e51c959070c117a315031c65ca9e29655c21c65a864fc4fcfb0af8bb2e4558ae9472e257cb298e17a3a462afa958ab95d051a9653c5a4b6a8634d77143594b88a18d357d1b04a8e91ee7d94b20e50d370bd38d31 103 0x800a02010001 97 0x452d0269149401,T 5 0xe920a3dcab967 112 0x400200004005810001 115 0x1924d157401a41] (by decide +kernel)
private def s118 := R 7 [T 15 0x32218632462a0a11e2dcb10e50a34acdf19105594e51c5ba0a14e2dcb134c2dc5199e0b73ac0b73445eaa6172959351f25d8cf1c933a56cd305389b1024c8a30af262c38b730cf7072a0a3dcd70d117a34c67851b22818d18b12e625640c9b0e5284628a09651524e4889a2374cd 112 0x2204004810001 101 0x410d20610c001,T 5 0x13728617e2cce50afa86468cd 103 0x8000804802200201 115 0x5124114b401841] (by decide +kernel)
private def s119 := R 7 [T 17 0x5349985a86f90727e35ca58f717e4fabe26253c5fcc399b60ca58cd2ce17e59cdf15f2ce8d85f9822ce2fd4d16750d3b14d14b57c59d3b16737c4ec2ce9d93f37ca68a31967b8bf2ac063ace544df27ea1aa60bf19660ca6a9e28635c9d94b17eaf8959832a629a3053b59c9f99e09d1462545a9071ae33c9face1ae56c8d8cb2fc29a9d8b53dcb7 100 0x4044030002001 94 0x2086c1348a48001] (by decide +kernel)
private def s120 := R 7 [T 14 0x2acbd19a778d3136194b5856c6e97a2aca68cd0468831a65e8c91b22ea27cc51ba4ca8630a30a2fcbd19a37539153067aa656cc50c51563c4ef1532b66982c4f119236462a866f817ab098a17a779431922a64d8bf32c186ab8364788b919614d610c31ba3b8638a326d530770ab26c6ea862fcb7 128 0x100408411 112 0x26825b0ed609,T 7 0xb753c448db14b16e33c6d9561b66390d 101 0x2042008800041 112 0x228a1a80c209] (by decide +kernel)
private def s121 := R 7 [T 13 0x1065ac688df60c374579862cc1e4ab96129a1ea2cca685eac214a6f9061091a2b08639be51cab0528c5132364df2fc4245f9baa982cc61a9a51c8493f4ac2c226a56c95a9a559052ae1be5f8dd4cc4dcad8d70529be2ec6b9061be31cab13537543 91 0x810802000240001 101 0x18471d01610c011,T 6 0x9c9252ae38c8d8d7 123 0x10002408008021 111 0x10904b719a413] (by decide +kernel)
private def s122 := R 7 [T 13 0xdf1825849c89aa9a26a4e4a38a994753c1de518518b72ed6330c58c2eca38c732c14f31c5dad60c352ca894f2c6b09820c753c9b94b28e748a596353460c5a56337d1d14b0b553c5f46c8bd51ca9828c5d8c73bc58cb753429a2dcbd1b2a0a1216a3945e8c10b71bea387497d1de8e9252824e531 115 0x810802401 117 0x11550d45611] (by decide +kernel)
private def s123 := R 7 [T 13 0x1772ae35cb995d11b1c6b38b397d2e638d712562aa50c71a062ee2065c4b10c91d6b28e91c612e40cc30b9afa38c9b9572962fa758b99712ce8d8ada064fb3e2062a25d8a89d6176748458b914a7297e1ee3a472872a362ba4ad3710338ccf 128 0x4000400409 111 0x100010000030904b709a413] (by decide +kernel)
private def s124 := R 7 [T 14 0x1a6478a70d12aa9b8668cf1a2b3853c61a6e0cd34c518c32ac2ec23cd318628cb935c1ae554bd9352da624c317654ce5047a9e2b659ca7853b4e5c8a7aa675834ca70bd1f4a08d118611e19230c68ad6a79c62d414e344af9b63aca98618d138c2b629caf9b61fc36c758a130c324508b517e30ce32b557 123 0x408008023 101 0x2108471d00610cc01] (by decide +kernel)
private def s125 := R 7 [T 15 0x4dd4b2ae0b11a6cf99312230c30d7b2962d65dd570bba8652c32ab39935ac6cd730b934c7182e57517e3a5534fc2c454c618af3a4a5a6e7d832cb78ab4ac2c4548f11924fc9b9872943a4518df30cf7061957156958d305eae654c17a5c9a6374619f68f83dc578ef0ab9862f655cb915e5d8b58bd9722bcd317b2ae3bce350c65857ce352d07 128 0x8004400401 107 0x400004114b62da4525] (by decide +kernel)
private def s126 := R 7 [T 14 0xb49552da4f4c795b51c17e334c52a22d54f0cd57c16d5ac9995f53ca88a885094f2da3156951c53cb1a9a4f52b1312ee58c9d8335312a24ed271552b64f4bb96351c2d26bc63a4e2ea6155f32e5b45b8669a24f54f54c256a38aa9752c2938324cd2eaafae20b518e5a499a8e5bc2a6939032da5454f05598e40c9d8b319e312ba98357d5d 111 0x804a020001 109 0x4000000410d027d579,T 4 0x1352346e851 107 0x80880200201 88 0x821b04da89209049] (by decide +kernel)
private def s127 := R 7 [T 16 0xa394b1a2505672ae38c55d3715b2ce18247b3e1a230cbb9652b65042c69e93707b9691924dca5972bc9733021c662c7badaae89e9735ec30ea18b32e638cb58d12ee5056757c34e4e4eb1c618a7b8b49672b626eab85b9d64f86b49f31231a6194157d8f0ae94114e30ceb141394bf 109 0x1020020680001 111 0x4010d443501e413,T 6 0x619be5ec494b6a663dc43503 82 0x2200180100400200000001 112 0x218a5a00c621] (by decide +kernel)
private def s128 := R 7 [T 15 0x669622944ac9997a039a0664893933127266cc97a294206344c90d72f41ae5e93324e15e29d2b62d471ec34c6c90f14e1a25783446996224e5e9ae4982b4d119a05a8bb15a2fca5a062cc68abe26a16a959031a29d84a8bf2643454d32457c28d0f14e49c5f8d72f49f 92 0x400501002000001 85 0x810000411d027d459045041,T 16 0x314993ac0cd11628d0717e2bc8194d19675a923d432ca9a1235c548b9 88 0x4044010000010001 91 0x1043609a41241209] (by decide +kernel)
private def s129 := R 7 [T 12 0x17b2dab98be99515d186c596d56c65c56da72d616169d8702f4b91cab08638df5957716134eb38b08f713a165394c71a70aeb3eb2972afa862ca56c50c6face2725255f4ac2e660d7d3165845dcafa86ab85b4cc877b165586f8605432f6ae869ad656c56d412e547 109 0x220020480101 107 0x400405504b72da4121,T 7 0x21ea192b2960c931c6d8d119e39547 124 0x400000004004031 92 0x80a08ada00c60908421] (by decide +kernel)
private def s130 := R 7 [T 16 0x4c4aa8b597314d272588cd0b915674a9e0a7af60bd5dca6888a9e3d56b2c655ace14f15e26d0303d2065b8930b11032e4cf16311265c1de518c71d22f4668ae9552c54f0cd16268882936558374cd16261831c77956c58f550c37c16e8194331c53ca19562ea40c3d5435f48685b94362d5b 101 0x4002002408000801 109 0x11455d0061141,T 6 0x17214f2ce9d8a499e8d8cb 100 0x4044030000001 94 0x2086c1358af8001] (by decide +kernel)
private def s131 := R 7 [T 13 0x2ce31c9b8d720a3dc1d63dc999f2434504a693540c77aee2821ee2d4b28cd3e4828bf1ca4341f2588c92a23dc5fa6a2ae9598620634c598828b10d3266668bf2563dcab05b2c24ac2ce9992b2ec3249a85598e8190e14f1ca50c69a0a18e2cc9a962156668508b33dc5f92b30d53 111 0x8108020003 91 0x10611c7401843041401] (by decide +kernel)
private def s132 := R 7 [T 15 0xaa8cd29a56ca885f89b1aeafa7615f4ed5315118aa782d4519512e429e46ccd192558b714f54d471532c256ca795132e29eafa6e2364948393724e54cb30992be3142e442899112698b519233c5b832d5349cd10618d719a8d82dcab2a69d89d96141c54537067caea3632c7f31a939ca14f0bb1d2344589894dcb3a763ec26e2ccc354d35 111 0x800a021001 109 0x40040410d0269459,T 7 0xa5abe0d727e698f514b57c2c4a58e93854d 115 0x4880802001 119 0x41543515c5] (by decide +kernel)
private def s133 := R 7 [T 14 0x8d1561a62ac951161763c4d38ab31c1021a63495a32c2a4609ba33449ca49350ab9430d29595326a525951d44d4a48cb0d31b933a51d3331c31c698cb54c37c8b166438a79572b64c4c08b328e5542a49898154ca493217e37c458cb0b7aa6638b32ac54c312314c71962cd5d0bf19628549534fb 91 0x808802002000001 88 0x20821b0cdaab289041] (by decide +kernel)
private def s134 := R 7 [T 17 0x19e2aa618af95119a6f81445c9552e6af9972a6748d10498a519aa99de8d8779974dc9f90f08d93d39415f46c359865acdf19e3447782b4e51928793f0e91ca37c679761be33ccb50c57c9aa9626a5ac32d470b914a5b49a94954d2b 123 0x100008008023 105 0x11452d01631585] (by decide +kernel)
private def s135 := R 7 [T 12 0x5049b95526a2ee53c1669aada6b815635cb32c64dcbd1713241fcbd89b94626e5aa6a15a3245a8569b2a08b189b96167cd88732f63654d4243a45e82bd9f1fc3457b31a0d73045e8c928c26a84860a922645f4c92d41b69b97d3651d 105 0x1000200204800401 101 0x11d50d416311001,T 8 0x778e51ee0cf30d1b2060c913a618eb0618eb57d793225451f 92 0x40002000400401100000001 102 0x20392296803182421] (by decide +kernel)
private def s136 := R 7 [T 17 0xc18749055aca593d2a60ab1a6b59533dc2ce434a98d333c5aca98a537c3366798316d54c0bf16a5246192e29c234258a72dccf26eaf9d62be20aa99de16d292a99ee95814e32ceb18655ccf15137c7ba861575aca98f71de2dc95a7e26e52c638f700fb3aa638df21ca51563ad4327ea9863ad61722bc438c733d03 113 0x40002002008801 107 0x4514f4018c121,T 11 0x604a894f28cbd98d28255c488bd95728e748d9 107 0x4080488200021 109 0x1410d4161045] (by decide +kernel)
private def s137 := R 7 [T 15 0x1c24c43a4648d718b30656c5b4a89672f6b58ad97b2ce35d7715b192384528d757d110bd95b2d637cd11ca20e4e4bd0c73243069c9c2a085ecb3afa5bc3856153419237c708b5a725889998b13651a6aa78b090d26a5353f09b2b60af5acad89b2f6a78a796b1b6618778538ef1d2b395b38547 115 0x800906001 113 0x10010550d006111,T 5 0x67c5f8a6b1e37c5b54f 85 0x120028080100000001 99 0x204000104740df516411] (by decide +kernel)
private def s138 := R 7 [T 14 0x688df2ba9b86895d5545bc5bcb394e1d63346c95537c306534678bd584c09a23065bd5d50c1be575372865bc60cb8acea48bb949256a882fd831a717e5395d15129268aae2ee61c2e2b397737c524d12baa98bb85e8bf17d2a2c194d55c2c6534a8aae2864c57754d41 109 0x20320080401 112 0x82821b06da09] (by decide +kernel)
private def s139 := R 7 [T 15 0x1770df1d2af8c896d2cea384fd1153c2d2b595f5242ce8894920e3a54b0d154409937c8394d222628b39751a652c7b8db324444ab9070db2662ccba8d337cd117a0b694f544d09713e4548891716a4648a5a92608af94b192292609d207d94f3054d13f28e36c69a221762ee58cb595f2ca698f72d27483a4d31865a50714f28e544df2ad8b 115 0xc08802001 99 0x80020000531434018e06001,T 9 0x2c65dca9ac25ac5f82fcc537c9c94d 128 0x100400411 112 0x2682db0ed609] (by decide +kernel)
private def s140 := R 7 [T 10 0x14650c6893517a22250c6f8b71461393449a8bd5f49d0d714e23c41862d3f0bd53ca32ac0e6b988328624c3a4b52221262ac628558a91ca66c4b8bf27ca32e45ccad96725605ead25ccbea722d2574b29815354f1872e633c6f853abea189598b2be2bea193f55d53 93 0x10200200840080001 97 0x5451d4161151101,T 9 0xe90bf98b544a095d1f69e8b29a12ba444b49714dc60c758fb19e3a543 124 0xa00204004811 112 0x8a3a40ca09] (by decide +kernel)
private def s141 := R 7 [T 14 0x16e57cb69572ba3442aca78cb3942c467d4f4d42fc53869ace2cca38d71723124f4a69354dc1aea78c49512d29b853d6f51cc304da6e26e5f8a72ce2cc2245c9ae5b82745c97e0a517234469b063a42e4cd4dc13a2e4bf0b94dd671ae6484f45f8d12be9b8b695f53c57c5b8d359cab14f33d03 111 0x40800a020001 109 0x1551d067d559,T 12 0xad8db18e095b165b4b1a8655c2dc618c753c6d93f26eb5971 112 0x4004811001 115 0x104924d157401841] (by decide +kernel)
private def s142 := R 7 [T 12 0x18918f2a6cb881aa20df54d430c8a8663cc5af617e33c2fc31ae263c578bd8eb5746f85749f15e33cc7867aa62a66f9ee0e327c3ac7195e0e367ce795b2fc61c29cd5aee60cad9be8185b86f96b3dd2b14b19e2d2364df3ed37 128 0x4000400401 112 0x88080986825b8cd209] (by decide +kernel)
private def s143 := R 7 [T 14 0xdb604b88b8abe08d36c2946c9be1b6b8aa61711566f8ad96b196a194b0ab26e434638878ab152394668d90bf15663aa615e334728d90c331d4b17b50cdb1430df15154ca19b635c31d4b34c3e4728bd143186638b38e92e45450d0d32861bee385b1865586193715631d713ad47 112 0x4484010001 115 0x241147401841] (by decide +kernel)
private def s144 := R 7 [T 12 0xb589d14b31c52d3719d5f4b7858c599d64ac6b90314b17e264749862dc30c689b6af857cb196140c758ad8eb2ae2b63aca6aea19e35c5bb3e588206618d71a65a8dd3a42ac619ee0ab2c62f4eb2b6b38678d72fc3a456c8194314ec38c29615ac34cd10bd1d2374c309d161294df36d35 112 0x104084010001 115 0x12411c7401841,T 5 0x749a6136344db0c338d37 112 0x20200004005810001 115 0x8001924d157401a41] (by decide +kernel)
private def s145 := R 7 [T 13 0xc4a7a5249994f27e5d4df0998cf5a49f94f2969287193755c9c8998ab9252d69e9832721de6d86086b166ba8a79392a2b394b23ea98c485b97b196b48a49691532ae5f4b49252c57104cc619e21b627d3741c608254588db2ceb895149427e33ca79e2659922ae4cc4e89994b2aea99373e430c63864a4a55c31ccb38547 115 0xc00802081 121 0x2010452d0061] (by decide +kernel)
private def s146 := R 7 [T 13 0x5ac9c8a39d228e758d11b2046a867b9b633c6982e6a1abe2ce1a4ad8c12e233d471ee6f831d4928652c524a5aa677829255cb38a990d1725d5473acdf0df2ea4e4f70a195a304ce9472ea16e9c9de9589594b1de2225ac33cdf0438c72fc24c699be171684a497533d1b51cfb 102 0x100000001001004400001 107 0x1014115b5058c121] (by decide +kernel)
private def s147 := R 7 [T 13 0x5b95155c5454305b96d2e4bcac22962daa19472a608b31c5bad6286bc8a195329c5a4a9a6626e50ca99867482f674a6e31d1b1412ae53454469aa619254c9f94950c4cca38a49714dd1b37c2861523645c8faae8bc96b22c52ca714330c0d95254337d07 109 0x20220280001 107 0x43043401f5561] (by decide +kernel)
private def s148 := R 7 [T 14 0x5c4c30638ef17e928a58dd5742f4778c753c2ac499a21ee52c5f8e930c3dc5f8e92dd530ef2ba5c4cf092a6e2562f463a9e19ea58d157c54c52cc319e50c33d1b0d117a2fc7b96e4fc658e94740c316a55c9f96e2ad5f0e92e22ca5c52554cf9 112 0x4804010003 115 0x249043401841] (by decide +kernel)
private def s149 := R 7 [T 11 0xb798e43c50ca895e33c19a2a256cb943cb78a71712d65bcd78b8aca4e4af06c90f334cf58c56c438ad92e27c43cb789f2dc53830c5888e1c62aeb78e62de52c9f2bc1a450d7716227ccf4ec2de27cc715b1a650c9a95e29615e2cd5733d1d 109 0x420028090001 107 0x103047409b5531] (by decide +kernel)
private def s150 := R 7 [T 14 0xbf1b252c928e915d2f68893512b31e50c72b4e1652e255c928589775752b17a2ce9a8e55f42ae4952b1891711d292ae624a3a49aace5542dc5c8e924aad81a4c795b27c6f8cf50d5308892556c17d63c9f16e33c6fa865580b7624b31a26f86496727a2aac4981494a189a9d29b82ba55cbf19a52d2513d50c5745f4d6b022faa89353a50d 112 0x204804010001 113 0x1411d416505] (by decide +kernel)
private def s151 := R 7 [T 19 0x23e1769594727ea98b31860b327e40caf8c30b31868d93b3144ac6193b2366682fe57cb0ad26350327e55c518b31865c9be28e2e4cb09593b334eb12b2761425a85a45c8b537c5499a698f10eb27e18e5852b2360b332c4f8b58ab2c25d4a7a5651c9385482654f2be638b346c9faa620e46d3b3741025c8b50cb374e3 91 0x808802100000001 88 0x821b04d219209041] (by decide +kernel)
private def s152 := R 7 [T 18 0x2d617e528cd37c0b72e4bf0a531c5e829aa998332e58ca196e2fc6385d4b393f2c6554a19d237cab3340832dc4f8ab37c37c638b117e55c609721de669a2364579f62a63a412b2865b89f334ef1432be2e4df2ec53450c609b22864145f895943334ef0c709b51cb59570a8b0657cb59372ae959be6182dd6b2ee06f972a19632b62bd470ab30ccb 124 0x80004004811 105 0x11452d01671585,T 6 0x2f60f71b6a6a8662450d5f 117 0x8010000004200200881 107 0x8401104d15b4018c121] (by decide +kernel)
private def s153 := R 7 [T 12 0x5753728e54c38c38c5f977166b985c5550db5753707498b5a49c94118f5e54f1031c616663d5328eb3abe177206aa90517753ca385f8ae9b6335370b515d29a5a4b91ea3356734c0eb1822d4b29d216a7b90519a5e54f0c7aa653c7182ed532c662c818b31c63f871abe2d2334d359d6d 111 0x408048022001 112 0x102008a1a00c209,T 5 0x19e19eb38a586396b50d6f05ca864ed8f 109 0x20220180011 112 0x80821b04da09] (by decide +kernel)
private def s154 := R 7 [T 12 0xf221c488639f62ac548698910d72a48d12726e2a4558318a910e534c08ab31c52c7596d24e6795a1634dcb69270cf156534a939434c288728a926432c7d90e29e474a5a9a1f667854956628638b913114423c4ac9398e4dc87137082244234628411224d4b90c74c4991ae11e4dc9ab2a1d641c9a8d72acb5 97 0x20028080480001 109 0x410d0269049,T 5 0x8d8dd0b723e758d313729654ce3 100 0x4044010800001 84 0x84a21b06d2092008421] (by decide +kernel)
private def s155 := R 7 [T 13 0xb3186292a18b39612e22f4a6a665cc5f85798f0998d159ca19412926b8958625331a2b39412fd470a19e22ec668c51d633e0a92f22e46c9e2b787893e5b8748eb33e0d31567a93e6384f86a45f0ea4ecbe8cd34ca18b72bc3145b8689a65fa6e2e609d9d23ad5d50c95853834c629493a475aba345370748eb5746894151ccf 109 0x20320080001 111 0x10104361db517,T 5 0x2f2664ae85ece91be55d51 117 0x2000000000006200200881 107 0x2008401004515b4018c121] (by decide +kernel)
private def s156 := R 7 [T 13 0x1532caa194d0c75442a64f8a8b4e4ec3446c94d5955737c14d274789be33c37c5b98ea382bc6796e14932251d3516e29a4eca398a6fa6e2c24dc5594d0c71b23c418e4dcc59921e427d491b2a1864869a923654d2b417630c3095a27430ca39923646282b46caba29c8499e19236462967534e90b9aae4dc958a6a660ba644648688cd5954337d1f 109 0x20220080101 112 0x80823b0eda8b,T 5 0x558cf18b4fc598c7 101 0x2002808000001 107 0x104740df55f5] (by decide +kernel)
private def s157 := R 7 [T 12 0x30c628c10c51922a434cc10b10b73142c4c12ad7d06599f2c4625751b62b65dcc594f3dca58312cf977494ca9392d653d6754c1c22a4c319e34c2dcd10f732434cc114b1b65445b98a0df2d64e4d32a660d674dc30c6d8a90da95a3045b99238416e32d6929232452ca92c4c7 115 0x8000c00802081 113 0x10452d006181] (by decide +kernel)
private def s158 := R 8 [T 17 0x2b650d3b24e2aa3065ad5b052d6d4ec6789917a534b5a9e30633caea868d865849d4f20c4eca38bd2e2534bf166a985351b28640d611610bf166a9a1e063d5116b2aabd8bc9a94d4b695353d3b0a589b53cad98946c35cad94f49c35c6794d24a879560b49532aabd85cc6f0a919a4d94b5442f2ad96b2ae54d3515526a54d434ec2aa5a53b23652ca9a9e2ca54c629434c426256c5fa965445553b28654d274dc43cc7 97 0x20028084020001 109 0x410d026945d,T 4 0x2661d243503095162414d3 115 0x11000c00802001 82 0x8629680318840008001] (by decide +kernel)
private def s159 := R 7 [T 10 0x16510d29ea08f919f212474b18e153418ea3884a82534a4a721de3e4a391d29a748a495315357c2a663ada1562745985988917a63952166468a39de60851cc30c35b4708708c91891c23bd4d424504a3a620d11d2b08648e93c51d0b59392ba5553123a63818eb5a3a1c230d4153ccb 115 0x4000810802001 105 0x11550d45711011] (by decide +kernel)
private def s160 := R 7 [T 15 0x52c7d90528218635c70a6a4741ea63a8e0f118e26e5b4ad196b897d0c71c238c3c4638618db38ccb0f52b5411821413d436d092da38553175065ae2b38baa9258c8e96d20a384a7a6a105524aaa8e1b652d5f55c06d9961ae31cb72f5090cb3d42f4628b7384af8658709a72dc9b859cb7554a795f47432c70a6a18653c5f99130561 115 0x4800802011 116 0x4020ae1a8ac21] (by decide +kernel)
private def s161 := R 7 [T 14 0x5dcc705598e654a705c95527a58d4709e9396555f2a65a8af9470cd29636d7709b0ef62cbb96354cd11732fe2f656d4716527a2e45a9552b661d8b1552fa52d311472feb183a477aa21d2aa94725656ca5aee08f1ded898754cc30ad9312c6a387495131658d5f06395656c4daa60cd2e6584b79631865455b5dc11a594728cd28cb48c736cdf 112 0x84005030001 115 0x1004d157501a41] (by decide +kernel)
private def s162 := R 7 [T 14 0x1614d417634d3531e5ec31c5acab32a60d5d2b62f6b28ae98355d4303254331c578bb1a6a4830cc715e2f664cd351c31c14e699331d45bc9990e18e34c5d8bf26655aa62c25244cca486b89b5acab0c730e18e2bd6b60d4b 109 0x20620080081 103 0x810104761dbd5701,T 7 0xa89d640c778af9510a89111426196354d0f 92 0x40000040400401100000001 102 0x20292296803182421] (by decide +kernel)
private def s163 := R 7 [T 15 0x6d8a90ab9b6a88eb0d11b29a836ce90d9444929a607b12627cd30588b520a688d31b230466a861a2365350cd1822d475aa22a62de38d430991b624c4f9a6272364659534d567065a6a54469a9e0fe2a638d511371c6a193555cdf 124 0x204004013 95 0x110514750594121101] (by decide +kernel)
private def s164 := R 7 [T 16 0x1f42a4779162965389d98627616929631c4a9523122c4b915b26e38ca597b116649495745ecb497117b5256b1531c62a65c8a9a92538a498608d2f65c9f6a6820c7885c97b3255d13b2a645847c9f8ef54cb994e2cc54ca594727661830c5e8c508d2e6679521e23c8b69512e4fb55c3eca592b2f22a640c9594b53561 86 0x10110042000800001 91 0x1047609a41300401,T 6 0x1be35cfb20641c29a53d091721e4e3 91 0x800000000808802000000021 88 0x821b04da1930d0c1] (by decide +kernel)
private def s165 := R 7 [T 11 0xbc8e30e319f212d499754c352b4aba21238cc59972f2bd9ee0ab9eeae8bcae232e67cc18618e33067baf62e25ec38d7940d370bd98f3dc7d884aa6b987d9091091f66a5692725c40d3624f71972ae7d9035e567 128 0x80004000400401 112 0x200186825b84d209,T 11 0x20605a8af40c8d97a20662c8d9924fd472be2ac50cc3 99 0x800a021000101 104 0x821a04d2afa1] (by decide +kernel)
private def s166 := R 7 [T 13 0xa894729629e52ca894764c52ca8ac616e2fd530628aea7e544a5b0618a4c5632a65d8bc96b18a4c45f8ce8b097d1922657918a4c54b0c52625f45b96b54c52c5faa251cc315d2c20c75fcc9a965442d663a8e11e64c5b96b54cb3 115 0xd00a02001 101 0x40010430d007119411,T 5 0x638e30e917aad8688e350cfb 109 0x4220020880001 112 0x2825b0ed209] (by decide +kernel)
private def s167 := R 7 [T 13 0x2123246546287c8c95f48e93507c8895a4848c91759d0b697d5a45a49eb0238858858cafad25b4a89b62dab38f7214604989512aa4f49907a8f727a6449aa8613123d5b0cb16629c7bae63226148689927a60c7ba9e0c716a588f721a4f4d70c099d2e2cc8f915132484aceb58c88ad991306588f70c9334b387c9534f57f 111 0x10008008060003 115 0x200800008175557701843,T 8 0x3948790927e2d2424b110f3345f8b5 105 0x4002042008000c1 91 0x611c7409843000401] (by decide +kernel)
private def s168 := R 7 [T 14 0x458ab2d655c2ac639962ed43030c5c8cd16ea996b0b9186a3ada0678b51825c8cd54cb18639772ceb982dc5d94726c418bf30d5f0c916e51ca08588afa0a5287490530c156638b53354314731e2dc5f9671671fc5cca18bf31cb4aa28d93f 124 0x80004004011 105 0x15552d41775585,T 12 0x3a47198619e88826460887294fa88d2fa594b38e90cf44547 92 0x40010000400401100000001 102 0x28392296803182421] (by decide +kernel)
private def s169 := R 7 [T 14 0x534b90bf54c3a53705f99617e17ec99460fe13a5a8a330c3643a49eb26559be28632c3a4a195630c5198e312494ef99d2e22d25c5831832fc5a53d19a41411e5dca3196604e90e936d6f1711431866389b9433ad7b 112 0x8006004010081 113 0x41051455d416505,T 5 0x7b95f50ca88345732be5ad4d 117 0x8000000006200200881 107 0x8401104515b4018c121] (by decide +kernel)
private def s170 := R 7 [T 15 0x498c313e36cab8a08f926a2ce2ce8e8b3a6ab085f8db534b70bf27a1a28285989f2066ec5195b21e20c5dace2ae4dc8785f96159cdb1612ce9a9be1675f49a82fc5e93159cab92626a4f8c31670bf55cdb06692e29e4c4831b62fcb732c30e59cab90324c5b8db2c24d4e9 112 0x200024004010081 115 0x10010411d7401841,T 11 0x15f05a4df2ae5f8b127a52c818e951c3a535 112 0x6004410009 121 0x10c50d0063] (by decide +kernel)
private def s171 := R 7 [T 11 0x2d62cceb0618a754cad96b36c36ce30a7a0a1b614656ceb296a387a94f2964256b2be38d390b593136c5ac57cdb54c344e30b08d126aa9a9e13130c5a8d12d653d4b44454cae8f926a1562ec53d6b0f9222ad94b26a69831cb5a8e2be51cb59f24d4eb13538ce9 112 0x4004010001 111 0x5455d75058411,T 7 0x2ce5c45b8c331c18e49c5996e29e58cc34ac2ce4ad5f14149cd1 111 0x804a020041 103 0x40001043409f51641] (by decide +kernel)
private def s172 := R 7 [T 13 0x18319a52c2e4db030cc11729e82dca19a22e4db16a1822dccd15752d5f1372fe5dcc394f0d35bc234508b555c2854b54c36d1d0a1296a38a69410df24a534abaa619a59ca5a8e2ce4f46694b57c50c6c8cd19649437ca192534c32c9736d33 119 0x80080229 107 0x4115750184121,T 7 0x594698cb49c1a2524d3196a786892b15f13a53cb6a92594c3 120 0x40240501 107 0x41043401b4575] (by decide +kernel)
private def s173 := R 7 [T 13 0xd721210360c5e874b2a648aeafa14a156848d70cb3165b4779863ad7120aa384dd4729653c9fa222925ec2fc40d773026b8b087488d1612a57b0549a2cb9891a684852481b4a20635c5e4a5212bda9e1ca574819493ac574a493f3d417a3a5091051d2a78f53bd4d 115 0x4800812001 121 0x92550d4061,T 8 0x14623c499765acbdaa614637ccf 112 0x80004004030801 115 0x1155557501851] (by decide +kernel)
private def s174 := R 7 [T 14 0xafa564cc67cbd96f0df15e2ec6597b4ec5bd3319f18733eaf96f52c192758df2de244c29692f6a7a0e2c614659ceb0e914e65c5186585499a214608bd192b3a9e8787d93314f43d370af1764ec998312728d12e2668e943c7d9ae05a4cd1a6325030a68a927259cbd99a2f4659ca4d53b21e4dcf7 85 0x1000000020028080010000001 91 0x40001043409a51241041,T 8 0x37c14750c304668c311a36d5f37d03 122 0x90010045 107 0x4115750185121] (by decide +kernel)
private def s175 := R 7 [T 16 0x46c998f731c37ccd1a614f15e3bc999ca3646694a11b34c43c999b2334bd0a798e2bc7b90f26637cc912b10f14316a648cd2f44a89591b17e49c9b8cd3944ac879271ee69843c9389b90f1ee4d493932bc8a70d9574a0966137334ef1be0d3166958f723655c9b98e1be3bc3bd4f4ccb7 117 0x400000200202801 79 0x40041041043401a41651040041,T 8 0x10509520aba88f8a49712225a8c72ea66853cb197554cbf 124 0x1004824011 105 0x10410d40755585] (by decide +kernel)
private def s176 := R 7 [T 12 0x6da6258cbb82dc5ca623465456d2c65dd6717713127a6f8b396516e28c5f96a5744f4a59a277856c5f8c35fcaf9430df2d652d671435dcf70ab17e1ab1875dcae98e344729be0cd18663a061d22da5d4b29612eeb39de0c72ac20c4796e30c192498b71865f9eea7957 112 0x200004025010001 115 0x924114b401a41,T 8 0xb19610bf5b4a69b25a464903 98 0x18014040024001 101 0x18c70d206308401] (by decide +kernel)
private def s177 := R 7 [T 10 0x5789316e2d4758a30ab2be25c69833cb7ace51c7ba8612e30ca3ab6478a69470f716913d2d547146a18bb89ea8e16a4fcf712e28d4f26c146b78668e92ac5c877069ade2e4559ee62c5b85b8ab59d2b 111 0x408008060003 83 0x1104350184101000041,T 10 0x1670db16927a5f4bc975272af84f4b3aa687a862ce5dd2b 117 0x2000000000000200201881 107 0x2008401005515b4018c121] (by decide +kernel)
private def s178 := R 7 [T 12 0x43c172a19571d2938938619d2638c51270a196949ca791d4ac7d8b191d17e2f4a68c71812a22a4b8982619a20ab1f6a7821c5ca8630474a4e27e49c8fa622c643c8f84c51114f3a42ed4349cc30bd474d3063a9e30c29e584a195739430c5d89326a294d118a18674a4e14a4c461a3e3eccb 119 0x4000080080a01 91 0x1001045043401b65751801,T 7 0x16d196b49311be08732c6f8e93bc37d37 117 0x10001200202801 103 0x40001041043401a41651] (by decide +kernel)
private def s179 := R 7 [T 13 0x1ae3bc698df2ac36c9d0a91b62fc6899d2e417e6d8ef31c5ac2e4b49b6b085b8a1aee29e3345c49f9335d4b394b5ac52c5f99e2964cc5ad5b11d0728b92d29995b19ebbac22c2a19b6a085b8c30b0a3a60450d8b1332864ad7736c6789f91d0c72967cad6a686796b1ae52c52ca18a6a666d8df1a631d05 101 0x2042008000801 115 0x410691c7401843,T 12 0xa89492ca6557328e50c17e5d4b8aee66ca3ab65ecab8ab8f72f6af96b 109 0x620020480101 107 0x400404504b72da4121] (by decide +kernel)
private def s180 := R 7 [T 13 0xd399515633c14a2c4b90f13254d0d12f26643ec719031d643ca697221e5496e1623c440c8791f2a41613ed3f20643c8f972324cb0f120638c38d0f0534ba9729994b3bcc1075a3e3ec87a7229223cb08c715643ca5843cb9272504589ca2be55c192afa8652ca390f3ac3446198138d07 107 0x880080200005 112 0x20825b14d219,T 8 0x15b30e55ca594f1511b655cae94b33a4cd6b 112 0x4024011001 115 0x104924114b401841] (by decide +kernel)
private def s181 := R 7 [T 12 0x2c29a94927c6689a95e47ca984889a9423041d443899156534951433022ecae9530991569a95a3126698e19a2ccbf09b97e1475243153549c8f826424881122568a119a639d615f31e6289a94918e9384dca3a5628e4dcb30ad19a63a3624e51c2ad350c1172334c747cdf 116 0x404401001 88 0x821b0cda8b289049,T 6 0x474728ef272081132324b55043254d 105 0x1000200204820401 101 0x11550d416111001] (by decide +kernel)
private def s182 := R 7 [T 12 0x14f282444a184387528e57c2d4c33a44dc928b3a2226ea18a98a31532ee8d8bb16650c619d2678a39410a9a9e8885b91f50c2dc5d8b314326e54cc33a4cd053d530c356c51c9f93d4aca59d21d2928434a99373ad4334c30c679372223164dca9a86494d1 123 0x9008023 107 0x41043501c51f1,T 5 0x9b8ab28c88925 107 0x4080080210025 97 0x1451d4161150001] (by decide +kernel)
private def s183 := R 7 [T 15 0x16d29ac084f8b35e45b5892a2758458bd1762cc619ae0f13ac5599634455c6b85c8b11967588126e728a595704faf23c429a4fb02544545893242bcab99629655ca89a22da3446b8af9762bcc338c27c5e8c11ca2fc5d84e4eb29655d5f1c66d8324ccb023725acb9aa26442dabe87594f1869b8619c6bc8a69732a2c4871a726f855cd708f13a38ccc9be1b62dc6b89f0d11ae364df4dcfb 128 0x24400405 112 0x20080aa1a80da09,T 7 0x1632be4fca18e91d62ae4dd1b 107 0x800a0201005 112 0x821a04d209] (by decide +kernel)
private def s184 := R 7 [T 12 0x9f2cc30c599be29c5b8a192b0c353ccf0c31665f8648c59a24e855ccd05a99a30c468bf37c37c5f9a218f2daa192b29e5cc5f99e8682dd8317a1ca4c90509296b2aeb9841975132a199e5c820cc196b16aa194f0a7906ad8b591124a53cb295b2e2415732962fcc7 117 0x400240200881 105 0x410010410d40754585,T 9 0x161304688bd15a32c9a8b095f28e7a8e1 115 0xc004800802011 116 0x20ae1a8ac21] (by decide +kernel)
private def s185 := R 7 [T 12 0xd985faa61bc28ccf8b52d20bf34c59afe19e34c5a8ef17e32462b1255cdf1312d26245745a4c89891a5c91510df5a454c5a9055759d36613237d8750c2d268868969574b594f0c594653cab96937d4d 112 0x8006004010801 115 0x1451d7505843,T 7 0x4ec59ca4a9a16e344b39555acba8af8cd1412a2b38c59815d543 100 0x200004044030000801 94 0x208ec1358ad8021] (by decide +kernel)
private def s186 := R 7 [T 12 0x17a32c6b9391391d2708f507a8d74942c477ac24e5410e11ae30d051390c937cbf87493935c3a46c9c29a85249bac22924dc9f9d28e8a79371ae1928e9092ce3847a8d91091c23d4c753417a3446c8c9534a38e90b69093a42ecc116e4946f9864c4212434df10532c928869d2708648e13d553 105 0x204200800401 109 0x1011550d4571101,T 6 0x1f257cdb1312d653d4b1c61652961b6ad96b51ceb 112 0x4404010001 111 0x5455575058411] (by decide +kernel)
private def s187 := R 7 [T 16 0x1531a61ee2346e93f15615e7d8d31491f62d65d4658c32de4fc5c8d954c34d5b37c37cc947c3dc678c70b48a350cad8c737caf94b0c29912e656cdf51c34c5d95f4fd0317b1032b64e5472ae57c9f82f4a69de1be534fb1392d6ad8adacea9a1e0bc97347ca390d2867d84fcfb0d31928f9be1f656cb38cb43d33 128 0x100400401 107 0x400004b04f629ac521,T 9 0x14349c50c99a7630c6784fcc397f1867b8eb20e4cd6b 94 0x101100400080081 91 0x1043609a41260021] (by decide +kernel)
private def s188 := R 7 [T 14 0xa3344748d91c632c1469586f8cb3ec8d8e30549370a94ac8d9a2394658e3062a566c94a0c528c2a66f8bd1432a6688933ec8d8cb20e20e3dc8d9c65ca9e0bb2d4628629be1d22a4e50a9172314294639ca658bd13d17e43c8385fa566c87b9c698820646d670a517aba8bf3442fc958bb364658e31ee1f62cc7b8cb3a51d 91 0x800a02010000001 97 0x410d0269149441,T 6 0x26aab8a78cd50c32466a9a4e4f7 113 0x103002028001 112 0x80821a80d209] (by decide +kernel)
private def s189 := R 7 [T 16 0x2fc5285c96e14d2cab49392c54f16951cd70c127a55ca5a6e2ce4dc669be26e38c14a24cbb1322dc5f9b20a78bf23628c5796e5c8ab1626b8c10a78bf2dc528578b32accb15f28626c9b95d37d070558ae94146cd70618991962fcb91564dceb1a616733e3f98d2ae6fa4e1272ac1a66b9272e4718a88d94dcfb 114 0x81001014001 94 0x80212886a0368248401,T 7 0x28e65857cbf2662d64f50f30c698cf 124 0x80004004031 107 0x4114b4018c771] (by decide +kernel)
private def s190 := R 7 [T 13 0xa18b72a632c2ce29aa58e95fc5a5af14d1d2afa56157414a5838ce928632d0353c5ccbf9530b728656c598cb2a6b38a189e9672cd5f147186a7829d5f2ce1b659ca9a8e53d2b37c37c2ba929571d2535472fc1d208d2ac6d8c337c26cb751c1b617a394bf534624b493d0b717ea69d2494322618db27a6f9614ad37 112 0x24004010021 115 0x41157401851,T 6 0x59cae9712ae7b903 128 0x80204000400401 112 0x186825b84d209] (by decide +kernel)
private def s191 := R 7 [T 15 0x1571571bead96b0dc975306cc864af619a5354950caf818e5f567292a18bea8e8383bc3646e9c757d992faa582ac6e96720ea195f2961be41d4740ca9834cbdab657ca38534b5ab659d5343c5cc2aec794d1572a2534b2af6a18b994357cb58a19852d6a38d19852e6a9a360d32be59d1f1ae51d33 117 0x80200200801 112 0x4200002000025825b14d609,T 5 0xa194d19627652d5314329654d61 103 0x808806004001 94 0x2086c13482c8041] (by decide +kernel)
private def s192 := R 7 [T 11 0x15613e2e4559460b90bf2ac6e9469c851a9a26e4342fc66aa62e5250b919215b54c5597e6f862cb90ab97ea9a220a312658ca993615313ea194e2a69b854cc51b2286669de1552aea990d2fcb70bf0a998a334ef0cd434e9 112 0x8004004810021 97 0x11455d0161041011,T 8 0x28e7a8498ae98729e5b57d26a51ce9 103 0x4000808812000001 94 0x282086c1b482c8041] (by decide +kernel)
private def s193 := R 7 [T 16 0x17e4149e8f706f8af70ccb8a8ad61be2bc48b022665ac2fc888b52d64f8998b31be2fcb58c52ac374c331c2fca593d2f46644f4a0ad268aba2ba19e30cf70438c32baa79bb19e65c7a8d116e5884b99b26e518a796b13e26e56cba9867494b1812d2574a09894f503 107 0x100080480200021 109 0x84000010450d2061061,T 7 0x57ca3a0626e50cab9471567d89e85a8a728d1b 91 0x800a02010010001 97 0x410d0269049041] (by decide +kernel)
private def s194 := R 7 [T 12 0x9a8ef18a2a4698d4888922222c08b087797b5358325457c3249ca6a2a4b691f1f64344d4a68513141f48f96d272314869a6588af8b59534442ac1f44899e1ba3c448abe15a375954d42d68197b0df1563bcd3266a382be4d4b11b22a46492a26a0da5a4d32b4584a98ab1e22a4c5534e9 97 0x400030020080040001 82 0x808629681318840002001,T 4 0x14715d2f2a5951 105 0x340280800401 101 0x40010430d007119401] (by decide +kernel)
private def s195 := R 7 [T 16 0x1432e24143345fa8217519aa0905296be8a79510b31ea2fca888f96f21c4f8ba9092fa55a82529a117517e18a74951296888585052ea59ca59571b242474a6aa98a983a5534d4c314123a4449a99e25618b2de435872b6a19630c499a3a46caa610d19ea182a5435d450d0527a558a989f19e17a5046895621a58cc352d47 101 0x2402008040801 107 0x4104740184141,T 7 0xeb1352946e82a46ba3647c46d0721c3ac6f8991ba1c6304838eb294a3 91 0x800000000808802000020001 88 0x821b04da1920d0c1] (by decide +kernel)
private def s196 := R 7 [T 14 0xc329ecc8a930a2ae2a46550915730e58ca59431d627e3acb39855ad895b419a244b18a9212c4854a62b2856cb594f6644146d9f219ac2864c829751147c98559581031c6b8c526cbd96b0c71be30cab40c172435032a66582acdf4ac204c29811f218686886ad6758314589be18e2bc4794e424618a936c4ac6d8a934d69 112 0x8004084010011 115 0x280691c7401841,T 5 0x16b16337c618a49474cc3dd41 109 0xa0024280001 107 0x41043411a4561] (by decide +kernel)
private def s197 := R 7 [T 13 0xf91ae18a35c68afa5342da5a88d30a334628818f9594a6868903103594a6986c78b48749de3dc698649be35c2ea335031de3e46899e1de3dcb75dc2ea37c7b8749de2ea81881aceb48958a91753bc5ea6218b664b4840d992d25f5671d2b08b0aa2af831434ce90df206b3ad219a4147b8e91852fab3ac231a614be8f50bd2ceb295d4c553 112 0x80004064010001 115 0x40001241143401841,T 5 0x19e2fd3711b37c4ccef 97 0x100000020020088010001 92 0x400080208a5a00c60908401] (by decide +kernel)
private def s198 := R 7 [T 14 0x54d110cd8b15853528e26aa683146f9491d255c5e9614d4314d28628bd2c69a93f534af0348a90f22e24c98a152264c114f2aa51c5b5573445e8f914b0f960ca39d21d25845e9412961f2ab9474d42f4a78c4aba294b88c52f6a6a3a2c255c7494706896ea6832c5b97a2c4a68d950455ca68a698910a32ce94d509 115 0x4800802401 107 0x4354351585401,T 8 0x5b45e45d9d6748759be3042a2749c62ce35c2ca5b58916d30ab895138d57 128 0x24480401 109 0x412dc769049] (by decide +kernel)
private def s199 := R 7 [T 15 0xb92928394329a30415318e4fd4714a2dcb90b72c42542c2b48b52c4518c73142a23c8b9334292a195f16e544c18c516a688638cd304df14327e2fc32c5b8bf2e429aa391f1464fca189face2fcc502b4b0a8647c9f94d59c2e4848a55d45f9a220e29253d1b172669de0a527e334f71ea304d7 103 0x808806000001 94 0x2086c1348ad8041,T 9 0xd7182394b78dd0dd38ca990d0868d33dd43 128 0x24400403 109 0x412d8269049,T 2 0x9b94b 100 0x24044010002001 94 0x208ec1b68248001] (by decide +kernel)
private def s200 := R 7 [T 16 0x58cab91f2064fc5584dcb89d63ec81812634cb19d6a791f27e32c65c4d8d110553c7aa862c628cfb2ad6b0b69870be5cc638f50f527ac7a866183d43a5371a727a5ca8640ccf045a863ac5d8b323e08356cb191f1660ae0fcad91f0cd34c3a4bb50cab0b940c6789e8f720661abe1052d64d4a6a6e2c66649b8c74fcdb 107 0x80090220001 112 0x228a1a00c209,T 5 0x16e3c454cae9661e24dd3509f19a2acef 111 0x100080080a0041 99 0x40000041043401a416511] (by decide +kernel)
private def s201 := R 7 [T 14 0x2fa2dcd696530630eaa8c3ace16e26d5b060cc309b2ac5b9a61722dcad8e52aa16e374d117e26cdb1b137e61d034dc61c9b9570c51522f4778c718730cf70f72dd430558b734c2fcdb2069f8e095b2aa2d6b3836cd10db17626cdf30e38c136c599d18a38caa97b30c674719671d2b5a6e1ee3a46696750c34c5f8db4fd81 112 0x200004005810001 115 0x108401924d157401a41,T 7 0x34cad1962dcc9095296608e1 113 0x20003002008205 121 0x10452d0061] (by decide +kernel)
private def s202 := R 7 [T 14 0x3bcbf8a18544ad0ee3349e9493a49299e37c578534a98aa9653bc6fa860b73bd5b2d62a6b385e5432ce5cd5f0aa95f50d570324a699e6fcbf98f16932661ca69bea19672b6a38414b38779b63354d06d8cd33c6f8af51c50c61abe9ba361433320c337c50cc999ea997d51caf8bf15116e5eca193517f16e50d5f4dd03 117 0x200200881 107 0x842008401004555b5018c121,T 10 0x2a53f0cd4ac2ce52cb79531265a824cb52fc50c4d9867c935 112 0x204004010813 115 0x5147505841] (by decide +kernel)
private def s203 := R 7 [T 16 0x10d0f74dcb78f155c37c7ba361a237484a0e4940df25627e37cfb3042ae64caa9c93947888d8fb25641cc118a3caf20b7196ab8aba4a3dc818618cb17e1b499a3643c34461a0e548839890f159455c9291b54c3dc6f90f20e619320af98a3447aa4a46d690cb0fb3046f8304689c683a1221e38c1a22cc618a910271a0e19e37d1b364a5 128 0x100000000400401 88 0x4104825b04d209001041,T 5 0x5a46c8c295d2e2c58b49572864e56f 122 0x24010010241 112 0xa6825b04d209] (by decide +kernel)
private def s204 := R 7 [T 14 0x2f64cd372de3acab8c5ace0875a4a89391692a24e492899b3e7a861d3729650cb795724ac584ccc6adec096336c3bc7b86f9252665b847cd11be5749293336d770af1be38c5f8959031d636d1f2ae2ee50cf730c1051b25dd9d0d12bac5a6e3165a4c0a862bab9863d812fa5455b18b2eeb3836d814955f 112 0x40004024011001 103 0x4005124114b401841001,T 5 0x27c67aa613e21c558498ab51ceb 89 0x2402008040800001 97 0x10411d0061050411] (by decide +kernel)
private def s205 := R 7 [T 18 0x1a619e34ca08cd0a096729656c688c35ac2351114a36d790931b630c67a9a14116a36c8d1a66483f9431a64397226a19a30ce91ae36c3a4c928634d0d09293910e534e509326a324e90932e64d4b79ae10e1c4648bd16a5186b98613f35cd32ac16a55cb399e1b63a4688d35bc9f8a693953d53 101 0x102002008c00001 111 0x11474018417,T 6 0x57c54cb3a8626c5b857cab0c350d07 99 0x800a021040001 109 0x410d026947d] (by decide +kernel)
private def s206 := R 7 [T 11 0x3c8b511a2fc4b8b097554c4ac838cb23613358465907236dc90e2f2594b4855d47624bab2a2364fc5f85fa0614e958c30c530226e4ad6954c4cc9f9072064acada8ea68136598b38b52c65da6617626cba8bf40c504234c29c15e4cc8639615245c8bb89b6251b04493f17e25c5a9026e4468694ad5f 91 0x808802010000801 88 0x100000000821b04da39709041,T 7 0x618cf0b38cf5f4b78c7534162544b90b131d47 101 0x2002408a00001 107 0x4114340184121] (by decide +kernel)
private def s207 := R 7 [T 14 0x1f69f91b10713d2f250464a1e2364ac87933282668779071332a24dc83a1e6184dcb3a3643cd713717e4cc9f9f6b18b28b59432364ac7d93321e2ca9f99a10746c958bf26643c7d9861d23246191b21e3ecd75b443c9f9330c71865a48792b1f64cd6b0bd192b889593f1513ed6513f1e2a0a6226e3ec9589b9ee3bc9983250725650c749334fd1d 109 0x20020280011 112 0x20020821a00d209,T 9 0x28654c99ace0df18eaf9533065ad4f1532be5ac36c658bf2dd3f0b71b654cf7 113 0x2022018801 107 0x411434018c521] (by decide +kernel)
private def s208 := R 7 [T 14 0xab04ca9e49853c4f93612a539622ec5f8559470ab28e2749b04a926126444ab2e4b50a793a10f24c38c5193e2acb917e2ae52c719766b8a694b17e5949f9352a22b42bc5d9161562b45f8bb15ea78698ab13a2ec5794e14b28e25429c8d2e45796a64829cd313617315aa788b14e2d4ab15e2eccd 116 0x20400401181 97 0x451d006104c051,T 7 0x50cc30e53ec6fa6e0b755c312a99be8f92b 109 0xa0020284001 107 0x41043511a4561] (by decide +kernel)
private def s209 := R 7 [T 13 0x1023245b8719375ac99831c6986991e9c8998d937c5b8558cf304654558caabe33ce94d41de688c11920912965b55f31457cc196b31c678ca98319e7d85ad370dd274bb06f8b72c6af8c99635949f8638d926e58c9fad65585b8e91762fc468d9182374e3444274639330b6ad64ccab16516d5ace32be16b2667493934d05 115 0x10000c00802001 82 0x1208629680318840008001,T 4 0x31a3f85e94616b4ad69 105 0x18200200840081 97 0x101451d4161151001] (by decide +kernel)
private def s210 := R 7 [T 17 0x2da2ae59ca78b3abe1d23257d23c1f6575571ee57cb38b39772ea2f4b69652ba364658e9192a7aa651c2dcaf834c618ad69c66c65ace5dc538499832dc59c53aa6a78f709ab926cc2555355c534a9a8e5c8af8f70d32a6a79470c355c5b98e05fa9e51ce914732cf1 103 0x80080a004001 107 0x40000051147501a4165,T 7 0x29a0a8aa6ab8549531e2a6a562ae9a91b 103 0x40808802100001 94 0x202086c3b482c8041] (by decide +kernel)
private def s211 := R 7 [T 11 0x14716529cab8870dd31c2ca5c90d2c22be5acc70d917234464aae0b969c63961534ad0ab18e1722ac6393214e59c6395723d3905ed7714ea194d173106ab9462ba2da50d790b9176324628c75ac162324c730c5ac5d88f29ce9 109 0x220420080101 107 0x400005504b73db4131,T 8 0x5352b2e450c6fa6e2ac29ca08b519214e2aca31d237d53 103 0x80090a004001 107 0x40000041043401a4165] (by decide +kernel)
private def s212 := R 7 [T 11 0x15e2fcc910217e334bd1d22cd47029a474953252b26a196334bd2065b85ecd11662f4b88df20652cc304a8d119a6484d469a0e19a879031ca19a3952730c534998d727a4e466858899142364e52065b83a4cd09b15f2862dc4da066485fa6a10f206619a2112264bd2757d 117 0x200280801 85 0x810000411d027d459044081,T 7 0x434a98bc93f5ac8395715327e664ae99f62437539 76 0x40000004004810000000000001 88 0x100004104825b04d209001041,T 3 0x1d25f8cf 117 0x11000240200881 105 0x10410d40754585] (by decide +kernel)
private def s213 := R 7 [T 13 0x18f27e634ab987062c7b9b63d481ac2778b08d35fc62c2fcd309c8df2de5f9b640d670f72ce29a584b586490d19d5acb09b634d770b71362fc77b163d481ab60a696eeb87b9675f49a8c90f72b6b5829d8b16b17eb390d34c58459d3929a81a9e051a9e654ada7219a2fc518db494e3 112 0x201004004810001 115 0x1445157401841,T 10 0x30c6697515118e82ad65c4bb85ccc59d61caa1a8e16750d411672e64ad35 101 0x2402408000801 107 0x4104340185141] (by decide +kernel)
private def s214 := R 7 [T 16 0x2fcaf93d17309769c53caf8828bf29c50cc597f2e643b0e20a3349e89a96d17ea7a8e56c4d4b895f55cbb9be19634c5f8ad93d2ac2fc67902728618b32be50c9a8d3364324668bf12219a2accb19e748748828e953c2ad5b0a895f444ab8e94f4d71571574ac21c6b95756cdb 124 0x800000204004811 112 0x200088a3a40ca09,T 8 0x156a19513064d45b847d8326c47cbf 99 0x8088060001003 94 0x2086c1358ad8001] (by decide +kernel)
private def s215 := R 7 [T 15 0x6255527e56cc096d3168e95320a5249a8be86f2822829a8504cf9c230c84aa629258c18e8e8f952c425532aab59960e129e828a7a3a1d6384ada821c253d3537c3ac6f8b48b71be708f505f96e16752cad94f3046f8aa94b2da6da3a1861b2304659ae474758e14d561 115 0x4800802001 116 0x4020ae1a8ae29,T 6 0x176a9831c69aba29d430af13635d4b 103 0x818802002041 111 0x810104761dbd57] (by decide +kernel)
private def s216 := R 7 [T 12 0x394459a23244d4a398a14e314870c715328e528728a51f25d851ca52cc264448e530c28e528d92acbf0b6aa60c52ca295690a56249ca9a0c718ac48614b2b025b4a78c55a5470b3a725c5352c42d2324c493f5349a855a8e55c62ca7aa67b86889d0d129414aa99f21f2364ab96951d3d 111 0xc008020013 101 0x10c70d206308001,T 6 0x15f3325c96f0ef2beb08c7 122 0x6010010241 112 0x26825b04d209] (by decide +kernel)
private def s217 := R 7 [T 15 0xada0e2b4479652f44f8478df30c1765acb795b524ae96726a2d656c3124da6258ca798b43c35c334df14926a5b8ae8e530c679d619a34c67861a1e77830c5bada53c989eea185aca19d62865453129e1ca3456315b22227ca19ee9b858cad8cf8772b650c6b9312c65ba0e43c21ead93e33d3f 113 0x4000002002028001 109 0x11011511d0069049,T 9 0x2aa64cba9d232c555432ae2f45bd4d 109 0x40120220080401 112 0x80821b06da09] (by decide +kernel)
private def s218 := R 7 [T 13 0x186af830d6b1732c61623345f986af867c2dcc72c6635811752ba3a43a5050b916eb3ad2a9a9e177474604624d99d92fa5cc3f8c75446c8ba8e92ce4156954d4305ccbf09517ec18b69d22e256ccd0c79562ec599a359c324748cd5d5530b38a13ae5b866b4217e33456cbf9866498f57d49 124 0x4824011 105 0x490410d40755585,T 6 0x2ae102b090d28e0c950c498d331c2d4a795d1d232553 117 0x2200200841 107 0x5114b72da4125] (by decide +kernel)
private def s219 := R 7 [T 16 0x15d2ca56c8f93d29e0bf57417e2ac8fae24c55b2aa928c1aae0ae9572cc5fab61865952b37c2fe5994f2ae47d6b02fd0d2566fae617518a518b49622f634c728c925666895a7a415430e52ba3444e8b48d94342fc8297228663996312312588a798b2ae5f85f94f60c50d0514f2e6614aa98131231633d715d55305f8cf32d4b 112 0x8004804010021 107 0x24904b70195341,T 8 0x15f26a1cc59cb495f2ee53d371352bea9995 108 0x400060040100281 112 0x218a5b00c701] (by decide +kernel)
private def s220 := R 7 [T 16 0x650c33d4c58ae90537258cb78d92d29e97227a748999ba3142dc6f82448e91e578cf34418631474857b2e3b8998df15e7a837cb91d23753d0579ee33c6f9a2a182966895d1ba5bc579ee18a3745798e1a26782bc434ab2e430c589d2344629be95863c4f96f2be30ca09ee0dd4dcaf0dc8b268c589be33cb3 109 0x40020120080009 95 0x4115340184101041] (by decide +kernel)
private def s221 := R 7 [T 15 0x598c514a3445c8c92ca2aa4d4a696529e574344668c96c47f0599431622242bca1942668a50428f24247498a344648c48a52e569053c8d142628c306195e3146d8a13346883449d11a334529922aca30cd1a2324eb0a9afe3a4888b896573c3a49eabe1a2a18ae9712ca5549eb124d4b5 111 0x508008060003 107 0x104350184101,T 8 0x8d8ef14126a574a6a1e4fc3bc9f96e1de43cc3 113 0x4000012002028001 109 0x10010410d0069049] (by decide +kernel)
private def s222 := R 7 [T 13 0x4cca19271a624e0b54ccd198353c930a18d327c62cab93114f3d6a18f60f61dca79260cd6045a4d114a5885094314a5a4bd51c57c24a2d452afe2bc57427d3316a2955f51c50d272ae0b314aa395737c57ca182f58760d4f2dc0bd1fc4f8af51c6f8a68bd53cc3 99 0xc00a020040001 103 0x40001047409f51641,T 11 0x1091aeb895d29e3e47a96d1c2a382f4688e94247a8e10e953d4d 115 0x4880802011 121 0x10550d4561] (by decide +kernel)
private def s223 := R 7 [T 12 0xaf9372566f86694f196196304668b31ca6f85e8b31ca11667ca92fc32c9749c53c53ca70a09d61824d4b694353cb1ace14353cbdb0e4dc28cba8a199a29eb38bf49d0f14f1f637c53c6fa4e1be34cb5a6e43cf7 85 0x1000020028080010000001 91 0x1043409a51241041,T 10 0xd314e30c9594f29a29e4fc5c95a0549869593f1f69c8c106394a1bccb 102 0x80001001014020001 91 0x1001045043401b65751001] (by decide +kernel)
private def s224 := R 7 [T 15 0x699512ae6d8b71569b92b2866f855ca596f1be3a46c8bd4dccf0a38772fe5e4699432ae6f87499e9f8bf0a995f37c578bf0748df3eccf1860cf16e2fc6184d8a72ac499be0a733c4984d8a72b6558ad96e749a631228288957137256b58b3a9a6d850cab21a65a1e0b921aa395310f15f2ce6fa5625657d3712b4cceb 102 0x8000001001004400001 107 0x8001004115f4058d121,T 7 0xbd07795f2f457cc950482911 113 0x1000a002048005 121 0x11550d4061] (by decide +kernel)
private def s225 := R 7 [T 11 0x66c66d410b91862bccda9a678698b38578b952cc71de2fc9b8324f70c75d463463ace2fcb70444b93a42e4b6aea2fca599e0fe172574b72862a44d8ba8e931c6094b30d5f 113 0x40002012008801 107 0x4000004514b4018c121,T 8 0x62cbf851aea29e5d46197e2c4a58c4a7a13a2c4e9 107 0x100080488200021 109 0x4000010450d0061041] (by decide +kernel)
private def s226 := R 7 [T 17 0x2361d646d5709596728e578a991b33cc785ecc7985272a89792965756f1871c6374788b39f652caaaae13638d5f3dc33c4792b0cf16e7d9030ae9692aaa191b15f494f74dc51ca992b1f640cbf0998c346c928fb16e304659ae1ee40c55d552729f860cb18ad196304a9aae4e50f 94 0x100100400000001 100 0x4104004104825b0cd209001,T 7 0x2ba14a6c9050ad3a4708618ad14a648dd 113 0xb002808005 121 0x10450d0063] (by decide +kernel)
private def s227 := R 7 [T 12 0x15115150c16ec48344db3bc5acbc9892d236d4305c8791a26daa2a685d5432da0db50cb6ad20c119a558ba9062fd892e21b659d5154c5b412ac4969272a18ef2a259c5b45b9512fc20c2e2344a8aa656cbf36d471511de1bd2726da864cd41 111 0x8108022801 107 0x4114350184521,T 5 0x62c9d0c917a558648cb1a2a9961 117 0x2200280841 99 0x1043409a51f401] (by decide +kernel)
private def s228 := R 7 [T 12 0x54c6b94726e18959cdf16d3129f85686f9ca2e42b4f10ad24a25c9c9a27b8eb125272304344609be8187b85399e35c5f8df46c3945c8c10b93446c93f41c2a65ed393124350f 128 0x4000000400401 76 0x100004104825b04d209001041001,T 7 0x1f620634d6f1031f650d372c20ad98634d3b1f62ccab 107 0x8800a0210001 99 0x1043409a55f421] (by decide +kernel)
private def s229 := R 7 [T 15 0x638659b218e6b84fc6796325450468aea14f2d657cab13f51c67a96698958d109d909296959351a22ea4eafa1474ac504d146c59cc1a9217e17e14323662ca6aa25e5672f66888f8bf4d4334a58bf0b346d492ac2ea52d2b26a345370a18ab60cb38a196252c668bf31ceb 100 0x4044090000001 94 0x2086c1b686e8001,T 9 0x2a64acbd8cd46c0bf1cc5797b2accb1e216929641c659ea6986693714946cd7 84 0x40440108000010001 94 0x2086c1b48248021] (by decide +kernel)
private def s230 := R 7 [T 15 0x778b71271de4cd7f0e519a2e427ce909baba2d49994f2a264a361725a42e457a3613e749961652ea5b4a89d22f45c8cd0b517ab488d9271ee5443dd4f325110c519a3c4649be0d34ac9b9731692e257ca5a66a682dd9714aab853c5455346d39 99 0x100080080a0040001 103 0x40000041043401a41651,T 9 0x558f51be29a2ac2acdf1b295874a6a3446e91b 103 0x40808812000001 94 0x202086c1b482c8041] (by decide +kernel)
private def s231 := R 7 [T 15 0x2be2ae37ca6ab605697231d9906ead2644ae9654345ccaeafaa1814a31c4f4b950ca3b325f50714314357c37c9c90751d031e22ee2865cd570cd18e55ca48b92725e4574b8985292435730bbae6a1abe16550cc898527aa3a362b655d0f1472062ce87aa62361de57d4315f53533 117 0x2000000000080200200801 112 0x200002000025825b14d609,T 7 0xc0992364604a7af20d31a2568cb1be36d49 115 0x8000c00802025 112 0x218a5b00c601] (by decide +kernel)
private def s232 := R 7 [T 12 0x5eca32ae4cc458d311e1a62a42dd9f1572863a56f31c3045b9ae0c129a50c4d98e2765b93e165292a194d0a193559439aae5785ec629d25342ccb70bd98ea186b87311631c578b355ccf 109 0x420220080001 111 0x10105761db557,T 9 0x5244692b18e14d18a95a3e0bb1969984d9531535dc63a3650c5c4a6a5677907 91 0x808802000020801 88 0x821b04da39609041] (by decide +kernel)
private def s233 := R 7 [T 12 0x1895544145acdb0d70b31ae554db28c2de5a4bd96b36c6c95aa6856ca89ae2e25bcb495116b1a2aa95b36d1115d0db19eaa94d0b5aaa2d6ad94f29a574d30529821b65c8b5192345510b9963544b295d4d4df0a89b63445ecd71d62e26f853c36aa258cd896b352594d095d4d557 124 0x284004811 112 0x202008a3a40ca19,T 9 0x14334c5d8ab0d328686850c929d617228c588bf19a69a6e1a6b7953 103 0x40800802302001 97 0x451d006104c011] (by decide +kernel)
private def s234 := R 7 [T 12 0x4c9ca2a25eca19633e4584b4a1a0a92a22e4d740c1de435612a233261d650e51f24356309eaf654569038d512d2639871ee35d730519de32c6e8e31ae3259b33c6148685ccab186c785d58f0f71be63cc31743dc779261f24348189290d33ca510d1b26487c8ef21a5baee18e47cc39970ee3dc2e83dc66a0619a7790d24c58c718e690d40ca50718dd23ebd90d0e31dec296e0cd40c868d93255f 112 0x81004024010001 115 0x40041041143401841,T 6 0xb72ce1f25a5030c32a67b8818d137c5a4d7 112 0x200080004064010001 115 0x1241143401841] (by decide +kernel)
private def s235 := R 7 [T 13 0x46c689091531e246c6588d97e2a646cb749c578a48dd15f16727d531530f11ec4fa8e0b52d2a39270ee1e2ab98628e9d85d5532365b9be09b0fe2bc6995a26474855d5f132534b717e1793a45b94349c0fe27d5304f95a2d4528bf51c618b737cc717d0b51a28d8f10a5a8620c498d331ccf 100 0x6044010020001 94 0x220a6c3b682c8001,T 9 0x1090b20c7106518bf64462c989773a44c53d20a20a2fcdb 112 0x808006004010081 113 0x1051455d416505] (by decide +kernel)
private def s236 := R 7 [T 14 0x15f0fb2bc40c8d97e9b84dcab9f640ccf02fd5f46c22254c9aa6e51d032ae6f854cae947282555110c496b4dc5f8afa566f860c5393d4dcaaaae3225ccaaa9a32c3245a95726ea1a1e15326e5449a9f633c52d030cf3a46484d4fb36428e4ac294b762454ca39572f24dd3516b28ea1852981544df1a21374d43a55f3ad1f 97 0x100000020020088000001 92 0x400080208a5a00c68b08401,T 11 0xbc9be394868eb1b2c18bf2da64429a35d3713954cf7 128 0x24400481 109 0x412d8369049] (by decide +kernel)
private def s237 := R 7 [T 14 0x27250cbf97154c4e4a1a8e5ac2fea997728e5ac578a39be7d8ad96b16b27456c829722aa59c624bd95116e9c8c495137c334649d22ceab96b11116e9aaa60e954ca39712ae5ac9aa6e17515a26c5d4d127a5cd5309a8d321a618b715665d831752e65954715334663d6b50d0f 117 0x100000000000200200881 107 0x802008501004555f4058c121,T 8 0x1395bc5f85b8c52a250ccf1431512866ba363ad57 128 0x120400401 111 0x10904b719b413] (by decide +kernel)
private def s238 := R 7 [T 12 0xdf0ab32c0b54454f16152cc09472a268853ca8947264b488895214b41c6f8f262855cbf2ce3dc6d865a965d4c91712a2414a39a915f2ae51ca8b1229e544f916d33a604a894f324c1135095169314648c1322a78c48afac26454b0678c35a49a99151ce9 115 0x8000000000c08802001 112 0x218a1a00c703,T 7 0x55c54a6616a324a390d2bc254559be29a37d03 95 0x10000c0080200100005 82 0x808629680318840000001] (by decide +kernel)
private def s239 := R 7 [T 11 0x1ee29657cd319d2e21ee5d4b3af2296a48baad2ab8618d306889f10a828b4ace15e20c5d9b6ab96e18a3442acbf2ea60c6d8d30c533aa5a0e2ae6346e8c918a36452cb50db32252cbb1a6888678b713a32427ca798a1b61f4296629866c86e8ae9812d2628c90c90be4e9763dc3246c8ad1331862bcc534ce9 115 0x10c08802001 96 0x40010000218a1a00c7038009,T 9 0xe52ba43454cae90d2dd9706e9b654c7494921ac482a6608e9444a391d3bc41551 115 0x2800802401 121 0x51554d4561] (by decide +kernel)
private def s240 := R 7 [T 17 0x27c5f95f3ac7793f13f37c28e778bf27e29a5e4649721573bc5e4eb2824eb1614a3245e84297b11652c6993f17628c5e8a92e43245497b1625b49d6642ae2e44e95f52c37c7b8e94ec5acaf98d2ae958c8979282ad82345c89d52cad9575b57d29218d12255d2b1572f63dd4327e52d6f0b7a864fcc7 109 0x220020c80001 112 0x2825b06d20b,T 8 0x4d9351a2a193b17e1a233459ce5286938478bf14e2dd03 85 0x20028080100040001 99 0x1047409f516401] (by decide +kernel)
private def s241 := R 7 [T 16 0x254b517e344538a79412e46088897a698494d319a3a4b30cd1a20d1524a7a360cd1b25da864ac2828d9111d24942ec3d9be6992618223e4dc9f93512a10e255752ce2fca59053442ea5189a92a52c828f734c18e4d48face2fc5254b3641a63654317520a3dc9e8bf37c6092526abb95626a2fc9f 119 0x90080221 97 0x410410d0071058441,T 12 0x31cab8ef16b2f68386f8ef4ac878fb1c61d2a98f70f740c1573bc599474ad4b 128 0x4400401 107 0x401004114b629a4525] (by decide +kernel)
private def s242 := R 7 [T 15 0x3443089719e5c8cd18e778bb92b2c61b6b4a865ac3342fc7294b19e5c8b58792b464aa208769c4e5831432a253d4d17d33c31c4eae21724ca8e17512a52ca8a865351d0b58a32ee55ca3a8629a4e55150426e3164dd4d2ae568ba85599a36c61a3626e17e36cc74e55f 117 0x2042008a1 107 0x4114350184121,T 6 0x56c658bb2a62de1965a98d2a69d8fb 111 0x100800a021001 109 0x40000410d0269459] (by decide +kernel)
private def s243 := R 6 [T 10 0x3643445f49560c15a6c97e15a2157507917529a2b4a90a96246c85294d2c22b4a7a9216e5c99a15a334524a78abaa64985754329254c2fc62a9ec78668c55f4e9 103 0x80c802010001 94 0x202086c3b682c8041,T 9 0x2f614b27ac496a4ccb49d21d23dd390e91b64f511 107 0x100004080080600021 103 0x101043501841101] (by decide +kernel)
private def s244 := R 7 [T 14 0x14320e444a697611f2ee4d543256578b693d29a6082ec9b9574ac8f94121e05caca5054349ce514f2865b48f8a724e7482bc9390f20e2757732c4ac5dd432826688f8a794d27a29a335774acc70a48c72da29c9e94f5dc4f4a0a4e43c8f8a78fb23e49c49d831a113a444a48b79994d57750cd3 97 0x20020280400001 91 0x1045045043401b65751001,T 8 0x7192b1d63d42b655c639614453f2aa18b2c65dc828f744551 112 0x1000000004004810001 115 0x104924d157401a41] (by decide +kernel)
private def s245 := R 7 [T 20 0xb39d62ecbd8a319ea194f0cf146a589b94b19e4ec5ec2be56ca8a7675826cb552c9f4d428c5d93715f19ea582eca58cf5753b2cc2ac16a3644b8e917637c9f57c334334b312a9d8b74fc28c554a49932f653c9f9632de2ec518b719e544a6ace14633d752966882dc9519a031abe5349f52c518cf31c54ca888329a13e58c678c314a2ec5f8b50952dd5f0df4dd2b 100 0x4044010002001 94 0xa28ec1b68248001,T 9 0x50c9594f33c5d8af14f2dc5f8df 113 0x14000002012028001 109 0x20010011410d0069049] (by decide +kernel)
private def s246 := R 7 [T 15 0xb70ee30c658b305fabe688b38558cb16e30cc70ab2cc2ce558b399268a4e16749d3b0d119a068a8e55ca69672be4393b09b27cc907f0ae55c2e54714e2ecb70cd17e5d4ab97f28e53cc34ac15f32459c5d859abe2fcb718695a6627651d03 111 0x40000800a020041 103 0x1043509f51641,T 5 0x59c30c688688bd5753710d2ce3a54f 112 0x8100004024011001 115 0x4d24114b401841] (by decide +kernel)
private def s247 := R 7 [T 16 0x30d4f2e650c16a5f8b70b52e27194359c16238c61a9e2de57c6794d2faa193724a26e50d7b2e216e14d2724f9c62fd6734417e334318e31a230d3731626eb996d0cf186a785d9471472fc66ace19ea19f20c353c30d3706295f2fc5bace19ea19ca08f70462854a623a4b986898715629aa7ace50d53 112 0x204024010801 107 0x504350584115,T 6 0x16b2f618ea18bc854d393442ae4caba3252b 109 0x220020084101 107 0x400005504b73da4121] (by decide +kernel)
private def s248 := R 7 [T 11 0x1a6818e34dc166166558c32fc364639333341625b8e317ec18aa8ad9555349c9715d428660c38c5f8b37a4b705996e16655b1e29e534b8afab39be55c2fc66820c6689b1322cc6897e5b85f94b2acef 122 0x20000010090045 107 0x4004104115350184125,T 5 0x254588604952e46485c89518a324e9 99 0x88108020040001 107 0x5114b72db4125] (by decide +kernel)
private def s249 := R 7 [T 11 0x2a61d277abe14333d572ce1c62eca98ab867abe6f8bb95f1b677a5615f1b677a6640c50c5249e8a88ef1a6b39552d6a9a1e52c24a3a5531432ae9a887933236b582d4e90db46c9990357d37 124 0x20000004004011 92 0x400088208ada00c60908421,T 6 0x2cc57d433dc5f8d705fabe5dcdf 109 0x20128080101 112 0x2821a04d289,T 0 0x0 112 0x8044004030011 115 0x8175557701841] (by decide +kernel)
private def s250 := R 7 [T 11 0xae98750c7493924a5ac2d6414cf1be7d87d8af9690c32eec996b4dc2fe37cfb5545dc9c96549417e698b715e37cafab62a660caface06889f31d8f0f75fc30c68abe35230c234ad192344cf0ad136344df50d1b 117 0x8000000400200200881 107 0x8401004555b5058c121,T 12 0x2ae32c8881c6888cb53c9f9572969a85b911504a392506d96e1b6628b0a6a52d4d 107 0x480080240101 119 0x4354351585] (by decide +kernel)
private def s251 := R 7 [T 12 0x5342fc998d71a61ae49abe2be5e853d2b24e15f3068392721e5754305e8a7b0683a6640cb7099a0e53cb58669731a6a183349ea8687853ca1b062f4b8a4e0a763c5f98352cc30a796716e57c81a862e6544ad8b729e55459c5b98350cb8a4e0a75acaf8bf30641c81a964ccab 117 0x800000200280801 99 0x40001047409f516411,T 12 0x1712ce4e467a364ac4dc5fa0634c34c7b8c719655d0f02bc998c71765b8d32a2a695717b26e31c69a3650cfb 124 0x4004011 107 0x8401004114b4018d737] (by decide +kernel)
private def s252 := R 7 [T 15 0x928dd0ca2d62e2605251d255c9c94d26c4e4d113929a3b858c62d892d64d8d11631862a2a98b90a9936628d14942b6ba9652d25ac689512de9c94d1d29b8a983152529a16929a5c9be3446e8e94dd730b918a3746886891eb38aa96712529ab197314d56c314578a93a4ef 109 0x40020024080009 95 0x4515740184100041,T 7 0x6c4c68a30519b62dc5cb1608f6356f05b8df57ce3 107 0x10080080620001 112 0x2a8a9a80c209] (by decide +kernel)
private def s253 := R 7 [T 12 0x608bd1412ca2f6a6b2629ab187793d2daa98e308314658ca68e32bc5c45e89c8d90bf19e32ce917a9a83045e8d9136bd8ef16729e9aa9a1baa0a1226a44428c928cb2ac3049d062a225349aa6e434719ae22250454ca09de0df1ae38d055b531 115 0x100800802401 121 0x11554d4561,T 11 0x4b8a894b15b50cb59575bc3f8848b933c12ea18c32bc8393f 100 0x4004010800003 111 0x820904b709a413] (by decide +kernel)
private def s254 := R 7 [T 12 0x1d6141312584849d62c2819621652c29a83b8870d929cab8c750433c7290315e34c6395751cdb0848cf29ea091d52c16b1b6a98bb94f5ed411b5282585353dc15e6194709a9862ccf706c8af62cb69b634d05 112 0x4084010001 91 0x611c7401843100401,T 11 0x27c27c5e96e33227c648bd162498c33160a31be2fc9f16e58c4998b1868684d44d57d21a4f89331630c9d 101 0x4002002408010801 109 0x11455d0061041] (by decide +kernel)
private def s255 := R 7 [T 11 0x29c6388f1662fc5cc8f8bf29e8d85f91f29e0b35ad6737c51cb38cf32c29eb596e1692ca7c8b29ca2d651c67aba19eb3a860a397eb9837cb317e17e33ccb59c1a26f8cf50c5d4b496153d53 112 0x1004804010021 107 0x4904350195141,T 9 0x4d4aeabe52cc782bc6795f16e34cb915654d3b 109 0x20028084101 112 0x2823a84d289] (by decide +kernel)
private def s256 := R 7 [T 12 0x5d9312d229e2a69b96709da6e59c931432a65b8a699b2ee4eca9aae23652ca68df2aea3a5613e2dca3a920b74dc4ecc797d16eab869a8e5989b92b2ce47c59c26c9518a3354704d92a3157d1372a634c5996e63858cb9a9e50ca994b18955c624a4a8e4ed35 103 0x808802402001 94 0x202086c3b7eada041,T 7 0x1670bd1aebe91e17a394519564dc2b4728d720a51cf1 105 0x1000a00204800401 101 0x11550d416311001] (by decide +kernel)
private def s257 := R 7 [T 13 0x2ba594b68629d9604b385d486967604df1671bea88675815345ccbbaae02d4aeb3a5c86d96530a549991b2314b3a221b619e2fcb298b112cc8819522e46c96e21a59c2dc5a8bf2cacc86d8bf2ce5c8d937d61 112 0x200044004810001 115 0x1665157401841,T 9 0x14d2f25c4b4a661792d274860969414524b8a9636ca89862d619e5c5b31864ccb3 99 0x100000c088020010001 112 0x40010000218a1a00c703] (by decide +kernel)
private def s258 := R 7 [T 12 0xb32b55350c53c524a594f54d1b18214f256a99d22d25c5250345432de58ca7a3649454cb7aae172bea8207bacaa18b29712daa593f11b504a7a2222255d35 103 0x900802210001 97 0x410410d0071058401,T 9 0x5ec7b9431815dc3dc5f97519a67817b5f5b539ab492502e98d63cbeb02af96b 112 0xc0004024011001 115 0x4124114b401841] (by decide +kernel)
private def s259 := R 7 [T 15 0xc18c30b295126a5c91b21a6782e45e8b51763bcbb99e3165b98730614e2dd63186af833e5dcc999e5ec6598750c74ca190d30cc1a8e04a9872b6b294d60457cada7228665c2ce67abeb48ba98526a65cafa923025248895b5b553 117 0x4000300200881 105 0x15456d01630585,T 7 0x3a4718a612e478671460da1a657c9a96a28cdf 124 0xa04004031 103 0x1005147501941211] (by decide +kernel)
private def s260 := R 7 [T 14 0x1b6364608b52c6a5ad61f62d43043097f37c2ac67ad6324234b78c93a463c3dcc308daee4ac7b8cf2ae6f87496a1eeb5a860e93ec5a96b52d5327217e2bc6d84e8c917e6189f153206256b99430b33662ea52d5320658db921c4e4d087798b624b597d60c136234608a1b0e438b288d2faab9a51de6786d90f16a3bc46cdf41547 102 0x100000001021004400001 107 0x101014114b4018c121,T 9 0x659d603e8c3162a695a32c5b9b60b74acdf 123 0x8188023 107 0x411434058c121] (by decide +kernel)
private def s261 := R 7 [T 14 0x1432aa4ac2c6a194d2d22d29d8a993b4cc29a33dbd15329ad396516d2a24d53b0c516132a6249d9714d4b68cb4cc32d4355cdf0ab94d4ac1b46394d2ae5a467cab9694ec1552e5892d253468a666f8a59571574eccf1751312b6504a4aae534bf51c29a32d571574ecd7 109 0x20220080001 112 0x8882bb0edaab,T 8 0x62449caab2260cb11271ae16e528c32fc26e5886798a35c509d21d2624b896124e4cccd 111 0x804a020009 109 0x4000000410d027d559] (by decide +kernel)
private def s262 := R 7 [T 13 0x608cb2365d45e99e0cb2366795e2fc2ea2f46591b33c9b85e98e0c11966795e15331c32ccf2954f0af1772fc5e8931432da5eccf3340d3236638bf53c5b43a465a6a8f94314f4dcc30a18cb17e196a08c49611969a986236334334a714f282334c7156b58528cb286264608e951d27 108 0x40040500001 107 0x41043511b7575,T 18 0xe541d3757419916659cbeb3a62cd384f9a31661ecc5b263ecb59632fe5bd7956c58cb78b59632fe5bd5b544ab947 128 0x24480405 112 0x20080a21a80d209] (by decide +kernel)
private def s263 := R 7 [T 11 0x50ceb0bf18617e7599a12651c648a79673accb07f28619650ce933c2825f8bb0a7abe5b4c494330c50ccf05e56d53c5bc67a8659ccb39416aa19a213e24c3d8bb17a2be54457cb3a862a4c90a792621ccb15f15f26c26d4330ce3 123 0x408048023 109 0x450d006104d,T 8 0x312544594bb8314c35b498a22262658989d217162d4d 112 0x28006004010081 113 0x51455d416505] (by decide +kernel)
private def s264 := R 7 [T 13 0x18a07724c818a19832a6419a309f10651824cb596a374828831464d98e10623c4aca79365b84d8cd9932a652d2b04b9bb21c6494d2bea18519434dccf09b09b116499be1be4dc3b8638eb20c33c7a8b717a52c8f15b26cab 112 0x8004024010801 89 0x10450d006104140141,T 9 0x24c5299926a3c42824d52727e648b390729a24ea1a76286a996b 81 0x202200800100002001 91 0x1043609a41260421] (by decide +kernel)
private def s265 := R 7 [T 11 0x668a7b0651c14ea98a34ec6986084e8b923666a0626e5848d8b92ba5989b95327615334a4a8a52e4d1053cc517e344759725843a5371ae9a84cca9a9e4c430452b060b3374eb0c1a5640ca9971334c7 91 0x800a02400100001 85 0x410d026d459040001,T 11 0xb99772823455131257cb6b0a18a364608e51a2ae83351b13a2ad67 109 0x1020020680005 112 0x20086a21a80f209] (by decide +kernel)
private def s266 := R 7 [T 13 0x19311d3025b4669a650c1823255d2cc14114e698a32c43345c9562725a4608d91725b8b4941294e50b90bf1ca2cc608b927c26c5996e1ca2e4ab14916d5a45c9620ab14a2d4df1ee649a21512e255cb18a19631722fd5d0b1272b39d62867b8525431a67297a0628c11a2588bd1922acd30ab2ccc7 107 0x100080480a00001 97 0x10400010410d0069059041,T 7 0xc0ade312a988e9c629a6254111126ab090d 72 0x8040040300010000000001 90 0xaa2aea03082000001] (by decide +kernel)
private def s267 := R 7 [T 14 0x52d7d2c22fc5caae2964f56f1572965bc9ea6e0a58f527a63ade23a5349289e9be9b84147c94d2f6a78b88cd5bc9e96ec18638e919a2865193d17e13d2ba53c5f8b7a964dc3a4c74447c8639572962fd4d0c72e228c5bc9ba962fc74a6a618a79632b6574b8863a9a52c9293d2ad77 112 0x6004010081 103 0x1041145157505941441,T 8 0x1a35aca596319311e5fc59cc18c71eeb58a6a9658d39 115 0x1000000810802005 121 0x11550d4561] (by decide +kernel)
private def s268 := R 7 [T 10 0x849313ac5186892537c37c68a7e2ba2e6a894b09f18d3dc9cabe5949f9721be39463c9f86896737cab0ab93f1466f93ac587287589f1cacf8758e51525f8cf0d91d6394548989eec784c47295d314a195137d7d0c52a250c2949c8f71d63755f15137d1b 128 0x120400409 112 0x4825b84d20b,T 6 0x17d16757d432560db50c31d4d1968f8334a58db31c2ea5a4cf54d47 117 0x202201881 107 0x411434018c121] (by decide +kernel)
private def s269 := R 7 [T 17 0x16f56cae94947c718fb25640c3bc71a6643c1896557710f5bd53087b12195524bd9835acae98132241c9c9652b6a38719532864cc5ac7893326432cc48f72f664431c71a72ca8b58f1266e5aae0e341c7b8a994743c998a3a06af8a38718f155d710ef2063dd4b 109 0x220020080001 107 0x400004104b629a4521,T 14 0x1272ed430c717258c789432ae3a52b19637c6b86f99d2ae534a99ee52c55d3b 103 0x100808802000001 94 0x2086c1b482c8041] (by decide +kernel)
private def s270 := R 7 [T 12 0x14709f9472dd770aa93f5ac32c52cb69552ca63a8e27e4dd534c42dca98cb58c13e54c5882d45399a1322d4af1365598e15f2acbf53c4dc9f84949f99a3744c86696e2c4274558b926e4d4c92fd3b0639372766484d53b2fa4dcb08b92dcd7 116 0x400503001 97 0x411d027d55d001,T 7 0x2dc2be7b91f50c3249c9be0c937c9ca8e1be2dd3f 128 0x100400413 112 0x26825b0cd609] (by decide +kernel)
private def s271 := R 7 [T 12 0x778d72ac4d87a8dd28e4d57b0d11b226a6f8b11ae374374e919a5d8334439de3d46e8df26a698af8574e91ea2ba6f8f75244dccd8cfabe5dd570f51ee59c6eaa22aea68b787b8df2ac37c7ba6e0b517e698ef2f63dcb92aea3a5629259cb789b8dd4ad63 103 0x808812000001 94 0x828208ec1b482c80c1,T 10 0xaf8fb03a54954caa94b2a28f92b27a15f1652c6544af95a748e51a233d47 97 0x2000000020020188000001 92 0x80a08a5a80c60908401] (by decide +kernel)
private def s272 := R 7 [T 11 0x2c631c6b9314dc35d3f13f0c726e2b658d3f2968e89f95730a2965dd5d32a988bd8a914613229c9f9763653b1ae27661a0e0b09ae2653f0c30a32bc584af9ae2625fa6e18e2d69b8a189ca964fccd0ab18e4fcd714b1392f69f8af8bf4dd3b41ce5 109 0x20028080001 111 0x5447509f557,T 8 0xb593957ca094d0cf16e50d530b8abe9b947 122 0x2010010045 107 0x4515750185121] (by decide +kernel)
private def s273 := R 7 [T 12 0x6f8a75dc17b3ec87aee57c8d8d20df1265757715d5344e49eabe468574718d143c9f91b54c15a7d91b20e34c2bebc95d23565143236a082ec5b92a1b2087a826c91a5c8ae86f95d24a54c953041325c8ae9824e856ca1937236bb8b49255c4a9887a825e8f708390f5046f92531531 109 0x20028080401 97 0x412d0269148401,T 7 0xad8548b91b2b08a98cf1868885846caa66585848496a444e9 112 0x44804010003 115 0x41043401841] (by decide +kernel)
private def s274 := R 7 [T 13 0xae89e9572d2544a7ad621e53d5315d5dc2cc53cd313329e628cb41417d6045f5895742cd6918b29ea8a8e2ee51ca594f2ae5a4b0a3a35a1120fa348b1132296698cb1892d2628c957431c65952a686f94f2662d4f9 78 0x1801004006400000001 121 0x10c50d2063,T 8 0xb19f69b840c599433dc3157527a3a51b 103 0x800a02010011 97 0x410d0269049001] (by decide +kernel)
private def s275 := R 7 [T 13 0x2c657c1f2c098b2c6b38f71111be9b8b096f2ce57cb1a9a29a27c434658af99b2ca30c7cada62cb18b88c921abba56ab8b390d0c18d32dc32d6b19121a272535832d66195f4ac435732c609f18632d6b0f757ce30c198621ab595f40d4f06da0638d3f 112 0x44004810001 115 0x41645157401841,T 8 0xcf1b62b66196b3dc17e574689b65acbba6e1b659cbb85599f5acd7 112 0x20004064010001 115 0x11241143401841] (by decide +kernel)
private def s276 := R 7 [T 14 0xe919619619e31c6b8b70c732cb10c7196b3826cc71ae30c659d28184fce919a2fcd31372e6332186639690df1a65ed3756c1ba394c71be34d4336c36c638ab1722fc1b62fcc71561a25c9be0b5162314c726e2e4e9196758344db02847c96d2ea47a063bc7498634c758d70d132d4b 112 0x8104084010001 115 0x2411c7401841,T 8 0x9a8d719e17a3d4b717e16ea69c60ab2a62e4a31534ccdf 109 0x4020220180001 112 0x821b04da09] (by decide +kernel)
private def s277 := R 7 [T 17 0x23c698bb94d2824d48f8b294149cbb0d31611d247cc352c574a789b93f2d26047493929e4c4304cd5943a51d13f27a5a4a4ae229e9a855d4f2c6a6a5609a8672825cac653c9886099a474fb12b2963eccb 103 0x80080a010001 91 0x1041045043401b65750001,T 10 0x14d2ae518af17618a3bca395129a4949c93552c1b62ed1126a51d63 107 0x80080240101 117 0x51d54d4d611] (by decide +kernel)
private def s278 := R 7 [T 13 0x9f2b636c1924e4d117a4d46dafa06b93f56c95851a9eb58a795544456caa9511be3d53929a2563446286296228c66a86558c884d5392c44fcc499a14d4ad050a693956c272c5aaa4acdb2744fc9589a93f256c189c93f26a4acbf0e526a3e468a0a1a22f46b8f926a5889c94d2aa2ae9892b36cb9 101 0x102002408000801 115 0x1043481843,T 8 0x33d510c734cafa4a2be3154d15b3dc1327b8bbaf662d43 100 0x1004084010400001 112 0x26825b0cd209] (by decide +kernel)
private def s279 := R 7 [T 11 0x24e47cd305196e2fcd10950991528d8b719667833d4329a23e5e4b59091926591b1272dceb0b723628e344658c716e2366794659c28e658ad16e46cbf05b99e34c34d1b254ef 94 0x101100404000001 96 0x821b04da0b3001,T 10 0x2c651c7b937196172678e31ae0df5dcbe9531c61526243cae2608ca96d1412e43ad991534e4d1 97 0x2020028080400001 109 0x1000410d02690c9] (by decide +kernel)
private def s280 := R 7 [T 13 0x19a33c43427ace89930c4345c9312a22de2e486ad2b5828cb326221231d6721a3158937c33c4986f82944d98e51b2217d37c5bc5886b14663ace18e23cc09de19e2dc6f9ee0f95a4a89653346245c8f94f467c9e932a18a79732b617231d910bb8a331d670c7334594aea964f511 112 0x8006004030001 115 0x8155157501843,T 8 0x1110df1b2c886fb061552e4488d73a45a4b285ed692ca5e48331666905 124 0x2284004811 112 0x200008a3a40ca09] (by decide +kernel)
private def s281 := R 7 [T 15 0x9fb0634d8b1775bc5dd6136c36c558b90ef16632c5eac22c22cd6b0599725846fae6758af8b72c22d2594a699d2be2dcad9612c45acbb95b2be62c3d4b759c62c638ad95f584be9b63dd031612d21722744687595631c2f4d31ba6d8b28ce9b5584b10b09d632c6f99a3dd4316f1ea0db57ca38d762c30c658d753d4b 112 0x1104084010001 115 0x411c7401841,T 8 0x50ca690f20e688c710f32c58c50d27262474d3 119 0x80080a01 91 0x1041045043401b65751041] (by decide +kernel)
private def s282 := R 7 [T 12 0x608cb0b91968791b0a741c26c2e4a991b34423e4fd531a65394110f296619ee1961b2624608c92ca8f859c62a86838f72366f8619411a632c7b8678d347c4dcdf1432929f9f629a2a4bc9691692e4594a894326e52cc30cb3ec28c9c8b720e5388f9072864dc9f9be2b617a1be8faa651cb993f153172a194b504ef 102 0x1001014000081 107 0x8400004304b401a4561,T 10 0x16b1b259c33ca8a0a3323e4b117e2860af18e5c8a91b2b094d302544db 101 0x22042008000801 115 0x410611c7401843] (by decide +kernel)
private def s283 := R 7 [T 13 0x929072d657c9c961504a6ab658c2062dd412224d45ecb39632b618a81afa1492c6b39032f64d58b1491791b258d3514d40d611354354f16121aab8ab94d31249452441cc4ac620e59c6dad6c5847c4dad618a2ccbeab658c5258b2ac59ca7859ab640c55d6343547 115 0x800902005 121 0x10010550d0061,T 8 0x334316b092b18e61a9252c4ac585492ba59d4f 113 0x204000002012028001 109 0x10011410d0069049] (by decide +kernel)
private def s284 := R 7 [T 15 0x29e49d2b1e246c4ac8d94614f2ce83872a4e3bc9b8df50c4dca08df1e246d63056d0750c8d92734c638a19490c717ea79571be4749ba660b91ca34c638cd063a9a4e4a493d28683834cb698ea7a56296504a193d49c272728838b727237cc717a9b8728a798e37d1b10714f31c729374cc2ae959272c66649b94143cc3 117 0x400000000200202801 85 0x10410410410d0069059440001,T 11 0x1610b09752e2325351965b55701865cac2605351715b469aa62e2aa8628a996e34d4d 109 0x120620080005 112 0x280823b0edaab] (by decide +kernel)
private def s285 := R 7 [T 11 0xc31762d62d69f8b5a9e52d0515d296544b48364c31dea7a220c31a6b08b59935a4a593f1833265dd4947416b584bc98634cc994b15f52465470aa29a85d4be8c353c574b49314147c8a8a6a52553 115 0xd00802003 101 0x40410430d007111001,T 8 0x2a4528b92725042de5194319e30cf70cf17e5d84589c93d34455d25157504af 107 0x4080480200025 111 0x50435058411] (by decide +kernel)
private def s286 := R 7 [T 13 0x2fc7bb060a1aee18b38cb194363cd70b30c594d63cbb91a17a2a4973bc5f9b62862fc1cac78db35cc305cc718c34c48e8b8ac6cd836d3123a58d830619ae38c35cb7897296a1b1e2e61f252cb9a86bb99e09319e17e5b8759b62c24c4bfac6534ef1433dd5318b2b65cc7b8718eb33d6b 112 0x801004024010001 115 0x1011041153401841,T 6 0x698599921a62fcbd0ad91e1a65386f9662fcab 117 0x40100002002c0801 103 0x1043409f51641] (by decide +kernel)
private def s287 := R 7 [T 15 0x18f1be574c195f15d2fc16731e4f86197ea99773065fc63cbfad62ce56d5f19ea58c5854d5d1535c4b29694ac5d53115d2e262c9885d4bf54c72ab62a63a55551c54c54cc18ab31c5e8669a23954f0b71870e51a21a2cf8d233e46ca395656c9f2fe2a65acb2a9e33d43 112 0x4805010021 107 0x24904b50195141,T 7 0xc357457461aaa26e46ceb09f9792ba5585f9727289295d1ba30ce3 94 0x100102400000001 100 0x4104004104825b04d209001] (by decide +kernel)
private def s288 := R 7 [T 13 0x17e3354f33c1a62a4c3131186638bf3a42dc558ab9612ba678b69653726649c9891470ab53cc49272aecf962146244e49332ae5e4c48518c74e4cd09998951c29e4c4aa95d24ed6a765f84eca396229e4ccb71332d651cab59c4ec4ecc9103058a76144e530c394ab0a3943394cf3a4d7 128 0x402501 109 0x410d027d55d,T 11 0x2ba5a4af9512e46e8c51a230c57cb78cf1ba2bcd98ae8cfb0e14c8f50c5746894124a30ce3 109 0x1020120084009 107 0x504350584111] (by decide +kernel)
private def s289 := R 7 [T 16 0x3162cd3d1253324e54b21a1be34c3ed3d15724a4348f95152d5310d24a15729643492962b8836c6397562c2944691e18e40cb318a47c8699210d37c699033e4b2a8e2a2266a9833d5752c54c678c751d111111f24e48686f8cf2fc4349caea64418b6543c57155caf95328e6d855d5f52d350b31f64d432d49111196a996511152d05 115 0x80000000c00802001 112 0x80218a5a00c621,T 10 0x5f8ad1a62ed4919118e848b905da925a8a48a920e6e8f5 88 0x4044010000010009 94 0x2086c1348248241] (by decide +kernel)
private def s290 := R 7 [T 13 0x147156688bd16e34c2ccc91a12be62c2b95b16e5dca38a7943312d699a0d12bec38b6aae51cbb94f4f429a959732b62ac4d4af96d53d75047ab65cc5fc5b8af9872ae4785b8eea1856cb8a4e17ac39770cd27237cb74ac1dca38b753d83 117 0x100002002c0801 95 0x10000001043409f5364101,T 8 0x14351c9a82562dd5754c618ba97324a59cb8a8e778ab 117 0x100000000001200200881 107 0x802008501004115b4058c121] (by decide +kernel)
private def s291 := R 7 [T 10 0x2e2ad8e926a4c43bc2be5f86c9d295874ac6a78748f7544584689350c1b1619318ec1af2b285e54f2c23455f18b2b61b2b09370c92be32d79262b8a9614b344a89311de17917e32c98ae263aaa0fa38438474a4a1763bc87986344364638c153d53 113 0x2402808005 121 0x90410d0061,T 11 0x3445952b191196a796221a5ac9c94116e53c5994618a6694b13930258c172478cb53d3d 103 0x1000804806000201 107 0x4114340194105] (by decide +kernel)
private def s292 := R 7 [T 15 0xa993b0688ad14e604588bd43c838b733426e54caf9561312a49c8c52dcbf0b717e5dca999629e29457851d312762645a54f5bc1965588f5f43356133c4eca98a889a95e16623c629792725f8548992725ba6e14b4dd4719e618a3823ca90f22256114727617e4ecc34dcd7 128 0x400503 109 0x411d027d5dd,T 13 0x9583b34e7acb387f67c18a42977162b48559b22865044ba6631cdf09ea864accf 101 0x4002012008000901 95 0x4115340184101001] (by decide +kernel)
private def s293 := R 7 [T 14 0x2944e43024690509d294395692924e47917b2c632ca78bd8cb5249c9326284c8592720df17f2b44c8cb5245f569272629620618cf54c6595a7c84e4991f22d24e4b1042a72524a53444cc6993529641c5b86d8b71243983149916232c9d0618db16e4c8b131cbd 115 0x8000c00802005 100 0x218a5b00c701101,T 7 0x15f2ae6f92b0b596e34ca195f4dc4d4b887496757d1f 117 0x1200200881 107 0x842008401004114b4018c121] (by decide +kernel)
private def s294 := R 7 [T 12 0x1d236c36d6b26240c41563163069b065c55b2d612aaf8e90689ae53c98a0a0db2beb195b2d6a0834c578d72beb18698af5ad4d0b38db4246b94f31e3a48286d8e920ab59034d53f 113 0x2002048005 121 0x1011550d4061,T 8 0x116ae8648c74944f54118619241457897156688bf16726e3442bc639412fd33 107 0x100080480200025 115 0x41143401841] (by decide +kernel)
private def s295 := R 7 [T 13 0x56c29c5b8c32b69d88d93b2b6b58538c369cc18bd8a396b2ce5a4574a394b2cecc9561091d255afa1d2b08618d331d1f08d93b25c2d88326e34c31d1f63c46cb085d95631c9f04eafa1a68d8ab2c231c4d44da6e0a72c25dc8d52cbf 109 0x20220480101 111 0x10104360db517,T 8 0x13714337c132628ab94329a27cb919a2f4ef 109 0x120020280101 112 0x20821a00d20b] (by decide +kernel)
private def s296 := R 7 [T 13 0x9d8cb1a62a44c84ec9b9be38cb90cb11b2766f8d73145c49d9571032768391b13b2ae6f8cb152668f106f8a5abe53447d6b0eb2b6a3a920559a632ca9166a986698e28e0abb0651d3723e7d8a39271967582844f99a37c8f8cb28e49d533bc1be1e47194b2b434c6f98a9a8625354ece9 123 0x8088021 88 0x821b04d209209049,T 8 0xbb8c719a534ab8658e918f585270e518a2ee688cd29a9b91f 97 0x100020020280400001 91 0x1041045043401b65751001] (by decide +kernel)
private def s297 := R 7 [T 17 0xb59a729e32c59d1b26e1a61ec334ba9864ec334518b52ac286524a69864ec6785195659c535752542ec6583f89b2ac618a326e4fa5614d26e524a3050ca6ace0eca49564dceb0b929a5d8588bf46cba8cb1a6688524aba5616f60cba8b7acea18589674ed350cb2769f8558cf126162334c317e28cc7 100 0x4044090000801 94 0x2086c1b686c8001,T 8 0xd316a1d253c53ca6ace6f8b58bd8d3534ad94f2a652d37 113 0x3022008801 107 0x1451534059d121] (by decide +kernel)
private def s298 := R 7 [T 13 0xc197355c1931a6ae9650b9b12ab96951c5a4659711765acab9615442a23145bb1631cb08d35345bcaba929593707337a69cb285bcab8e669c65867b666283a8cf3a65c4559832c25d56d1493021d464cb28cb1863062acb9292605614d455c649490cb2ca5c5695443264c5a737a51cba96534d53 109 0x20620080005 112 0x282823b0edaab,T 9 0x528f55842e54d3443444898a0a1a125ace3304234628a50d1534609b226a314dd 91 0x808802000000001 88 0x408000000821b04da1920d0c1] (by decide +kernel)
private def s299 := R 7 [T 14 0x648d90c93142a23251d17b534a094f2be444d10afae22c22fc5a97b2be53d5d04e9a6b397a14d314588c913e1b23745ad4128e5351f17e2c6af93736c5845591120a534a39373945054905789f67c2ccbf2be53d35 115 0x4000800812005 101 0x11550d416101001,T 12 0x4f95f0bd2bea582f4a58e51ae4f57d1ba2b658cb91411aeafa7633c57cdf 109 0x20028180101 112 0x20002823a84da89] (by decide +kernel)
private def s300 := R 7 [T 12 0x27250c7a8df54c37c7aabe33cd317126a1f267c488c72f6c093123a3d4db1c61633065b88e94d33c718888f90cd4745854d36c126558db1c6af855ca695b28c5349351c272286b58c4a9a5c50514d474574ad9712ca37cab8684b7aba594989d2535473dd2b 112 0x804004010001 115 0x45157505841,T 7 0xc753c52cb18b718e9b866d3717231d5705594631d6f 103 0xc00802010201 109 0x410451455d4165051] (by decide +kernel)
private def s301 := R 7 [T 13 0x14d2ae05d4c897a40ac25bc3445e93a17b2ca2f6bb96f34cb91c617634c6f96f2ad431632ae2c65dd5d0bd9a661c5d8eb2c655cd10d330c286b19be9b8b197b2ae3acad8758df2ad47 109 0x20220480401 112 0x82823b06da09,T 6 0x1c61fc54d511371c6a189b9514d450c5d89f9c636d5f 111 0x1000408008023001 112 0x8a3a00c209] (by decide +kernel)
private def s302 := R 7 [T 14 0x10d262b19530ba8b15c43a4ba97957c6fd6b1795944446fca89b54d4c70c7a6a26aaf83a5355dca796527ab08a58c11892f23e4b49513a49eafa3c43c4bea8e20a544988a49d252c5faa6618608bd0c12d6588b08a4953262ae96b2f27486cd472922d6a9aea16b4d4a893128ec8857d5d1a254ce99932f2a585f5474f4b3 115 0x100000d00802001 101 0x10430d007111001,T 7 0x2e4618a18a1a4e474bd14d34432ccd05ba4e4c42dc9fa3a30cf1 105 0x200202840001 107 0x41043401a4575] (by decide +kernel)
private def s303 := R 7 [T 14 0x7496b54c15633d430c33a459c4995317e6f98e0cf50c74850cc737d490b389f1ae6f8e94d418e33c6ba8613b0eea19371ae2fcdf34417e33cd1166658a396b1ae59c27c54cb397e2bc6b9662be23c419772b62cc9b9671ae2fcc718317e2f2505750afa92534a8ace68a360b716a59cc71a254d33 100 0x4044010020001 94 0x28a6c3b682c8001,T 7 0xaf93515726a7d851c6d96757c9a84f4a78e334c5e5353ecdf 124 0x224004011 112 0x8a3a80ca09] (by decide +kernel)
private def s304 := R 7 [T 11 0xc734e54d57171292af9be15331255cdf28629274a8e0d396b19e54d5737c33e55cdf296a39f615b4e4595430d916eb789c94b2e2af94705e8cf624a49912e2ab9de38c2ae9c9430ab2f4688f10a33243bccb0991623c4688c937cf7 109 0x220020880001 112 0xa2825b0ed209,T 9 0xcf554ad94b0cf55d7b0bdaae52caaae22f60d92f55561427d53 109 0x4a0028090001 107 0x101047409b5531] (by decide +kernel)
private def s305 := R 7 [T 13 0x10d07f05fa1a38ca9aae21aa399e2ba53c828a78b753430c3d8db0c31b65785a96e19a679d21656045958905cc69b3e644bf2ce36c9e8cd5c5254dc2a62e45b88f0c957c2dc6697eb38b3a9e0cf2b6be828cbb14e33d5355c1922fcb951c1d2334811660a7234294669926d8d14dcdf 112 0x204004010001 115 0x5147505941,T 6 0x15b1c654c624628d33ec998a99391be53503 128 0x1a0400401 112 0x4825b8cd209] (by decide +kernel)
private def s306 := R 7 [T 12 0x558b394b33c46c8f95711b2ae41b0616b3065b8524a096746c9f15668cb3029d6b2ae5d45997f37c2b660cab19e8d817641a9e5b4ad92b2ae51d111d2b982ccc726e29c574b59be55c2b6a48ada8e5043a4c9a9e2b65dd8346cc3 117 0x400000240200881 105 0x10010410d40754585,T 9 0x54c9f94b0be9722e64fc57967196b795351c2be6f8af9d250d37 102 0x800000100100c400001 107 0x8001004115f4018d121] (by decide +kernel)
private def s307 := R 7 [T 18 0xd32544589996631c2744a8c51322c255cd29495342fc31cc51826f810e264a693b2544d48d15a748b534c314cb0cb3c431ca499a2a64d4264b8961524dd3ec0cd524639be8d82ec5f8b33746182ccdd32c5846f8c33346385345a8cd1be2cd532b62d62e52727e11a1f4668b51ba9589a96b29a9d9a67b834c5a4b08c531c9d9d23d507 88 0x4044010000000009 94 0x2086c1b48a4a641,T 12 0x19231ca71a61a25d8324a52fc344ab1861365995b15b2ae2b6a6a6618a34543 109 0x2042028000d 91 0x10691c7401843001401] (by decide +kernel)
private def s308 := R 7 [T 12 0x658649822dc2e4649d20ab23aa18688e552c74a0e16e3a47ba6e1431e2bb8a3b025b450cb99812da728e946c3a483ac6074865aee5b5432968f9633bc344a096343c3045b8af27a31c2da262a1972524305394fcfb 107 0x80080a00005 112 0x20821a00d22b,T 12 0x669be3ac46cd91aeb58364428d750c2c64fca48af2ea668b937d410df1de35d1d16b2ea9a925 85 0x24020098000000001 112 0x20821a00c20b] (by decide +kernel)
private def s309 := R 7 [T 12 0x27c5b81bea99832864f88296e5d8bd8f52c624aab8749d649826a47a722b65c46693d17e5b85d8af18e748df24a61824a3e4a693155cbb0b72bc2fcdf36c17e30cdf1632ec4f4c72f652cab 112 0x8000006004010081 113 0x451455d416505,T 8 0x8d92b2a650c292504a5a363a4a199a14746c46d4b14f1d24455314750cc3 114 0x1201004601 107 0x41043501c5171] (by decide +kernel)
private def s310 := R 7 [T 14 0x2ae2ce6f8f714f24a7483a4a4a9e4dcb389e9751751d255c5e9116344f4851574d52b1751d2b18ba9371d229e888c09712f292ab614959c5f8f716726e2fcd3a9e5d4a0a365b82ea69d4f2922d4595574ac4d8749113ac444ab8b55ec2da2fd4f2ea5051b0a79492da8d95752ccf 113 0x4000002402008801 85 0x10410d0061048001001,T 8 0x30cb70bf2ea59c74abe1869a8c18db1ee2d251ca6ace53cc50c51a22d4d3 111 0x10c088020011 96 0x40010000218a1a00c7030009] (by decide +kernel)
private def s311 := R 7 [T 15 0x64a1a23c558b92c63d45796f29e1462a63753d50c294628dd2de3d5750d31865bc4e8458baa9e30cb909ead6869ae1a30a0aeab993e13229c57453aea5796f0871b629c3d49f0a72bc3d468adea1821c5a4ab5d42e4b48f95ad4f0d31ea2dd7f31c344068c4ace2a69e8cd0eb2f62a4639695d4ef 101 0x4002002018000801 111 0x81755577018431,T 9 0x2da1422ccabae65fc5d55b13553c1ca5b84c97117a61b1615553cab 95 0x40000800b0200400001 103 0x10000001043409f53641] (by decide +kernel)
private def s312 := R 7 [T 12 0x29eaf832462a3a4c43a4988c553c9ba8e1724dc4d4af9512ac2e4559691892a29b9929d853d472be4dc3253b27c16a5a4c6a76474b19312dc19a558c69512e4b08a798e6782da314d295127a53d6f0c52a25c8c751c5a4a79634dcc3 111 0xc00a020001 109 0x451d467d559,T 11 0x15a304998ab17e7d8d70a198e2ccb1a0e15b57d3f1ee2a618e2ccae98957d27 91 0x808802002400001 88 0x20821b04d209209041] (by decide +kernel)
private def s313 := R 7 [T 14 0x1410c316664c51d5b2d62b65acc196eab8a091d2aa2a28f93729e07c9492cc4f8c751c828649494d55b02c4ba96630d470ba96951ca79652c2c1830d474f52b37c28c51c9a9372d6598598bb30d4b0a4a3a29252d3507294f5ad41059b1629278a8e1666385a4a4a8e869962fa1b26250d15627a788c716b1f239455d7150525 115 0x900802005 113 0x10010410d807101,T 7 0x2d65b4624749695845d47496b26aad8749571850eeb5a620d15a54f 101 0x100002402028004001 113 0x10510d007111] (by decide +kernel)
private def s314 := R 7 [T 12 0x1372ce3a45cc9b8831f6ab94617351c9b82e4ef2da4d4a8aa6146364aba866f8b995b25655c574aba86664aa9534cc534aa9490b8aae4ccbdaa6266558bf2ec5bcbe99928e4dc55caa8cb3325f49aa665785c468aae5ac7494d2865454b 109 0x20620088001 99 0x1411434059c52101,T 12 0x2e4a59332a2a38c12be3a450cdf17e2de1826f8ae98916f2bebca862b65c4b7a9a9b93f 109 0x1220020180001 112 0x825b9cd209] (by decide +kernel)
private def s315 := R 7 [T 11 0xc32ca959531d62621ea4f4bfae2594594bb9855a5751ab09b66c758b397330658cdb0c318a95b120d3262ba9690db1664f4664ce8695d5952a235666cbd8eb1672d257cdb296be84c8b71be6158917516a52cb3aca9c830cae8d12122aaa79462b636cdf075af656c959092dd4d 112 0x84004030001 115 0x44d157701a43,T 10 0xa91bac199b2d6958a5a76a7830ccd96b4ac2f49aa76ab8688c726a4c537 103 0x800a02400401 109 0x410d4369449] (by decide +kernel)
private def s316 := R 7 [T 18 0xb5935544928bc8bf2ee5a4688bd26aae97b29659c35c5fab6594af8394668d32fc6b94369c33247492ab659c1be43c6797b31ecca8655867833d5716b56ca89be2ba5a4bf93d2a27485f9572b652d251732ca2f65cc679672eeb495150d370cf0cf0b135ce915b2969283355150d0d 117 0x10240200881 112 0x20000823a00ea0b,T 7 0x46c9d97511b196a5847cab18e534659ee16e2ce9d88d8a331cd7 100 0x4044030400001 94 0x2086c1348ad8001] (by decide +kernel)
private def s317 := R 7 [T 12 0x5354f0b921aa38594e94dc5b4594b6b12544675912e2ab8b19372ae1e24dc719531392f2604b892a1e2364b88f2b38cc8a91ae3749c9622fc4dd4b0b38e31ba54d4f28e08b3ac5e4d94dc2da38d8927254557071ace54d3f3a4fb 128 0x24400401 109 0x452dc76d049,T 8 0xa594f2d4e90a590f29e574b538453ca98c7324186a594f14f54cc5 115 0x8000000002c00a02001 113 0x10450d006301] (by decide +kernel)
private def s318 := R 7 [T 16 0x2d45d8c323e3d46e8bd57cb59492aa0ab1a6a786594f1de708f50ef30d470658ef4c44447795f35c3bcaf9ea3854102ad0719637d4f1c29a8708f514f2b6be8c75343846194f0f50a316e21c6f9c2a08a483bcd71c274a9a15f5d453d6714d1b237ce14d561 115 0x4800902001 109 0x10010550d0161111,T 9 0xcf8529411662fcc79532d457c9bad21732ee9b96d28e53ceb 111 0x200408048022001 112 0x8a1a00c209] (by decide +kernel)
private def s319 := R 7 [T 16 0x33ccb94b2a6594ab952314698792f629aa18624c0ae22c25bd77282594a69392a62d62825350f1612de4dccf15737c539532e5631652a615527254cb2952c48639a613331d7b16527a574a9a869884d4629722ca19e6e4ca9715dc989521e49c9ae15b2ae35d8b13566456ca6ade54d3b 109 0x4020028090001 112 0x823a04daa9,T 10 0x2ec7a89a8f556c28e3d4a32d255c9a8ab828d812623d4abb3e2aec58c354cdb 111 0x8008020003 115 0x545557505841] (by decide +kernel)
private def s320 := R 7 [T 15 0x12a2e4588192b399121c4a8b116d1927b86c8e3192a68504c8b2a5dcb6aae56854d772da15654c994e431458cbb92a1b23247190e32a5dcb18c32c4df0bb84d8bf54cb08ab21a38d490a71362d45f9325e42ac71a720bf1029b8ab89b11a718ab324a305ca562ea645372dc1b28685b97238ccb 117 0x2200240801 107 0x4114b62da4125,T 8 0xa197b20638c2ae5d458d6137c5ec6ba8628635d4d3bc19a56cae8d73bccb 122 0x4090010041 112 0x24825b04d209] (by decide +kernel)
private def s321 := R 7 [T 14 0x748689771eaa18c295b3023d49ea7258ca784f46b93f62436d390db3a457468a86af8c393f15f27e3dd431d22ca27a638c48e9334619be53d531895c42c42ba37c5398e35c618d12747288d0df1865546899a2f42345e8cd53d4d 112 0x84004031001 115 0x4d157501841,T 8 0xb58c516e312594d726a16e31638cd74e435d1112b16e35d4d 112 0xa04004030001 103 0x1043501841101] (by decide +kernel)
private def s322 := R 7 [T 13 0x1432b4748578d318e2fcd385c8d32dc2cc69983286a385c8e317e34cc346c30ab397328e1922a663c7799a2e416a5893530cd18c3956a1a1e1863bc29468ccd1726f861a6e30ea3a561392869b94b40c1032e4669b61e52442b4a50ad1d2668749726182f5432ad1f 117 0x100000400000200200881 107 0x802008401004114b4018c121,T 13 0x3225e4c18f72ea1923956529257d432a232c51d390bb9475745cd6b25657d4d 117 0x8000000002204200881 107 0x8401004114b4018c121] (by decide +kernel)
private def s323 := R 7 [T 12 0x21c4ac9a9562f40bd26a544bd95523d4b5c40c136663a9e14329e6391e2e22cc959351d231caf14137c1d2a594f28255cbf60c37c37cbf29669c37c21cbf60c32c548d1286559710f717e5eaa615e152394e90af2f66686f9ee15d2aa0fca091b474418af2fc3dc5f8af52d3b 97 0x24028080010001 103 0x1043519a51241,T 9 0x28c26d4309b4dc8f85c8c54ac2944f9532565f8a194f256324cb0bf27a6896b 103 0x1000804802000201 107 0x4114340594115] (by decide +kernel)
private def s324 := R 7 [T 15 0x5fb3e5d44cd831b62a22724cceb14326657c50cb767c32c99aee58d670cd1b65bc31a31c5ab2a18ec39253464cc2dd6359c33459cdb5dca59de0699495d4668af8b759cdf0c0ace334a49dea7957 122 0x800010090045 107 0x104115350184121,T 10 0xc717659498aa61a535aa497529a6452b1534dc6e4534aaa125a4c78b0abe9993f 91 0x200000000808802010000801 88 0x821b04da39709041] (by decide +kernel)
private def s325 := R 7 [T 14 0x2cea98b68b6995316c48b68f55a45d4b387799a3a47bb0220a3dcc316958d432ae5443a4b582d6ba9be25654cb19033a5691752aa5b45b57d4e42dcb295d1ca3d45eaa2a78ad9532c640c958db2ae9f971 112 0x8000004004811001 115 0x924d157401841,T 11 0x15f3065f4d38aa99e5c8618b399ea985acafa865fcc295515f56c57d672e66385c4df2be2bd37 117 0x8000000400200201881 107 0x8401004515b5018c121] (by decide +kernel)
private def s326 := R 7 [T 13 0x2a63056b0998d13045b4ad1332a65baae2f26046795350c53450cb993557450cad9735e450cb9ad628653860cbbaba698c19572b62dea6a6616b29ac0aa6748628d31832e255caa94d4cc554659570c7595431351a650d5337c5c45b8df29a50cf5 109 0x4020220080001 112 0x821b0eda8b,T 11 0x1430a48c153ccf0cd2aa292678bf51c1822bc9a99e15d2f2554a4a862a6524b729e4d4c71970af18231d4f34d37 124 0x4044011 107 0x1455534059d575] (by decide +kernel)
private def s327 := R 7 [T 14 0x618bb061b3254ceb04f88f2e45d8c336c72826c4897a2e4619c62d427c2b659cdb1cab78d70d743c6794604f95f4dcb78bb2a66192b19e19e324619d610d27cb78c309b12eaf8bb04d9a2334cf36c3245d8db1867195a19e34439426c56851906234b936c1b65c8b11762a45e9a62d499 123 0x4408008023 101 0x8471d00610cc01,T 11 0xef1f638c7582fcaf9de40c7d8e31bab0838cef50c1de518b75343ec618e327a3bccb 128 0x102400411 112 0x24825b04d609] (by decide +kernel)
private def s328 := R 7 [T 11 0x3c4648f921a18a2ce57cc18b295f266c5b1220660c2a256d9f54d7f18319ec99be15154cbe90d1e22bec5aae06590d18136a4cb125e8f916516d5c45b55129e648d94942f4c5892899302624a49513c45a4ad9650db1b2af9054dd07 115 0x1000c00802005 112 0x40218a5b00c601,T 9 0x29e6041b24cc9caa659857cada92224998d9344728a493931249c6c8c916e4ccc7 102 0x1009014000201 97 0x10410d0069159401] (by decide +kernel)
private def s329 := R 7 [T 13 0x879271a65045495d2e2638a593740c4dca190f4d452c9e9a213d19a638a717e95837c689410b953c65a4e4dc999030a0a4e2e4594cd0dca4e4d4b6a9e8789a94f2064dc879ee14f1be2fd2720624e9584d93d15249c2a4cd1d62e50f24d53 113 0x2002808001 79 0x41043409a51241049041,T 7 0x5f4a485c87731c9b83a45c9de2fc2f25cabec584e8b929231d6d 109 0x100220020480101 107 0x400004504b72da4121] (by decide +kernel)
private def s330 := R 7 [T 11 0xb684357351c59c434c59615cd570b09655cc2f2364b8a9ab598b2ae9b859cafa9a524b689c9492da62c4345baeeaba560b9b2a5dcb68c196eab859d772da3444dcd91926f96b17328259cb5a722e65acb096753553 109 0x220024080101 107 0x400004504b629a4121,T 8 0xbf88f2de26c3a4d70e927a59cdf0df0c35bcf70e927a59ccf 113 0x1102402008801 112 0x823a00c209] (by decide +kernel)
private def s331 := R 7 [T 11 0xcf17530c544991a131e33a6157d0eb10a31c8194a9c8618cf5ac5d450c2fa5acada9ebaad21a640c958cf0bf30d39143256c495137c306588c499a3dc5f85a5430bd30a9c9895d4b7 112 0x200004004811001 109 0x80442493455d00610c1,T 7 0x53c54d111573126f8729572629285a4a89814ac9a9d226a5ed43 93 0x14200200840080001 97 0x1451d4161151101] (by decide +kernel)
private def s332 := R 7 [T 15 0x325533449f8e51de938688b315f41c77a3a2a650c2ac324a7aa650c9b0ab1e23947d1534c424e2246093954c648648b71ee4f93f1de6681de8faa68e8af34c1caa99430992d2624bc8e93bc31c135524b498918236553294262778669661b2334c72ac6482cd5333d1f0a38cf26aa1a1e41ccb 111 0x80080a0001 97 0x11411d0079159401,T 12 0x1c630ca9abe2a6c494d18929a9a86b8c30b395517e249812d2204604b4881254b91a269939 111 0x8000000000408008023001 90 0x20000228e803082400001] (by decide +kernel)
private def s333 := R 7 [T 13 0x4dc1d2494888b74dd630558c328632c5b97f2ed87030c7aaee4dc5b97f61cc705f93d19a9b9be1be33433ce91951a261cae9714144153d55c37c414618f531cabade2c63d46789f21229a5c484aee5bc30c6793555d4b 112 0x200006004010081 109 0x400451455d4165051,T 14 0x1d22f4778f72ec6590f0cb029c8d2e4588c91ee748b711e758a193733e4fcb18ef1d6a5823d6121a3245ca06057d6d352a5a0e43c9b9c60f11b252ccb16e4dcfb 107 0x880080200001 109 0x10452d8a69049] (by decide +kernel)
private def s334 := R 7 [T 13 0x16ea1833c5b8c350d5f18b0a997eaa8618618c92b4688669511b66385b8c31b62cc538d137d430c198e2fd670afb025a430cbf56d4704695f14e2fc5b99eab8638d317a3442b44d9851a2678af0cf1a26f837c678bf2dc51cad8bf26c33c5f9a631ea18668bf1d259d5f46d37 117 0x202200881 107 0x1455534059d161,T 9 0x19232c5ac8691b1374d4a699e29a5582ac99b0650cba94b26e3a55f 124 0x20000004084011 92 0x400080208a5a00c60908421] (by decide +kernel)
private def s335 := R 7 [T 15 0x65cbf9912e6b28c790d2f6b08415692ea2eab09852fe20a2c466ae6a98bf9755ac5ec6b8a99a5584bf9852d61aeb9aae2a699854cf717d2c482ab6bb82feb88b5b0a2fa5ccc299d5a5530b5ae254c36c7596b615572ca2a65ad5b4c45dcb595717b2d655c5f96e2c252cab96b36d8b 112 0x10040a4010001 115 0x1011041143401841,T 8 0x2963dc9b8df30c31c9b93e15b2ce63837863abe7b9372dc17214d051d252ccf 113 0x100040002012008801 107 0x4514b4018c121] (by decide +kernel)
private def s336 := R 7 [T 14 0x34e6385d8d32c425c558d359c2dc51c831a6668648b1a8ea585288314269c538ab17615615643ace18e314598c30d12ac698c94140b6cd8ab1a658818e5290e1ca22c639262ac6197e16b2ca544b093f28e558c3334df0c728e1062ad670ab18e51d050a39060532dc4989f25ccd14752cef 101 0x100002042008000801 109 0x18471d00610c1,T 9 0x29aa984dab61865454b1354cc2f627c6793629c10e569971364185b956a18bf 99 0x8188022000401 107 0x1411434059c521] (by decide +kernel)
private def s337 := R 7 [T 13 0x649094d4a493d0ab18b1ea6397d1e2a38b18d316614f4d472afa27e3bca49353c45f4b18ad95529e8896b24a524ab0930a52fad391d2ca2e23a4d3a221ca2229fad6b085ad1f1472b652453c9f95b2f23a4a4926d183d5472224d4a49a62d65998e4354b 101 0x2402008004001 113 0x10010510d007111,T 11 0x27656c839a62762ac5b82ec51a0e2d46f8b727ce3038c5daba7485a9be1e237d4d4acab8cb 100 0x804044010800001 84 0x4821b06d2092008421] (by decide +kernel)
private def s338 := R 7 [T 14 0x29e0af8d126cc346c18a618d35342be5d8c50c530ce90b79b634c5d8aaabea18618c50c913d5f49a8314c362430c69afe19aa68e31b6748534629a20cd23c599862d51b0d150c2c65a4b79863445a825d7753d112bc1d2618718af16a3ad8714329a4f474aba424b7 112 0x284004030001 103 0x101043501841111,T 11 0x2f42dcd104f46c8dd17aa193324eae97131c4ecad9750a19922f4f713326e5449393b3a535 97 0x20028480010001 103 0x1043409a51241] (by decide +kernel)
private def s339 := R 7 [T 14 0x4dcab93127e2ae4dc988c195f53d0f4ac3a4374b68bf574ab8c58e556c9b9550bb16632c60c599561712da69cbf8b92a2574aba562ae9a98683a76166312364c79561822825b8c91566985c58b2e619aad9412da5553b0b317e504a394f30d53 111 0x900a020001 109 0x411d027d559,T 8 0x36454c708c12d41c26f8bd8d91f24c89116b2b6364a990d2d4b30d317d31c868b5aa63c4c3 115 0x1000d00802003 101 0x40010430d007111001] (by decide +kernel)
private def s340 := R 7 [T 13 0x2ceae96b312504848c0a9e29ea18a994118617ac484d55f29ea184d935212a696e17a186344b713f2ae5bc9894f28d3907c97e4ac698b90d317e2a4448b92725e8cd0b517a2e4d11862dc2f4618cd36d25 112 0x204004010803 115 0x5147705843,T 9 0x5ad0d1431d25ad3716754d0f2661370db50ccf17e8d903 124 0x20008004004011 92 0x400080208ada00c60908421] (by decide +kernel)
private def s341 := R 7 [T 11 0x71ace56c32c678ef1be18624ce31b6a48c58db2ce56d4715119a2be748a99de2be2be5cd6b19671a9e1de19e759531be16a37ce30b595b3a438d111be6988d8df36d370e31b646d4b 123 0x8088023 107 0x1415534058c121,T 13 0x18a604a58c19333225e4bb969302b08bb9472ae52d891614ac5bc65957524584a1aa618a2dd67 109 0x200020620080081 111 0x10104761dbd57] (by decide +kernel)
private def s342 := R 7 [T 13 0xe929a54c56ca18cd98f5345c55530629aa9ade15b0d93023a57b2d234e63d7318f5bd4d15528658d832fa29a37c7493154d3702bc7597b585832ea0e931ec1aaa50446cb08e954d67 109 0x120220080401 112 0x80880821b06da09,T 8 0x594bb9372da5cc474abace0bf2ce8892556c3a4538b99652ce29cdf16733d43 117 0x10010240200881 112 0x823a00ea0b] (by decide +kernel)
private def s343 := R 7 [T 14 0x18ea496727eb5a9e4cc3847a9390b0b0657c434384afaceb58649611c2818ba96158d4f1074cd41058c31ace30cbd9331820a932460a062d64ccc71dea7a22266384618608cb19230c2f4e11dea78f553428299814a35c86ad632cbdaea1b21b2528d726658d670d94147ba9e0f753cc306c8c931632d4f2c640c9990d38535 113 0x2002408005 117 0x10010550d00611,T 9 0x15b2ae06796a2950d0b531c4e8494c73254705698e3945a8cf1b23255f 124 0x400000004084011 92 0x80a08a5a00c60908421] (by decide +kernel)
private def s344 := R 7 [T 15 0xcb29e36432cc90a719e938f70cb41c99833c698b916e9386c85b8c33250f1ee41c9992a1692964e4999632ac5d8a309326628cb709391b26e4cc5196e6c8588af05389511ea194724e4cc8d96e3ecd315119a26e5b8f715e11e4dd0f2666189390728e4cca99961531969386c9394dc5cd1b33ce5 117 0x10000000200202801 89 0x10410d006905940421,T 10 0x584868c71c61823147d8a99ca192718ef2943047d8bd1de3947b94b152618638b51de38cb9 128 0x8004400403 107 0x400004114b629a4525] (by decide +kernel)
private def s345 := R 7 [T 12 0xdb13d2fe50cb9aa656c2c2344b99b617b584b49514f430e5cccd19d4f45fcc2aea12e5ccdb54c16e668ce8714f55b0a52a633c6da96bb8186bbab60bea625857f2eea981ba4c4928c92ca56c61af654d7750cf7 112 0x1004024010001 115 0x1111041153401841,T 8 0x4d4668d30a8b3e2d46c957304658a19350b534ca88a88d35a4b9 124 0x8204004013 95 0x10514750594121101] (by decide +kernel)
private def s346 := R 7 [T 15 0x4ac6988694b26e5043986c94a0b137c4e4b09413642545449c91a2ca5849c979204544991627497213728e2cce9196619f60748bf16e7d8cb0e93069594b2825c855d2b26e619de17230c779c61c61671962c4df0c119671972878578b90df30d03 128 0x2000004400401 107 0x4114b629a4525,T 11 0x51ccf0e30af94720a5788336c728a397e9b82d22d54329a54ca894157c2d22d5432b6a38a894359cdf 92 0x2000000402401100000001 102 0x1000200822b68031a2421] (by decide +kernel)
private def s347 := R 7 [T 12 0x2be5fc3ed892e22ce5d4bf9572d61f62d4b59d2a48c59630fb3a465861a2230657c679055d436c6595b55c32c889672b6b5a8e2ae5a4a4a56306594ad8eb0ab97757d2b4e42acc5859cb7aa651c5cd5f2d6378558cf16418634c7babe5aca986790551c9b067aa651c40d5f31d43 102 0x100000001001204400001 107 0x1014115b4018c121,T 9 0x29e4d89da4e5445b8ae8e509e98325ce19734ad4308f3664acc194317eaf8d3 103 0x804a02004001 109 0x410d027d459] (by decide +kernel)
private def s348 := R 7 [T 11 0x16727a2c4668b3ae219a2ca334e92044f45f8cd22c3345b8cf0e91b2334c3058d871a6588c332c32c758c319e2d4a08a52e432e5a8b719a294d197e7c8448ad9363d45f85f8cd1d22d262d3d4ac474958f50b71a65f93d2ce58d530d319e2fc5a8c5574b3 111 0x10008048020003 99 0x411434859418521,T 10 0x3e46ca8e1b2a995127a2d62c6574d4a7e53c4153523a54c0a51a66c9892f28282fc5b9355251d30561 115 0xd00802001 101 0x40010430d807119401] (by decide +kernel)
private def s349 := R 7 [T 13 0xad95129ebe8a79335bca98b38608af96b2ce53cbd5f459cb6aca0e51a63146096353d3514f3e42a257c778d353cada8216a4fc5eca596b2b64784dcd1186136638cf166518b396e708af8bd1b61822dcc98a3274868a58a314b3853735d39 115 0x1000800806001 111 0x80415437118421,T 10 0xa782dec49992d2ae861aa65e85385caba494619b61869a82f46693e1a42f45baa630cd1 112 0x204005010803 115 0x5147505843] (by decide +kernel)
private def s350 := R 7 [T 12 0x1e4408d30a31a625ca90548c74242a46994e66851cc537419a5a46929242425c91051956296334d312e234a92f4424b10c51ae38c3165596f2fa31c71a1218e38d4114d1c65ec8194b13f2ae9d94e64823c518ae892c48a59415d434c478a31c6a68a090a2964dd612e44ecc3 109 0x20220484001 86 0x208ec134826008021,T 7 0x28e286ab8a39d638c2ca5e5432721e22acdf0e3534f7 109 0x1220020880001 112 0x82825b0ed209] (by decide +kernel)
private def s351 := R 7 [T 15 0x29e4ac9982e48d8bd51c2665e49c9410b1266a79721b231d2726208f14646ca90b12e49399a5b82c4b90539395dca799a27e53d3106d18e93956698689410b895d52c9e9412866051b2561b2698b58a7334988668d353ccf1271332c629ec196e5ac53c98a8e33ccb 114 0x1001034001 107 0x41043501b7575,T 8 0x25c3a47b8c92ac69a9e09325cc385a8c92ac1fc5a9a6b386693d1d628d2b 83 0x4080080600030000001 89 0x4410d406104040001] (by decide +kernel)
private def s352 := R 7 [T 13 0xa9850d572f6365371530a6aa677a664ac2a6324df43c5ac688568cb37d070df46c574534a99414cc5344ccbc9413bc4f4a388b2665ac4c9793a50f0b29a25045744c85a58b2c2a09ca0b5a7e458993a50713746c2a62ce678a997e9f9470b71571224e4c095e4cd373ecb9 109 0x100000020020280001 97 0x10c12d0069158401,T 8 0x1125a54d06ca9a1b2b096e2d22a45aa2215a1942a6558c3315390499332a655854986608718628ef54ccb 82 0x2000180101400200000001 112 0x8218a5a00c621] (by decide +kernel)
private def s353 := R 7 [T 12 0x2a2524ab82d55f0518c33a5510b39e22d6748dd1caaba0e29e32ca3874aae778659572923950f16b28e5245745e8b52c2a79ee1d234c618b09ad1612d69594f18759ccb0a88e95ccd79491752a25585d8b5182698cb47c2ac5847b9ad2ea3a4cb3bc0649654ad7530659cdf43d53 128 0x4480401 109 0x1010412d8269159,T 9 0x1730cf19a30c68a6e17317367c9f0d1186af96f19ea18648c338c33ccb 109 0x102012008c001 111 0x11434018413] (by decide +kernel)
private def s354 := R 7 [T 13 0x748a1868a9e4783445f93213e2fca316e23c7489c8e913a3248882dc9d0bd32467a86cc89595f17ed39721352fc538728f953cab0a7a2229e9c859cb295b2e6a7a9a2bea195754c53c594b885e8994249886d8cd625250cf2bea18334f93a537 112 0x204004010821 97 0x1451d4161050001,T 11 0x5fb2a318448a72ba30c929370618955a4a4a9e438cb8ea4fc53c53d7b27e52ccf 113 0x100002402008809 112 0x800020821a00c209] (by decide +kernel)
private def s355 := R 7 [T 13 0x5bc37d711812f6ae96b16b10337c62b222d6cba6e1872d69bafe35c0a31322bca10df146628d74dd730bd8d7206b49411032824fd911f2a78b59651b25c436458afa0b9192c09652e23e46caa61f240d6f56c2069b87c98954d55 112 0x40204004810001 101 0x108410d20610c001,T 8 0x11e29c6685598e2fc29c668c75ac29e698bf13a29e4accd2dc4accf 112 0x200004004811011 109 0x80442493455d0061041] (by decide +kernel)
private def s356 := R 7 [T 10 0xc499d5a4a8965169262544b08b0ad60c36ccad8a75950506196f29ea9869a7e888b3833cbb0cf1be618eb1a6a9a820af19e5945ccb2a56598b58b52b6698eb0b330d47 112 0x2004804010801 107 0x4104350185141,T 11 0x5b4a4909364728dd17a16a52ca79969a832c5998e37c4f4a09ba5b8132639be13553cb7196494c5 115 0x4800802405 107 0x4354351585001] (by decide +kernel)
private def s357 := R 7 [T 16 0x3dc998df2a25744cc35d4353c35d57095a9e58cab94b2a237419aa7963296545032ba37c6999e1ca1be394a58d35740cb10e4b99330ea79372c652d03256618ab94b2a2574998df36c2a2618b51be574394b3a9e16a29655cc32ba37c3943943959b33c2dcb4aeea7a22b280bba6e6195d5442c69baae1865754b44571 112 0x4024010001 115 0x4104924114b401a41,T 9 0x2ccbb8ab47c30454c870ea152304ab0a9a6eb893b3ec6b907 91 0x808802000080801 88 0x821b04da39209041] (by decide +kernel)
private def s358 := R 7 [T 14 0xba8c929a46d530638b95dcb58628c917254c608c747c6444fade19e182634b5b2a2de314c8a9ab3a8619a31415a559532de5348d8c73242aa5ccb3ad209b3246294631cb90a894d28c368eb34460a8e29a50cb38a194d51d330b6955182838b694359d3b 109 0x20220180005 112 0x80821b04da0b,T 9 0xb1294292a19352a24a8b516716916a286639626285898216631ccd 103 0x808802400001 94 0x202086c3b7eeda041] (by decide +kernel)
private def s359 := R 7 [T 11 0x5a4a499a3129e853c9fb6e31cc38875d461cb594f59c1822b4cd30612aba862d894f44f43ad8959d5f16930633453ccb95f2d628c679635d433cb1acea08619030cd34c7584d8eb33d47 122 0x8010012045 101 0x42018450d006104841,T 9 0x13953c27a7a8e1262a08274479ae3850529a44415e988749c23d547 115 0x800902001 109 0x10011550d0161111] (by decide +kernel)
private def s360 := R 7 [T 12 0x2864749a8689a614f30e59cb91672ac574c995130e9b8bb96754c63cb3861b0e71853cc298759453d792d65c44d4a18cb1a6b397767c7f0b7ada15d2822824a97269854d3728e4fcbb9674d45dcb3a8626e38c67d6f544a3 111 0x408008023001 90 0x100004020000228e803082400001,T 9 0x12b1a23e45e93509b8a6e48a99371722d59d0f92a64d55b0bd1f24d4d7 105 0x110200200840081 97 0x1451d4161151001] (by decide +kernel)
private def s361 := R 7 [T 11 0xa8b4e538b69352a2c38a1aee2ba5bca683247f31a3666256916a6986c4a30d11922e5691d6a88a894d2ba9a8698f51b61b6668c150d3706b4bf19a2224d4e927a0eb56c2d96f36d3710e2dec383a5372fe56ca79435dd5f 111 0x408008062001 103 0x10001105147501941211,T 12 0x15b0bda7e5bc6195718e2be55cc91a23a5430ab8cf2be468a50bb2be648d11720d22ece9282a58af8c32ae33d3b 109 0x220020c80011 112 0x2825b06d209] (by decide +kernel)
private def s362 := R 7 [T 18 0xdf29e41c938f734c7d8cb1d61664fc870eb1f6528659921d63ecbd0b90e91caa79891471962cca5a0e1472ce53d1b08f36637c598a33ac6594b2c693875a6e16f17683937196a187b96326e9f8196728e950c2f4eb43c3a4a18cb47c39437cd117a32c639f65587d91f13f26e50cb182f54326e4fc63a1e47c32cfb2ac93 107 0x4000000080080a00001 91 0x1000041043401a41641041,T 11 0x58c418c7166958d11512daae84ecc540c69855d2b21e4ec53d374d434d3f 103 0x800a02400101 109 0x410d026d459] (by decide +kernel)
private def s363 := R 7 [T 11 0x595892a4bd96d2a23124d4a884cd892a2ab83cad60d75acc93042a65456104f96d4cd572dc1ae5454b15e31c52cab9614cccb0dc90e15e31c538b715a5582ecab96e136638af2f431d530ae92b2bd830d116e32cc38c133d43 109 0x20620080801 111 0x10104761dbd77,T 10 0x5bc3f8df21e6542f45688789d1be17c8d0a734c554c52e423c558cb2bc2b4cd 100 0x204005010800201 107 0x8000000304b409a5521] (by decide +kernel)
private def s364 := R 7 [T 12 0x2d62b62ea2e67baa64acb5aee0bd1ca34c3bc69ae6a48688c32a65dc6f8ef56c3bd2b1972fe29cbb9730d118636c679ee1b677a86af8af8df1de2bea482d2af9be3dd4359c50caf86d9de24a2be5954333d57 117 0x2000000000000201200881 107 0x2008401005515b4058c121,T 11 0x1473525dd5d17730659d4d1a930ab2b122ca2f6ae9356043746295d3da2ae534b5ba217e34c4913ab894f0c694f2ba748bf1b652d49 96 0x860440100080001 99 0x80020000431434018e06001] (by decide +kernel)
private def s365 := R 7 [T 13 0x29e34c658eb0a70a335c4384398e29eb3840cc7b1620a98875ac653c7b96e1b717b59d4f27d6b0ce9575f45b8c91654d41c6494649ae2c6c38f75ac1ae674b1ac23d471b1e618cc89895b31cb190d2de62c62d611c6af8434b0ac63d463863a6238ccf 112 0x3004004810001 115 0x41045157401841,T 9 0x5b4cb8c90a18ad334658c918a7b8c79af0c7ac25a54f2829383246198e2ccdf 117 0x10000201202801 103 0x40001045043401a41651] (by decide +kernel)
private def s366 := R 7 [T 13 0x1ca5bc32d530e529a63aee55c312b693151c172cc872afa0d31a2c1ac20c5584b99312aaa9a4e2a67b855ca38ad344fb0698e55dc5b4b1a8e818aa9612ca2aa594bc9ca34c314a18bf2aa6886794358c5dd4f0e54c53705c85cb0666c65a4e54c7b8b194d4dce3 97 0x100020028080400001 109 0x410d02690c9,T 9 0x294588c91726285dcc88c32babe98b26ea18ae98f2e255d51 111 0x80008008120001 112 0x80000184825b84d209] (by decide +kernel)
private def s367 := R 7 [T 11 0xaf8bf17154c49484ac214a638b921a30e19e36d7331e11d2dcbf10630614e1b65faa650c5996316e30d5f14d19e30ca18b38bf54c3345fabe1f29e95b55cdf 112 0x6004010001 113 0x4455455d416545,T 8 0x2656727a2ca5c4428d313729e18ab38fecf8a783facec68a989eb9a684c58a1abe2beb385f8cb31569 111 0x40804802000b 109 0x1410d4161041] (by decide +kernel)
private def s368 := R 7 [T 12 0x688d917e26d372e618b4e4928e953cb3822ca79635ac1a42993617a4c45bb165ec0993447711e18e538668c726c748f52ad431431be5343e4a18df2e42c62bc8f29e11e9b9a23d46e89f9d220a644668af1623a42d45c8c937c4fca326c64c6f8c72fd5b 112 0x8004004810001 97 0x11455d0161141011,T 9 0x15e55c29450cabaf232426c579355354f0648b51a63783f5bc2bab58e929a4e4aba7e2de53c87 101 0x102002008c01001 111 0x11474018413] (by decide +kernel)
private def s369 := R 7 [T 15 0x9fa3a2bc9393116a959351665b8458b326a55857449ca49475ac98a56678678ab27e56c5ac4fd272629586789f1568d98e29e4d48d8c74cc31c4c45593715f4f49c8ab9635352b0d329e2a234ca1ad618eaf94d52449c9b92b4d4c3 128 0x40040d 107 0x41043501b75f5,T 12 0x20e424b98cf8911d65ed6714319ab4a8e20620e4ad4357c18232d0752c2be7baa62863ac614f720eab90f 128 0x10400401 94 0x410010412096c1348240041] (by decide +kernel)
private def s370 := R 7 [T 13 0x5ac5592b09b36d471532ca544ada824d431c5d8d719e2d2504c496209b256a391d1652eaa099a10251c418d336c7ba861b62242c47b9360bd132314ab1a6324d10f9152324f5256a682c5432a20d7136224c49695dc5a4c4b164247a8b9504264548b94d561 91 0x810806000200001 101 0x18471d00610c001,T 8 0x49c8d93311b0d719a49abe20e28c7b8cd196618668bf1ee35cb70cb16e46ccf 94 0x400000101100400800001 85 0x10000410d8269c59800801] (by decide +kernel)
private def s371 := R 7 [T 12 0xdf186424748558d71d214a2c4e55f42ba59452cae8c95b5891652da53493b020c95b455caf947302b3ae2544f115f189192ae9512ca1926f8dd1ca2d657cab8b12ca74a6e2ae2ec6185d9d22ae2d4df2e426e50cafaae5ec55ca8a4e13e594212c497159cb694f52ce3 128 0x24400409 109 0x412dc369049,T 12 0x15f34463a121e4684c49712bea49352ea2dc52ccb58458456c7da922925854b27e554e9 113 0x2422008005 121 0x90410d8061] (by decide +kernel)
private def s372 := R 7 [T 13 0x5b4c093d63c8898516eb383a4a995f20a2fcb38c55a44f45f9672d475aba17e60c9e92513d1ee335530cd5c40b10d2578c5316286afad2b385b4a6ace9c9a215d29a14aa8a6e1a22ec7b8a519a3647aa8632c2ec7a8a5196364668498a51b251cbf53c16650cb8b1e294a396b59cf9 111 0x408048020003 109 0x1410d4161061,T 10 0x14b0a593f5b50326e2062c4649d60c947c2be8fada3ad331c627eb18ef 107 0x880080200205 112 0x20825b14d209] (by decide +kernel)
private def s373 := R 7 [T 13 0x16954c544c88cf51ca08bf0bf2dcb90e91624145f98616d4e4cd0c326e5bcbb8cb2a651c63c498af19a8d9de4fc16e6f8ef1471ca5ac5acdf16e958748b12969b86c8c716e2fc779862362d4a099a1de578a989f4fcfb 105 0x4000200200880001 107 0x4514b5059c561,T 9 0x5986c9690e525659cb92dc394658b32c42728d8b927c3645c911272294bd09c8a52f4ab 102 0x2001001014008001 99 0x40000041043401a417513] (by decide +kernel)
private def s374 := R 7 [T 14 0x4c8b514d53c7a8264a69f614e8186393314e8d8b53442745c9820a6a064dc7d8a6a364ccd13bc3ec608c73c43bc9f8b32be40c839ae15f2365c49d94d34414d36ac49714245c879292609c60752e24ec609f61824fce320e35cdd07898e35c5284c891314eb 74 0x200000010110040000000020001 88 0x400000000821b04da1920d0c1,T 6 0x33629aad97b0cd146558669d61532ee6887a8d137cdb 112 0x2084004030001 115 0x4d157701a43] (by decide +kernel)
private def s375 := R 7 [T 16 0xa192b53c9b89b8a7a968384a869933286624cd43c7b88d8838d759c35cb392a2362bccd12b26e9e8bf11b0b8a6283a963dd5f05488917240c9a84f4929d62ec818cd32426c689352be418a115b3750717e0b915e9e8cd17e6b8668d30a7324689ee9d83acf714f43d53 79 0x800a02000400008001 85 0x410d0269449041041,T 7 0x879471ca3a42d45e8e31ca638df0a98bf43c2fd2b0bf46cd9 91 0x800a02014000001 97 0x410d0269049441] (by decide +kernel)
private def s376 := R 7 [T 11 0xb48bb30c5c8db10529e58430ca7a9a5b8bb85babe17ea98db0c519a679d21a253c534a7a0a9c8618585532be8e93537c92853c6196e19e31c5ba4a0b52dc36cbf19e16e6ecc73a436c28cc337d47 112 0x86004010001 113 0x51455d416545,T 9 0x5a8c50a518a10a1c48896a8284b8d31562d49c9620a524c5597e10d14a2e5692729e8cd 104 0x800402401000181 107 0x4114340594185] (by decide +kernel)
private def s377 := R 7 [T 17 0xcf2e25345e8b586995f5eca5ade2e25345e8748df146b793a0a5304294d10a51ea648439d23342c46694b27a5e98e29e4f456cb194b1631b652da721c13d0a64f9be23c428e918221c344a096e30c6d94b57c678658b72f4b9 107 0x100080080620001 112 0xaa8a9a80c209,T 15 0x6b89a9712a632c8f9471ae4ecfb02949d88715e6893549c5f95318e35cf11b20a48f149c639372be4d5430c72f6a69031967585685acc726a6094d1964cce3 128 0x2000404401 88 0x821b04da19209049] (by decide +kernel)
private def s378 := R 7 [T 11 0x10331c6c8a184387959cba8698b896a6689996916a284469626f83245c95e2da394928cb12e19641850cbb972334d337c1a69b943196639b62a62ccb39a318e2c654c598c33ac55458d372ce2ce2cd2536cbf 122 0x20010090045 107 0x4115350184121,T 11 0xc1067b9a3049e97357c57cf750c9594b0c715e0639be7d87d92b6e4870df18ec1863abe18e5f460ae218e2e4568b333d47 102 0x10000000100100c400001 107 0x1014115b5018c121] (by decide +kernel)
private def s379 := R 7 [T 10 0x5bc9b8b92125a431a95b122b6544a78ae89bad62d6a79f254c5ad3f26a7482e4d12564d49f85c89d17a518a795b2aa5b84e8cd2124d4e95344d45e85a55b2ce5546b93734511 105 0x10200200840081 97 0x109471d4161151001,T 10 0x3525cc7a884ace56c5acada9e08f2d6b38c8a9e555b517326a6a4344b98f559c6454f1711eaadafa3465ccdd9632ea4d45c55516359c59caa98153d6f 112 0x48004004030001 115 0x155557501841] (by decide +kernel)
private def s380 := R 7 [T 13 0x2aa54c5dca9a7e0ab1b6a18b3256af826ab595f50c57ca6886aaab997f0cd1d29595351c2dc868c51d25dc505612b6554af81625dcab32c29cdb51c62c28e25cb795665aa6b3856c658b09312ad5317725663cc315b1674ad5f05a94d156d5854cab1866592b51d4f 111 0x48008060003 107 0x5115740185501,T 13 0xa32ae2be998fb0a99412ea6f8dd2d63ec7189b965306ab89b8e32aeb094d43c4dd03 97 0x100000220020080001001 107 0x4104b629a4521] (by decide +kernel)
private def s381 := R 7 [T 14 0x664309691122a4fb09d17a5582e49d1e456c9b95324e698cb19e37c18a32d0f15634ce505c87d952d49b90639434dcab9275e42a43cb325a43ec7590333c2f4609c618a3acdf07909b18e4c96911224e5498939495 97 0x1000000000020028080400001 95 0x800004081043409b4324001,T 9 0x9d8c30594b958c544b6a3a2a255caf9634ec544ae9572de31cc32626f8bb86fa624ece5 109 0x30028080001 112 0x823a84faa9] (by decide +kernel)
private def s382 := R 7 [T 11 0x17a56c718d1186549512be3140c36bc9f0a7186b78af19e2da5e4a88c30d12da375652642d62956916b186a89812f22f2434ae8c3624344ae96b2f230d652b543030c68a86418574b2a864785ccb5ade15a578b9abe5385948b14e344619ae09f29c688c338d1b 100 0x4004010800001 101 0x2082412dc66904c01,T 11 0x5f42f4ab05197a4442a44c9a24c53707c91a2a4888d10a32f45b8f52824c4b9 105 0x10220200840081 97 0x109451d4161151001] (by decide +kernel)
private def s383 := R 7 [T 12 0xdb34ca895f0c92da4e53523a53430c59ad658c62c2cc828df1865f4c59561864f4f10db1090d3186315992ac59c9a8728c52ad7d14926a78ab62ba1a236d8b0bd1a278ac6a3857cdb1a23944253517520a36c9ead60e51b65ec3b94f51c3950558d37 115 0x800812005 113 0x1011550d416101,T 8 0xa730c658d715536d4d0d718636cb8abe2ce4aca68959d236d53 112 0x24004011001 115 0x1249157405855] (by decide +kernel)
private def s384 := R 7 [T 16 0xa19c609317e2ac5089728e30c759432f42144794318628cb935c678a1871abe68857ca08633322be3f85195226c2a4ab9412d2468548a32acb915f12e689b61d62641d6428758bd23c3ac9913f17e5bca32d25c84c9a20a32d25c8519ae58851ceb2d4d3 123 0x408808023 101 0x8451d00610cc01,T 12 0x274ba8c92e259c6c8c514a2a253ccd2822d2234668a54f4214628638b3294bf 111 0x10008048820003 104 0x208a1a02ca0c29] (by decide +kernel)
private def s385 := R 7 [T 15 0x4c46eb1e27a4e468abe0971562ba554d38971a62ad8f23c2ac9f05d95b27c9c8cf957594b1abea185dc4fb3e1a62ccbf1a72e25ec5ecb39715dc5c4aeada2829896357d4b19e35c4e49893d16357cdf 109 0x20028080101 112 0x20022823a86da89,T 10 0xaf8b78b095329a59d772be7b8d70bea8618e6595b1ae4e5470b71a628d3f 122 0x4010010041 112 0x2682db0cd209] (by decide +kernel)
private def s386 := R 7 [T 11 0x55937054ad2594aea8e1ba2ad3b0b91565854d4ac15aae98e1d316369cbd94f60c254469430c715b20437b1e24d5f17b2da56c6986397b50c75ad61822ac7595b51d4915728e2d657c63a8628e5255b1d64ed35 116 0x404409001 88 0x821b04da8b289049,T 10 0xc095133216d294589f2175092a994d0bf14a2ad611612caa0855d77544b90b8a9a648d9 109 0x22042008000d 91 0x10611c7401843001401] (by decide +kernel)
private def s387 := R 7 [T 12 0x2cea995f0af95146d4f0b4a9e524a6a5633e28c30657cb919ab489a96d31259caf96a30426cc751c2d662ca996a28d3f0b72be53c9aa663222e431c9997d3341fc9f93318eba94f2a20cf51ca31532d65f4af93359d43 124 0x4044031 107 0x411434018c565,T 10 0x53ca98c0a9a2ea60c6c8bf2ce06b9bb1c6d48d9534db16730ea9ac229a43571 112 0x64004010001 115 0x1241157405855] (by decide +kernel)
private def s388 := R 7 [T 15 0x36c29e2dd4312e58ca58a58d112e818d30c91a71124c895b124eafa14b40ca18d31892562ce56ca5a9a2ea624a09512624cafa2ea34c828bf296cc8a58eb62cb91751552622256b29a56c958d3296312b198b0ef1b61b695a8655852c87b062cc52c5a56b312534bfa0634c21c6da866385b5032b650c59d6329619a544a5a562fd0d 101 0x4002042008000801 115 0x400611c7401843,T 14 0x2a2ad92b2ce0bf13661826cc516e2fc5c8bb37cb58d116b167306689a609b37c6898740c95a6e1a640d3f 112 0x8000200004005810001 115 0x8401924d157401a41] (by decide +kernel)
private def s389 := R 7 [T 13 0x1dea996b5dc524b9877ab61c6344b989b19e1c63446d97337c344ef50d5f14915f50d6701f630a665873bd532ca56d771be18b28668866af21c6c3816a3348765c21d870cf19a5b8a737d5f0f759d2b0cb8d12e638cb3abe4ad03 117 0x8000000000200200881 107 0x8401105515b5018c121,T 9 0x50c14b3122ea36c783dd1b24c50ccb0c489946c50c84aa62863d46f98ea38958d718e58535 103 0x808806000081 94 0x2086c1348ac8041] (by decide +kernel)
private def s390 := R 7 [T 12 0x1c63ac958cf1f628634c2c4a997718934a4e4b890927d9f0b72bc62478851a6e54ccf0c395d2d2c49772a6c79ee12b6242e46246894a2644e4b1192628634b195d624bc8689a31ea424d4ad2a18c895d2c64e43d56934cdf 128 0x8004000400401 112 0x80080986825b8cd209,T 8 0x2723a46387784995a28c5e99a3643a4ab8bd286648588c71561891b293986324df 117 0x10004200202801 103 0x40001045047401a41651] (by decide +kernel)
private def s391 := R 7 [T 13 0x55c35a865cc5fcaf94e2a6444b39472fc2fccf0aea6e2ca57462d6950c34cb198316554c5a54359cdf037d5d2969b86fa861be63d673dc63cab830c649d23dc5faba52c2fc649412ae52d2521a5b43dd43064aba55caf94b59ce3 124 0x204824011 112 0x821a00c209,T 10 0x1392865bc4c49a96355c31d4f0c12868f89894f4dc9f86086295d14e204a79d2938cb 103 0x4000080080a010001 91 0x1001045043401b65750001] (by decide +kernel)
private def s392 := R 7 [T 16 0x3254f1a258c9f8d94ac31c5f9633ecab9372360ada9e9a8a68df3bc2922da53d3541d432960c753cb78a18a941c5f8df46c7d82da37d4f2968d9ee11b26627aad96e3bca19354dc16e2a4668ef2229ba5614d50c9992b14337d0f1491364d43ed3716d2ca614b88af2fe5bca596326e55d1b0a6a864dcb197143c4dd2b60cc3 113 0x2002028001 103 0x41040041043401a41241,T 9 0x68856989255830789d6b385c8755d466a860aba9e51d2b0bb50c50ca38f13ace9 103 0x908802010001 94 0x20208ec3b682c80c1] (by decide +kernel)
private def s393 := R 7 [T 13 0xceafa38c53d5316117d54c3156b1675950519d13f2cc5aca7ace20a7048198a888b38bf20a0d359c5894b1de364828bf0bf30c8f0bf20a5ba6a2ee4dc58d5b2d617d3148fa9e59d4d 112 0x106004010009 101 0x10c70d206308401,T 12 0x2a636cc196525657c40d472d61be5d5813222bebc819e3a4fb1b634c7b92b206a3881abe1571963a4fb0fb1a63dc818c12be6f8818f728eb588295f1bec097154ccd 124 0x400000804004011 107 0x1004114b4018c121] (by decide +kernel)
private def s394 := R 7 [T 12 0x35c938bf0bf1ed890f717e3348d0f72361a293a821ae41c7ba3a18f2be2bd070a704aace52c518cd2bd270870a915e4e4cd27a6b8344649351524e54f2de1a6af8af3dc1261ecf726e4ac1ec53925125505272fd3b 94 0x100140400080001 79 0x40001043409a51241041041,T 9 0xb58b51530feab8778c095a1c51b0b52d617e478714e428651c9c9b62fc8196e14740c2b45f9852e6619d22062fcc1 102 0x102000001021004400001 107 0x1014114b4018c121] (by decide +kernel)
private def s395 := R 7 [T 12 0x2860b75349a94357c20a1f47494357c414a1aa660d4f0af95350cad8c5953534a4850cd353d770af8df53434c6fa9e29aa9a6e13536c2e4cf1432a2a98a996f5dcafaae3263acc397b0e95bc5bc5797d55d47 119 0xc0880221 107 0x1451534059c121,T 10 0x8b17ab58c28f54943a4658b730c1a62acb8a563d4c28b337ca08ca8f920a32c30ca98f960434ca085ba8654cabaee62cd1 109 0x40020520080009 95 0x4114340184101001] (by decide +kernel)
private def s396 := R 7 [T 16 0xa79430bd9772c65bd4714f504a19b21411328d9ca175334688993bc11b286a0947394688ef2b41b234469ad61b2a391d3043642ae58ce51dea0a4a16b16b474a3982494d70a798e29ca191d05ccab95131c87132a39d21493a535 97 0x24020098000001 85 0x10410d0061058000041,T 10 0x23e699d228c5b8a5a0e4fc1d6334c1a9a16e334e94ac41c5b92b38c1ae2a631aa214e35ca90e32dd1b 99 0x8088021000003 94 0x2086c1b48248001] (by decide +kernel)
private def s397 := R 7 [T 13 0x1432a21035a4a8a9e52c9986d96317e32c9594b29e30c2fca595133a5a93354c0a936d530999b6af82745488d15e6d86d9be35d6b4142622ea5853354c15366454ac2a18959531f2a583e4df1aea785ac7b94f5b434d654fd1d 112 0x4084010011 115 0x90691c7401841,T 9 0xdb0a7ad2594aa93d179312ae9a619e34c6b8b519a5486b8c117e33c698b50b932551 116 0x28400481101 112 0x202008a3a40ca09] (by decide +kernel)
private def s398 := R 7 [T 12 0x29a3a45b42b8c323a9a9671ca3d427a59c748e50d72ce415992ac5ec4247ab2658d7d0d715e3d4f151c474888748b1222545351ca3d5370a091135c2acb79374747aa7e0f534cc38bb1be1ea35cb1a7e1635f4cca8e222574a384fcd31768e8f54dcdb 115 0x400000800812001 113 0x1011550d416111,T 9 0x19257cbf0c9262394d699a192ba823cab2beb3857cb719230ce90bf0ab31d83 117 0x14000240280801 103 0x1043509f51741] (by decide +kernel)
private def s399 := R 7 [T 15 0x16b0cd19258cbd95b1ee1eeb59772ac15e364728c917e4fa8e0d950cb196e1be4d4a88c924c1631492aaa696e0df16ea195624ccd0668932ec5e8bf0bf132534b736429a2f4b717e648538ef17e51cd154c324324b911e29a4e46faa64343dcab30c14315e5b8c32e4cb 117 0x4000200240881 105 0x15556d01630585,T 10 0x23a595790a59a62ec638c116f1652e49b8c73956b0e91ee31c8f98627e19a39460a866f8728bd17231d41 109 0xa0020680001 107 0x41043401a4561] (by decide +kernel)
private def s400 := R 7 [T 12 0x959332862fc4cca196719e28659cb8ad69b8409892663125c45f8b167c324b58d308750d750a79552dc4dd8f192c186494f2d6b3aa617167c47c5b98d60c588bf13364450d750ef2beb3afa1be3062fcd31de33cb3ade26640c5f8518bf34cc7 122 0x100010012045 101 0x40010450d006104841,T 9 0x5cd470b732ea69351352e6b583268d96b30c6dcbd99f1de4ad632e6af857cbda725fca69352d649553 117 0x4004200200881 105 0x11452d01630585] (by decide +kernel)
private def s401 := R 7 [T 14 0x6ec59cbd88f306ab8df0c710e35c63cbdaee2e6a398350c50d6b0b58d72ae9c94357c574a898732655caf8afa9627a2e657cb913aa3857d5d50d0708f9ab31e2fcc1aae1be2fd470ef28e2e6585652725ed5f46c29657d1f1be2ee41cafa868195306999356caf8b5a8e272584ab8ab9612beb396b54d0f 117 0x100000000080200200801 112 0x2000025825b14d609,T 11 0x19d30a65cbf8c09991995dc72ab64945a4c4a7a18ec58549895b46c933 107 0x20000100080480200021 109 0x4000010450d2061041] (by decide +kernel)
private def s402 := R 7 [T 11 0xa989ca9e51d6d0cd17235c658e31862ed430c317650ca982ecc91a271abe15a2946884689715e28c529722ed510c918924a1251b48d0c324a36c9d2e468829c659622ce344a094d2e4618bf334d3 111 0x200000408008023001 90 0x100000020000228e803082400001,T 11 0x1a2af8af36c7d97f1d23ac4dca390333c40cbf143143222af85055f4cc57ca19b22865a8504b5abe16767cb5544df 102 0x8000001009004400001 107 0x8001004115b4018d121] (by decide +kernel)
private def s403 := R 7 [T 13 0x23655c304678b71d616e8191b4dc5f88d8c11966b816ec48d49792654319646c5ecb293d2b65a4ab95f494f7025c559ee38c47abe63c6787597e838624658c155c4f4988c141d0f0a597312e2ac6995f1c67b8c2a0e43d39 94 0x1000000000100100400000001 100 0x100004104825b04d209001,T 9 0xd319e2862066b8b69533ac718bf1a66887185f8a154ce50d711e2b4cd 123 0x608008023 101 0x451d00610cc01] (by decide +kernel)
private def s404 := R 7 [T 14 0x2ae61cb594750c2fd1b25628e28e4e49a9ca32c6789a9b27d852ca894739426ca50c720a3ecad0529ca364bf192434db0639ca37c6d9ee0fe0feaf8639574d4eb02ace92b43dca596a294ef0649b63ac9d 97 0x2000000020420088000001 92 0x80a08a5a82c60908401,T 8 0x262474bd19219a16a2e4d715b1a25051d0649792d4a0a62172344668a4992a793e08e89131c69a9e58ccf 113 0x4010002002028001 109 0x10011511d0069049] (by decide +kernel)
private def s405 := R 7 [T 12 0xbb15a2c40558e326c7d0ad244a90bc9224c8aa8e34e4bd1a903f88121e4c8a930c4d4568ad9074e44dc5893220e2b4a91a95a4913144dc718af13530cd11513426645ec5dcd0abe5445ecb39572a6a1ad214324ab4b1215121e5c4790ad1a57915f15759ca1a724f4cd 109 0x1020028084001 92 0x40000001825a04d2a908101,T 9 0x588f54dcc58619c6d68618b3af23526052505c4a959cb9943424aeb122f646c3acbda6e62d77 128 0x800000004000400409 111 0x10000030904b709a413] (by decide +kernel)
private def s406 := R 7 [T 17 0xa38959272b6559112c229e58c519472be16124e53cb915e4c4a48cd2dd4313e12750cc314354c28254ca797230c66a9a6989e94d0b293529a558d31864dd432a66789994d2c60c7172b596e1272ad770b19691666eca695631c5ca8e2864f8a693d16b50c9998633ccb 128 0x400485 107 0x41043401b7775,T 12 0x15630c3a4d354cab97716550c988618eb53c4c4a1a0a2ca544bb9712be7c8888b38b11b22fcdf2e255d35 112 0x6804810001 101 0x10410d006145041] (by decide +kernel)
private def s407 := R 7 [T 12 0x21ca38748b51d655ca6a7611e2e4788dd16a34ccf0699be3a45a9561d628c6996e38c15116e518ab37c7a8dd1d638c2765d4a39be23ea69a64f89d94f2f20d31d6674daa8ec494b1770df5acc4a9216937c47d07544545570a99a646c758e353495 100 0x6044010800001 64 0x84821b06d209200842100001,T 8 0x3158914b54423ccd98f1955fd7b0574d1186518b71be708568e11a25855f 115 0x8010800806005 121 0x4412550d4461] (by decide +kernel)
private def s408 := R 7 [T 14 0x53c9a9371f254c554a793137e5e4af8bc96654c2aa4c5371ae2a68f94f5ac1ae5f459a3a54d613043e4a48f121a19e385351de262a38b0aa67483e4b295b51c3e477953505250bf1613bc2f29a8549de2f2554d11513e5370e92ca1922fcb18dd5e49895553c179122b29774dcbe97f2c251d5b0ef54d11 115 0x900802001 101 0x10510d007111011,T 10 0x6d8df192534be8b91d63143ac558d72d41be33c6d8eb314868a902a4c313e5c97f0c317e34d532d561 112 0x44084010011 115 0x611c7401841] (by decide +kernel)
private def s409 := R 7 [T 16 0x5bcbe9353066185bc4dcaa95b55d4d2fa4d4db0c3aaa29a4ad811750698a14dcb78d918ea68bd2ae32cbead2a383a4b396e294be935135604574beb122ce56d6957c17aba91b2ae29e5554d13719659c9a8b5605530ab8cb30c2fab3aa62b659caa9b657d71 119 0x480880221 107 0x1411534059c121,T 7 0xd114e265430b4ad6345110a319a31253488ad255cdf0afaf655d25 109 0x1420020084009 97 0x1451d4161150401] (by decide +kernel)
private def s410 := R 7 [T 16 0x30632c53d670624af9d22a6ba8c5b06b48618cb67c2a64a89f16e998cd16a36424e2dcab196b3a56186544c28b70a79493a4669362fcc702e45b95159c950c7282524b10c516e5f9a21d2254428f516a1d252ca08cf5242ac6198e344d7 100 0x4044010000001 94 0x20a6c3b68ac8001,T 8 0x1a327c5594631653c52d671462ce5058324c33c26c579262acb306fa5656cb387496753d53 95 0x100080480210020001 97 0x10450d0061041401] (by decide +kernel)
private def s411 := R 7 [T 12 0x14b13f2927483a463a9e5443a463aae18e2cd4b4d41695acb2a9e4f505055a9e2fa5854b2ee4fc53c3f98e88888855cb48df22241b2615129278855b265983a4a89e25f4c30599a51ea638f134d4705f8ab8c14147b8ad8f12ea74a8e4d43a5610d12c261d4b0a58e94d549074ad62d231d7553d53 101 0x3402008004001 113 0x10430d007111,T 8 0x2de24c6796754c62d77063b6e19ebb8698ab65cb3ad612633d5f 111 0x100008008060003 107 0x115555750195101] (by decide +kernel)
private def s412 := R 7 [T 10 0x57c9f94756c36a638629675bcb0a862aea58af8d30b0abea58ae8aface5254317d2e2525473ac50c658d913f28633cc537c1561762de55a86156a393f2f44fca198a7782caa1992374e3 128 0x100400419 112 0x26825b04d609,T 13 0xb39031312b650cc59652c64e4365672e6af8a89031313dc50c5b93e57d8f0a69892a42e55f167212374b74fc28ccf 113 0x902002048001 112 0x4825b84d209] (by decide +kernel)
private def s413 := R 7 [T 14 0x504b715d07baba32252c7b95d5549eb120a91925f851957196668f715d4f57113d60454cbea829284ad9110d1f29e8214af59c7b8cd50c2963755d0cd30c3dc66a4a19a68a22030d5d2a65a9660c316e959532a43245ba1a4fc2d4619f24d4e9 112 0x204804010003 115 0x5047505841,T 12 0x5cc7b8a799e36c5b8304e313a0f623c608cf1b662c2247193d1a25b8d32e45a56f0db31d5f 107 0x80080620001 112 0x8aa8a9a80c209] (by decide +kernel)
private def s414 := R 7 [T 15 0xd114e2a43acb495108d152315372fc5cc7199e15229655ca3aa250c629ae27a286478a39b926e68c9e951286538618c52a25f8b39966f815ea1a6e33c35c67a8e051936314759512be9b95b0bf14eb396b03453728e59d6513ea19be1d237d3f40c28e2e4df0df4dd2b 100 0x4004010000001 112 0x4104825b8cda09,T 8 0xb38c714e2dd4f19b16eab8668c918e4d45e4749ca2d23245c9a21413245c8c32f527 103 0x800a02004401 109 0x411d4379449] (by decide +kernel)
private def s415 := R 7 [T 13 0x30617d2f2524d11364f4b9abe06926c298a331e186538f71a21dcb99675ac2f45a8cf1f65ac3ecb8a7a1de5ecaf8d326a5aca69715cc26a5acad1832a26889b27a312b9a861ee2a25acb2b0e2f65ad7756c2a2594df1d22ca54543173534b597159d53 117 0x2000000000000200200881 107 0x2008401005555f4058c121,T 9 0x1332fc578c719e748a38cf2ee8d8524b718e2bc678d153457c254688c733c5946894d4ecdf 100 0x86044010020001 94 0x20a6c3b682c8001] (by decide +kernel)
private def s416 := R 7 [T 14 0x28e3dcab85dca494d27aab92727227a9b8594ab9713ec2e55d51c1fc54cb291627c28ea1927163286af97b2554f4ac4f4a38b18c954c26e5c8c95742ea574d296351c9b95f524b897a0e92d254ca4a9e16eab89ea4e16353cb994357c292a795d282a38b99772e24f461a6e7287d823cd318629a3255353c24c69ae64dcc7 103 0x80480a004001 107 0x40000041043501a4165,T 12 0x5298a1872d4a799a778c105b46babaa195529e524574a7a8e748a3866a92574639be0e918ea492b37437cd1 103 0x80c812000001 94 0x8282086c1b482c80c1] (by decide +kernel)
private def s417 := R 7 [T 11 0xc71d61722725e49928c49cf709907d6a422471b02132204b91992f28e92a132224b4861152528518d30d32641a6294b931244969098a569c8a92f428c28cbd1572a649c7192a1e4254a530434c344678d3176244991534e4b486b8cb2a4c5 97 0x20000000020028080400001 95 0x4081043409a4324001,T 10 0x15317e51c9c9430a717e20cb719629a5e48295114720a668a995b3ad2b1862b65ac9c8df24a52d37 105 0x40002002008c0001 107 0x4514b4058c161] (by decide +kernel)
private def s418 := R 7 [T 14 0x26c5b9511de34c3a4ba87496555c674d191f4e4a5abe21e47c4f4ba93957cb282d48f98232d5329656d050cb1be57c5d4be95d2ca60432c5bac2a995b2a24e4634ba8bab125f4b2939105584a88b097d5c5570cb52d3509c93d55cae89e8ef54c4f474aa218334e5fd3752d11 115 0xc00802001 112 0x4000c0218a5a00c621,T 16 0x5a4cc95d3120c4b9ac797b3326146d0b1ad229e6754d2ae594c295d2da52cc49251894f5a10c31891725bb161726246c8bf29662933 107 0x1000804802000a1 109 0x84000010450d2061041] (by decide +kernel)
private def s419 := R 7 [T 11 0xb5aa20cf3347ba860c730c50cab0b915631ccf4d41864c8619730cd50c6399e2f450cc5b06a3851c639411eea1a9a0638c399e7494b1eea1874ae61d2c185394758c2649c94d0c714e7487b9d714e2fd1b30d5f 117 0x4000204200881 105 0x15452d01630585,T 8 0x2ead29715dca6ace068b16929732621a2b3ac63065ccc990d1775f45047c874a1ab18c196362d5b 101 0x4002002408000901 95 0x4515740184100001] (by decide +kernel)
private def s420 := R 7 [T 13 0x2c2434434c596731e5ed7736c19a2c4649be1572ce5d8648b1156364df18509b62d0f10f31cdb0db34d5306f9571565ec638d336c7ba8631e0af0cb31c6bb1616b5f53136c7b94f52c2ac2fc6d98e31286855cdb17e3dcb58a8ace624ba972584eb 112 0x1004484010001 115 0x41147401841,T 7 0x1d637d1b0c51d630413ea88c537d370b1186be829c6591a14e3444d93e30ce3 100 0x1000000004004090000001 112 0x4004104825b84da09] (by decide +kernel)
private def s421 := R 7 [T 11 0x5787f2d247c2298e1a61fc6590318a0e4196939430fe234890a4a0e40c8f8f27589393313e2fc8d8c11960a198ea48d1276839c6092206848204a6a565c4c485288d29aa490322414d5e4b49094ac5844694d524818f2304df 102 0x1011004000001 84 0x2000821b04da993090491,T 13 0xd31621ae5ed4307532a60cb88cf0d311a3243c8c51b22a4b88b15341b22e4618a931c678af50cad1532f62cc698bd98150cb7 109 0x20620082001 111 0x10104761db557] (by decide +kernel)
private def s422 := R 7 [T 15 0x544b92dea694114146c868a69412dc16e26d330b71b65950f0b71d224d2b27ea9843c999432564fcb709b36c50c9cb46af82aea9a564ccc31552864fc9599e52c0b755c74aa623627a99abe9b855c7494d2868787da6e2ea55ca194d4cd47 102 0x8000001001004420001 107 0x8001004115b4018c121,T 13 0xb885eccd186a1953055ccd1224e8c2995152344ae9722ac728688c338c37d534ec1a237ccd18635d1b1551ca54d0f 109 0x2000000020028084001 112 0x1825a04d2a9] (by decide +kernel)
private def s423 := R 7 [T 13 0xcf18e05aa3a688cd1d233c6394619a141335432ec394534cd0e517728266a8656c748728d119a639862cc60c678bb28e31c2ec51d0f50ccb0a6ac62c64f5370c719e58d4f16f27a55d2b14d26a1a23a46789d19a95a8651cfb 91 0x80080a010000001 107 0x45043401b6575,T 10 0x6f8b795f2d25953916f55c5e49c97d2a6a685c98b2fa838ab9031a637c83a6210d2f654cafaae41d3d 128 0x120400481 112 0x4825b04d209] (by decide +kernel)
private def s424 := R 7 [T 15 0x1920b939459ca89e20c71e22658916d2ea5c97919260830cb91e25baae1470d354cfb04d98e29c5b8af5ac2e49b8b5a96618a995f4cce914b0f155c5b8b58b74cc5f89995e1362dca88c531ccb03f8624b69923a4728cd1824d85cc619772ded39bd196628ef1a6a985b4778d354d3317556cdf 109 0xa0420280001 107 0x41043511b4561,T 12 0x5f431c34b521624941322f438aa2684b494924a2ab2a11e1964949d18e2b4a51370658bb2755318e5f581 100 0x40006004010028001 108 0x218a5b00c7011] (by decide +kernel)
private def s425 := R 7 [T 11 0x65c830c952c699730888d64c4554848d317a315732ad6b18f0be2de38c2790e2ce4988f0b119a4f49f54c62c758ab1612baa5abe07c94d2c4a593d2643349ea2219221c7a94d2ee518b597732ccf 112 0x80004004030001 107 0x115555750195111,T 12 0x1d259ca886dac65ac1be6d8d32d6ada225740b295140cc32b62dd1153cab80bf30d1153caba561892ca5849c8a7a062c2595634453f 112 0x8000000004004810001 115 0x20104924d157401a41] (by decide +kernel)
private def s426 := R 7 [T 11 0xc74449296a0bf444b914f20a54c9a98222228254d4324a68852c9e9323042965a8bd2828892534c2b6434a7a864ac638a98f728214a3dc24a864f4b91826f89b90d27a31c23aa195a25656cdf15327a6099a137296544a4aa647425454cb54d4e9 97 0x24020088400001 107 0x1041043401c4161,T 8 0xb5875a8e2a2424baaa61c654cb70a895337c56d074ecab85dd790e35a4c48c49a55254d 64 0x6044010800001000000001 84 0x84821b06d2092008421] (by decide +kernel)
private def s427 := R 7 [T 14 0x4ec9b8698bb13d40cb78818df1769d89d94f262a593741c59c9a859c4f99712e8197b2c656d4f1352ce624a0a668784c4578b099a878bf26e95859d4f2aa50459cbda7611e64c83a969384e45e9354ec81881a9643cf7 85 0x40000020028080010000001 91 0x40040001043409a51241041,T 9 0x29a1baab95a2ce31c649a737c524a69d28f837c74a56a38294d917a3a43145c8ad1d23456d153604ef 109 0x320020080101 107 0x400004104b629a4121] (by decide +kernel)
private def s428 := R 7 [T 12 0x534a09b651ca9856c6193d51c4f4aaaa650d0f14306d8cf444749432ae7da6e29660c9f9512d22eea6852d512d2af8ba96954c9ea562821b660d4d15514d5a4a093d54c2f66d8688bd2dd5f0698d150cc296726ea3a660db19ea6829a468bf36ca5abe2b6a08aa94154d1b 92 0x2000000400401108000001 102 0x1000200822b6803182421,T 11 0x3060ab2c226d091ae4c47a94612e28c5d9664dc5f44e8bb2c24dd63 115 0x4000800812001 101 0x11550d416111011] (by decide +kernel)
private def s429 := R 7 [T 12 0x5dcab85dd5132e2dec4aba40c624bc99132e5cd7b07d19137c7dae22e21d25ed7354c32eb986f9572d65dd371891695dd7d1833665cd534ac2f2bb97d1715bc589652722e2594bb98754d5b0605712065ed3717b54d55 128 0x4000400481 112 0x104825b04d209,T 10 0x40ccd1d22c63ad6727a1d658cae89b57c9a855ceb2c62ae98a562629b8a18a195f50527 103 0x800b02000401 109 0x410d0269449] (by decide +kernel)
private def s430 := R 7 [T 16 0x9b85bc9b9a661c146b798e33c4f86797655d430cf16f524a69574acb185dd432928d8699632ae5ac8da8e1552c2524a6a1217733cc194d5745356b52c17e5d8ab15d46c574b590952d3b 109 0x20220480081 111 0x10104360db557,T 12 0x4245995b266a086da3a414b18424db21e4cc958648d956cb1a9a15b27e8286890936c7ba8635c13a5c899112414668c92122d4df 91 0x810802000204001 101 0x18471d01610c001] (by decide +kernel)
private def s431 := R 7 [T 13 0xb4a8e31c34c2e8992a451c838a724e24e1bc5397650cc08a99330c614e54c8f17650cc098e5688388f3b22aa50cb91526048d051caba5650ca99332b4df1961022644f8b91760c2204548a397d2a64c9a632cc5 116 0x404401009 88 0x821b04da0928d049,T 10 0x770b91a23146ca6e09716e365670d130a4f46ca6e51cb3057c7712e3645bace0b916e295691d63653706ca6e5b4b3a8e5f8ae87f1b251ccb 109 0x102012008000d 115 0x5043505841] (by decide +kernel)
private def s432 := R 7 [T 10 0xad1562dc1a259c5697e8d82fd3741ceb08714630c8d92b1431562dca98c349c46cbf38c20e46ccf12b1c64ccb716751c558156ba96746c87026cc896e2b51b2fcef0468cf16a2951b11b2a62ac529d61271de8d90738ccd 94 0x101100400004001 96 0x821b04d2092001,T 11 0x30c3444d8e30f72ce7ab2a0b39765fc7597b2d6ba9610daaea2c262afaa78364ae9bf1c6ba9831752c2494cd0d34158b 112 0x203004004810001 115 0x1045157401841] (by decide +kernel)
private def s433 := R 7 [T 10 0x29e1551ea55a862ce748b717e0d113608d62cbf2ac54cc79c717e619be17a2ce50ca793e29e5b8a78b137e2ce62ca794d5dc59c7ab12558c332c15d2a6554df29a3a5370aa9355cccb03bb2e5cc689370df0dd3a4bf59cdb 112 0x8024004010001 115 0x241157405855,T 12 0x2864357510f2ba1622fcba8e951d89222644ad88f9031f659c87af2075a3e20a87b12ab94b 92 0x40000004400401100000001 102 0x20282296803182421] (by decide +kernel)
private def s434 := R 7 [T 11 0x688cf19a0e950c2bc63a3e19a8790732c2863ecaba4e474728e914f33c41c6599a958839112864e4256a78a19634744445a54349cab11d19a49ccf16f0af3a433457a86444a693927cd3 119 0x100080080a01 91 0x1000045043401b65750001,T 9 0x1922e4bb1712925741fc488b95ac6898214a1362dcad17a6c8a18d13345acc7 109 0x4020220080011 112 0x821b06da89] (by decide +kernel)
private def s435 := R 7 [T 12 0x6196b46c9b828c698ab37c33c6993211a3142346293e176624608a68ab28c950da61a562f25253527e16e4fc6089914e15e2e4c32cc14e334ab12b33c5b85345592a182568cd30cc7 100 0x4044090010001 94 0x2086c1b682c8001,T 8 0x2fe4e4b58668db1fc2d636cb90b52bc669a613236c60a860773a63f859ab638d5f 111 0x100000408008062001 103 0x1105147501941211] (by decide +kernel)
private def s436 := R 7 [T 12 0x1532f66685799e09d10e534c69361fc5b93326a638a98ab15133c28eb18a8aa65b826aa8aa6658c309a986153534b896e33c534ab4ac0ab31cab9860a32ac6399618e5da862864d4a9a666f84d53317550cd9 124 0x40c4011 107 0x1411434059d525,T 10 0x2bc6f8bd1360bd282494ad966bf8508b311d31474a6e2a66045e8d12fc2a6508bf0833142fca99d2a782d23ac648c760468aba33a61cadaf654d43 97 0x40020120084008001 107 0x4114340184105] (by decide +kernel)
private def s437 := R 7 [T 13 0xfb0f53dd2513d46c838628f50f73c455c7b9030f527a5cc578f746c8789ba0e54b120c49be1ea4c51b0e527e8393213346c83952cc89e9251d62b47a8e51ba20e55c8dabe24a628c49252366988395324abdad224a5acc995718917b494659573dc818eb0ab41d09 88 0x1000000004004010000000001 94 0x10412096c1348240041,T 11 0x2ce4f4718b3aee0b916e38d3f34e6d89f1861d24446fabe53c10e36c619962dc6f8868f929e4d4e929a44547 107 0x480080600021 115 0x51157401855] (by decide +kernel)
private def s438 := R 7 [T 11 0x282a191b24a20a143296c1a3a10527a29d430bf2e25254b29ea08aba6a61837e29c55a864f577141187156a1b065b8a1855d43292544a5a3a16516d30e6757750ca7a22296183574ab96550cb3a822e61d255d4b4d4cf 117 0x240200881 105 0x10410410410d40754585,T 11 0x4d5670b794f1c63f95126aab89b075aae67825655d893025a437c6db322aec59721be36cabade43547 95 0x4080080260000001 107 0x10514750594121] (by decide +kernel)
private def s439 := R 7 [T 12 0xd317a30c19a32468a221461a2a69821a61b6af989192928668d126a324609be152214588c119a324e90c117a32474a869b8488e916f122609391be28c7593a14b324688488a33044f4a58bf2f4e3 107 0x4080080620001 92 0x28a3a80ca0900801,T 11 0xafa4a286848989551b228c5d94e3446182365559f2ceaf8ae98325659caaa86286555512da6f850c2f4b4b325c97d2364dceb04296d37c6086e96d2ece9 100 0x40000004004090000001 112 0x4104825b84da09] (by decide +kernel)
private def s440 := R 7 [T 12 0xbf296648d90d9192458cd1271ee4cc2445c933255350df21e49ca59331ee5986989b933296668b93bc3dc9390f0f746ce509e874a9e4e4aba5629e505271ee14e6cc6998346ca58a7a6663850c638a146cbd 97 0x40000020020280100001 79 0x40041041043401a41651000041,T 11 0x2d65ecd398350cb98a1ab659c59cad8ca2d62a25a466a8656c2e66f9435545f54d2e41d2c493929a2d256cb996750c2ce56ccc9715cc689855ad37 117 0x8000000400200240881 107 0x8401004515b4018c121] (by decide +kernel)
private def s441 := R 7 [T 14 0xd726e30c30d890c0861b12ae94b2be1aeb295b0b7ab6594b395f5c4aa9414942d2ad9550eb59c554b4a6e888a885bd5d2b65452b2a65549f9353a411e30d9f19e1ca30cdf15e0d734c54cc35bd43 112 0x204804010801 113 0x1411d416105,T 13 0xdb50caf8d359c3445f8cd15213d37cb90a196d2ca4756727aa996f1432d671a9e2de1a67195326a9f89c8bb18228cd706b8e55bd47 103 0x40800806200001 112 0x28a3a80ca09] (by decide +kernel)
private def s442 := R 7 [T 12 0x34d6f2ae4fcbd8748cb1bea9869ab60b18c32ec698df50c9f94741c2e45e86998a2ae2dc659a229c34cc34ac28e5b85c99128e54cc0969534a18cb18937c534a39533a533 109 0x20220280401 107 0x43043401f4561,T 11 0xb32566793729ea99770a79a633d4927a0b713e698cf18eaf8a18a4ab616b334698cf3ad47 116 0x480481101 107 0x41043401c5161] (by decide +kernel)
private def s443 := R 7 [T 11 0xae95a2ca55cd11ea2ca83838d8328251d6315d2ca51c38cb29635345c4b293755d2b1351b12ae5d57128e5055b1432ea55c5c5a7157196c18d317e2ae535471c69987494314d4cd53 109 0x4020220080401 112 0x821b06da09,T 13 0x748994ac9a84fa926e857c5f8839664d45789f3a4789a632c26630255c5d88f4ac37d271ee41ce91ea3c4c706389f524cd 88 0x4044010020000009 94 0x2086c1b4824a641] (by decide +kernel)
private def s444 := R 7 [T 14 0x1732862d2544c317366c3245cca199e2a2624c31432dd7717b0d35ccad9032866d8a8a0a5c46244c95129236c2f6744e0a92544c497167c4e474867a867b8be95d2e2828ae9252e29e82955159d5315b2862cea9830c929532febd9a55356b 117 0x2000000000004200200881 107 0x2008501004d15b4018c121,T 10 0x37c2ea6f8548d91412e52513155c7494d58c2c4ba858d672e6928b3a723a4abaa62c664c5b9391963a4394df29a55d5b 95 0x100080090200024001 115 0x45157401841] (by decide +kernel)
private def s445 := R 7 [T 10 0x37c7b82acdf1ee52cc315f28e2be9b82fc338b757c5e97218657c5f98e33d0309aa9a18e608b71d24942e46389c9254dd0315f20a20655c7ba6e0ee344b908331c55a8615f2e2b691d52cdb 107 0x81080220001 101 0x11450d406114801,T 14 0x2367b865ca896746d4727615519a59cba94146cb08b3aae5ad2726614d2d6568b74dc0c927d2726e57c324a699ea1903 94 0x8000101100400800001 85 0x410d8269c59800801] (by decide +kernel)
private def s446 := R 7 [T 12 0x9110a2746e84283998b32227d4d0c8957215952e42dc9898a2b43647892503c91e2ac788812b427c1cc7b99137c1164a96e2b4b92342b6394819512866f854446972365250559b24242343089d2e45f96e2e25694a17b16eb48af8a3156534b9143424b1 122 0x4010210041 76 0x36825b0cd209001000001,T 10 0x5c8a69392ac8683e84355d2d645828652cb933c55a9e29ce90a3a863bcb6a4a16b2acdf 107 0x81080220401 101 0x11450d406104801] (by decide +kernel)
private def s447 := R 7 [T 12 0xd116635c4ad1f1960528b5344599be35cfb20e0d954c3c46ca6a1f6a482644a9311666e8b38993152b3ac4acbb88392b1e22e4558a9a366c87d8c334446c849967784ac9d91b37c778eb40c1822d55f2a64ece3 91 0x808802000000011 88 0x821b04da1920d041,T 11 0x29e5342e23756736c31254caf94719615d36c728d12fd6729e6f8e316724a5c46f85c567171312b4a8e21a3a54f282534d7 112 0x224004010001 115 0x1043505841] (by decide +kernel)
private def s448 := R 7 [T 16 0xd9179344668cb15b2ba18631e93b4e55c31e93957196394534cd5f42e5471273c4a994f1072ae534728a6989364c88cd4dceb059457c5fb4e2babe9373ac55a0e6d8d30b713e2fc28e7495749cfb 128 0x20600405 112 0x80821a80da0b,T 10 0xab95d29a50c2bc4face7b8bf28e2ce6f8b19571b237d37 109 0x1020020290001 112 0x20086a21a80d209] (by decide +kernel)
private def s449 := R 7 [T 12 0x2d6749392960532b6588ab064a0a3a45884d8b1334cf0cd4dc778a995b2fd1b0af9473a4a184793714e2fcb71968785349a99e14e56c9b8cd95b2dcb3abe19232c5baa613534e544e929a50c6592551d2b 105 0x4000200200881001 107 0x4514b4059c161,T 8 0xf71c6afa8654c56c67a7635241cb695b0c120ea4874ae6a3838d4315356d3f 109 0x220020980001 112 0x2825b04d209] (by decide +kernel)
private def s450 := R 7 [T 12 0x15f12b53c3e45989e9a25789b96705990e166196498de30d7f08309b24c5b94315630caf0d31864cc1865ecc2a56c18619411a2a196757c18514ad7a5650cbf9672d64f8658531564cca1953186a798e09712b2bc4f9621a6b38cd12b3a51f 112 0x8004024010001 95 0x4114340594115101,T 10 0x2ca28cbd8b529214632c639772beab8698bd0cb1a6628a50519a6778698bb3a46ba9640c0b5282b595f52ce3 128 0x4400419 109 0x10452d8269049] (by decide +kernel)
private def s451 := R 7 [T 10 0xbf91118a60c4c5050f9172264b112b26a1ca8897e28254c3646498f256b58648d9444cd1371ca40c95b1216b2224d8d105ba22ad84dc98b125f89b8b74acdb 111 0x408009020003 101 0x42108410d20610c001,T 12 0x613323dc5baea17e30c5b8d71431a636b3e15f16e7b8bf3065d457d670dab48b38b718a50d8d1651ee59cc189b2d42b4cd 100 0x4064030000801 94 0x2086c1358ad8021] (by decide +kernel)
private def s452 := R 7 [T 13 0x638958c714d1d2579d69b8a9826eaf8cb2e6aa9671772cea195346cdf0579b63ac55c34c9aaa66f84ac9a96937c554b48db31d473ec3eca988d8fb1466f9c6030ce916a59d692aaaf9430c704f97934cc19352866f9f61551d2af8fb38d4f 124 0x24044011 107 0x1411534059d121,T 9 0x16e2be534c310517ea98a98c317ea398e063986a39be147222af99b1a655c28eef8d221a31ca99471fccf 112 0x80006004010001 113 0x55455d416545] (by decide +kernel)
private def s453 := R 7 [T 11 0xc58f11c61e2ab878ab65f434ccb8e153c53c759330c314f186748c12ae638ab9e20b53a4e357c2ae3054f27eb28838a494f296545990b29d25aca8859aae1b66f98e1d23845d54f14b1eea8afa2ae37ca89e238d1d 115 0x2c00802001 121 0x10410450d8063,T 10 0x6f90f29a34d2b14f2865f48794d3169a834d070fe43c939a22f443c5e8d114e52d03 92 0x400501002000021 85 0x810000411d027d459044001] (by decide +kernel)
private def s454 := R 7 [T 11 0x53c9f94916951c51c9f94910eba8a493f06396618e3c4c31a6a396214760c47cadaa658c54cbb06c9693265d5470a51c2a99662a64c4a39865f89a9472a61fcf70b4ad65d42ccd18638f11ba618d351d3d 111 0xd008020011 101 0x40010430d007119001,T 13 0x1a233c958a38b732c2a665a9e0a98e553c658c946c9b8a1a0e33cc317612b27e67a6216e4fd1d 120 0x40040509 105 0x10410d006915d5,T 1 0x11b 101 0x2022048000005 94 0x8282086c1b482c8041] (by decide +kernel)
private def s455 := R 7 [T 10 0x728a531c3045899a14a6c8589a60bf2c66c8e51a65e8588bd35c17e6c8e514f286494609a609d31ce905198e304698b937c2fcd727c17231e8d9a608f5f42fd1b21a6f8a18b935c93 124 0x8004804013 67 0x41043401841600041040001,T 9 0x14b2824d4a78708d320a5a52b14129e2757d02646c9552f268a96b085555b1ae53cab0598bf52c3e56b19653cc7 115 0x900a02005 113 0x10010410d007101] (by decide +kernel)
private def s456 := R 7 [T 14 0x172474668c35e4c58b48bc9691d2bd98539461cb29810b52fa9c8c5943584b4a561423446c45685932a4e44294b5e4c59610c93a5491792ea6045e4b4972ae83be254be98e37c5f93e12a5b88e96561d67 113 0x4040002012028001 109 0x21010011410d0069049,T 11 0xcf186a196b09a96d31675963262ab95a0cf53c9ba2219e43ce90748b517a34c648d93acb7 113 0x4000003002028001 109 0x10011411d0069049] (by decide +kernel)
private def s457 := R 7 [T 11 0x15b2e62b65554d0df29a5ad491734d44e432472a6a5ad6754c19a59cc58619725f45750d57c59cb9ad62faa68698b72b62b633ccd0cf3a42dcc3aea60c33cf70ab0c933d6754d43 117 0x8000000000200240881 107 0x8401105515b4018c121,T 11 0x2dcab95118e2a631c649d23ec47c999de1532ca69c5b8c747c8d9be2861723251f3dc172a191b2568383dc59aa64cd0f 109 0x20020280001 102 0x800008609680348ac21] (by decide +kernel)
private def s458 := R 7 [T 13 0x30c6d88e90526a50421abf96d2aaab8849693125054d0668bf475612dc2dc4f8b90bf09f26c3d95b1ae5990325617e5d89b95713d2566396126a35cc30f926a2c2a09b66f86185b96f1868e83346b92b2dc619f240c3e4db2c24d4e9 112 0x8000024004010081 115 0x10411d7401841,T 10 0xa096d13318e5b4d713718e4ad3112b3644cca09862da4c8162ad96d2aa5585545893237c61a6e9d89b96d2e626e9d8b698933553 109 0x2002c080021 112 0x823a04fabb] (by decide +kernel)
private def s459 := R 7 [T 14 0x38c6182b4c915d624594afaf2a1859d9f15333c0e35e5432b659d6f27ea68a88618a527e2ce614b68e527e4cb120c3624a8992ab85449f95b2be2c4c517a2ca688e515f27ea98c31c69c8628d11e20ab1e25299230cdf 109 0x1220020084001 112 0x2825b9ed209,T 10 0x15725c5844e8ab2a638d0f0c195f58caf09b0d937a9a8a906b2dcc70c0969534a995f4cc2fe594b59d24e4604c12da2dcd3 97 0x400030020280040001 82 0x808629680318840002001] (by decide +kernel)
private def s460 := R 7 [T 13 0x9b2be1732d6b78b59832e44d9631a756d470ab2629b93f40c2d2315470d353459d5127e28e47451c9e986b68ab95d27257cbea6214d30d634ac19227c4993751c31c53ca0a6a34cc314727a584ad9372fa504a694f2ad33 111 0x800a120001 109 0x10451d027d559,T 13 0x53ca59432c68d8f71f64dc7783445ea8646d1f0fb27252d3f21e1d64dc7d828c699ca2f51b21e4fcb7 107 0x80080a00001 97 0x10400410410d0069059041] (by decide +kernel)
private def s461 := R 7 [T 11 0x535691392d6c29610c55f4f705bb0a584be97e334614b5a0a4f43bc61ca19770f76cc930f720633c9e94a30e614b70f717e314c907ba86332bbafa5ad75 112 0x281004024010001 115 0x1041143401841,T 9 0x16b58458ce31672628197f0c59315acafab627e4342ce4356b16356ceb0b390d5acaf9c61672624344fad60d72a24356b3066195f40d4f 112 0x1004004810001 115 0x41445157401841] (by decide +kernel)
private def s462 := R 7 [T 12 0x2062cc688bb26a33c6489a8d930c1a232cc915d30c1a2648ae986be93a26a4fca686899233c5b48195d15b3323053530cb90ae8a78fe26c68ada0e927a33d031662ecb9abe15f2da56cc4afa66535051a5640c334e526aa89560cf0cf13651cc3544af8afa0618a728d1051b062fc748b14d537 111 0x40800a120001 109 0x451d027d559,T 13 0x1ee33c9b9631372a2ab94b0418ab40c52ce52561ae1be4facea780d7625372ce5a4ad8b4aae9e9392a252c4ac3456753d05 112 0x200000004024010001 115 0x104924114b401a41] (by decide +kernel)
private def s463 := R 7 [T 11 0x66aa64ec2a234d532f42a2c3869aee29c50ca8aae61853c5e9433346596e13b136688e909b3345b9560cd1a25c8598b754c344668e91662dcab06c8cb54c5c8668d91963451b2762acbf51c5842865c9611362dd4f12b0e64ed5719951c51cab0d146ccf 117 0x200280901 99 0x1043409b517501,T 13 0x1be3ac7b96e0c32a67b8fb26662852cc58af64cc18e318633ca9952312554b395346c1ee3ed372b646d511671673dd7b 128 0x84000400401 112 0x80000184825b8cd209] (by decide +kernel)
private def s464 := R 7 [T 14 0xa19d629a50c9893d2a6b1853a9614d2c23449c9253ac495631630d656cdf0c52c23345e8bf30ea5a6e24a4747c82e652ca68cf2ed533165849b9060f916e5d8cd15e828989092fd5713514652c828ab9432bd6f 109 0x30020080409 113 0x400451455d416505,T 10 0xc1aba534aa8c9a925445ccb59571792a2524aa8bade83155d29a544aab2215355c538a326631c55996146634638bc97755d65 109 0x10020620080005 112 0x80823b0edaab] (by decide +kernel)
private def s465 := R 7 [T 17 0x548b953428640c8127e51d070a4aa633d1b1492ea2045248d9a21892a2b08daa9a448234751021a41ec378c25c8449525b82ce594b18c72ae2fca893f16a4993154c5b94714a658524b4aa641c312448691525b86590751c71 94 0x101100402000101 96 0x821b04d30b3001,T 11 0x2a62dc5c4a38b730c4dceb030cb19b36452b37c554cf1ae15315330a30cb71be958618c59be445372aa2fa62cb7ab635cdb 112 0x800204004810001 101 0x2108410d20610c001] (by decide +kernel)
private def s466 := R 7 [T 12 0x4d4b109b156668618af0cf16a31c559622b626c458a68d115e5593f335030639352c431c6c90d1a22ac6494d334eb0eb2b62cc5595359c2acb38324b3ad2544b294d3352b0c325624cbf 111 0x10008108020003 91 0x611c7409843044401,T 10 0x16e5d8ab95e2ae518d31374cc8d850c9b9de26e46cdf41c1ca594649574aca99071572661b23244d9be3953743c4dcfb 97 0x100000020020280001001 107 0x4304b401a4561] (by decide +kernel)
private def s467 := R 7 [T 11 0xb285f9832ca29ebaad2624a897129629e18937c74a7a52d5f1430cb1be19ea191b16153d5315b16e37c8d8958e52c2a78a7a96af8a78cb14b2867c8af8b72cc33ce55ad05 112 0x4804010021 107 0x124904b70195141,T 11 0x4e4b5867a86568ad96b3a42e4699430e32dc50ccf05f8fe2dca19b71a66186dd4336d1b06999e19e5dc539862a65b8869392b66da5627250d03 117 0x2000000400004200200881 107 0x2008401004d15b4018c121] (by decide +kernel)
private def s468 := R 7 [T 13 0x6b96726e1a233c6b8e549414e7589b0b492b12a588bf19a12a56cb534c54cbb0a5a6e2dead95330ce90b39a64ac9b89b98617630d5337c33c728d73162a64dc619be5bd43 123 0x409008023 112 0x823a00e20b,T 10 0x10229429a4ec4c992334954ac12a27c59992365350518cd17e8390f24e294aa97a1ae32c6f8658cd51d03 91 0x800a02004000003 85 0x810000411d027d459045001] (by decide +kernel)
private def s469 := R 7 [T 14 0x2a6638b337413316a688c73ec8d9be2364fc658b33bc6b907050cc71666e8d71b27583ecc716635c838d11de7182125a9a230475a0616a3c46b8294d11762d4468c537c46c9593b20e6c8304579f635c839ba0d14eca99c63aca3 91 0x10000000808802000000001 60 0x400000000821b04da1920d0c10004001,T 11 0x1622fc6d8bd93f33451a222962fc6d8a34940faaf93f28e1425746994753c619d21352c45288704e8611464fce919a4f49f1866f82357b12228cc1 92 0x20400403100008001 103 0x5147501941201] (by decide +kernel)
private def s470 := R 7 [T 12 0x60b623a49283bc4394aba9056e43a492aca24abe84e8a511a8889584d206554b297d05f9b63947794a256614325a719e2e640d5f10360ceb11b23e40d636246e4468a520a5f569 92 0x40000800400401100000001 102 0x68392296803182421,T 9 0x1712ca58c9b86daa60d118a6d8cd47414a364db1629a8a79030d31662ec5dc989b6a98b59531535dcaba86a0836ca7a8634d05 103 0x810802000301 91 0x10611c7401843000401] (by decide +kernel)
private def s471 := R 7 [T 11 0x56d4d052d77534c31710c31522dc5fa9a6d8618df29e9a8748df1850bd10eb9b023d4b184e4a6af6a7a8e2c653c29e604bbab666cbd93e1d622cb713d1ee3a4c314336d5f 107 0x1080080620001 112 0x228a9a80c209,T 13 0x1524f429c618304cdaca5343045babea78d31be5ad2b0ad0d32f46eaba14b1d22fc5708234c3681becf99a60ca58e957ce509391d60c51864a964f4d1 103 0x804a02000401 109 0x410d4379449] (by decide +kernel)
private def s472 := R 7 [T 14 0x16e2a59728621e3ac95b0630cbda9a1a63ac8788f8d321e61a6a0c360c9a9de0ef5d41d259c5d4b79372ce5f5c13bc3bd970b39be3ad352f6c082dc6c8bb21e6982dc619d259c829de5ed690eb44553 124 0x80024004011 107 0x100104114b4058c161,T 10 0x758d11b618636c4f4b395169c16a6986da861d259c6dabe4d4a88c14dc3ecbf9432da4f4a79675bcdf 124 0x8204004031 103 0x5147501941211] (by decide +kernel)
private def s473 := R 7 [T 12 0x15622260c4c8ab16b57d4f14f2b6b19862fa59464a620ab2be9aa1213616b2d54f15b29e26cc70dd05596b23c5989b2d4c309b2ce6482ad4f136629c22fa16a2150d26e274d7 115 0x1000800806003 121 0x2010550d4461,T 11 0x4dca9ad61611e28e8678e14d44d5472a67483e4b295b51c3e4779535052505c47cad630c929790b134537137262554b09de17924a9b96156d11 105 0x1000240200800401 101 0x10510d007111001] (by decide +kernel)
private def s474 := R 7 [T 13 0x78838cad344608344b89352b4508c1103264dd1b209d127156528f534434c6591b1ae7882b4849a2758df18214230437c819326e8839b251809950ca68b894141cef0993ac6b8e33442064c9ba1be3ec718a930495 128 0x400000000404401 88 0x2000821b04da1920d0c9,T 10 0x41c5d8588c93c4d71b234c2fa8394711b2fa9395b0c91b29b9d616a16e2c4ad98a3046c9be061992838df38c4dcfb 128 0x20400405 94 0x80212886a0348348401] (by decide +kernel)
private def s475 := R 7 [T 14 0x1622f45cc9f09b16634c1fc5d8a713eaf95629657cab8afa9e998a78818d3266af82ec9a90753c99829c5da0e4cd5f3065582824f5772aa8396e55c4385893d19a61a861622a24d4bd14f2ac618b70c917a16626cab1862dd9909f1262ac5b8c369d47 99 0x800a020040001 103 0x40001547409f51641,T 8 0x7a8dd2825bc9d2c20b8ada1beb38b5a62be8b396d27a2626cadea3861837cc351c2dcbea3a3d537 115 0x800812001 113 0x101011550d416111] (by decide +kernel)
private def s476 := R 7 [T 12 0xad17e344cb1825342dcf5031cad50ceb0cf1d63d433c7a996304a691b51c2825ad4b23634e17419e68af627d4309d2b62e467a7651c0b5a3e5dcb395631d430bf52c9d9473ad07 109 0x20220180001 111 0x101043609b417,T 10 0x1552da2aa51cad8d72e61311dc5f9734dd5d15b3165cc6b9375ac4ac5b85fa6e6f933 109 0x1020024080089 115 0x1043481841,T 5 0x14b1c65ccaf8cf 107 0x1000080080600021 115 0x1155557501951] (by decide +kernel)
private def s477 := R 7 [T 13 0x4d4668a189e971292a38a19255049a9ca11b26e434cd17e2ec6085198e17e5c9be2a21863342645690531d4714947418634c598a331d353a4286638b921a18ea39a21371724d486ad651cd7 91 0x900802600000001 85 0x10410d0061058000001,T 14 0xc319a06d19e2dcb8aa65fc29c931862cd8717520a41861b3616658d5f0c70d65fc438b716629e56c930d930cbf 124 0x8004824011 105 0x90410d40755585] (by decide +kernel)
private def s478 := R 7 [T 13 0x9b8d71b21b24ac3346c9b6658544b68b126a334af9b63644f44d4cb35d5715f0d337a6d8344db54411a1d46c8cd36d6d2829c8c49810bf2de51d65189574624c09655b49e9390b58952e45494f15a2d4b6aa27486593d14133434c659d236543 124 0x204004c11 112 0x8a3a00ca09,T 10 0x1c659cc895f20a4f426a53cb4a0a60c9e953584152364528c541413a2f4d31a2324629ee1a22ec629622fd4d 112 0x6004010009 101 0x18c70da06308401] (by decide +kernel)
private def s479 := R 7 [T 13 0x5453520a3645d90f13f2924145251d0b595f27ebc9511772eaa4a6a2fa3c5473a44fcba89fa0a1565f478a8e2a23045aa6a6f89f9772a2574778bc9491b29a8a49714756102c47498e274558f151d250d73321623a4ba8e54dcb789d2c2544aa8664ab51d11 105 0x240200800401 101 0x11010510d007111001,T 10 0xa98a79f214e53d0d5a49e8a999554462427c67b2e0a717e1fcc71532cc7cb0219e57d6b57462555 112 0x8004804010031 107 0x24904b70195141] (by decide +kernel)
private def s480 := R 7 [T 14 0xa795702c4cd4ac72a4e40c4d459c664d126a93818d6314714e2642d453abea189317e30c69826c5b9272a23026255f25429ccd16abe83347f0932e6192a18c3255994ac25652ca38fe16252c6693d50c9a8b740cb9 103 0x800a02004001 85 0x800000411d027d459004001,T 9 0xc18ad98359437ead92b2caa38778df0a731d53063aa65955f037d8328c4ace919abb94b 112 0x80084005030001 115 0x4d157501a41] (by decide +kernel)
private def s481 := R 7 [T 11 0xb59432f62ce2c4a5858961292749f60c33a52b1752d62a25e4a49d252d630bf3221512b4588c93a59515329635664cb197b29655d2b53c2f2a185c8c95d45f991604146a6854cb59792bec0a861226f4d48c90b11920b5953a4f7 117 0x6200200801 107 0x4114b72da4125,T 8 0x1712a26895d0e916e16eaf89c8b71d2ab9de29a3a54709caa65345c459cb2b025b5471392e2292325812daaf8324c8ae25249c8c49912924e56d55cdf 109 0x220020080101 107 0x400005505b73db4121] (by decide +kernel)
private def s482 := R 7 [T 9 0x28c7d96f2f6a68578d317b16e5bcc3a3ea183451f0f115e54cfb55c3124ac3788b5741762bd2b30c34c578c53ece91431ab2aea98ab9474ac13a29a78972334688c53ecdf 109 0x420220080401 112 0x82823b0eda09,T 10 0x2ce55cf74ec8394309d91b504988c71671d2a1a4e4ac31241d3b2629b87d93718e1b21be758c74ad4f 91 0x40000000000800a02000400001 97 0x10000410d0269449041] (by decide +kernel)
private def s483 := R 7 [T 11 0x2de5ec998b7a964dc52c9b97b53c5946891d2829f8b69312ce4cc535371352ca2ca5056706f282bda9e29a364a78d128258d3f43c59c438475071464e53f2961529b9ee3ec29c519371f63dd2b 113 0x100000002002028001 91 0x1040041043401a41241041,T 9 0x5b947624524a0886a9e59d1b18b16e4dca096755c53cb3a222ea59d250668a730c5b89294f33ce9 95 0x4000090080220400001 105 0x1010410d40754585] (by decide +kernel)
private def s484 := R 7 [T 12 0xb351cab8a393325c539be0b32666f8a320a32c609ae10e748b595f2d2334649412064d432c9a9ae6d829e4cd4712e166ab8a737c7485c4e298228c9c8e935c4e4bd9b64e89997714f0b356c56d432666b84ad6b2f64fc40c6995126a5ed4f2be53840d4325cab 124 0x2000000000204004811 112 0x800200088a3a40ca09,T 10 0x14326e18f2c4c315f4cc3124dccd16741d3b02cd332ac648cf13e30c6389d8cf0bb25432c679ca13b2ac9b9650e6598c743ce9 107 0x800a0200001 109 0x411d037d55d] (by decide +kernel)
private def s485 := R 7 [T 17 0x4cd0f26e4ac4c5b90cd1ee0d74d4ae90eca8ae935152a69710a18c72363dc5f9072964cceb1432664ad1d26e2ce52c9e8bf15215266a9e1ba3345992b4c44ccd757c4dca592b0a6a9e878f754c34429c5d8a94d45f9530df17e35d0310326a172689ee4ad3b 79 0x800a02000400000001 85 0x410d0269449041241,T 8 0xb98b31ca334286638bf37c494a18df0df17e53ca5a36698699252866c8ba9432ae2ccd1 67 0x1000900802600000000000001 85 0x10410d0061058001041] (by decide +kernel)
private def s486 := R 7 [T 11 0x5ac2acad8d75dcb78b096f474a68cf9b31d619656d7754c4d45b9111d22d2156638b515b59c4f4669752ee212b3a822ce8e8b98e92c29a8d737d5f 112 0x4004030001 115 0x11155557501951,T 8 0x5dd5d2d653c61c678bb8cf5ac1a63ad5319ea7a721b65ac67a8616b5349c9310508c55ad4f0a7ad659498a864f4b7 112 0x6004050801 115 0x11451d7505841] (by decide +kernel)
private def s487 := R 7 [T 13 0x1793ac50cab93d2be6f96f1253220cf0fe9a9052d654cb49f69b86fa8e0db2226054d2825aca99474fc28226a4f4b3b1a37c5aa7e16a2f49e94b13d1b6af93522250d370cf8afad26f93f2f633d4740c15337c9b8494a194d37d473ed33 92 0x2000000400401100000001 102 0x1000200822bea031a2421,T 9 0x2f44eca594134472857c6fab69a835d352ba3954f14b29e2d62dca5b1629653d7d59c276cc98b2ba3944ec8e97d59d43 85 0x24028080100000001 99 0x204000504740df516411] (by decide +kernel)
private def s488 := R 7 [T 14 0x1531531965e4cd58c5b4a894d2b65743a55f2ae9d8af85a8a3176374aeaa62be55d3b0a31765ba9e0a317e4f5512d62d2a695d0585832a69b96b30eb196d1832a65ad4f13d2a2ab8c730c56c619652ae53d31 111 0xc00b020001 109 0x451d067d559,T 11 0x15b11d5dca795f1f25a4a99492c216153c8e8a78f92be6b8e14d418ea787c93f2c28e8d72123854d 115 0x4800802003 119 0x415c3515c5] (by decide +kernel)
private def s489 := R 7 [T 11 0xad8b1aa24d4314a88c913b4d4bf0aaa762a6b19312dc4d46999b31d3713d17b53c4f5332da1562e53b41c2e434c578b74dc2cc2ad6d31d470a6a8e0bf2c64f5374ecd7 97 0x20028180080001 109 0x411d027d55d,T 9 0xc50d2bc8554a6b1229a55d612625c85c8ad182314e915718ea485c4ab94931569 109 0x420220080005 112 0x8082bb0edaab] (by decide +kernel)
private def s490 := R 7 [T 13 0x4f4a795b0e92ae16683a963bc3243c4d919a53c778d34ac2c234d2b2b68785395d28230cb68f70b9a92574df24e34c2b6b9a9e8d830cb92c219a32461a0e3bc7b8df0cd19230cae8df1ee8da8618e3bd33 79 0x100000080080a004000000001 85 0x10010410410d0069059440001,T 13 0x11127255ca68e926e1d2534ab94f3241662fcc339453c9b8a318a6685d8c31d624e30c4b8c48e94dcb337c3ac3ad770b79652d2505432b6939a62b655c534ae9652f6344aba6e6d829a6192b17e284429ca36cf7 128 0x20020400485 112 0x80821a00d209] (by decide +kernel)
private def s491 := R 7 [T 11 0x38aaea5625653c9e94d39453cc296d4d451ca69b626a286624b5abacc8b195f19a2da545350b1574574ad96527a6d8a693d3957d0e513d2824449c94d36c53ca89634d4ab1313125444d4a8aae2f2624a8a9a50d37 117 0x10200242801 111 0x40101043401a433,T 10 0xe934c688e30a336c7586d8eb0e31b6a69110b11423044685488f1325689d16a1a657ccd3a4bf 124 0x204004031 103 0x1105147501941311] (by decide +kernel)
private def s492 := R 7 [T 14 0xf72ae5dc55cbbb0a2ae31c879771863656118b10e1b2bbace4c5530c2ae67585a46cac2998ca9312ae2c2bbab610e2a6bb8b58c92ca538f718e55d43 109 0x802042008000d 91 0x10691c7409843001401,T 9 0x23a748cb2a651c2125e5615045942ce2c5310c93d541494505390cf9ea1462f2cf8731791a26ca121b2635631714754d 105 0x1000204200800401 109 0x11550d4571101] (by decide +kernel)
private def s493 := R 7 [T 11 0x24a34ca685cd6529a54d430a9b3e63d5b0e315d2f65e54318f56d570699654e4ab8af0578cf33ebe8579773c433c42aa6a18c28d127a3d45396e1532862dccf15e6585b8cb38d67 123 0x2408008021 111 0x10100010904b719a413,T 12 0xa78b38cb52c2f46984b8651a672a862862be66cb697155c6f94d0bf2965dcaf983336a78d34ac1d23354316d1432da544b94ad0f0a1a9e52d03 103 0x2000000800a02004001 85 0x411d027d459004001] (by decide +kernel)
private def s494 := R 7 [T 17 0x6190d2fa595752c24947489a8b68d92de3049f9092aa5d4e91355acb092556c584b592515b0ee5ac5d9d22ea4944d4e926d4f0e90e94d5370ba90f1464d8e11865441ca928d11be30cb5a6e888889251d22ecef 105 0x10000240200800401 101 0x1010510d007111001,T 11 0x1922f42e45f8c11922f48705a8868b93047495e67c6f84397e498218e926a52cc30790df23c494a0b2e344cf 113 0x400102402008801 112 0x200823a00c209] (by decide +kernel)
private def s495 := R 7 [T 11 0xc19750db1865d49b8c18cf186a495146c5ccd393318616769cba8b99893dcb295aa6831cb29b61b67b85a4ad334baa861b61892b43899a33aba97d4e42ac2c44acb936c648cd1432a267836c6495a3345a9864cce9 117 0x2000000400000204200881 107 0x2008401004114b4018c121,T 8 0x1e21e2ab87b8db37c5b831c719ee52c3247c9b6658be8a5a6e838648a90f2524c1 115 0xc08802081 121 0x10450d0061] (by decide +kernel)
private def s496 := R 7 [T 10 0x15529aaf8a195f26a54c5fcb399b2e616750ccd95f46c2dc9a9f663a8e0b728634d4714329aaf96b0e91a65ad534dc59c3a4a6abe1734dcb388298e54d4714d4d4ef 117 0x8000000001200200881 107 0x8401004115b4018c121,T 11 0xb694f1ae748a79961751ae51c9f8cb29e748b894116632d573bc5ac54ce93dc394748dd2ba26c7b9832be1462d4d316b32d07 128 0x2004480401 109 0x10412d8269059] (by decide +kernel)
private def s497 := R 7 [T 12 0x17e584b586794f2824dd75306414df0bf2964dd250a59052ea958af90f56c32457cbf0a360c555751ee4154f4444dc5f89baea52ca0905306ab85247a8c92fc4f85f97520a6f8cf10553ccb 115 0x40000900802005 113 0x10410d007101,T 11 0x18633c7b8286668bf54c678f71ec1262ad4319e5182e4688dd192294cf0e257d1b059d6124aa982cea796f54c678af50c8d96e0a527e324678b754ccb 112 0x1004804010003 115 0x49043401841] (by decide +kernel)
private def s498 := R 7 [T 11 0x2c2959491512826389589d92b59c2aca98c70d726c95a8e4fd030c749c2e44aca18c321c4ac638b31d45ac95a9a1464fc998b518e55a3e0892d42245c84531d1b 91 0x808802000000801 88 0x821b04dab9709041,T 12 0x53446c7494d51c3a48d94d54c3a4938cb23655854c9f947296749072ae14e2acae95346d5f0eb1c646cb712706ba9254d1b16e32c8391f30c46ccf 89 0x2022008400000801 84 0x821b06d2092008401] (by decide +kernel)
private def s499 := R 7 [T 10 0xa4868949534594c494950c2fa9b92714950ca78ab8eb51d071070408d11424494950c102285091c510244a9a51829a409852925c48914729a50c998f26f8cb 102 0x1011004020001 84 0x2000821b04da193090491,T 7 0x5351b16929a95abe17154c1b634d5359c50c9e8e929aaf9de16954c54cafa9a5ad37 117 0x2000000000001200200881 107 0x2008401004115b4018c121] (by decide +kernel)
private def s500 := R 7 [T 12 0x1531cc41da732232c2dc838ab09d32a9b8838b317e5545445dca9a9a555371965ca760cb2aebb8ab9532ee57cc49411969d8a99655b4cd0d31692a29b93d2aa16632d630c55b4669861413346c89514131531 109 0x2002c080001 112 0x823a04fabf,T 9 0x1a62aca38748cd4ac3a46c8cd16a598498b331c2c4d105c8f10bb34e638b38b708d67cb195695822d2b166698688b332d1f 103 0x808802000001 94 0x202086c3bfaaca041] (by decide +kernel)
private def s501 := R 7 [T 12 0x5345bd572a6958af96d10d5ac5bd3916f2da5755729a54d4f16f0eb34c30e65589302a9ace35c1a226c568d753428c699531866f8a88b595f5e4e94dc53435cc916d14d2a45b4e90d7325891534e42ca57d375e543 123 0x488008021 109 0x452dc769049,T 13 0x2be5b4bd9512ae21aa399e04e5531665cd5f29a50d6716753c69c534b89652cea9aae2ce69d4737c5347482fcd34941b6a893537d37 124 0x204004011 112 0x28a3a82ea09] (by decide +kernel)
private def s502 := R 7 [T 18 0x1090e94747a8a995d2129889aa9e0c331653ce11354248e9311ea1be2d25c45d96716a4f45e961272848598d117a70931068a9a7aaa61254247a93926253d4b34c3a42aa3756b29654d4f0c90e94d5090649d24451d1ea4c4e307194b534988888df474db 115 0x800802001 117 0x11554d45711,T 11 0x2b605ec9c9a233d4f2629b9f616d26ac18378c726aa38938fb5dd430e51a20d11caa78b8ada8787298b26253c7d8d14dd5315318e0c99a2a79314dd03 97 0x20028084400001 95 0x800004081043409a4324001] (by decide +kernel)
private def s503 := R 7 [T 12 0x5589a9432620c52ea4a8c49612da32c59a7a11e32ccd43cc309f94729e5c8cd2625848d89d93115e55898855a9e1562cca9a8e46cc32fc3341435ac50d531332a6528af53c5b5312ac43c549433124d46996d30cc7 108 0x40050120001 103 0x1043409b55751,T 11 0x2965554f12519a3446ea761ab1764f5430cd1a2a5abe30c534688c91362fc61a1e2764ccb710f0afa9e3753b37c26c3b88794f13e21e5386195e1a229c599311366f8b766547 85 0x20028180100000001 99 0x2040001047409f516411] (by decide +kernel)
private def s504 := R 7 [T 11 0x16d27a544604a88dd26e302e893e1816645446baba3445e8a95dc1b2ae8811a22a4c30a18a95a4c09622122e459ca8846aba30ce302eda719a5c8ae8b146c2fd373ac748545991552a2c289b91b1723655d37c2ba718b94fd89 100 0x4004090000001 112 0x4104004104825b84da09,T 11 0xb757ca98cf53c4f4748a324a9b8a994f0db0b91ea2dc6d90919aa9aae1429b831d110db17e5b92557cef 112 0x6004010003 115 0x145157505941] (by decide +kernel)
private def s505 := R 7 [T 11 0x15e2ec324c70892922e46492a14f57cb59530789722243acc9255750818ef20e5c8dd16a324a4946064a9e9593f2be54c5348da767b8a48c91122d4bf 91 0x808802000400009 96 0x821b04d2093001,T 13 0xa1a0e3bc7d8f72962ca4d499a6e2869385354343c46ca596326643d83093a863ecb191b2665b82bc669ca31c5f8fb0c74dc6f8f714b28693831c52a964dc939de43d77 85 0x20020280100000001 103 0x40041041043401a41651] (by decide +kernel)
private def s506 := R 7 [T 11 0x2ccaa9a23745e89894f31474859cada12474b693116b53c3aca795b27a5b49d072ada4f4b394f2ad7d04db5666c6d9630a7b3e27a5a9695ac504b5a962da59c5354f5ed6f 115 0x1000800816001 113 0x15550d406101,T 10 0x658d991146c3024347296914a334df3ec5345d4828e919a59d810c31a632c74ad2778699431de4d4eb 124 0x88024004011 107 0x100004114b4058c161] (by decide +kernel)
private def s507 := R 7 [T 15 0xdb4248e8f51ae1ae1925f5091eac48848c09b52822751d29e3241b63250923a35d970d7624b70f51ae192d28b197d2a63d5893141b68486295b3d4758d734c2c6a9abe2925842de61cbb8cb30d4f1d635d350f926a3245b8cb2c252ce1 115 0x8004800802001 116 0x20ae1a8ae29,T 9 0x2eaa995537c554e92362aa56c6786795b32c74a961832d6618ab16e0c91b263c9f1bea98cf50c5a455cc4aba59420a3655d50cad91f15355547 112 0x4844010021 107 0x24904350195141] (by decide +kernel)
private def s508 := R 7 [T 13 0x1664d4688bd16a3bc7b90f19614349c2f50f3ac2f627a524a3ada49c29263c65ac65b8ae94950ce5049d632867297a10a3045c8bb1792923245c9ee162729a21273c4286625632da49ce51d259a361825242dd370d146cfb 103 0x80080a000011 97 0x400010410d0069059001,T 8 0x568569953642fcd11392825e8688d917a1a22f54b41c2344a8ad0539726c84e8ad3444e45c97a958688bd0d11552ce494bd54d0f 109 0x20028080501 107 0x1043409a4121] (by decide +kernel)
private def s509 := R 7 [T 13 0xb38e3584ad99650c3d4bba9a186a99551672a625654ce929a1562cc28c9b1b63d54314d35e29a3e4aa9535bc5549f12e5fccb0f52ee0f550cb996732c6d8c343d4706398638c13d3b259d111f23a4c71312fe65aa609ea223a4c7186af8558558a697f32cc7186a3a9e1b624c4382ec8495529a5849e95332c4f4e32dd3f 112 0x24004030001 107 0x5115740185511,T 9 0x26a31c6c8bd0c51572b43bc53ca3a6a15353cc53a459453d5f4e458cb74ac50cf7 103 0x1080080a004001 107 0x40000041147501a4165] (by decide +kernel)
private def s510 := R 7 [T 11 0x5ac59c9b94f1712b6ba9be2a2684b8aae1720896645c96e2d66585e9b2b08b8991153316ad8665532d6364ab991584a786a4b9192365674441372d45c8c521aa885c85998a2142ccb5584e9 112 0x44804010021 107 0x4104350195141,T 14 0x51c182574a3a9e59d751475ad5314726ead9be36475860429e6f8f51b2b49511752dea4aa619e2eaa9a823165ac7595b51d431512ba1533ac6ca860d913eada8e50511 105 0x240240880001 107 0x41043401c5361] (by decide +kernel)
private def s511 := R 7 [T 13 0x28e4f49a97929250451d890b398354cadaae5fc29e4dcbf8c337d6b16b2dc18633d6b0cf5041acad8cd0cd19eba8a8a0a15630c5b8cf60cb3aa616e69c678c351d430558b3aa6a795b16716754d4328e33d11 117 0x240240881 99 0x41043401c536141,T 10 0xb38cf0c58c760c5254b12b335430678bf31c959be16b1ae50cc70ab2f29a84fa927485992b1672926389f5343c4cb 100 0x40c4010020001 94 0x2086c3b682c8001] (by decide +kernel)
private def s512 := R 7 [T 9 0xef0b940c534b31ae3c43bc838d71c66c85c90730440c838409c61f635cc50c10ef1f6b89410e3212364812d4d111f1712761d4fb1c613e838a49312ae544a39d635cdd 60 0x800000040440100000000080000001 74 0x1000000002086c136864834304001,T 10 0x1de4148886da3a5341925251d1ae26a524eb0b79494d5091ea4e8628ef2a24143ad471091ae3ad4d26a7884247a8d728c598848f534cab 101 0x10002002048004001 113 0x11550d416101] (by decide +kernel)
private def s513 := R 7 [T 11 0x30cd1868c67ad2a9a9e0d119aa986498f57d4914f19aa08a7a8e29e2ac1865a8d11922e466ab66981a63945c8d121c678cd54c2fc8d8b31a6a3a560bb16629e5dcc354c54d410c351d43 111 0x9008023001 107 0x41043501c5161,T 12 0x4d8c52a257ca98498b394b2b66985f8cf2ce314b594f54c4185994f06996563ca7ab6166b5946a68424b094f54c594af97956c57c6e8c529e3d56b4e41a6ad96b14b53525 115 0x800802005 121 0x11554d4571] (by decide +kernel)
private def s514 := R 7 [T 18 0xdb1ca4cc6f94f036c568c919ab694d6249895b27229ea09c6262504f12562be53cbd9572a6272b293529a16eae86f9575b4f70df2ae624624a9a9a312ae9310d3312b296d3ec938c49632da5049c94d2ca54d0f 128 0xa0400405 112 0x821a00d209,T 13 0x548a794b29a5449d9472544ecc54ac43c9d88793b2555d09ba9e58c699472da4ed35057a9e4c49da7e063977276a794721e2eeaba5618a34c5493b4fccd 103 0x800a02400001 107 0x1043409b557f] (by decide +kernel)
private def s515 := R 7 [T 13 0xa89692e28799754cad843cb8aa656cb2aee3165f4b28e321a2ea5f429a779895a4b295154cb8aae2a64f4b889aaa2b386157d0b52ce3a4b88ef17e10a624df54c5a4a898527a5c85949c8b537ce31531c613e594bd8b52e4cf0b4a72624b89794355f 117 0x2000000000000300200881 107 0x2008401005515f4058c121,T 13 0x828f712b1c6c48958d15a4624beb021952fa6186d8f71d2554718eb6242fa61b02a9882ad6644604c8aca21e33d11 92 0x40000000400401100000001 102 0x6a392296803182421] (by decide +kernel)
private def s516 := R 7 [T 15 0x3125044c4cdb0a6549a8c48850db68c3acb113652c9a8558eb3063064d8a096556c30c6f9b652cc769c4d4ca86d8d32f652d6d2a2234b39892822d43a47b91131252cb38db15b0c32e63e54f29659d752822ce3aca58db544c714f2be52c625672ac5b4b998559599 112 0x8104004030001 115 0x8000048155557501841,T 11 0xd315e15711a5d8af17e16915abb93734c6fa563dc17637c989574ac17a304d350d070b293d26a534a0ac64c50f 97 0x20028080401001 107 0x1043409a4521] (by decide +kernel)
private def s517 := R 7 [T 11 0x276534c506895b19a498b357c29a6b8cd34c4ed2709da061a6688c732426218c5794f0b34ed5f2a214f2a2a99633064ed271271ae6995612634c34d2b0bf1ae335030cd394638af93b2ccb7 111 0x10000000804a020001 109 0x410d027d559,T 11 0x5d8fb1be2dccd0b11726b88d8d71722a25b4af91b26e49d8f0b728629ea6af62222c4264b9574c317b14a59ccb 114 0x81001014201 94 0x80212886a0348248401] (by decide +kernel)
private def s518 := R 7 [T 14 0x95a621372c45fa760c52a4408d11422b4538b71622f4cd0cd1b22fcc30cd0cd1b26186693f26295833474a6e9d99e16324e24e2fd472ac33434cbf2dc618cf0e94eccb 114 0x1001404001 107 0x104741df5575,T 10 0x1eea99655dc5342dd5326a9b84e474aa650cb8a1e1b61de2dc92aa616e50d7755cb38ab94330659cdf1891732cea89491255c547 117 0x100000000000300200881 107 0x802008501004515f4058c121] (by decide +kernel)
private def s519 := R 7 [T 13 0x65cbb8659ee50c77aa6594b588f8c1a861d647cb98cb33c4f4b99ae19e718bf0c517a38c5f9deab85ecb285cc9f2f6594e51d68f9431be0b893237d733dc6145f9de38d5f 128 0x101402401 112 0x2000024825b1cd609,T 12 0x17e4cc6c8608ad17f11d2a65054f29c5d8439372fd0313527a54ca907b0df13649c99aa65048e8d73441b2335071ae26e5f96624e53c0de4a8d137d2b 113 0x102002808001 79 0x1043409a51241049041] (by decide +kernel)
private def s520 := R 7 [T 13 0xa593d2f65a4b78a334614655d530df24a5ec51ae6538a895327215d30ec597d2a6a68a9aae27255d254ac14655c9b0a332617a2dc5d8cd2d2374d330e4786b0a691ea989291113655cb795f20d5b 109 0x1020020084009 97 0x105451d4161150401,T 11 0x15b43456d7d1a329227a7d9552fe1552fc7dae6139171534ef2f657cb595156c37cb98cf0d33ecb5acea989c94d1d25ec4e474ae656c624bd9355ad37 117 0x200240881 107 0x842008401004555b4018c121] (by decide +kernel)
private def s521 := R 7 [T 11 0xd88d921e6b87285c9ae92875830cc135d570cd1b23946ba861824945a8ab0ae951304698a899a9b8c196716234c6b8c117e334b937c172698c1186334e9 124 0x204804013 112 0x823a00c20b,T 11 0x40cbaa8e5ac959be32c888af9554e40e560cba94616a2a4648e51367b8d90d91ca9e90550c15a3945aaa61963ed6f0d127557 97 0x2000000020024088000001 92 0x80a08a5a00c60908401] (by decide +kernel)
private def s522 := R 7 [T 16 0xcb28e4ac0b72b437c9b14e3453715b296c58688b714eb78cb14b2ba2565ccadaf25c86f8a7266638bf17b20a5b4b8aa66d854cad8af36c33c55cad9b657ca3a562a651cafa66778e3 124 0x804044011 107 0x411434059c121,T 11 0xb697b524b48c90588b337c4fca79763165b4a798e7082c25d4a7ac6518e10e51666f82acb494d53cf730c3246f8e11de16e37cc48e11de3a54d4240c7414b3ad63a531 115 0x810802001 105 0x1011550d45711011] (by decide +kernel)
private def s523 := R 7 [T 9 0x7489bac20d934d4d47450457d4d424272a094723a534f51252824e53113f35c4247a884865a62a08f913141430c2cc61ad6192658b58c33a51d0a88d33265851d0d32d657d095354b 109 0x20420080041 117 0x10011550d45711,T 13 0x32429eaf89b96719253d5323a51ce90b0ae629653ca3a5688821c64aa6658b70e92222a63c52b1372f454ca39caa1829ca998e50cdf 103 0x90080a004001 107 0x40000041047501a4165] (by decide +kernel)
private def s524 := R 7 [T 14 0xd109f0f629cc90a68e94dc4786faa62e4bf09d2dc23c53474a6e6787493916a146928534e90b49cf27e5b54f2121cd3914e11e24c5747c94d28d252fc60c519532dc2fc678a337cab 112 0x204004010801 93 0x1451d41611511011,T 12 0xe517a475071de3dc9383945ea0e3bc7b927196a194b1412ba524788df17329650d273ac9b8a18519432c69b8a69574fcfb 107 0x100080080a00001 97 0x10400010411d0069059041] (by decide +kernel)
private def s525 := R 7 [T 9 0x2aa3a47ab3632a5343657117ade8c195326a5343c4688d918ab8846c5b8e65eb4e29a3c41d46b92e2fc9f0a68bd60c1d45e94d54ccb 109 0x4000120220080401 112 0x880821b06da09,T 10 0x53c658928a70de5fa4e40c7d821d271f6638938eb0bf1a63447da767b89c9811262f6a78182a790e93853c8758d0f 94 0x8000100140400080001 79 0x1043409a51241041041] (by decide +kernel)
private def s526 := R 7 [T 12 0x15626cbd93550c1a2b194f14f2c64d58352c4d4fb08e9832c69b8a6aae15d534525410549cab2a9e8d8594a68324b4acac798326aa78a796327a9b852ccdaca5349aaae958c1a7e0df1a25749aa864f4a494d2824fd0f 103 0x80080a000401 109 0x10410010410d0069049,T 9 0xa0abe31e17a394bf17757d7d04fb1e16e29ca0abe1865f9721672ae2dcaf9722acdf05f9726b8cf 109 0x1020028080101 112 0x20002823a86da89] (by decide +kernel)
private def s527 := R 7 [T 10 0xc30bd50c544aaae6292c1971033537292778ba94950c136c897d2e2a8a9a18536aa897b0db1565d4a4a86a0850cab9722f256d0d1565245acb29492f650d374d42fa4887499a2fa528a19552e55f 117 0x204200881 107 0x842008401004514b4018c121,T 10 0x28e14e61d2b0c34ec2ce9d9531534ac718f153413b20d931662121773ed2b28e4ec9faa630d5714d2e21a65e8a49792d22e4b6ab655c5345c9094ad61 91 0x808802100040001 101 0x411d826904c01] (by decide +kernel)
private def s528 := R 7 [T 10 0x2a43c8891b2324624b89612a2ab834c61992364df0548db2b451ca88c31325e87595b13630cce992658a88535612a26a4a90678c314a54899624534c0951324c115f28e55c60cafa9653c2f2ae8a935aa68a597729e5aca6ac24d4e9 115 0xc08802021 112 0x218a1a00c603,T 10 0x12627c7d8bb10324e678648588c94dc5ca7616d1ec4f8314b693928c818aea862cccf46c49c5c86394a1394dc8d98a2f4c3 104 0x400501080001 109 0x410d026957d] (by decide +kernel)
private def s529 := R 7 [T 12 0x2d227d6704face3a54916750d5f04f8c314b17e63abe0b73265ccc3b1e2862fcc79110bf2dd5f2fa534cf2d6a782dc9a98e2d4578679a62a66f85f86989b2be6784fad615e2fcc30a1a0a59c5f96e36d1b11b3ad37 113 0x2022008801 107 0x1455534059d121,T 13 0x51c9f90f26621e6183250717947c95832c64aa6a4834464972a190f28e4fcf709f8f754c54c7ba864cc31ca8a36444df13327e7d851cb2ade2ae50ca89652e24fcc0989182a98c4972584ef 102 0x100000001001014000081 107 0x400004304b401a4561] (by decide +kernel)
private def s530 := R 7 [T 12 0x1251deaf83146c8638d92b5390d91866f8618d92dc21c325672962fc5898215a30c778c532d351512c24e459c6cb2a66c2f25a5752ceb28cc9612f2c18b3ad62d25b459d615dc2c4a58304e359d5f06cac24e4b496d54d11 82 0x2000180100400200000001 112 0x48218a5a04c621,T 12 0x1473ac32c669d20bb9533a4a8a9e51cb58b534c2d65a4b3a8e53cab84394f54cdf069ad67182da5c9be1f4db 123 0xc088023 107 0x1411534058c121] (by decide +kernel)
private def s531 := R 7 [T 11 0x5396b2fea98759030bf1d26d8c09715ac6ba6e2a65ad670b5a6e2e2705532c6ad85ad532c655c9f8cb5545447585e8e919ac08b7ac6a18be8b5ad216e5f4b5b026454f 112 0x40004004811001 115 0x124d157401841,T 11 0x1362a6434cb15a8f8618bf1960c32a65b9430ab186afa366f82225cc9b14d2ae569b61866f8bf086a664accb43c2a651c5294d236444bd93615a548678df50cfb 108 0x40040110001 107 0x8401004114b4018d521] (by decide +kernel)
private def s532 := R 7 [T 16 0x16731e72c4d8b30cd21a5388293d24a6388f86697b27a5d49b95b2d22f486a9e26e4f48694f37c1fc5094e61888888a9655c9a8b3a8246c19a55a9e4349e93e1791d2a796706694131d432364346049aa6e678ad92521a46ca795714f4dcb7 117 0x10000000240200881 105 0x410410410d40754585,T 12 0xa79730892e64f45354f2ac334574aa9862dceb15d2fa594a6ab63260dd18aae9692eec49512ca18a334549775352b16352c4f4db 112 0x84004030011 115 0x4d157701a41] (by decide +kernel)
private def s533 := R 7 [T 16 0x30a1d46f9572a65b4569650c34e45b479153282b484fd531c92d2a08b6965494619520c31846f9252f2b885046191a1a62e49d0c31be4a8548d319a30cad3242c4568a095d27221e619527286f9772fa57c56d4117d296b88a0aa62b4c5 109 0xa0028084001 112 0x825a04d2a9,T 10 0x638cb54c61831c9aaa6698adabe0a794d5ac31c47a8e69831c65a8e59832cef16934c525c11692ba5359726aa9a562921d632d532be9385352b2a657d3f 91 0x808802102000001 88 0x20821b0cd20b209041] (by decide +kernel)
private def s534 := R 7 [T 13 0x34c4d4668791c636c748eb15137c364488eb50d3715126e26e6f96f1522ce6994b53c19a7594b1631be3ad370b51b2b790d51c4341fd512862de54c8685e9c6548ae9530a916a7190d4d557 103 0x40800802600001 95 0x10514750594121001,T 10 0x3bc5e90f33c818c90bb16a46cd114d0cf2d6495470e92965355f3ac3ac2dccb394594aa8a6955604c89691472a65acaaaa25e4df 92 0x2000000408401100000001 102 0x100020082296803182421] (by decide +kernel)
private def s535 := R 7 [T 13 0x9b8b88df1a24cc5c4b7975162caace4f4294c49413ac2f69b85c5991925944ccaf59c2bc61a7ac08599a31a615e4e4d10529c1302c4a6630d6d068ace5051d0dd34652c6582e4c497126e5eda3162374a5aceb183ac638d937c4c86e8c517a434c30f923a55c429a25058b 95 0x100080480200024001 107 0x4114340184101,T 12 0x57cb38b71d6274559be13a30c628cd3bc30ab48588c32ee6246297d5749a861aa216b30259ca596a3356531c5450d 112 0x8006004030011 115 0x8155157501841] (by decide +kernel)
private def s536 := R 7 [T 12 0x27228e4f5692a47d0851222bc28e544d317e33c34cc32065491a14723a548b13742cc6584909b95e38c8d32428e54d8906fa8eb48ae953584a8939063aba1b54d099821584ae9514d4c5 112 0x6004010019 78 0x86286903180000001001,T 12 0x15f2aa618a72669b93f28e15e0b72a2a6a3e51c9f9f62d231cab99e15630c8f91b2567b8bd95734a6242a65b8a999e2a6559f62d454ca3a6657d0f 116 0x400401101 107 0x8401004114b4018d533] (by decide +kernel)
private def s537 := R 7 [T 17 0x55cb595b2724d4a68a6a562ba5353736c53c53d6b15b29e8382bc5195b5e4599631a635c83a865340d7282ae9472b653caf8b341c2145689950c36c4c93555c608bea9a5c88114327a4ac6b907157262544db4dce5 128 0x20400485 111 0x40101043401a473,T 10 0x818b718e28e31c5b9af16c4fc959050d913e29d330a72ce27ea39be0a926cb092b31cab0c71863bc2e4558b337c8318b26231663a960a537cbf 101 0x100002042008000901 115 0x611c7401843] (by decide +kernel)
private def s538 := R 7 [T 11 0x524306c586b5812c25e55b1d6af85e8bb1c63246b8c51d2708368c72d2698ba8b095f60c5f8c51d2384ef18132a634ad9612fe14664cbfb1e2ea3dcbfabe322bb89c8c9292644bc8f960d7b 115 0x18010800806001 121 0x412550d4461,T 12 0x2ce4c4929550b717abf85e8d127c2649c8e9236678bf03a466a864d44d95151c5dc6197314316e5b4a69bf54d1b18317e54d2b05e97d19a4f4b72a62ad3353c33d57 99 0x800a024040001 107 0x1043409b5175] (by decide +kernel)
private def s539 := R 7 [T 13 0xab94f31c5791f3746586e8bd96311a2d4d341c818478d31562ae8f8629532fa3c4508d949ceb09ba564cc639031e26f84dc7a91f266a18a3a9a20651d070f52662b63ad07147534d305298a6f8cb3bc26a6e8c51a616122458509362688688df0ea3d48d8f12e4a68c10c736591 81 0x202200800000000001 88 0x400002000821b04da1920d0c9,T 12 0x8285f8c318a2e424c618fe21469b3e14a14a5f8cb0a5344618b918ab48a994316630cc71651865347c88933420a59d692e250533 111 0x1000804802000b 107 0x4114340594105] (by decide +kernel)
private def s540 := R 7 [T 13 0x1613347b8b0acea193914356caa9571632569b83dccd8f610e35c7b91a1391d6584ada0639437c728eb59c9f17b1ee61a9e18b2c66255d1635849ca7e0e51a2a195716d26258cab8b18d136c71a7e54438c618eb53d05 112 0x4004810001 115 0x120904924d157401a41,T 11 0x2ba4e492869a9e4ccb58df17e16a52c9e98517e1a2394999a626652ccb0f517e5993e19628c828589a62cc6e8bf2dc28c162474d150c345631a62cc728c49714ccab 107 0x1000100080480200021 109 0x10450d0061041] (by decide +kernel)
private def s541 := R 7 [T 12 0x1572ba56c2b647ade2be5ec57d7d1871f2b793a11e30eb78cf15737cafaa60f519234c418e50e56346d0b75a420cafaae5ec2d64ac53ade27c6f8af28cb9 109 0x11020020084009 97 0x5451d4161150401,T 12 0x6c9d32aa56d251be4e47485b8df1d23bd1d2a613618235c688bd2dc28cb38cf1d221ca59dea68b88b70ad16e2f46ca9a2c6364df0a69792b4428b53a535 115 0x800822401 121 0x51d54d4561] (by decide +kernel)
private def s542 := R 7 [T 13 0xc31a22fd1b12e13709727d8f14b47c5f89b8b733cbb09586e89b156a394b23c286b78de2de3f8a5a3e2fc2825c8d90fa374cf34c0faae88b28229c2e4648dd30cc7 109 0x20220480001 111 0x10104360db577,T 9 0x17323e3dd4111d09314a2fc59a82678a794b2a25c45746f8b297553c68a221b23a45854f4742c22fca792623e4c45ccd18d150ca78be8e5584a550553 112 0x4824010081 107 0x4104340184141] (by decide +kernel)
private def s543 := R 7 [T 13 0x624629690c70a32d46e8bb11a3dc62a2218e2ecb70c50c73454d060ca931c6d85499e374166578c71b6629d20578a5584a78c4a9254838cc715e2ecb718a60831cd38a49a760cb198a4d4df 115 0x808802401 107 0x14755353584401,T 11 0x16716319a31c98a6e4fc58c9891d26a0d92ae585632b631c9aa7e19a3164e84f8cb15d29a544ab91a2fcb90ad999172629512be2ae475354dc26cab4ed07 109 0x20028080005 112 0x2a23a84faa9] (by decide +kernel)
private def s544 := R 7 [T 12 0x19ea186796e2fc2dc524c11d24d4fb067c8f13e5bc5599b19ea182e4a08a318eb786399ea58518bb09f19ec7a7618e27c678bb4dd07 109 0x20220080011 112 0x80821b06da89,T 15 0xb7152334a88dd41cb795f1a64d40ab1a6b393d19a83a8627658d4b25646c504a689e967169544b6ad64ec5d4a593d57cc185c8c94d41924f8639695045a5652a54f 103 0x800a06000401 109 0x410d4269449] (by decide +kernel)
private def s545 := R 7 [T 10 0x58c5fccb9734c41a26d8b4aea3a47b93d50c2c668cd11be2ee6156b282424aface2c627a59c7496930ab586399618e758b38e95ed4f 112 0x40000008104004030001 115 0x48155557501841,T 14 0x5558332aa194f2662d25f4d9995302a98b49652aaa38a9947312a485ccb292b302714b796114e31d8f1492de31d4718154d4d0ab94718e9591f286624604c49614cd5f 102 0x1011004024001 88 0x821b04da09289049] (by decide +kernel)
private def s546 := R 7 [T 12 0x688b5312595430c49eeae9331be54417e764b19a25ad4b07494b1676fc9f167296cd833d032e650c99aee1b2394b4acaa785754315d2e2a893917733e58d4b18723e192544b4aba1392c27191f4ac728d153d05 112 0x8000004024010001 115 0x4924114b401a41,T 11 0x29a5c8a519a0df0cd31c5ba367585d8c3074b0269a1e2fa2949a88290f1b227c438d314d26e61af22363a5693bc3a51f 124 0x8080024004011 107 0x4114b4058c161] (by decide +kernel)
private def s547 := R 7 [T 11 0x7b84c8d10f730d071961a62ba55d7d2e2171544ab95f16d27aaeb122ae56d532ca6f84a8cb304664868b12a62a6be86f89911632c608a3a1a35d8915326e4346baca4cce9 100 0x4004810000001 112 0x4104825b04d209,T 14 0x36c1922f466aea38c5d862d475acbf996b38b5ab61b616b2ac0d92d2b395b30e35d7736c619961ae5fcad9633165bac216e1866f8b39612b6658d71c6a1835c71ac250d4d 112 0x1024004010001 115 0x41157405855] (by decide +kernel)
private def s548 := R 7 [T 14 0xd311f18e1321e4449ba2945c84d589212524c10b90f2264c537c688aa94f3ec09941c8f927344a68c50c537ceb07588341c1522e50715a698264c537cef0fb24e3bce3 128 0x404401 81 0x200001000410d826d0c90686481,T 11 0x14304996f266cf8498cb3ac585632eeb38668e92de5dc2d4688ba8d12e25853359cef0d116a33d5705c8c92d43d55d0cd37c618b38c3534f7 112 0x200004064010001 115 0x15241143401841] (by decide +kernel)
private def s549 := R 7 [T 9 0x9b9b26445c8c916b2dc53c9b89bace2ea59c26c4f962b9861a5629e4dc4ad6754cdf0a78f75ac1b2438df16728e314c954ccb15f2ee51c30d570b1312b982b418995192a8ad61a90952e5610c9544a496d54ce9 117 0x2240200801 109 0x1010412d8269059,T 14 0x1350889a65449a9431352a26fa6e059dc328cb48d95bcc39630b937c7590d51c2861dcdf2de2a432cd318652d4f16727a146cb88696f0c320a33ce35b438c618df54430d350e350d57 107 0x4080080260001 112 0x828a3a82ca09] (by decide +kernel)
private def s550 := R 7 [T 14 0x344a51223a45c8df14b21e4acd90bb15e2fca58f738c0a74164d90f2566c89e8f734c46c8793f20e4acdf0f738d310e927a52d6316717e34c718df12b3643646f9d28e840ca398e13d43c8d9a237c51c8d9b2758d7 85 0x40000020028080400000001 91 0x1043409a41241041,T 10 0x15d26a52428e1422255f3bd330d915f06b1a659d534dc54cdf0cd13a54c2b4628cd31d474ac6b8a389a8cd5ac2fd5315357d27 91 0x808802006000001 88 0x20821b0cda0b209041] (by decide +kernel)
private def s551 := R 7 [T 12 0xafa862a68894d12b2aa50cb59962822ce56c9ea8e26eb58535672aa4f55313d16aaf9be0bf37c608b5996728b58b48c296b5449ea8e2aa4f5530cf57ce913727a256888ae99327e5549eaa630a574bc9112ea30a5dcbaaae9a8aaad62a65554d28257cdb 92 0x2000000400481100000001 102 0x1000200822be8031a2421,T 12 0x256554b3878ae635c6249c8c938c16e3d4688d962c2346496538d070d31c67d933059d8938d031712725e46c97b5bc3dd53 128 0x4080400401 112 0x104825b84d209] (by decide +kernel)
private def s552 := R 7 [T 12 0x13d3060ba714ca8a55d4678baad659c1752dc67aa65bc638a50c75acb3abe2d650cad9031d6a38a996f1752ce2d4a8a8656d41 122 0x410012045 101 0x42010450d006104841,T 13 0x1531d652ca395b2d63140d3316518d9122a99472b65b8ad8c555caf8175bd0abaa6574f70dd1564fa8627e59c624cc8d94944255718b50d7b 76 0x1004084010400000000001 100 0x36825b0cd209001] (by decide +kernel)
private def s553 := R 7 [T 15 0x32c998bf51c618b70b595f2ce4a8b1058a8656850c9f1868382d2439491623345f8f751ccb10719a3dcb731c1a25ac6697b51c3353b18e1326189d8c32bea68afaae0cd30c9da8635c31c28c6ba9a2ea644af8cd50ccf12b2ce28c668bf2dd37 94 0x101100400800001 85 0x810000411d8269c59800801,T 11 0xf719e2d69b850ccf17eab85ccc5997524655670c32c69b96d15d50d5f1b90d32865b4851412d662c6faee31d4706f8f72ae34d670df50d53 109 0x20120280101 112 0x22a21a80d20b] (by decide +kernel)
private def s554 := R 7 [T 10 0x1ea395432222da5a4a395327a574e90b318b34e5c8618d098b2cd371732da2ca505431712caadaa618f2c6a19566f8ab95321a2562ece917e6786091121a3a4d7 124 0x204804011 112 0x823a00ea2b,T 11 0x4ec9b8544951ba2952b0b714a5982344a8a13a45b8cb1be295350df0e918237c5b92a294c70dd0c1254d1 103 0x808802420001 94 0x202086c3b7aaca041] (by decide +kernel)
private def s555 := R 7 [T 12 0xb95dcb68b58b72ee33c6fa861be33c172524b0a0e21c30cc747d5f29654c29a3951f15d2da57d432b616d2a25c94941d470af11e54c5b90715316e5f8a196157c28664854ca1991604c537d37 109 0x220020180101 107 0x400004504b729a4121,T 9 0xbaaa64db362e64dcc3ad62ee544b58d956c22cb18a32ac16954d052ec17e5b8b31761692a2a997115b524c314729e4fc5c9493366782ea5455350ca493f2ad2b 124 0x4804011 105 0x10411d40755585] (by decide +kernel)
private def s556 := R 7 [T 15 0x11b0a8a9a4d4a09312d629ca595715754c5b49898e8f94309e97b2dca894326a9b82bd431962864f4c095129eb584c84c95d30a2e4b88cd585410cb4d42ba5456b3a527 97 0x20020280020001 107 0x41043511b7577,T 11 0x4ec67852ce319e4f92b14f27e256a485b53b29651c8f949624e915323e28e53ca99512922ec5aa566f8619492a25049faae1e238ccb 100 0x44044010800001 84 0x821b06d2092008421] (by decide +kernel)
private def s557 := R 7 [T 12 0xbd8eb55c2ae2ecbd9725bc2f44386f0b6788b096f20c61cbd96f2ac33c5394734d430f11573ec5596f1a6ad823c528c31a2ab85c8cb16630c32ca39566f8bd8ab2ec14ebb94734d53 109 0x20220080401 112 0x8aa23b0eda09,T 11 0x19a13d2b69d89d91d344958b311d27cd308729a26e70440cb94ec4c98a1b921c182a3b2a60c9c89914f2ae554ae8b395754d3b5b4664749892724ed35 111 0x800a024001 85 0x410d026d459040041] (by decide +kernel)
private def s558 := R 7 [T 10 0xa18335511de50c50d411432729a9b62a22863bd4d1432565ccaba6a6183dc63a6a6256b0bd96b64c36d4314312b5449a96b30c2d6d38bd16b30ea6ae62ba5ad8317b5c547 117 0x100000000000204200881 107 0x802008501004114b4018c121,T 12 0xa69652ea57cb09572b62eea197b18b2aeb582bc51a9a17e33ce916e21a5c4bc8af967604df4ac28c624c897929257d432ae584f7 109 0x620020080101 107 0x400004504b73da4121] (by decide +kernel)
private def s559 := R 7 [T 9 0x578bb8cf0cf1b2af9470669391866f866976a9a5615719e5ecc31392ae7d94b4dc33c58ca1abe167294554c0941167524cd54d1b 119 0x1000080080221 105 0x11452d41671585,T 12 0x18624cb18c9ac253c988628e521253cb1863aae5b8a58c2884afe5e49e93129e4fd6b2c66582acb332629253d831612fab19be0b13942acb093f1be6c8638b131525 115 0x200900802401 113 0x10410d006101] (by decide +kernel)
private def s560 := R 7 [T 13 0x6f8d30b12965449e939274274548bb1a613559cdf1de47ca7aa617e2c49a93914f4149eac221e16221c9e9a627a6f8c52ac62441441599312534992d214f414588bf27a2cca91051de54d3931c2ec2a4c713f34ce3 101 0x3002008004801 116 0x218e1a40c61,T 10 0x5792b0584a49d28fa961963054715728e9994307495e1522dcc705acbbae251ca9305370628f26242b4e91a2304df 109 0x20220290001 107 0x43043401b4561] (by decide +kernel)
private def s561 := R 7 [T 12 0x2864f47b89a89ea5629e5eca194149cb89372ae26a62d6360c302a195126a0f727aa197b53c4d5630559ee55cb8ada11e5d43045e9713345fa4ea9826a4aaea28666854d4f3dd6b 97 0x2002c080010001 103 0x1043419a51241,T 12 0x7496953cad8fb16e32c59ca38a48bd88b54cb3a9e8d8618c93dc5cc7d87b8f124ea9837d2726a4e4c316e9b8a593714b26e2cea7abe2dc61a0e0c78572dc619af41d33 99 0x4000000080080a0040001 89 0x10410d006905940001] (by decide +kernel)
private def s562 := R 7 [T 14 0x5749e874969262a88b093152c4acbd8a353c18a584c11d29f85d4b0a9e544a593f5945d4c18e916b0c11f2c1a9e2e2aa8b5aa216b36a624c58dd2a25842ccc7304574be8c732c74a960a511a14ab0b0629e554659be0c160ce95251d 115 0x900802401 113 0x492410d006101,T 11 0x658b71562925a5532be2be57843d6b0c554c7795f4c43443b8b318e2dc648a993e3bcaf99a1f63bd1d 111 0x480080a0001 97 0x10411d0069159401] (by decide +kernel)
private def s563 := R 7 [T 11 0xc537ca693924a4444f4a493920a534374af96d26a14d37c9298a34d672cc4d8c395f2fe2be5fc5b8a31be5b4b30d31924146294d2da47ab616e34c828c50f70d32da4456720a4f4a70cf96228c9e90526d4f 115 0x40000800902005 121 0x10550d0061,T 12 0x5584e9532aa32c869b633c6982ac9515a294154488930fa2949d3442ac698cf1965e82fcdf19e34cb505595a32c434558912d4e9 97 0x100000020020088400001 92 0x400080208a5a00c60b08401] (by decide +kernel)
private def s564 := R 7 [T 14 0x166156538af93623c18a4c8a732c61818a57cb79362249ea8616629d73061996bf865ace6f85ad433dc37c648b91862dc52cb396a6b82e48d0c52ac26caa94b2d4ef 112 0x1000000008004004030011 115 0x817d557701841,T 10 0xb3a8629a36457aae0bd2b6aba560d350d071f60a933254cd10af3ec364df4dc4dc839ee1572b65952b1ee54d3f 109 0x20228080401 97 0x410d0269148401] (by decide +kernel)
private def s565 := R 7 [T 14 0x53d793025349e94111220e5b4abaa220e535690cb05b56946cdf1a60d746cb78c31722ae789373dc37c9b9f615b29e55c9996d296838fb0c32da7b8df26e71aba1ee2a25b4e313d1125a4b695139585 104 0x20400405000001 109 0x1004010042510d4069049,T 11 0x18627c7791f0e51be3c47b8ef0f747c9ba8620e3bd4b04fa861ca5254726e1111d237c930df27c678b749c778a196316629e498cf43ceb 107 0x100000080080a00001 109 0x10410d0069059] (by decide +kernel)
private def s566 := R 7 [T 14 0x1052222f474a1e3bc7b8778d31eea3a8652c18e53c728d15ac0d327c618b75ac678ef5041a2b58cf1de8e8b5a220c315b316598bd1510b150cad94b27a494d157456c928cf27a62d7115b29e62d0d14117262c629caa3a3629658d5f 107 0x90080200021 113 0x10410d006105,T 11 0xbb854c5c99eab9670df2be3122be30cc3ae2525572c29b855ca395f3bd3306fa6e2c257cbf40c504c48c4971282594c1aae2a6505612d65350f 109 0x100000220020080101 107 0x4104b629a4121] (by decide +kernel)
private def s567 := R 7 [T 11 0x316a687d9632caa18cb5dc34e60d432b629274ade16937ca68cb51c5342347d8bf17d2864bb4e2a6584be8e929a2e5bd14d19e4f8a68b92ea3a5650af32d57 109 0x30220080401 112 0x8a823b0eda09,T 12 0x9bab65ccb397d2ae57455c55d6b54455cad8b4a862ae1b633d675442d25e54317d36aa8ad6a69711515942eaa19330bba866d83325cd7731e36d4326a20632d5130c2ae69d4333d41 117 0x2000000000000204200881 107 0x2008501004114b4018c121] (by decide +kernel)
private def s568 := R 7 [T 11 0x2e2575a91431ae59d6915d6249c85ec9c92b30c5746f9b65ac5a4c495d57d8b15f1524ac8fac61ca37c56cb0aa626e57d5d2e2c08314b1ad21d63dc8fa5639a7296715f5742fc688a954d4f 112 0x40004024050001 115 0x124114b401a41,T 13 0x11f1332ae879071432662aca594727a8d88f9432be4fc879ee15213a589ba21e17332c92a7e7d850c728a51623446ea3678850d1b27e3ec879de11f28657c9f90f3dcc9 107 0x20080080200001 112 0x2000025825b14d629] (by decide +kernel)
private def s569 := R 7 [T 11 0x63cb723cbf84797f2968384785b9535fd370c33dc1bd470932f630c41c939372dca19391373dc99abe15626e618b737c30caf 89 0x100000002002028010000001 107 0x41043401a4165,T 14 0x414a796706792b28e2fcb919a30c4db121361862fc529c6af82e4a3a4a25651d8914f5ad6d0a79a628c6189326e38ca9aa22d6444c49674d41c65049b1472e430c4c94a33543 90 0x81001004600200001 112 0x800008a3a00c209] (by decide +kernel)
private def s570 := R 7 [T 12 0x3a577316a693d296186a785a8b929653c9f8558db37d53171171256bb94f27aaf837c9b0cd9be30cab0e94ac13629c689be534749b652d47056cb79be2dc6b8e31b652d4d06688d186a69d250cf9 112 0xa4004030001 115 0x41157401855,T 9 0x6c82e4b716949cd30549725bc55996958658c126e72857ce535c4acc285b4bd9375dc5bcbe937624b2aba4ccdb 116 0x20400485001 111 0x40101043401a413] (by decide +kernel)
private def s571 := R 7 [T 12 0x344608d90558752125198d1b219e634c71891d23046cb7a2e8588ad18a344668c11b2c8851d1b18e4dc26c8316126e468970a318e26cab27c5bcab86896f59c55cb7a6a18e30c6c8c157565 109 0x10020220480005 112 0x80821b06da8b,T 14 0x3ac31c7b8eb0eb2dd6b0d118e6789c98636c0d11cab598312b30d432ba554ad9571990eb2aa5b8819675ad4f1612c69f8aa93f36d11 112 0x40000004004810001 115 0x120104924d157401a41] (by decide +kernel)
private def s572 := R 7 [T 17 0x8b1561ee35c9b0d736c57cb19511927585ccb793d17256cb38c516e638478971366b8688af36c778eb0b333c1ba344c719e559461b6554ba8a31314f42c44d8db27a638bd97713653cf713d3bc99 112 0x8004004030001 101 0x205d555dc0610c401,T 12 0xaa95b1a65c8ab064ab659cb9ade19a71a761c632c6faa619635c7196d46c19233ca91361926646198a19e699352a637d371551652aa574b92f21e42f6838ad3253f 109 0x20228084001 112 0x821a04d2a9] (by decide +kernel)
private def s573 := R 7 [T 11 0x1030c51b237cab0c18c94cc5a5034dc2f2628cf192be87795f5843ec3bd0331c788605352be1053445d8c11b25b8ef38c192749670d116e8286f8b72c4d3 115 0x18000c00802001 82 0x208629680318840008001,T 11 0xab8c89831912757d11f2ee1b236c5998f43d6103651f15143d7f31655d5310f22262cab0a8a0e55cf10bb1922dc5f8ef21e718c08f11c61e2bf97d1692a267cc194b62d5f 115 0x8000c00802001 112 0x400080218a5a00c621] (by decide +kernel)
private def s574 := R 7 [T 14 0x534468b396529a4dcc929c63829a2044c9364184d9921325348d2e426cc308d2c41032e46191a57831c9b1de2e47a8d1256558559660b31869595b1931664fcab97554cbf 109 0x4002042008000d 91 0x611c7409843004401,T 14 0x26232a3e4b5081424bb94f5a46147c9895949a85a8df29ea894d08f57419e2fc628ef14d31c3745a966ae9851f2c08558628461f21e87130a56d6b 112 0x8006004010811 115 0x1451d7505841] (by decide +kernel)
private def s575 := R 7 [T 16 0xe51ea42456cab8d717e32c998d31ca654848921964247111b20e2da34909172d88a19532ae2ae5c95d212c488d9572562ae7b8fb20e92832c6b8bb24a9888d97b27a41d8118565441d091075b4e9 128 0x10000000400401 94 0x410010452096c1348240041,T 10 0x2e6704c59651030db33ac08c396b62c71ac206f9d638d752fa3166bd6153c17a5bc7b95729ad196b1752c2614d9a9e61d67 112 0x200144004810001 115 0x1645157401841] (by decide +kernel)
private def s576 := R 7 [T 10 0x9e94b57c52c46aee27a59d5319b0f71752a2b396f54c2aca5aee1633165babea08212a9ace5d4af8cd47419e28d751ee52c434b08893a535 112 0x4004030081 115 0x1155557501841,T 13 0xef26a26e6fcd10be9b95a4b89672ca4d45cc9ab7e2a2595cd37c54c9b8ef28623654c9b99e2ca5ccb89be7d8b495326e46ca195f61c59525 117 0x8000000400300200881 107 0x8401004515b5058c121] (by decide +kernel)
private def s577 := R 7 [T 12 0x5a42d2958cb524aa8a4a861492342aa5e4ae9534eca698a2a631c9996e3962ba5959505d965624b09795345dc75b062ba9da8616e594b896d1825547596918ea8ace29219e4ecc50bb9715a4c694934c584ae94950d37 109 0x20320080005 112 0x80821b0eda8b,T 12 0x57ca55a46694d46cdf1ae0af1ae334df34c1b22acdf26e7d8658d33dc2da474b2af26042945e8ab16e325690b7504e3 104 0x8000020400405000001 109 0x1000010042510d4069049] (by decide +kernel)
private def s578 := R 7 [T 11 0x20e52c938fb21e4f88d8b910ea388d8af96d5f53b12716750ccf0a7a4e236584c58b094b575431a661814e59d0f2fe53d4313b34c53d270bf57d53 104 0x400501082001 99 0x9043409a51f401,T 10 0xdb0db19e5ec75ad630c2a4bea9e16b0a9265372721a65a8a716b192a79d204d8bf1a29b9b634ca79be0991d237d6d0ef15619226c6f8e330d8b16153d43 112 0x200004004810001 115 0x924d157601a41] (by decide +kernel)
private def s579 := R 7 [T 11 0xbf5742dc698db54ca8a5635c3ac61cc596b36c54c4d9ee1b65f8d756c0d15a55310351c9a82fc7b97f20a618b5545370ae93130c7588293f35c81a9e153206b485fb123642fcb98d736d55 112 0x204004810001 101 0x42108410d20610c401,T 17 0x1430e919a30c4c89f9362cea1ac62ba2ba548ae97d50d3109f8a95ec2de5acb196127251cb495d29a9584f5774fd4353c9d855cce9474acb395d2e24ecbeada26e30c4dd4f2da1674dc9fa769a8d3 103 0x800a02400021 107 0x1043409b5575] (by decide +kernel)
private def s580 := R 7 [T 12 0xbd8b395534c9a95107d17a34463cb89032a64d55b0d14ac2ed672aa518990e51793ac7192b2e60e31a2a893556ca78668d159cad 123 0x80408008023 101 0x108471d00610cc01,T 10 0x14f2962c23a4ab8c595f2eea595129e8883a51129e5442da32cb09574454b54c604788868f118b1e24cb12362cc8638d318929e5a9572a2648f91d236547 115 0xd80802001 113 0x10410d007111] (by decide +kernel)
private def s581 := R 7 [T 11 0xf52a45c8eb624cc843d81262748312af95b2ae83933424185664609d215f2f643ce90879d21e599422c0865cc5a4a704c898521ec48689574255d0434991332a5891b1322cc8839573a56d 128 0x400401 94 0x450010452096c1348240041,T 10 0x6b8c3584af8e329a5ac1729298918b5d4b796b51c2ee63cb5ac21ae59ce34fc4949e9610cd59d53 128 0x2000100400481 112 0x24825b1cd609] (by decide +kernel)
private def s582 := R 7 [T 12 0x49c29e504b88669715dc98a3e19a4c5371432ae3a450c74aee9396e13953c9894324ea3824e6395615712293850d370af49ccd057a4e2eccb0a3166638d32dd6b0ab13e53c53c6698e4dd53 114 0x1001014001 97 0x10410d446dd5dc01,T 12 0x18320a23d530aba6a156a78af89f2fea48ba8a7b06364b38cd50c9ea566f82dd5319e414bf05599e72850ce50b595753ca493d082951306a994128ea19be344c3 124 0x4804811 99 0x41043401c576141] (by decide +kernel)
private def s583 := R 7 [T 10 0x1730b754c56c4246d67c30acd86f2e625c334ab28c2e48495321a758c094126219acc8ab19218a8498e1532fa5283e4c72a65f4cd21a31569 111 0x8000010008008060003 115 0x200000008175557701843,T 13 0x4ac7194b19e2bc9fa924242ac4681f4ab2f4628f5161374a904acb08c32a4bd15a788585990558dd47ca392b27ea489dad218a849620a6a9654d1f28e4ac9d8b58ada829f9720e32a69f8838b933c578c314d47cc9 101 0x2022008400101 111 0x1047609a413] (by decide +kernel)
private def s584 := R 7 [T 11 0x2c46d8c099a18332d570c526a312c885b8cb1324d4b1189335430b296d5ac2343e8dd322594beaba2aa54caea661422e4648cd6045745ccb296d5aca797d544e9 112 0x204004c10001 115 0x1043401841,T 16 0x5d4c5819a52d5f41c296af91f27c578b70bb98b2faa19332762dc4d9be2fc6794d2ac1362fc3b9be41ca18cf0b316241cb731c2864ec49828c458dd2e62ac65a864cd6737c4eca5a0e71850c65ace51d53 100 0x4044030020001 94 0x2086c1348248001] (by decide +kernel)
private def s585 := R 7 [T 11 0x1812a2302e893e14a31446ae25f4424286af93f29c4cb1233a6243446b95d5f42ad715dc29cb1053abe33c9faca1322b4a18548c527cc3 100 0x4004090800001 101 0x2082412dc26904c01,T 11 0xc93826984e5c1384196bc9492c24e53518b18e5fcbe9615455b0c932e3024e4639614d426c9a9c25456b0699c71c2848c78db2ce31d8b52c3223849d09d11ebe8a493558563 115 0x8000810802005 121 0x400011550d4561] (by decide +kernel)
private def s586 := R 7 [T 10 0x4e416e59d892a26f82dd7b0e32ce555890d10c137d5153416e59d891675342fcb3a4a4e469ca69252726dabe1632b66f93951c1bea99472be52d43 122 0x210010045 107 0x14555750185121,T 13 0xa50a086634c999636cc2586994160c5fccb8a0ab658cb3aa61414cc698a09332ccb717f0c1afeb8874ab659c8f94f27c3a434492ace1b34cc68a6e2a6a791f2ac17a395810f2344c3 95 0x100080480200020001 103 0x41143405941151] (by decide +kernel)
private def s587 := R 7 [T 11 0x21e21e4cccb0cf17e4fc6b8eb15526e7b8be95343d570fb1692f617b62d3f2be55cf71c63ad25030ce315a4cc5f9521ee4c8d946c33c5f8549092ac57d1b11e1b23446e8c338d07 94 0x40000000100100400000001 100 0x4104825b04d209001,T 13 0x33d7d236ab9672e243421ab49652b65c54721e29a51cad9354dc3469c95b2ea53450ccbad20d116a7798932eb8aa61793bc5e4b8a1e4dd5f0d11f64dd49 117 0x300200881 107 0x842008401004515b4018c121] (by decide +kernel)
private def s588 := R 7 [T 12 0x6f86c97120a385990709513a4608cb1be1653a4ab86193337d8b0df664c70708c71566f8c11652ea5acc495f2a274afa1d255c6f9e20e137c2e252d9355d0d 115 0x1002c00802001 121 0x10010450d8063,T 12 0xf51a66faea3a4778f750c2f47c9634f414e3ac659be3dc424ef59c23c7b8b29312d26f8ef56c4f431c33c77af63ad750f72ceb48658628c331c5cc6998737c778f75f54f 112 0x208104004030001 115 0x8155557501841] (by decide +kernel)
private def s589 := R 7 [T 10 0x135161212a09492aa1354248e8e153430d530a995d1ae889412122aa182a5a3ab38a98ad8e11aeb7aee212474bb8e12ce282534d70e114b474e313d3bd5f 115 0x800806001 121 0x4454550d4461,T 13 0x3a44e4869414f43a4629412ca475750c918a2dc1729e8b11d236b3e2ce196294688c52c42d6468c53a43453d5a40b3274628c33a42ac599624f4c70f93341a2314b10ae85912e614cb96b156a792b3a4344638c5142668b88d14f4b5 111 0x10008048060003 103 0x41143401941051] (by decide +kernel)
private def s590 := R 7 [T 11 0x29a64b02644cc8b39a716d6c456ca5b3a64c53cb7a8616f30cd69775ac324c0a9abc8352a1967574bc9852da545890db14331456c5588139539 123 0x4880080a1 112 0x20080aa1a80d209,T 11 0xa5162688af99217f2bebd94b3ac1de325831465ed4f14b14b53c52c2ccc91be84a6a1a63446e8a59923ac554b29af53d4713d29636c74ac628e18a18a4f4a517b30d4f44451d31 115 0x10800816001 113 0x11550d406101] (by decide +kernel)
private def s591 := R 7 [T 10 0x10a2f2c48489792f66349950c2f2a19672b652d570c3a863125e4a5ae68d8ae9032f25ec21458909296b385199f31a55d5b5341c6ad8a9a8615b212a18d359d39 123 0x1000002408008021 111 0x100010904b719a413,T 9 0x32cadaa65aca68ba93d2ce36d5f16b2ee31c57cb59bea78ad847afa2ce50d532de17d2e4b78a7aa64e4cf0df0cb34c6d98ea38bf 122 0x10010045 107 0x15555750185121] (by decide +kernel)
private def s592 := R 7 [T 14 0x12b18e2ba504aa8d14eca9853c8734e0a319a52cc7166344cf1862dc59c66a76a18a494113b2869f85b8cf1865989d8b719e30cd118e83831c5999e2dc52caa93530ca98a9a76748cb 100 0x4844010002001 94 0xa08ec1b68248001,T 11 0xa31512aa53c7b9322fa5bc648b91c68885987a8b52e453d7d2a629e71a722a64fc5bc668d7322a795525638d4d21a29634c518cd29a0eea1828c9e94b53cd716638d1b 103 0x40800806000201 111 0x10435018411] (by decide +kernel)
private def s593 := R 7 [T 12 0x17752c7b8e914b1d22fc23c6394614628651d4b17e55a562cc26e5854b34c52cb09962ae554ba8bba963442b46885d9752ca32d612626154129e1d25fa361ca2f45c89a8bd304e3 103 0x900a02010001 97 0x410d0269149401,T 10 0x9b8b914114e6384d4b294d4242c6a68b1b06ae85d8c7192b58a596329c9d9d21a6316a185c89d2ae4dd6327631cdf 109 0x4020220480001 112 0x821b06da8b] (by decide +kernel)
private def s594 := R 7 [T 10 0x2d25ad4f0c914b3441464d94b3842febb98135c3246d8df2be758af8bdab65a4b2a9e9b8d48ad2fe524605552ce58c2f658d812d2a7ade0c8895345672b61a9604b499153d7d 115 0x9000800806001 121 0x10550d4461,T 10 0xa99822f629e958eb55c59c5589b1463acdf10917229260a962ce2dca599614b2a2619ad14b2925b4c1b12172284a8aa62a6649d228257d07 113 0x22402008001 109 0x10412d8269049] (by decide +kernel)
private def s595 := R 8 [T 14 0x9d89d9312c63453716f12e61c638bb2be55c57d3118f2d62ecafac630c19e30d6323a9b857c9b89f40c518af97655c61a762e258c57cb89414c42ec4955f1a25053b16f19e2ed1d52d07 109 0x20028080011 111 0x5447509f553,T 18 0x2dc4f8539560a716f2d6554b292b28658cb754c29cb9abe2bea39d2394778cb0df1822d2504c89511822f4870e918232c419265e421c539372ac28e14eaf9513a414e2acb494127aa992b37cb72e43ec3646896e32c32ca6a8e578608d916e3942dca192b37cc3 105 0x4000200240880001 107 0x4514b4059c561] (by decide +kernel)
private def s596 := R 7 [T 11 0x31d8f18f53cb1a9a4d4a09861a232c6384f9a63a5470cd1a253c699990c33a55f0c30619963055729a3a553 119 0x480080a01 107 0x41043401b6575,T 13 0x2721863946896150c6f8758c31c6a79510638d11ee2f4494cd1ca40c32e764b9b1266cb296159d430b09a63bcb99832b62c2a18c5a0658d3f2a20a19932e65ecba96b2b64f9c62ee27d0353d11 112 0x8000004004810001 115 0x4924d157401a41] (by decide +kernel)
private def s597 := R 7 [T 13 0x56c595432961752ce2fcd11b28e85ed030e936a3946c98b50cad8b495b2f65b4c19754ad4f05c9313ec6991d17b2d28194b58c2ea34d2b0b195132c69a963062cc72a869386f8d918e7584fca19f63acd7 85 0x20028080400000001 91 0x1040001043409a41241041,T 12 0xba87b8a995f2f6ba96314f34e38d4b0df2be38cdb4444242945e992734da9911813e462a9a1752e65dcb795f2c659581222a18b295d21a10a3155129a7485a93f32e5746f98118358c18a748d753d61 112 0xc4004030001 115 0x45157501841] (by decide +kernel)
private def s598 := R 7 [T 13 0x16122252cad95117a29a57c6f85d4bb96f56cb194b2bc2dea68df2954f14d2c258ca58a78b53a4d70b71623e42d4e91be7085f4da8ad16e64854c42aea52cc11c20c10a2bc97d16a384e91be8483e453cc91c2a687099137ceb 115 0x18800806001 121 0x410550d4461,T 9 0x1a62bc18a638a896d2bc31c5796eab85b8ad53453455cb59521e42bc6396b0af55ca6a92189534b930426621cc714b2bccb 109 0x20620080001 111 0x10104761dbf77] (by decide +kernel)
private def s599 := R 7 [T 11 0x5dc4f4b894d55c50c7497157c57c28d7753c50ca589e94b1d2af831d7723a66cb8aae1c660cb1a9e9584c9891693445a8bd11b36453caa9512865c8a79313a527063877262a793d0bd1724f54340c31d47 103 0x800a02014001 97 0x410d0269049401,T 12 0x8193710e3ec3dc518d346c958bf16717e5a42fca90d32e4bd0ab8a360c2945eaea59c5f9a217634c9f8f719629e8d9d211b28c5f8e92ce6c8e3 103 0x808a02010001 97 0x450d0269149401] (by decide +kernel)
private def s600 := R 7 [T 12 0x1531462ecd9153146638cd4ac19a28463a5661831c5faee18ea9828cc71bea39f62cc19a364b4aa61f626d470b3176afa662563ec2649a9474cccb 91 0x808802012000001 88 0x20821b0cda2b289041,T 11 0x13517d2c2a693127219a2741a255d2b2aa2faad9721392faad9552ad3b057c92aee55cb6a562aeb9837cb5aee61d5b1ee30e494a096b59d53 109 0x2002c080101 112 0x2823a04d289] (by decide +kernel)
private def s601 := R 7 [T 12 0x9314628e748d713ea48bb8748c514a3ac5baa61ba498a34ac35cbe8af8ab24e26c9315329235ca0a8e2945b9660ad2942ccb70b32e6668f114f2a65f4629d27782566acdd126a98b314630cc7 103 0x80c802100001 94 0x282086c3b482c8041,T 15 0x5347908196a53c99314449be2e4658f106291b29a32ceb107196778f13446b8224df13541c818d737441c6f9b223632ce3 95 0x80880200000001 88 0x2000821b04da1920d049] (by decide +kernel)
private def s602 := R 7 [T 10 0xbba224d47c94d21a061a22b595f0afa2232d1d0e9534c709eabe14f474a6ace6f8a595f29a4746693d3bc2ee52ca78bb99e9a8a694b474f7 112 0x6004030001 115 0x1155157501841,T 10 0x10d1d6b58c196326627a758db4dc1563aca70eb2cd670ab2663ac3846993518ab5a9e182314fb13518a26421a688c318e324629c22da444a793f57d5b 111 0x10008008060011 116 0x4020aa1a88c21] (by decide +kernel)
private def s603 := R 7 [T 13 0xbd95f2062caa993f1532deab94d4acaa8618df18320a2fcd31533ac81a9e19e3ac6f8db5cc34c51cb910362c5a4a69732caa986d8d35bd5b1051b640cd7 112 0x304004810001 101 0x100410d20610c001,T 14 0x1471ca4d45a9de5fca317626a57831c6788d1768894d2722dc6f8a49531be608638bd16e6287798f14d26a54ca598e29a5d89a90d2a67b98622229637d3516f2baa69632bd4f 115 0x800802401 107 0x14755b53584401] (by decide +kernel)
private def s604 := R 7 [T 13 0x3649c9712a219ea38a194d0b895e6fc67aae9b81b25c57d1e254d671891d21892e4d94dcc98b6977272544b8aae6f8d70e32b69f854caf8c897155cdf28e14737c2ce6f8cf5345c5574dceb 109 0x1220020080001 112 0x2825b9eda09,T 11 0x989091861ae292848aea623acb708f9ae30c3c5311ea4247193f34c166758b3ac64fc574e09691922949f9ea2fa575313141c6989090bb3d4ef 115 0x204800812001 121 0x12550d4061] (by decide +kernel)
private def s605 := R 7 [T 12 0x2ce4dc6b834453b3e16d13e8182ec6893ebd94153c2bd8f13537d070a799a3245e853ccd19637ce50549929a9ee4ac4945bc5f94e37c2963351d344574c295150527 85 0x20028080010000001 91 0x41040001043409a51241041,T 13 0x31c9d82a66053d2825349c99a2ae6186c8dd2de544a695315355c54454d574f461cbb9572a6ad8c59535553b05dd3b282ae95b27255cb29554c50f 109 0x20028090001 107 0x111047409b5531] (by decide +kernel)
private def s606 := R 7 [T 13 0x14b2e435c5c8eb1be3bd1b1892a21651925c89d50c8d94b5f42e4618d71bab7837c67a8652d6114b1ba718624a8afa5bd0f0b7972274719611ae3753f 128 0x2000100400409 112 0x24825b14d609,T 14 0xa68bb3242be2be9390f32450ccd196a98648a19ae34c658cf0b90b932c236584a68555a4cc9791726b85c96933c0b72344f9412e455992ae8b396119a2aa50c5999229e5fccb54cbd 117 0x200280841 99 0x9043409a51f421] (by decide +kernel)
private def s607 := R 7 [T 12 0x18e55ad618e39431c5f956af8c308f8b58a750c929722865594d09e8cd14ea198e6786394317e27a67aa60a18e52549e8cd1d25c8af8e919a4f4c70cf54d4713524a52d37 117 0x4000200201881 107 0x4114b4018c161,T 12 0xc319e4fc9a82dcab9612d24497a31c23653c9896351c9d8a79352ce5b48d89893f51c1369f9354ecab1432da4d48d99e18e4d4659866c82ae5ca762ac3325c98b51c1a668a3631ceb 107 0x800a0240001 109 0x410d026d45d] (by decide +kernel)
private def s608 := R 7 [T 12 0x13715d2ca5a45a4c38eb18ea88b5a922cea68ca97119e535574ac18a2926994151c9ba36167292a38698c54dd631571712ba6283046caba51cabada2aea88ab9514d53b 109 0x20220480005 112 0x280821b06da8b,T 8 0x28619e2bc2dc699a22fd371be0ad1a29b96717ea38b189a8d3136638569852ae344cf1432ae6f8a69572bcfb 109 0x20220088001 107 0x1455534059d561] (by decide +kernel)
private def s609 := R 7 [T 11 0x9b91f0a7a364dc8fb1e1a24ac930a91a231c5996e1532928d9431be3446595751c55c6585d4b3a6eb0a6a14354d3b 103 0x808802400081 94 0x202086c3b7eaca041,T 13 0x498b71521c4a31490e24a8b108719a0fb26a294cf15630ca98b752414e83828d5d29e9385296a4ccc938c28c4a8b11c67885193329a5d4d9 94 0x101100400000005 109 0x410d8269049] (by decide +kernel)
private def s610 := R 7 [T 11 0x32a29c658ad1a22faaea8608d28c3f957544344568a194eaf85c8ad19a30cd310915a11452852ae25f4c5 100 0x4004010800801 112 0x4104825b84d209,T 13 0x555372ae1e21ae31c8197a11a5c87896215354438c8b3255d15314729654ca48fa2de45ad620669c5d9371c62cc54c9b89d93727d9f13b2ee54d6f14b26e578ef29c3065cd572a64eca3a820de27c3f8af2a632cc3 109 0x20320084001 111 0x1043609a413] (by decide +kernel)
private def s611 := R 7 [T 14 0x95829c4d8b531c6f84dc53a560871fc6989b31c598bf27d5f0cd1d235ca58bf0639d260ca58bf57429660cc7a4e9598612a57409516a63abe535671462fcb70b32c60b531d5d14d29653d2b33c2dc658cf3443453b 100 0x4064010002001 94 0x2086c1b68248001,T 12 0x23615630c679472a229a1c48d8891324ab062be51c2e4ab16ab38a190730a55cb38cb16e12a2dc489322825c8895d4206838cb2362dcbf 94 0x101100402000401 96 0x821b04d30b3841] (by decide +kernel)
private def s612 := R 7 [T 10 0x1612ce58cab8f94d455cb194d0eb176b0a8215760c40c6343a4c72964258f53463d411872ae1d2c7a6a6185b8df1963a458443cf920aa686f8b393f32d410b08e925c878bf4d4db 112 0x24004010081 115 0x10410411d7401841,T 11 0xb58cf2be4d49f8afa8646c334628234a92f4688668af1566482bc8d1731c6a08d114627cb90b926e46cb11869d840d3f21e14623d3b14346d77 107 0x800a0210005 112 0x40000001825a04d2a9] (by decide +kernel)
private def s613 := R 7 [T 14 0xb3aca18e5dc5898b17a2e65e5650c71c65bc5e965316a1abe1de314574b3a865ad57075abe40d1f0ae9ca3ac718ef16f1c662c5eabea590f0aba862fa5ac72a9640d4714b1be40d3f 128 0x101400409 112 0x2000024825b14d609,T 13 0x8e91124a5589294f1765b9d61112ae222558b73ac8fabe15b2e675a8e1115cccf18658c21e27c2225589b96e758f75ac2e49b96f33ca3a861d23054b 107 0x90080220001 112 0x20821a00e20b] (by decide +kernel)
private def s614 := R 7 [T 14 0x5455720e2dc8d8df12b32c18637d1b10224432c8391b25651d692f262418646cad1965498a2a241c5b91b11b32cbd1e2161282a593728e4fcb90a88d329c4588d98637cc9 109 0x20220284001 107 0x43043401a4561,T 12 0x28e57cd11d227c2f2654ae9462eccf4ac598638be8a155c2ca2a6688cf50c74a4e6182629592718674861a86534d309328e2622bc9a8b747c24ca3a4e658534a19a234c2a64d4c33a533 120 0x40040501 107 0x41047411b4575] (by decide +kernel)
private def s615 := R 7 [T 13 0x14651c1410b6654cf16e6985b99693824e634d318e32d6b16b51c50d412ca9885ec9f867a961412dd5b34d4f14726253d3305255f26a2faa6a561992f67792b2ba2be324d49312daa493550c1a2a694f4ccc3 120 0x40040d01 107 0x41047401b4575,T 12 0x17b0a0a622caa796352c53d373021be7d855d633025b428230cb6a925ed4f46c1674c54343c2f46b90f4fc4c41a67da9e30d2b 103 0x4000000080080a000401 109 0x410010410d0069049] (by decide +kernel)
private def s616 := R 7 [T 13 0x87b322445491b5043ec5f4abab650d512aa2a62a420a9a04790f15a548af1224685bc9b1527d85895314e5582a647ab62ce7d94326e6997a2a667c5049e9222a254d7b18527e37ca9aae43ccd066957106a195f0b113a334569a62a4d1 92 0x20400501080020001 100 0x40000001825a04d2a9081,T 10 0x548fc8791922848114721e1726d8d73e49d026bca23a425b50fa5848d03e89d112234f903ead2624b09022845aca79092c25499a14f704c5 112 0x40004084010011 115 0x691c7401841] (by decide +kernel)
private def s617 := R 7 [T 11 0x1794d431470aa61aebb9831812d25e55f15f26a6f857cbca6a7481c235cbca22bb85e4bd8d74455f2a62be2f535584928574a996f2c29a86190923a35d7b0e91d660ce11531c6778b098357d4d 115 0x10000800806001 121 0x454550d4461,T 12 0x2c2644b3a6651c839433bc374b0a5615654ca3a062ee5ac4f9030afb3e2b4b3aa65345588192b585490488d22925c44a8b5224c7 91 0x808802004000801 88 0x821b04da19209041] (by decide +kernel)
private def s618 := R 7 [T 9 0x14a156518b58ab196668394ae8f550cb11ee2d62d47c8518c732c2aceb59c5cc07628c9b0c75cc7aa861963d56736c5a46385c9d62d53d 111 0x2000000010008008060003 115 0x8175557701843,T 14 0x37d6b0999490ef1572d27d90f206c196e30c5f4cf1975ad4d05b9511a23ac818df46c414b5a6e2e486a8e0594e91b27d9030b916e6fb12155624c0865ad2778aaaf61be40d5154c18651cef1ca2fc8182ace93ad5f 102 0x8000001021004400001 107 0x8001004114b4018c121] (by decide +kernel)
private def s619 := R 7 [T 13 0x9a90d1ca414778f71ae1053bc6f829ea0aa64d49f97b3dc6b9762ac5985990919e37c618619de958728bf25620a5d8668bf2ac4145f96619a414b39de35d33 91 0x810802000200001 101 0x18471d01610c111,T 14 0x34ccd2ce3a4a58db0b494157cb39552921d63a46d9771ea9b865a9e818444a08e524a58cab892b724388895724a5e8c09572c6b88668b7aeaa694b14d36cfb 107 0x100480080220001 112 0x208a1a00c209] (by decide +kernel)
private def s620 := R 7 [T 15 0xd316e704d11d23042dc558cf3345786395353c395310af4d40b32dc6789333454d1d2624d5370cd2624d5430a494a4c433ccd4fc2b650c31c6c9695acab13518e5b827c418b731c5594351d27 111 0x80080a4001 97 0x11411d0069159401,T 10 0x14e2ee18aab9861962fc5390f0a713ea1a4e196638698e913e2fa24c52881334ef0618cd49c778bf0b493927c618c931d4f0cb27253cf7 117 0x10000300202801 103 0x40001055047401e41651] (by decide +kernel)
private def s621 := R 7 [T 12 0x9b855d3315132a9b82dc53ace29a664b79514dcaba765c86095e26e5dc694bb9573124f53b2a22a658499ada6689d9332ae14d2e2628d11829ba3a19a36531 109 0x20028090005 107 0x101047409b5521,T 12 0x33219230cf120e6b8cb1a61862ec658d30f112634c5d8b935c30c5da6e7b855c619ae0c31462dd4f2de59455c9f2be7b8528bd16e2ac61a0e4cce3 104 0x2000000020400405000001 109 0x10042510d4069049] (by decide +kernel)
private def s622 := R 7 [T 10 0xa787c9051c2a388e8f91c2af87090954c53cab8cb1b657d6114f2b65842a4608c530c578ad94b18232d090a91b26b8e153416a6190909516a3e4d723a38535 115 0x4800802013 121 0x10570d4561,T 14 0x14f27a0fb59c3144da9e3bc2f660cb58c953c9893d664c707c969192a787daceb78304648c553cb3aa61c23ac64ab62ee2663ed312c618232462a9e9b84f4628954dcd7 115 0x1000800a06001 111 0x80415435118421] (by decide +kernel)
private def s623 := R 7 [T 11 0x13652d513021255a452d6d2f230aa887aabac482ac2a8b92ec6685f89f19a758a896d2866f86b9d2bb87584d95d2866f8e31d26181c4a5909624d89251823a4b1 100 0x40000000004004090000001 112 0x104004104825b84da09,T 15 0x4dc2d662cab16b17a4cc9a8b11b6639370ab28c4ca8617d2749b8c719e286559be15628657d370a88ef2b44c8bd31d4d05699e30c5f8a11923343345f93a0db2b62acb5a864cc50c998932746698e748cb 117 0x206200881 107 0x1411434059c121] (by decide +kernel)
private def s624 := R 7 [T 11 0x2762e48e8bf1432aa52c9d85acaf95e33d6323a26630ce90c319a72a6e18a4f4a88b08d117a2f25a4588bd0cf2a45f9ca3a55735c3146694d2a22ce394b894d2a29b84ac9ba6226e9d8cd57cdf 109 0x20128080001 112 0x821a04daa9,T 12 0xa3a0e4cc2547b8b49092c4668939312a24ccad0f746c334b757c41c4d9371f63dcaf8b710726e5195e0c7206839610c946cbf0a526a08d6fc5096719ab59770b117e334c5a8e30c324ad16128d1f 85 0x20220080100000201 96 0x821b04d38b3001] (by decide +kernel)
private def s625 := R 7 [T 11 0x7293e3a46788f8c117614f4aca193f23e6788e93e698b303355727227a4d50718218e74a560b697634d2b56c13a5d8af1a62c64c45da1e4dcada8618e55c7491f52cc3 119 0x100000080080a01 91 0x45043401b65750001,T 11 0x3bd4f2ae16154ca79be0b0a6e4d5531652ba5fc9a9612ae2d25856b53ce906d8b72aeae9870e95ac2d2b395737c33cb0a9ea694b 112 0x6044010801 115 0x11451d750d841] (by decide +kernel)
private def s626 := R 7 [T 14 0x2ba29e4dce514f54c35d67065a9e59d350cb31618a5349aa763042be66c4e85754c27651cb99361ec4f9722d662cc726e64853d6d13757c9a9560ad98b5dc639a753c53d4726e6184d861ab61ae9d8ab2dd03 111 0x4800a020001 109 0x551d067d559,T 16 0x182ab8df15328e57ce92860cd17a2e43345ac9b2da34c6f98e9f8334538e515e37c6386d17ab29751571be2dca3ae217a3a5492a29b9f627e51c29c5b8ad9655dc9f95f1531e2ab9473bd2b 109 0xa0020280001 107 0x41053511b4561] (by decide +kernel)
private def s627 := R 7 [T 11 0x2c657c9c95729a54c5742e6ae96541cb58ae9732d65bd4d2a6312645574dc8688390d0c8b125c472aae54d6d 109 0x1220024080001 112 0x825b14d209,T 11 0xd91a64342a49a94d1a6718a990d15738ccf06c8d3494594a0a7232ca693522255cd70a98e3136b685a9a64d4df 124 0xa04004013 112 0x28a3a82ca09] (by decide +kernel)
private def s628 := R 7 [T 11 0x1aebd96753cab8c796f29ea188e9312c653c58ca7a3623a58c9894f41d370504eb2c65bc5253141c6f9574cc2f67d87326e3dc98a56312594a0863a3a3dd3f 91 0x4000000080080a000400001 103 0x1040041043401a41241,T 11 0x69c5a9391c6af96729e2a6a38ab8af95353ca399e27216757ca39be9b8c38b72ce15f2d6534b799ea782d2544b3afa5bcdf51c19aaf9474dd03 122 0x18010045 107 0x14515750185121] (by decide +kernel)
private def s629 := R 7 [T 14 0x30cf70e90e92ce6fa560bf29c2c22146e8bb21d8726e3a430cf72ce2f65fc575c90bb2f64dd8731ce30ef1a22f4729d60df17728d7506396a5a46e87d11a314e916d2ca584cd0bd59d03 112 0x280004005810001 115 0x924d157401a41,T 13 0x9b91b1352da54c5c89bb0e5a811634b5233a6145e93d6545a8b49514745c96d0628f116a598889512f49ab02ae89593510f26ea9a9e16616e4f89a97e4dd33 100 0x8004004050020001 99 0x40000041043401a417511] (by decide +kernel)
private def s630 := R 7 [T 13 0x2861a22dc2e4c51a6b38ad97315b2ee55caea8614629c5d8ab98a2dc3447a8cd34d673dc9995f0b48a3266b395f40c7591b 111 0x2408008020001 112 0x84825b8cd209,T 11 0x52c57d350df296a386f8e90ae8d965c5858913f3bcafa9a192375414241a69286993f18ea6826d892da544698d118a6f9ea1922a23d56b14b3323645a4afa82928305053a531 109 0x1000020420080041 117 0x11550d45711] (by decide +kernel)
private def s631 := R 7 [T 9 0x5c4b49672ca1c230461afe1ee52c9eaae0df36cb398727ab58709d20c50f132d570bd1c22fa62a720b59a6b493d1631e2be8abaca748b697130505 115 0x40002c00802001 121 0x10450d8063,T 13 0x6f8b52d652d85187296b68a584d9412969e92523abf9a30972962be438af8df2dc55ab60d11bec091d4dc26c438af1d6a18758af59c11e5ac8716e68d8b 89 0x4002012008400800001 95 0x4114340184105005] (by decide +kernel)
private def s632 := R 7 [T 12 0xcf0bb8a8a4e4c4cf4acb195b0ab0a59562dd310cf15652c9399a698668c74cc2665d95b53c29e49cab18e65829ec194b3769b8438b30b310ecc97d32d3b 114 0x1001424001 107 0x104740df5575,T 10 0x1751411ee604bca4a27aab8a78a797e60cba8c746c60826c3041e992568950a8a9e524b526a748ab8568c14943245c91d3a54b 97 0x40000024020088010001 85 0x10410d0061048000001] (by decide +kernel)
private def s633 := R 7 [T 10 0x27d5f0d75ac585770ef16ea98c09710b1585350990b92a6888df4746249c9713e437c9ca821a71d25c8b5ade54d47 90 0x20100100c000400001 115 0x55157501841,T 15 0x618bd524575432ce4ac0c7166648639b23a45ea92296689431435745acca9c759c95a3a62c12b2de5a4c917a3a46886f8c33ad490ae87d2d28ea9a4e581 113 0x4000002012028001 109 0x21014011410d0069049] (by decide +kernel)
private def s634 := R 7 [T 12 0x14f5bcbe8be97520a23a5c4ad90d2fac1aae0f931c6b9831b23152512516624ad18c332c3145a94f1ba1c32ccd193f5ac9585446e8e516a638ab2fa4358337c3e42ea5bcc718a32d051b274853d6b2ea55d63 115 0x1000900802401 113 0x92410d006101,T 10 0x1865486d04897731c55aba27264454cccad258462c4c84d39a1f5654145a4a89f21be4cc26cd320615f266c59664fc314ab51c0b362cb1aa217d53cbb96358535 90 0x1801004006400001 78 0x86286903180000000001] (by decide +kernel)
private def s635 := R 7 [T 14 0x37d371672e252c5f8c70a59432aa306b389997b1c666cc7adea6a6e6d97f0a69b60db19a29d4d3bc2b64cd4d37d770c485b8bf5eca8943534c314d14d16e77aae14d5dd4f 122 0x10090045 107 0x4104104115350184121,T 12 0xaf935071aa657c2bea9a220adaf66186897336c75a8e1b5324294f94d5810b9a8e4443bcaf8df54cbd93562c4d5091532ba988f5 112 0x2004004010001 115 0x145557505841] (by decide +kernel)
private def s636 := R 7 [T 12 0x1392aec597d56cb996b0a39312cab99630bb9633142e46c8d74d4bd8b75ac5ac9e9869b82ce56cb698a1366486499a6f84dce922237cab8bd57456cb3a8217e2cc9b9865ad53 109 0x20024280101 112 0x22a21a00d20b,T 14 0x1aea39370295032ba5c54714f21ea9854ccd10a3a44fa761a231c6b89f21e53c9b11ab685d8c10cd182818b31ae1ae4ecd10cd1826396e103166668d718218263aa22661531bab3a762b6a389d8d71b2879374d44d53f 85 0x20028090004000001 103 0x1043409b51641] (by decide +kernel)
private def s637 := R 7 [T 10 0xa094d2ba59c5949c95528228236b3e28e60cb39d6189554ae8c7af2504b50f715d3169b95f1b63462ccaf8db51cb3ad226e59cd9 111 0x4408048022001 112 0x100008a1a00c209,T 12 0x60c26a50caf2369b8bf11b37c6b8a79430a9a9e474a19314dc13650c9c84d9432b4224a514f2862bca93945e8d10549921527289b9a22f5354ecf7 97 0x20028080010001 103 0x1143519a51241] (by decide +kernel)
private def s638 := R 7 [T 14 0x529be29e29e51832460a9e505750df2ca53c65ace1d62445c8a52fc53c659d29386f8d129e9b9330df1d22fcfb13740c1a22453b14f1ca37c294d149cf7 91 0x40000800a02000400001 97 0x410d0269449041,T 14 0x1a2a58638cf17a1531726f94314652c748bd334688d93ac1be518c34ac0e91ea414b52d23652b1d61d6a196314317a5c488ab652cd3 119 0x100090080221 107 0x41043401c4161] (by decide +kernel)
private def s639 := R 7 [T 11 0x63c7f2762dc35c9d8b72bc32c2c45b9ae334688d327c59c688b119a18e7babe07b2cea38b72765f84c98615726250c5295526417e2b55d2823345a992344cf 94 0x101900400800001 85 0x810000410d8269c59800801,T 15 0x2d54f46c30258d354dc2f653c9aa0e3ed430bd93541d3316f29a1bec783dc538d92ae2e66ba6a5b4a186baf6a78989391be9b93309a9511525ed4f26663a1e0bd8cd55c63a1e4dd2b 97 0x1000000020020280010001 91 0x1040041043401a41241001] (by decide +kernel)
private def s640 := R 7 [T 15 0x20c4b8c70fe51c870c72dc67859d511512c6a18a1b12534ab0ab08499954cc3ace2fcbb4ac4d4334c194d0bb2ac5344c8a394f29a5a58317663a56618618ab1a2998689a60bf344cb 100 0x40c4010000001 94 0x2086c3b68ac8001,T 11 0x13718b2aa6bd4f2e61562f429c4d94611e5897b09b2f663c558d11de66828c9b3dd430b98d119a7785197b16253837cabaa65ccbf3ac53458cc18eb2f6a78888f52724346f97b5cc21a479735ad03 97 0x40020024080008001 101 0x11455d006104101] (by decide +kernel)
private def s641 := R 7 [T 10 0x1612dc4f4cb22231e294649351652be5452513144431ccb52c62c196a5884aea3dd6126216e43d491751eea7aa616e494fb 113 0x802402008005 121 0x10410d0061,T 17 0x27e544b594d2be54c312644a895b15d4f4b694d2aa5c8ab0cb29a5cd6f16b1be9b89baa64cd3b0ae95b4ec9f9552ae5949ba6214d4ccd7 109 0x2002c080081 112 0x823a04faab] (by decide +kernel)
private def s642 := R 7 [T 13 0x264c48691b21712945a9923140cb2f4528408e536a4f4d2932c4844b3229631c6993d3245b4b29b2a38c097128e2e253d533e4132c48f91923654d 112 0x6404010009 116 0x218a1a40c61,T 8 0x8e8b909b2c4648418ab137286588b93941c63f8a928626cad06997e29ca189b3344dc2fcd30b932450c4d93538cb5 97 0x102002008c080001 101 0x451d006104c01] (by decide +kernel)
private def s643 := R 7 [T 9 0x1debb92b17b2d62d6c58778df5dd371532baaf9570b5b162babb96359c17e5d4b3ad27045d466b0217b3dc669675843145f9671726a433cd96454f 112 0x40004024010001 115 0x124114b409a41,T 10 0x344788c91b21a23646496ea68a88a4abe53c53ca48d35acb09820c153c53c5855f1a6a59514441a6a78ef27e658a48f71a627e4d4a785689d524c1192364e9 113 0x3022008005 112 0x218a1a00c601] (by decide +kernel)
private def s644 := R 7 [T 11 0x182b094928e9a93f04c927146638d713f16624e5dcaf98e698a49351de61a862c23045f94327e53451834d5d2d6a385ad4929a51cc34ac2eea194d30a2b6a496b26a1de2745589f51ceb 91 0x808812002000001 88 0x20821b04d20b209041,T 11 0xc750c998a594d09f14e1a25b8cf18ea1a3e10e60c50c658d12366794d51c5cc8882b4b719e37c99a8659cad8bf4fc46cf7 109 0x20220188001 107 0x411434018c561,T 3 0x27e37c4c537 109 0x120028080001 112 0xa23a84faa9] (by decide +kernel)
private def s645 := R 7 [T 12 0x1062ac9f88d17e0b315e2acb918631c6c8588b33342645c9a22fd4d05854d4cc9585c432581534ba961262a98b0909262325571532ae9f8a99572c2a18a69435451d 109 0x2042008000d 91 0x12691c7409843001401,T 13 0x698424c59663ac53cb59a63d46da6e5bc16a2f4d31b6638a696508d16a34c5fb122ca1cac4aa25c85a8a318e5ec37c77b1653c5ad772ad47 112 0x6404010801 115 0x145157505841,T 8 0xf11ae2ea939463a45f8788b9156958fb 101 0x2022008040005 94 0x20208ec3b682c8041] (by decide +kernel)
private def s646 := R 7 [T 10 0x27e4f452cbb93d15318a13252cb3346a393146c14f17e55a8e4d4df11d0598eb5a434c75aba545471612129a9d218957456d710b954428c6997359525 112 0x6804010801 107 0x44104350185141,T 16 0x588d93945ea862ec4d8cb02c4ad9a672a1e37c599371372ae2548392714328e55c9393739449c9b97a2cceb23e1a637c28c364d33945e8534a0a3e59a3613724e2e4e51a22f4fb 91 0x4000000080080a000010001 97 0x400010410d0069059041,T 10 0x27c5795f19e3250350c2ae34cfb4fc8791b 109 0x20028084001 107 0x8000004304b409a5521] (by decide +kernel)
private def s647 := R 7 [T 14 0x1a62d57329c1672aa3a4b4ad65ecab9a75ccc1a9e0e9574bd8cd09923a5f56750c20c53cbd95f1772e620cbda8e60d4315730c69a5614b16223c6693d28ea18a726a2dd03 99 0x800a020040011 109 0x411d027d459,T 9 0x52457d432a67b856c718bf30aaf91137c17e758d313a17e6f8db51c1b634c67a8e1d66f82acaf17634c2944e8d320a60851d4b157414b53bd2b 97 0x2000000020020088000001 92 0x80a08ada82c60908401] (by decide +kernel)
private def s648 := R 7 [T 10 0x524998588b74f5892a218954ca496b26653d5f1752d6a08818d32ea5acad93351cdf 122 0x10012045 101 0x42118450d006104841,T 9 0x62ca19552721beb38ae8b48eb50c52d6718f5ecf71892ce5a4544b29d6958c39632967d8b28d4afa2e2694b297b4dc5ed672aa56d03 128 0x4800400401 112 0x80080186825b8cd209,T 8 0x9a9432cea992b43c638c497b0e9544a186da9a4d537 117 0x100000000000200201881 107 0x802008501004115b4018c121] (by decide +kernel)
private def s649 := R 7 [T 15 0x5bcb19472ee60cab0e516631c5796e27d3105ad6329e5b8bb8b32aca397249c53c2c2a7a4ea99a613d28e9393114e6789887297249ccb 116 0x400485001 107 0x41043401b7575,T 12 0xe50b489f67c55c9b8b72bcc785949a95d2f2a18a995b26eab9815bcdb06691e28655ca697254c9b9d629a69854cad9b634d39 123 0x40c0080a1 112 0x80821a80d20b,T 8 0x132584a698a304df04fcb38bf524d73d4334eb 88 0x4044030000000009 94 0x2086c1348248641] (by decide +kernel)
private def s650 := R 7 [T 13 0xae96730a16a544a0906c188f99b25659c6588f9672ac4185597ea984d8ab27aa184d8cb0ab2fcb89414cc2d64d98b2cc16a9e8e9171334c3 99 0x10008048020003001 104 0x208a1a42ca0c29,T 11 0x544b69710a8b025b4b394f46c40c99850cc9166bf98f17e08f50c156a18b72da8d93314326a2fcb6a56a798e16e1d22fd2b206af957 117 0x10000200280801 103 0x1143509f51741,T 7 0x888e911116a3a472b121ca524ae9532dc4756d 115 0x6800802401 119 0x4154351585] (by decide +kernel)
private def s651 := R 7 [T 17 0x16727e2dc9b8950a93042a8e517a3c4648b09792d26292504caf21c69c9691925685f98629243cb49de15f19e5d4b38c9254d9 82 0x3000180100400200000001 112 0x8218a5a04c621,T 13 0x889772d634ca494b2ca55c1a62cc61b7e31e33cbb31655d7b0aea9a2aea496b62453cab9333bc6cc8896b31e1a64ccb72ceaf8bd96315f55c33caf9c552535 115 0x2000000c08802003 112 0x40000000218a1a00c703,T 9 0x16f29655c7182f4e699d604b8a6e494b3963 112 0x200040004024011001 103 0x5124114b401841001] (by decide +kernel)
private def s652 := R 7 [T 8 0x3d4a5ad6b797f14126a33d7719f0e621cc586f8cf5dd530d1b1654cbb86f9f22c29a87a9775055f 112 0x4004030801 115 0x11155557501851,T 10 0x1967b8a753caf85c95314e30c65a1e1a632c7d8a491b26ea789ba1e5b8a395718643c9b9332363ecaf065a4e17254cb3911196878fb0a708516e2b4fb46ccf 94 0x8000000100101400800001 89 0x10410d006905940401,T 6 0x14329e17240c2e4b332434cb115b2c653cab 116 0x20000400581003 103 0x10000001043409f51641] (by decide +kernel)
private def s653 := R 7 [T 10 0x29eb994b28e1475cc6993e50c57ca386f8bf28e598a7b0634c59cc1a865588394f0e9147574bda86618b7 99 0x900a020040001 103 0x40001447409f51641,T 11 0x20e50c548b30cb15f2a24d44d9be30419a26cdf176a19560c52be7b831436ad26fa362d646c2ce6fa86a98a18c11351366f835d1b3dcc7 100 0x4044030000401 94 0x2086c1348ac8001,T 9 0x1be2f26147b8df47cb987b8df32c25c57ccb95329650c9e91a34cef 128 0x100402401 107 0x400004b04b629ac521] (by decide +kernel)
private def s654 := R 7 [T 11 0xcd1432965c93316709f34e40d492725449994337c6389295d1a230cd38a71c64cd37 109 0x4000002012008a001 107 0x4004104115350184121,T 11 0x2b65acb2ace2ce5753328616639468a7a6f82d2c0a722daa191f29623ebb9ee55c2c2574c71ca2d24f47b9a22a54f 112 0x200004024010001 115 0x924114b601a41,T 9 0x12b2763eccb153166284aa8c946c5b84eca39961a45b91b3742564ec9f95a2a651c9d9962dcd3 94 0x101100424000001 96 0x821b04d20b3001] (by decide +kernel)
private def s655 := R 7 [T 11 0x53451ca49d237c3a46fa560d91be31cbb50c0b91d230cdf17656d5315631ccb03a4508b5604b8aa657d33 119 0x81880221 107 0x1411434059c525,T 9 0x20611e538548f930c5f4b29051f26f8558d72d44154f0eb1f237c86ad620635c6d85916361595 112 0x108004084010011 115 0x80691c7401841,T 9 0x5489513a294d10a51527285488d3142e45497a206474cf 97 0x20028080400001 95 0x40800004081043409b4324001] (by decide +kernel)
private def s656 := R 7 [T 9 0x29a5f4c485c9ee28c2e45b89d16a4cc51ace13716e5a85a8a3274999d21891a25a8a513a2e53d 107 0x4080080600031 115 0x1043501841,T 12 0x1274ac598ae8b92ce4ac4989b31c49d5315d5f431cb71891964ec838fb1d69a93f 103 0x808802002401 94 0x2086c1348248041,T 10 0x24e32c678e30a39271724e8bd10724e554bc94a4dcd10bd1a22b4bc93939414d34c6f8cf156244990914e4c5 95 0x800a0201000005 109 0x1020410d02690c9,T 6 0xb297d15d2d634d8912b2ce5ad5116b1a657571 112 0x8020004024011001 115 0x4924114b401841] (by decide +kernel)
private def s657 := R 7 [T 11 0x14954c5c8b5a6e3c57313f2924dcf50c71723c49b2c238c192ae8a71f62c52b 109 0x20220084001 86 0x208ec334826008021,T 9 0x638bd1e22d4628364af96518eab96e18e29e58d5f14f54cb2a7218a4d4b2a0e2a6594cb 115 0xc0080a005 112 0x48218a5b00c601,T 8 0x1652dab98654b68c95cd570b6aae9589c94d19269cb68c189314630d7756c234788d115632543 109 0x220420080105 107 0x400005504b73db4121] (by decide +kernel)
private def s658 := R 7 [T 12 0x4e8ab26e0d136d5d0625852ba55937394624b796b2c651cae95732250c4dcb7a9e5b535 111 0x4080090a0001 112 0x20080821a00d209,T 11 0x6c96d5c4a79512c218a5baae2fa394558b5ac231ccb1091b221236459ab64acb19be2c212a2cc52ca38d912a619a731ce9 115 0x8900802401 113 0x90410d006101,T 10 0xab8a68578bf33e4d5574cca18a68548639725e8dd0bd304152b089b3144d4d127a4e537 107 0x800a0240005 112 0x80823a04daa9,T 9 0x30c589ad29a59c6797219e548f9 112 0x10000000002044004810001 115 0x1245157401841] (by decide +kernel)
private def s659 := R 7 [T 10 0x3ac34c659ee2ba534e320e2d26ea5620e4cd3f0698c33dc838d72a429e4fc8396f1ee4cd7910727e3dcab93362535 91 0x40808802002000001 88 0x821b04d209209041,T 8 0x2a26484c8c9152c483dcba94f182648c4932bc857cb11ee36d49 115 0x8000c008020a1 113 0x10452d006101,T 12 0x2b45f96230628e54c584a6949156a79622f25194b17e6285d4588bf2964c8b92f454c658e323e2fcc9 117 0x2200201801 107 0x4114b629a4125] (by decide +kernel)
private def s660 := R 7 [T 9 0x2a615e53c51a9a29a5b8688c51ba9c8688d90b31a24343653529a474c537c31525 115 0x800802405 121 0x51d54d4d61,T 12 0x9c94632c7d8c317a14f24e2944f95a2f4838b710730c30ccb334196a98cf16e57c47c9390730cd1 123 0x80080a1 105 0x10410d006997d5,T 10 0x1031ca344d698562c29a57d5b286b78ba9855846b4ca88d132cc8dd 122 0x4410210041 100 0x26825b0cd209001,T 8 0x53459cd9aa651c57ca88af8cf322544a3a862be50c5b95130d1b 124 0x80006004011 105 0x15452d41775585] (by decide +kernel)
private def s661 := R 7 [T 8 0x928548b70d154462d5f5342dc678648b117263a864e4db 122 0x102100c5 107 0x4114350184531,T 8 0x2824444fd630cb1de998504aa8b0a9a9995721a6b89893d21a4ccc3 109 0x20024080041 113 0x10010550d016111,T 9 0x16e13d146a185a94d146959552b6a393f055afa16ec58a6ade46d67 89 0x102002018000c00001 107 0x1104350184101,T 7 0x13d1411ea4fc60aea27a3dca5a4a1752cea795128252d11 85 0x40000024020088010000001 112 0x20821a00c209] (by decide +kernel)
private def s662 := R 7 [T 7 0x57cb698e26c2a65993b49c24e2354941c31c5c8c11b24cd35 113 0x2022008009 88 0x821b04da89289049,T 9 0x6989b16e57a8e5041b661c61a8e504bf0a894351c2dd6737c36cef 117 0x100000000000201200881 107 0x802008501004515b4058c121,T 13 0xad94915f1a2b6aae1a733257d7325634471a862f257ce91492b6a69de1de75903 109 0x320020880001 112 0x825b04d209,T 9 0x49c8d8a391b0bf49ca59a20bf3445d9be34c7b88194724e52cc7 85 0x1000020028080500000001 91 0x1000001043409a41241041,T 3 0xe90b95043a535 124 0x4804013 85 0x410410d0061058001041] (by decide +kernel)
private def s663 := R 7 [T 12 0x23e197584b29692be5cc0e26b8df614bd9ca1972ee5ed1f10638cc589e8c319e6ba0619a62cf914b27a5a50d 112 0x200081004024010001 115 0x41041143401841,T 7 0x57ca78ef0b395d54c9b9d62a62ea5bd5f28e59d430b92de4dccf 122 0x2000010012045 101 0x10450d006104841,T 10 0x2be6d8eb4dc16752459d392ea4cd5f167534a88b695153cdf 122 0x800000010090045 107 0x4104115350184121,T 7 0xb6a6616b266b18aa95b2fa4cd314dc5b553 109 0x2002c080011 112 0x823a04faa9,T 9 0xb390526e31c9e88296727a7794b57c3bd53 113 0x40012002008801 107 0x4114b4018c121] (by decide +kernel)

private theorem cube_0 : ClosedState (0x40040100080000000000000000000000000000, 0x40000000000000000000000000000020821a00c2000000000000000000000000000000) := (@br2 147 _ _ (@br2 113 _ _ (@br2 160 _ _ s641.down.1 (@br2 136 _ _ s291.down.1 (@br2 142 _ _ s371.down.2.1 s116.down.1))) (@br2 125 _ _ (@br2 160 _ _ s559.down.2.1 (@br2 154 _ _ s658.down.2.1 (@br2 163 _ _ s634.down.1 s562.down.1))) (@br2 117 _ _ (@br2 169 _ _ s497.down.1 (@br2 136 _ _ s455.down.2.1 s313.down.1)) (@br2 149 _ _ (@br2 146 _ _ s580.down.2.1 (@br2 101 _ _ s411.down.1 (@br2 171 _ _ s302.down.1 (@br2 116 _ _ (@br2 163 _ _ s339.down.2.1 s285.down.1) (@br2 111 _ _ s454.down.1 (@br2 136 _ _ (@br2 105 _ _ s194.down.2.1 s166.down.1) s348.down.2.1)))))) (@br2 101 _ _ (@br2 169 _ _ (@br2 130 _ _ s313.down.2.1 s29.down.1) s337.down.1) (@br2 105 _ _ (@br2 165 _ _ s473.down.2.1 (@br2 169 _ _ s494.down.1 s479.down.1)) s408.down.1)))))) (@br2 149 _ _ (@br2 122 _ _ (@br2 142 _ _ s495.down.2.1 (@br2 166 _ _ (@br2 113 _ _ s201.down.2.1 (@br2 120 _ _ s659.down.2.1 s157.down.1)) s145.down.1)) (@br2 152 _ _ (@br2 136 _ _ (@br2 113 _ _ s226.down.2.1 (@br2 190 _ _ s317.down.2.1 s103.down.1)) (@br2 169 _ _ s631.down.1 (@br2 163 _ _ s588.down.1 s453.down.1))) (@br2 112 _ _ (@br2 134 _ _ s170.down.2.1 (@br2 116 _ _ (@br2 78 _ _ s274.down.1 (@br2 90 _ _ s634.down.2.1 s536.down.1)) (@br2 146 _ _ s642.down.1 (@br2 101 _ _ s560.down.1 (@br2 111 _ _ s216.down.1 (@br2 156 _ _ s393.down.1 (@br2 136 _ _ (@br2 98 _ _ s176.down.2.1 s21.down.1) s478.down.2.1))))))) (@br2 142 _ _ (@br2 113 _ _ s643.down.2.1 (@br2 120 _ _ s528.down.1 (@br2 190 _ _ s238.down.1 (@br2 176 _ _ (@br2 116 _ _ s651.down.2.1 s78.down.1) (@br2 99 _ _ (@br2 171 _ _ s257.down.2.1 s24.down.1) (@br2 155 _ _ (@br2 96 _ _ s364.down.2.1 (@br2 111 _ _ s310.down.2.1 s239.down.1)) s139.down.1)))))) (@br2 117 _ _ (@br2 136 _ _ s22.down.1 (@br2 166 _ _ (@br2 120 _ _ s231.down.2.1 (@br2 108 _ _ s219.down.2.1 (@br2 100 _ _ s424.down.2.1 s293.down.1))) (@br2 163 _ _ s328.down.1 (@br2 130 _ _ s657.down.2.1 s40.down.1)))) (@br2 167 _ _ (@br2 82 _ _ (@br2 163 _ _ s127.down.2.1 (@br2 130 _ _ s352.down.2.1 (@br2 166 _ _ s651.down.1 s530.down.1))) (@br2 97 _ _ (@br2 165 _ _ s108.down.2.1 (@br2 95 _ _ s238.down.2.1 (@br2 130 _ _ s459.down.2.1 s194.down.1))) (@br2 163 _ _ s158.down.2.1 (@br2 166 _ _ s573.down.1 s209.down.1)))) (@br2 182 _ _ s289.down.1 (@br2 166 _ _ s573.down.2.1 s418.down.1)))))))) (@br2 135 _ _ (@br2 169 _ _ (@br2 117 _ _ s563.down.1 s38.down.1) (@br2 117 _ _ s283.down.1 (@br2 113 _ _ s343.down.1 (@br2 129 _ _ s137.down.1 (@br2 109 _ _ s661.down.2.1 (@br2 153 _ _ s318.down.1 s359.down.2.1)))))) (@br2 131 _ _ (@br2 153 _ _ (@br2 154 _ _ s79.down.1 (@br2 160 _ _ s604.down.2.1 s173.down.1)) (@br2 113 _ _ (@br2 165 _ _ (@br2 152 _ _ s224.down.2.1 s0.down.1) s294.down.1) (@br2 129 _ _ (@br2 155 _ _ s590.down.2.1 (@br2 163 _ _ s506.down.1 s15.down.1)) (@br2 165 _ _ (@br2 101 _ _ s512.down.2.1 (@br2 117 _ _ s299.down.1 (@br2 105 _ _ (@br2 122 _ _ s181.down.2.1 (@br2 152 _ _ s256.down.2.1 s135.down.1)) s428.down.2.1))) (@br2 117 _ _ s383.down.1 (@br2 173 _ _ s398.down.1 s475.down.2.1)))))) (@br2 129 _ _ (@br2 163 _ _ (@br2 166 _ _ s594.down.1 (@br2 116 _ _ s473.down.1 (@br2 111 _ _ s602.down.2.1 (@br2 136 _ _ s622.down.2.1 s349.down.1)))) (@br2 155 _ _ (@br2 154 _ _ s598.down.1 (@br2 166 _ _ (@br2 167 _ _ s538.down.1 (@br2 117 _ _ s407.down.2.1 s99.down.1)) s42.down.1)) (@br2 159 _ _ s101.down.1 (@br2 167 _ _ s617.down.1 s589.down.1)))) (@br2 153 _ _ (@br2 119 _ _ (@br2 146 _ _ s222.down.2.1 (@br2 116 _ _ s622.down.1 (@br2 166 _ _ (@br2 165 _ _ s184.down.2.1 s81.down.1) s160.down.1))) (@br2 125 _ _ (@br2 152 _ _ s650.down.2.2.1 (@br2 107 _ _ s250.down.2.1 (@br2 117 _ _ s356.down.2.1 s198.down.1))) (@br2 146 _ _ s132.down.2.1 (@br2 116 _ _ s488.down.2.1 (@br2 166 _ _ s507.down.1 s215.down.1))))) (@br2 143 _ _ (@br2 117 _ _ (@br2 175 _ _ s267.down.2.1 (@br2 166 _ _ s585.down.2.1 s84.down.1)) (@br2 125 _ _ s122.down.1 (@br2 109 _ _ (@br2 169 _ _ s630.down.2.1 s523.down.1) (@br2 105 _ _ (@br2 165 _ _ s492.down.2.1 s186.down.1) (@br2 165 _ _ s159.down.1 s522.down.2.1))))) (@br2 125 _ _ (@br2 159 _ _ s253.down.1 (@br2 152 _ _ s239.down.2.1 (@br2 132 _ _ s541.down.2.1 (@br2 117 _ _ s660.down.1 (@br2 107 _ _ s277.down.2.1 (@br2 142 _ _ s543.down.1 s603.down.2.1)))))) (@br2 117 _ _ s513.down.2.1 s502.down.1)))))))))
private theorem cube_1 : ClosedState (0x40040100000000000000000000000000000000, 0x40000000000000000000000000000000821a00c2080000000000000000000000000000) := (@br2 112 _ _ (@br2 157 _ _ (@br2 135 _ _ (@br2 134 _ _ s584.down.1 (@br2 116 _ _ (@br2 109 _ _ s476.down.2.1 s32.down.1) (@br2 101 _ _ s278.down.1 (@br2 161 _ _ s118.down.1 (@br2 156 _ _ s603.down.1 (@br2 166 _ _ s355.down.1 (@br2 171 _ _ s465.down.2.1 (@br2 111 _ _ s451.down.1 s579.down.1)))))))) (@br2 129 _ _ (@br2 111 _ _ (@br2 107 _ _ s656.down.1 (@br2 155 _ _ s221.down.1 (@br2 89 _ _ s661.down.2.2.1 (@br2 83 _ _ s351.down.2.1 s177.down.1)))) (@br2 103 _ _ s592.down.2.1 (@br2 159 _ _ s321.down.2.1 (@br2 107 _ _ (@br2 175 _ _ s243.down.2.1 s111.down.1) (@br2 155 _ _ s338.down.1 s49.down.1))))) (@br2 153 _ _ s447.down.2.1 (@br2 141 _ _ (@br2 111 _ _ (@br2 109 _ _ s431.down.2.1 (@br2 114 _ _ s367.down.2.1 s372.down.1)) (@br2 107 _ _ (@br2 109 _ _ s285.down.2.1 (@br2 134 _ _ s136.down.2.1 s36.down.1)) (@br2 123 _ _ (@br2 109 _ _ s288.down.2.1 s247.down.1) s60.down.1))) (@br2 147 _ _ (@br2 113 _ _ s413.down.1 (@br2 123 _ _ s441.down.1 s150.down.1)) (@br2 123 _ _ (@br2 113 _ _ (@br2 116 _ _ s202.down.2.1 (@br2 136 _ _ s349.down.2.1 s340.down.1)) (@br2 97 _ _ s51.down.1 (@br2 117 _ _ s354.down.1 (@br2 109 _ _ (@br2 107 _ _ s182.down.2.1 (@br2 155 _ _ s409.down.2.1 (@br2 161 _ _ s541.down.1 s520.down.1))) (@br2 105 _ _ (@br2 161 _ _ s360.down.2.1 (@br2 156 _ _ s209.down.2.1 (@br2 146 _ _ s382.down.2.1 s379.down.1))) (@br2 93 _ _ (@br2 155 _ _ s331.down.2.1 s140.down.1) s524.down.1)))))) s305.down.1)))))) (@br2 147 _ _ (@br2 113 _ _ (@br2 154 _ _ s273.down.2.1 (@br2 160 _ _ s497.down.2.1 s148.down.1)) (@br2 107 _ _ s566.down.1 (@br2 119 _ _ (@br2 141 _ _ s542.down.2.1 (@br2 101 _ _ s195.down.1 (@br2 97 _ _ s56.down.1 (@br2 89 _ _ s204.down.2.1 s95.down.1)))) (@br2 135 _ _ (@br2 101 _ _ s213.down.2.1 (@br2 149 _ _ s406.down.2.1 s73.down.1)) (@br2 123 _ _ (@br2 161 _ _ s356.down.1 (@br2 149 _ _ s646.down.1 s1.down.1)) (@br2 117 _ _ (@br2 154 _ _ s510.down.1 (@br2 160 _ _ s255.down.1 (@br2 142 _ _ s507.down.2.1 (@br2 136 _ _ s287.down.1 (@br2 163 _ _ (@br2 116 _ _ s479.down.2.1 s219.down.1) s467.down.1))))) s27.down.1)))))) (@br2 141 _ _ (@br2 163 _ _ (@br2 107 _ _ (@br2 109 _ _ s294.down.2.1 (@br2 179 _ _ s540.down.2.1 (@br2 134 _ _ s225.down.2.1 (@br2 184 _ _ s401.down.2.1 (@br2 114 _ _ s418.down.2.1 s193.down.1))))) (@br2 109 _ _ (@br2 95 _ _ s535.down.1 (@br2 143 _ _ s395.down.2.1 (@br2 101 _ _ s292.down.2.1 s220.down.1))) (@br2 123 _ _ (@br2 97 _ _ s436.down.2.1 (@br2 95 _ _ s410.down.2.1 (@br2 89 _ _ s631.down.2.1 s264.down.1))) (@br2 129 _ _ (@br2 103 _ _ s291.down.2.1 (@br2 111 _ _ s589.down.2.1 s50.down.1)) (@br2 111 _ _ (@br2 114 _ _ s539.down.2.1 (@br2 104 _ _ s376.down.2.1 (@br2 134 _ _ s384.down.2.1 (@br2 99 _ _ s650.down.1 s348.down.1)))) (@br2 103 _ _ s323.down.2.1 (@br2 95 _ _ s586.down.2.1 s450.down.1))))))) (@br2 160 _ _ (@br2 167 _ _ (@br2 169 _ _ s461.down.1 (@br2 181 _ _ s663.down.1 s234.down.1)) (@br2 175 _ _ s37.down.1 (@br2 143 _ _ s335.down.1 (@br2 171 _ _ s286.down.1 s345.down.1)))) (@br2 142 _ _ (@br2 167 _ _ (@br2 181 _ _ s234.down.2.1 s197.down.1) (@br2 165 _ _ s275.down.2.1 (@br2 169 _ _ s548.down.2.1 s98.down.1))) (@br2 124 _ _ (@br2 169 _ _ s43.down.1 (@br2 166 _ _ (@br2 167 _ _ s258.down.2.1 (@br2 103 _ _ s118.down.2.1 (@br2 181 _ _ s651.down.2.2.1 s204.down.1))) (@br2 175 _ _ (@br2 165 _ _ s656.down.2.2.2.1 (@br2 168 _ _ s246.down.2.1 s105.down.1)) s180.down.2.1))) (@br2 166 _ _ (@br2 130 _ _ s568.down.1 s643.down.1) (@br2 169 _ _ (@br2 136 _ _ s176.down.1 s654.down.2.1) (@br2 175 _ _ s546.down.1 (@br2 181 _ _ s462.down.2.1 s357.down.1)))))))) (@br2 143 _ _ (@br2 146 _ _ (@br2 160 _ _ s420.down.1 s143.down.1) (@br2 156 _ _ (@br2 160 _ _ s281.down.1 (@br2 163 _ _ s276.down.1 s144.down.1)) (@br2 116 _ _ (@br2 154 _ _ s408.down.2.1 (@br2 166 _ _ s616.down.2.1 (@br2 163 _ _ (@br2 168 _ _ s655.down.2.1 s196.down.1) s397.down.1))) (@br2 101 _ _ (@br2 169 _ _ (@br2 109 _ _ s537.down.2.1 s336.down.1) (@br2 163 _ _ s388.down.1 (@br2 154 _ _ s282.down.2.1 s179.down.1))) (@br2 91 _ _ (@br2 129 _ _ s370.down.1 (@br2 105 _ _ s430.down.2.1 (@br2 109 _ _ s121.down.1 s619.down.1))) (@br2 111 _ _ (@br2 163 _ _ (@br2 130 _ _ s59.down.2.1 (@br2 105 _ _ s167.down.2.1 (@br2 109 _ _ s574.down.1 s466.down.1))) (@br2 103 _ _ s470.down.2.1 (@br2 109 _ _ (@br2 154 _ _ s386.down.2.1 (@br2 130 _ _ s307.down.2.1 (@br2 160 _ _ s492.down.1 s645.down.1))) s131.down.1))) s254.down.1)))))) (@br2 153 _ _ (@br2 119 _ _ (@br2 163 _ _ (@br2 160 _ _ s100.down.2.1 s66.down.1) (@br2 146 _ _ s34.down.2.1 (@br2 175 _ _ s458.down.1 (@br2 169 _ _ s170.down.1 s612.down.1)))) (@br2 117 _ _ s190.down.1 (@br2 129 _ _ (@br2 155 _ _ s570.down.1 (@br2 107 _ _ s437.down.2.1 (@br2 111 _ _ s380.down.1 s509.down.1))) (@br2 160 _ _ s547.down.2.1 (@br2 163 _ _ s433.down.1 (@br2 154 _ _ s387.down.2.1 (@br2 124 _ _ s383.down.2.1 s93.down.1))))))) (@br2 135 _ _ (@br2 163 _ _ (@br2 109 _ _ (@br2 95 _ _ s444.down.2.1 (@br2 101 _ _ s419.down.2.1 s252.down.1)) (@br2 101 _ _ (@br2 117 _ _ s254.down.2.1 s130.down.1) (@br2 97 _ _ s640.down.2.1 (@br2 129 _ _ s82.down.1 (@br2 117 _ _ s192.down.1 s368.down.1))))) (@br2 160 _ _ (@br2 161 _ _ (@br2 169 _ _ s432.down.2.1 s365.down.1) (@br2 169 _ _ s213.down.1 s461.down.2.1)) (@br2 154 _ _ (@br2 161 _ _ (@br2 200 _ _ s658.down.2.2.2.1 s90.down.1) (@br2 169 _ _ (@br2 156 _ _ s575.down.2.1 s257.down.1) s275.down.1)) (@br2 124 _ _ (@br2 166 _ _ s531.down.1 (@br2 175 _ _ s325.down.1 (@br2 169 _ _ (@br2 184 _ _ s30.down.2.1 (@br2 171 _ _ s102.down.2.1 (@br2 109 _ _ s99.down.2.1 (@br2 116 _ _ s355.down.2.1 s331.down.1)))) s141.down.2.1))) (@br2 166 _ _ s57.down.1 (@br2 169 _ _ (@br2 136 _ _ (@br2 167 _ _ s629.down.1 (@br2 182 _ _ s117.down.2.1 (@br2 177 _ _ s144.down.2.1 (@br2 187 _ _ s388.down.2.1 s201.down.1)))) s578.down.2.1) (@br2 175 _ _ s596.down.2.1 (@br2 184 _ _ s244.down.2.1 (@br2 187 _ _ s425.down.2.1 (@br2 178 _ _ s571.down.2.1 s540.down.1)))))))))) (@br2 129 _ _ (@br2 155 _ _ (@br2 154 _ _ s597.down.2.1 (@br2 124 _ _ s321.down.1 (@br2 136 _ _ (@br2 167 _ _ s480.down.2.1 s161.down.1) (@br2 116 _ _ s532.down.2.1 (@br2 161 _ _ s374.down.2.1 s315.down.1))))) (@br2 159 _ _ (@br2 90 _ _ s633.down.1 (@br2 72 _ _ s266.down.2.1 s92.down.1)) (@br2 149 _ _ (@br2 163 _ _ (@br2 166 _ _ s111.down.2.1 (@br2 116 _ _ s535.down.2.1 s280.down.1)) s602.down.1) (@br2 163 _ _ (@br2 166 _ _ s379.down.2.1 (@br2 156 _ _ (@br2 169 _ _ s588.down.2.1 (@br2 190 _ _ s545.down.1 s516.down.1)) (@br2 136 _ _ s109.down.1 (@br2 116 _ _ (@br2 154 _ _ s249.down.2.2.1 (@br2 196 _ _ s564.down.1 s87.down.1)) (@br2 111 _ _ (@br2 196 _ _ s618.down.1 (@br2 186 _ _ s583.down.1 s167.down.1)) (@br2 101 _ _ s311.down.1 s572.down.1)))))) (@br2 119 _ _ s576.down.1 (@br2 167 _ _ (@br2 123 _ _ s173.down.2.1 (@br2 107 _ _ s476.down.2.2.1 (@br2 111 _ _ s411.down.2.1 s425.down.1))) (@br2 123 _ _ s652.down.1 s486.down.1))))))) (@br2 159 _ _ s300.down.1 (@br2 149 _ _ (@br2 123 _ _ (@br2 146 _ _ s645.down.2.1 (@br2 163 _ _ (@br2 116 _ _ s574.down.2.1 s185.down.1) (@br2 130 _ _ s486.down.2.1 (@br2 142 _ _ s625.down.2.1 s76.down.1)))) (@br2 113 _ _ s504.down.2.1 (@br2 119 _ _ (@br2 163 _ _ (@br2 165 _ _ s263.down.2.1 (@br2 171 _ _ s235.down.2.1 s169.down.1)) (@br2 175 _ _ s309.down.1 (@br2 109 _ _ s464.down.1 (@br2 169 _ _ s333.down.1 (@br2 103 _ _ s300.down.2.1 s267.down.1))))) (@br2 155 _ _ s376.down.1 (@br2 167 _ _ s452.down.2.1 (@br2 163 _ _ s83.down.1 s367.down.1)))))) (@br2 161 _ _ s635.down.2.1 (@br2 111 _ _ s319.down.2.1 (@br2 146 _ _ s186.down.2.1 s171.down.1)))))))))))) (@br2 124 _ _ (@br2 157 _ _ (@br2 141 _ _ (@br2 147 _ _ s391.down.1 (@br2 111 _ _ (@br2 168 _ _ s318.down.2.1 (@br2 161 _ _ s637.down.1 s153.down.1)) (@br2 123 _ _ (@br2 109 _ _ s353.down.2.1 s263.down.1) s10.down.1))) (@br2 147 _ _ (@br2 113 _ _ (@br2 161 _ _ s330.down.2.1 (@br2 171 _ _ s494.down.2.1 s67.down.1)) (@br2 125 _ _ s521.down.1 (@br2 123 _ _ s468.down.1 (@br2 117 _ _ (@br2 169 _ _ s342.down.2.1 s316.down.1) s554.down.1)))) (@br2 123 _ _ (@br2 111 _ _ (@br2 171 _ _ s301.down.2.1 (@br2 90 _ _ s569.down.2.1 (@br2 198 _ _ s332.down.2.1 (@br2 180 _ _ s402.down.1 s360.down.1)))) (@br2 101 _ _ (@br2 113 _ _ s368.down.2.1 s205.down.1) (@br2 116 _ _ (@br2 97 _ _ s642.down.2.1 (@br2 103 _ _ s233.down.2.1 s208.down.1)) (@br2 156 _ _ s403.down.2.1 (@br2 146 _ _ s384.down.1 (@br2 161 _ _ s327.down.1 (@br2 166 _ _ s580.down.1 s124.down.1))))))) (@br2 135 _ _ (@br2 134 _ _ s478.down.1 (@br2 169 _ _ (@br2 171 _ _ s140.down.2.1 s33.down.1) (@br2 155 _ _ (@br2 161 _ _ s280.down.2.1 (@br2 116 _ _ s397.down.2.1 s233.down.1)) (@br2 183 _ _ s214.down.1 (@br2 197 _ _ s484.down.1 s96.down.1))))) (@br2 153 _ _ s303.down.2.1 (@br2 129 _ _ (@br2 103 _ _ s441.down.2.1 (@br2 107 _ _ (@br2 92 _ _ s469.down.2.1 s439.down.1) (@br2 163 _ _ s472.down.2.1 (@br2 159 _ _ s259.down.2.1 (@br2 111 _ _ (@br2 179 _ _ s435.down.2.1 s361.down.1) s491.down.2.1))))) (@br2 125 _ _ (@br2 159 _ _ s627.down.2.1 (@br2 107 _ _ s549.down.2.1 (@br2 95 _ _ s438.down.2.1 (@br2 103 _ _ s534.down.1 (@br2 163 _ _ s345.down.2.1 s163.down.1))))) s501.down.2.1))))))) (@br2 147 _ _ (@br2 113 _ _ (@br2 175 _ _ (@br2 85 _ _ s661.down.2.2.2.1 (@br2 97 _ _ s632.down.2.1 s310.down.1)) (@br2 169 _ _ (@br2 116 _ _ s354.down.2.1 s100.down.1) s86.down.1)) (@br2 125 _ _ (@br2 85 _ _ s308.down.2.1 (@br2 91 _ _ s477.down.1 (@br2 97 _ _ s396.down.1 (@br2 163 _ _ (@br2 67 _ _ s485.down.2.1 s455.down.1) s662.down.2.2.2.2.1)))) (@br2 107 _ _ s613.down.2.1 (@br2 119 _ _ (@br2 163 _ _ s638.down.2.1 (@br2 97 _ _ s426.down.1 (@br2 103 _ _ s258.down.1 s241.down.1))) (@br2 135 _ _ (@br2 116 _ _ s442.down.2.1 (@br2 105 _ _ s510.down.2.1 (@br2 99 _ _ s39.down.2.1 (@br2 117 _ _ s511.down.1 s582.down.2.1)))) (@br2 123 _ _ (@br2 111 _ _ s513.down.1 (@br2 114 _ _ s309.down.2.1 s182.down.1)) (@br2 105 _ _ s80.down.1 (@br2 117 _ _ (@br2 169 _ _ (@br2 165 _ _ s212.down.2.2.1 (@br2 95 _ _ s483.down.2.1 s13.down.1)) (@br2 175 _ _ s306.down.1 (@br2 163 _ _ s184.down.1 (@br2 181 _ _ s532.down.1 s438.down.1)))) (@br2 141 _ _ (@br2 160 _ _ s175.down.2.1 (@br2 163 _ _ s477.down.2.1 s218.down.1)) s555.down.2.1))))))))) (@br2 107 _ _ (@br2 153 _ _ (@br2 163 _ _ s619.down.2.1 s5.down.1) (@br2 135 _ _ s200.down.1 (@br2 143 _ _ (@br2 101 _ _ s120.down.2.1 (@br2 117 _ _ s446.down.2.1 s445.down.1)) (@br2 129 _ _ (@br2 155 _ _ s471.down.1 (@br2 159 _ _ s252.down.2.1 (@br2 163 _ _ s377.down.1 s413.down.2.1))) s71.down.1)))) (@br2 122 _ _ (@br2 135 _ _ (@br2 101 _ _ s206.down.2.1 (@br2 171 _ _ s663.down.2.1 (@br2 166 _ _ s400.down.1 (@br2 156 _ _ s552.down.1 (@br2 161 _ _ s359.down.1 s648.down.1))))) (@br2 143 _ _ (@br2 117 _ _ s242.down.1 (@br2 111 _ _ s227.down.1 (@br2 129 _ _ s661.down.1 s6.down.1))) (@br2 141 _ _ (@br2 163 _ _ s378.down.1 (@br2 169 _ _ s324.down.1 (@br2 181 _ _ s663.down.2.2.1 (@br2 175 _ _ (@br2 109 _ _ s654.down.1 s248.down.1) s635.down.1)))) (@br2 119 _ _ s172.down.1 (@br2 153 _ _ s174.down.2.1 (@br2 159 _ _ s272.down.2.1 (@br2 149 _ _ s628.down.2.1 (@br2 155 _ _ s586.down.1 s591.down.2.1)))))))) (@br2 142 _ _ (@br2 129 _ _ (@br2 117 _ _ s268.down.2.1 (@br2 113 _ _ s207.down.2.1 (@br2 109 _ _ s644.down.2.1 s387.down.1))) (@br2 123 _ _ (@br2 143 _ _ s260.down.2.1 (@br2 159 _ _ s103.down.2.1 (@br2 149 _ _ s530.down.2.1 s341.down.1))) (@br2 159 _ _ s522.down.1 (@br2 143 _ _ (@br2 117 _ _ s623.down.2.1 (@br2 109 _ _ (@br2 99 _ _ s336.down.2.1 s314.down.1) (@br2 119 _ _ s655.down.1 s436.down.1))) (@br2 153 _ _ (@br2 119 _ _ s409.down.1 s452.down.1) (@br2 149 _ _ (@br2 119 _ _ s395.down.1 (@br2 113 _ _ s297.down.2.1 s85.down.1)) (@br2 119 _ _ (@br2 163 _ _ s84.down.2.1 s70.down.1) (@br2 113 _ _ s529.down.1 (@br2 117 _ _ s334.down.1 (@br2 109 _ _ s608.down.2.1 (@br2 111 _ _ s35.down.1 s326.down.2.1))))))))))) (@br2 167 _ _ (@br2 113 _ _ (@br2 153 _ _ s663.down.2.2.2.2.1 (@br2 141 _ _ (@br2 181 _ _ s335.down.2.1 s225.down.1) s136.down.1)) (@br2 129 _ _ (@br2 117 _ _ s607.down.1 (@br2 116 _ _ s28.down.1 (@br2 111 _ _ s47.down.1 s189.down.2.1))) (@br2 153 _ _ (@br2 175 _ _ s546.down.2.1 (@br2 163 _ _ s506.down.2.1 s472.down.1)) (@br2 105 _ _ (@br2 123 _ _ s417.down.2.1 (@br2 117 _ _ s449.down.1 (@br2 135 _ _ s595.down.2.1 s373.down.1))) (@br2 117 _ _ (@br2 155 _ _ s400.down.2.1 (@br2 143 _ _ s419.down.1 (@br2 149 _ _ s259.down.1 (@br2 135 _ _ s399.down.1 s97.down.1)))) (@br2 123 _ _ s134.down.1 (@br2 135 _ _ s152.down.1 (@br2 119 _ _ s559.down.1 (@br2 125 _ _ s89.down.1 (@br2 155 _ _ s89.down.2.1 (@br2 149 _ _ s660.down.2.2.2.1 s168.down.1))))))))))) (@br2 182 _ _ (@br2 159 _ _ s393.down.2.1 (@br2 102 _ _ (@br2 143 _ _ (@br2 175 _ _ s394.down.2.1 s260.down.1) (@br2 135 _ _ s347.down.1 (@br2 129 _ _ s378.down.2.1 s146.down.1))) (@br2 92 _ _ (@br2 154 _ _ s433.down.2.1 (@br2 158 _ _ s162.down.2.1 (@br2 165 _ _ s135.down.2.1 (@br2 168 _ _ s168.down.2.1 (@br2 163 _ _ s470.down.1 s515.down.2.1))))) (@br2 97 _ _ (@br2 135 _ _ s521.down.2.1 (@br2 129 _ _ s271.down.2.1 (@br2 143 _ _ s404.down.1 s647.down.2.1))) (@br2 143 _ _ s343.down.2.1 (@br2 129 _ _ s129.down.2.1 s72.down.1)))))) (@br2 177 _ _ (@br2 102 _ _ (@br2 143 _ _ s618.down.2.1 (@br2 119 _ _ s422.down.1 (@br2 141 _ _ s402.down.2.1 (@br2 129 _ _ s306.down.2.1 s224.down.1)))) (@br2 92 _ _ (@br2 143 _ _ s534.down.2.1 (@br2 119 _ _ s428.down.1 (@br2 141 _ _ s346.down.2.1 (@br2 135 _ _ s551.down.1 s487.down.1)))) (@br2 97 _ _ (@br2 113 _ _ s197.down.2.1 (@br2 119 _ _ s563.down.2.1 s236.down.1)) (@br2 143 _ _ s334.down.2.1 (@br2 163 _ _ s340.down.2.1 s249.down.1))))) (@br2 117 _ _ (@br2 192 _ _ (@br2 143 _ _ (@br2 154 _ _ s322.down.2.1 s91.down.1) (@br2 153 _ _ s496.down.1 (@br2 163 _ _ (@br2 135 _ _ s440.down.2.1 (@br2 129 _ _ s325.down.2.1 (@br2 149 _ _ s576.down.2.1 s250.down.1))) (@br2 155 _ _ (@br2 154 _ _ s169.down.2.1 (@br2 181 _ _ s152.down.2.1 s61.down.1)) (@br2 135 _ _ s457.down.1 s389.down.1))))) (@br2 202 _ _ (@br2 143 _ _ (@br2 175 _ _ s495.down.1 s567.down.2.1) (@br2 153 _ _ s499.down.2.1 (@br2 155 _ _ (@br2 154 _ _ s155.down.2.1 (@br2 175 _ _ s467.down.2.1 s444.down.1)) (@br2 129 _ _ s177.down.2.1 (@br2 141 _ _ s364.down.1 (@br2 149 _ _ s515.down.1 s415.down.1)))))) (@br2 197 _ _ (@br2 175 _ _ s322.down.1 (@br2 143 _ _ s558.down.1 (@br2 129 _ _ s648.down.2.2.1 (@br2 153 _ _ s290.down.2.1 (@br2 141 _ _ s662.down.2.1 (@br2 149 _ _ s518.down.2.1 s237.down.1)))))) (@br2 153 _ _ s293.down.2.1 (@br2 143 _ _ s527.down.1 (@br2 149 _ _ s587.down.2.1 (@br2 135 _ _ s520.down.2.1 s202.down.1))))))) (@br2 119 _ _ s64.down.1 (@br2 108 _ _ s531.down.2.1 (@br2 111 _ _ s19.down.1 (@br2 116 _ _ s536.down.2.1 (@br2 109 _ _ s4.down.1 s251.down.2.1)))))))))))))) (@br2 130 _ _ (@br2 157 _ _ (@br2 159 _ _ s514.down.1 (@br2 135 _ _ (@br2 169 _ _ s490.down.2.1 (@br2 111 _ _ s658.down.1 (@br2 116 _ _ s570.down.2.1 (@br2 117 _ _ s491.down.1 s537.down.1)))) (@br2 149 _ _ (@br2 113 _ _ s188.down.2.1 (@br2 123 _ _ s649.down.2.1 s448.down.1)) (@br2 169 _ _ s39.down.1 (@br2 154 _ _ (@br2 147 _ _ s262.down.2.1 (@br2 123 _ _ s590.down.1 s183.down.1)) (@br2 109 _ _ (@br2 153 _ _ s38.down.2.1 (@br2 125 _ _ s448.down.2.1 (@br2 131 _ _ (@br2 111 _ _ s265.down.2.1 s127.down.1) s63.down.1))) (@br2 104 _ _ (@br2 189 _ _ s621.down.2.1 (@br2 179 _ _ s577.down.2.1 s565.down.1)) (@br2 94 _ _ s94.down.1 (@br2 114 _ _ (@br2 123 _ _ s517.down.2.1 s189.down.1) s474.down.2.1))))))))) (@br2 113 _ _ (@br2 169 _ _ s58.down.1 (@br2 109 _ _ s207.down.1 (@br2 175 _ _ (@br2 153 _ _ s221.down.2.1 (@br2 141 _ _ (@br2 182 _ _ s283.down.2.1 (@br2 177 _ _ s245.down.2.1 (@br2 167 _ _ s456.down.1 s633.down.2.1))) (@br2 149 _ _ s456.down.2.1 (@br2 165 _ _ s404.down.2.1 s217.down.1)))) (@br2 181 _ _ (@br2 103 _ _ s615.down.2.1 (@br2 91 _ _ s628.down.1 (@br2 97 _ _ s639.down.2.1 s483.down.1))) (@br2 103 _ _ s526.down.1 s392.down.1))))) (@br2 109 _ _ (@br2 117 _ _ (@br2 153 _ _ s295.down.2.1 (@br2 149 _ _ s54.down.1 (@br2 135 _ _ s636.down.1 (@br2 141 _ _ s553.down.2.1 s20.down.1)))) (@br2 107 _ _ s308.down.1 (@br2 152 _ _ (@br2 131 _ _ s399.down.2.1 (@br2 135 _ _ s196.down.2.1 (@br2 123 _ _ s208.down.2.1 (@br2 143 _ _ s424.down.1 s626.down.2.1)))) (@br2 142 _ _ (@br2 123 _ _ s614.down.1 (@br2 125 _ _ s560.down.2.1 (@br2 119 _ _ s442.down.1 s147.down.1))) (@br2 177 _ _ (@br2 97 _ _ s466.down.2.1 s352.down.1) (@br2 102 _ _ (@br2 182 _ _ s529.down.2.1 s282.down.1) s457.down.2.1)))))) (@br2 107 _ _ (@br2 175 _ _ s565.down.2.1 (@br2 97 _ _ s2.down.1 (@br2 103 _ _ s508.down.1 (@br2 181 _ _ (@br2 91 _ _ s646.down.2.1 s362.down.1) (@br2 163 _ _ (@br2 141 _ _ s266.down.1 s524.down.2.1) s460.down.2.1))))) (@br2 117 _ _ (@br2 181 _ _ (@br2 89 _ _ s569.down.1 (@br2 99 _ _ s561.down.2.1 (@br2 94 _ _ s652.down.2.1 s344.down.1))) (@br2 103 _ _ (@br2 135 _ _ s211.down.2.1 (@br2 141 _ _ s416.down.1 (@br2 147 _ _ s523.down.2.1 (@br2 155 _ _ s509.down.2.1 s210.down.1)))) (@br2 163 _ _ (@br2 99 _ _ s230.down.1 (@br2 111 _ _ s200.down.2.1 (@br2 100 _ _ s629.down.2.1 (@br2 102 _ _ s373.down.2.1 s46.down.1)))) (@br2 169 _ _ (@br2 153 _ _ s178.down.2.1 (@br2 141 _ _ s365.down.2.1 (@br2 155 _ _ s390.down.2.1 (@br2 125 _ _ s24.down.2.1 (@br2 149 _ _ s620.down.2.1 s113.down.1))))) (@br2 85 _ _ s505.down.2.1 (@br2 175 _ _ (@br2 79 _ _ s490.down.1 (@br2 97 _ _ s440.down.1 s175.down.1)) (@br2 187 _ _ s284.down.1 s45.down.1))))))) (@br2 111 _ _ (@br2 97 _ _ s31.down.1 (@br2 141 _ _ (@br2 102 _ _ s328.down.2.1 s44.down.1) (@br2 153 _ _ s562.down.2.1 (@br2 125 _ _ s620.down.1 s332.down.1)))) (@br2 123 _ _ (@br2 105 _ _ s302.down.2.1 (@br2 120 _ _ s454.down.2.1 (@br2 114 _ _ s88.down.1 s660.down.2.1))) (@br2 120 _ _ (@br2 141 _ _ s172.down.2.1 (@br2 131 _ _ s615.down.1 s614.down.2.1)) (@br2 119 _ _ (@br2 153 _ _ s596.down.1 (@br2 91 _ _ s423.down.1 (@br2 175 _ _ s625.down.1 (@br2 163 _ _ s434.down.1 (@br2 103 _ _ (@br2 169 _ _ s391.down.2.1 s277.down.1) (@br2 169 _ _ (@br2 102 _ _ s223.down.2.1 s178.down.1) (@br2 97 _ _ (@br2 165 _ _ s296.down.2.1 s244.down.1) s281.down.2.1))))))) (@br2 135 _ _ (@br2 116 _ _ s649.down.1 s406.down.1) (@br2 131 _ _ (@br2 114 _ _ s351.down.1 s369.down.1) (@br2 108 _ _ s262.down.1 (@br2 114 _ _ (@br2 97 _ _ s556.down.1 s582.down.1) s107.down.1))))))))))))) (@br2 136 _ _ (@br2 119 _ _ (@br2 109 _ _ (@br2 107 _ _ s183.down.2.1 (@br2 117 _ _ s508.down.2.1 (@br2 97 _ _ s516.down.2.1 (@br2 142 _ _ s564.down.2.1 s273.down.1)))) (@br2 97 _ _ (@br2 116 _ _ s154.down.1 (@br2 165 _ _ s366.down.1 (@br2 158 _ _ s279.down.2.1 (@br2 95 _ _ s656.down.2.2.1 (@br2 186 _ _ s417.down.1 (@br2 123 _ _ s502.down.2.1 (@br2 193 _ _ s381.down.1 s655.down.2.2.1))))))) (@br2 103 _ _ (@br2 107 _ _ s274.down.2.1 (@br2 117 _ _ s599.down.1 (@br2 147 _ _ s593.down.1 (@br2 142 _ _ s599.down.2.1 s117.down.1)))) (@br2 91 _ _ (@br2 107 _ _ s193.down.2.1 (@br2 117 _ _ s375.down.2.1 s188.down.1)) (@br2 85 _ _ (@br2 175 _ _ s550.down.1 (@br2 169 _ _ (@br2 117 _ _ s662.down.2.2.2.1 s34.down.1) s597.down.1)) s26.down.1))))) (@br2 109 _ _ (@br2 117 _ _ (@br2 153 _ _ s94.down.2.1 (@br2 141 _ _ s249.down.2.1 (@br2 135 _ _ s600.down.2.1 (@br2 123 _ _ s255.down.2.1 (@br2 169 _ _ s95.down.2.1 (@br2 129 _ _ s299.down.2.1 (@br2 157 _ _ s526.down.2.1 s385.down.1))))))) (@br2 123 _ _ (@br2 142 _ _ s572.down.2.1 (@br2 152 _ _ s533.down.1 (@br2 182 _ _ s422.down.2.1 (@br2 107 _ _ s612.down.2.1 (@br2 157 _ _ (@br2 100 _ _ s363.down.2.1 (@br2 92 _ _ s616.down.1 s405.down.1)) s646.down.2.2.1))))) (@br2 141 _ _ s624.down.1 (@br2 125 _ _ (@br2 159 _ _ s319.down.1 (@br2 107 _ _ s658.down.2.2.1 (@br2 111 _ _ s621.down.1 (@br2 155 _ _ (@br2 152 _ _ s304.down.2.1 s149.down.1) s605.down.2.1)))) (@br2 135 _ _ (@br2 113 _ _ s663.down.2.2.2.1 (@br2 116 _ _ s641.down.2.1 (@br2 114 _ _ s458.down.2.1 s500.down.1))) (@br2 149 _ _ s381.down.2.1 (@br2 153 _ _ s644.down.2.2.1 (@br2 111 _ _ s543.down.2.1 (@br2 113 _ _ s595.down.1 s272.down.1))))))))) (@br2 113 _ _ (@br2 103 _ _ (@br2 135 _ _ s429.down.2.1 (@br2 129 _ _ s544.down.2.1 (@br2 125 _ _ s315.down.2.1 (@br2 141 _ _ s471.down.2.1 (@br2 117 _ _ s414.down.2.1 s8.down.1))))) (@br2 97 _ _ (@br2 131 _ _ s338.down.2.1 (@br2 135 _ _ s561.down.1 (@br2 147 _ _ s323.down.1 s637.down.2.1))) (@br2 91 _ _ (@br2 169 _ _ s638.down.1 (@br2 193 _ _ s482.down.2.1 s55.down.1)) (@br2 85 _ _ (@br2 169 _ _ s223.down.1 (@br2 181 _ _ s174.down.1 (@br2 175 _ _ s427.down.1 s605.down.1))) (@br2 79 _ _ (@br2 94 _ _ s375.down.1 s485.down.1) (@br2 94 _ _ (@br2 169 _ _ s525.down.2.1 s394.down.1) (@br2 157 _ _ s519.down.2.1 s329.down.1))))))) (@br2 123 _ _ (@br2 111 _ _ (@br2 171 _ _ s40.down.2.1 (@br2 159 _ _ s242.down.2.1 s132.down.1)) (@br2 114 _ _ (@br2 97 _ _ s158.down.1 s65.down.1) (@br2 117 _ _ (@br2 99 _ _ s205.down.2.1 (@br2 154 _ _ s227.down.2.1 (@br2 104 _ _ s578.down.1 s606.down.2.1))) (@br2 104 _ _ s528.down.2.1 (@br2 107 _ _ (@br2 99 _ _ s165.down.2.1 (@br2 154 _ _ s228.down.2.1 s17.down.1)) s12.down.1))))) (@br2 125 _ _ (@br2 111 _ _ (@br2 103 _ _ s362.down.2.1 (@br2 85 _ _ s636.down.2.1 (@br2 91 _ _ s265.down.1 s557.down.2.1))) (@br2 107 _ _ s607.down.2.1 (@br2 117 _ _ (@br2 99 _ _ s538.down.2.1 s463.down.1) (@br2 108 _ _ (@br2 103 _ _ s579.down.2.1 s503.down.1) (@br2 110 _ _ (@br2 159 _ _ s104.down.2.1 s48.down.1) (@br2 103 _ _ s514.down.2.1 s14.down.1)))))) (@br2 117 _ _ (@br2 103 _ _ (@br2 141 _ _ s347.down.2.1 (@br2 99 _ _ s647.down.1 (@br2 85 _ _ s240.down.2.1 (@br2 176 _ _ s493.down.2.1 s480.down.1)))) (@br2 169 _ _ (@br2 135 _ _ (@br2 179 _ _ s286.down.2.1 (@br2 116 _ _ s652.down.2.2.1 (@br2 95 _ _ s311.down.2.1 s290.down.1))) (@br2 111 _ _ s246.down.1 (@br2 147 _ _ (@br2 167 _ _ s398.down.2.1 s75.down.1) s650.down.2.1))) (@br2 141 _ _ (@br2 111 _ _ s171.down.2.1 s25.down.1) (@br2 99 _ _ (@br2 149 _ _ s222.down.1 (@br2 147 _ _ s653.down.1 s475.down.1)) (@br2 176 _ _ s251.down.1 (@br2 85 _ _ (@br2 129 _ _ s503.down.2.1 (@br2 153 _ _ s137.down.2.1 (@br2 147 _ _ s487.down.2.1 s7.down.1))) (@br2 92 _ _ (@br2 97 _ _ s453.down.2.1 (@br2 91 _ _ s468.down.2.1 s128.down.1)) s212.down.1))))))) (@br2 111 _ _ (@br2 141 _ _ (@br2 179 _ _ s517.down.1 (@br2 114 _ _ s261.down.2.1 s126.down.1)) (@br2 147 _ _ s339.down.1 (@br2 131 _ _ (@br2 157 _ _ s462.down.1 s460.down.1) (@br2 149 _ _ (@br2 135 _ _ s488.down.1 s312.down.1) (@br2 153 _ _ s626.down.1 (@br2 157 _ _ s141.down.1 s110.down.1)))))) (@br2 141 _ _ s288.down.1 (@br2 129 _ _ (@br2 116 _ _ (@br2 97 _ _ s489.down.1 s270.down.1) s292.down.1) (@br2 107 _ _ s484.down.2.1 (@br2 114 _ _ (@br2 131 _ _ s632.down.1 s518.down.1) (@br2 101 _ _ s156.down.2.1 s108.down.1)))))))))))) (@br2 142 _ _ (@br2 109 _ _ (@br2 123 _ _ (@br2 111 _ _ s77.down.1 (@br2 141 _ _ s610.down.2.1 (@br2 101 _ _ s583.down.2.1 (@br2 91 _ _ s527.down.2.1 (@br2 86 _ _ s164.down.1 (@br2 131 _ _ s350.down.1 s657.down.1)))))) (@br2 159 _ _ (@br2 129 _ _ s276.down.2.1 (@br2 119 _ _ s443.down.1 (@br2 113 _ _ s434.down.2.1 (@br2 131 _ _ s593.down.2.1 s326.down.1)))) (@br2 129 _ _ (@br2 113 _ _ s153.down.2.1 (@br2 111 _ _ s358.down.1 s476.down.1)) (@br2 119 _ _ (@br2 153 _ _ (@br2 163 _ _ s217.down.2.1 (@br2 171 _ _ s525.down.1 s342.down.1)) (@br2 141 _ _ s138.down.1 (@br2 131 _ _ s301.down.1 (@br2 155 _ _ s482.down.1 (@br2 149 _ _ s567.down.1 s557.down.1))))) (@br2 113 _ _ s544.down.1 (@br2 131 _ _ (@br2 111 _ _ (@br2 161 _ _ s571.down.1 s608.down.1) (@br2 117 _ _ s295.down.1 (@br2 116 _ _ s430.down.1 s542.down.1))) (@br2 141 _ _ (@br2 111 _ _ s577.down.1 s155.down.1) (@br2 117 _ _ s156.down.1 (@br2 143 _ _ (@br2 111 _ _ (@br2 161 _ _ s464.down.2.1 (@br2 153 _ _ s284.down.2.1 s298.down.1)) (@br2 122 _ _ s421.down.2.1 (@br2 116 _ _ (@br2 166 _ _ s341.down.2.1 (@br2 103 _ _ s215.down.2.1 s162.down.1)) (@br2 120 _ _ s363.down.1 s598.down.2.1)))) (@br2 155 _ _ (@br2 111 _ _ s489.down.2.1 s232.down.1) s261.down.1)))))))))) (@br2 94 _ _ (@br2 96 _ _ s609.down.2.1 (@br2 108 _ _ s432.down.1 (@br2 113 _ _ (@br2 91 _ _ s505.down.1 (@br2 101 _ _ s187.down.2.1 (@br2 81 _ _ s264.down.2.1 s74.down.1))) (@br2 120 _ _ (@br2 123 _ _ s654.down.2.2.1 s279.down.1) (@br2 119 _ _ (@br2 102 _ _ s465.down.1 (@br2 107 _ _ s64.down.2.1 (@br2 104 _ _ s611.down.2.1 s106.down.1))) (@br2 117 _ _ (@br2 85 _ _ s624.down.2.1 (@br2 169 _ _ s445.down.2.1 (@br2 176 _ _ s370.down.2.1 (@br2 141 _ _ s639.down.1 s553.down.1)))) s23.down.1)))))) (@br2 100 _ _ (@br2 129 _ _ (@br2 117 _ _ s584.down.2.1 (@br2 113 _ _ s119.down.1 (@br2 110 _ _ s653.down.2.1 (@br2 122 _ _ s316.down.2.1 (@br2 111 _ _ (@br2 99 _ _ s214.down.2.1 (@br2 141 _ _ s451.down.2.1 (@br2 169 _ _ s185.down.2.1 s62.down.1))) s130.down.2.1))))) (@br2 123 _ _ (@br2 99 _ _ s396.down.2.1 (@br2 84 _ _ s229.down.2.1 (@br2 89 _ _ s498.down.2.1 (@br2 154 _ _ s556.down.2.1 (@br2 159 _ _ s337.down.2.1 (@br2 149 _ _ (@br2 64 _ _ s426.down.2.1 s407.down.1) s154.down.2.1)))))) (@br2 113 _ _ (@br2 141 _ _ s611.down.1 (@br2 153 _ _ s199.down.2.2.1 (@br2 147 _ _ s592.down.1 s245.down.1))) (@br2 131 _ _ (@br2 116 _ _ s435.down.1 (@br2 111 _ _ s297.down.1 s229.down.1)) (@br2 117 _ _ (@br2 143 _ _ s511.down.2.1 (@br2 149 _ _ (@br2 155 _ _ s415.down.2.1 s235.down.1) s303.down.1)) (@br2 143 _ _ s640.down.1 s410.down.1)))))) (@br2 103 _ _ (@br2 113 _ _ (@br2 116 _ _ s656.down.2.1 s16.down.1) (@br2 129 _ _ (@br2 117 _ _ s191.down.2.1 (@br2 110 _ _ s389.down.2.1 s199.down.1)) (@br2 159 _ _ s269.down.2.1 (@br2 131 _ _ (@br2 157 _ _ s230.down.2.1 (@br2 165 _ _ s192.down.2.1 (@br2 101 _ _ s454.down.2.2.1 (@br2 141 _ _ s416.down.2.1 s271.down.1)))) (@br2 123 _ _ (@br2 157 _ _ s210.down.2.1 (@br2 141 _ _ s601.down.1 s41.down.1)) (@br2 119 _ _ (@br2 141 _ _ s243.down.1 (@br2 101 _ _ s645.down.2.2.1 (@br2 147 _ _ s392.down.2.1 s115.down.1))) (@br2 117 _ _ s3.down.1 (@br2 122 _ _ s26.down.2.1 (@br2 107 _ _ s46.down.2.1 (@br2 125 _ _ (@br2 120 _ _ s554.down.2.1 (@br2 110 _ _ s609.down.1 (@br2 116 _ _ s256.down.1 s358.down.2.1))) s500.down.2.1)))))))))) (@br2 88 _ _ (@br2 91 _ _ (@br2 104 _ _ s289.down.2.1 (@br2 129 _ _ s649.down.2.2.1 (@br2 107 _ _ s51.down.2.1 (@br2 117 _ _ s443.down.2.1 s307.down.1)))) (@br2 104 _ _ s128.down.2.1 s102.down.1)) (@br2 91 _ _ (@br2 116 _ _ (@br2 157 _ _ s659.down.1 (@br2 113 _ _ s312.down.2.1 (@br2 131 _ _ s644.down.1 (@br2 123 _ _ s533.down.2.1 (@br2 117 _ _ s550.down.2.1 (@br2 107 _ _ s16.down.2.1 (@br2 119 _ _ s600.down.1 s133.down.1))))))) (@br2 123 _ _ s151.down.1 (@br2 102 _ _ (@br2 117 _ _ s617.down.2.1 (@br2 110 _ _ s357.down.2.1 (@br2 108 _ _ s232.down.2.1 (@br2 119 _ _ (@br2 184 _ _ s324.down.2.1 s206.down.1) s498.down.1)))) (@br2 95 _ _ s447.down.1 (@br2 186 _ _ (@br2 108 _ _ s195.down.2.1 (@br2 96 _ _ s164.down.2.1 s69.down.1)) (@br2 179 _ _ (@br2 74 _ _ s374.down.1 (@br2 60 _ _ s512.down.1 s469.down.1)) s298.down.2.1)))))) (@br2 123 _ _ s296.down.1 (@br2 116 _ _ (@br2 119 _ _ (@br2 107 _ _ s35.down.2.1 (@br2 102 _ _ s545.down.2.1 s431.down.1)) (@br2 107 _ _ s126.down.2.1 (@br2 113 _ _ s662.down.1 (@br2 131 _ _ s386.down.1 s181.down.1)))) (@br2 165 _ _ s377.down.2.1 (@br2 102 _ _ (@br2 84 _ _ s113.down.2.1 (@br2 108 _ _ s92.down.2.1 (@br2 119 _ _ s499.down.1 s421.down.1))) (@br2 95 _ _ s601.down.2.1 (@br2 186 _ _ s474.down.1 (@br2 81 _ _ s539.down.1 s548.down.1))))))))))))) (@br2 154 _ _ (@br2 109 _ _ (@br2 132 _ _ (@br2 153 _ _ s662.down.2.2.1 (@br2 129 _ _ s449.down.2.1 (@br2 131 _ _ (@br2 113 _ _ s361.down.2.1 s240.down.1) (@br2 159 _ _ s166.down.2.1 (@br2 157 _ _ s350.down.2.1 s304.down.1))))) (@br2 157 _ _ (@br2 135 _ _ s627.down.1 (@br2 131 _ _ s68.down.1 (@br2 129 _ _ s314.down.2.1 (@br2 153 _ _ s13.down.2.1 (@br2 123 _ _ s459.down.1 s604.down.1))))) (@br2 107 _ _ (@br2 116 _ _ s372.down.2.1 s180.down.1) (@br2 177 _ _ (@br2 117 _ _ s566.down.2.1 (@br2 97 _ _ s380.down.2.1 s114.down.1)) (@br2 117 _ _ (@br2 153 _ _ s427.down.2.1 (@br2 135 _ _ s330.down.1 (@br2 129 _ _ s555.down.1 (@br2 131 _ _ (@br2 165 _ _ s329.down.2.1 (@br2 155 _ _ s179.down.2.1 s129.down.1)) (@br2 155 _ _ s558.down.2.1 (@br2 123 _ _ s247.down.2.1 (@br2 143 _ _ (@br2 111 _ _ s657.down.2.2.1 s211.down.1) s481.down.2.1))))))) s269.down.1))))) (@br2 157 _ _ (@br2 129 _ _ s199.down.2.1 (@br2 135 _ _ s236.down.2.1 (@br2 131 _ _ s371.down.1 (@br2 147 _ _ s198.down.2.1 (@br2 123 _ _ s501.down.1 s317.down.1))))) (@br2 147 _ _ (@br2 113 _ _ s594.down.2.1 (@br2 165 _ _ s496.down.2.1 (@br2 117 _ _ s549.down.1 s353.down.1))) (@br2 132 _ _ (@br2 131 _ _ s450.down.2.1 (@br2 129 _ _ s93.down.2.1 s59.down.1)) (@br2 107 _ _ s333.down.2.1 (@br2 117 _ _ (@br2 129 _ _ s659.down.2.2.1 (@br2 135 _ _ s320.down.1 (@br2 155 _ _ s481.down.1 (@br2 123 _ _ s218.down.2.1 (@br2 143 _ _ (@br2 99 _ _ s248.down.2.1 s30.down.1) s11.down.1))))) (@br2 177 _ _ s346.down.1 (@br2 167 _ _ (@br2 129 _ _ s344.down.2.1 s125.down.1) s241.down.2.1)))))))) (@br2 160 _ _ (@br2 157 _ _ (@br2 135 _ _ s423.down.2.1 (@br2 131 _ _ (@br2 113 _ _ s412.down.2.1 s268.down.1) (@br2 159 _ _ s305.down.2.1 (@br2 111 _ _ s630.down.1 (@br2 123 _ _ (@br2 175 _ _ s121.down.2.1 (@br2 183 _ _ s591.down.1 s493.down.1)) s237.down.2.1))))) (@br2 122 _ _ (@br2 153 _ _ s320.down.2.1 (@br2 131 _ _ (@br2 159 _ _ s216.down.2.1 (@br2 163 _ _ s203.down.2.1 s52.down.1)) (@br2 143 _ _ (@br2 100 _ _ s278.down.2.1 (@br2 156 _ _ s660.down.2.2.1 (@br2 76 _ _ s552.down.2.1 s446.down.1))) s385.down.2.1))) (@br2 132 _ _ (@br2 153 _ _ s327.down.2.1 (@br2 131 _ _ s412.down.1 (@br2 129 _ _ s270.down.2.1 (@br2 143 _ _ s120.down.1 s139.down.2.1)))) (@br2 177 _ _ (@br2 131 _ _ s606.down.1 (@br2 135 _ _ s581.down.2.1 s9.down.1)) (@br2 152 _ _ (@br2 131 _ _ s613.down.1 (@br2 141 _ _ s519.down.1 s104.down.1)) (@br2 117 _ _ (@br2 197 _ _ s401.down.1 (@br2 202 _ _ s231.down.1 s191.down.1)) (@br2 107 _ _ s568.down.2.1 (@br2 141 _ _ s653.down.2.2.1 s187.down.1)))))))) (@br2 166 _ _ (@br2 135 _ _ s429.down.1 (@br2 159 _ _ s551.down.2.1 (@br2 183 _ _ (@br2 153 _ _ s13.down.2.2.1 (@br2 173 _ _ s190.down.2.1 s165.down.1)) (@br2 131 _ _ (@br2 111 _ _ s366.down.2.1 (@br2 199 _ _ s405.down.2.1 s123.down.1)) (@br2 171 _ _ s463.down.2.1 (@br2 153 _ _ s16.down.2.2.1 (@br2 163 _ _ s648.down.2.1 (@br2 179 _ _ s390.down.1 s142.down.1)))))))) (@br2 100 _ _ (@br2 135 _ _ s547.down.1 (@br2 123 _ _ (@br2 111 _ _ s610.down.1 (@br2 101 _ _ s253.down.2.1 (@br2 131 _ _ s585.down.1 s382.down.1))) (@br2 131 _ _ (@br2 178 _ _ s439.down.2.1 (@br2 184 _ _ s420.down.2.1 (@br2 190 _ _ s623.down.1 s504.down.1))) s414.down.1))) (@br2 94 _ _ (@br2 184 _ _ s587.down.1 (@br2 190 _ _ s403.down.1 (@br2 178 _ _ s53.down.1 (@br2 131 _ _ s287.down.2.1 s226.down.1)))) (@br2 184 _ _ (@br2 88 _ _ s437.down.1 s203.down.1) (@br2 178 _ _ (@br2 88 _ _ s18.down.1 (@br2 76 _ _ (@br2 135 _ _ s212.down.2.1 s112.down.1) s228.down.1)) (@br2 156 _ _ s369.down.2.1 (@br2 180 _ _ s575.down.1 s581.down.1))))))))))))))

end Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro c hc hav
  have hn : ¬ Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.Goal 279 c := Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.not_goal hav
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
    have h9 : c 151 = false := hq (151, false) (by decide)
    have h10 : c 145 = false := hq (145, false) (by decide)
    have h11 : c 121 = false := hq (121, false) (by decide)
    have h12 : c 115 = true := hq (115, true) (by decide)
    have h13 : c 157 = false := hq (157, false) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.cube_0 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_zero h1) h3) h6) h12) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_zero h0) h2) h4) h5) h7) h8) h9) h10) h11) h13)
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
    have h12 : c 115 = false := hq (115, false) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.cube_1 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_zero h1) h3) h6) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3.fact_zero h0) h2) h4) h5) h7) h8) h9) h10) h11) h12)
  exact False.elim ((List.not_mem_nil hF))

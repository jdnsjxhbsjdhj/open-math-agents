import OMAReductions.R_oeis_a352991_R1_H2_R1

/-!
# OEIS A352991, step H3 of R1.H2.R1 (prime exponents at least 7): split off p = 7, modulo 1111111

N is the rotation by r of 123...m (r < m), C n = 123...n, L n = its number of digits and d = the
number of digits of n. Since 10^7 = 1 modulo 1111111 = 239 * 4649 (9999999 = 9 * 1111111), a block of
numbers with d digits multiplies the running value by 10^d, which depends only on d mod 7. Inside a
block, C n is a fixed linear (or, when 7 divides d, quadratic) function of n plus a term G * 10^(L n),
where L n = d (n + 1) - (10^d - 1)/9, so L n mod 7 has the closed form below. From block to block
the factor G grows by a step that repeats with period 42 in d. Proved here, for every n: C n mod
1111111 is the closed form F n below (tables T by d mod 7 and D by d mod 42, and the constant
1005720; fitted by computer, checked here for every n). With A = the concatenation of r+1, ..., m:
N = C r + 10^(L r) A and C m = A + 10^(L m - L r) C r, so N = F r + w r F m - w m F r mod 1111111,
where w n = 10^(L n mod 7). A seventh power is a seventh power modulo 239 and modulo 4649, and only
1/7 of the units modulo each of them are seventh powers (7 divides 238 and 4648). The step splits
the exponents into p = 7 (no rotation, proper rotations, both with this filter) and p at least 11
(the parent condition, unchanged).
-/

namespace OMA.R_oeis_a352991_R1_H2_R1_H3_R1

open OMA.S_oeis_a352991

/-- Seventh powers, no rotation. -/
def H1 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [555556, 0, 0, 0, 493827, 919067, 0, 751964, 838123, 0, 124569, 465034, 0, 986543, 465034, 0, 359148, 838123, 0, 617285, 919067]
  let D : List ℕ := [0, 192044, 158510, 421488, 321388, 464683, 518318, 875646, 573864, 789386, 85833, 84832, 228127, 1022625, 572883, 1013075, 993008, 773271, 763261, 906556, 714501, 184741, 870612, 669942, 918462, 908461, 1051756, 242317, 189341, 146817, 587908, 612760, 723771, 867066, 316874, 556821, 872334, 536994, 168130, 68120, 211415, 747765]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 1) + 6 * (10 ^ (d n % 6) / 9)) % 7)
  let F := fun n : ℕ => T.getD (3 * (d n % 7)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 7) + 1) 0 * n +
    T.getD (3 * (d n % 7) + 2) 0 + (D.getD (d n % 42) 0 + 1005720 * (d n / 42)) * w n
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 7 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    r = 0 → (∃ c : ℕ, c ^ 7 % 1111111 = F m % 1111111) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 7

/-- Seventh powers, proper rotations. -/
def H2 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [555556, 0, 0, 0, 493827, 919067, 0, 751964, 838123, 0, 124569, 465034, 0, 986543, 465034, 0, 359148, 838123, 0, 617285, 919067]
  let D : List ℕ := [0, 192044, 158510, 421488, 321388, 464683, 518318, 875646, 573864, 789386, 85833, 84832, 228127, 1022625, 572883, 1013075, 993008, 773271, 763261, 906556, 714501, 184741, 870612, 669942, 918462, 908461, 1051756, 242317, 189341, 146817, 587908, 612760, 723771, 867066, 316874, 556821, 872334, 536994, 168130, 68120, 211415, 747765]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 1) + 6 * (10 ^ (d n % 6) / 9)) % 7)
  let F := fun n : ℕ => T.getD (3 * (d n % 7)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 7) + 1) 0 * n +
    T.getD (3 * (d n % 7) + 2) 0 + (D.getD (d n % 42) 0 + 1005720 * (d n / 42)) * w n
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 7 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    1 ≤ r → (∃ c : ℕ, c ^ 7 % 1111111 = (F r + w r * F m + 1111110 * w m * F r) % 1111111) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 7

/-- Prime exponents at least 11. -/
def H3 : Prop :=
  ∀ m r x b p : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → 11 ≤ p →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ p % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p

lemma C_succ (n : ℕ) : concat (List.range' 1 (n + 1)) =
    (n + 1) + 10 ^ (Nat.digits 10 (n + 1)).length * concat (List.range' 1 n) := by
  rw [OMA.R_oeis_a352991_R1.range'_snoc, OMA.R_oeis_a352991_R1.concat_snoc]

lemma L_succ (n : ℕ) : ((List.range' 1 (n + 1)).reverse.flatMap (Nat.digits 10)).length =
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length + (Nat.digits 10 (n + 1)).length := by
  rw [OMA.R_oeis_a352991_R1.range'_snoc]
  simp [List.reverse_append]
  omega

lemma len_step (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (n + 1)).length = (Nat.digits 10 n).length ∨
      (n + 1 = 10 ^ (Nat.digits 10 n).length ∧
        (Nat.digits 10 (n + 1)).length = (Nat.digits 10 n).length + 1) := by
  have h1 : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hmono : (Nat.digits 10 n).length ≤ (Nat.digits 10 (n + 1)).length :=
    Nat.le_length_digits_le 10 n (n + 1) (by omega)
  rcases Nat.lt_or_ge (n + 1) (10 ^ (Nat.digits 10 n).length) with h | h
  · left
    have := (Nat.digits_length_le_iff (by norm_num) (n + 1)).2 h
    omega
  · right
    have he : n + 1 = 10 ^ (Nat.digits 10 n).length := by omega
    refine ⟨he, ?_⟩
    have a := (Nat.digits_length_le_iff (by norm_num) (n + 1)).2
      (show n + 1 < 10 ^ ((Nat.digits 10 n).length + 1) by rw [pow_succ]; omega)
    have b := (Nat.lt_digits_length_iff (by norm_num) (n + 1)).2
      (show 10 ^ (Nat.digits 10 n).length ≤ n + 1 by omega)
    omega

/-- 10^k modulo 1111111 has period 7. -/
lemma pow_mod7 (L : ℕ) : 10 ^ L ≡ 10 ^ (L % 7) [MOD 1111111] := by
  conv_lhs => rw [← Nat.div_add_mod L 7, pow_add, pow_mul]
  have h : (10 ^ 7) ^ (L / 7) ≡ 1 [MOD 1111111] := by
    have := (show 10 ^ 7 ≡ 1 [MOD 1111111] by decide).pow (L / 7)
    simpa using this
  simpa using h.mul_right (10 ^ (L % 7))

lemma pow10_modQ (k : ℕ) : 10 ^ k % 1111111 = 10 ^ (k % 7) := by
  have h := pow_mod7 k
  rw [Nat.ModEq] at h
  rw [h]
  have hs := Nat.mod_lt k (show 0 < 7 by norm_num)
  generalize k % 7 = s at hs ⊢
  interval_cases s <;> norm_num

/-- 10^k modulo 7 has period 6. -/
lemma pow10_mod7 (k : ℕ) : 10 ^ k % 7 = [1, 3, 2, 6, 4, 5].getD (k % 6) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, show (k + 1) % 6 = (k % 6 + 1) % 6 by omega]
    have h := Nat.mod_lt k (show 0 < 6 by norm_num)
    generalize k % 6 = s at h ⊢
    interval_cases s <;> simp


/-- 10^k modulo Q = 1111111 has period 7. -/
lemma pR (k : ℕ) : 10 ^ k % 1111111 = 10 ^ (k % 7) % 1111111 := by
  conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma z7 (a : ℕ) : (10 : ZMod 1111111) ^ a = 10 ^ (a % 7) := by
  have h : (10 : ZMod 1111111) ^ 7 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (10 ^ 7) 1 1111111).2 (by norm_num)
    push_cast at this
    exact this
  conv_lhs => rw [← Nat.div_add_mod a 7, pow_add, pow_mul, h, one_pow, one_mul]

lemma castR {a b : ℕ} (h : a % 1111111 = b % 1111111) : (a : ZMod 1111111) = b :=
  (ZMod.natCast_eq_natCast_iff' a b 1111111).2 h

lemma uncastR {a b : ℕ} (h : (a : ZMod 1111111) = b) : a % 1111111 = b % 1111111 :=
  (ZMod.natCast_eq_natCast_iff' a b 1111111).1 h

/-- One step inside a block of numbers with d digits. -/
lemma sameR (n C d G X X' k a b c : ℕ) (hk : 10 ^ d % 1111111 = k % 1111111)
    (hX : X' % 7 = (X + d) % 7)
    (h1 : k * a % 1111111 = a % 1111111) (h2 : (k * b + 1) % 1111111 = (2 * a + b) % 1111111)
    (h3 : (k * c + 1) % 1111111 = (2 * a + b + c) % 1111111)
    (ih : C % 1111111 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 7)) % 1111111) :
    (n + 1 + 10 ^ d * C) % 1111111 =
      (a * ((n + 1) * (n + 1 + 1)) + b * (n + 1) + c + G * 10 ^ (X' % 7)) % 1111111 := by
  apply uncastR
  have hk' := castR hk
  have h1' := castR h1
  have h2' := castR h2
  have h3' := castR h3
  have ih' := castR ih
  push_cast at hk' h1' h2' h3' ih' ⊢
  have eV : (10 : ZMod 1111111) ^ (X' % 7) = 10 ^ (X % 7) * 10 ^ d := by
    rw [hX, ← z7, pow_add, z7 X]
  rw [eV, ih']
  linear_combination ((a : ZMod 1111111) * (n * (n + 1)) + b * n + c) * hk' +
    ((n : ZMod 1111111) * (n + 1)) * h1' + (n : ZMod 1111111) * h2' + h3'

/-- The step from the last number with d digits to the first with d + 1 digits. -/
lemma growR (n C d j κ Dd Dd' G G' X X' x kn a b c a' b' c' : ℕ)
    (hn : n + 1 = 10 ^ d) (hkn : n % 1111111 = kn % 1111111) (hx : X % 7 = x)
    (hX : X' % 7 = (X + d + 1) % 7) (hG : G = Dd + κ * j) (hG' : G' = Dd' + κ * j)
    (g : (kn + 1 + 10 * (kn + 1) * (a * (kn * (kn + 1)) + b * kn + c + Dd * 10 ^ x)) % 1111111 =
      (a' * ((kn + 1) * (kn + 1 + 1)) + b' * (kn + 1) + c' + Dd' * (10 ^ x * ((kn + 1) * 10))) % 1111111)
    (ih : C % 1111111 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 7)) % 1111111) :
    (n + 1 + 10 ^ (d + 1) * C) % 1111111 =
      (a' * ((n + 1) * (n + 1 + 1)) + b' * (n + 1) + c' + G' * 10 ^ (X' % 7)) % 1111111 := by
  apply uncastR
  subst hG hG'
  have hn' := congrArg (Nat.cast : ℕ → ZMod 1111111) hn
  have hkn' := castR hkn
  have g' := castR g
  have ih' := castR ih
  push_cast at hn' hkn' g' ih' ⊢
  rw [hx] at ih'
  have eV : (10 : ZMod 1111111) ^ (X' % 7) = 10 ^ x * ((n : ZMod 1111111) + 1) * 10 := by
    rw [hX, ← z7, pow_succ, pow_add, z7 X, hx, ← hn']
  rw [eV, pow_succ, ← hn', ih', hkn']
  linear_combination g'


/-- The table facts for a step inside a block. -/
lemma tabS7 (T : List ℕ) (hT : T = [555556, 0, 0, 0, 493827, 919067, 0, 751964, 838123, 0, 124569, 465034, 0, 986543, 465034, 0, 359148, 838123, 0, 617285, 919067]) :
    ∀ R < 7, 10 ^ R * T.getD (3 * R) 0 % 1111111 = T.getD (3 * R) 0 % 1111111 ∧
      (10 ^ R * T.getD (3 * R + 1) 0 + 1) % 1111111 = (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0) % 1111111 ∧
      (10 ^ R * T.getD (3 * R + 2) 0 + 1) % 1111111 =
        (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0 + T.getD (3 * R + 2) 0) % 1111111 := by
  subst hT
  decide

/-- The table facts for the step to a new block. -/
lemma tabG7 (T D : List ℕ) (hT : T = [555556, 0, 0, 0, 493827, 919067, 0, 751964, 838123, 0, 124569, 465034, 0, 986543, 465034, 0, 359148, 838123, 0, 617285, 919067])
    (hD : D = [0, 192044, 158510, 421488, 321388, 464683, 518318, 875646, 573864, 789386, 85833, 84832, 228127, 1022625, 572883, 1013075, 993008, 773271, 763261, 906556, 714501, 184741, 870612, 669942, 918462, 908461, 1051756, 242317, 189341, 146817, 587908, 612760, 723771, 867066, 316874, 556821, 872334, 536994, 168130, 68120, 211415, 747765]) :
    ∀ R < 42,
      ((10 ^ (R % 7) + 1111110) % 1111111 + 1 + 10 * ((10 ^ (R % 7) + 1111110) % 1111111 + 1) *
        (T.getD (3 * (R % 7)) 0 * ((10 ^ (R % 7) + 1111110) % 1111111 * ((10 ^ (R % 7) + 1111110) % 1111111 + 1)) +
          T.getD (3 * (R % 7) + 1) 0 * ((10 ^ (R % 7) + 1111110) % 1111111) + T.getD (3 * (R % 7) + 2) 0 +
          D.getD R 0 * 10 ^ ((R % 7 * [1, 3, 2, 6, 4, 5].getD (R % 6) 0 + 6 * (10 ^ (R % 6) / 9)) % 7))) % 1111111 =
      (T.getD (3 * ((R + 1) % 7)) 0 * (((10 ^ (R % 7) + 1111110) % 1111111 + 1) * ((10 ^ (R % 7) + 1111110) % 1111111 + 1 + 1)) +
        T.getD (3 * ((R + 1) % 7) + 1) 0 * ((10 ^ (R % 7) + 1111110) % 1111111 + 1) +
        T.getD (3 * ((R + 1) % 7) + 2) 0 +
        (D.getD ((R + 1) % 42) 0 + 1005720 * ((R + 1) / 42)) *
          (10 ^ ((R % 7 * [1, 3, 2, 6, 4, 5].getD (R % 6) 0 + 6 * (10 ^ (R % 6) / 9)) % 7) * (((10 ^ (R % 7) + 1111110) % 1111111 + 1) * 10))) % 1111111 := by
  subst hT hD
  decide

/-- The exponent moves by d + 1 at the step to a new block. -/
lemma expoStep (n d : ℕ) (h7 : (n + 1) % 7 = [1, 3, 2, 6, 4, 5].getD (d % 6) 0) :
    ((d + 1) * (n + 1 + 1) + 6 * (10 ^ ((d + 1) % 6) / 9)) % 7 =
      (d * (n + 1) + 6 * (10 ^ (d % 6) / 9) + d + 1) % 7 := by
  rw [show (d + 1) * (n + 1 + 1) = d * (n + 1) + d + (n + 1) + 1 by ring,
    show (d + 1) % 6 = (d % 6 + 1) % 6 by omega]
  generalize d * (n + 1) = M
  have hs := Nat.mod_lt d (show 0 < 6 by norm_num)
  generalize d % 6 = s at h7 hs ⊢
  interval_cases s <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow,
    Nat.reduceDiv] at h7 ⊢ <;> omega

lemma l7 (n : ℕ) (hn : 1 ≤ n) :
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 7 = ((Nat.digits 10 n).length * (n + 1) + 6 * (10 ^ ((Nat.digits 10 n).length % 6) / 9)) % 7 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [L_succ]
    generalize ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length = L at ih ⊢
    rcases len_step n hn with e | ⟨e1, e2⟩
    · rw [e]
      generalize (Nat.digits 10 n).length = d at ih ⊢
      rw [show d * (n + 1 + 1) = d * (n + 1) + d by ring]
      generalize d * (n + 1) = M at ih ⊢
      generalize 6 * (10 ^ (d % 6) / 9) = V at ih ⊢
      omega
    · rw [e2]
      have h7 := pow10_mod7 (Nat.digits 10 n).length
      rw [← e1] at h7
      generalize (Nat.digits 10 n).length = d at ih e1 e2 h7 ⊢
      rw [expoStep n d h7]
      generalize d * (n + 1) = M at ih ⊢
      generalize 6 * (10 ^ (d % 6) / 9) = V at ih ⊢
      omega

lemma c7 (T D : List ℕ) (hT : T = [555556, 0, 0, 0, 493827, 919067, 0, 751964, 838123, 0, 124569, 465034, 0, 986543, 465034, 0, 359148, 838123, 0, 617285, 919067])
    (hD : D = [0, 192044, 158510, 421488, 321388, 464683, 518318, 875646, 573864, 789386, 85833, 84832, 228127, 1022625, 572883, 1013075, 993008, 773271, 763261, 906556, 714501, 184741, 870612, 669942, 918462, 908461, 1051756, 242317, 189341, 146817, 587908, 612760, 723771, 867066, 316874, 556821, 872334, 536994, 168130, 68120, 211415, 747765])
    (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 1111111 =
      (T.getD (3 * ((Nat.digits 10 n).length % 7)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 7) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 7) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 42) 0 + 1005720 * ((Nat.digits 10 n).length / 42)) *
          10 ^ (((Nat.digits 10 n).length * (n + 1) + 6 * (10 ^ ((Nat.digits 10 n).length % 6) / 9)) % 7)) % 1111111 := by
  induction n, hn using Nat.le_induction with
  | base => subst hT hD; simp [concat]
  | succ n hn ih =>
    rw [C_succ]
    generalize concat (List.range' 1 n) = C at ih ⊢
    rcases len_step n hn with e | ⟨e1, e2⟩
    · rw [e]
      generalize (Nat.digits 10 n).length = d at ih ⊢
      obtain ⟨t1, t2, t3⟩ := tabS7 T hT (d % 7) (Nat.mod_lt _ (by norm_num))
      exact sameR n C d _ _ _ (10 ^ (d % 7)) _ _ _ (pR d)
        (by rw [show d * (n + 1 + 1) = d * (n + 1) + d by ring]; omega) t1 t2 t3 ih
    · rw [e2]
      have h7 := pow10_mod7 (Nat.digits 10 n).length
      rw [← e1] at h7
      have hp := pR (Nat.digits 10 n).length
      rw [← e1] at hp
      generalize hd : (Nat.digits 10 n).length = d at ih e1 e2 h7 hp ⊢
      obtain g := tabG7 T D hT hD (d % 42) (Nat.mod_lt _ (by norm_num))
      rw [show d % 7 = d % 42 % 7 by omega] at ih hp
      rw [show (d + 1) % 7 = (d % 42 + 1) % 7 by omega,
        show (d + 1) % 42 = (d % 42 + 1) % 42 by omega]
      have hkn : n % 1111111 = (10 ^ (d % 42 % 7) + 1111110) % 1111111 % 1111111 := by
        have hpos : 1 ≤ 10 ^ (d % 42 % 7) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.mod_mod]
        generalize 10 ^ (d % 42 % 7) = t at hp hpos ⊢
        omega
      have hx : (d * (n + 1) + 6 * (10 ^ (d % 6) / 9)) % 7 = ((d % 42 % 7 * [1, 3, 2, 6, 4, 5].getD (d % 42 % 6) 0 + 6 * (10 ^ (d % 42 % 6) / 9)) % 7) := by
        have hM : d * (n + 1) % 7 = d % 7 * ((n + 1) % 7) % 7 := Nat.mul_mod _ _ _
        rw [h7, show d % 6 = d % 42 % 6 by omega] at hM
        rw [show d % 6 = d % 42 % 6 by omega]
        generalize d * (n + 1) = M at hM ⊢
        rw [show d % 7 = d % 42 % 7 by omega] at hM
        generalize d % 42 % 7 * [1, 3, 2, 6, 4, 5].getD (d % 42 % 6) 0 = P at hM ⊢
        generalize 6 * (10 ^ (d % 42 % 6) / 9) = W
        omega
      exact growR n C d (d / 42) 1005720 _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 hkn hx (expoStep n d h7) rfl
        (by omega) g ih

/-- The closed form of 123...n modulo 1111111 = 239 * 4649, and its length modulo 7. -/
theorem closed7 (T D : List ℕ) (hT : T = [555556, 0, 0, 0, 493827, 919067, 0, 751964, 838123, 0, 124569, 465034, 0, 986543, 465034, 0, 359148, 838123, 0, 617285, 919067])
    (hD : D = [0, 192044, 158510, 421488, 321388, 464683, 518318, 875646, 573864, 789386, 85833, 84832, 228127, 1022625, 572883, 1013075, 993008, 773271, 763261, 906556, 714501, 184741, 870612, 669942, 918462, 908461, 1051756, 242317, 189341, 146817, 587908, 612760, 723771, 867066, 316874, 556821, 872334, 536994, 168130, 68120, 211415, 747765])
    (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 1111111 =
      (T.getD (3 * ((Nat.digits 10 n).length % 7)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 7) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 7) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 42) 0 + 1005720 * ((Nat.digits 10 n).length / 42)) *
          10 ^ (((Nat.digits 10 n).length * (n + 1) + 6 * (10 ^ ((Nat.digits 10 n).length % 6) / 9)) % 7)) % 1111111 ∧
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 7 =
      ((Nat.digits 10 n).length * (n + 1) + 6 * (10 ^ ((Nat.digits 10 n).length % 6) / 9)) % 7 :=
  ⟨c7 T D hT hD n hn, l7 n hn⟩

lemma concat_append (l L : List ℕ) :
    concat (l ++ L) = concat L + 10 ^ (L.reverse.flatMap (Nat.digits 10)).length * concat l := by
  simp [concat, List.reverse_append, Nat.ofDigits_append]

lemma len_append (l L : List ℕ) :
    ((l ++ L).reverse.flatMap (Nat.digits 10)).length =
      (l.reverse.flatMap (Nat.digits 10)).length + (L.reverse.flatMap (Nat.digits 10)).length := by
  simp [List.reverse_append]
  omega

lemma rot_split (m r : ℕ) (hr : r ≤ m) :
    (List.range' 1 m).rotate r = List.range' (1 + r) (m - r) ++ List.range' 1 r ∧
      List.range' 1 m = List.range' 1 r ++ List.range' (1 + r) (m - r) := by
  have e : List.range' 1 m = List.range' 1 r ++ List.range' (1 + r) (m - r) := by
    have h := List.range'_append (s := 1) (m := r) (n := m - r) (step := 1)
    rw [one_mul, show r + (m - r) = m by omega] at h
    exact h.symm
  refine ⟨?_, e⟩
  have h := List.rotate_append_length_eq (List.range' 1 r) (List.range' (1 + r) (m - r))
  rw [List.length_range'] at h
  rw [e, h]

/-- A rotation modulo 1111111: N + 10^(L m) C r = C r + 10^(L r) C m. -/
theorem rot7 (m r : ℕ) (hr : r ≤ m) :
    concat ((List.range' 1 m).rotate r) +
        10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 7) *
          concat (List.range' 1 r) ≡
      concat (List.range' 1 r) +
        10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 7) *
          concat (List.range' 1 m) [MOD 1111111] := by
  obtain ⟨e1, e2⟩ := rot_split m r hr
  rw [e1, e2, concat_append, concat_append, len_append]
  generalize concat (List.range' 1 r) = Cr
  generalize concat (List.range' (1 + r) (m - r)) = A
  generalize ((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length = Lr
  generalize ((List.range' (1 + r) (m - r)).reverse.flatMap (Nat.digits 10)).length = LA
  have h1 := (pow_mod7 (Lr + LA)).symm.mul_right Cr
  have h2 := (pow_mod7 Lr).symm.mul_right (A + 10 ^ LA * Cr)
  have h3 : Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := by ring
  calc Cr + 10 ^ Lr * A + 10 ^ ((Lr + LA) % 7) * Cr
      ≡ Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr [MOD 1111111] := h1.add_left _
    _ = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := h3
    _ ≡ Cr + 10 ^ (Lr % 7) * (A + 10 ^ LA * Cr) [MOD 1111111] := (h2.symm).add_left _

/-- Any rotation modulo 1111111, from the closed form F of 123...n:
N = F r + w r F m - w m F r, for 1 ≤ r < m, where w n = 10^(L n mod 7). -/
theorem N7 (F : ℕ → ℕ)
    (hF : ∀ n, 1 ≤ n → concat (List.range' 1 n) % 1111111 = F n % 1111111 ∧
      ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 7 =
        ((Nat.digits 10 n).length * (n + 1) + 6 * (10 ^ ((Nat.digits 10 n).length % 6) / 9)) % 7)
    (m r : ℕ) (hr : r < m) (h0 : 1 ≤ r) :
    concat ((List.range' 1 m).rotate r) % 1111111 =
      (F r + 10 ^ (((Nat.digits 10 r).length * (r + 1) + 6 * (10 ^ ((Nat.digits 10 r).length % 6) / 9)) % 7) * F m +
        1111110 * 10 ^ (((Nat.digits 10 m).length * (m + 1) +
          6 * (10 ^ ((Nat.digits 10 m).length % 6) / 9)) % 7) * F r) % 1111111 := by
  have hrot := rot7 m r hr.le
  obtain ⟨a1, a2⟩ := hF m (by omega)
  obtain ⟨b1, b2⟩ := hF r h0
  rw [← a2, ← b2]
  generalize 10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 7) = wm at hrot ⊢
  generalize 10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 7) = wr at hrot ⊢
  generalize concat ((List.range' 1 m).rotate r) = N at hrot ⊢
  generalize concat (List.range' 1 m) = Cm at hrot a1
  generalize concat (List.range' 1 r) = Cr at hrot b1
  have hm : Cm ≡ F m [MOD 1111111] := a1
  have hr' : Cr ≡ F r [MOD 1111111] := b1
  have k1 : N + wm * Cr + 1111110 * wm * Cr ≡ Cr + wr * Cm + 1111110 * wm * Cr [MOD 1111111] :=
    hrot.add_right _
  have k2 : N + wm * Cr + 1111110 * wm * Cr = N + 1111111 * (wm * Cr) := by ring
  rw [k2] at k1
  have k3 : N ≡ Cr + wr * Cm + 1111110 * wm * Cr [MOD 1111111] := by
    have : N + 1111111 * (wm * Cr) ≡ N [MOD 1111111] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact this.symm.trans k1
  have k4 : Cr + wr * Cm + 1111110 * wm * Cr ≡ F r + wr * F m + 1111110 * wm * F r [MOD 1111111] :=
    (hr'.add (hm.mul_left wr)).add (hr'.mul_left (1111110 * wm))
  exact k3.trans k4

lemma seven_or (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : p = 7 ∨ 11 ≤ p := by
  rcases Nat.lt_or_ge p 11 with h | h
  · interval_cases p
    · exact Or.inl rfl
    all_goals norm_num at hp
  · exact Or.inr h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a352991_R1_H2_R1.H3 := by
  intro h1 h2 h3 m r x b p hm hr hx hp hp7 h9 hA hB hC hT hN
  rcases seven_or p hp hp7 with e | e
  · subst e
    by_cases h0 : r = 0
    · refine h1 m r x b hm hr hx h9 hA hB hC hT h0 ⟨b, ?_⟩ hN
      subst h0
      rw [← hN, List.rotate_zero]
      exact (closed7 _ _ rfl rfl m (by omega)).1
    · refine h2 m r x b hm hr hx h9 hA hB hC hT (by omega) ⟨b, ?_⟩ hN
      rw [← hN]
      exact N7 _ (fun n hn => closed7 _ _ rfl rfl n hn) m r hr (by omega)
  · exact h3 m r x b p hm hr hx hp e h9 hA hB hC hT hN

end OMA.R_oeis_a352991_R1_H2_R1_H3_R1

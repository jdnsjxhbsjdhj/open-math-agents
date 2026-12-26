import OMAReductions.R_oeis_a352991_R1_H2_R1

/-!
# OEIS A352991, step H2 of R1.H2.R1 (fifth powers): a filter modulo 1111111111 = 11 * 41 * 271 * 9091

N is the rotation by r of 123...m (r < m), C n = 123...n, L n = its number of digits and d = the
number of digits of n. Since 10^10 = 1 modulo Q = 1111111111 (the repunit with ten ones), a block of
numbers with d digits multiplies the running value by 10^d, which depends only on d mod 10. Inside a
block, C n is a fixed quadratic function of n (tables T by d mod 10) plus a term G * 10^(L n), and
L n = d (n + 1) - (10^d - 1)/9, so L n mod 10 = (d (n + 1) + 9) mod 10. From block to block the
factor G moves by a step that repeats with period 10 in d (table D and the constant 916914129).
Proved here, for every n: C n mod Q is the closed form F n below (fitted by computer, checked here
for every n by induction). With A = the concatenation of r+1, ..., m: N = C r + 10^(L r) A and
C m = A + 10^(L m - L r) C r, so N = F r + w r F m - w m F r mod Q, where w n = 10^(L n mod 10).
A fifth power is a fifth power modulo each of 11, 41, 271 and 9091, and 5 divides p - 1 for each of
them, so only 1/5 of the units modulo each prime are fifth powers. The step adds this condition
(both hypotheses keep every condition of the parent step), split into no rotation and proper
rotations. By computer: for m up to 3000 and every r, about 203000 cases pass the parent
conditions and about 480 of them pass the new one (about 0.24 percent); with no rotation, for m up
to one million, about 45900 cases pass the parent conditions and about 220 pass the new one.
-/

namespace OMA.R_oeis_a352991_R1_H2_R1_H2_R1

open OMA.S_oeis_a352991

/-- Fifth powers, no rotation. -/
def H1 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [555555556, 0, 0, 0, 123456790, 13717421, 1010101010, 626466687, 666464667, 0, 741852964, 491233086, 1010101010, 666268647, 646666647, 277802778, 277752778, 138876389, 1010101010, 646862667, 646666647, 0, 369258148, 491233086, 1010101010, 686664627, 666464667, 0, 987654322, 13717421]
  let D : List ℕ := [123456789, 1097393690, 208121404, 1061356306, 1058994066, 533108786, 166359094, 801593785, 784815165, 847641162]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 1) + 9) % 10)
  let F := fun n : ℕ => T.getD (3 * (d n % 10)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 10) + 1) 0 * n +
    T.getD (3 * (d n % 10) + 2) 0 + (D.getD (d n % 10) 0 + 916914129 * (d n / 10)) * w n
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 5 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    r = 0 → (∃ c : ℕ, c ^ 5 % 1111111111 = F m % 1111111111) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 5

/-- Fifth powers, proper rotations. -/
def H2 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [555555556, 0, 0, 0, 123456790, 13717421, 1010101010, 626466687, 666464667, 0, 741852964, 491233086, 1010101010, 666268647, 646666647, 277802778, 277752778, 138876389, 1010101010, 646862667, 646666647, 0, 369258148, 491233086, 1010101010, 686664627, 666464667, 0, 987654322, 13717421]
  let D : List ℕ := [123456789, 1097393690, 208121404, 1061356306, 1058994066, 533108786, 166359094, 801593785, 784815165, 847641162]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 1) + 9) % 10)
  let F := fun n : ℕ => T.getD (3 * (d n % 10)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 10) + 1) 0 * n +
    T.getD (3 * (d n % 10) + 2) 0 + (D.getD (d n % 10) 0 + 916914129 * (d n / 10)) * w n
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 5 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    1 ≤ r → (∃ c : ℕ, c ^ 5 % 1111111111 = (F r + w r * F m + 1111111110 * w m * F r) % 1111111111) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 5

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

/-- At the end of a block, n + 1 is a power of 10 with a positive exponent. -/
lemma end10 (n : ℕ) (hn : 1 ≤ n) (e1 : n + 1 = 10 ^ (Nat.digits 10 n).length) :
    (n + 1) % 10 = 0 := by
  have h1 : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  rw [e1]
  rcases hd : (Nat.digits 10 n).length with _ | e
  · rw [hd] at h1
    simp at h1
    omega
  · rw [pow_succ]
    generalize 10 ^ e = t
    omega

/-- 10^k modulo Q = 1111111111 has period 10. -/
lemma pow_mod10 (L : ℕ) : 10 ^ L ≡ 10 ^ (L % 10) [MOD 1111111111] := by
  conv_lhs => rw [← Nat.div_add_mod L 10, pow_add, pow_mul]
  have h : (10 ^ 10) ^ (L / 10) ≡ 1 [MOD 1111111111] := by
    have := (show 10 ^ 10 ≡ 1 [MOD 1111111111] by decide).pow (L / 10)
    simpa using this
  simpa using h.mul_right (10 ^ (L % 10))

lemma pR (k : ℕ) : 10 ^ k % 1111111111 = 10 ^ (k % 10) % 1111111111 := pow_mod10 k

lemma z10 (a : ℕ) : (10 : ZMod 1111111111) ^ a = 10 ^ (a % 10) := by
  have h : (10 : ZMod 1111111111) ^ 10 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (10 ^ 10) 1 1111111111).2 (by norm_num)
    push_cast at this
    exact this
  conv_lhs => rw [← Nat.div_add_mod a 10, pow_add, pow_mul, h, one_pow, one_mul]

lemma castR {a b : ℕ} (h : a % 1111111111 = b % 1111111111) : (a : ZMod 1111111111) = b :=
  (ZMod.natCast_eq_natCast_iff' a b 1111111111).2 h

lemma uncastR {a b : ℕ} (h : (a : ZMod 1111111111) = b) : a % 1111111111 = b % 1111111111 :=
  (ZMod.natCast_eq_natCast_iff' a b 1111111111).1 h

/-- One step inside a block of numbers with d digits. -/
lemma sameR (n C d G X X' k a b c : ℕ) (hk : 10 ^ d % 1111111111 = k % 1111111111)
    (hX : X' % 10 = (X + d) % 10)
    (h1 : k * a % 1111111111 = a % 1111111111)
    (h2 : (k * b + 1) % 1111111111 = (2 * a + b) % 1111111111)
    (h3 : (k * c + 1) % 1111111111 = (2 * a + b + c) % 1111111111)
    (ih : C % 1111111111 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 10)) % 1111111111) :
    (n + 1 + 10 ^ d * C) % 1111111111 =
      (a * ((n + 1) * (n + 1 + 1)) + b * (n + 1) + c + G * 10 ^ (X' % 10)) % 1111111111 := by
  apply uncastR
  have hk' := castR hk
  have h1' := castR h1
  have h2' := castR h2
  have h3' := castR h3
  have ih' := castR ih
  push_cast at hk' h1' h2' h3' ih' ⊢
  have eV : (10 : ZMod 1111111111) ^ (X' % 10) = 10 ^ (X % 10) * 10 ^ d := by
    rw [hX, ← z10, pow_add, z10 X]
  rw [eV, ih']
  linear_combination ((a : ZMod 1111111111) * (n * (n + 1)) + b * n + c) * hk' +
    ((n : ZMod 1111111111) * (n + 1)) * h1' + (n : ZMod 1111111111) * h2' + h3'

/-- The step from the last number with d digits to the first with d + 1 digits. -/
lemma growR (n C d j κ Dd Dd' G G' X X' x kn a b c a' b' c' : ℕ)
    (hn : n + 1 = 10 ^ d) (hkn : n % 1111111111 = kn % 1111111111) (hx : X % 10 = x)
    (hX : X' % 10 = (X + d + 1) % 10) (hG : G = Dd + κ * j) (hG' : G' = Dd' + κ * j)
    (g : (kn + 1 + 10 * (kn + 1) * (a * (kn * (kn + 1)) + b * kn + c + Dd * 10 ^ x)) % 1111111111 =
      (a' * ((kn + 1) * (kn + 1 + 1)) + b' * (kn + 1) + c' + Dd' * (10 ^ x * ((kn + 1) * 10))) %
        1111111111)
    (ih : C % 1111111111 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 10)) % 1111111111) :
    (n + 1 + 10 ^ (d + 1) * C) % 1111111111 =
      (a' * ((n + 1) * (n + 1 + 1)) + b' * (n + 1) + c' + G' * 10 ^ (X' % 10)) % 1111111111 := by
  apply uncastR
  subst hG hG'
  have hn' := congrArg (Nat.cast : ℕ → ZMod 1111111111) hn
  have hkn' := castR hkn
  have g' := castR g
  have ih' := castR ih
  push_cast at hn' hkn' g' ih' ⊢
  rw [hx] at ih'
  have eV : (10 : ZMod 1111111111) ^ (X' % 10) = 10 ^ x * ((n : ZMod 1111111111) + 1) * 10 := by
    rw [hX, ← z10, pow_succ, pow_add, z10 X, hx, ← hn']
  rw [eV, pow_succ, ← hn', ih', hkn']
  linear_combination g'

/-- The table facts for a step inside a block. -/
lemma tabS10 (T : List ℕ) (hT : T = [555555556, 0, 0, 0, 123456790, 13717421, 1010101010, 626466687, 666464667, 0, 741852964, 491233086, 1010101010, 666268647, 646666647, 277802778, 277752778, 138876389, 1010101010, 646862667, 646666647, 0, 369258148, 491233086, 1010101010, 686664627, 666464667, 0, 987654322, 13717421]) :
    ∀ R < 10, 10 ^ R * T.getD (3 * R) 0 % 1111111111 = T.getD (3 * R) 0 % 1111111111 ∧
      (10 ^ R * T.getD (3 * R + 1) 0 + 1) % 1111111111 =
        (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0) % 1111111111 ∧
      (10 ^ R * T.getD (3 * R + 2) 0 + 1) % 1111111111 =
        (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0 + T.getD (3 * R + 2) 0) % 1111111111 := by
  subst hT
  decide

/-- The table facts for the step to a new block. -/
lemma tabG10 (T D : List ℕ) (hT : T = [555555556, 0, 0, 0, 123456790, 13717421, 1010101010, 626466687, 666464667, 0, 741852964, 491233086, 1010101010, 666268647, 646666647, 277802778, 277752778, 138876389, 1010101010, 646862667, 646666647, 0, 369258148, 491233086, 1010101010, 686664627, 666464667, 0, 987654322, 13717421]) (hD : D = [123456789, 1097393690, 208121404, 1061356306, 1058994066, 533108786, 166359094, 801593785, 784815165, 847641162]) :
    ∀ R < 10,
      ((10 ^ R + 1111111110) % 1111111111 + 1 + 10 * ((10 ^ R + 1111111110) % 1111111111 + 1) *
        (T.getD (3 * R) 0 * ((10 ^ R + 1111111110) % 1111111111 *
          ((10 ^ R + 1111111110) % 1111111111 + 1)) +
          T.getD (3 * R + 1) 0 * ((10 ^ R + 1111111110) % 1111111111) + T.getD (3 * R + 2) 0 +
          D.getD R 0 * 10 ^ 9)) % 1111111111 =
      (T.getD (3 * ((R + 1) % 10)) 0 * (((10 ^ R + 1111111110) % 1111111111 + 1) *
          ((10 ^ R + 1111111110) % 1111111111 + 1 + 1)) +
        T.getD (3 * ((R + 1) % 10) + 1) 0 * ((10 ^ R + 1111111110) % 1111111111 + 1) +
        T.getD (3 * ((R + 1) % 10) + 2) 0 +
        (D.getD ((R + 1) % 10) 0 + 916914129 * ((R + 1) / 10)) *
          (10 ^ 9 * (((10 ^ R + 1111111110) % 1111111111 + 1) * 10))) % 1111111111 := by
  subst hT hD
  decide

/-- The exponent moves by d + 1 at the step to a new block. -/
lemma expoStep (n d : ℕ) (h0 : (n + 1) % 10 = 0) :
    ((d + 1) * (n + 1 + 1) + 9) % 10 = (d * (n + 1) + 9 + d + 1) % 10 := by
  rw [show (d + 1) * (n + 1 + 1) = d * (n + 1) + d + (n + 1) + 1 by ring]
  generalize d * (n + 1) = M
  omega

lemma l10 (n : ℕ) (hn : 1 ≤ n) :
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 10 =
      ((Nat.digits 10 n).length * (n + 1) + 9) % 10 := by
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
      omega
    · rw [e2]
      have h0 := end10 n hn e1
      generalize (Nat.digits 10 n).length = d at ih e1 e2 h0 ⊢
      rw [expoStep n d h0]
      generalize d * (n + 1) = M at ih ⊢
      omega

lemma c10 (T D : List ℕ) (hT : T = [555555556, 0, 0, 0, 123456790, 13717421, 1010101010, 626466687, 666464667, 0, 741852964, 491233086, 1010101010, 666268647, 646666647, 277802778, 277752778, 138876389, 1010101010, 646862667, 646666647, 0, 369258148, 491233086, 1010101010, 686664627, 666464667, 0, 987654322, 13717421]) (hD : D = [123456789, 1097393690, 208121404, 1061356306, 1058994066, 533108786, 166359094, 801593785, 784815165, 847641162]) (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 1111111111 =
      (T.getD (3 * ((Nat.digits 10 n).length % 10)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 10) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 10) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 10) 0 + 916914129 * ((Nat.digits 10 n).length / 10)) *
          10 ^ (((Nat.digits 10 n).length * (n + 1) + 9) % 10)) % 1111111111 := by
  induction n, hn using Nat.le_induction with
  | base => subst hT hD; simp [concat]
  | succ n hn ih =>
    rw [C_succ]
    generalize concat (List.range' 1 n) = C at ih ⊢
    rcases len_step n hn with e | ⟨e1, e2⟩
    · rw [e]
      generalize (Nat.digits 10 n).length = d at ih ⊢
      obtain ⟨t1, t2, t3⟩ := tabS10 T hT (d % 10) (Nat.mod_lt _ (by norm_num))
      exact sameR n C d _ _ _ (10 ^ (d % 10)) _ _ _ (pR d)
        (by rw [show d * (n + 1 + 1) = d * (n + 1) + d by ring]; omega) t1 t2 t3 ih
    · rw [e2]
      have h0 := end10 n hn e1
      have hp := pR (Nat.digits 10 n).length
      rw [← e1] at hp
      generalize hd : (Nat.digits 10 n).length = d at ih e1 e2 h0 hp ⊢
      obtain g := tabG10 T D hT hD (d % 10) (Nat.mod_lt _ (by norm_num))
      rw [show (d + 1) % 10 = (d % 10 + 1) % 10 by omega]
      have hkn : n % 1111111111 = (10 ^ (d % 10) + 1111111110) % 1111111111 % 1111111111 := by
        have hpos : 1 ≤ 10 ^ (d % 10) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.mod_mod]
        generalize 10 ^ (d % 10) = t at hp hpos ⊢
        omega
      have hx : (d * (n + 1) + 9) % 10 = 9 := by
        have hM : d * (n + 1) % 10 = d % 10 * ((n + 1) % 10) % 10 := Nat.mul_mod _ _ _
        rw [h0] at hM
        generalize d * (n + 1) = M at hM ⊢
        omega
      exact growR n C d (d / 10) 916914129 _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 hkn hx
        (expoStep n d h0) rfl (by omega) g ih

/-- The closed form of 123...n modulo Q = 1111111111, and its length modulo 10. -/
lemma closed10 (T D : List ℕ) (hT : T = [555555556, 0, 0, 0, 123456790, 13717421, 1010101010, 626466687, 666464667, 0, 741852964, 491233086, 1010101010, 666268647, 646666647, 277802778, 277752778, 138876389, 1010101010, 646862667, 646666647, 0, 369258148, 491233086, 1010101010, 686664627, 666464667, 0, 987654322, 13717421]) (hD : D = [123456789, 1097393690, 208121404, 1061356306, 1058994066, 533108786, 166359094, 801593785, 784815165, 847641162]) (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 1111111111 =
      (T.getD (3 * ((Nat.digits 10 n).length % 10)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 10) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 10) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 10) 0 + 916914129 * ((Nat.digits 10 n).length / 10)) *
          10 ^ (((Nat.digits 10 n).length * (n + 1) + 9) % 10)) % 1111111111 ∧
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 10 =
      ((Nat.digits 10 n).length * (n + 1) + 9) % 10 :=
  ⟨c10 T D hT hD n hn, l10 n hn⟩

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

/-- A rotation modulo Q: N + 10^(L m) C r = C r + 10^(L r) C m. -/
lemma rot10 (m r : ℕ) (hr : r ≤ m) :
    concat ((List.range' 1 m).rotate r) +
        10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 10) *
          concat (List.range' 1 r) ≡
      concat (List.range' 1 r) +
        10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 10) *
          concat (List.range' 1 m) [MOD 1111111111] := by
  obtain ⟨e1, e2⟩ := rot_split m r hr
  rw [e1, e2, concat_append, concat_append, len_append]
  generalize concat (List.range' 1 r) = Cr
  generalize concat (List.range' (1 + r) (m - r)) = A
  generalize ((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length = Lr
  generalize ((List.range' (1 + r) (m - r)).reverse.flatMap (Nat.digits 10)).length = LA
  have h1 := (pow_mod10 (Lr + LA)).symm.mul_right Cr
  have h2 := (pow_mod10 Lr).symm.mul_right (A + 10 ^ LA * Cr)
  have h3 : Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := by ring
  calc Cr + 10 ^ Lr * A + 10 ^ ((Lr + LA) % 10) * Cr
      ≡ Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr [MOD 1111111111] := h1.add_left _
    _ = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := h3
    _ ≡ Cr + 10 ^ (Lr % 10) * (A + 10 ^ LA * Cr) [MOD 1111111111] := (h2.symm).add_left _

/-- Any rotation modulo Q, from the closed form F of 123...n:
N = F r + w r F m - w m F r, for 1 ≤ r < m, where w n = 10^(L n mod 10). -/
lemma N10 (F : ℕ → ℕ)
    (hF : ∀ n, 1 ≤ n → concat (List.range' 1 n) % 1111111111 = F n % 1111111111 ∧
      ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 10 =
        ((Nat.digits 10 n).length * (n + 1) + 9) % 10)
    (m r : ℕ) (hr : r < m) (h0 : 1 ≤ r) :
    concat ((List.range' 1 m).rotate r) % 1111111111 =
      (F r + 10 ^ (((Nat.digits 10 r).length * (r + 1) + 9) % 10) * F m +
        1111111110 * 10 ^ (((Nat.digits 10 m).length * (m + 1) + 9) % 10) * F r) % 1111111111 := by
  have hrot := rot10 m r hr.le
  obtain ⟨a1, a2⟩ := hF m (by omega)
  obtain ⟨b1, b2⟩ := hF r h0
  rw [← a2, ← b2]
  generalize 10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 10) = wm at hrot ⊢
  generalize 10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 10) = wr at hrot ⊢
  generalize concat ((List.range' 1 m).rotate r) = N at hrot ⊢
  generalize concat (List.range' 1 m) = Cm at hrot a1
  generalize concat (List.range' 1 r) = Cr at hrot b1
  have hm : Cm ≡ F m [MOD 1111111111] := a1
  have hr' : Cr ≡ F r [MOD 1111111111] := b1
  have k1 : N + wm * Cr + 1111111110 * wm * Cr ≡ Cr + wr * Cm + 1111111110 * wm * Cr
      [MOD 1111111111] := hrot.add_right _
  have k2 : N + wm * Cr + 1111111110 * wm * Cr = N + 1111111111 * (wm * Cr) := by ring
  rw [k2] at k1
  have k3 : N ≡ Cr + wr * Cm + 1111111110 * wm * Cr [MOD 1111111111] := by
    have : N + 1111111111 * (wm * Cr) ≡ N [MOD 1111111111] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact this.symm.trans k1
  have k4 : Cr + wr * Cm + 1111111110 * wm * Cr ≡
      F r + wr * F m + 1111111110 * wm * F r [MOD 1111111111] :=
    (hr'.add (hm.mul_left wr)).add (hr'.mul_left (1111111110 * wm))
  exact k3.trans k4

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1_H2_R1.H2 := by
  intro h1 h2 m r x b hm hr hx h9 hA hB hC hT hN
  by_cases h0 : r = 0
  · refine h1 m r x b hm hr hx h9 hA hB hC hT h0 ⟨b, ?_⟩ hN
    subst h0
    rw [← hN, List.rotate_zero]
    exact (closed10 _ _ rfl rfl m (by omega)).1
  · refine h2 m r x b hm hr hx h9 hA hB hC hT (by omega) ⟨b, ?_⟩ hN
    rw [← hN]
    exact N10 _ (fun n hn => closed10 _ _ rfl rfl n hn) m r hr (by omega)

end OMA.R_oeis_a352991_R1_H2_R1_H2_R1

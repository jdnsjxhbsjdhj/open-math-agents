import OMAReductions.R_MagicSquares_exists_semi_magic_square_cubes_R3

/-!
# Proof of `MagicSquares.exists_semi_magic_square_cubes.R3.H2`

We prove that the Mordell curve `Y ^ 2 = X ^ 3 - 1728` has no rational points with `Y ≠ 0`.

1. **Birational reduction to `a ^ 3 + b ^ 3 = 2 * c ^ 3`**:
   For any rational solution `(X, Y)` with `Y ≠ 0`, setting `x = 72 + Y`, `y = 72 - Y`, `z = 6 * X`
   satisfies `x ^ 3 + y ^ 3 = 2 * z ^ 3` with `x ≠ y` and `x + y = 144 ≠ 0`. Clearing
   denominators yields integers `a, b, c` with `a ^ 3 + b ^ 3 = 2 * c ^ 3`, `a ≠ b`, and `a + b ≠ 0`.
2. **Eisenstein integer arithmetic (`ℤ[ω]`)**:
   We equip `Eis ≅ ℤ[ω]` (`ω ^ 2 + ω + 1 = 0`) with its norm and Euclidean division algorithm,
   obtaining a `EuclideanDomain` (hence `UniqueFactorizationMonoid`) instance. For coprime `x, y : ℤ`
   with `x + y` odd, `3 ∤ x`, and `x ^ 2 + 3 * y ^ 2 = v ^ 3`, the factors `x ± y √(-3)` are coprime
   in `ℤ[ω]`, and checking residues modulo `2` forces the unit factor to be `±1`, yielding `A, B : ℤ`
   with `A ≡ B (mod 2)`, `8 * x = A * (A ^ 2 - 9 * B ^ 2)`, `8 * y = 3 * B * (A ^ 2 - B ^ 2)`, and
   `4 * v = A ^ 2 + 3 * B ^ 2`.
3. **Euler's infinite descent**:
   Minimizing `c.natAbs`, primitivity forces `a, b` odd; writing `p = (a + b) / 2`, `q = (a - b) / 2`
   gives `c ^ 3 = p * (p ^ 2 + 3 * q ^ 2)` with `IsCoprime p q`, `p ≠ 0`, `q ≠ 0`, and `p + q` odd.
   In both `3 ∤ p` and `3 ∣ p`, factoring `p ^ 2 + 3 * q ^ 2` (or `q ^ 2 + 3 * (p / 3) ^ 2`) via
   `ℤ[ω]` and splitting on the parity of `A, B` produces a new non-degenerate integer solution
   `a' ^ 3 + b' ^ 3 = 2 * c' ^ 3` with `c'.natAbs < c.natAbs`, a contradiction.
-/

namespace OMA.MagicSquaresR3H2

-- Part 1: Elementary integer cube-factorization and parity helpers

private lemma int_cube_of_coprime_mul {a b c : ℤ} (hab : IsCoprime a b) (h : a * b = c ^ 3) :
    ∃ d : ℤ, a = d ^ 3 := by
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hab h
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨d, by simpa using hu.symm⟩
  · refine ⟨-d, ?_⟩
    simp only [Units.val_neg, Units.val_one, mul_neg_one] at hu
    linear_combination -hu

private lemma int_cubes_of_triple {a b c u : ℤ}
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h : a * b * c = u ^ 3) :
    ∃ x y z : ℤ, a = x ^ 3 ∧ b = y ^ 3 ∧ c = z ^ 3 := by
  obtain ⟨x, hx⟩ := int_cube_of_coprime_mul (c := u) (hab.mul_right hac) (by linear_combination h)
  obtain ⟨y, hy⟩ := int_cube_of_coprime_mul (c := u) (hab.symm.mul_right hbc) (by linear_combination h)
  obtain ⟨z, hz⟩ := int_cube_of_coprime_mul (c := u) (hac.symm.mul_right hbc.symm) (by linear_combination h)
  exact ⟨x, y, z, hx, hy, hz⟩

private lemma int_cubes_of_two_mul_triple {a b c u : ℤ}
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (ha_odd : ¬ (2 : ℤ) ∣ a) (h : a * b * c = 2 * u ^ 3) :
    ∃ x y z : ℤ, a = x ^ 3 ∧ ((b = 2 * z ^ 3 ∧ c = y ^ 3) ∨ (b = y ^ 3 ∧ c = 2 * z ^ 3)) := by
  have h2_abc : (2 : ℤ) ∣ a * (b * c) := ⟨u ^ 3, by linear_combination h⟩
  have h2_bc : (2 : ℤ) ∣ b * c := (Int.prime_two.dvd_or_dvd h2_abc).resolve_left ha_odd
  rcases Int.prime_two.dvd_or_dvd h2_bc with ⟨b', hb'⟩ | ⟨c', hc'⟩
  · have hEq : a * b' * c = u ^ 3 := by
      have h2 : 2 * (a * b' * c) = 2 * u ^ 3 := by rw [hb'] at h; linear_combination h
      linarith
    have hab' : IsCoprime a b' := IsCoprime.of_mul_right_right (hb' ▸ hab)
    have hb'c : IsCoprime b' c := IsCoprime.of_mul_left_right (hb' ▸ hbc)
    obtain ⟨x, z, y, hx, hz, hy⟩ := int_cubes_of_triple hab' hac hb'c hEq
    exact ⟨x, y, z, hx, Or.inl ⟨by rw [hb', hz], hy⟩⟩
  · have hEq : a * b * c' = u ^ 3 := by
      have h2 : 2 * (a * b * c') = 2 * u ^ 3 := by rw [hc'] at h; linear_combination h
      linarith
    have hac' : IsCoprime a c' := IsCoprime.of_mul_right_right (hc' ▸ hac)
    have hbc' : IsCoprime b c' := IsCoprime.of_mul_right_right (hc' ▸ hbc)
    obtain ⟨x, y, z, hx, hy, hz⟩ := int_cubes_of_triple hab hac' hbc' hEq
    exact ⟨x, y, z, hx, Or.inr ⟨hy, by rw [hc', hz]⟩⟩

private lemma int_cube_inj {x y : ℤ} (h : x ^ 3 = y ^ 3) : x = y := by
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y)]
    have hx : x = 0 := by nlinarith [sq_nonneg (2 * x + y)]
    omega

private lemma zmod2_cubic_sum (a b : ZMod 2) (h : a ^ 3 + b ^ 3 = 0) : a = b := by
  revert a b; decide

private lemma zmod2_xy_par (x y : ZMod 2)
    (h : x * (x ^ 2 - 9 * y ^ 2) + 3 * y * (x ^ 2 - y ^ 2) = 1) : x + y = 1 := by
  revert x y; decide

private lemma int_emod2_eq_of_zmod2 {a b : ℤ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    a % 2 = b % 2 := by
  have hd : ((2 : ℕ) : ℤ) ∣ a - b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2).mp (by push_cast; exact sub_eq_zero.mpr h)
  norm_num at hd
  omega

private lemma parity_cubic_xy {p q x y : ℤ} (hpar : (p + q) % 2 = 1)
    (hp : p = x * (x ^ 2 - 9 * y ^ 2)) (hq : q = 3 * y * (x ^ 2 - y ^ 2)) :
    (x + y) % 2 = 1 := by
  have h1 : ((p + q : ℤ) : ZMod 2) = 1 := by
    have hd : ((2 : ℕ) : ℤ) ∣ (p + q) - 1 := by norm_num; omega
    have hz : (((p + q - 1 : ℤ) : ZMod 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
    rw [Int.cast_sub, Int.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hsum : p + q = x * (x ^ 2 - 9 * y ^ 2) + 3 * y * (x ^ 2 - y ^ 2) := by
    linear_combination hp + hq
  have hz := congrArg (Int.cast : ℤ → ZMod 2) hsum
  rw [h1] at hz
  push_cast at hz
  have hxy : ((x + y : ℤ) : ZMod 2) = (1 : ℤ) := by
    push_cast
    exact zmod2_xy_par (x : ZMod 2) (y : ZMod 2) hz.symm
  exact int_emod2_eq_of_zmod2 hxy

private lemma natAbs_le_sq (x : ℤ) : (x.natAbs : ℤ) ≤ x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Int.natAbs_of_nonneg h]; nlinarith
  · have hneg : (x.natAbs : ℤ) = -x := by
      rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
    rw [hneg]; nlinarith

private lemma natAbs_le_cube (n : ℕ) : (n : ℤ) ≤ (n : ℤ) ^ 3 := by
  exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) n

-- Part 2: Eisenstein integers ℤ[ω] with ω² + ω + 1 = 0

private structure Eis where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Eis

private lemma mk_ext {z w : Eis} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

private def zero : Eis := ⟨0, 0⟩
private def one : Eis := ⟨1, 0⟩
private def add (z w : Eis) : Eis := ⟨z.re + w.re, z.im + w.im⟩
private def neg (z : Eis) : Eis := ⟨-z.re, -z.im⟩
private def sub (z w : Eis) : Eis := ⟨z.re - w.re, z.im - w.im⟩
private def mul (z w : Eis) : Eis :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩
private def conj (z : Eis) : Eis := ⟨z.re - z.im, -z.im⟩
private def normZ (z : Eis) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

private instance : Zero Eis := ⟨zero⟩
private instance : One Eis := ⟨one⟩
private instance : Add Eis := ⟨add⟩
private instance : Neg Eis := ⟨neg⟩
private instance : Sub Eis := ⟨sub⟩
private instance : Mul Eis := ⟨mul⟩

@[simp] private lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] private lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] private lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] private lemma add_re (z w : Eis) : (z + w).re = z.re + w.re := rfl
@[simp] private lemma add_im (z w : Eis) : (z + w).im = z.im + w.im := rfl
@[simp] private lemma neg_re (z : Eis) : (-z).re = -z.re := rfl
@[simp] private lemma neg_im (z : Eis) : (-z).im = -z.im := rfl
@[simp] private lemma sub_re (z w : Eis) : (z - w).re = z.re - w.re := rfl
@[simp] private lemma sub_im (z w : Eis) : (z - w).im = z.im - w.im := rfl
@[simp] private lemma mul_re (z w : Eis) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] private lemma mul_im (z w : Eis) :
    (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl

private instance : CommRing Eis where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply mk_ext <;> simp <;> ring
  zero_add a := by apply mk_ext <;> simp
  add_zero a := by apply mk_ext <;> simp
  add_comm a b := by apply mk_ext <;> simp <;> ring
  neg_add_cancel a := by apply mk_ext <;> simp
  sub_eq_add_neg a b := by apply mk_ext <;> simp <;> ring
  mul_assoc a b c := by apply mk_ext <;> simp <;> ring
  one_mul a := by apply mk_ext <;> simp
  mul_one a := by apply mk_ext <;> simp
  mul_comm a b := by apply mk_ext <;> simp <;> ring
  left_distrib a b c := by apply mk_ext <;> simp <;> ring
  right_distrib a b c := by apply mk_ext <;> simp <;> ring
  zero_mul a := by apply mk_ext <;> simp
  mul_zero a := by apply mk_ext <;> simp

private lemma normZ_nonneg (z : Eis) : 0 ≤ normZ z := by
  unfold normZ
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

private lemma normZ_eq_zero {z : Eis} : normZ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normZ at h
    have h1 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by linarith
    have h2 : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have h3 : z.re = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    apply mk_ext <;> assumption
  · rintro rfl; rfl

private lemma normZ_pos {z : Eis} (hz : z ≠ 0) : 0 < normZ z :=
  lt_of_le_of_ne (normZ_nonneg z) (fun h => hz (normZ_eq_zero.mp h.symm))

private lemma normZ_mul (z w : Eis) : normZ (z * w) = normZ z * normZ w := by
  unfold normZ
  simp only [mul_re, mul_im]
  ring

private lemma normZ_conj (z : Eis) : normZ (conj z) = normZ z := by
  unfold normZ conj
  ring

private lemma mul_conj (z : Eis) : z * conj z = ⟨normZ z, 0⟩ := by
  apply mk_ext
  · simp [conj, normZ]; ring
  · simp [conj]; ring

private def norm (z : Eis) : ℕ := (normZ z).toNat

private lemma norm_cast (z : Eis) : (norm z : ℤ) = normZ z :=
  Int.toNat_of_nonneg (normZ_nonneg z)

private lemma norm_mul (z w : Eis) : norm (z * w) = norm z * norm w := by
  have h : ((norm (z * w) : ℤ)) = ((norm z * norm w : ℕ) : ℤ) := by
    push_cast
    rw [norm_cast, norm_cast, norm_cast, normZ_mul]
  exact_mod_cast h

private def roundDiv (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

private lemma roundDiv_spec (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (2 * (a - b * roundDiv a b)) ^ 2 ≤ b ^ 2 := by
  unfold roundDiv
  have h2b : 0 < 2 * b := by omega
  have hmod_ge : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
  have hdiv : 2 * b * ((2 * a + b) / (2 * b)) + (2 * a + b) % (2 * b) = 2 * a + b :=
    Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  have hdiff : 2 * (a - b * ((2 * a + b) / (2 * b))) = (2 * a + b) % (2 * b) - b := by linarith
  rw [hdiff]
  nlinarith

private def divEis (z w : Eis) : Eis :=
  if w = 0 then 0
  else
    let p := z * conj w
    let N := normZ w
    ⟨roundDiv p.re N, roundDiv p.im N⟩

private def modEis (z w : Eis) : Eis := z - w * divEis z w

private lemma norm_modEis_lt (z : Eis) {w : Eis} (hw : w ≠ 0) :
    norm (modEis z w) < norm w := by
  have hN : 0 < normZ w := normZ_pos hw
  set N := normZ w
  set p := z * conj w
  set q := divEis z w
  have hq : q = ⟨roundDiv p.re N, roundDiv p.im N⟩ := by
    simp [q, divEis, hw, p, N]
  have hmul : modEis z w * conj w = p - q * ⟨N, 0⟩ := by
    calc modEis z w * conj w = z * conj w - q * (w * conj w) := by unfold modEis; ring
      _ = p - q * ⟨N, 0⟩ := by rw [mul_conj]
  set d1 := p.re - N * roundDiv p.re N
  set d2 := p.im - N * roundDiv p.im N
  have hdiff_eq : p - q * ⟨N, 0⟩ = ⟨d1, d2⟩ := by
    apply mk_ext <;> simp [hq, d1, d2] <;> ring
  have h1 : (2 * d1) ^ 2 ≤ N ^ 2 := roundDiv_spec p.re hN
  have h2 : (2 * d2) ^ 2 ≤ N ^ 2 := roundDiv_spec p.im hN
  have hbound : normZ (p - q * ⟨N, 0⟩) < N ^ 2 := by
    rw [hdiff_eq]
    unfold normZ
    have h4 : 2 * ((2 * d1) ^ 2 - (2 * d1) * (2 * d2) + (2 * d2) ^ 2) =
        3 * ((2 * d1) ^ 2 + (2 * d2) ^ 2) - (2 * d1 + 2 * d2) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * d1 + 2 * d2)]
  have hnorm : normZ (modEis z w) * N < N * N := by
    have := congrArg normZ hmul
    rw [normZ_mul, normZ_conj] at this
    nlinarith
  have hlt : normZ (modEis z w) < normZ w := by nlinarith
  have hlt' : (norm (modEis z w) : ℤ) < (norm w : ℤ) := by
    rw [norm_cast, norm_cast]; exact hlt
  exact_mod_cast hlt'

private instance : Nontrivial Eis :=
  ⟨⟨0, 1, by intro h; have := congrArg Eis.re h; simp at this⟩⟩

private instance : EuclideanDomain Eis where
  quotient := divEis
  quotient_zero a := by simp [divEis]
  remainder := modEis
  quotient_mul_add_remainder_eq a b := by
    unfold modEis
    ring
  r a b := norm a < norm b
  r_wellFounded := InvImage.wf norm wellFounded_lt
  remainder_lt a b hb := norm_modEis_lt a hb
  mul_left_not_lt a b hb := by
    simp only [not_lt]
    have h1 : 1 ≤ norm b := by
      have := normZ_pos hb
      have := norm_cast b
      omega
    rw [norm_mul]
    exact Nat.le_mul_of_pos_right (norm a) (by omega)

private lemma cube_eq (r s : ℤ) :
    (⟨r, s⟩ : Eis) ^ 3 = ⟨r ^ 3 - 3 * r * s ^ 2 + s ^ 3, 3 * r ^ 2 * s - 3 * r * s ^ 2⟩ := by
  rw [pow_succ, pow_succ, pow_one]
  apply mk_ext <;> simp <;> ring

private lemma unit_cases (u : Eisˣ) :
    u.val = ⟨1, 0⟩ ∨ u.val = ⟨-1, 0⟩ ∨ u.val = ⟨0, 1⟩ ∨ u.val = ⟨0, -1⟩ ∨
    u.val = ⟨1, 1⟩ ∨ u.val = ⟨-1, -1⟩ := by
  have h1 : normZ u.val * normZ u.inv = 1 := by
    rw [← normZ_mul, u.val_inv]
    rfl
  have hnn1 : 0 ≤ normZ u.val := normZ_nonneg u.val
  have hnn2 : 0 ≤ normZ u.inv := normZ_nonneg u.inv
  have hpos2 : 1 ≤ normZ u.inv := by
    by_contra h
    have hz : normZ u.inv = 0 := by omega
    rw [hz, mul_zero] at h1
    omega
  have hnorm : normZ u.val = 1 := by nlinarith
  set a := u.val.re
  set b := u.val.im
  have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by
    unfold normZ at hnorm
    linarith
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
    have hlo : -1 ≤ b := by nlinarith
    have hhi : b ≤ 1 := by nlinarith
    omega
  rcases hb with hb | hb | hb
  · have ha : a = -1 ∨ a = 0 := by
      have hsq : (2 * a + 1) ^ 2 = 1 := by rw [hb] at h4; linarith
      have hfac : (2 * a + 1 - 1) * (2 * a + 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> omega
    rcases ha with ha | ha
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by apply mk_ext <;> simp [a, b, ha, hb])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by apply mk_ext <;> simp [a, b, ha, hb]))))
  · have ha : a = 1 ∨ a = -1 := by
      have hsq : a ^ 2 = 1 := by rw [hb] at h4; linarith
      have hfac : (a - 1) * (a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> omega
    rcases ha with ha | ha
    · exact Or.inl (by apply mk_ext <;> simp [a, b, ha, hb])
    · exact Or.inr (Or.inl (by apply mk_ext <;> simp [a, b, ha, hb]))
  · have ha : a = 0 ∨ a = 1 := by
      have hsq : (2 * a - 1) ^ 2 = 1 := by rw [hb] at h4; linarith
      have hfac : (2 * a - 1 - 1) * (2 * a - 1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> omega
    rcases ha with ha | ha
    · exact Or.inr (Or.inr (Or.inl (by apply mk_ext <;> simp [a, b, ha, hb])))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by apply mk_ext <;> simp [a, b, ha, hb])))))

private lemma sq_add_three_sq_eq_cube {x y v : ℤ}
    (hcop : IsCoprime x y) (hpar : (x + y) % 2 = 1) (h3x : ¬ (3 : ℤ) ∣ x)
    (heq : x ^ 2 + 3 * y ^ 2 = v ^ 3) :
    ∃ A B : ℤ, (A + B) % 2 = 0 ∧
      8 * x = A * (A ^ 2 - 9 * B ^ 2) ∧
      8 * y = 3 * B * (A ^ 2 - B ^ 2) ∧
      4 * v = A ^ 2 + 3 * B ^ 2 := by
  set α : Eis := ⟨x + y, 2 * y⟩
  set β : Eis := conj α
  have hβ : β = ⟨x - y, -2 * y⟩ := by
    apply mk_ext
    · change (x + y) - 2 * y = x - y; ring
    · change -(2 * y) = -2 * y; ring
  have hnv : normZ α = v ^ 3 := by
    unfold normZ
    simp only [α]
    linear_combination heq
  have hprod : α * β = (⟨v, 0⟩ : Eis) ^ 3 := by
    rw [mul_conj, hnv, cube_eq]
    apply mk_ext <;> simp
  have hcop2 : IsCoprime α ⟨2, 0⟩ := by
    set k := (x + y - 1) / 2
    have hk : x + y = 2 * k + 1 := by omega
    refine ⟨1, ⟨-k, -y⟩, ?_⟩
    apply mk_ext <;> simp [α, hk] <;> ring
  have hcop3 : IsCoprime α ⟨1, 2⟩ := by
    have h3cop : IsCoprime x 3 :=
      (Int.prime_three.coprime_iff_not_dvd.mpr h3x).symm
    obtain ⟨r, s, hrs⟩ := h3cop
    refine ⟨⟨r, 0⟩, ⟨-r * y - s, -2 * s⟩, ?_⟩
    apply mk_ext
    · simp only [mul_re, add_re, one_re, α]; linear_combination hrs
    · simp only [mul_im, add_im, one_im, α]; ring
  have hcop23 : IsCoprime α (⟨2, 0⟩ * ⟨1, 2⟩) := hcop2.mul_right hcop3
  have h23_comb : ∃ u₁ v₁ : Eis, u₁ * α + v₁ * β = ⟨2, 0⟩ * ⟨1, 2⟩ := by
    obtain ⟨s, t, hst⟩ := hcop
    refine ⟨⟨s + t, 2 * s⟩, ⟨s - t, 2 * s⟩, ?_⟩
    apply mk_ext
    · simp only [add_re, mul_re, α, hβ]; linear_combination 2 * hst
    · simp only [add_im, mul_im, α, hβ]; linear_combination 4 * hst
  have hcop_αβ : IsCoprime α β := by
    obtain ⟨u₁, v₁, h1⟩ := h23_comb
    obtain ⟨u₂, v₂, h2⟩ := hcop23
    refine ⟨u₂ + v₂ * u₁, v₂ * v₁, ?_⟩
    linear_combination h2 + v₂ * h1
  obtain ⟨γ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop_αβ hprod
  have hγ3_im_even : (γ ^ 3).im % 2 = 0 := by
    have hcube := cube_eq γ.re γ.im
    rw [show (⟨γ.re, γ.im⟩ : Eis) = γ from rfl] at hcube
    rw [hcube]
    set t := γ.re * γ.im * (γ.re - γ.im)
    have ht_even : t % 2 = 0 := by
      have : γ.re % 2 = 0 ∨ γ.im % 2 = 0 ∨ (γ.re - γ.im) % 2 = 0 := by omega
      rcases this with h | h | h
      · exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _) _)
      · exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h) _) _)
      · exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h) _)
    have hEq : 3 * γ.re ^ 2 * γ.im - 3 * γ.re * γ.im ^ 2 = 3 * t := by dsimp [t]; ring
    rw [hEq]
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ht_even) 3)
  have hα_re_odd : α.re % 2 = 1 := hpar
  have hα_im_even : α.im % 2 = 0 := by simp [α]
  have hγ3_re_odd : (γ ^ 3).re % 2 = 1 := by
    by_contra h
    have hev : (γ ^ 3).re % 2 = 0 := by omega
    have hre := congrArg Eis.re hu
    simp only [mul_re] at hre
    have : α.re % 2 = 0 := by
      rw [← hre]
      have h1 : 2 ∣ (γ ^ 3).re := Int.dvd_of_emod_eq_zero hev
      have h2 : 2 ∣ (γ ^ 3).im := Int.dvd_of_emod_eq_zero hγ3_im_even
      exact Int.emod_eq_zero_of_dvd (dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _))
    omega
  have hex_cube : ∃ γ' : Eis, α = γ' ^ 3 := by
    rcases unit_cases u with h | h | h | h | h | h
    · exact ⟨γ, by rw [← hu, h]; apply mk_ext <;> simp⟩
    · refine ⟨-γ, ?_⟩
      rw [← hu, h]
      apply mk_ext <;> simp [pow_succ]
    · exfalso
      have him := congrArg Eis.im hu
      rw [h] at him; simp only [mul_im] at him; omega
    · exfalso
      have him := congrArg Eis.im hu
      rw [h] at him; simp only [mul_im] at him; omega
    · exfalso
      have him := congrArg Eis.im hu
      rw [h] at him; simp only [mul_im] at him; omega
    · exfalso
      have him := congrArg Eis.im hu
      rw [h] at him; simp only [mul_im] at him; omega
  obtain ⟨⟨r, s⟩, hα_eq⟩ := hex_cube
  rw [cube_eq] at hα_eq
  have hre : x + y = r ^ 3 - 3 * r * s ^ 2 + s ^ 3 := congrArg Eis.re hα_eq
  have him : 2 * y = 3 * r ^ 2 * s - 3 * r * s ^ 2 := congrArg Eis.im hα_eq
  have hv_cube : v ^ 3 = (r ^ 2 - r * s + s ^ 2) ^ 3 := by
    have hng : normZ α = (r ^ 2 - r * s + s ^ 2) ^ 3 := by
      rw [hα_eq]
      unfold normZ
      ring
    linarith
  have hv : v = r ^ 2 - r * s + s ^ 2 := int_cube_inj hv_cube
  refine ⟨2 * r - s, s, by omega, ?_, ?_, ?_⟩
  · linear_combination 8 * hre - 4 * him
  · linear_combination 4 * him
  · linear_combination 4 * hv

end Eis

-- Part 3: Euler's infinite descent on a³ + b³ = 2 c³ (modularized into 3 descent steps)

private def HasSol (n : ℕ) : Prop :=
  ∃ a b c : ℤ, c.natAbs = n ∧ a ^ 3 + b ^ 3 = 2 * c ^ 3 ∧ a ≠ b ∧ a + b ≠ 0

private lemma descent_case2 {p q c : ℤ}
    (hp_ne : p ≠ 0) (hq_ne : q ≠ 0) (hpq_par : (p + q) % 2 = 1)
    (hpq_cop : IsCoprime p q) (hcpq : p * (p ^ 2 + 3 * q ^ 2) = c ^ 3)
    (h3p : (3 : ℤ) ∣ p) :
    ∃ m < c.natAbs, HasSol m := by
  obtain ⟨k, rfl⟩ := h3p
  have hk_ne : k ≠ 0 := by intro h; subst h; exact hp_ne rfl
  have h3q : ¬ (3 : ℤ) ∣ q := by
    intro h3q
    obtain ⟨u, v, huv⟩ := hpq_cop
    have h31 : (3 : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right ⟨k, rfl⟩ u) (dvd_mul_of_dvd_right h3q v)
    omega
  have hqk_cop : IsCoprime q k := (IsCoprime.of_mul_left_right hpq_cop).symm
  have hqk_par : (q + k) % 2 = 1 := by omega
  have hck : (9 * k) * (q ^ 2 + 3 * k ^ 2) = c ^ 3 := by linear_combination hcpq
  have hcop_9k : IsCoprime (9 * k) (q ^ 2 + 3 * k ^ 2) := by
    have h3_cop : IsCoprime (3 : ℤ) (q ^ 2 + 3 * k ^ 2) := by
      have hq3 : IsCoprime (3 : ℤ) q := Int.prime_three.coprime_iff_not_dvd.mpr h3q
      obtain ⟨u, v, huv⟩ := hq3.pow_right (n := 2)
      refine ⟨u - v * k ^ 2, v, ?_⟩
      linear_combination huv
    have hk_cop : IsCoprime k (q ^ 2 + 3 * k ^ 2) := by
      obtain ⟨u, v, huv⟩ := hqk_cop.symm.pow_right (n := 2)
      refine ⟨u - 3 * v * k, v, ?_⟩
      linear_combination huv
    have h9_cop : IsCoprime (9 : ℤ) (q ^ 2 + 3 * k ^ 2) := by
      rw [show (9 : ℤ) = 3 * 3 by norm_num]
      exact h3_cop.mul_left h3_cop
    exact h9_cop.mul_left hk_cop
  obtain ⟨u, hu⟩ := int_cube_of_coprime_mul (c := c) hcop_9k hck
  obtain ⟨v, hv⟩ := int_cube_of_coprime_mul (c := c) hcop_9k.symm (by linear_combination hck)
  have h3u : (3 : ℤ) ∣ u := by
    have h3u3 : (3 : ℤ) ∣ u ^ 3 := ⟨3 * k, by linarith⟩
    exact Int.prime_three.dvd_of_dvd_pow h3u3
  obtain ⟨w, rfl⟩ := h3u
  have hk_w : k = 3 * w ^ 3 := by linarith
  have hw_ne : w ≠ 0 := by intro h; subst h; simp at hk_w; exact hk_ne hk_w
  have hv_pos : 0 < v := by
    have hv3 : 0 < v ^ 3 := by rw [← hv]; nlinarith only [sq_pos_of_ne_zero hq_ne, sq_nonneg k]
    by_contra hvle
    have : v ^ 3 ≤ 0 := by nlinarith only [hvle, sq_nonneg v]
    omega
  have hc_eq : c = 3 * w * v := by
    apply int_cube_inj
    calc c ^ 3 = (9 * k) * (q ^ 2 + 3 * k ^ 2) := hck.symm
      _ = (3 * w) ^ 3 * v ^ 3 := by rw [hu, hv]
      _ = (3 * w * v) ^ 3 := by ring
  have hc_ge : 3 * v ≤ (c.natAbs : ℤ) := by
    have hw1 : 1 ≤ (w.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hw_ne
    have hca : (c.natAbs : ℤ) = 3 * (w.natAbs : ℤ) * v := by
      rw [hc_eq, Int.natAbs_mul, Int.natAbs_mul]
      have hva : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg (by omega)
      simp only [Nat.cast_mul]
      rw [show ((3 : ℤ).natAbs : ℤ) = 3 by rfl, hva]
    nlinarith only [hw1, hv_pos, hca]
  obtain ⟨A, B, hAB_par, h8q, h8k, h4v⟩ := Eis.sq_add_three_sq_eq_cube hqk_cop hqk_par h3q hv
  by_cases hA_even : A % 2 = 0
  · -- Subcase 2a: A = 2x, B = 2y
    set x := A / 2
    set y := B / 2
    have hA : A = 2 * x := by omega
    have hB : B = 2 * y := by omega
    have hq_xy : q = x * (x ^ 2 - 9 * y ^ 2) := by rw [hA, hB] at h8q; linarith
    have hk_xy : k = 3 * y * (x ^ 2 - y ^ 2) := by rw [hA, hB] at h8k; linarith
    have hv_xy : v = x ^ 2 + 3 * y ^ 2 := by rw [hA, hB] at h4v; linarith
    have hx_ne : x ≠ 0 := by intro h; rw [h] at hq_xy; simp at hq_xy; exact hq_ne hq_xy
    have hy_ne : y ≠ 0 := by intro h; rw [h] at hk_xy; simp at hk_xy; exact hk_ne hk_xy
    have hxy_par : (x + y) % 2 = 1 := parity_cubic_xy hqk_par hq_xy hk_xy
    have hxy_cop : IsCoprime x y := by
      have h1 : x ∣ q := ⟨x ^ 2 - 9 * y ^ 2, hq_xy⟩
      have h2 : y ∣ k := ⟨3 * (x ^ 2 - y ^ 2), by linear_combination hk_xy⟩
      obtain ⟨r1, s1, hrs⟩ := hqk_cop
      obtain ⟨tq, htq⟩ := h1
      obtain ⟨tk, htk⟩ := h2
      refine ⟨r1 * tq, s1 * tk, ?_⟩
      linear_combination hrs - r1 * htq - s1 * htk
    have htrip : y * (x - y) * (x + y) = w ^ 3 := by
      have h3 : 3 * (y * (x - y) * (x + y)) = 3 * w ^ 3 := by linear_combination hk_xy.symm.trans hk_w
      linarith only [h3]
    have hcop_y_sub : IsCoprime y (x - y) := by
      obtain ⟨u1, v1, h1⟩ := hxy_cop
      exact ⟨u1 + v1, u1, by linear_combination h1⟩
    have hcop_y_add : IsCoprime y (x + y) := by
      obtain ⟨u1, v1, h1⟩ := hxy_cop
      exact ⟨v1 - u1, u1, by linear_combination h1⟩
    have hcop_sub_add : IsCoprime (x - y) (x + y) := by
      obtain ⟨u1, v1, h1⟩ := hxy_cop
      have h2_sub : IsCoprime (2 : ℤ) (x - y) := ⟨-(x - y - 1) / 2, 1, by omega⟩
      obtain ⟨u2, v2, h2⟩ := h2_sub
      refine ⟨u2 * (u1 - v1) + v2, u2 * (u1 + v1), ?_⟩
      linear_combination h2 + u2 * (2 * h1)
    obtain ⟨Y, U, V, hY, hU, hV⟩ := int_cubes_of_triple hcop_y_sub hcop_y_add hcop_sub_add htrip
    have hnew : V ^ 3 + (-U) ^ 3 = 2 * Y ^ 3 := by
      rw [← hV, show (-U) ^ 3 = -(U ^ 3) by ring, ← hU, ← hY]; ring
    have hnew_ne : V ≠ -U := by
      intro h
      have h3 : V ^ 3 + U ^ 3 = 0 := by rw [h]; ring
      rw [← hV, ← hU] at h3
      exact hx_ne (by linarith)
    have hnew_sum : V + -U ≠ 0 := by
      intro h
      have hVU : V = U := by omega
      have h3 : V ^ 3 - U ^ 3 = 0 := by rw [hVU]; ring
      rw [← hV, ← hU] at h3
      exact hy_ne (by linarith)
    have hlt : Y.natAbs < c.natAbs := by
      have hY3 := natAbs_le_cube Y.natAbs
      have hy_abs : (Y.natAbs : ℤ) ^ 3 = (y.natAbs : ℤ) := by
        have := congrArg Int.natAbs hY
        rw [Int.natAbs_pow] at this
        exact_mod_cast this.symm
      have hy_sq := natAbs_le_sq y
      have hx2 : 1 ≤ x ^ 2 := by have := sq_pos_of_ne_zero hx_ne; omega
      have : (Y.natAbs : ℤ) < (c.natAbs : ℤ) := by nlinarith only [hY3, hy_abs, hy_sq, hx2, hv_xy, hc_ge, hv_pos]
      exact_mod_cast this
    exact ⟨Y.natAbs, hlt, V, -U, Y, rfl, hnew, hnew_ne, hnew_sum⟩
  · -- Subcase 2b: A and B both odd
    have hA_odd : A % 2 = 1 := by omega
    have hB_odd : B % 2 = 1 := by omega
    have hAB_cop : IsCoprime A B := by
      have hA_dvd : A ∣ 8 * q := ⟨A ^ 2 - 9 * B ^ 2, h8q⟩
      have hB_dvd : B ∣ 8 * k := ⟨3 * (A ^ 2 - B ^ 2), by linear_combination h8k⟩
      have h2A : IsCoprime (2 : ℤ) A := ⟨-(A - 1) / 2, 1, by omega⟩
      have h8A : IsCoprime (8 : ℤ) A := by
        rw [show (8 : ℤ) = 2 ^ 3 by norm_num]; exact h2A.pow_left
      have h2B : IsCoprime (2 : ℤ) B := ⟨-(B - 1) / 2, 1, by omega⟩
      have h8B : IsCoprime (8 : ℤ) B := by
        rw [show (8 : ℤ) = 2 ^ 3 by norm_num]; exact h2B.pow_left
      have hAq : A ∣ q := h8A.symm.dvd_of_dvd_mul_left hA_dvd
      have hBk : B ∣ k := h8B.symm.dvd_of_dvd_mul_left hB_dvd
      obtain ⟨r1, s1, hrs⟩ := hqk_cop
      obtain ⟨tq, htq⟩ := hAq
      obtain ⟨tk, htk⟩ := hBk
      refine ⟨r1 * tq, s1 * tk, ?_⟩
      linear_combination hrs - r1 * htq - s1 * htk
    set f1 := (A - B) / 2
    set f2 := (A + B) / 2
    have hf_sub : f2 - f1 = B := by omega
    have hf_add : f2 + f1 = A := by omega
    have htrip : B * f1 * f2 = 2 * w ^ 3 := by
      have h1 : 4 * (B * f1 * f2) = B * (A ^ 2 - B ^ 2) := by
        rw [← hf_sub, ← hf_add]; ring
      linarith
    have hcop_f12 : IsCoprime f1 f2 := by
      obtain ⟨u1, v1, h1⟩ := hAB_cop
      exact ⟨u1 - v1, u1 + v1, by rw [← hf_add, ← hf_sub] at h1; linear_combination h1⟩
    have hcop_Bf1 : IsCoprime B f1 := by
      obtain ⟨u1, v1, h1⟩ := hcop_f12
      exact ⟨v1, u1 + v1, by rw [← hf_sub]; linear_combination h1⟩
    have hcop_Bf2 : IsCoprime B f2 := by
      obtain ⟨u1, v1, h1⟩ := hcop_f12
      exact ⟨-u1, u1 + v1, by rw [← hf_sub]; linear_combination h1⟩
    have hB_not2 : ¬ (2 : ℤ) ∣ B := by omega
    obtain ⟨Y, U, Z, hY, hcases⟩ :=
      int_cubes_of_two_mul_triple hcop_Bf1 hcop_Bf2 hcop_f12 hB_not2 htrip
    have hZ_lt : ∀ (s : ℤ), 4 * Z ^ 3 = A + s * B → (s = 1 ∨ s = -1) → Z.natAbs < c.natAbs := by
      intro s hZs hs
      have hZ3 := natAbs_le_cube Z.natAbs
      have habs : 4 * (Z.natAbs : ℤ) ^ 3 = ((A + s * B).natAbs : ℤ) := by
        have := congrArg Int.natAbs hZs
        rw [Int.natAbs_mul, Int.natAbs_pow] at this
        have h4 : (4 : ℤ).natAbs = 4 := rfl
        have h4' : 4 * Z.natAbs ^ 3 = (A + s * B).natAbs := by simpa [h4] using this
        exact_mod_cast h4'
      have hle : ((A + s * B).natAbs : ℤ) ≤ (A.natAbs : ℤ) + (B.natAbs : ℤ) := by
        rcases hs with rfl | rfl
        · exact_mod_cast (by simpa using Int.natAbs_add_le A B : (A + 1 * B).natAbs ≤ A.natAbs + B.natAbs)
        · have h1 := Int.natAbs_add_le A (-B)
          rw [Int.natAbs_neg] at h1
          exact_mod_cast (by simpa [sub_eq_add_neg] using h1 :
            (A + (-1) * B).natAbs ≤ A.natAbs + B.natAbs)
      have hA2 := natAbs_le_sq A
      have hB2 := natAbs_le_sq B
      have : (Z.natAbs : ℤ) < (c.natAbs : ℤ) := by
        nlinarith only [hZ3, habs, hle, hA2, hB2, h4v, hc_ge, hv_pos, sq_nonneg B]
      exact_mod_cast this
    have hA_ne_3B : A ≠ 3 * B ∧ A ≠ -3 * B := by
      constructor
      · intro h
        have hq0 : 8 * q = 0 := by rw [h] at h8q; linear_combination h8q
        exact hq_ne (by omega)
      · intro h
        have hq0 : 8 * q = 0 := by rw [h] at h8q; linear_combination h8q
        exact hq_ne (by omega)
    rcases hcases with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
    · have hnew : U ^ 3 + (-Y) ^ 3 = 2 * Z ^ 3 := by
        rw [← hf2, show (-Y) ^ 3 = -(Y ^ 3) by ring, ← hY, ← hf1]; linarith only [hf_sub]
      have hnew_ne : U ≠ -Y := by
        intro h
        have h3 : U ^ 3 + Y ^ 3 = 0 := by rw [h]; ring
        rw [← hf2, ← hY] at h3
        exact hA_ne_3B.2 (by omega)
      have hnew_sum : U + -Y ≠ 0 := by
        intro h
        have hUY : U = Y := by omega
        have h3 : U ^ 3 - Y ^ 3 = 0 := by rw [hUY]; ring
        rw [← hf2, ← hY] at h3
        have hf10 : f1 = 0 := by omega
        rw [hf10] at htrip; simp at htrip
        exact hw_ne htrip
      exact ⟨Z.natAbs, hZ_lt (-1) (by omega) (Or.inr rfl), U, -Y, Z, rfl, hnew, hnew_ne, hnew_sum⟩
    · have hnew : Y ^ 3 + U ^ 3 = 2 * Z ^ 3 := by
        rw [← hY, ← hf1, ← hf2]; linarith only [hf_sub]
      have hnew_ne : Y ≠ U := by
        intro h
        have h3 : Y ^ 3 - U ^ 3 = 0 := by rw [h]; ring
        rw [← hY, ← hf1] at h3
        exact hA_ne_3B.1 (by omega)
      have hnew_sum : Y + U ≠ 0 := by
        intro h
        have hYU : Y = -U := by omega
        have h3 : Y ^ 3 + U ^ 3 = 0 := by rw [hYU]; ring
        rw [← hY, ← hf1] at h3
        have hf20 : f2 = 0 := by omega
        rw [hf20] at htrip; simp at htrip
        exact hw_ne htrip
      exact ⟨Z.natAbs, hZ_lt 1 (by omega) (Or.inl rfl), Y, U, Z, rfl, hnew, hnew_ne, hnew_sum⟩

private lemma descent_case1 {p q c : ℤ}
    (hp_ne : p ≠ 0) (hq_ne : q ≠ 0) (hpq_par : (p + q) % 2 = 1)
    (hpq_cop : IsCoprime p q) (hcpq : p * (p ^ 2 + 3 * q ^ 2) = c ^ 3)
    (h3p : ¬ (3 : ℤ) ∣ p) :
    ∃ m < c.natAbs, HasSol m := by
  have hcop_p : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
    have h3p' : IsCoprime p 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3p).symm
    have h3q2 : IsCoprime p (3 * q ^ 2) := h3p'.mul_right (hpq_cop.pow_right (n := 2))
    obtain ⟨u1, v1, h1⟩ := h3q2
    refine ⟨u1 - v1 * p, v1, ?_⟩
    linear_combination h1
  obtain ⟨u, hu⟩ := int_cube_of_coprime_mul (c := c) hcop_p hcpq
  obtain ⟨v, hv⟩ := int_cube_of_coprime_mul (c := c) hcop_p.symm (by linear_combination hcpq)
  have hu_ne : u ≠ 0 := by intro h; subst h; simp at hu; exact hp_ne hu
  have hv_pos : 0 < v := by
    have hv3 : 0 < v ^ 3 := by rw [← hv]; nlinarith only [sq_pos_of_ne_zero hp_ne, sq_nonneg q]
    by_contra hvle
    have : v ^ 3 ≤ 0 := by nlinarith only [hvle, sq_nonneg v]
    omega
  have hc_eq : c = u * v := by
    apply int_cube_inj
    calc c ^ 3 = p * (p ^ 2 + 3 * q ^ 2) := hcpq.symm
      _ = u ^ 3 * v ^ 3 := by rw [hv, hu]
      _ = (u * v) ^ 3 := by ring
  have hc_ge : v ≤ (c.natAbs : ℤ) := by
    have hu1 : 1 ≤ (u.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hu_ne
    have hca : (c.natAbs : ℤ) = (u.natAbs : ℤ) * v := by
      rw [hc_eq, Int.natAbs_mul]
      have hva : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg (by omega)
      simp only [Nat.cast_mul]
      rw [hva]
    nlinarith only [hu1, hv_pos, hca]
  obtain ⟨A, B, hAB_par, h8p, h8q, h4v⟩ := Eis.sq_add_three_sq_eq_cube hpq_cop hpq_par h3p hv
  by_cases hA_even : A % 2 = 0
  · -- Subcase 1a: A = 2x, B = 2y
    set x := A / 2
    set y := B / 2
    have hA : A = 2 * x := by omega
    have hB : B = 2 * y := by omega
    have hp_xy : p = x * (x ^ 2 - 9 * y ^ 2) := by rw [hA, hB] at h8p; linarith
    have hq_xy : q = 3 * y * (x ^ 2 - y ^ 2) := by rw [hA, hB] at h8q; linarith
    have hv_xy : v = x ^ 2 + 3 * y ^ 2 := by rw [hA, hB] at h4v; linarith
    have hx_ne : x ≠ 0 := by intro h; rw [h] at hp_xy; simp at hp_xy; exact hp_ne hp_xy
    have hy_ne : y ≠ 0 := by intro h; rw [h] at hq_xy; simp at hq_xy; exact hq_ne hq_xy
    have h3x : ¬ (3 : ℤ) ∣ x := fun h => h3p (dvd_trans h ⟨x ^ 2 - 9 * y ^ 2, hp_xy⟩)
    have hxy_par : (x + y) % 2 = 1 := parity_cubic_xy hpq_par hp_xy hq_xy
    have hxy_cop : IsCoprime x y := by
      have h1 : x ∣ p := ⟨x ^ 2 - 9 * y ^ 2, hp_xy⟩
      have h2 : y ∣ q := ⟨3 * (x ^ 2 - y ^ 2), by linear_combination hq_xy⟩
      obtain ⟨r1, s1, hrs⟩ := hpq_cop
      obtain ⟨tp, htp⟩ := h1
      obtain ⟨tq, htq⟩ := h2
      refine ⟨r1 * tp, s1 * tq, ?_⟩
      linear_combination hrs - r1 * htp - s1 * htq
    have h3y_cop : IsCoprime x (3 * y) :=
      ((Int.prime_three.coprime_iff_not_dvd.mpr h3x).symm).mul_right hxy_cop
    have htrip : x * (x - 3 * y) * (x + 3 * y) = u ^ 3 := by
      linear_combination hp_xy.symm.trans hu
    have hcop_x_sub : IsCoprime x (x - 3 * y) := by
      obtain ⟨u1, v1, h1⟩ := h3y_cop
      exact ⟨u1 + v1, -v1, by linear_combination h1⟩
    have hcop_x_add : IsCoprime x (x + 3 * y) := by
      obtain ⟨u1, v1, h1⟩ := h3y_cop
      exact ⟨u1 - v1, v1, by linear_combination h1⟩
    have hcop_sub_add : IsCoprime (x - 3 * y) (x + 3 * y) := by
      obtain ⟨u1, v1, h1⟩ := h3y_cop
      have h2_sub : IsCoprime (2 : ℤ) (x - 3 * y) := ⟨-(x - 3 * y - 1) / 2, 1, by omega⟩
      obtain ⟨u2, v2, h2⟩ := h2_sub
      refine ⟨u2 * (u1 - v1) + v2, u2 * (u1 + v1), ?_⟩
      linear_combination h2 + u2 * (2 * h1)
    obtain ⟨X, Y, Z, hX, hY, hZ⟩ :=
      int_cubes_of_triple hcop_x_sub hcop_x_add hcop_sub_add htrip
    have hnew : Y ^ 3 + Z ^ 3 = 2 * X ^ 3 := by rw [← hY, ← hZ, ← hX]; ring
    have hnew_ne : Y ≠ Z := by
      intro h
      have h3 : Z ^ 3 - Y ^ 3 = 0 := by rw [h]; ring
      rw [← hZ, ← hY] at h3
      exact hy_ne (by linarith)
    have hnew_sum : Y + Z ≠ 0 := by
      intro h
      have hYZ : Y = -Z := by omega
      have h3 : Y ^ 3 + Z ^ 3 = 0 := by rw [hYZ]; ring
      rw [← hY, ← hZ] at h3
      exact hx_ne (by linarith)
    have hlt : X.natAbs < c.natAbs := by
      have hX3 := natAbs_le_cube X.natAbs
      have hx_abs : (X.natAbs : ℤ) ^ 3 = (x.natAbs : ℤ) := by
        have := congrArg Int.natAbs hX
        rw [Int.natAbs_pow] at this
        exact_mod_cast this.symm
      have hx_sq := natAbs_le_sq x
      have hy2 : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy_ne; omega
      have : (X.natAbs : ℤ) < (c.natAbs : ℤ) := by nlinarith only [hX3, hx_abs, hx_sq, hy2, hv_xy, hc_ge]
      exact_mod_cast this
    exact ⟨X.natAbs, hlt, Y, Z, X, rfl, hnew, hnew_ne, hnew_sum⟩
  · -- Subcase 1b: A and B both odd
    have hA_odd : A % 2 = 1 := by omega
    have hB_odd : B % 2 = 1 := by omega
    have hA_ne : A ≠ 0 := by omega
    have hB_ne : B ≠ 0 := by omega
    have h3A : ¬ (3 : ℤ) ∣ A := by
      intro h
      have h3_8p : (3 : ℤ) ∣ 8 * p := dvd_trans h ⟨A ^ 2 - 9 * B ^ 2, h8p⟩
      have h38 : IsCoprime (3 : ℤ) 8 := ⟨3, -1, by norm_num⟩
      exact h3p (h38.dvd_of_dvd_mul_left h3_8p)
    have hAB_cop : IsCoprime A B := by
      have hA_dvd : A ∣ 8 * p := ⟨A ^ 2 - 9 * B ^ 2, h8p⟩
      have hB_dvd : B ∣ 8 * q := ⟨3 * (A ^ 2 - B ^ 2), by linear_combination h8q⟩
      have h2A : IsCoprime (2 : ℤ) A := ⟨-(A - 1) / 2, 1, by omega⟩
      have h8A : IsCoprime (8 : ℤ) A := by
        rw [show (8 : ℤ) = 2 ^ 3 by norm_num]; exact h2A.pow_left
      have h2B : IsCoprime (2 : ℤ) B := ⟨-(B - 1) / 2, 1, by omega⟩
      have h8B : IsCoprime (8 : ℤ) B := by
        rw [show (8 : ℤ) = 2 ^ 3 by norm_num]; exact h2B.pow_left
      have hAp : A ∣ p := h8A.symm.dvd_of_dvd_mul_left hA_dvd
      have hBq : B ∣ q := h8B.symm.dvd_of_dvd_mul_left hB_dvd
      obtain ⟨r1, s1, hrs⟩ := hpq_cop
      obtain ⟨tp, htp⟩ := hAp
      obtain ⟨tq, htq⟩ := hBq
      refine ⟨r1 * tp, s1 * tq, ?_⟩
      linear_combination hrs - r1 * htp - s1 * htq
    have hA_3B_cop : IsCoprime A (3 * B) :=
      ((Int.prime_three.coprime_iff_not_dvd.mpr h3A).symm).mul_right hAB_cop
    set e1 := (A - 3 * B) / 2
    set e2 := (A + 3 * B) / 2
    have he_add : e1 + e2 = A := by omega
    have he_sub : e2 - e1 = 3 * B := by omega
    have htrip : A * e1 * e2 = 2 * u ^ 3 := by
      have h2 : 4 * e1 * e2 = A ^ 2 - 9 * B ^ 2 := by
        have hsq : A ^ 2 - 9 * B ^ 2 = (e1 + e2) ^ 2 - (e2 - e1) ^ 2 := by
          rw [he_add, he_sub]; ring
        rw [hsq]; ring
      have h1 : 4 * (A * e1 * e2) = A * (A ^ 2 - 9 * B ^ 2) := by linear_combination A * h2
      linarith only [h1, h8p, hu]
    have hcop_e12 : IsCoprime e1 e2 := by
      obtain ⟨u1, v1, h1⟩ := hA_3B_cop
      exact ⟨u1 - v1, u1 + v1, by rw [← he_add, ← he_sub] at h1; linear_combination h1⟩
    have hcop_Ae1 : IsCoprime A e1 := by
      obtain ⟨u1, v1, h1⟩ := hcop_e12
      exact ⟨v1, u1 - v1, by rw [← he_add]; linear_combination h1⟩
    have hcop_Ae2 : IsCoprime A e2 := by
      obtain ⟨u1, v1, h1⟩ := hcop_e12
      exact ⟨u1, v1 - u1, by rw [← he_add]; linear_combination h1⟩
    have hA_not2 : ¬ (2 : ℤ) ∣ A := by omega
    obtain ⟨X, Y, Z, hX, hcases⟩ :=
      int_cubes_of_two_mul_triple hcop_Ae1 hcop_Ae2 hcop_e12 hA_not2 htrip
    have hA_ne_B : A ≠ B ∧ A ≠ -B := by
      constructor
      · intro h
        have hq0 : 8 * q = 0 := by rw [h] at h8q; linear_combination h8q
        exact hq_ne (by omega)
      · intro h
        have hq0 : 8 * q = 0 := by rw [h] at h8q; linear_combination h8q
        exact hq_ne (by omega)
    have hZ_lt : ∀ (s : ℤ), 4 * Z ^ 3 = A + s * (3 * B) → (s = 1 ∨ s = -1) → Z.natAbs < c.natAbs := by
      intro s hZs hs
      have hZ3 := natAbs_le_cube Z.natAbs
      have habs : 4 * (Z.natAbs : ℤ) ^ 3 = ((A + s * (3 * B)).natAbs : ℤ) := by
        have := congrArg Int.natAbs hZs
        rw [Int.natAbs_mul, Int.natAbs_pow] at this
        have h4 : (4 : ℤ).natAbs = 4 := rfl
        have h4' : 4 * Z.natAbs ^ 3 = (A + s * (3 * B)).natAbs := by simpa [h4] using this
        exact_mod_cast h4'
      have hle : ((A + s * (3 * B)).natAbs : ℤ) ≤ (A.natAbs : ℤ) + 3 * (B.natAbs : ℤ) := by
        rcases hs with rfl | rfl
        · have h1 := Int.natAbs_add_le A (3 * B)
          rw [Int.natAbs_mul] at h1
          have h3 : (3 : ℤ).natAbs = 3 := rfl
          rw [h3] at h1
          exact_mod_cast (by simpa using h1 : (A + 1 * (3 * B)).natAbs ≤ A.natAbs + 3 * B.natAbs)
        · have h1 := Int.natAbs_add_le A (-(3 * B))
          rw [Int.natAbs_neg, Int.natAbs_mul] at h1
          have h3 : (3 : ℤ).natAbs = 3 := rfl
          rw [h3] at h1
          exact_mod_cast (by simpa [sub_eq_add_neg] using h1 :
            (A + (-1) * (3 * B)).natAbs ≤ A.natAbs + 3 * B.natAbs)
      have hA_ge1 : 1 ≤ (A.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hA_ne
      have hB_ge1 : 1 ≤ (B.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hB_ne
      have hnot11 : ¬ (A.natAbs = 1 ∧ B.natAbs = 1) := by
        rintro ⟨h1, h2⟩
        have hA1 : A = 1 ∨ A = -1 := Int.natAbs_eq_iff.mp h1
        have hB1 : B = 1 ∨ B = -1 := Int.natAbs_eq_iff.mp h2
        rcases hA1 with rfl | rfl <;> rcases hB1 with rfl | rfl <;> omega
      have hstrict : (A.natAbs : ℤ) + 3 * (B.natAbs : ℤ) < A ^ 2 + 3 * B ^ 2 := by
        have hsqA : (A.natAbs : ℤ) ^ 2 = A ^ 2 := Int.natAbs_sq A
        have hsqB : (B.natAbs : ℤ) ^ 2 = B ^ 2 := Int.natAbs_sq B
        have hbig : 2 ≤ (A.natAbs : ℤ) ∨ 2 ≤ (B.natAbs : ℤ) := by omega
        rcases hbig with h | h
        · nlinarith only [h, hA_ge1, hB_ge1, hsqA, hsqB]
        · nlinarith only [h, hA_ge1, hB_ge1, hsqA, hsqB]
      have : (Z.natAbs : ℤ) < (c.natAbs : ℤ) := by linarith only [hZ3, habs, hle, hstrict, h4v, hc_ge]
      exact_mod_cast this
    rcases hcases with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · have hnew : X ^ 3 + (-Y) ^ 3 = 2 * Z ^ 3 := by
        rw [← hX, show (-Y) ^ 3 = -(Y ^ 3) by ring, ← he2, ← he1]; linarith only [he_add]
      have hnew_ne : X ≠ -Y := by
        intro h
        have h3 : X ^ 3 + Y ^ 3 = 0 := by rw [h]; ring
        rw [← hX, ← he2] at h3
        exact hA_ne_B.2 (by omega)
      have hnew_sum : X + -Y ≠ 0 := by
        intro h
        have hXY : X = Y := by omega
        have h3 : X ^ 3 - Y ^ 3 = 0 := by rw [hXY]; ring
        rw [← hX, ← he2] at h3
        have he10 : e1 = 0 := by omega
        rw [he10] at htrip; simp at htrip
        exact hu_ne htrip
      exact ⟨Z.natAbs, hZ_lt (-1) (by omega) (Or.inr rfl), X, -Y, Z, rfl, hnew, hnew_ne, hnew_sum⟩
    · have hnew : X ^ 3 + (-Y) ^ 3 = 2 * Z ^ 3 := by
        rw [← hX, show (-Y) ^ 3 = -(Y ^ 3) by ring, ← he1, ← he2]; linarith only [he_add]
      have hnew_ne : X ≠ -Y := by
        intro h
        have h3 : X ^ 3 + Y ^ 3 = 0 := by rw [h]; ring
        rw [← hX, ← he1] at h3
        exact hA_ne_B.1 (by omega)
      have hnew_sum : X + -Y ≠ 0 := by
        intro h
        have hXY : X = Y := by omega
        have h3 : X ^ 3 - Y ^ 3 = 0 := by rw [hXY]; ring
        rw [← hX, ← he1] at h3
        have he20 : e2 = 0 := by omega
        rw [he20] at htrip; simp at htrip
        exact hu_ne htrip
      exact ⟨Z.natAbs, hZ_lt 1 (by omega) (Or.inl rfl), X, -Y, Z, rfl, hnew, hnew_ne, hnew_sum⟩

private lemma descent_noncoprime {a b c : ℤ}
    (habc : a ^ 3 + b ^ 3 = 2 * c ^ 3) (hne : a ≠ b) (hsum : a + b ≠ 0) (hc_ne : c ≠ 0)
    (hcop : ¬ IsCoprime a b) :
    ∃ m < c.natAbs, HasSol m := by
  set g := Int.gcd a b
  have hg_ne1 : g ≠ 1 := fun h => hcop (Int.isCoprime_iff_gcd_eq_one.mpr h)
  set ℓ := g.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime hg_ne1
  have hℓ_dvd_g : ℓ ∣ g := Nat.minFac_dvd g
  have hℓ_a : (ℓ : ℤ) ∣ a := dvd_trans (Int.ofNat_dvd.mpr hℓ_dvd_g) (Int.gcd_dvd_left (a := a) (b := b))
  have hℓ_b : (ℓ : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr hℓ_dvd_g) (Int.gcd_dvd_right (a := a) (b := b))
  obtain ⟨a', ha'⟩ := hℓ_a
  obtain ⟨b', hb'⟩ := hℓ_b
  have hℓ_int_prime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ_prime
  have hℓ_c : (ℓ : ℤ) ∣ c := by
    have h3 : (ℓ : ℤ) ^ 3 ∣ 2 * c ^ 3 := by
      refine ⟨a' ^ 3 + b' ^ 3, ?_⟩
      rw [← habc, ha', hb']
      ring
    by_cases h2 : ℓ = 2
    · rw [h2] at h3 ⊢
      have h4 : (4 : ℤ) ∣ c ^ 3 := by
        obtain ⟨t, ht⟩ := h3
        norm_num at ht
        exact ⟨t, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4)
    · have hcop2 : IsCoprime ((ℓ : ℤ) ^ 3) 2 := by
        have hℓ2 : ¬ (ℓ : ℤ) ∣ 2 := by
          intro hd
          have hdN : ℓ ∣ 2 := Int.ofNat_dvd.mp hd
          have := Nat.le_of_dvd (by decide) hdN
          have := hℓ_prime.two_le
          omega
        exact (hℓ_int_prime.coprime_iff_not_dvd.mpr hℓ2).pow_left
      have hℓc3 : (ℓ : ℤ) ∣ c ^ 3 :=
        dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) (hcop2.dvd_of_dvd_mul_left h3)
      exact hℓ_int_prime.dvd_of_dvd_pow hℓc3
  obtain ⟨c', hc'⟩ := hℓ_c
  have hℓ_pos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ_prime.pos
  have hnew : a' ^ 3 + b' ^ 3 = 2 * c' ^ 3 := by
    have hmul : (ℓ : ℤ) ^ 3 * (a' ^ 3 + b' ^ 3) = (ℓ : ℤ) ^ 3 * (2 * c' ^ 3) := by
      calc (ℓ : ℤ) ^ 3 * (a' ^ 3 + b' ^ 3) = a ^ 3 + b ^ 3 := by rw [ha', hb']; ring
        _ = 2 * c ^ 3 := habc
        _ = (ℓ : ℤ) ^ 3 * (2 * c' ^ 3) := by rw [hc']; ring
    exact mul_left_cancel₀ (pow_ne_zero 3 (by omega)) hmul
  have hlt : c'.natAbs < c.natAbs := by
    rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
    have hc'_pos : 0 < c'.natAbs := by
      apply Int.natAbs_pos.mpr
      intro h0
      rw [h0, mul_zero] at hc'
      exact hc_ne hc'
    have hℓ2 : 2 ≤ ℓ := hℓ_prime.two_le
    nlinarith
  exact ⟨c'.natAbs, hlt, a', b', c', rfl, hnew,
    fun h => hne (by rw [ha', hb', h]),
    fun h => hsum (by rw [ha', hb']; linear_combination (ℓ : ℤ) * h)⟩

private lemma no_nontrivial_two_cubes : ∀ n : ℕ, ¬ HasSol n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨a, b, c, hcn, habc, hne, hsum⟩
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0] at habc
      have hfac : (a + b) * (a ^ 2 - a * b + b ^ 2) = 0 := by linear_combination habc
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hsum h1
      · have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a - b)]
        have ha0 : a = 0 := by nlinarith [sq_nonneg (2 * a - b)]
        exact hsum (by omega)
    by_cases hcop : IsCoprime a b
    · have hpar : a % 2 = b % 2 := by
        have hz := congrArg (Int.cast : ℤ → ZMod 2) habc
        push_cast at hz
        have h20 : (2 : ZMod 2) = 0 := by decide
        rw [h20, zero_mul] at hz
        exact int_emod2_eq_of_zmod2 (zmod2_cubic_sum (a : ZMod 2) (b : ZMod 2) hz)
      have ha_odd : a % 2 = 1 := by
        by_contra h
        have ha0 : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero (by omega)
        have hb0 : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero (by omega)
        obtain ⟨u, v, huv⟩ := hcop
        have h21 : (2 : ℤ) ∣ 1 := by
          rw [← huv]
          exact dvd_add (dvd_mul_of_dvd_right ha0 u) (dvd_mul_of_dvd_right hb0 v)
        omega
      set p := (a + b) / 2
      set q := (a - b) / 2
      have ha_eq : a = p + q := by omega
      have hb_eq : b = p - q := by omega
      have hp_ne : p ≠ 0 := by omega
      have hq_ne : q ≠ 0 := by omega
      have hpq_par : (p + q) % 2 = 1 := by omega
      have hpq_cop : IsCoprime p q := by
        obtain ⟨u, v, huv⟩ := hcop
        refine ⟨u + v, u - v, ?_⟩
        rw [ha_eq, hb_eq] at huv
        linear_combination huv
      have hcpq : p * (p ^ 2 + 3 * q ^ 2) = c ^ 3 := by
        rw [ha_eq, hb_eq] at habc
        linarith
      by_cases h3p : (3 : ℤ) ∣ p
      · obtain ⟨m, hm, hsol⟩ := descent_case2 hp_ne hq_ne hpq_par hpq_cop hcpq h3p
        exact ih m (hcn ▸ hm) hsol
      · obtain ⟨m, hm, hsol⟩ := descent_case1 hp_ne hq_ne hpq_par hpq_cop hcpq h3p
        exact ih m (hcn ▸ hm) hsol
    · obtain ⟨m, hm, hsol⟩ := descent_noncoprime habc hne hsum hc_ne hcop
      exact ih m (hcn ▸ hm) hsol

end OMA.MagicSquaresR3H2

theorem OMA.solution : OMA.R_MagicSquares_exists_semi_magic_square_cubes_R3.H2 := by
  intro X Y hXY
  by_contra hY
  set xq : ℚ := 72 + Y
  set yq : ℚ := 72 - Y
  set zq : ℚ := 6 * X
  have hrat : xq ^ 3 + yq ^ 3 = 2 * zq ^ 3 := by
    dsimp [xq, yq, zq]
    linear_combination 432 * hXY
  set D : ℕ := xq.den * yq.den * zq.den
  have hD_pos : (0 : ℚ) < D := by
    have : 0 < D := Nat.mul_pos (Nat.mul_pos xq.pos yq.pos) zq.pos
    exact_mod_cast this
  set a : ℤ := xq.num * (yq.den * zq.den : ℕ)
  set b : ℤ := yq.num * (xq.den * zq.den : ℕ)
  set c : ℤ := zq.num * (xq.den * yq.den : ℕ)
  have haq : (a : ℚ) = (D : ℚ) * xq := by
    calc (a : ℚ) = (xq.num : ℚ) * (yq.den : ℚ) * (zq.den : ℚ) := by dsimp [a]; push_cast; ring
      _ = (xq * (xq.den : ℚ)) * (yq.den : ℚ) * (zq.den : ℚ) := by rw [← Rat.mul_den_eq_num xq]
      _ = (D : ℚ) * xq := by dsimp [D]; push_cast; ring
  have hbq : (b : ℚ) = (D : ℚ) * yq := by
    calc (b : ℚ) = (yq.num : ℚ) * (xq.den : ℚ) * (zq.den : ℚ) := by dsimp [b]; push_cast; ring
      _ = (yq * (yq.den : ℚ)) * (xq.den : ℚ) * (zq.den : ℚ) := by rw [← Rat.mul_den_eq_num yq]
      _ = (D : ℚ) * yq := by dsimp [D]; push_cast; ring
  have hcq : (c : ℚ) = (D : ℚ) * zq := by
    calc (c : ℚ) = (zq.num : ℚ) * (xq.den : ℚ) * (yq.den : ℚ) := by dsimp [c]; push_cast; ring
      _ = (zq * (zq.den : ℚ)) * (xq.den : ℚ) * (yq.den : ℚ) := by rw [← Rat.mul_den_eq_num zq]
      _ = (D : ℚ) * zq := by dsimp [D]; push_cast; ring
  have hint : a ^ 3 + b ^ 3 = 2 * c ^ 3 := by
    have hq : ((a ^ 3 + b ^ 3 : ℤ) : ℚ) = ((2 * c ^ 3 : ℤ) : ℚ) := by
      push_cast
      rw [haq, hbq, hcq]
      linear_combination (D : ℚ) ^ 3 * hrat
    exact_mod_cast hq
  have hne : a ≠ b := by
    intro h
    have hq : (D : ℚ) * xq = (D : ℚ) * yq := by rw [← haq, ← hbq, h]
    have hxy : xq = yq := mul_left_cancel₀ hD_pos.ne' hq
    dsimp [xq, yq] at hxy
    exact hY (by linarith)
  have hsum : a + b ≠ 0 := by
    intro h
    have hq : (D : ℚ) * (xq + yq) = 0 := by
      have : ((a + b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      push_cast at this
      rw [haq, hbq] at this
      linarith
    have hxy : xq + yq = 0 := (mul_eq_zero.mp hq).resolve_left hD_pos.ne'
    dsimp [xq, yq] at hxy
    norm_num at hxy
  exact OMA.MagicSquaresR3H2.no_nontrivial_two_cubes c.natAbs ⟨a, b, c, rfl, hint, hne, hsum⟩

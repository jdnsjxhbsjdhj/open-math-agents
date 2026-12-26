import OMAStatements.S_mo_330659

open MvPolynomial OMA.S_mo_330659

namespace OMA.P330659

section laurent
variable {R : Type} [CommRing R] [IsDomain R]

lemma laurent_unit (u : LaurentPolynomial R) (hu : IsUnit u) :
    ∃ (r : R) (n : ℤ), IsUnit r ∧ u = LaurentPolynomial.C r * LaurentPolynomial.T n := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  obtain ⟨m, a, ha⟩ := LaurentPolynomial.exists_T_pow u
  obtain ⟨n, b, hb⟩ := LaurentPolynomial.exists_T_pow v
  have hab : a * b = Polynomial.X ^ (m + n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, ha, hb, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, huv, one_mul,
      ← LaurentPolynomial.T_add]
    push_cast
    rfl
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X (m + n)).1 ⟨b, hab.symm⟩
  obtain ⟨e, he⟩ := hi.symm
  obtain ⟨r, hr, hre⟩ := Polynomial.isUnit_iff.1 e.isUnit
  refine ⟨r, (i : ℤ) - m, hr, ?_⟩
  have h1 : u = Polynomial.toLaurent a * LaurentPolynomial.T (-(m : ℤ)) := by
    rw [ha, mul_assoc, ← LaurentPolynomial.T_add]
    simp
  rw [h1, ← he, ← hre, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  ring

lemma CT_inj {r r' : R} {n n' : ℤ} (hr : r ≠ 0)
    (h : (LaurentPolynomial.C r * LaurentPolynomial.T n : LaurentPolynomial R) =
      LaurentPolynomial.C r' * LaurentPolynomial.T n') : r = r' ∧ n = n' := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T] at h
  rcases (Finsupp.single_eq_single_iff _ _ _ _).1 (congrArg AddMonoidAlgebra.coeff h) with h | h
  · exact ⟨h.2, h.1⟩
  · exact absurd h.1 hr
end laurent

variable (K : Type) [Field K]

lemma smul_mon (c : K) (m n : ℤ) : c • mon K m n =
    LaurentPolynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T m) * LaurentPolynomial.T n := by
  rw [mon, map_mul, mul_assoc, Algebra.smul_def]
  rfl

lemma mon_mul (m n m' n' : ℤ) : mon K m n * mon K m' n' = mon K (m + m') (n + n') := by
  simp only [mon, LaurentPolynomial.T_add, map_mul]
  ring

lemma mon_zero : mon K 0 0 = 1 := by simp [mon]

lemma mon_unit (m n : ℤ) : IsUnit (mon K m n) :=
  IsUnit.of_mul_eq_one (mon K (-m) (-n)) (by rw [mon_mul]; simp [mon_zero])

lemma unit0 (u : R0 K) : IsUnit u ↔ ∃ (c : K) (m n : ℤ), c ≠ 0 ∧ u = c • mon K m n := by
  constructor
  · intro hu
    obtain ⟨r, n, hr, rfl⟩ := laurent_unit u hu
    obtain ⟨c, m, hc, rfl⟩ := laurent_unit r hr
    exact ⟨c, m, n, hc.ne_zero, (smul_mon K c m n).symm⟩
  · rintro ⟨c, m, n, hc, rfl⟩
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.2 hc).map _).mul (mon_unit K m n)

lemma uniq0 (c c' : K) (m m' n n' : ℤ) (hc : c ≠ 0) (h : c • mon K m n = c' • mon K m' n') :
    c = c' ∧ m = m' ∧ n = n' := by
  rw [smul_mon, smul_mon] at h
  have h0 : (LaurentPolynomial.C c * LaurentPolynomial.T m : LaurentPolynomial K) ≠ 0 := by
    intro h0
    have := (CT_inj (r' := 0) (n' := m) hc (by rw [h0, map_zero, zero_mul])).1
    exact hc this
  obtain ⟨h1, h2⟩ := CT_inj h0 h
  obtain ⟨h3, h4⟩ := CT_inj hc h1
  exact ⟨h3, h4, h2⟩

/-- The localized element. -/
noncomputable abbrev w0 : MvPolynomial (Fin 2) K := X 0 * X 1 - 1

lemma prime_w0 : Prime (w0 K) := by
  have : Irreducible ((X 0 : MvPolynomial (Fin 2) K) * X 1 + (-1)) := by
    apply irreducible_mul_X_add
    · exact X_ne_zero _
    · simp
    · rw [show (-1 : MvPolynomial (Fin 2) K) = C (-1) by simp]; simp
    · intro d _ h2
      exact isUnit_of_dvd_unit h2 (isUnit_one.neg)
  rw [← sub_eq_add_neg] at this
  exact this.prime

lemma w0_ne : w0 K ≠ 0 := (prime_w0 K).ne_zero

lemma inj1 : Function.Injective (algebraMap (MvPolynomial (Fin 2) K) (R1 K)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (w0_ne K))

lemma w_unit : IsUnit (algebraMap (MvPolynomial (Fin 2) K) (R1 K) (w0 K)) :=
  IsLocalization.Away.algebraMap_isUnit _

noncomputable def w : (R1 K)ˣ := (w_unit K).unit

lemma w_val : (w K : R1 K) = algebraMap (MvPolynomial (Fin 2) K) (R1 K) (w0 K) := rfl

lemma rep1 (u : R1 K) : ∃ (n : ℕ) (a : MvPolynomial (Fin 2) K),
    u * algebraMap (MvPolynomial (Fin 2) K) (R1 K) (w0 K) ^ n = algebraMap _ _ a := by
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (w0 K) u
  exact ⟨n, a, h⟩

lemma unit1 (u : R1 K) : IsUnit u ↔
    ∃ (c : K) (n : ℤ), c ≠ 0 ∧ u = c • ((w K ^ n : (R1 K)ˣ) : R1 K) := by
  constructor
  · intro hu
    obtain ⟨v, huv⟩ := hu.exists_right_inv
    obtain ⟨n, a, ha⟩ := rep1 K u
    obtain ⟨m, b, hb⟩ := rep1 K v
    have hab : a * b = w0 K ^ (n + m) := by
      apply inj1 K
      rw [map_mul, ← ha, ← hb, mul_mul_mul_comm, huv, one_mul, map_pow, pow_add]
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow (prime_w0 K) (n + m)).1 ⟨b, hab.symm⟩
    obtain ⟨e, he⟩ := hi.symm
    obtain ⟨c, hc, hce⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 e.isUnit
    refine ⟨c, (i : ℤ) - n, hc.ne_zero, ?_⟩
    have h1 : u * (w K ^ n : (R1 K)ˣ) = c • ((w K ^ i : (R1 K)ˣ) : R1 K) := by
      rw [Units.val_pow_eq_pow_val, w_val, ha, ← he, hce, map_mul, map_pow,
        Units.val_pow_eq_pow_val, w_val, mul_comm, Algebra.smul_def]
      rfl
    have h2 : u = (u * (w K ^ n : (R1 K)ˣ)) * ((w K ^ n)⁻¹ : (R1 K)ˣ) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [h2, h1, zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, smul_mul_assoc]
  · rintro ⟨c, n, hc, rfl⟩
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.2 hc).map _).mul (Units.isUnit _)

/-- The map to Laurent polynomials on the polynomial ring. -/
noncomputable def g0 : MvPolynomial (Fin 2) K →ₐ[K] R0 K :=
  aeval ![mon K 1 0, (1 + mon K 0 1) * mon K (-1) 0]

lemma g0_0 : g0 K (X 0) = mon K 1 0 := by simp [g0]
lemma g0_1 : g0 K (X 1) = (1 + mon K 0 1) * mon K (-1) 0 := by simp [g0]

lemma g0_w : g0 K (w0 K) = mon K 0 1 := by
  rw [w0, map_sub, map_mul, map_one, g0_0, g0_1, mul_left_comm, mon_mul]
  simp [mon_zero]

noncomputable def g : R1 K →ₐ[K] R0 K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (w0 K)) (f := g0 K) (by
    rintro ⟨_, n, rfl⟩
    change IsUnit (g0 K (w0 K ^ n))
    rw [map_pow, g0_w]
    exact (mon_unit K 0 1).pow n)

lemma g_alg (p : MvPolynomial (Fin 2) K) : g K (algebraMap _ _ p) = g0 K p :=
  IsLocalization.lift_eq _ _

/-- A map from Laurent polynomials back to the fraction field. -/
noncomputable def back : R0 K →+* FractionRing (MvPolynomial (Fin 2) K) :=
  LaurentPolynomial.eval₂
    (LaurentPolynomial.eval₂ (algebraMap K _)
      (Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) _ (X 0)) (by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero _)))
    (Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) _ (w0 K)) (by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact w0_ne K))

lemma back_mon (m n : ℤ) : back K (mon K m n) =
    (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) ^ m *
    (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (w0 K)) ^ n := by
  simp [back, mon]

lemma back_g0 (p : MvPolynomial (Fin 2) K) : back K (g0 K p) = algebraMap _ _ p := by
  have hx : (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero _
  have : ((back K).comp (g0 K).toRingHom) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change back K (g0 K (C c)) = _
      rw [show (C c : MvPolynomial (Fin 2) K) = algebraMap K _ c from rfl, AlgHom.commutes]
      change back K (LaurentPolynomial.C (LaurentPolynomial.C c)) = _
      simp only [back, LaurentPolynomial.eval₂_C]
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K)]
    · intro i
      change back K (g0 K (X i)) = _
      fin_cases i
      · change back K (g0 K (X 0)) = algebraMap _ _ (X 0)
        rw [g0_0, back_mon]; simp
      · change back K (g0 K (X 1)) = algebraMap _ _ (X 1)
        rw [g0_1, map_mul, map_add, map_one, back_mon, back_mon]
        simp only [zpow_zero, zpow_one, one_mul, mul_one, zpow_neg, w0, map_sub, map_mul, map_one]
        field_simp
        ring
  exact congrArg (fun f => f p) this

lemma g_inj : Function.Injective (g K) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨n, a, ha⟩ := rep1 K u
  have h1 : g0 K a = 0 := by rw [← g_alg, ← ha, map_mul, hu, zero_mul]
  have h2 : a = 0 := by
    have := back_g0 K a
    rw [h1, map_zero] at this
    exact ((IsFractionRing.to_map_eq_zero_iff).1 this.symm)
  rw [h2, map_zero] at ha
  exact (((w_unit K).pow n).mul_left_eq_zero).1 ha

lemma g_w (n : ℤ) : g K ((w K ^ n : (R1 K)ˣ) : R1 K) = mon K 0 n := by
  have h1 : Units.map (g K : R1 K →* R0 K) (w K) = (mon_unit K 0 1).unit := by
    ext1
    change g K (algebraMap _ _ (w0 K)) = mon K 0 1
    rw [g_alg, g0_w]
  have h2 : ∀ k : ℕ, mon K 0 1 ^ k = mon K 0 k := by
    intro k
    induction k with
    | zero => simp [mon_zero]
    | succ k ih => rw [pow_succ, ih, mon_mul]; simp
  have h3 : g K ((w K ^ n : (R1 K)ˣ) : R1 K) = ((Units.map (g K : R1 K →* R0 K) (w K)) ^ n : (R0 K)ˣ) := by
    rw [← map_zpow]; rfl
  rw [h3, h1]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, h2]
  · rw [zpow_neg, zpow_natCast]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, h2, mon_mul]
    simp [mon_zero]

lemma uniq1 (c c' : K) (n n' : ℤ) (hc : c ≠ 0)
    (h : c • ((w K ^ n : (R1 K)ˣ) : R1 K) = c' • ((w K ^ n' : (R1 K)ˣ) : R1 K)) :
    c = c' ∧ n = n' := by
  have := congrArg (g K) h
  rw [map_smul, map_smul, g_w, g_w] at this
  obtain ⟨h1, -, h2⟩ := uniq0 K c c' 0 0 n n' hc this
  exact ⟨h1, h2⟩

/-- The relation and the element inverted by the map to R1. -/
noncomputable abbrev rel : MvPolynomial (Fin 3) K := X 0 + X 1 + X 0 * X 1 * X 2 - 1
noncomputable abbrev p2 : MvPolynomial (Fin 3) K := X 0 * X 2 + 1

lemma prime_p2 : Prime (p2 K) := by
  apply Irreducible.prime
  apply irreducible_mul_X_add
  · exact X_ne_zero _
  · simp
  · rw [show (1 : MvPolynomial (Fin 3) K) = C 1 by simp]; simp
  · intro d _ h2
    exact isUnit_of_dvd_unit h2 isUnit_one

lemma p2_not_dvd : ¬ p2 K ∣ rel K := by
  rintro ⟨q, hq⟩
  let e : MvPolynomial (Fin 3) K →ₐ[K] FractionRing (Polynomial K) :=
    aeval ![algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X, 0,
      -(algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)⁻¹]
  have hx : (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact Polynomial.X_ne_zero
  have h1 : e (p2 K) = 0 := by simp [e, p2, hx]
  have h2 : e (rel K) = algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.X - 1) := by simp [e, rel]
  rw [hq, map_mul, h1, zero_mul] at h2
  have h3 := (IsFractionRing.to_map_eq_zero_iff).1 h2.symm
  exact Polynomial.X_sub_C_ne_zero (1 : K) (by simpa using h3)

lemma mk_zero (f : MvPolynomial (Fin 3) K) :
    (Ideal.Quotient.mk (Ideal.span {rel K}) f : R2 K) = 0 ↔ rel K ∣ f := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma p2_cancel (u : R2 K) (h : Ideal.Quotient.mk (Ideal.span {rel K}) (p2 K) * u = 0) : u = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_mul, mk_zero] at h
  rw [mk_zero]
  obtain ⟨k, hk⟩ := h
  have h1 : p2 K ∣ rel K * k := ⟨f, hk.symm⟩
  rcases (prime_p2 K).dvd_or_dvd h1 with h2 | ⟨k', rfl⟩
  · exact absurd h2 (p2_not_dvd K)
  · refine ⟨k', mul_left_cancel₀ (prime_p2 K).ne_zero ?_⟩
    rw [hk]; ring

/-- Inclusion of K[x,z]. -/
noncomputable def ι : MvPolynomial (Fin 2) K →ₐ[K] R2 K := aeval ![v2 K 0, -v2 K 2]

lemma rel2 : v2 K 0 + v2 K 1 + v2 K 0 * v2 K 1 * v2 K 2 - 1 = 0 :=
  (mk_zero K (rel K)).2 dvd_rfl

lemma ι_w : ι K (1 - X 0 * X 1) = 1 + v2 K 0 * v2 K 2 := by
  simp only [ι, map_sub, map_mul, map_one, aeval_X]
  change 1 - v2 K 0 * (-v2 K 2) = _
  ring

lemma clear (u : R2 K) : ∃ (n : ℕ) (a : MvPolynomial (Fin 2) K),
    (1 + v2 K 0 * v2 K 2) ^ n * u = ι K a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by
      rw [pow_zero, one_mul, show (C c : MvPolynomial (Fin 2) K) = algebraMap K _ c from rfl,
        AlgHom.commutes]
      rfl⟩
  | add p q hp hq =>
    obtain ⟨n, a, ha⟩ := hp
    obtain ⟨m, b, hb⟩ := hq
    refine ⟨n + m, (1 - X 0 * X 1) ^ m * a + (1 - X 0 * X 1) ^ n * b, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ι_w, ← ha, ← hb]
    ring
  | mul_X p i hp =>
    obtain ⟨n, a, ha⟩ := hp
    rw [map_mul]
    change ∃ n b, _ ^ n * (_ * v2 K i) = _
    fin_cases i
    · refine ⟨n, a * X 0, ?_⟩
      change _ ^ n * (_ * v2 K 0) = _
      rw [map_mul, ← ha, show ι K (X 0) = v2 K 0 by simp [ι]]; ring
    · refine ⟨n + 1, a * (1 - X 0), ?_⟩
      change _ ^ (n + 1) * (_ * v2 K 1) = _
      rw [map_mul, ← ha, map_sub, map_one, show ι K (X 0) = v2 K 0 by simp [ι]]
      linear_combination ((1 + v2 K 0 * v2 K 2) ^ n * Ideal.Quotient.mk (Ideal.span {rel K}) p) * rel2 K
    · refine ⟨n, -(a * X 1), ?_⟩
      change _ ^ n * (_ * v2 K 2) = _
      rw [map_neg, map_mul, ← ha, show ι K (X 1) = -v2 K 2 by simp [ι]]; ring

/-- The map R2 -> R1. -/
noncomputable def f0 : MvPolynomial (Fin 3) K →ₐ[K] R1 K :=
  aeval ![v1 K 0, (v1 K 0 - 1) * ((w K)⁻¹ : (R1 K)ˣ), -v1 K 1]

lemma w_val' : (w K : R1 K) = v1 K 0 * v1 K 1 - 1 := by
  rw [w_val, w0, map_sub, map_mul, map_one]; rfl

lemma winv : (v1 K 0 * v1 K 1 - 1) * ((w K)⁻¹ : (R1 K)ˣ) = 1 := by
  rw [← w_val', Units.mul_inv]

lemma f0_rel : f0 K (rel K) = 0 := by
  simp only [f0, rel, map_sub, map_add, map_mul, map_one, aeval_X]
  change v1 K 0 + (v1 K 0 - 1) * ((w K)⁻¹ : (R1 K)ˣ) +
    v1 K 0 * ((v1 K 0 - 1) * ((w K)⁻¹ : (R1 K)ˣ)) * (-v1 K 1) - 1 = 0
  linear_combination (1 - v1 K 0) * winv K

noncomputable def f : R2 K →ₐ[K] R1 K :=
  Ideal.Quotient.liftₐ _ (f0 K) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, f0_rel, zero_mul])

lemma f_mk (p : MvPolynomial (Fin 3) K) : f K (Ideal.Quotient.mk _ p) = f0 K p := rfl

lemma f_0 : f K (v2 K 0) = v1 K 0 := by
  change f0 K (X 0) = _
  simp [f0]
lemma f_1 : f K (v2 K 1) = (v1 K 0 - 1) * ((w K)⁻¹ : (R1 K)ˣ) := by
  change f0 K (X 1) = _
  simp [f0]
lemma f_2 : f K (v2 K 2) = -v1 K 1 := by
  change f0 K (X 2) = _
  simp [f0]

lemma f_ι (a : MvPolynomial (Fin 2) K) : f K (ι K a) = algebraMap _ _ a := by
  have : (f K).comp (ι K) = Algebra.algHom K (MvPolynomial (Fin 2) K) (R1 K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change f K (ι K (X 0)) = v1 K 0
      rw [show ι K (X 0) = v2 K 0 by simp [ι], f_0]
    · change f K (ι K (X 1)) = v1 K 1
      rw [show ι K (X 1) = -v2 K 2 by simp [ι], map_neg, f_2, neg_neg]
  exact congrArg (fun h => h a) this

lemma f_inj : Function.Injective (f K) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨n, a, ha⟩ := clear K u
  have h1 : a = 0 := by
    apply inj1 K
    rw [← f_ι, ← ha, map_mul, hu, mul_zero, map_zero]
  rw [h1, map_zero] at ha
  clear h1
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    apply ih
    apply p2_cancel K
    have : (Ideal.Quotient.mk (Ideal.span {rel K}) (p2 K) : R2 K) = 1 + v2 K 0 * v2 K 2 := by
      rw [p2, map_add, map_mul, map_one, add_comm]; rfl
    rw [this, ← ha]; ring

lemma f_p : f K (1 + v2 K 0 * v2 K 2) = -(w K : R1 K) := by
  rw [map_add, map_mul, map_one, f_0, f_2, w_val']; ring

/-- The point (1, 0, -1) of the surface, where 1+xz vanishes. -/
noncomputable def pt : R2 K →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval ![1, 0, -1] : MvPolynomial (Fin 3) K →ₐ[K] K) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul]
    have : (aeval ![1, 0, -1] : MvPolynomial (Fin 3) K →ₐ[K] K) (rel K) = 0 := by simp [rel]
    rw [this, zero_mul])

lemma pt_p : pt K (1 + v2 K 0 * v2 K 2) = 0 := by
  have h0 : pt K (v2 K 0) = 1 := by
    change (aeval ![1, 0, -1] : MvPolynomial (Fin 3) K →ₐ[K] K) (X 0) = 1
    simp
  have h2 : pt K (v2 K 2) = -1 := by
    change (aeval ![1, 0, -1] : MvPolynomial (Fin 3) K →ₐ[K] K) (X 2) = -1
    simp
  rw [map_add, map_mul, map_one, h0, h2]; simp

lemma not_unit2 : ¬ IsUnit (1 + v2 K 0 * v2 K 2) := by
  intro h
  have := h.map (pt K)
  rw [pt_p] at this
  exact not_isUnit_zero this

lemma unit2 (u : R2 K) : IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K (R2 K) c := by
  constructor
  · intro hu
    obtain ⟨c, n, hc, hn⟩ := (unit1 K _).1 (hu.map (f K))
    obtain ⟨v, huv⟩ := hu.exists_right_inv
    -- a nonzero power of 1+xz times a constant would be invertible
    have key : ∀ (x : R2 K) (k : ℕ) (e : K), IsUnit x → e ≠ 0 →
        f K x = e • ((w K ^ (k : ℤ) : (R1 K)ˣ) : R1 K) → k = 0 := by
      intro x k e hx he h
      by_contra hk
      have h5 : ((-1 : R1 K) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      have h1 : x = algebraMap K _ (e * (-1) ^ k) * (1 + v2 K 0 * v2 K 2) ^ k := by
        apply f_inj K
        rw [h, map_mul (f K), AlgHom.commutes, map_pow, f_p, zpow_natCast, Units.val_pow_eq_pow_val,
          neg_pow (w K : R1 K), Algebra.smul_def, map_mul, map_pow, map_neg, map_one]
        linear_combination (-(algebraMap K (R1 K) e * (w K : R1 K) ^ k)) * h5
      rw [h1] at hx
      exact not_unit2 K ((isUnit_pow_iff hk).1 (isUnit_of_mul_isUnit_right hx))
    have hv : f K v = c⁻¹ • ((w K ^ (-n) : (R1 K)ˣ) : R1 K) := by
      have h1 : f K u * f K v = 1 := by rw [← map_mul, huv, map_one]
      have h2 : f K u * (c⁻¹ • ((w K ^ (-n) : (R1 K)ˣ) : R1 K)) = 1 := by
        rw [hn, smul_mul_smul_comm, ← Units.val_mul, ← zpow_add]
        simp [hc]
      exact (hu.map (f K)).mul_left_cancel (h1.trans h2.symm)
    have hn0 : n = 0 := by
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
      · simpa using key u k c hu hc hn
      · rw [neg_neg] at hv
        simpa using key v k c⁻¹ (IsUnit.of_mul_eq_one u (by rw [mul_comm, huv])) (inv_ne_zero hc) hv
    refine ⟨c, hc, f_inj K ?_⟩
    rw [hn, hn0, AlgHom.commutes, Algebra.smul_def]
    simp
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.2 hc).map _

lemma unit3 (u : R3 K) : IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K (R3 K) c := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc.ne_zero, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, isUnit_iff_ne_zero.2 hc, rfl⟩

lemma x_not_unit : ¬ IsUnit (v1 K 0) := by
  intro h
  let e : MvPolynomial (Fin 2) K →ₐ[K] K := aeval ![0, 0]
  have he : ∀ y : Submonoid.powers (w0 K), IsUnit (e y) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (e (w0 K ^ n))
    rw [map_pow]
    apply IsUnit.pow
    simp [e, w0]
  have h1 := h.map (IsLocalization.liftAlgHom (M := Submonoid.powers (w0 K)) (S := R1 K) (f := e) he)
  have h2 : (IsLocalization.liftAlgHom (M := Submonoid.powers (w0 K)) (S := R1 K) (f := e) he)
      (v1 K 0) = e (X 0) := IsLocalization.lift_eq _ _
  rw [h2] at h1
  simp [e] at h1

end OMA.P330659

open OMA.P330659

theorem OMA.solution : type_of% @OMA.S_mo_330659.main := by
  intro K _
  refine ⟨⟨unit0 K, uniq0 K⟩, ⟨w K, w_val' K, unit1 K, uniq1 K⟩, ⟨unit2 K, unit3 K⟩,
    ⟨f K, g K, f_inj K, g_inj K, f_0 K, f_2 K, ?_, ?_, ?_, ⟨x_not_unit K, ?_⟩, ⟨not_unit2 K, ?_⟩⟩,
    ?_, ?_⟩
  · rw [f_1]
    linear_combination (1 - v1 K 0) * winv K
  · change g K (algebraMap _ _ (X 0)) = _
    rw [g_alg, g0_0]
  · change g K (algebraMap _ _ (X 1)) = _
    rw [g_alg, g0_1]
  · change IsUnit (g K (algebraMap _ _ (X 0)))
    rw [g_alg, g0_0]
    exact mon_unit K 1 0
  · rw [f_p]
    exact (Units.isUnit _).neg
  · intro A B _ _ _ _ r hr
    refine ⟨Units.map_injective hr, ?_⟩
    intro H u hu
    obtain ⟨c, hc⟩ := H _ (hu.map r)
    exact ⟨c, hr (by rw [hc, AlgHom.commutes])⟩
  · refine ⟨{ LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) with
        commutes' := fun c => by
          change LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (LaurentPolynomial.C c) = _
          rw [LaurentPolynomial.eval₂_C]; rfl }, ?_, LaurentPolynomial.T 1,
      LaurentPolynomial.isUnit_T 1, ?_⟩
    · intro c
      exact ⟨algebraMap K _ c, by rw [AlgHom.commutes]; rfl⟩
    · intro c h
      have h1 : (LaurentPolynomial.C (1 : K) * LaurentPolynomial.T 1 : LaurentPolynomial K) =
          LaurentPolynomial.C c * LaurentPolynomial.T 0 := by
        rw [map_one, one_mul, LaurentPolynomial.T_zero, mul_one, h]; rfl
      exact one_ne_zero (CT_inj one_ne_zero h1).2

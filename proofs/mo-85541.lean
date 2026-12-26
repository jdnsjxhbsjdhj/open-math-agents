import OMAStatements.S_mo_85541

open MvPolynomial OMA.S_mo_85541

private noncomputable def S : Op := (2⁻¹ : ℂ) • (qhat * phat + phat * qhat)

private lemma qa (h : Polynomial ℂ) : qhat h = Polynomial.X * h := rfl
private lemma pa (h : Polynomial ℂ) : phat h = (-Complex.I) • Polynomial.derivative h := rfl

private lemma schur (T : Op) (h1 : T * qhat = qhat * T) (h2 : T * phat = phat * T) :
    ∃ c : ℂ, T = c • 1 := by
  have hx : ∀ h, T (Polynomial.X * h) = Polynomial.X * T h := fun h =>
    LinearMap.congr_fun h1 h
  have hm : ∀ h, T h = h * T 1 := by
    intro h
    induction h using Polynomial.induction_on with
    | C a =>
      have : (Polynomial.C a) = a • (1 : Polynomial ℂ) := by
        rw [Polynomial.smul_eq_C_mul, mul_one]
      rw [this, map_smul, smul_mul_assoc, one_mul]
    | add f g hf hg => rw [map_add, hf, hg, add_mul]
    | monomial n a ih =>
      have e : Polynomial.C a * Polynomial.X ^ (n + 1) =
          Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := by ring
      rw [e, hx, ih]; ring
  have hd : Polynomial.derivative (T 1) = 0 := by
    have := LinearMap.congr_fun h2 (Polynomial.X)
    simp only [Module.End.mul_apply, pa, map_smul, Polynomial.derivative_X] at this
    have h3 := smul_right_injective (Polynomial ℂ) (r := -Complex.I)
      (by simp [Complex.I_ne_zero]) this
    rw [hm Polynomial.X, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at h3
    have h4 : Polynomial.X * Polynomial.derivative (T 1) = 0 := by
      linear_combination -h3
    exact (mul_eq_zero.mp h4).resolve_left Polynomial.X_ne_zero
  have hc := Polynomial.eq_C_of_derivative_eq_zero hd
  refine ⟨(T 1).coeff 0, LinearMap.ext fun h => ?_⟩
  rw [hm h, hc]
  simp [Polynomial.smul_eq_C_mul, mul_comm]

private lemma ofNat_C (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Polynomial ℂ) = Polynomial.C (OfNat.ofNat n) := by
  rw [map_ofNat]

private lemma nogo (Q : Obs →ₗ[ℂ] Op) (hQ : IsQuantization 3 Q) : False := by
  obtain ⟨h1, hq, hp, hb⟩ := hQ
  set q : Obs := X 0 with hqd
  set p : Obs := X 1 with hpd
  have dq : q.totalDegree = 1 := totalDegree_X _
  have dp : p.totalDegree = 1 := totalDegree_X _
  have deg : ∀ a b : ℕ, a + b ≤ 3 → (q ^ a * p ^ b).totalDegree ≤ 3 := by
    intro a b hab
    refine le_trans (totalDegree_mul _ _) ?_
    have h5 := totalDegree_pow q a
    have h6 := totalDegree_pow p b
    rw [dq] at h5; rw [dp] at h6; omega
  have br : ∀ a b c d : ℕ, a + b ≤ 3 → c + d ≤ 3 →
      Q (pb (q ^ a * p ^ b) (q ^ c * p ^ d)) = (-Complex.I) •
        (Q (q ^ a * p ^ b) * Q (q ^ c * p ^ d) - Q (q ^ c * p ^ d) * Q (q ^ a * p ^ b)) :=
    fun a b c d h h' => hb _ _ (deg a b h) (deg c d h')
  have pbm : ∀ a b c d : ℕ, pb (q ^ a * p ^ b) (q ^ c * p ^ d) =
      ((a : Obs) * q ^ (a - 1) * p ^ b) * (q ^ c * ((d : Obs) * p ^ (d - 1))) -
      (q ^ a * ((b : Obs) * p ^ (b - 1))) * ((c : Obs) * q ^ (c - 1) * p ^ d) := by
    intro a b c d
    simp only [pb, hqd, hpd, pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  have nsm : ∀ (n : ℕ) (f : Obs), Q ((n : Obs) * f) = (n : ℂ) • Q f := by
    intro n f
    rw [← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
  -- operators with prescribed brackets against position and momentum
  have fix : ∀ (a b : ℕ), a + b ≤ 3 → ∀ R : Op,
      Q (pb (q ^ a * p ^ b) q) = (-Complex.I) • (R * qhat - qhat * R) →
      Q (pb (q ^ a * p ^ b) p) = (-Complex.I) • (R * phat - phat * R) →
      ∃ c : ℂ, Q (q ^ a * p ^ b) = R + c • 1 := by
    intro a b hab R e1 e2
    have k1 := br a b 1 0 hab (by norm_num)
    have k2 := br a b 0 1 hab (by norm_num)
    simp only [pow_one, pow_zero, mul_one, one_mul] at k1 k2
    rw [e1, hq] at k1
    rw [e2, hp] at k2
    have m1 := smul_right_injective Op (r := -Complex.I) (by simp [Complex.I_ne_zero]) k1
    have m2 := smul_right_injective Op (r := -Complex.I) (by simp [Complex.I_ne_zero]) k2
    obtain ⟨c, hc⟩ := schur (Q (q ^ a * p ^ b) - R) (by
        rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]; exact m1.symm)
      (by rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]; exact m2.symm)
    exact ⟨c, by rw [← hc]; abel⟩
  have pbq : ∀ a b : ℕ, pb (q ^ a * p ^ b) q = -((b : Obs) * (q ^ a * p ^ (b - 1))) := by
    intro a b
    have := pbm a b 1 0
    simp only [pow_one, pow_zero, mul_one] at this
    rw [this]; push_cast; ring
  have pbp : ∀ a b : ℕ, pb (q ^ a * p ^ b) p = (a : Obs) * (q ^ (a - 1) * p ^ b) := by
    intro a b
    have := pbm a b 0 1
    simp only [pow_one, pow_zero, one_mul] at this
    rw [this]; push_cast; ring
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  -- degree two up to constants
  obtain ⟨c20, h20⟩ := fix 2 0 (by norm_num) (qhat ^ 2) (by
      rw [pbq]; simp [pow_two, mul_assoc]) (by
      rw [pbp, nsm, show q ^ (2 - 1) * p ^ 0 = q by simp, hq]
      refine LinearMap.ext fun h => ?_
      simp [pow_two, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [← map_pow, I2, map_neg, map_one]
      ring)
  obtain ⟨c02, h02⟩ := fix 0 2 (by norm_num) (phat ^ 2) (by
      rw [pbq, map_neg, nsm, show q ^ 0 * p ^ (2 - 1) = p by simp, hp]
      refine LinearMap.ext fun h => ?_
      simp [pow_two, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [show (Polynomial.C Complex.I) ^ 3 = -Polynomial.C Complex.I by
        rw [← map_pow, pow_succ, I2]; simp]
      ring) (by
      rw [pbp]; simp [pow_two, mul_assoc])
  obtain ⟨c11, h11⟩ := fix 1 1 (by norm_num) S (by
      rw [pbq, map_neg, nsm, show q ^ 1 * p ^ (1 - 1) = q by simp, hq]
      refine LinearMap.ext fun h => ?_
      simp [S, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [← map_pow, I2, map_neg, map_one]
      have : (Polynomial.C (2⁻¹ : ℂ)) * 2 = 1 := by
        rw [ofNat_C 2, ← map_mul]; norm_num
      linear_combination (-(Polynomial.X * h)) * this) (by
      rw [pbp, nsm, show q ^ (1 - 1) * p ^ 1 = p by simp, hp]
      refine LinearMap.ext fun h => ?_
      simp [S, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [← map_pow, I2, map_neg, map_one]
      have : (Polynomial.C (2⁻¹ : ℂ)) * 2 = 1 := by
        rw [ofNat_C 2, ← map_mul]; norm_num
      linear_combination (-(Polynomial.derivative h)) * this)
  have half : (Polynomial.C (2⁻¹ : ℂ)) * 2 = 1 := by
    rw [ofNat_C 2, ← map_mul]; norm_num
  have I3 : (Polynomial.C Complex.I) ^ 3 = -Polynomial.C Complex.I := by
    rw [← map_pow, pow_succ, I2]; simp
  have I4 : (Polynomial.C Complex.I) ^ 4 = 1 := by
    rw [← map_pow, show Complex.I ^ 4 = 1 from Complex.I_pow_four, map_one]
  have I2' : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, I2, map_neg, map_one]
  -- sl2 relations remove the constants
  have shift : ∀ (A B : Op) (a b : ℂ),
      (A + a • 1) * (B + b • 1) - (B + b • 1) * (A + a • 1) = A * B - B * A := by
    intro A B a b
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, mul_comm a b]
    abel
  have e20 : Q (q ^ 2 * p ^ 0) = qhat ^ 2 := by
    have k := br 1 1 2 0 (by norm_num) (by norm_num)
    have : pb (q ^ 1 * p ^ 1) (q ^ 2 * p ^ 0) = -(((2 : ℕ) : Obs) * (q ^ 2 * p ^ 0)) := by
      rw [pbm]; push_cast; ring
    rw [this, map_neg, nsm, h11, h20, shift] at k
    have c : (-Complex.I) • (S * qhat ^ 2 - qhat ^ 2 * S) = -(((2 : ℕ) : ℂ) • qhat ^ 2) := by
      refine LinearMap.ext fun h => ?_
      simp [S, pow_two, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [I2']
      linear_combination (2 * Polynomial.X ^ 2 * h) * half
    rw [c, neg_inj] at k
    rw [h20]
    exact smul_right_injective Op (r := ((2 : ℕ) : ℂ)) (by norm_num) k
  have e02 : Q (q ^ 0 * p ^ 2) = phat ^ 2 := by
    have k := br 1 1 0 2 (by norm_num) (by norm_num)
    have : pb (q ^ 1 * p ^ 1) (q ^ 0 * p ^ 2) = ((2 : ℕ) : Obs) * (q ^ 0 * p ^ 2) := by
      rw [pbm]; push_cast; ring
    rw [this, nsm, h11, h02, shift] at k
    have c : (-Complex.I) • (S * phat ^ 2 - phat ^ 2 * S) = ((2 : ℕ) : ℂ) • phat ^ 2 := by
      refine LinearMap.ext fun h => ?_
      simp [S, pow_two, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [I2', I4]
      linear_combination (-2 * Polynomial.derivative (Polynomial.derivative h)) * half
    rw [c] at k
    rw [h02]
    exact smul_right_injective Op (r := ((2 : ℕ) : ℂ)) (by norm_num) k
  have e11 : Q (q ^ 1 * p ^ 1) = S := by
    have k := br 2 0 0 2 (by norm_num) (by norm_num)
    have : pb (q ^ 2 * p ^ 0) (q ^ 0 * p ^ 2) = ((4 : ℕ) : Obs) * (q ^ 1 * p ^ 1) := by
      rw [pbm]; push_cast; ring
    rw [this, nsm, e20, e02] at k
    have c : (-Complex.I) • (qhat ^ 2 * phat ^ 2 - phat ^ 2 * qhat ^ 2) = ((4 : ℕ) : ℂ) • S := by
      refine LinearMap.ext fun h => ?_
      simp [S, pow_two, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [I3]
      have : (Polynomial.C (2⁻¹ : ℂ)) * 4 = 2 := by
        rw [ofNat_C 4, ofNat_C 2, ← map_mul]; norm_num
      linear_combination (Polynomial.C Complex.I * (h + 2 * Polynomial.X * Polynomial.derivative h)) * this
    rw [c] at k
    exact smul_right_injective Op (r := ((4 : ℕ) : ℂ)) (by norm_num) k
  -- degree three
  obtain ⟨c30, h30⟩ := fix 3 0 (by norm_num) (qhat ^ 3) (by
      rw [pbq]; simp [pow_succ, mul_assoc]) (by
      rw [pbp, nsm, show (3 - 1) = 2 from rfl, e20]
      refine LinearMap.ext fun h => ?_
      simp [pow_succ, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [I2']
      ring)
  obtain ⟨c03, h03⟩ := fix 0 3 (by norm_num) (phat ^ 3) (by
      rw [pbq, map_neg, nsm, show (3 - 1) = 2 from rfl, e02]
      refine LinearMap.ext fun h => ?_
      simp [pow_succ, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [I4, I2']
      ring) (by
      rw [pbp]; simp [pow_succ, mul_assoc])
  have e30 : Q (q ^ 3 * p ^ 0) = qhat ^ 3 := by
    have k := br 1 1 3 0 (by norm_num) (by norm_num)
    have : pb (q ^ 1 * p ^ 1) (q ^ 3 * p ^ 0) = -(((3 : ℕ) : Obs) * (q ^ 3 * p ^ 0)) := by
      rw [pbm]; push_cast; ring
    rw [this, map_neg, nsm, e11, h30] at k
    have s0 := shift S (qhat ^ 3) 0 c30
    simp only [zero_smul, add_zero] at s0
    rw [s0] at k
    have c : (-Complex.I) • (S * qhat ^ 3 - qhat ^ 3 * S) = -(((3 : ℕ) : ℂ) • qhat ^ 3) := by
      refine LinearMap.ext fun h => ?_
      simp [S, pow_succ, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [I2']
      linear_combination (3 * Polynomial.X ^ 3 * h) * half
    rw [c, neg_inj] at k
    rw [h30]
    exact smul_right_injective Op (r := ((3 : ℕ) : ℂ)) (by norm_num) k
  have e03 : Q (q ^ 0 * p ^ 3) = phat ^ 3 := by
    have k := br 1 1 0 3 (by norm_num) (by norm_num)
    have : pb (q ^ 1 * p ^ 1) (q ^ 0 * p ^ 3) = ((3 : ℕ) : Obs) * (q ^ 0 * p ^ 3) := by
      rw [pbm]; push_cast; ring
    rw [this, nsm, e11, h03] at k
    have s0 := shift S (phat ^ 3) 0 c03
    simp only [zero_smul, add_zero] at s0
    rw [s0] at k
    have c : (-Complex.I) • (S * phat ^ 3 - phat ^ 3 * S) = ((3 : ℕ) : ℂ) • phat ^ 3 := by
      refine LinearMap.ext fun h => ?_
      simp [S, pow_succ, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
      ring_nf
      try simp only [one_div]
      simp only [I3, show (Polynomial.C Complex.I) ^ 5 = Polynomial.C Complex.I by
        rw [pow_succ, I4, one_mul]]
      linear_combination (-3 * Polynomial.C Complex.I *
        Polynomial.derivative (Polynomial.derivative (Polynomial.derivative h))) * half
    rw [c] at k
    rw [h03]
    exact smul_right_injective Op (r := ((3 : ℕ) : ℂ)) (by norm_num) k
  -- mixed cubics
  have e21 : Q (q ^ 2 * p ^ 1) = (6⁻¹ : ℂ) • (-Complex.I) • (qhat ^ 3 * phat ^ 2 - phat ^ 2 * qhat ^ 3) := by
    have k := br 3 0 0 2 (by norm_num) (by norm_num)
    have : pb (q ^ 3 * p ^ 0) (q ^ 0 * p ^ 2) = ((6 : ℕ) : Obs) * (q ^ 2 * p ^ 1) := by
      rw [pbm]; push_cast; ring
    rw [this, nsm, e30, e02] at k
    rw [← k, smul_smul]; norm_num
  have e12 : Q (q ^ 1 * p ^ 2) = (6⁻¹ : ℂ) • (-Complex.I) • (qhat ^ 2 * phat ^ 3 - phat ^ 3 * qhat ^ 2) := by
    have k := br 2 0 0 3 (by norm_num) (by norm_num)
    have : pb (q ^ 2 * p ^ 0) (q ^ 0 * p ^ 3) = ((6 : ℕ) : Obs) * (q ^ 1 * p ^ 2) := by
      rw [pbm]; push_cast; ring
    rw [this, nsm, e20, e03] at k
    rw [← k, smul_smul]; norm_num
  have k1 := br 3 0 0 3 (by norm_num) (by norm_num)
  have k2 := br 2 1 1 2 (by norm_num) (by norm_num)
  have rel : pb (q ^ 3 * p ^ 0) (q ^ 0 * p ^ 3) =
      ((3 : ℕ) : Obs) * pb (q ^ 2 * p ^ 1) (q ^ 1 * p ^ 2) := by
    rw [pbm, pbm]; push_cast; ring
  rw [rel, nsm, k2, e30, e03, e21, e12] at k1
  have := congrArg (fun T : Op => Polynomial.eval 0 (T 1)) k1
  simp [pow_succ, qa, pa, Polynomial.derivative_mul] at this
  ring_nf at this
  simp [Complex.ext_iff, pow_succ] at this

private noncomputable def val (s : Fin 2 →₀ ℕ) : Op :=
  if s 0 = 0 ∧ s 1 = 0 then 1
  else if s 0 = 1 ∧ s 1 = 0 then qhat
  else if s 0 = 0 ∧ s 1 = 1 then phat
  else if s 0 = 2 ∧ s 1 = 0 then qhat ^ 2
  else if s 0 = 0 ∧ s 1 = 2 then phat ^ 2
  else if s 0 = 1 ∧ s 1 = 1 then S
  else 0

private noncomputable def Q0 : Obs →ₗ[ℂ] Op := (basisMonomials (Fin 2) ℂ).constr ℂ val

private lemma Q0m (a b : ℕ) :
    Q0 (X 0 ^ a * X 1 ^ b) = val (Finsupp.single 0 a + Finsupp.single 1 b) := by
  have : (X 0 ^ a * X 1 ^ b : Obs) =
      (basisMonomials (Fin 2) ℂ) (Finsupp.single 0 a + Finsupp.single 1 b) := by
    rw [coe_basisMonomials]
    simp only [X_pow_eq_monomial, monomial_mul, mul_one]
  rw [this]
  exact (basisMonomials (Fin 2) ℂ).constr_basis ℂ val _

private def gens : Set Obs :=
  {X 0 ^ 0 * X 1 ^ 0, X 0 ^ 1 * X 1 ^ 0, X 0 ^ 0 * X 1 ^ 1,
   X 0 ^ 2 * X 1 ^ 0, X 0 ^ 0 * X 1 ^ 2, X 0 ^ 1 * X 1 ^ 1}

private lemma mem_gens (f : Obs) (hf : f.totalDegree ≤ 2) : f ∈ Submodule.span ℂ gens := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have h2 : s 0 + s 1 ≤ 2 := by
    have := (le_totalDegree hs).trans hf
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have e : (monomial s (coeff s f) : Obs) = (coeff s f) • (X 0 ^ (s 0) * X 1 ^ (s 1)) := by
    have hs' : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hs']
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, smul_monomial]
    simp [← hs']
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) ∨
      (s 0 = 2 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 2) ∨ (s 0 = 1 ∧ s 1 = 1) := by omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a, b] <;> simp [gens]

private noncomputable def L : Obs →ₗ[ℂ] Obs →ₗ[ℂ] Op :=
  LinearMap.mk₂ ℂ (fun f g => Q0 (pb f g) - (-Complex.I) • (Q0 f * Q0 g - Q0 g * Q0 f))
    (by
      intro a b c
      simp only [pb, map_add, add_mul, mul_add]
      rw [show pderiv 0 a * pderiv 1 c + pderiv 0 b * pderiv 1 c -
          (pderiv 1 a * pderiv 0 c + pderiv 1 b * pderiv 0 c) =
          (pderiv 0 a * pderiv 1 c - pderiv 1 a * pderiv 0 c) +
          (pderiv 0 b * pderiv 1 c - pderiv 1 b * pderiv 0 c) by ring, map_add]
      module)
    (by
      intro t a c
      simp only [pb, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul]
      module)
    (by
      intro a b c
      simp only [pb, map_add, add_mul, mul_add]
      rw [show pderiv 0 a * pderiv 1 b + pderiv 0 a * pderiv 1 c -
          (pderiv 1 a * pderiv 0 b + pderiv 1 a * pderiv 0 c) =
          (pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b) +
          (pderiv 0 a * pderiv 1 c - pderiv 1 a * pderiv 0 c) by ring, map_add]
      module)
    (by
      intro t a c
      simp only [pb, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul]
      module)

set_option maxHeartbeats 4000000 in
private lemma L_gens (f g : Obs) (hf : f ∈ gens) (hg : g ∈ gens) : L f g = 0 := by
  have pbm : ∀ a b c d : ℕ, pb (X 0 ^ a * X 1 ^ b) (X 0 ^ c * X 1 ^ d) =
      ((a * d : ℕ) : ℂ) • (X 0 ^ (a - 1 + c) * X 1 ^ (b + (d - 1))) -
      ((b * c : ℕ) : ℂ) • (X 0 ^ (a + (c - 1)) * X 1 ^ (b - 1 + d)) := by
    intro a b c d
    simp only [pb, pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    push_cast
    ring
  have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have I5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, I4, one_mul]
  simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hf hg
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · show Q0 (pb _ _) - (-Complex.I) • (Q0 _ * Q0 _ - Q0 _ * Q0 _) = 0
    rw [sub_eq_zero, pbm]
    simp only [map_sub, map_smul, Q0m]
    refine LinearMap.ext fun h => ?_
    simp [val, S, pow_two, qa, pa, Polynomial.derivative_mul, Polynomial.smul_eq_C_mul, map_ofNat]
    try (refine Polynomial.funext fun z => ?_
         simp
         try ring_nf
         try simp only [Complex.I_sq, I3, I4, I5]
         try ring)

private lemma exist : IsQuantization 2 Q0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Q0m 0 0
    simpa [val] using this
  · have := Q0m 1 0
    simpa [val] using this
  · have := Q0m 0 1
    simpa [val] using this
  · intro f g hf hg
    have key : ∀ f ∈ Submodule.span ℂ gens, ∀ g ∈ Submodule.span ℂ gens, L f g = 0 := by
      intro f hf g hg
      induction hf using Submodule.span_induction with
      | mem x hx =>
        induction hg using Submodule.span_induction with
        | mem y hy => exact L_gens x y hx hy
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul t a _ ha => rw [map_smul, ha, smul_zero]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul t a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
    have := key f (mem_gens f hf) g (mem_gens g hg)
    exact sub_eq_zero.mp this

theorem OMA.solution : type_of% @OMA.S_mo_85541.main :=
  ⟨fun ⟨Q, hQ⟩ => nogo Q hQ, ⟨Q0, exist⟩⟩

import OMAStatements.S_mo_379475

open Polynomial OMA.S_mo_379475

namespace OMAaux379475

section ring
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

noncomputable def gen (rho : R →ₐ[k] R[X]) (h : IsAdditiveGroupAction rho) : Derivation k R R :=
  Derivation.mk'
    { toFun := fun r => (rho r).coeff 1
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    (fun a b => by
      have h0 : ∀ r, (rho r).coeff 0 = r := fun r => by
        rw [coeff_zero_eq_eval_zero]; exact h.zero_act r
      change (rho (a * b)).coeff 1 = a • (rho b).coeff 1 + b • (rho a).coeff 1
      rw [map_mul, Polynomial.mul_coeff_one, h0, h0, smul_eq_mul, smul_eq_mul]
      ring)

lemma gen_apply (rho : R →ₐ[k] R[X]) (h : IsAdditiveGroupAction rho) (r : R) :
    gen rho h r = (rho r).coeff 1 := rfl

noncomputable def cf (D : Derivation k R R) (f : R[X]) : R[X] :=
  f.sum fun n a => monomial n (D a)

lemma cf_coeff (D : Derivation k R R) (f : R[X]) (n : ℕ) :
    (cf D f).coeff n = D (f.coeff n) := by
  unfold cf
  rw [Polynomial.sum_def, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' f.support n]
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, map_zero]

lemma cf_monomial (D : Derivation k R R) (n : ℕ) (a : R) :
    cf D (monomial n a) = monomial n (D a) := by
  ext i
  rw [cf_coeff, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

lemma cf_add (D : Derivation k R R) (f g : R[X]) : cf D (f + g) = cf D f + cf D g := by
  ext i; simp [cf_coeff]

lemma cf_smul (D : Derivation k R R) (c : k) (f : R[X]) : cf D (c • f) = c • cf D f := by
  ext i; simp [cf_coeff]

lemma cf_mul (D : Derivation k R R) (f g : R[X]) :
    cf D (f * g) = f * cf D g + g * cf D f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, cf_add, hp, hq, cf_add]; ring
  | monomial n a =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add, cf_add, hp, hq, cf_add]; ring
    | monomial m b =>
      simp only [monomial_mul_monomial, cf_monomial, Derivation.leibniz, smul_eq_mul, map_add]
      rw [add_comm m n]

noncomputable def th (D : Derivation k R R) : Derivation k R[X] R[X] :=
  Derivation.mk'
    { toFun := fun f => derivative f - cf D f
      map_add' := fun f g => by rw [derivative_add, cf_add]; ring
      map_smul' := fun c f => by
        rw [derivative_smul, cf_smul, RingHom.id_apply, smul_sub] }
    (fun f g => by
      change derivative (f * g) - cf D (f * g) =
        f • (derivative g - cf D g) + g • (derivative f - cf D f)
      rw [derivative_mul, cf_mul, smul_eq_mul, smul_eq_mul]
      ring)

lemma th_apply (D : Derivation k R R) (f : R[X]) : th D f = derivative f - cf D f := rfl

lemma th_monomial (D : Derivation k R R) (n : ℕ) (a : R) :
    th D (monomial n a) = n • monomial (n - 1) a - monomial n (D a) := by
  rw [th_apply, cf_monomial, derivative_monomial, ← map_nsmul, nsmul_eq_mul, mul_comm]

lemma th_X (D : Derivation k R R) : th D X = 1 := by
  rw [← monomial_one_one_eq_X, th_monomial]
  simp

/-- comparison of coefficients in the associativity of the action -/
lemma coeff_shift (f : R[X]) (n : ℕ) :
    ((f.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) (X + C X)).coeff n).coeff 1 =
      ((n + 1 : ℕ) : R) * f.coeff (n + 1) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, coeff_add, coeff_add, hp, hq, coeff_add]; ring
  | monomial m a =>
    rw [eval₂_monomial, RingHom.comp_apply, coeff_C_mul, coeff_X_add_C_pow, coeff_C_mul,
      ← C_eq_natCast, coeff_mul_C, coeff_X_pow, coeff_monomial]
    by_cases hm : m = n + 1
    · subst hm
      have : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
      simp [this]
      ring
    · have : ¬ (1 = m - n) := by omega
      simp [hm, this]

lemma coeff_one_shift (f : R[X]) :
    (f.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) (X + C X)).coeff 1 =
      derivative f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, coeff_add, hp, hq, derivative_add]
  | monomial m a =>
    rw [eval₂_monomial, RingHom.comp_apply, coeff_C_mul, coeff_X_add_C_pow, derivative_monomial,
      Nat.choose_one_right, ← C_mul_X_pow_eq_monomial, C_mul, C_eq_natCast]
    ring

variable (rho : R →ₐ[k] R[X]) (h : IsAdditiveGroupAction rho)
include h

lemma coeff_zero' (r : R) : (rho r).coeff 0 = r := by
  rw [coeff_zero_eq_eval_zero]; exact h.zero_act r

lemma gen_coeff (r : R) (n : ℕ) :
    gen rho h ((rho r).coeff n) = ((n + 1 : ℕ) : R) * (rho r).coeff (n + 1) := by
  rw [← coeff_shift, ← h.add_act, coeff_map, gen_apply]
  rfl

lemma rho_gen (r : R) : rho (gen rho h r) = derivative (rho r) := by
  rw [← coeff_one_shift, ← h.add_act, coeff_map, gen_apply]
  rfl

lemma th_rho (r : R) : th (gen rho h) (rho r) = 0 := by
  rw [th_apply, sub_eq_zero]
  ext n
  rw [cf_coeff, gen_coeff, coeff_derivative]
  push_cast
  ring

lemma der_zero [CharZero k] (E : Derivation k R[X] R[X]) (hE : ∀ r, E (rho r) = 0)
    (hX : E X = 0) : E = 0 := by
  have hmon : ∀ (n : ℕ) (a : R), E (monomial n a) = X ^ n * E (C a) := by
    intro n a
    rw [← C_mul_X_pow_eq_monomial, E.leibniz, E.leibniz_pow, hX]
    simp
  have step : ∀ (N : ℕ) (r : R), (∀ n, N ≤ n → (rho r).coeff n = 0) → E (C r) = 0 := by
    intro N
    induction N with
    | zero =>
      intro r hr
      have := hr 0 le_rfl
      rw [coeff_zero' rho h] at this
      rw [this, map_zero, map_zero]
    | succ N ih =>
      intro r hr
      have hD : ∀ s : R, (∀ n, N + 1 ≤ n → (rho s).coeff n = 0) →
          ∀ n, N ≤ n → (rho (gen rho h s)).coeff n = 0 := by
        intro s hs n hn
        rw [rho_gen, coeff_derivative, hs (n + 1) (by omega), zero_mul]
      have hsc : ∀ n, (rho r).coeff (n + 1) =
          ((n + 1 : ℕ) : k)⁻¹ • gen rho h ((rho r).coeff n) := by
        intro n
        have hne : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [gen_coeff, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
          inv_mul_cancel₀ hne, one_smul]
      have hc : ∀ n i, N + 1 ≤ i → (rho ((rho r).coeff n)).coeff i = 0 := by
        intro n
        induction n with
        | zero => intro i hi; rw [coeff_zero' rho h]; exact hr i hi
        | succ n ihn =>
          intro i hi
          rw [hsc, map_smul, coeff_smul, hD _ ihn i (by omega), smul_zero]
      have hE1 : ∀ n, E (C ((rho r).coeff (n + 1))) = 0 := by
        intro n
        rw [hsc, ← smul_C, E.map_smul, ih _ (hD _ (hc n)), smul_zero]
      have h0 := hE r
      rw [(rho r).as_sum_range' ((rho r).natDegree + 1) (Nat.lt_succ_self _), map_sum,
        Finset.sum_range_succ'] at h0
      rw [Finset.sum_eq_zero (fun n _ => by rw [hmon, hE1, mul_zero]), zero_add, hmon,
        coeff_zero' rho h, pow_zero, one_mul] at h0
      exact h0
  have hC : ∀ r, E (C r) = 0 := fun r =>
    step ((rho r).natDegree + 1) r fun n hn => coeff_eq_zero_of_natDegree_lt (by omega)
  ext f : 1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]; simp
  | monomial n a => rw [hmon, hC, mul_zero]; rfl

lemma der_unique [CharZero k] (E : Derivation k R[X] R[X]) (hE : ∀ r, E (rho r) = 0) :
    E = E X • th (gen rho h) := by
  rw [← sub_eq_zero]
  apply der_zero rho h
  · intro r
    rw [Derivation.sub_apply, Derivation.smul_apply, hE, th_rho, smul_zero, sub_zero]
  · rw [Derivation.sub_apply, Derivation.smul_apply, th_X, smul_eq_mul, mul_one, sub_self]

end ring

section module
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

noncomputable def sl (k R : Type) {M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] (n : ℕ) :
    M →ₗ[k] PolynomialModule R M :=
  (PolynomialModule.coeffLinearEquiv R k).symm.toLinearMap.comp (Finsupp.lsingle n)

lemma sl_apply (n : ℕ) (m : M) : sl k R n m = PolynomialModule.single R n m := rfl

noncomputable def dR (δ : Module.End k M) : PolynomialModule R M →ₗ[k] PolynomialModule R M :=
  (Finsupp.lsum k fun n => n • sl k R (n - 1) - (sl k R n).comp δ).comp
    (PolynomialModule.coeffLinearEquiv R k).toLinearMap

lemma dR_single (δ : Module.End k M) (n : ℕ) (m : M) :
    dR (R := R) δ (PolynomialModule.single R n m) =
      n • PolynomialModule.single R (n - 1) m - PolynomialModule.single R n (δ m) := by
  change (Finsupp.lsum k fun n => n • sl k R (n - 1) - (sl k R n).comp δ)
    (Finsupp.single n m) = _
  rw [Finsupp.lsum_single]
  rfl

lemma dR_coeff (δ : Module.End k M) (v : PolynomialModule R M) (n : ℕ) :
    (dR δ v).coeff n = (n + 1) • v.coeff (n + 1) - δ (v.coeff n) := by
  induction v using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have hxy : ∀ i, (x + y).coeff i = x.coeff i + y.coeff i := fun _ => rfl
    have hxy' : (dR δ x + dR δ y).coeff n = (dR δ x).coeff n + (dR δ y).coeff n := rfl
    rw [map_add, hxy', hx, hy, hxy, hxy, δ.map_add, smul_add]
    abel
  | single i m =>
    have hxy : ∀ a b : PolynomialModule R M, (a - b).coeff n = a.coeff n - b.coeff n :=
      fun _ _ => rfl
    have hsm : ∀ a : PolynomialModule R M, (i • a).coeff n = i • a.coeff n := fun _ => rfl
    rw [dR_single, hxy, hsm]
    simp only [PolynomialModule.coeff_single, Finsupp.single_apply]
    rcases i with _ | i
    · by_cases h0 : 0 = n
      · subst h0; simp
      · simp [h0]
    · by_cases h1 : i = n
      · subst h1; simp
      · by_cases h2 : i + 1 = n
        · subst h2; simp
        · simp [h1, h2]

lemma eval_zero_eq (v : PolynomialModule R M) :
    PolynomialModule.eval (0 : R) v = v.coeff 0 := by
  induction v using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]; rfl
  | single i m =>
    rw [PolynomialModule.eval_single, PolynomialModule.coeff_single, Finsupp.single_apply]
    rcases i with _ | i <;> simp

lemma dR_smul (D : Derivation k R R) (δ : Module.End k M)
    (hδ : ∀ (r : R) (m : M), δ (r • m) = D r • m + r • δ m) (f : R[X])
    (v : PolynomialModule R M) : dR δ (f • v) = th D f • v + f • dR δ v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul, add_smul]; abel
  | monomial i r =>
    induction v using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]; abel
    | single j m =>
      have h1 : (i : ℕ) • PolynomialModule.single R (i - 1 + j) (r • m) =
          i • PolynomialModule.single R (i + j - 1) (r • m) := by
        rcases i with _ | i
        · simp
        · congr 2; omega
      have h2 : (j : ℕ) • PolynomialModule.single R (i + (j - 1)) (r • m) =
          j • PolynomialModule.single R (i + j - 1) (r • m) := by
        rcases j with _ | j
        · simp
        · congr 2
      rw [PolynomialModule.monomial_smul_single, dR_single, dR_single, th_monomial, sub_smul,
        smul_sub, smul_assoc, smul_comm (monomial i r) j, PolynomialModule.monomial_smul_single,
        PolynomialModule.monomial_smul_single, PolynomialModule.monomial_smul_single,
        PolynomialModule.monomial_smul_single, h1, h2, hδ, add_smul]
      have h3 : PolynomialModule.single R (i + j) (D r • m + r • δ m) =
          PolynomialModule.single R (i + j) (D r • m) +
            PolynomialModule.single R (i + j) (r • δ m) :=
        map_add (sl k R (i + j)) _ _
      rw [h3]
      abel

lemma vanish (v : PolynomialModule R M) : ∃ N, ∀ n, N ≤ n → v.coeff n = 0 := by
  obtain ⟨N, hN⟩ := v.coeff.support.exists_nat_subset_range
  refine ⟨N, fun n hn => ?_⟩
  by_contra hne
  have := Finset.mem_range.mp (hN (Finsupp.mem_support_iff.mpr hne))
  omega

lemma ps (δ : Module.End k M) (n : ℕ) (m : M) : (δ ^ (n + 1)) m = δ ((δ ^ n) m) := by
  rw [pow_succ', Module.End.mul_apply]

variable [CharZero k]

lemma fne (n : ℕ) : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero

lemma up (δ : Module.End k M) (a b : M) (n : ℕ) (x y : M)
    (h : (n + 1) • a - δ b = x) (hb : (n.factorial : k) • b = y) :
    ((n + 1).factorial : k) • a = δ y + (n.factorial : k) • x := by
  rw [← h, ← hb, map_smul, smul_sub, Nat.factorial_succ, Nat.cast_mul, mul_comm, mul_smul,
    Nat.cast_smul_eq_nsmul k (n + 1) a]
  abel

lemma ker_formula (δ : Module.End k M) (v : PolynomialModule R M) (hv : dR δ v = 0) (n : ℕ) :
    (n.factorial : k) • v.coeff n = (δ ^ n) (v.coeff 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := dR_coeff δ v n
    rw [hv] at h
    rw [up δ _ _ n 0 _ h.symm ih, smul_zero, add_zero, ps]

noncomputable def kerMap (δ : Module.End k M) :
    LinearMap.ker (dR (R := R) δ) →ₗ[k] Module.End.maxGenEigenspace δ 0 :=
  LinearMap.codRestrict _
    { toFun := fun v => (v : PolynomialModule R M).coeff 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun v => by
      rw [Module.End.mem_maxGenEigenspace]
      obtain ⟨N, hN⟩ := vanish (v : PolynomialModule R M)
      refine ⟨N, ?_⟩
      rw [zero_smul, sub_zero]
      have := ker_formula δ v.1 v.2 N
      rw [hN N le_rfl, smul_zero] at this
      exact this.symm)

lemma kerMap_apply (δ : Module.End k M) (v : LinearMap.ker (dR (R := R) δ)) :
    (kerMap δ v : M) = (v : PolynomialModule R M).coeff 0 := rfl

lemma kerMap_bij (δ : Module.End k M) : Function.Bijective (kerMap (R := R) δ) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : (v : PolynomialModule R M).coeff 0 = 0 := by
      rw [← kerMap_apply, hv]; rfl
    apply Subtype.ext
    apply PolynomialModule.ext
    ext n
    have := ker_formula δ v.1 v.2 n
    rw [h0, map_zero, smul_eq_zero] at this
    exact this.resolve_left (fne n)
  · rintro ⟨m, hm⟩
    rw [Module.End.mem_maxGenEigenspace] at hm
    obtain ⟨N, hN⟩ := hm
    rw [zero_smul, sub_zero] at hN
    have hN' : ∀ n, N ≤ n → (δ ^ n) m = 0 := by
      intro n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm, pow_add, Module.End.mul_apply, hN, map_zero]
    let v : PolynomialModule R M :=
      ∑ i ∈ Finset.range N, PolynomialModule.single R i ((i.factorial : k)⁻¹ • (δ ^ i) m)
    have hv : ∀ n, v.coeff n = (n.factorial : k)⁻¹ • (δ ^ n) m := by
      intro n
      simp only [v, PolynomialModule.coeff_sum, Finsupp.finsetSum_apply,
        PolynomialModule.coeff_single, Finsupp.single_apply]
      rw [Finset.sum_ite_eq' (Finset.range N) n]
      split_ifs with hn
      · rfl
      · rw [hN' n (by simpa using hn), smul_zero]
    have hd : dR δ v = 0 := by
      apply PolynomialModule.ext
      ext n
      rw [dR_coeff, hv, hv, map_smul, ← ps, ← Nat.cast_smul_eq_nsmul k, smul_smul]
      have : ((n + 1 : ℕ) : k) * ((n + 1).factorial : k)⁻¹ = (n.factorial : k)⁻¹ := by
        have h1 : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
      rw [this, sub_self]
      rfl
    refine ⟨⟨v, hd⟩, Subtype.ext ?_⟩
    rw [kerMap_apply]
    change v.coeff 0 = m
    rw [hv]
    simp

lemma rel (δ : Module.End k M) (n : ℕ) (m : M) :
    (n + 1) • PolynomialModule.single R n m - PolynomialModule.single R (n + 1) (δ m) ∈
      LinearMap.range (dR (R := R) δ) :=
  ⟨PolynomialModule.single R (n + 1) m, by rw [dR_single, Nat.add_sub_cancel]⟩

lemma raise (δ : Module.End k M) (j n : ℕ) (m : M) :
    ∃ c : k, PolynomialModule.single R n m - PolynomialModule.single R (n + j) (c • (δ ^ j) m) ∈
      LinearMap.range (dR (R := R) δ) := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 : ((n + j + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine ⟨((n + j + 1 : ℕ) : k)⁻¹ * c, ?_⟩
    have h2 := Submodule.smul_mem _ ((n + j + 1 : ℕ) : k)⁻¹ (rel (R := R) δ (n + j) (c • (δ ^ j) m))
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ h1, one_smul,
      ← sl_apply (k := k) (n + j + 1), ← (sl k R (n + j + 1)).map_smul, sl_apply, δ.map_smul,
      smul_smul, ← ps] at h2
    have h3 := Submodule.add_mem _ hc h2
    rw [sub_add_sub_cancel] at h3
    exact h3

lemma repr (δ : Module.End k M) (v : PolynomialModule R M) :
    ∃ (n : ℕ) (m : M), v - PolynomialModule.single R n m ∈ LinearMap.range (dR (R := R) δ) := by
  induction v using PolynomialModule.induction_linear with
  | zero =>
    refine ⟨0, 0, ?_⟩
    have : PolynomialModule.single R 0 (0 : M) = 0 := map_zero (sl k R 0)
    rw [this, sub_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    obtain ⟨n, m, h1⟩ := hx
    obtain ⟨n', m', h2⟩ := hy
    obtain ⟨c, h3⟩ := raise (R := R) δ n' n m
    obtain ⟨c', h4⟩ := raise (R := R) δ n n' m'
    refine ⟨n + n', c • (δ ^ n') m + c' • (δ ^ n) m', ?_⟩
    rw [add_comm n' n] at h4
    have h5 : PolynomialModule.single R (n + n') (c • (δ ^ n') m + c' • (δ ^ n) m') =
        PolynomialModule.single R (n + n') (c • (δ ^ n') m) +
          PolynomialModule.single R (n + n') (c' • (δ ^ n) m') := map_add (sl k R (n + n')) _ _
    have h6 := Submodule.add_mem _ (Submodule.add_mem _ h1 h3) (Submodule.add_mem _ h2 h4)
    rw [sub_add_sub_cancel, sub_add_sub_cancel] at h6
    rw [h5, add_sub_add_comm]
    exact h6
  | single n m => exact ⟨n, m, by rw [sub_self]; exact Submodule.zero_mem _⟩

lemma deep (δ : Module.End k M) (n : ℕ) (x : M) :
    PolynomialModule.single R n ((δ ^ (n + 1)) x) ∈ LinearMap.range (dR (R := R) δ) := by
  induction n with
  | zero =>
    refine ⟨-PolynomialModule.single R 0 x, ?_⟩
    rw [map_neg, dR_single]
    simp
  | succ n ih =>
    have h1 := rel (R := R) δ n ((δ ^ (n + 1)) x)
    have h2 := Submodule.sub_mem _ (Submodule.smul_mem _ ((n + 1 : ℕ) : k) ih) h1
    rw [Nat.cast_smul_eq_nsmul k, sub_sub_cancel, ← ps] at h2
    exact h2

lemma vanish_iff (δ : Module.End k M) (n : ℕ) (m : M) :
    PolynomialModule.single R n m ∈ LinearMap.range (dR (R := R) δ) ↔
      ∃ (j : ℕ) (x : M), (δ ^ j) m = (δ ^ (j + n + 1)) x := by
  constructor
  · rintro ⟨w, hw⟩
    have hc : ∀ i, (i + 1) • w.coeff (i + 1) - δ (w.coeff i) = if n = i then m else 0 := by
      intro i
      rw [← dR_coeff, hw, PolynomialModule.coeff_single, Finsupp.single_apply]
    have h1 : ∀ i, i ≤ n → (i.factorial : k) • w.coeff i = (δ ^ i) (w.coeff 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h := hc i
        rw [if_neg (by omega)] at h
        rw [up δ _ _ i 0 _ h (ih (by omega)), smul_zero, add_zero, ps]
    have h2 : ∀ j, ((n + 1 + j).factorial : k) • w.coeff (n + 1 + j) =
        (δ ^ j) ((δ ^ (n + 1)) (w.coeff 0) + (n.factorial : k) • m) := by
      intro j
      induction j with
      | zero =>
        have h := hc n
        rw [if_pos rfl] at h
        rw [add_zero, up δ _ _ n m _ h (h1 n le_rfl), ps, pow_zero, Module.End.one_apply]
      | succ j ih =>
        have h := hc (n + 1 + j)
        rw [if_neg (by omega)] at h
        rw [← add_assoc, up δ _ _ (n + 1 + j) 0 _ h ih, smul_zero, add_zero]
        exact (ps δ j _).symm
    obtain ⟨N, hN⟩ := vanish w
    have h3 := h2 N
    rw [hN _ (by omega), smul_zero, map_add, map_smul, ← Module.End.mul_apply, ← pow_add] at h3
    refine ⟨N, -((n.factorial : k)⁻¹ • w.coeff 0), ?_⟩
    have h4 : (n.factorial : k) • (δ ^ N) m = -(δ ^ (N + (n + 1))) (w.coeff 0) :=
      (neg_eq_of_add_eq_zero_right h3.symm).symm
    rw [map_neg, map_smul, ← smul_neg, add_assoc, ← h4, smul_smul, inv_mul_cancel₀ (fne n),
      one_smul]
  · rintro ⟨j, x, hx⟩
    obtain ⟨c, hc⟩ := raise (R := R) δ j n (m - (δ ^ (n + 1)) x)
    have h0 : (δ ^ j) (m - (δ ^ (n + 1)) x) = 0 := by
      rw [map_sub, hx, ← Module.End.mul_apply, ← pow_add, add_assoc, sub_self]
    have hz : PolynomialModule.single R (n + j) (0 : M) = 0 := map_zero (sl k R (n + j))
    rw [h0, smul_zero, hz, sub_zero] at hc
    have h1 := Submodule.add_mem _ hc (deep (R := R) δ n x)
    have h2 : PolynomialModule.single R n (m - (δ ^ (n + 1)) x) +
        PolynomialModule.single R n ((δ ^ (n + 1)) x) = PolynomialModule.single R n m := by
      rw [← sl_apply (k := k), ← sl_apply (k := k), ← map_add, sub_add_cancel]
      rfl
    rw [h2] at h1
    exact h1

end module

end OMAaux379475

open OMAaux379475 in
theorem OMA.solution : type_of% @OMA.S_mo_379475.main := by
  intro k R _ _ _ _ rho h
  refine ⟨gen rho h, fun r => rfl, th (gen rho h), th_monomial _, th_X _, th_rho rho h,
    der_unique rho h, ?_⟩
  intro M _ _ _ _ F
  have hs := dR_smul (R := R) (gen rho h) (F.nabla (gen rho h)) (F.leibniz (gen rho h))
  refine ⟨dR (F.nabla (gen rho h)), dR_single _, hs, ?_, ?_, ?_, repr _, vanish_iff _⟩
  · intro r v
    rw [hs, th_rho, zero_smul, zero_add]
  · refine ⟨LinearEquiv.ofBijective (kerMap _) (kerMap_bij _), fun v => ?_⟩
    rw [eval_zero_eq]
    rfl
  · intro r v
    rw [PolynomialModule.eval_smul, h.zero_act]

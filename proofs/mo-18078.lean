import OMAStatements.S_mo_18078

/-!
# sl2 on the base affine space

Source: https://mathoverflow.net/questions/18078
Credit: @Kay0k1

All operator identities are linear, so they are checked on the monomials x^a y^b. Irreducibility
of the degree n part follows by raising a nonzero element to a multiple of x^n and then lowering.
-/

open MvPolynomial

private noncomputable def mo18078m (a b : ℕ) : MvPolynomial (Fin 2) ℂ := X 0 ^ a * X 1 ^ b

private lemma mo18078_d0 (a b : ℕ) :
    pderiv 0 (mo18078m a b) = (a : ℂ) • mo18078m (a - 1) b := by
  simp [mo18078m, pderiv_mul, pderiv_pow, smul_eq_C_mul]
  ring

private lemma mo18078_d1 (a b : ℕ) :
    pderiv 1 (mo18078m a b) = (b : ℂ) • mo18078m a (b - 1) := by
  simp [mo18078m, pderiv_mul, pderiv_pow, smul_eq_C_mul]
  ring

private lemma mo18078_x0 (a b : ℕ) : X 0 * mo18078m a b = mo18078m (a + 1) b := by
  unfold mo18078m; ring

private lemma mo18078_x1 (a b : ℕ) : X 1 * mo18078m a b = mo18078m a (b + 1) := by
  unfold mo18078m; ring

private noncomputable def mo18078e : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (LinearMap.mulLeft ℂ (X 0)).comp (pderiv 1).toLinearMap

private noncomputable def mo18078f : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (LinearMap.mulLeft ℂ (X 1)).comp (pderiv 0).toLinearMap

private noncomputable def mo18078x : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (LinearMap.mulLeft ℂ (X 0)).comp (pderiv 0).toLinearMap

private noncomputable def mo18078y : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (LinearMap.mulLeft ℂ (X 1)).comp (pderiv 1).toLinearMap

private lemma mo18078_e (a b : ℕ) :
    mo18078e (mo18078m a b) = (b : ℂ) • mo18078m (a + 1) (b - 1) := by
  change X 0 * pderiv 1 (mo18078m a b) = _
  rw [mo18078_d1, mul_smul_comm, mo18078_x0]

private lemma mo18078_f (a b : ℕ) :
    mo18078f (mo18078m a b) = (a : ℂ) • mo18078m (a - 1) (b + 1) := by
  change X 1 * pderiv 0 (mo18078m a b) = _
  rw [mo18078_d0, mul_smul_comm, mo18078_x1]

private lemma mo18078_x (a b : ℕ) :
    mo18078x (mo18078m a b) = (a : ℂ) • mo18078m a b := by
  change X 0 * pderiv 0 (mo18078m a b) = _
  rw [mo18078_d0, mul_smul_comm, mo18078_x0]
  cases a with
  | zero => simp
  | succ a => simp

private lemma mo18078_y (a b : ℕ) :
    mo18078y (mo18078m a b) = (b : ℂ) • mo18078m a b := by
  change X 1 * pderiv 1 (mo18078m a b) = _
  rw [mo18078_d1, mul_smul_comm, mo18078_x1]
  cases b with
  | zero => simp
  | succ b => simp

private lemma mo18078_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial d c = c • mo18078m (d 0) (d 1) := by
  rw [monomial_eq, smul_eq_C_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two]
  rfl

private lemma mo18078_ext (S T : Module.End ℂ (MvPolynomial (Fin 2) ℂ))
    (H : ∀ a b, S (mo18078m a b) = T (mo18078m a b)) : ∀ p, S p = T p := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial d c => rw [mo18078_monomial, map_smul, map_smul, H]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private lemma mo18078_mem (a b n : ℕ) (hab : a + b = n) :
    mo18078m a b ∈ homogeneousSubmodule (Fin 2) ℂ n := by
  rw [mem_homogeneousSubmodule, ← hab]
  unfold mo18078m
  exact (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) a).mul (isHomogeneous_X_pow (1 : Fin 2) b)

private lemma mo18078_sum (n : ℕ) (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsHomogeneous n) :
    p = ∑ d ∈ p.support, coeff d p • mo18078m (d 0) (d 1) ∧
      ∀ d ∈ p.support, d 0 + d 1 = n := by
  constructor
  · conv_lhs => rw [p.as_sum]
    exact Finset.sum_congr rfl (fun d _ => mo18078_monomial d _)
  · intro d hd
    have := hp (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
    simpa using this

private lemma mo18078_induct (n : ℕ) (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsHomogeneous n)
    (W : Submodule ℂ (MvPolynomial (Fin 2) ℂ))
    (H : ∀ a b, a + b = n → mo18078m a b ∈ W) : p ∈ W := by
  obtain ⟨h1, h2⟩ := mo18078_sum n p hp
  rw [h1]
  exact Submodule.sum_mem _ (fun d hd => W.smul_mem _ (H _ _ (h2 d hd)))

private lemma mo18078_pres (T : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) (n : ℕ)
    (H : ∀ a b, a + b = n → T (mo18078m a b) ∈ homogeneousSubmodule (Fin 2) ℂ n)
    (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsHomogeneous n) : (T p).IsHomogeneous n := by
  have : p ∈ (homogeneousSubmodule (Fin 2) ℂ n).comap T :=
    mo18078_induct n p hp _ H
  exact this

private lemma mo18078_epres (n a b : ℕ) (hab : a + b = n) :
    mo18078e (mo18078m a b) ∈ homogeneousSubmodule (Fin 2) ℂ n := by
  rw [mo18078_e]
  cases b with
  | zero => simp
  | succ b => exact Submodule.smul_mem _ _ (mo18078_mem _ _ _ (by omega))

private lemma mo18078_fpres (n a b : ℕ) (hab : a + b = n) :
    mo18078f (mo18078m a b) ∈ homogeneousSubmodule (Fin 2) ℂ n := by
  rw [mo18078_f]
  cases a with
  | zero => simp
  | succ a => exact Submodule.smul_mem _ _ (mo18078_mem _ _ _ (by omega))

private lemma mo18078_epow (k a b : ℕ) :
    (mo18078e ^ k) (mo18078m a b) = (b.descFactorial k : ℂ) • mo18078m (a + k) (b - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, mo18078_e, smul_smul,
      Nat.descFactorial_succ, Nat.cast_mul, mul_comm, Nat.sub_sub, add_assoc]

private lemma mo18078_fpow (k a b : ℕ) :
    (mo18078f ^ k) (mo18078m a b) = (a.descFactorial k : ℂ) • mo18078m (a - k) (b + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, mo18078_f, smul_smul,
      Nat.descFactorial_succ, Nat.cast_mul, mul_comm, Nat.sub_sub, add_assoc]

private lemma mo18078_stable (T : Module.End ℂ (MvPolynomial (Fin 2) ℂ))
    (W : Submodule ℂ (MvPolynomial (Fin 2) ℂ)) (H : ∀ p ∈ W, T p ∈ W) (k : ℕ) :
    ∀ p ∈ W, (T ^ k) p ∈ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro p hp
    rw [pow_succ', Module.End.mul_apply]
    exact H _ (ih p hp)

private lemma mo18078_irred (n : ℕ) (W : Submodule ℂ (MvPolynomial (Fin 2) ℂ))
    (hW : W ≤ homogeneousSubmodule (Fin 2) ℂ n) (hne : W ≠ ⊥)
    (he : ∀ p ∈ W, mo18078e p ∈ W) (hf : ∀ p ∈ W, mo18078f p ∈ W) :
    W = homogeneousSubmodule (Fin 2) ℂ n := by
  obtain ⟨p, hpW, hp0⟩ := (Submodule.ne_bot_iff W).mp hne
  have hp : p.IsHomogeneous n := hW hpW
  obtain ⟨hsum, hdeg⟩ := mo18078_sum n p hp
  have hsupp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hp0
  obtain ⟨d0, hd0, hmin⟩ := p.support.exists_min_image (fun d => d 0) hsupp
  have hd0n := hdeg d0 hd0
  have htop : (mo18078e ^ (d0 1)) p
      = (coeff d0 p * ((d0 1).factorial : ℂ)) • mo18078m n 0 := by
    conv_lhs => rw [hsum]
    rw [map_sum, Finset.sum_eq_single d0]
    · rw [map_smul, mo18078_epow, Nat.descFactorial_self, Nat.sub_self, hd0n, smul_smul]
    · intro d hd hne'
      have h1 := hdeg d hd
      have h2 : d0 0 ≤ d 0 := hmin d hd
      have h3 : d 1 < d0 1 := by
        by_contra hcon
        apply hne'
        ext i
        fin_cases i
        · change d 0 = d0 0
          omega
        · change d 1 = d0 1
          omega
      rw [map_smul, mo18078_epow, Nat.descFactorial_of_lt h3]
      simp
    · intro h
      exact absurd hd0 h
  have hxn : mo18078m n 0 ∈ W := by
    have h1 := mo18078_stable _ W he (d0 1) p hpW
    rw [htop] at h1
    have hc : coeff d0 p * ((d0 1).factorial : ℂ) ≠ 0 :=
      mul_ne_zero (mem_support_iff.mp hd0) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact (Submodule.smul_mem_iff W hc).mp h1
  have hall : ∀ a b, a + b = n → mo18078m a b ∈ W := by
    intro a b hab
    have h1 := mo18078_stable _ W hf b _ hxn
    rw [mo18078_fpow, Nat.zero_add, show n - b = a by omega] at h1
    have hc : (n.descFactorial b : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    exact (Submodule.smul_mem_iff W hc).mp h1
  refine le_antisymm hW (fun q hq => ?_)
  exact mo18078_induct n q hq W hall

theorem OMA.solution : type_of% @OMA.S_mo_18078.main := by
  intro e f h E he hf hh hE
  have e1 : ∀ p, e p = mo18078e p := fun p => he p
  have f1 : ∀ p, f p = mo18078f p := fun p => hf p
  have h1 : ∀ p, h p = (mo18078x - mo18078y) p := fun p => hh p
  have E1 : ∀ p, E p = (mo18078x + mo18078y) p := fun p => hE p
  simp only [e1, f1, h1, E1]
  have key : ∀ (S T : Module.End ℂ (MvPolynomial (Fin 2) ℂ)),
      (∀ a b, S (mo18078m a b) = T (mo18078m a b)) → ∀ p, S p = T p := mo18078_ext
  refine ⟨fun p => ⟨?_, ?_, ?_⟩, fun p => ⟨?_, ?_, ?_⟩, fun p => ?_, ?_, ?_, ?_⟩
  · refine key ((mo18078x - mo18078y) * mo18078e - mo18078e * (mo18078x - mo18078y))
      ((2 : ℂ) • mo18078e) (fun a b => ?_) p
    rcases b with _ | b <;>
      simp [mo18078_e, mo18078_x, mo18078_y, smul_smul] <;> module
  · refine key ((mo18078x - mo18078y) * mo18078f - mo18078f * (mo18078x - mo18078y))
      ((-2 : ℂ) • mo18078f) (fun a b => ?_) p
    rcases a with _ | a <;>
      simp [mo18078_f, mo18078_x, mo18078_y, smul_smul] <;> module
  · refine key (mo18078e * mo18078f - mo18078f * mo18078e) (mo18078x - mo18078y)
      (fun a b => ?_) p
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp [mo18078_e, mo18078_f, mo18078_x, mo18078_y, smul_smul] <;> module
  · refine key ((mo18078x + mo18078y) * mo18078e) (mo18078e * (mo18078x + mo18078y))
      (fun a b => ?_) p
    rcases b with _ | b <;>
      simp [mo18078_e, mo18078_x, mo18078_y, smul_smul] <;> module
  · refine key ((mo18078x + mo18078y) * mo18078f) (mo18078f * (mo18078x + mo18078y))
      (fun a b => ?_) p
    rcases a with _ | a <;>
      simp [mo18078_f, mo18078_x, mo18078_y, smul_smul] <;> module
  · refine key ((mo18078x + mo18078y) * (mo18078x - mo18078y))
      ((mo18078x - mo18078y) * (mo18078x + mo18078y)) (fun a b => ?_) p
    simp [mo18078_x, mo18078_y, smul_smul]
    module
  · refine key ((mo18078x - mo18078y) * (mo18078x - mo18078y)
        + (2 : ℂ) • (mo18078e * mo18078f) + (2 : ℂ) • (mo18078f * mo18078e))
      ((mo18078x + mo18078y) * (mo18078x + mo18078y) + (2 : ℂ) • (mo18078x + mo18078y))
      (fun a b => ?_) p
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp [mo18078_e, mo18078_f, mo18078_x, mo18078_y, smul_smul] <;> module
  · intro n p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : p ∈ LinearMap.ker (mo18078x + mo18078y - (n : ℂ) • LinearMap.id) := by
        refine mo18078_induct n p hp _ (fun a b hab => ?_)
        rw [LinearMap.mem_ker, ← hab]
        simp [mo18078_x, mo18078_y]
        module
      simpa [sub_eq_zero] using this
    · exact mo18078_pres _ n (mo18078_epres n) p hp
    · exact mo18078_pres _ n (mo18078_fpres n) p hp
    · refine mo18078_pres _ n (fun a b hab => ?_) p hp
      rw [LinearMap.sub_apply, mo18078_x, mo18078_y]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mo18078_mem a b n hab))
        (Submodule.smul_mem _ _ (mo18078_mem a b n hab))
  · intro m n hmn
    have : m * (m + 2) = n * (n + 2) := by exact_mod_cast hmn
    nlinarith
  · exact mo18078_irred

import OMAStatements.S_mo_466255

open Polynomial WithZero
open scoped TensorProduct

namespace MO466255Disproof

abbrev F₀ := RatFunc (ZMod 2)
abbrev R₀ := Polynomial (ZMod 2)

noncomputable def tPoly : R₀ := Polynomial.X
noncomputable def piPoly : R₀ := Polynomial.X ^ 2 + Polynomial.X + 1

lemma irreducible_tPoly : Irreducible tPoly := Polynomial.irreducible_X

lemma irreducible_piPoly : Irreducible piPoly := by
  have hdeg : piPoly.natDegree = 2 := by
    unfold piPoly
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [hdeg]; decide
  · intro x hx
    rw [Polynomial.IsRoot.def] at hx
    unfold piPoly at hx
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> exact absurd hx (by decide)

noncomputable def t₀ : F₀ := algebraMap R₀ F₀ tPoly
noncomputable def pi₀ : F₀ := algebraMap R₀ F₀ piPoly

lemma piPoly_ne_zero : piPoly ≠ 0 := irreducible_piPoly.ne_zero
lemma tPoly_ne_zero : tPoly ≠ 0 := irreducible_tPoly.ne_zero

lemma pi₀_ne_zero : pi₀ ≠ 0 := by
  intro h
  exact piPoly_ne_zero ((IsFractionRing.injective R₀ F₀) (by simpa [pi₀] using h))

lemma t₀_ne_zero : t₀ ≠ 0 := by
  intro h
  exact tPoly_ne_zero ((IsFractionRing.injective R₀ F₀) (by simpa [t₀] using h))

noncomputable def P : Polynomial F₀ :=
  Polynomial.X ^ 3 + Polynomial.C (pi₀ ^ 2) * Polynomial.X + Polynomial.C (pi₀ ^ 2)

lemma P_monic : P.Monic := by
  unfold P
  monicity!

lemma P_natDegree : P.natDegree = 3 := by
  unfold P
  compute_degree!

lemma irreducible_P : Irreducible P := by
  have hdeg : P.natDegree = 3 := P_natDegree
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [hdeg]; decide
  · intro r hr
    rw [Polynomial.IsRoot.def] at hr
    unfold P at hr
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at hr
    obtain ⟨a, b, hb0, hcop, rfl⟩ : ∃ a b : R₀, b ≠ 0 ∧ IsCoprime a b ∧
        r = algebraMap R₀ F₀ a / algebraMap R₀ F₀ b :=
      ⟨r.num, r.denom, r.denom_ne_zero, r.isCoprime_num_denom, (RatFunc.num_div_denom r).symm⟩
    have hb_ne : algebraMap R₀ F₀ b ≠ 0 := by
      intro h; exact hb0 ((IsFractionRing.injective R₀ F₀) (by simpa using h))
    have heq_F : algebraMap R₀ F₀ (a ^ 3 + piPoly ^ 2 * a * b ^ 2 + piPoly ^ 2 * b ^ 3) = 0 := by
      have hmul := congr_arg (· * (algebraMap R₀ F₀ b) ^ 3) hr
      simp only [zero_mul, map_add, map_mul, map_pow] at hmul ⊢
      have h1 : (algebraMap R₀ F₀ a / algebraMap R₀ F₀ b) ^ 3 * (algebraMap R₀ F₀ b) ^ 3 =
          (algebraMap R₀ F₀ a) ^ 3 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hb_ne)]
      have h2 : pi₀ ^ 2 * (algebraMap R₀ F₀ a / algebraMap R₀ F₀ b) * (algebraMap R₀ F₀ b) ^ 3 =
          pi₀ ^ 2 * algebraMap R₀ F₀ a * (algebraMap R₀ F₀ b) ^ 2 := by
        field_simp [hb_ne]
      rw [add_mul, add_mul, h1, h2] at hmul
      simpa [pi₀] using hmul
    have heq : a ^ 3 + piPoly ^ 2 * a * b ^ 2 + piPoly ^ 2 * b ^ 3 = 0 :=
      (IsFractionRing.injective R₀ F₀) (by simpa using heq_F)
    have heval := congr_arg (Polynomial.eval (0 : ZMod 2)) heq
    have hpi0 : piPoly.eval (0 : ZMod 2) = 1 := by simp [piPoly]
    simp only [eval_add, eval_mul, eval_pow, eval_zero, hpi0, one_pow, one_mul] at heval
    have hnotboth : ¬ (a.coeff 0 = 0 ∧ b.coeff 0 = 0) := by
      rintro ⟨ha0, hb0'⟩
      have hXa : Polynomial.X ∣ a := Polynomial.X_dvd_iff.mpr ha0
      have hXb : Polynomial.X ∣ b := Polynomial.X_dvd_iff.mpr hb0'
      have hX1 : Polynomial.X ∣ (1 : R₀) := by
        rcases hcop with ⟨u, v, huv⟩
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hXa u) (dvd_mul_of_dvd_right hXb v)
      exact Polynomial.irreducible_X.not_isUnit (isUnit_of_dvd_one hX1)
    have hcases : ∀ ea eb : ZMod 2, ea ^ 3 + ea * eb ^ 2 + eb ^ 3 = 0 →
        ¬ (ea = 0 ∧ eb = 0) → False := by decide
    simp only [← Polynomial.coeff_zero_eq_eval_zero] at heval
    exact hcases (a.coeff 0) (b.coeff 0) heval hnotboth

instance : Fact (Irreducible P) := ⟨irreducible_P⟩

abbrev K₀ := AdjoinRoot P

lemma two_eq_zero_R₀ : (2 : R₀) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (Polynomial.C (R := ZMod 2)) 2, h2, map_zero]

lemma two_eq_zero_F₀ : (2 : F₀) = 0 := by
  rw [← map_ofNat (algebraMap R₀ F₀) 2, two_eq_zero_R₀, map_zero]

lemma two_eq_zero_K₀ : (2 : K₀) = 0 := by
  rw [← map_ofNat (algebraMap F₀ K₀) 2, two_eq_zero_F₀, map_zero]

lemma add_self_K₀ (z : K₀) : z + z = 0 := by
  calc z + z = (2 : K₀) * z := by ring
    _ = 0 := by rw [two_eq_zero_K₀, zero_mul]

lemma add_self_F₀ (z : F₀) : z + z = 0 := by
  calc z + z = (2 : F₀) * z := by ring
    _ = 0 := by rw [two_eq_zero_F₀, zero_mul]

noncomputable def Y : K₀ := AdjoinRoot.root P

lemma Y_cubed : Y ^ 3 = algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2) := by
  have h : aeval Y P = 0 := by
    rw [aeval_def]
    exact AdjoinRoot.eval₂_root P
  have hP : aeval Y P = Y ^ 3 + algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2) := by
    change aeval Y (Polynomial.X ^ 3 + Polynomial.C (pi₀ ^ 2) * Polynomial.X + Polynomial.C (pi₀ ^ 2)) = _
    simp [map_add, map_mul]
  rw [hP] at h
  have hadd := congr_arg (· + (algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2))) h
  simp only [zero_add] at hadd
  calc Y ^ 3
      = Y ^ 3 + ((algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2)) +
          (algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2))) := by
        rw [add_self_K₀, add_zero]
    _ = (Y ^ 3 + algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2)) +
          (algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2)) := by ring
    _ = algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2) := hadd

lemma pi₀_eq : pi₀ = t₀ ^ 2 + t₀ + 1 := by
  unfold pi₀ t₀ piPoly tPoly
  simp

noncomputable def pbK₀ : PowerBasis F₀ K₀ := AdjoinRoot.powerBasis P_monic.ne_zero

lemma pbK₀_dim : pbK₀.dim = 3 := by
  rw [pbK₀, AdjoinRoot.powerBasis_dim, P_natDegree]

lemma pbK₀_gen : pbK₀.gen = Y := by
  simp [pbK₀, Y]

lemma finrank_F₀_K₀ : Module.finrank F₀ K₀ = 3 := by
  rw [pbK₀.finrank, pbK₀_dim]

noncomputable def c₀ (x : K₀) : F₀ := pbK₀.basis.repr x ⟨0, by rw [pbK₀_dim]; decide⟩
noncomputable def c₁ (x : K₀) : F₀ := pbK₀.basis.repr x ⟨1, by rw [pbK₀_dim]; decide⟩
noncomputable def c₂ (x : K₀) : F₀ := pbK₀.basis.repr x ⟨2, by rw [pbK₀_dim]; decide⟩

lemma pbK₀_basis_0 : pbK₀.basis ⟨0, by rw [pbK₀_dim]; decide⟩ = 1 := by
  simp [PowerBasis.coe_basis]

lemma pbK₀_basis_1 : pbK₀.basis ⟨1, by rw [pbK₀_dim]; decide⟩ = Y := by
  simp [PowerBasis.coe_basis, pbK₀_gen]

lemma pbK₀_basis_2 : pbK₀.basis ⟨2, by rw [pbK₀_dim]; decide⟩ = Y ^ 2 := by
  simp [PowerBasis.coe_basis, pbK₀_gen]

lemma K₀_decomp (x : K₀) :
    x = algebraMap F₀ K₀ (c₀ x) + algebraMap F₀ K₀ (c₁ x) * Y + algebraMap F₀ K₀ (c₂ x) * Y ^ 2 := by
  have hsum := pbK₀.basis.sum_repr x
  have hfin : ∀ (f : Fin pbK₀.dim → K₀),
      ∑ i : Fin pbK₀.dim, f i =
        f ⟨0, by rw [pbK₀_dim]; decide⟩ + f ⟨1, by rw [pbK₀_dim]; decide⟩ + f ⟨2, by rw [pbK₀_dim]; decide⟩ := by
    intro f
    let e : Fin 3 ≃ Fin pbK₀.dim := finCongr pbK₀_dim.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    rfl
  rw [hfin, pbK₀_basis_0, pbK₀_basis_1, pbK₀_basis_2] at hsum
  simpa [c₀, c₁, c₂, Algebra.smul_def, mul_one] using hsum.symm

lemma c₀_add (x y : K₀) : c₀ (x + y) = c₀ x + c₀ y := by simp [c₀]
lemma c₁_add (x y : K₀) : c₁ (x + y) = c₁ x + c₁ y := by simp [c₁]
lemma c₂_add (x y : K₀) : c₂ (x + y) = c₂ x + c₂ y := by simp [c₂]
lemma c₀_zero : c₀ 0 = 0 := by simp [c₀]
lemma c₁_zero : c₁ 0 = 0 := by simp [c₁]
lemma c₂_zero : c₂ 0 = 0 := by simp [c₂]

lemma c_algebraMap (a : F₀) :
    c₀ (algebraMap F₀ K₀ a) = a ∧ c₁ (algebraMap F₀ K₀ a) = 0 ∧ c₂ (algebraMap F₀ K₀ a) = 0 := by
  have hb0 : algebraMap F₀ K₀ a = a • pbK₀.basis ⟨0, by rw [pbK₀_dim]; decide⟩ := by
    rw [pbK₀_basis_0, Algebra.smul_def, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [c₀, hb0, map_smul, pbK₀.basis.repr_self]; simp
  · rw [c₁, hb0, map_smul, pbK₀.basis.repr_self]; simp
  · rw [c₂, hb0, map_smul, pbK₀.basis.repr_self]; simp

lemma c_Y : c₀ Y = 0 ∧ c₁ Y = 1 ∧ c₂ Y = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [c₀, ← pbK₀_basis_1, pbK₀.basis.repr_self]; simp
  · rw [c₁, ← pbK₀_basis_1, pbK₀.basis.repr_self]; simp
  · rw [c₂, ← pbK₀_basis_1, pbK₀.basis.repr_self]; simp

lemma c_Y_sq : c₀ (Y ^ 2) = 0 ∧ c₁ (Y ^ 2) = 0 ∧ c₂ (Y ^ 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [c₀, ← pbK₀_basis_2, pbK₀.basis.repr_self]; simp
  · rw [c₁, ← pbK₀_basis_2, pbK₀.basis.repr_self]; simp
  · rw [c₂, ← pbK₀_basis_2, pbK₀.basis.repr_self]; simp

noncomputable def Y₂ : K₀ := Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y
noncomputable def Y₃ : K₀ := Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y

lemma aeval_Y₂_P : aeval Y₂ P = 0 := by
  change aeval Y₂ (Polynomial.X ^ 3 + Polynomial.C (pi₀ ^ 2) * Polynomial.X + Polynomial.C (pi₀ ^ 2)) = 0
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
  set p := algebraMap F₀ K₀ pi₀
  set t := algebraMap F₀ K₀ t₀
  have hp : p = t ^ 2 + t + 1 := by simp only [p, t, pi₀_eq, map_add, map_pow, map_one]
  have hY3 : Y ^ 3 = p ^ 2 * Y + p ^ 2 := by simpa [p, map_pow] using Y_cubed
  have hY4 : Y ^ 4 = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by
    calc Y ^ 4 = Y * Y ^ 3 := by ring
      _ = Y * (p ^ 2 * Y + p ^ 2) := by rw [hY3]
      _ = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by ring
  have hY5 : Y ^ 5 = p ^ 2 * Y ^ 2 + p ^ 4 * Y + p ^ 4 := by
    calc Y ^ 5 = Y * Y ^ 4 := by ring
      _ = Y * (p ^ 2 * Y ^ 2 + p ^ 2 * Y) := by rw [hY4]
      _ = p ^ 2 * Y ^ 3 + p ^ 2 * Y ^ 2 := by ring
      _ = p ^ 2 * (p ^ 2 * Y + p ^ 2) + p ^ 2 * Y ^ 2 := by rw [hY3]
      _ = p ^ 2 * Y ^ 2 + p ^ 4 * Y + p ^ 4 := by ring
  have hY6 : Y ^ 6 = p ^ 4 * Y ^ 2 + (p ^ 4 + p ^ 4) * Y + p ^ 4 := by
    calc Y ^ 6 = Y * Y ^ 5 := by ring
      _ = Y * (p ^ 2 * Y ^ 2 + p ^ 4 * Y + p ^ 4) := by rw [hY5]
      _ = p ^ 2 * Y ^ 3 + p ^ 4 * Y ^ 2 + p ^ 4 * Y := by ring
      _ = p ^ 2 * (p ^ 2 * Y + p ^ 2) + p ^ 4 * Y ^ 2 + p ^ 4 * Y := by rw [hY3]
      _ = p ^ 4 * Y ^ 2 + (p ^ 4 + p ^ 4) * Y + p ^ 4 := by ring
  have h2 : (2 : K₀) = 0 := two_eq_zero_K₀
  have hY₂ : Y₂ = Y ^ 2 + t ^ 2 * Y := by simp [Y₂, t, map_pow]
  rw [hY₂]
  have hexp : (Y ^ 2 + t ^ 2 * Y) ^ 3 + p ^ 2 * (Y ^ 2 + t ^ 2 * Y) + p ^ 2 =
      Y ^ 6 + 3 * t ^ 2 * Y ^ 5 + 3 * t ^ 4 * Y ^ 4 + t ^ 6 * Y ^ 3 +
      p ^ 2 * Y ^ 2 + p ^ 2 * t ^ 2 * Y + p ^ 2 := by ring
  rw [hexp, hY6, hY5, hY4, hY3, hp]
  have h3 : (3 : K₀) = 1 := by
    calc (3 : K₀) = 2 + 1 := by norm_num
      _ = 0 + 1 := by rw [h2]
      _ = 1 := zero_add 1
  rw [h3]
  have heven : ∀ z : K₀, (2 : K₀) * z = 0 := fun z => by rw [h2, zero_mul]
  have h_id :
      ((t ^ 2 + t + 1) ^ 4 * Y ^ 2 + ((t ^ 2 + t + 1) ^ 4 + (t ^ 2 + t + 1) ^ 4) * Y +
        (t ^ 2 + t + 1) ^ 4) +
      1 * t ^ 2 * ((t ^ 2 + t + 1) ^ 2 * Y ^ 2 + (t ^ 2 + t + 1) ^ 4 * Y + (t ^ 2 + t + 1) ^ 4) +
      1 * t ^ 4 * ((t ^ 2 + t + 1) ^ 2 * Y ^ 2 + (t ^ 2 + t + 1) ^ 2 * Y) +
      t ^ 6 * ((t ^ 2 + t + 1) ^ 2 * Y + (t ^ 2 + t + 1) ^ 2) +
      (t ^ 2 + t + 1) ^ 2 * Y ^ 2 + (t ^ 2 + t + 1) ^ 2 * t ^ 2 * Y + (t ^ 2 + t + 1) ^ 2 =
      (2 : K₀) * (Y ^ 2 * t ^ 8 + 3 * Y ^ 2 * t ^ 7 + 7 * Y ^ 2 * t ^ 6 + 10 * Y ^ 2 * t ^ 5 +
        12 * Y ^ 2 * t ^ 4 + 10 * Y ^ 2 * t ^ 3 + 7 * Y ^ 2 * t ^ 2 + 3 * Y ^ 2 * t + Y ^ 2 +
        Y * t ^ 10 + 3 * Y * t ^ 9 + 8 * Y * t ^ 8 + 14 * Y * t ^ 7 + 22 * Y * t ^ 6 +
        26 * Y * t ^ 5 + 26 * Y * t ^ 4 + 19 * Y * t ^ 3 + 11 * Y * t ^ 2 + 4 * Y * t + Y +
        t ^ 10 + 3 * t ^ 9 + 7 * t ^ 8 + 11 * t ^ 7 + 15 * t ^ 6 + 16 * t ^ 5 + 15 * t ^ 4 +
        11 * t ^ 3 + 7 * t ^ 2 + 3 * t + 1) := by ring
  rw [h_id, heven]

noncomputable def σ₀Hom : K₀ →ₐ[F₀] K₀ :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId F₀ K₀) Y₂ aeval_Y₂_P

lemma σ₀Hom_Y : σ₀Hom Y = Y₂ := AdjoinRoot.liftAlgHom_root P (Algebra.ofId F₀ K₀) Y₂ aeval_Y₂_P

lemma σ₀Hom_Y₂ : σ₀Hom Y₂ = Y₃ := by
  unfold Y₂ Y₃
  rw [map_add, map_pow, map_mul, AlgHom.commutes, σ₀Hom_Y]
  unfold Y₂
  set p := algebraMap F₀ K₀ pi₀
  set t := algebraMap F₀ K₀ t₀
  have hp : p = t ^ 2 + t + 1 := by simp only [p, t, pi₀_eq, map_add, map_pow, map_one]
  have hY3 : Y ^ 3 = p ^ 2 * Y + p ^ 2 := by simpa [p, map_pow] using Y_cubed
  have hY4 : Y ^ 4 = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by
    calc Y ^ 4 = Y * Y ^ 3 := by ring
      _ = Y * (p ^ 2 * Y + p ^ 2) := by rw [hY3]
      _ = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by ring
  have h2 : (2 : K₀) = 0 := two_eq_zero_K₀
  have hsimp : (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) ^ 2 +
      algebraMap F₀ K₀ (t₀ ^ 2) * (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) =
      Y ^ 4 + 2 * t ^ 2 * Y ^ 3 + (t ^ 4 + t ^ 2) * Y ^ 2 + t ^ 4 * Y := by
    simp only [t, map_pow]; ring
  rw [hsimp, hY4, hp]
  have htarget : Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y = Y ^ 2 + (t ^ 2 + 1) * Y := by
    simp [t]
  rw [htarget]
  have hdiff : ((t ^ 2 + t + 1) ^ 2 * Y ^ 2 + (t ^ 2 + t + 1) ^ 2 * Y +
      2 * t ^ 2 * Y ^ 3 + (t ^ 4 + t ^ 2) * Y ^ 2 + t ^ 4 * Y) -
      (Y ^ 2 + (t ^ 2 + 1) * Y) =
      (2 : K₀) * (t ^ 2 * Y ^ 3 + (t ^ 4 + t ^ 3 + 2 * t ^ 2 + t) * Y ^ 2 +
        (t ^ 4 + t ^ 3 + t ^ 2 + t) * Y) := by ring
  rw [← sub_eq_zero, hdiff, h2, zero_mul]

lemma σ₀Hom_Y₃ : σ₀Hom Y₃ = Y := by
  unfold Y₃
  rw [map_add, map_pow, map_mul, AlgHom.commutes, σ₀Hom_Y]
  unfold Y₂
  set p := algebraMap F₀ K₀ pi₀
  set t := algebraMap F₀ K₀ t₀
  have hp : p = t ^ 2 + t + 1 := by simp only [p, t, pi₀_eq, map_add, map_pow, map_one]
  have hY3 : Y ^ 3 = p ^ 2 * Y + p ^ 2 := by simpa [p, map_pow] using Y_cubed
  have hY4 : Y ^ 4 = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by
    calc Y ^ 4 = Y * Y ^ 3 := by ring
      _ = Y * (p ^ 2 * Y + p ^ 2) := by rw [hY3]
      _ = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by ring
  have h2 : (2 : K₀) = 0 := two_eq_zero_K₀
  have hsimp : (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) ^ 2 +
      algebraMap F₀ K₀ (t₀ ^ 2 + 1) * (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) =
      Y ^ 4 + 2 * t ^ 2 * Y ^ 3 + (t ^ 4 + t ^ 2 + 1) * Y ^ 2 + (t ^ 4 + t ^ 2) * Y := by
    simp only [t, map_add, map_pow, map_one]; ring
  rw [hsimp, hY4, hp]
  have hdiff : ((t ^ 2 + t + 1) ^ 2 * Y ^ 2 + (t ^ 2 + t + 1) ^ 2 * Y +
      2 * t ^ 2 * Y ^ 3 + (t ^ 4 + t ^ 2 + 1) * Y ^ 2 + (t ^ 4 + t ^ 2) * Y) - Y =
      (2 : K₀) * (t ^ 2 * Y ^ 3 + (t ^ 4 + t ^ 3 + 2 * t ^ 2 + t + 1) * Y ^ 2 +
        (t ^ 4 + t ^ 3 + 2 * t ^ 2 + t) * Y) := by ring
  rw [← sub_eq_zero, hdiff, h2, zero_mul]

lemma σ₀Hom_comp_three : σ₀Hom.comp (σ₀Hom.comp σ₀Hom) = AlgHom.id F₀ K₀ := by
  apply AdjoinRoot.algHom_ext
  change σ₀Hom (σ₀Hom (σ₀Hom Y)) = Y
  rw [σ₀Hom_Y, σ₀Hom_Y₂, σ₀Hom_Y₃]

noncomputable def σ₀ : K₀ ≃ₐ[F₀] K₀ :=
  AlgEquiv.ofAlgHom σ₀Hom (σ₀Hom.comp σ₀Hom) σ₀Hom_comp_three
    (by
      apply AdjoinRoot.algHom_ext
      change σ₀Hom (σ₀Hom (σ₀Hom Y)) = Y
      rw [σ₀Hom_Y, σ₀Hom_Y₂, σ₀Hom_Y₃])

lemma σ₀_Y : σ₀ Y = Y₂ := σ₀Hom_Y
lemma σ₀_sq_Y : (σ₀ ^ 2) Y = Y₃ := by
  change σ₀ (σ₀ Y) = Y₃
  rw [σ₀_Y]
  exact σ₀Hom_Y₂
lemma σ₀_cube : σ₀ ^ 3 = 1 := by
  ext x
  change σ₀Hom (σ₀Hom (σ₀Hom x)) = x
  exact AlgHom.congr_fun σ₀Hom_comp_three x

lemma Y_ne_Y₂ : Y ≠ Y₂ := by
  intro h
  have hc := congr_arg c₂ h
  have hY : c₂ Y = 0 := c_Y.2.2
  have hY₂ : c₂ Y₂ = 1 := by
    unfold Y₂
    rw [c₂_add, c_Y_sq.2.2]
    have : c₂ (algebraMap F₀ K₀ (t₀ ^ 2) * Y) = 0 := by
      rw [← Algebra.smul_def, c₂, map_smul, Finsupp.smul_apply, smul_eq_mul]
      change t₀ ^ 2 * c₂ Y = 0
      rw [c_Y.2.2, mul_zero]
    rw [this, add_zero]
  rw [hY, hY₂] at hc
  exact zero_ne_one hc

lemma Y_ne_Y₃ : Y ≠ Y₃ := by
  intro h
  have hc := congr_arg c₂ h
  have hY : c₂ Y = 0 := c_Y.2.2
  have hY₃ : c₂ Y₃ = 1 := by
    unfold Y₃
    rw [c₂_add, c_Y_sq.2.2]
    have : c₂ (algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y) = 0 := by
      rw [← Algebra.smul_def, c₂, map_smul, Finsupp.smul_apply, smul_eq_mul]
      change (t₀ ^ 2 + 1) * c₂ Y = 0
      rw [c_Y.2.2, mul_zero]
    rw [this, add_zero]
  rw [hY, hY₃] at hc
  exact zero_ne_one hc

lemma Y₂_ne_Y₃ : Y₂ ≠ Y₃ := by
  intro h
  have hc := congr_arg c₁ h
  have hY₂ : c₁ Y₂ = t₀ ^ 2 := by
    unfold Y₂
    rw [c₁_add, c_Y_sq.2.1, zero_add, ← Algebra.smul_def, c₁, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change t₀ ^ 2 * c₁ Y = t₀ ^ 2
    rw [c_Y.2.1, mul_one]
  have hY₃ : c₁ Y₃ = t₀ ^ 2 + 1 := by
    unfold Y₃
    rw [c₁_add, c_Y_sq.2.1, zero_add, ← Algebra.smul_def, c₁, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change (t₀ ^ 2 + 1) * c₁ Y = t₀ ^ 2 + 1
    rw [c_Y.2.1, mul_one]
  rw [hY₂, hY₃] at hc
  have : (0 : F₀) = 1 := by
    calc (0 : F₀) = t₀ ^ 2 + t₀ ^ 2 := (add_self_F₀ _).symm
      _ = t₀ ^ 2 + (t₀ ^ 2 + 1) := by rw [← hc]
      _ = (t₀ ^ 2 + t₀ ^ 2) + 1 := by ring
      _ = 1 := by rw [add_self_F₀, zero_add]
  exact zero_ne_one this

lemma P_map_eq_prod : P.map (algebraMap F₀ K₀) = (X - C Y) * (X - C Y₂) * (X - C Y₃) := by
  have h1 : Y + Y₂ + Y₃ = 0 := by
    unfold Y₂ Y₃
    have h2 : (2 : K₀) = 0 := two_eq_zero_K₀
    have : Y + (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) +
        (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y) =
        (2 : K₀) * (Y ^ 2 + (algebraMap F₀ K₀ (t₀ ^ 2) + 1) * Y) := by
      simp only [map_add, map_one]; ring
    rw [this, h2, zero_mul]
  have h2 : Y * Y₂ + Y * Y₃ + Y₂ * Y₃ = algebraMap F₀ K₀ (pi₀ ^ 2) := by
    unfold Y₂ Y₃
    set p := algebraMap F₀ K₀ pi₀
    set t := algebraMap F₀ K₀ t₀
    have hp : p = t ^ 2 + t + 1 := by simp only [p, t, pi₀_eq, map_add, map_pow, map_one]
    have hY3 : Y ^ 3 = p ^ 2 * Y + p ^ 2 := by simpa [p, map_pow] using Y_cubed
    have hY4 : Y ^ 4 = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by
      calc Y ^ 4 = Y * Y ^ 3 := by ring
        _ = Y * (p ^ 2 * Y + p ^ 2) := by rw [hY3]
        _ = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by ring
    have hchar : (2 : K₀) = 0 := two_eq_zero_K₀
    have hexp : Y * (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) +
        Y * (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y) +
        (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) * (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y) =
        Y ^ 4 + (2 * t ^ 2 + 3) * Y ^ 3 + (t ^ 4 + 3 * t ^ 2 + 1) * Y ^ 2 := by
      simp only [t, map_add, map_pow, map_one]; ring
    rw [hexp, hY4, hY3]
    have hdiff : (p ^ 2 * Y ^ 2 + p ^ 2 * Y + (2 * t ^ 2 + 3) * (p ^ 2 * Y + p ^ 2) +
        (t ^ 4 + 3 * t ^ 2 + 1) * Y ^ 2) - p ^ 2 =
        (2 : K₀) * ((t ^ 2 + 2) * p ^ 2 * Y + (t ^ 2 + 1) * p ^ 2 +
          (t ^ 4 + t ^ 3 + 3 * t ^ 2 + t + 1) * Y ^ 2) := by
      rw [hp]; ring
    have htarget : algebraMap F₀ K₀ (pi₀ ^ 2) = p ^ 2 := by simp [p]
    rw [htarget, ← sub_eq_zero, hdiff, hchar, zero_mul]
  have h3 : Y * Y₂ * Y₃ = algebraMap F₀ K₀ (pi₀ ^ 2) := by
    unfold Y₂ Y₃
    set p := algebraMap F₀ K₀ pi₀
    set t := algebraMap F₀ K₀ t₀
    have hp : p = t ^ 2 + t + 1 := by simp only [p, t, pi₀_eq, map_add, map_pow, map_one]
    have hY3 : Y ^ 3 = p ^ 2 * Y + p ^ 2 := by simpa [p, map_pow] using Y_cubed
    have hY4 : Y ^ 4 = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by
      calc Y ^ 4 = Y * Y ^ 3 := by ring
        _ = Y * (p ^ 2 * Y + p ^ 2) := by rw [hY3]
        _ = p ^ 2 * Y ^ 2 + p ^ 2 * Y := by ring
    have hY5 : Y ^ 5 = p ^ 2 * Y ^ 2 + p ^ 4 * Y + p ^ 4 := by
      calc Y ^ 5 = Y * Y ^ 4 := by ring
        _ = Y * (p ^ 2 * Y ^ 2 + p ^ 2 * Y) := by rw [hY4]
        _ = p ^ 2 * Y ^ 3 + p ^ 2 * Y ^ 2 := by ring
        _ = p ^ 2 * (p ^ 2 * Y + p ^ 2) + p ^ 2 * Y ^ 2 := by rw [hY3]
        _ = p ^ 2 * Y ^ 2 + p ^ 4 * Y + p ^ 4 := by ring
    have hchar : (2 : K₀) = 0 := two_eq_zero_K₀
    have hexp : Y * (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) *
        (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y) =
        Y ^ 5 + (2 * t ^ 2 + 1) * Y ^ 4 + (t ^ 4 + t ^ 2) * Y ^ 3 := by
      simp only [t, map_add, map_pow, map_one]; ring
    rw [hexp, hY5, hY4, hY3]
    have htarget : algebraMap F₀ K₀ (pi₀ ^ 2) = p ^ 2 := by simp [p]
    rw [htarget, ← sub_eq_zero]
    have hdiff : (p ^ 2 * Y ^ 2 + p ^ 4 * Y + p ^ 4 + (2 * t ^ 2 + 1) * (p ^ 2 * Y ^ 2 + p ^ 2 * Y) +
        (t ^ 4 + t ^ 2) * (p ^ 2 * Y + p ^ 2)) - p ^ 2 =
        (2 : K₀) * (Y ^ 2 * t ^ 6 + 2 * Y ^ 2 * t ^ 5 + 4 * Y ^ 2 * t ^ 4 + 4 * Y ^ 2 * t ^ 3 +
          4 * Y ^ 2 * t ^ 2 + 2 * Y ^ 2 * t + Y ^ 2 + Y * t ^ 8 + 3 * Y * t ^ 7 + 8 * Y * t ^ 6 +
          12 * Y * t ^ 5 + 15 * Y * t ^ 4 + 12 * Y * t ^ 3 + 8 * Y * t ^ 2 + 3 * Y * t + Y +
          t ^ 8 + 3 * t ^ 7 + 7 * t ^ 6 + 10 * t ^ 5 + 11 * t ^ 4 + 8 * t ^ 3 + 4 * t ^ 2 + t) := by
      rw [hp]; ring
    rw [hdiff, hchar, zero_mul]
  have hneg : ∀ z : K₀, -z = z := fun z => neg_eq_iff_add_eq_zero.mpr (add_self_K₀ z)
  have hPmap : P.map (algebraMap F₀ K₀) =
      X ^ 3 + C (algebraMap F₀ K₀ (pi₀ ^ 2)) * X + C (algebraMap F₀ K₀ (pi₀ ^ 2)) := by
    unfold P
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
  rw [hPmap]
  have hexp : (X - C Y) * (X - C Y₂) * (X - C Y₃) =
      X ^ 3 - C (Y + Y₂ + Y₃) * X ^ 2 + C (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) * X - C (Y * Y₂ * Y₃) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, h1, h2, h3, map_zero, zero_mul, sub_zero]
  rw [sub_eq_add_neg, ← map_neg, hneg]

lemma gal_K₀_cases (τ : K₀ ≃ₐ[F₀] K₀) : τ = 1 ∨ τ = σ₀ ∨ τ = σ₀ ^ 2 := by
  have hroot : aeval (τ Y) P = 0 := by
    have := congr_arg τ (show aeval Y P = 0 by rw [aeval_def]; exact AdjoinRoot.eval₂_root P)
    simpa [aeval_algEquiv] using this
  have hroot' : (P.map (algebraMap F₀ K₀)).eval (τ Y) = 0 := by
    rw [eval_map, ← aeval_def]
    exact hroot
  rw [P_map_eq_prod] at hroot'
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hroot'
  have ext_eq : ∀ (g : K₀ ≃ₐ[F₀] K₀), τ Y = g Y → τ = g := by
    intro g h
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    exact h
  rcases hroot' with (h | h) | h
  · exact Or.inl (ext_eq 1 (by simpa using h))
  · exact Or.inr (Or.inl (ext_eq σ₀ (by simpa [σ₀_Y] using h)))
  · exact Or.inr (Or.inr (ext_eq (σ₀ ^ 2) (by simpa [σ₀_sq_Y] using h)))

lemma natCard_gal_K₀ : Nat.card (K₀ ≃ₐ[F₀] K₀) = 3 := by
  classical
  have h1 : (1 : K₀ ≃ₐ[F₀] K₀) ≠ σ₀ := fun h => Y_ne_Y₂ (by simpa [σ₀_Y] using congr_arg (· Y) h)
  have h2 : (1 : K₀ ≃ₐ[F₀] K₀) ≠ σ₀ ^ 2 := fun h => Y_ne_Y₃ (by simpa [σ₀_sq_Y] using congr_arg (· Y) h)
  have h3 : σ₀ ≠ σ₀ ^ 2 := fun h => Y₂_ne_Y₃ (by simpa [σ₀_Y, σ₀_sq_Y] using congr_arg (· Y) h)
  let e : Fin 3 ≃ (K₀ ≃ₐ[F₀] K₀) :=
    { toFun := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => σ₀ | ⟨2, _⟩ => σ₀ ^ 2
      invFun := fun τ =>
        if τ = 1 then ⟨0, by decide⟩
        else if τ = σ₀ then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      left_inv := fun i => by
        fin_cases i
        · simp
        · simp [h1.symm]
        · simp [h2.symm, h3.symm]
      right_inv := fun τ => by
        rcases gal_K₀_cases τ with rfl | rfl | rfl
        · simp
        · simp [h1.symm]
        · simp [h2.symm, h3.symm] }
  rw [Nat.card_congr e.symm, Nat.card_fin]

instance instFiniteDimensional_F₀_K₀ : FiniteDimensional F₀ K₀ := pbK₀.finite

instance instIsGalois_F₀_K₀ : IsGalois F₀ K₀ :=
  IsGalois.of_card_aut_eq_finrank F₀ K₀ (by rw [natCard_gal_K₀, finrank_F₀_K₀])

instance instIsCyclic_F₀_K₀ : IsCyclic (K₀ ≃ₐ[F₀] K₀) :=
  ⟨⟨σ₀, fun τ => by
    rcases gal_K₀_cases τ with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩⟩⟩

-- ============================================================
-- Section 2: Explicit norm and discrete valuations on K₀
-- ============================================================

noncomputable def normK₀ (x : K₀) : F₀ :=
  let a := c₀ x; let b := c₁ x; let c := c₂ x
  a ^ 3 + b ^ 3 * pi₀ ^ 2 + c ^ 3 * pi₀ ^ 4 +
    a * b ^ 2 * pi₀ ^ 2 + a * b * c * pi₀ ^ 2 + a * c ^ 2 * pi₀ ^ 4 + b * c ^ 2 * pi₀ ^ 4

lemma algebraMap_normK₀ (x : K₀) :
    algebraMap F₀ K₀ (normK₀ x) = x * σ₀ x * (σ₀ ^ 2) x := by
  set a := c₀ x; set b := c₁ x; set c := c₂ x
  have hx : x = algebraMap F₀ K₀ a + algebraMap F₀ K₀ b * Y + algebraMap F₀ K₀ c * Y ^ 2 :=
    K₀_decomp x
  have hσx : σ₀ x = algebraMap F₀ K₀ a + algebraMap F₀ K₀ b * Y₂ + algebraMap F₀ K₀ c * Y₂ ^ 2 := by
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_mul, map_mul, map_pow, σ₀_Y, σ₀.commutes, σ₀.commutes, σ₀.commutes]
  have hσ2x : (σ₀ ^ 2) x = algebraMap F₀ K₀ a + algebraMap F₀ K₀ b * Y₃ + algebraMap F₀ K₀ c * Y₃ ^ 2 := by
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_mul, map_mul, map_pow, σ₀_sq_Y,
      (σ₀ ^ 2).commutes, (σ₀ ^ 2).commutes, (σ₀ ^ 2).commutes]
  rw [hσx, hσ2x]
  conv_rhs => rw [hx]
  set p := algebraMap F₀ K₀ pi₀
  set A₀ := algebraMap F₀ K₀ a
  set B₀ := algebraMap F₀ K₀ b
  set C₀ := algebraMap F₀ K₀ c
  have h2 : (2 : K₀) = 0 := two_eq_zero_K₀
  have hs1 : Y + Y₂ + Y₃ = 0 := by
    unfold Y₂ Y₃
    have : Y + (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2) * Y) +
        (Y ^ 2 + algebraMap F₀ K₀ (t₀ ^ 2 + 1) * Y) =
        (2 : K₀) * (Y ^ 2 + (algebraMap F₀ K₀ (t₀ ^ 2) + 1) * Y) := by
      simp only [map_add, map_one]; ring
    rw [this, h2, zero_mul]
  have hPmap := P_map_eq_prod
  have hs2 : Y * Y₂ + Y * Y₃ + Y₂ * Y₃ = p ^ 2 := by
    have hcoeff := congr_arg (fun q => q.coeff 1) hPmap
    have hL : (P.map (algebraMap F₀ K₀)).coeff 1 = p ^ 2 := by
      have hP' : P.map (algebraMap F₀ K₀) = X ^ 3 + C (p ^ 2) * X + C (p ^ 2) := by
        change (Polynomial.X ^ 3 + Polynomial.C (pi₀ ^ 2) * Polynomial.X + Polynomial.C (pi₀ ^ 2)).map (algebraMap F₀ K₀) = _
        simp [p]
      rw [hP', Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    have hR : ((X - C Y) * (X - C Y₂) * (X - C Y₃)).coeff 1 = Y * Y₂ + Y * Y₃ + Y₂ * Y₃ := by
      have : (X - C Y) * (X - C Y₂) * (X - C Y₃) =
          X ^ 3 - C (Y + Y₂ + Y₃) * X ^ 2 + C (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) * X - C (Y * Y₂ * Y₃) := by
        simp only [map_add, map_mul]; ring
      rw [this, hs1, map_zero, zero_mul, sub_zero]
      simp
    rw [hL, hR] at hcoeff
    exact hcoeff.symm
  have hs3 : Y * Y₂ * Y₃ = p ^ 2 := by
    have hcoeff := congr_arg (fun q => q.coeff 0) hPmap
    have hL : (P.map (algebraMap F₀ K₀)).coeff 0 = p ^ 2 := by
      have hP' : P.map (algebraMap F₀ K₀) = X ^ 3 + C (p ^ 2) * X + C (p ^ 2) := by
        change (Polynomial.X ^ 3 + Polynomial.C (pi₀ ^ 2) * Polynomial.X + Polynomial.C (pi₀ ^ 2)).map (algebraMap F₀ K₀) = _
        simp [p]
      rw [hP', Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    have hR : ((X - C Y) * (X - C Y₂) * (X - C Y₃)).coeff 0 = -(Y * Y₂ * Y₃) := by
      have : (X - C Y) * (X - C Y₂) * (X - C Y₃) =
          X ^ 3 - C (Y + Y₂ + Y₃) * X ^ 2 + C (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) * X - C (Y * Y₂ * Y₃) := by
        simp only [map_add, map_mul]; ring
      rw [this, hs1, map_zero, zero_mul, sub_zero]
      simp
    rw [hL, hR] at hcoeff
    have hneg : -(Y * Y₂ * Y₃) = Y * Y₂ * Y₃ :=
      neg_eq_iff_add_eq_zero.mpr (add_self_K₀ _)
    rw [hneg] at hcoeff
    exact hcoeff.symm
  have hsq : Y ^ 2 + Y₂ ^ 2 + Y₃ ^ 2 = 0 := by
    have : Y ^ 2 + Y₂ ^ 2 + Y₃ ^ 2 = (Y + Y₂ + Y₃) ^ 2 - 2 * (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) := by ring
    rw [this, hs1, h2]; ring
  have hsq2 : Y ^ 2 * Y₂ ^ 2 + Y ^ 2 * Y₃ ^ 2 + Y₂ ^ 2 * Y₃ ^ 2 = p ^ 4 := by
    have : Y ^ 2 * Y₂ ^ 2 + Y ^ 2 * Y₃ ^ 2 + Y₂ ^ 2 * Y₃ ^ 2 =
        (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) ^ 2 - 2 * (Y * Y₂ * Y₃) * (Y + Y₂ + Y₃) := by ring
    rw [this, hs2, hs1]; ring
  have hmix1 : Y * Y₂ ^ 2 + Y * Y₃ ^ 2 + Y₂ * Y ^ 2 + Y₂ * Y₃ ^ 2 + Y₃ * Y ^ 2 + Y₃ * Y₂ ^ 2 = p ^ 2 := by
    have : Y * Y₂ ^ 2 + Y * Y₃ ^ 2 + Y₂ * Y ^ 2 + Y₂ * Y₃ ^ 2 + Y₃ * Y ^ 2 + Y₃ * Y₂ ^ 2 =
        (Y + Y₂ + Y₃) * (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) - 3 * (Y * Y₂ * Y₃) := by ring
    rw [this, hs1, hs3, zero_mul, zero_sub]
    have : -(3 * p ^ 2) - p ^ 2 = -2 * (2 * p ^ 2) := by ring
    rw [← sub_eq_zero, this, h2]; ring
  have hmix2 : Y * Y₂ * Y₃ ^ 2 + Y * Y₃ * Y₂ ^ 2 + Y₂ * Y₃ * Y ^ 2 = 0 := by
    have : Y * Y₂ * Y₃ ^ 2 + Y * Y₃ * Y₂ ^ 2 + Y₂ * Y₃ * Y ^ 2 = (Y * Y₂ * Y₃) * (Y + Y₂ + Y₃) := by ring
    rw [this, hs1, mul_zero]
  have hmix3 : Y * Y₂ ^ 2 * Y₃ ^ 2 + Y₂ * Y ^ 2 * Y₃ ^ 2 + Y₃ * Y ^ 2 * Y₂ ^ 2 = p ^ 4 := by
    have : Y * Y₂ ^ 2 * Y₃ ^ 2 + Y₂ * Y ^ 2 * Y₃ ^ 2 + Y₃ * Y ^ 2 * Y₂ ^ 2 =
        (Y * Y₂ * Y₃) * (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) := by ring
    rw [this, hs2, hs3]; ring
  have hRHS : (A₀ + B₀ * Y + C₀ * Y ^ 2) * (A₀ + B₀ * Y₂ + C₀ * Y₂ ^ 2) * (A₀ + B₀ * Y₃ + C₀ * Y₃ ^ 2) =
      A₀ ^ 3 +
      A₀ ^ 2 * B₀ * (Y + Y₂ + Y₃) +
      A₀ ^ 2 * C₀ * (Y ^ 2 + Y₂ ^ 2 + Y₃ ^ 2) +
      A₀ * B₀ ^ 2 * (Y * Y₂ + Y * Y₃ + Y₂ * Y₃) +
      A₀ * B₀ * C₀ * (Y * Y₂ ^ 2 + Y * Y₃ ^ 2 + Y₂ * Y ^ 2 + Y₂ * Y₃ ^ 2 + Y₃ * Y ^ 2 + Y₃ * Y₂ ^ 2) +
      A₀ * C₀ ^ 2 * (Y ^ 2 * Y₂ ^ 2 + Y ^ 2 * Y₃ ^ 2 + Y₂ ^ 2 * Y₃ ^ 2) +
      B₀ ^ 3 * (Y * Y₂ * Y₃) +
      B₀ ^ 2 * C₀ * (Y * Y₂ * Y₃ ^ 2 + Y * Y₃ * Y₂ ^ 2 + Y₂ * Y₃ * Y ^ 2) +
      B₀ * C₀ ^ 2 * (Y * Y₂ ^ 2 * Y₃ ^ 2 + Y₂ * Y ^ 2 * Y₃ ^ 2 + Y₃ * Y ^ 2 * Y₂ ^ 2) +
      C₀ ^ 3 * (Y * Y₂ * Y₃) ^ 2 := by ring
  rw [hRHS, hs1, hsq, hs2, hmix1, hsq2, hs3, hmix2, hmix3]
  unfold normK₀
  simp only [map_add, map_mul, map_pow, A₀, B₀, C₀, p]
  ring

lemma normK₀_mul (x y : K₀) : normK₀ (x * y) = normK₀ x * normK₀ y := by
  apply (algebraMap F₀ K₀).injective
  rw [map_mul, algebraMap_normK₀, algebraMap_normK₀, algebraMap_normK₀]
  simp only [map_mul]
  ring

lemma normK₀_one : normK₀ 1 = 1 := by
  apply (algebraMap F₀ K₀).injective
  rw [algebraMap_normK₀]
  simp

lemma normK₀_zero : normK₀ 0 = 0 := by
  apply (algebraMap F₀ K₀).injective
  rw [algebraMap_normK₀]
  simp

lemma normK₀_gal (τ : K₀ ≃ₐ[F₀] K₀) (x : K₀) : normK₀ (τ x) = normK₀ x := by
  apply (algebraMap F₀ K₀).injective
  rw [algebraMap_normK₀, algebraMap_normK₀]
  rcases gal_K₀_cases τ with rfl | rfl | rfl
  · rfl
  · have h3 : (σ₀ ^ 2) (σ₀ x) = x := by
      have := AlgEquiv.congr_fun σ₀_cube x
      simpa [pow_succ, pow_two] using this
    change σ₀ x * (σ₀ (σ₀ x)) * ((σ₀ ^ 2) (σ₀ x)) = x * σ₀ x * (σ₀ ^ 2) x
    rw [h3]
    change σ₀ x * (σ₀ ^ 2) x * x = x * σ₀ x * (σ₀ ^ 2) x
    ring
  · have h3a : σ₀ ((σ₀ ^ 2) x) = x := by
      have := AlgEquiv.congr_fun σ₀_cube x
      simpa [pow_succ, pow_two] using this
    have h3b : (σ₀ ^ 2) ((σ₀ ^ 2) x) = σ₀ x := by
      change σ₀ (σ₀ ((σ₀ ^ 2) x)) = σ₀ x
      rw [h3a]
    rw [h3a, h3b]
    ring

noncomputable def p₁ : IsDedekindDomain.HeightOneSpectrum R₀ where
  asIdeal := Ideal.span {tPoly}
  isPrime := (Ideal.span_singleton_prime tPoly_ne_zero).mpr irreducible_tPoly.prime
  ne_bot := by simp [tPoly_ne_zero]

noncomputable def p₂ : IsDedekindDomain.HeightOneSpectrum R₀ where
  asIdeal := Ideal.span {piPoly}
  isPrime := (Ideal.span_singleton_prime piPoly_ne_zero).mpr irreducible_piPoly.prime
  ne_bot := by simp [piPoly_ne_zero]

noncomputable def v₁ : Valuation F₀ (WithZero (Multiplicative ℤ)) := p₁.valuation F₀
noncomputable def v₂ : Valuation F₀ (WithZero (Multiplicative ℤ)) := p₂.valuation F₀

lemma v₁_t₀ : v₁ t₀ = WithZero.exp (-1) := by
  unfold v₁ t₀
  rw [p₁.valuation_of_algebraMap, p₁.intValuation_singleton tPoly_ne_zero rfl]

lemma v₂_pi₀ : v₂ pi₀ = WithZero.exp (-1) := by
  unfold v₂ pi₀
  rw [p₂.valuation_of_algebraMap, p₂.intValuation_singleton piPoly_ne_zero rfl]

lemma v₁_pi₀ : v₁ pi₀ = 1 := by
  unfold v₁ pi₀
  rw [p₁.valuation_of_algebraMap, p₁.intValuation_eq_one_iff]
  intro hmem
  rw [p₁, Ideal.mem_span_singleton] at hmem
  have h0 : piPoly.eval (0 : ZMod 2) = 0 := by
    rcases hmem with ⟨q, hq⟩
    have := congr_arg (Polynomial.eval (0 : ZMod 2)) hq
    simpa [tPoly] using this
  have : piPoly.eval (0 : ZMod 2) = 1 := by simp [piPoly]
  rw [this] at h0
  exact one_ne_zero h0

lemma v₁_surjective : Function.Surjective v₁ := p₁.valuation_surjective F₀
lemma v₂_surjective : Function.Surjective v₂ := p₂.valuation_surjective F₀

lemma exp_pow_eq (m : ℤ) (k : ℕ) : (WithZero.exp m) ^ k = WithZero.exp (k * m) := by
  rw [← WithZero.exp_nsmul]; rfl

lemma eq_zero_or_exp (x : WithZero (Multiplicative ℤ)) : x = 0 ∨ ∃ m : ℤ, x = WithZero.exp m := by
  by_cases h : x = 0
  · exact Or.inl h
  · obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    exact Or.inr ⟨Multiplicative.toAdd u, rfl⟩

lemma v₁_res_trichotomy (z : F₀) (hz : v₁ z ≤ 1) : v₁ z < 1 ∨ v₁ (z - 1) < 1 := by
  obtain ⟨num, den, hden0, hcop, rfl⟩ : ∃ num den : R₀, den ≠ 0 ∧ IsCoprime num den ∧
      z = algebraMap R₀ F₀ num / algebraMap R₀ F₀ den :=
    ⟨z.num, z.denom, z.denom_ne_zero, z.isCoprime_num_denom, (RatFunc.num_div_denom z).symm⟩
  have hden_ne : algebraMap R₀ F₀ den ≠ 0 := by
    intro h; exact hden0 ((IsFractionRing.injective R₀ F₀) (by simpa using h))
  have hden_not_dvd : ¬ (tPoly ∣ den) := by
    intro hdvd
    have hnum_not_dvd : ¬ (tPoly ∣ num) := by
      intro hnd
      rcases hcop with ⟨u, v, huv⟩
      have h1 : tPoly ∣ (1 : R₀) := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hnd u) (dvd_mul_of_dvd_right hdvd v)
      exact irreducible_tPoly.not_isUnit (isUnit_of_dvd_one h1)
    have hv_num : v₁ (algebraMap R₀ F₀ num) = 1 := by
      rw [v₁, p₁.valuation_of_algebraMap, p₁.intValuation_eq_one_iff]
      intro hm; rw [p₁, Ideal.mem_span_singleton] at hm; exact hnum_not_dvd hm
    have hv_den : v₁ (algebraMap R₀ F₀ den) < 1 := by
      rw [v₁, p₁.valuation_of_algebraMap, p₁.intValuation_lt_one_iff_mem]
      rw [p₁, Ideal.mem_span_singleton]; exact hdvd
    have hv_den_pos : 0 < v₁ (algebraMap R₀ F₀ den) := zero_lt_iff.mpr (by simp [hden_ne])
    rw [map_div₀, hv_num, div_le_one₀ hv_den_pos] at hz
    exact not_lt_of_ge hz hv_den
  have hv_den1 : v₁ (algebraMap R₀ F₀ den) = 1 := by
    rw [v₁, p₁.valuation_of_algebraMap, p₁.intValuation_eq_one_iff]
    intro hm; rw [p₁, Ideal.mem_span_singleton] at hm; exact hden_not_dvd hm
  by_cases hnd : tPoly ∣ num
  · left
    rw [map_div₀, hv_den1, div_one, v₁, p₁.valuation_of_algebraMap, p₁.intValuation_lt_one_iff_mem]
    rw [p₁, Ideal.mem_span_singleton]; exact hnd
  · right
    have heval_den : den.coeff 0 = 1 := by
      have h0 : den.coeff 0 ≠ 0 := fun h => hden_not_dvd (Polynomial.X_dvd_iff.mpr h)
      have : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
      exact this _ h0
    have heval_num : num.coeff 0 = 1 := by
      have h0 : num.coeff 0 ≠ 0 := fun h => hnd (Polynomial.X_dvd_iff.mpr h)
      have : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
      exact this _ h0
    have hdvd_sub : tPoly ∣ (num - den) := by
      apply Polynomial.X_dvd_iff.mpr
      simp [heval_num, heval_den]
    have hsub : algebraMap R₀ F₀ num / algebraMap R₀ F₀ den - 1 =
        algebraMap R₀ F₀ (num - den) / algebraMap R₀ F₀ den := by
      rw [map_sub, sub_div, div_self hden_ne]
    rw [hsub, map_div₀, hv_den1, div_one, v₁, p₁.valuation_of_algebraMap, p₁.intValuation_lt_one_iff_mem]
    rw [p₁, Ideal.mem_span_singleton]; exact hdvd_sub

lemma v₁_normK₀ (x : K₀) :
    v₁ (normK₀ x) = max (v₁ (c₀ x)) (max (v₁ (c₁ x)) (v₁ (c₂ x))) ^ 3 := by
  set a := c₀ x; set b := c₁ x; set c := c₂ x
  set M := max (v₁ a) (max (v₁ b) (v₁ c))
  by_cases hM : M = 0
  · have ha : a = 0 := v₁.zero_iff.mp (le_antisymm (le_trans (le_max_left _ _) hM.le) zero_le')
    have hb : b = 0 := v₁.zero_iff.mp (le_antisymm (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM.le) zero_le')
    have hc : c = 0 := v₁.zero_iff.mp (le_antisymm (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM.le) zero_le')
    simp [normK₀, a, b, c, ha, hb, hc, hM]
  · obtain ⟨s, hs⟩ := v₁_surjective M
    have hs0 : s ≠ 0 := fun h => hM (by simpa [h] using hs.symm)
    set a' := a / s; set b' := b / s; set c' := c / s
    have hnorm : normK₀ x = s ^ 3 * (a' ^ 3 + b' ^ 3 * pi₀ ^ 2 + c' ^ 3 * pi₀ ^ 4 +
        a' * b' ^ 2 * pi₀ ^ 2 + a' * b' * c' * pi₀ ^ 2 + a' * c' ^ 2 * pi₀ ^ 4 +
        b' * c' ^ 2 * pi₀ ^ 4) := by
      unfold normK₀
      change a ^ 3 + b ^ 3 * pi₀ ^ 2 + c ^ 3 * pi₀ ^ 4 +
        a * b ^ 2 * pi₀ ^ 2 + a * b * c * pi₀ ^ 2 + a * c ^ 2 * pi₀ ^ 4 + b * c ^ 2 * pi₀ ^ 4 = _
      simp only [a', b', c']
      field_simp [hs0]
    rw [hnorm, map_mul, map_pow, hs]
    suffices hv1 : v₁ (a' ^ 3 + b' ^ 3 * pi₀ ^ 2 + c' ^ 3 * pi₀ ^ 4 +
        a' * b' ^ 2 * pi₀ ^ 2 + a' * b' * c' * pi₀ ^ 2 + a' * c' ^ 2 * pi₀ ^ 4 +
        b' * c' ^ 2 * pi₀ ^ 4) = 1 by
      rw [hv1, mul_one]
    have ha'_le : v₁ a' ≤ 1 := by
      rw [map_div₀, hs]; exact div_le_one_of_le₀ (le_max_left _ _) zero_le'
    have hb'_le : v₁ b' ≤ 1 := by
      rw [map_div₀, hs]; exact div_le_one_of_le₀ (le_trans (le_max_left _ _) (le_max_right _ _)) zero_le'
    have hc'_le : v₁ c' ≤ 1 := by
      rw [map_div₀, hs]; exact div_le_one_of_le₀ (le_trans (le_max_right _ _) (le_max_right _ _)) zero_le'
    have hmax1 : v₁ a' = 1 ∨ v₁ b' = 1 ∨ v₁ c' = 1 := by
      have hM_mem : M = v₁ a ∨ M = v₁ b ∨ M = v₁ c := by
        rcases max_choice (v₁ a) (max (v₁ b) (v₁ c)) with h | h
        · exact Or.inl h
        · rcases max_choice (v₁ b) (v₁ c) with h2 | h2
          · exact Or.inr (Or.inl (h.trans h2))
          · exact Or.inr (Or.inr (h.trans h2))
      rcases hM_mem with h | h | h
      · left; rw [map_div₀, hs, ← h, div_self hM]
      · right; left; rw [map_div₀, hs, ← h, div_self hM]
      · right; right; rw [map_div₀, hs, ← h, div_self hM]
    have hpi_sub : v₁ (pi₀ - 1) < 1 := by
      have : pi₀ - 1 = algebraMap R₀ F₀ (Polynomial.X ^ 2 + Polynomial.X) := by
        unfold pi₀ piPoly; simp
      rw [this, v₁, p₁.valuation_of_algebraMap, p₁.intValuation_lt_one_iff_mem]
      rw [p₁, Ideal.mem_span_singleton]
      exact ⟨Polynomial.X + 1, by unfold tPoly; ring⟩
    have hpick : ∀ z : F₀, v₁ z ≤ 1 → ∃ e : F₀, (e = 0 ∨ e = 1) ∧ v₁ (z - e) < 1 ∧ (v₁ z = 1 → e = 1) := by
      intro z hz
      rcases v₁_res_trichotomy z hz with h0 | h1
      · exact ⟨0, Or.inl rfl, by simpa using h0, fun h => absurd h (ne_of_lt h0)⟩
      · exact ⟨1, Or.inr rfl, h1, fun _ => rfl⟩
    obtain ⟨A, hA_c, hea, hea1⟩ := hpick a' ha'_le
    obtain ⟨B, hB_c, heb, heb1⟩ := hpick b' hb'_le
    obtain ⟨C, hC_c, hec, hec1⟩ := hpick c' hc'_le
    have hne000 : ¬ (A = 0 ∧ B = 0 ∧ C = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      rcases hmax1 with h | h | h
      · exact zero_ne_one (hea1 h)
      · exact zero_ne_one (heb1 h)
      · exact zero_ne_one (hec1 h)
    have hv_lt_mul : ∀ {x y : F₀}, v₁ x < 1 → v₁ y ≤ 1 → v₁ (x * y) < 1 := by
      intro x y hx hy
      rw [map_mul]
      calc v₁ x * v₁ y ≤ v₁ x * 1 := mul_le_mul_of_nonneg_left hy zero_le
        _ = v₁ x := mul_one _
        _ < 1 := hx
    have hv_congr_mul : ∀ {x₁ x₂ y₁ y₂ : F₀}, v₁ x₁ ≤ 1 → v₁ y₂ ≤ 1 →
        v₁ (x₁ - x₂) < 1 → v₁ (y₁ - y₂) < 1 → v₁ (x₁ * y₁ - x₂ * y₂) < 1 := by
      intro x₁ x₂ y₁ y₂ hx₁ hy₂ hx hy
      have : x₁ * y₁ - x₂ * y₂ = x₁ * (y₁ - y₂) + (x₁ - x₂) * y₂ := by ring
      rw [this]
      refine lt_of_le_of_lt (v₁.map_add _ _) (max_lt ?_ ?_)
      · rw [mul_comm]; exact hv_lt_mul hy hx₁
      · exact hv_lt_mul hx hy₂
    have hv_congr_add : ∀ {x₁ x₂ y₁ y₂ : F₀},
        v₁ (x₁ - x₂) < 1 → v₁ (y₁ - y₂) < 1 → v₁ ((x₁ + y₁) - (x₂ + y₂)) < 1 := by
      intro x₁ x₂ y₁ y₂ hx hy
      have : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by ring
      rw [this]
      exact lt_of_le_of_lt (v₁.map_add _ _) (max_lt hx hy)
    have hA_le : v₁ A ≤ 1 := by rcases hA_c with rfl | rfl <;> simp
    have hB_le : v₁ B ≤ 1 := by rcases hB_c with rfl | rfl <;> simp
    have hC_le : v₁ C ≤ 1 := by rcases hC_c with rfl | rfl <;> simp
    have hpi_le : v₁ pi₀ ≤ 1 := le_of_eq v₁_pi₀
    have hpi2 : v₁ (pi₀ ^ 2 - 1) < 1 := by
      simpa [sq] using hv_congr_mul hpi_le (by simp) hpi_sub hpi_sub
    have hpi2_le : v₁ (pi₀ ^ 2) ≤ 1 := by rw [map_pow, v₁_pi₀, one_pow]
    have hpi4 : v₁ (pi₀ ^ 4 - 1) < 1 := by
      have : pi₀ ^ 4 - 1 = pi₀ ^ 2 * pi₀ ^ 2 - 1 * 1 := by ring
      rw [this]; exact hv_congr_mul hpi2_le (by simp) hpi2 hpi2
    have ha2 : v₁ (a' ^ 2 - A ^ 2) < 1 := by simpa [sq] using hv_congr_mul ha'_le hA_le hea hea
    have hb2 : v₁ (b' ^ 2 - B ^ 2) < 1 := by simpa [sq] using hv_congr_mul hb'_le hB_le heb heb
    have hc2 : v₁ (c' ^ 2 - C ^ 2) < 1 := by simpa [sq] using hv_congr_mul hc'_le hC_le hec hec
    have ha'2_le : v₁ (a' ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha'_le
    have hb'2_le : v₁ (b' ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hb'_le
    have hc'2_le : v₁ (c' ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hc'_le
    have hB2_le : v₁ (B ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hB_le
    have hC2_le : v₁ (C ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hC_le
    have ha3 : v₁ (a' ^ 3 - A ^ 3) < 1 := by
      simpa [pow_succ] using hv_congr_mul ha'2_le hA_le ha2 hea
    have hb3 : v₁ (b' ^ 3 - B ^ 3) < 1 := by
      simpa [pow_succ] using hv_congr_mul hb'2_le hB_le hb2 heb
    have hc3 : v₁ (c' ^ 3 - C ^ 3) < 1 := by
      simpa [pow_succ] using hv_congr_mul hc'2_le hC_le hc2 hec
    have hb'3_le : v₁ (b' ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hb'_le
    have hc'3_le : v₁ (c' ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hc'_le
    have ht2 : v₁ (b' ^ 3 * pi₀ ^ 2 - B ^ 3) < 1 := by
      simpa using hv_congr_mul hb'3_le (by simp) hb3 hpi2
    have ht3 : v₁ (c' ^ 3 * pi₀ ^ 4 - C ^ 3) < 1 := by
      simpa using hv_congr_mul hc'3_le (by simp) hc3 hpi4
    have hab2 : v₁ (a' * b' ^ 2 - A * B ^ 2) < 1 := hv_congr_mul ha'_le hB2_le hea hb2
    have hab2_le : v₁ (a' * b' ^ 2) ≤ 1 := by rw [map_mul]; exact mul_le_one₀ ha'_le zero_le hb'2_le
    have ht4 : v₁ (a' * b' ^ 2 * pi₀ ^ 2 - A * B ^ 2) < 1 := by
      simpa using hv_congr_mul hab2_le (by simp) hab2 hpi2
    have hab : v₁ (a' * b' - A * B) < 1 := hv_congr_mul ha'_le hB_le hea heb
    have hab_le : v₁ (a' * b') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ ha'_le zero_le hb'_le
    have habc : v₁ (a' * b' * c' - A * B * C) < 1 := hv_congr_mul hab_le hC_le hab hec
    have habc_le : v₁ (a' * b' * c') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hab_le zero_le hc'_le
    have ht5 : v₁ (a' * b' * c' * pi₀ ^ 2 - A * B * C) < 1 := by
      simpa using hv_congr_mul habc_le (by simp) habc hpi2
    have hac2 : v₁ (a' * c' ^ 2 - A * C ^ 2) < 1 := hv_congr_mul ha'_le hC2_le hea hc2
    have hac2_le : v₁ (a' * c' ^ 2) ≤ 1 := by rw [map_mul]; exact mul_le_one₀ ha'_le zero_le hc'2_le
    have ht6 : v₁ (a' * c' ^ 2 * pi₀ ^ 4 - A * C ^ 2) < 1 := by
      simpa using hv_congr_mul hac2_le (by simp) hac2 hpi4
    have hbc2 : v₁ (b' * c' ^ 2 - B * C ^ 2) < 1 := hv_congr_mul hb'_le hC2_le heb hc2
    have hbc2_le : v₁ (b' * c' ^ 2) ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hb'_le zero_le hc'2_le
    have ht7 : v₁ (b' * c' ^ 2 * pi₀ ^ 4 - B * C ^ 2) < 1 := by
      simpa using hv_congr_mul hbc2_le (by simp) hbc2 hpi4
    have hsum_lt : v₁ ((a' ^ 3 + b' ^ 3 * pi₀ ^ 2 + c' ^ 3 * pi₀ ^ 4 +
        a' * b' ^ 2 * pi₀ ^ 2 + a' * b' * c' * pi₀ ^ 2 + a' * c' ^ 2 * pi₀ ^ 4 +
        b' * c' ^ 2 * pi₀ ^ 4) -
        (A ^ 3 + B ^ 3 + C ^ 3 + A * B ^ 2 + A * B * C + A * C ^ 2 + B * C ^ 2)) < 1 :=
      hv_congr_add (hv_congr_add (hv_congr_add (hv_congr_add (hv_congr_add (hv_congr_add ha3 ht2) ht3) ht4) ht5) ht6) ht7
    have hABC_one : A ^ 3 + B ^ 3 + C ^ 3 + A * B ^ 2 + A * B * C + A * C ^ 2 + B * C ^ 2 = 1 := by
      have h2 := two_eq_zero_F₀
      rcases hA_c with rfl | rfl <;> rcases hB_c with rfl | rfl <;> rcases hC_c with rfl | rfl
      · exfalso; exact hne000 ⟨rfl, rfl, rfl⟩
      · ring
      · ring
      · have : (0 : F₀) ^ 3 + 1 ^ 3 + 1 ^ 3 + 0 * 1 ^ 2 + 0 * 1 * 1 + 0 * 1 ^ 2 + 1 * 1 ^ 2 = (2 : F₀) + 1 := by ring
        rw [this, h2, zero_add]
      · ring
      · have : (1 : F₀) ^ 3 + 0 ^ 3 + 1 ^ 3 + 1 * 0 ^ 2 + 1 * 0 * 1 + 1 * 1 ^ 2 + 0 * 1 ^ 2 = (2 : F₀) + 1 := by ring
        rw [this, h2, zero_add]
      · have : (1 : F₀) ^ 3 + 1 ^ 3 + 0 ^ 3 + 1 * 1 ^ 2 + 1 * 1 * 0 + 1 * 0 ^ 2 + 1 * 0 ^ 2 = (2 : F₀) + 1 := by ring
        rw [this, h2, zero_add]
      · have : (1 : F₀) ^ 3 + 1 ^ 3 + 1 ^ 3 + 1 * 1 ^ 2 + 1 * 1 * 1 + 1 * 1 ^ 2 + 1 * 1 ^ 2 = (2 : F₀) * 3 + 1 := by ring
        rw [this, h2, zero_mul, zero_add]
    rw [hABC_one] at hsum_lt
    set S := a' ^ 3 + b' ^ 3 * pi₀ ^ 2 + c' ^ 3 * pi₀ ^ 4 +
        a' * b' ^ 2 * pi₀ ^ 2 + a' * b' * c' * pi₀ ^ 2 + a' * c' ^ 2 * pi₀ ^ 4 +
        b' * c' ^ 2 * pi₀ ^ 4
    have hS : S = 1 + (S - 1) := by ring
    rw [hS, Valuation.map_add_eq_of_lt_left v₁ (by simpa using hsum_lt), map_one]

lemma v₂_normK₀ (x : K₀) :
    v₂ (normK₀ x) =
      max (v₂ (c₀ x) ^ 3) (max (v₂ (c₁ x) ^ 3 * WithZero.exp (-2)) (v₂ (c₂ x) ^ 3 * WithZero.exp (-4))) := by
  set a := c₀ x; set b := c₁ x; set c := c₂ x
  set A := v₂ a ^ 3
  set B := v₂ b ^ 3 * WithZero.exp (-2)
  set C := v₂ c ^ 3 * WithZero.exp (-4)
  set M := max A (max B C)
  have hne_AB : A ≠ 0 → A ≠ B := by
    intro hA0 hEq
    rcases eq_zero_or_exp (v₂ a) with ha | ⟨m, hm⟩
    · exact hA0 (by simp [A, ha])
    rcases eq_zero_or_exp (v₂ b) with hb | ⟨n, hn⟩
    · exact hA0 (by simp [B, hb] at hEq; exact hEq)
    have h1 : A = WithZero.exp (3 * m) := by dsimp only [A]; rw [hm, exp_pow_eq]; rfl
    have h2 : B = WithZero.exp (3 * n + -2) := by
      dsimp only [B]; rw [hn, exp_pow_eq, ← WithZero.exp_add]; rfl
    rw [h1, h2] at hEq
    have := WithZero.exp_injective hEq
    omega
  have hne_AC : A ≠ 0 → A ≠ C := by
    intro hA0 hEq
    rcases eq_zero_or_exp (v₂ a) with ha | ⟨m, hm⟩
    · exact hA0 (by simp [A, ha])
    rcases eq_zero_or_exp (v₂ c) with hc | ⟨n, hn⟩
    · exact hA0 (by simp [C, hc] at hEq; exact hEq)
    have h1 : A = WithZero.exp (3 * m) := by dsimp only [A]; rw [hm, exp_pow_eq]; rfl
    have h2 : C = WithZero.exp (3 * n + -4) := by
      dsimp only [C]; rw [hn, exp_pow_eq, ← WithZero.exp_add]; rfl
    rw [h1, h2] at hEq
    have := WithZero.exp_injective hEq
    omega
  have hne_BC : B ≠ 0 → B ≠ C := by
    intro hB0 hEq
    rcases eq_zero_or_exp (v₂ b) with hb | ⟨m, hm⟩
    · exact hB0 (by simp [B, hb])
    rcases eq_zero_or_exp (v₂ c) with hc | ⟨n, hn⟩
    · exact hB0 (by simp [C, hc] at hEq; exact hEq)
    have h1 : B = WithZero.exp (3 * m + -2) := by
      dsimp only [B]; rw [hm, exp_pow_eq, ← WithZero.exp_add]; rfl
    have h2 : C = WithZero.exp (3 * n + -4) := by
      dsimp only [C]; rw [hn, exp_pow_eq, ← WithZero.exp_add]; rfl
    rw [h1, h2] at hEq
    have := WithZero.exp_injective hEq
    omega
  by_cases hM : M = 0
  · have hA0 : A = 0 := le_antisymm (le_trans (le_max_left _ _) hM.le) zero_le'
    have hB0 : B = 0 := le_antisymm (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM.le) zero_le'
    have hC0 : C = 0 := le_antisymm (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM.le) zero_le'
    have ha : a = 0 := v₂.zero_iff.mp (by simpa [A] using hA0)
    have hb : b = 0 := v₂.zero_iff.mp (by simpa [B] using hB0)
    have hc : c = 0 := v₂.zero_iff.mp (by simpa [C] using hC0)
    simp [normK₀, a, b, c, ha, hb, hc, hM]
  · have hM_pos : 0 < M := zero_lt_iff.mpr hM
    have hvpi2 : v₂ (pi₀ ^ 2) = WithZero.exp (-2) := by rw [map_pow, v₂_pi₀, exp_pow_eq]; rfl
    have hvpi4 : v₂ (pi₀ ^ 4) = WithZero.exp (-4) := by rw [map_pow, v₂_pi₀, exp_pow_eq]; rfl
    -- Helper: prove each cross term < M by destructuring v₂ a, v₂ b, v₂ c into 0 or exp!
    have hA_le : A ≤ M := le_max_left _ _
    have hB_le : B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC_le : C ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨mM, hmM⟩ : ∃ mM : ℤ, M = WithZero.exp mM := by
      rcases eq_zero_or_exp M with h0 | h
      · exact absurd h0 hM
      · exact h
    have hcross1 : v₂ (a * b ^ 2 * pi₀ ^ 2) < M := by
      rcases eq_zero_or_exp (v₂ a) with ha | ⟨u, hu⟩
      · simpa [map_mul, ha] using hM_pos
      rcases eq_zero_or_exp (v₂ b) with hb | ⟨v, hv⟩
      · simpa [map_mul, map_pow, hb] using hM_pos
      have hu' : 3 * u ≤ mM := by
        have h : WithZero.exp (3 * u) ≤ WithZero.exp mM := by
          have hA' : A = WithZero.exp (3 * u) := by dsimp only [A]; rw [hu, exp_pow_eq]; rfl
          rwa [← hA', ← hmM]
        exact WithZero.exp_le_exp.mp h
      have hv' : 3 * v + -2 ≤ mM := by
        have h : WithZero.exp (3 * v + -2) ≤ WithZero.exp mM := by
          have hB' : B = WithZero.exp (3 * v + -2) := by
            dsimp only [B]; rw [hv, exp_pow_eq, ← WithZero.exp_add]; rfl
          rwa [← hB', ← hmM]
        exact WithZero.exp_le_exp.mp h
      rw [map_mul, map_mul, map_pow, hu, hv, hvpi2, exp_pow_eq, ← WithZero.exp_add, ← WithZero.exp_add, hmM,
        WithZero.exp_lt_exp]
      omega
    have hcross2 : v₂ (a * c ^ 2 * pi₀ ^ 4) < M := by
      rcases eq_zero_or_exp (v₂ a) with ha | ⟨u, hu⟩
      · simpa [map_mul, ha] using hM_pos
      rcases eq_zero_or_exp (v₂ c) with hc | ⟨w, hw⟩
      · simpa [map_mul, map_pow, hc] using hM_pos
      have hu' : 3 * u ≤ mM := by
        have h : WithZero.exp (3 * u) ≤ WithZero.exp mM := by
          have hA' : A = WithZero.exp (3 * u) := by dsimp only [A]; rw [hu, exp_pow_eq]; rfl
          rwa [← hA', ← hmM]
        exact WithZero.exp_le_exp.mp h
      have hw' : 3 * w + -4 ≤ mM := by
        have h : WithZero.exp (3 * w + -4) ≤ WithZero.exp mM := by
          have hC' : C = WithZero.exp (3 * w + -4) := by
            dsimp only [C]; rw [hw, exp_pow_eq, ← WithZero.exp_add]; rfl
          rwa [← hC', ← hmM]
        exact WithZero.exp_le_exp.mp h
      rw [map_mul, map_mul, map_pow, hu, hw, hvpi4, exp_pow_eq, ← WithZero.exp_add, ← WithZero.exp_add, hmM,
        WithZero.exp_lt_exp]
      omega
    have hcross3 : v₂ (b * c ^ 2 * pi₀ ^ 4) < M := by
      rcases eq_zero_or_exp (v₂ b) with hb | ⟨v, hv⟩
      · simpa [map_mul, hb] using hM_pos
      rcases eq_zero_or_exp (v₂ c) with hc | ⟨w, hw⟩
      · simpa [map_mul, map_pow, hc] using hM_pos
      have hv' : 3 * v + -2 ≤ mM := by
        have h : WithZero.exp (3 * v + -2) ≤ WithZero.exp mM := by
          have hB' : B = WithZero.exp (3 * v + -2) := by
            dsimp only [B]; rw [hv, exp_pow_eq, ← WithZero.exp_add]; rfl
          rwa [← hB', ← hmM]
        exact WithZero.exp_le_exp.mp h
      have hw' : 3 * w + -4 ≤ mM := by
        have h : WithZero.exp (3 * w + -4) ≤ WithZero.exp mM := by
          have hC' : C = WithZero.exp (3 * w + -4) := by
            dsimp only [C]; rw [hw, exp_pow_eq, ← WithZero.exp_add]; rfl
          rwa [← hC', ← hmM]
        exact WithZero.exp_le_exp.mp h
      rw [map_mul, map_mul, map_pow, hv, hw, hvpi4, exp_pow_eq, ← WithZero.exp_add, ← WithZero.exp_add, hmM,
        WithZero.exp_lt_exp]
      omega
    have hcross4 : v₂ (a * b * c * pi₀ ^ 2) < M := by
      rcases eq_zero_or_exp (v₂ a) with ha | ⟨u, hu⟩
      · simpa [map_mul, ha] using hM_pos
      rcases eq_zero_or_exp (v₂ b) with hb | ⟨v, hv⟩
      · simpa [map_mul, hb] using hM_pos
      rcases eq_zero_or_exp (v₂ c) with hc | ⟨w, hw⟩
      · simpa [map_mul, hc] using hM_pos
      have hu' : 3 * u ≤ mM := by
        have h : WithZero.exp (3 * u) ≤ WithZero.exp mM := by
          have hA' : A = WithZero.exp (3 * u) := by dsimp only [A]; rw [hu, exp_pow_eq]; rfl
          rwa [← hA', ← hmM]
        exact WithZero.exp_le_exp.mp h
      have hv' : 3 * v + -2 ≤ mM := by
        have h : WithZero.exp (3 * v + -2) ≤ WithZero.exp mM := by
          have hB' : B = WithZero.exp (3 * v + -2) := by
            dsimp only [B]; rw [hv, exp_pow_eq, ← WithZero.exp_add]; rfl
          rwa [← hB', ← hmM]
        exact WithZero.exp_le_exp.mp h
      have hw' : 3 * w + -4 ≤ mM := by
        have h : WithZero.exp (3 * w + -4) ≤ WithZero.exp mM := by
          have hC' : C = WithZero.exp (3 * w + -4) := by
            dsimp only [C]; rw [hw, exp_pow_eq, ← WithZero.exp_add]; rfl
          rwa [← hC', ← hmM]
        exact WithZero.exp_le_exp.mp h
      rw [map_mul, map_mul, map_mul, hu, hv, hw, hvpi2, ← WithZero.exp_add, ← WithZero.exp_add,
        ← WithZero.exp_add, hmM, WithZero.exp_lt_exp]
      omega
    have hpure : v₂ (a ^ 3 + b ^ 3 * pi₀ ^ 2 + c ^ 3 * pi₀ ^ 4) = M := by
      have hv1 : v₂ (a ^ 3) = A := by simp [A]
      have hv2 : v₂ (b ^ 3 * pi₀ ^ 2) = B := by rw [map_mul, map_pow, hvpi2]
      have hv3 : v₂ (c ^ 3 * pi₀ ^ 4) = C := by rw [map_mul, map_pow, hvpi4]
      rcases max_choice A (max B C) with hMA | hMBC
      · have hA_eq : A = M := hMA.symm
        have hB_lt : B < A := lt_of_le_of_ne (hB_le.trans hA_eq.symm.le) (hne_AB (hA_eq ▸ hM)).symm
        have hC_lt : C < A := lt_of_le_of_ne (hC_le.trans hA_eq.symm.le) (hne_AC (hA_eq ▸ hM)).symm
        rw [add_assoc, Valuation.map_add_eq_of_lt_left v₂]
        · rw [hv1, hA_eq]
        · exact lt_of_le_of_lt (v₂.map_add _ _) (by rw [hv1, hv2, hv3]; exact max_lt hB_lt hC_lt)
      · rcases max_choice B C with hMB | hMC
        · have hB_eq : B = M := (hMBC.trans hMB).symm
          have hA_lt : A < B := lt_of_le_of_ne (hA_le.trans hB_eq.symm.le) (fun h => hne_AB (h ▸ hB_eq ▸ hM) h)
          have hC_lt : C < B := lt_of_le_of_ne (hC_le.trans hB_eq.symm.le) (hne_BC (hB_eq ▸ hM)).symm
          have hrearr : a ^ 3 + b ^ 3 * pi₀ ^ 2 + c ^ 3 * pi₀ ^ 4 =
              b ^ 3 * pi₀ ^ 2 + (a ^ 3 + c ^ 3 * pi₀ ^ 4) := by ring
          rw [hrearr, Valuation.map_add_eq_of_lt_left v₂]
          · rw [hv2, hB_eq]
          · exact lt_of_le_of_lt (v₂.map_add _ _) (by rw [hv1, hv2, hv3]; exact max_lt hA_lt hC_lt)
        · have hC_eq : C = M := (hMBC.trans hMC).symm
          have hA_lt : A < C := lt_of_le_of_ne (hA_le.trans hC_eq.symm.le) (fun h => hne_AC (h ▸ hC_eq ▸ hM) h)
          have hB_lt : B < C := lt_of_le_of_ne (hB_le.trans hC_eq.symm.le) (fun h => hne_BC (h ▸ hC_eq ▸ hM) h)
          rw [Valuation.map_add_eq_of_lt_right v₂]
          · rw [hv3, hC_eq]
          · exact lt_of_le_of_lt (v₂.map_add _ _) (by rw [hv1, hv2, hv3]; exact max_lt hA_lt hB_lt)
    have hcross_all : v₂ (a * b ^ 2 * pi₀ ^ 2 + a * b * c * pi₀ ^ 2 + a * c ^ 2 * pi₀ ^ 4 +
        b * c ^ 2 * pi₀ ^ 4) < M := by
      refine lt_of_le_of_lt (v₂.map_add_le_max' _ _) (max_lt ?_ hcross3)
      refine lt_of_le_of_lt (v₂.map_add_le_max' _ _) (max_lt ?_ hcross2)
      exact lt_of_le_of_lt (v₂.map_add_le_max' _ _) (max_lt hcross1 hcross4)
    have hsplit : normK₀ x = (a ^ 3 + b ^ 3 * pi₀ ^ 2 + c ^ 3 * pi₀ ^ 4) +
        (a * b ^ 2 * pi₀ ^ 2 + a * b * c * pi₀ ^ 2 + a * c ^ 2 * pi₀ ^ 4 + b * c ^ 2 * pi₀ ^ 4) := by
      unfold normK₀; dsimp only [a, b, c]; ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left v₂ (hpure ▸ hcross_all), hpure]

lemma cube_injective_withZero {x y : WithZero (Multiplicative ℤ)} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases eq_zero_or_exp x with rfl | ⟨m, rfl⟩
  · exact ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h.symm).symm
  rcases eq_zero_or_exp y with rfl | ⟨n, rfl⟩
  · exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h
  rw [exp_pow_eq, exp_pow_eq] at h
  have := WithZero.exp_injective h
  congr 1; omega

noncomputable def vK₁ : Valuation K₀ (WithZero (Multiplicative ℤ)) where
  toFun x := max (v₁ (c₀ x)) (max (v₁ (c₁ x)) (v₁ (c₂ x)))
  map_zero' := by simp [c₀_zero, c₁_zero, c₂_zero]
  map_one' := by
    have h := c_algebraMap (1 : F₀)
    simp only [map_one] at h
    simp [h.1, h.2.1, h.2.2]
  map_mul' x y := by
    apply cube_injective_withZero
    rw [mul_pow, ← v₁_normK₀, ← v₁_normK₀, ← v₁_normK₀, ← map_mul, normK₀_mul]
  map_add_le_max' x y := by
    rw [c₀_add, c₁_add, c₂_add]
    refine max_le ?_ (max_le ?_ ?_)
    · exact le_trans (v₁.map_add_le_max' _ _) (max_le_max (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (v₁.map_add_le_max' _ _)
        (max_le_max (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact le_trans (v₁.map_add_le_max' _ _)
        (max_le_max (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)))

noncomputable def vK₂ : Valuation K₀ (WithZero (Multiplicative ℤ)) where
  toFun x := v₂ (normK₀ x)
  map_zero' := by simp [normK₀_zero]
  map_one' := by simp [normK₀_one]
  map_mul' x y := by rw [normK₀_mul, map_mul]
  map_add_le_max' x y := by
    rw [v₂_normK₀, v₂_normK₀, v₂_normK₀, c₀_add, c₁_add, c₂_add]
    have hcube : ∀ a b : F₀, v₂ (a + b) ^ 3 ≤ max (v₂ a ^ 3) (v₂ b ^ 3) := fun a b => by
      rcases max_choice (v₂ a) (v₂ b) with h | h
      · exact le_trans (pow_le_pow_left' ((v₂.map_add_le_max' a b).trans h.le) 3) (le_max_left _ _)
      · exact le_trans (pow_le_pow_left' ((v₂.map_add_le_max' a b).trans h.le) 3) (le_max_right _ _)
    refine max_le ?_ (max_le ?_ ?_)
    · exact le_trans (hcube _ _) (max_le_max (le_max_left _ _) (le_max_left _ _))
    · calc v₂ (c₁ x + c₁ y) ^ 3 * WithZero.exp (-2)
          ≤ max (v₂ (c₁ x) ^ 3) (v₂ (c₁ y) ^ 3) * WithZero.exp (-2) :=
            mul_le_mul_of_nonneg_right (hcube _ _) zero_le'
        _ = max (v₂ (c₁ x) ^ 3 * WithZero.exp (-2)) (v₂ (c₁ y) ^ 3 * WithZero.exp (-2)) := by
            rcases le_total (v₂ (c₁ x) ^ 3) (v₂ (c₁ y) ^ 3) with h | h
            · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h zero_le')]
            · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h zero_le')]
        _ ≤ _ := max_le_max (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans (le_max_left _ _) (le_max_right _ _))
    · calc v₂ (c₂ x + c₂ y) ^ 3 * WithZero.exp (-4)
          ≤ max (v₂ (c₂ x) ^ 3) (v₂ (c₂ y) ^ 3) * WithZero.exp (-4) :=
            mul_le_mul_of_nonneg_right (hcube _ _) zero_le'
        _ = max (v₂ (c₂ x) ^ 3 * WithZero.exp (-4)) (v₂ (c₂ y) ^ 3 * WithZero.exp (-4)) := by
            rcases le_total (v₂ (c₂ x) ^ 3) (v₂ (c₂ y) ^ 3) with h | h
            · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h zero_le')]
            · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h zero_le')]
        _ ≤ _ := max_le_max (le_trans (le_max_right _ _) (le_max_right _ _))
            (le_trans (le_max_right _ _) (le_max_right _ _))

lemma vK₁_gal (τ : K₀ ≃ₐ[F₀] K₀) : vK₁.comap τ.toRingHom = vK₁ := by
  ext x
  apply cube_injective_withZero
  change (max (v₁ (c₀ (τ x))) (max (v₁ (c₁ (τ x))) (v₁ (c₂ (τ x))))) ^ 3 =
    (max (v₁ (c₀ x)) (max (v₁ (c₁ x)) (v₁ (c₂ x)))) ^ 3
  rw [← v₁_normK₀, ← v₁_normK₀, normK₀_gal]

lemma vK₂_gal (τ : K₀ ≃ₐ[F₀] K₀) : vK₂.comap τ.toRingHom = vK₂ := by
  ext x
  change v₂ (normK₀ (τ x)) = v₂ (normK₀ x)
  rw [normK₀_gal]

lemma vK₁_surjective : Function.Surjective vK₁ := by
  intro γ
  obtain ⟨a, ha⟩ := v₁_surjective γ
  refine ⟨algebraMap F₀ K₀ a, ?_⟩
  have h := c_algebraMap a
  change max (v₁ (c₀ (algebraMap F₀ K₀ a))) (max (v₁ (c₁ (algebraMap F₀ K₀ a))) (v₁ (c₂ (algebraMap F₀ K₀ a)))) = γ
  rw [h.1, h.2.1, h.2.2, map_zero, max_self, max_eq_left zero_le', ha]

lemma vK₂_surjective : Function.Surjective vK₂ := by
  intro γ
  rcases eq_zero_or_exp γ with rfl | ⟨m, rfl⟩
  · exact ⟨0, by simp⟩
  · have hY0 : Y ≠ 0 := by
      intro h
      have := Y_cubed
      rw [h] at this
      simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at this
      exact pow_ne_zero 2 pi₀_ne_zero ((algebraMap F₀ K₀).injective (by simpa using this.symm))
    set w : K₀ := algebraMap F₀ K₀ pi₀ / Y
    have hvw : vK₂ w = WithZero.exp (-1) := by
      have hw : vK₂ (algebraMap F₀ K₀ pi₀) = WithZero.exp (-3) := by
        change v₂ (normK₀ (algebraMap F₀ K₀ pi₀)) = WithZero.exp (-3)
        rw [v₂_normK₀]
        have h := c_algebraMap pi₀
        rw [h.1, h.2.1, h.2.2, v₂_pi₀, exp_pow_eq, map_zero, zero_pow (by decide : 3 ≠ 0),
          zero_mul, zero_mul, max_self, max_eq_left zero_le']
        rfl
      have hvy : vK₂ Y = WithZero.exp (-2) := by
        change v₂ (normK₀ Y) = WithZero.exp (-2)
        rw [v₂_normK₀]
        rw [c_Y.1, c_Y.2.1, c_Y.2.2, map_zero, map_one, zero_pow (by decide : 3 ≠ 0),
          one_pow, one_mul, zero_mul, max_eq_left zero_le', max_eq_right zero_le']
      rw [map_div₀, hw, hvy, ← WithZero.exp_sub]
      rfl
    refine ⟨w ^ (-m), ?_⟩
    rw [map_zpow₀, hvw, ← WithZero.exp_zsmul]
    simp

-- ============================================================
-- Section 3: Residue trichotomy for v₂ and completion isomorphisms
-- ============================================================

lemma v₂_res_quadchotomy (z : F₀) (hz : v₂ z ≤ 1) :
    v₂ z < 1 ∨ v₂ (z - 1) < 1 ∨ v₂ (z - t₀) < 1 ∨ v₂ (z - (t₀ + 1)) < 1 := by
  obtain ⟨num, den, hden0, hcop, rfl⟩ : ∃ num den : R₀, den ≠ 0 ∧ IsCoprime num den ∧
      z = algebraMap R₀ F₀ num / algebraMap R₀ F₀ den :=
    ⟨z.num, z.denom, z.denom_ne_zero, z.isCoprime_num_denom, (RatFunc.num_div_denom z).symm⟩
  have hden_ne : algebraMap R₀ F₀ den ≠ 0 := by
    intro h; exact hden0 ((IsFractionRing.injective R₀ F₀) (by simpa using h))
  have hden_not_dvd : ¬ (piPoly ∣ den) := by
    intro hdvd
    have hnum_not_dvd : ¬ (piPoly ∣ num) := by
      intro hnd
      rcases hcop with ⟨u, v, huv⟩
      have h1 : piPoly ∣ (1 : R₀) := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hnd u) (dvd_mul_of_dvd_right hdvd v)
      exact irreducible_piPoly.not_isUnit (isUnit_of_dvd_one h1)
    have hv_num : v₂ (algebraMap R₀ F₀ num) = 1 := by
      rw [v₂, p₂.valuation_of_algebraMap, p₂.intValuation_eq_one_iff]
      intro hm; rw [p₂, Ideal.mem_span_singleton] at hm; exact hnum_not_dvd hm
    have hv_den : v₂ (algebraMap R₀ F₀ den) < 1 := by
      rw [v₂, p₂.valuation_of_algebraMap, p₂.intValuation_lt_one_iff_mem]
      rw [p₂, Ideal.mem_span_singleton]; exact hdvd
    have hv_den_pos : 0 < v₂ (algebraMap R₀ F₀ den) := zero_lt_iff.mpr (by simp [hden_ne])
    rw [map_div₀, hv_num, div_le_one₀ hv_den_pos] at hz
    exact not_lt_of_ge hz hv_den
  have hv_den1 : v₂ (algebraMap R₀ F₀ den) = 1 := by
    rw [v₂, p₂.valuation_of_algebraMap, p₂.intValuation_eq_one_iff]
    intro hm; rw [p₂, Ideal.mem_span_singleton] at hm; exact hden_not_dvd hm
  have hpi_monic : piPoly.Monic := by unfold piPoly; monicity!
  have hpi_deg : piPoly.natDegree = 2 := by unfold piPoly; compute_degree!
  -- Every polynomial mod piPoly is in {0, 1, X, X+1}!
  have hmod_cases : ∀ q : R₀, ∃ r : R₀,
      (r = 0 ∨ r = 1 ∨ r = Polynomial.X ∨ r = Polynomial.X + 1) ∧ piPoly ∣ (q - r) := by
    intro q
    let r := q %ₘ piPoly
    have hlt : r.degree < piPoly.degree := Polynomial.degree_modByMonic_lt q hpi_monic
    have hdeg_r : r.natDegree < 2 := by
      by_cases hr : r = 0
      · simp [hr]
      · have := hlt
        rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree piPoly_ne_zero, hpi_deg] at this
        exact WithBot.coe_lt_coe.mp this
    have hr_eq : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
      ext n
      match n with
      | 0 => simp [Polynomial.coeff_X]
      | 1 => simp [Polynomial.coeff_X]
      | k + 2 =>
        have hgt : r.natDegree < k + 2 := lt_of_lt_of_le hdeg_r (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp [Polynomial.coeff_C, Polynomial.coeff_X]
    have hdvd : piPoly ∣ (q - r) := by
      refine ⟨q /ₘ piPoly, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div q piPoly
      exact (eq_sub_of_add_eq' hdiv).symm
    refine ⟨r, ?_, hdvd⟩
    generalize hc0 : r.coeff 0 = c0
    generalize hc1 : r.coeff 1 = c1
    rw [hc0, hc1] at hr_eq
    fin_cases c1 <;> fin_cases c0
    · left; change r = Polynomial.C (0 : ZMod 2) * Polynomial.X + Polynomial.C (0 : ZMod 2) at hr_eq; simpa using hr_eq
    · right; left; change r = Polynomial.C (0 : ZMod 2) * Polynomial.X + Polynomial.C (1 : ZMod 2) at hr_eq; simpa using hr_eq
    · right; right; left; change r = Polynomial.C (1 : ZMod 2) * Polynomial.X + Polynomial.C (0 : ZMod 2) at hr_eq; simpa using hr_eq
    · right; right; right; change r = Polynomial.C (1 : ZMod 2) * Polynomial.X + Polynomial.C (1 : ZMod 2) at hr_eq; simpa using hr_eq
  obtain ⟨r_num, hr_num, hd_num⟩ := hmod_cases num
  obtain ⟨r_den, hr_den, hd_den⟩ := hmod_cases den
  have hr_den_ne : r_den ≠ 0 := by
    intro h0; subst h0; simp only [sub_zero] at hd_den; exact hden_not_dvd hd_den
  -- Find r ∈ {0, 1, X, X+1} with piPoly ∣ (r_num - r * r_den)
  have hex_r : ∃ r : R₀,
      (r = 0 ∨ r = 1 ∨ r = Polynomial.X ∨ r = Polynomial.X + 1) ∧ piPoly ∣ (r_num - r * r_den) := by
    have h2R : (2 : R₀) = 0 := two_eq_zero_R₀
    have hnegR : ∀ a : R₀, -a = a := fun a => neg_eq_iff_add_eq_zero.mpr (by calc a + a = 2 * a := by ring
      _ = 0 := by rw [h2R, zero_mul])
    rcases hr_den with rfl | rfl | rfl | rfl
    · exact absurd rfl hr_den_ne
    · exact ⟨r_num, hr_num, by simp⟩
    · rcases hr_num with rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨Polynomial.X + 1, Or.inr (Or.inr (Or.inr rfl)), ⟨1, by
          unfold piPoly; rw [sub_eq_add_neg, hnegR]; ring⟩⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨Polynomial.X, Or.inr (Or.inr (Or.inl rfl)), ⟨1, by
          unfold piPoly; rw [sub_eq_add_neg, hnegR]; ring⟩⟩
    · rcases hr_num with rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨Polynomial.X, Or.inr (Or.inr (Or.inl rfl)), ⟨1, by
          unfold piPoly; rw [sub_eq_add_neg, hnegR]; ring⟩⟩
      · exact ⟨Polynomial.X + 1, Or.inr (Or.inr (Or.inr rfl)), ⟨1, by
          unfold piPoly; rw [sub_eq_add_neg, hnegR]
          have : Polynomial.X + (Polynomial.X + 1) * (Polynomial.X + 1) - (Polynomial.X ^ 2 + Polynomial.X + 1) =
              (2 : R₀) * Polynomial.X := by ring
          rw [mul_one, ← sub_eq_zero, this, h2R, zero_mul]⟩⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by simp⟩
  obtain ⟨r, hr, hd_r⟩ := hex_r
  have hdvd_tot : piPoly ∣ (num - r * den) := by
    have : num - r * den = (num - r_num) + (r_num - r * r_den) - r * (den - r_den) := by ring
    rw [this]
    exact dvd_sub (dvd_add hd_num hd_r) (dvd_mul_of_dvd_right hd_den r)
  have hv_lt : v₂ (algebraMap R₀ F₀ num / algebraMap R₀ F₀ den - algebraMap R₀ F₀ r) < 1 := by
    have hsub : algebraMap R₀ F₀ num / algebraMap R₀ F₀ den - algebraMap R₀ F₀ r =
        algebraMap R₀ F₀ (num - r * den) / algebraMap R₀ F₀ den := by
      rw [map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hden_ne]
    rw [hsub, map_div₀, hv_den1, div_one, v₂, p₂.valuation_of_algebraMap, p₂.intValuation_lt_one_iff_mem]
    rw [p₂, Ideal.mem_span_singleton]; exact hdvd_tot
  rcases hr with rfl | rfl | rfl | rfl
  · left; simpa using hv_lt
  · right; left; simpa using hv_lt
  · right; right; left; simpa [t₀, tPoly] using hv_lt
  · right; right; right; simpa [t₀, tPoly] using hv_lt

lemma v₂_t₀ : v₂ t₀ = 1 := by
  unfold v₂ t₀
  rw [p₂.valuation_of_algebraMap, p₂.intValuation_eq_one_iff]
  intro hm
  rw [p₂, Ideal.mem_span_singleton] at hm
  rcases hm with ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun h => tPoly_ne_zero (by simpa [h] using hq)
  have hdeg := congr_arg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul piPoly_ne_zero hq0] at hdeg
  have h1 : tPoly.natDegree = 1 := by unfold tPoly; simp
  have h2 : piPoly.natDegree = 2 := by unfold piPoly; compute_degree!
  omega

lemma v₂_t₀_add_one : v₂ (t₀ + 1) = 1 := by
  have heq : t₀ + 1 = algebraMap R₀ F₀ (Polynomial.X + 1) := by unfold t₀ tPoly; simp
  rw [heq, v₂, p₂.valuation_of_algebraMap, p₂.intValuation_eq_one_iff]
  intro hm
  rw [p₂, Ideal.mem_span_singleton] at hm
  rcases hm with ⟨q, hq⟩
  have hne : (Polynomial.X + 1 : R₀) ≠ 0 := by
    intro h; have := congr_arg (Polynomial.eval (0 : ZMod 2)) h; simp at this
  have hq0 : q ≠ 0 := fun h => hne (by simpa [h] using hq)
  have hdeg := congr_arg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul piPoly_ne_zero hq0] at hdeg
  have h1 : (Polynomial.X + 1 : R₀).natDegree = 1 := by compute_degree!
  have h2 : piPoly.natDegree = 2 := by unfold piPoly; compute_degree!
  omega

-- General completion isomorphism: given F, K in Type u with an F-basis {1, y, y^2} of K
-- and discrete valuations vF on F, vK on K whose topologies match the product topology on F^3,
-- K ⊗[F] vF.Completion ≃ₐ[K] vK.Completion!
section CompletionIso

universe u

-- Helper: continuous ring hom from WithVal vF to WithVal vK when vK (algebraMap a) = vF a ^ d (d > 0)
lemma continuous_withVal_map_pow {F K : Type u} [Field F] [Field K] [Algebra F K]
    (vF : OMA.S_mo_466255.DiscreteValuation F) (vK : OMA.S_mo_466255.DiscreteValuation K)
    (hvF : Function.Surjective vF)
    (d : ℕ) (hd : 0 < d) (hpow : ∀ a : F, vK (algebraMap F K a) = vF a ^ d) :
    Continuous (WithVal.map vF vK (algebraMap F K)) := by
  refine continuous_of_continuousAt_zero (WithVal.map vF vK (algebraMap F K)).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
    rw [ne_eq, map_eq_zero]; exact γ.ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℤ, MonoidWithZeroHom.ValueGroup₀.embedding γ.1 = WithZero.exp m := by
    rcases eq_zero_or_exp (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) with h0 | h
    · exact absurd h0 hγ_ne
    · exact h
  let m' : ℤ := min m (m / d - 1)
  obtain ⟨a, ha⟩ := hvF (WithZero.exp m')
  have ha_ne : (Valued.v (R := WithVal vF)).restrict (WithVal.toVal vF a) ≠ 0 := by
    rw [Valuation.restrict_def, ne_eq, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
    change vF a ≠ 0
    rw [ha]; exact WithZero.exp_ne_zero
  refine ⟨Units.mk0 ((Valued.v (R := WithVal vF)).restrict (WithVal.toVal vF a)) ha_ne, trivial, fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, Units.val_mk0] at hx ⊢
  rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀] at hx
  rw [hm]
  change vF x.ofVal < vF a at hx
  change vK (algebraMap F K x.ofVal) < WithZero.exp m
  rw [ha] at hx
  rw [hpow]
  rcases eq_zero_or_exp (vF x.ofVal) with h0 | ⟨k, hk⟩
  · rw [h0, zero_pow hd.ne']; exact WithZero.zero_lt_coe _
  · rw [hk] at hx ⊢
    rw [WithZero.exp_lt_exp] at hx
    rw [exp_pow_eq, WithZero.exp_lt_exp]
    have h1 : k ≤ m / d - 1 := by omega
    have h2 : (d : ℤ) * (m / d - 1) < m := by
      have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
      have hdiv := Int.mul_ediv_add_emod m d
      have hmod := Int.emod_lt_of_pos m hd_pos
      have hmod0 : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hd.ne')
      have hexp : (d : ℤ) * (m / d - 1) = (d : ℤ) * (m / d) - (d : ℤ) := by ring
      linarith
    have h3 : (d : ℤ) * k ≤ (d : ℤ) * (m / d - 1) := mul_le_mul_of_nonneg_left h1 (by omega)
    omega

-- Helper: continuous coordinate additive hom WithVal vK →+ WithVal vF when vF (coord x)^d * exp off ≤ vK x
lemma continuous_withVal_coord {F K : Type u} [Field F] [Field K]
    (vF : OMA.S_mo_466255.DiscreteValuation F) (vK : OMA.S_mo_466255.DiscreteValuation K)
    (hvK : Function.Surjective vK)
    (coord : K →+ F) (d : ℕ) (hd : 0 < d) (off : ℤ)
    (hbound : ∀ x : K, vF (coord x) ^ d * WithZero.exp off ≤ vK x) :
    Continuous (fun x : WithVal vK => WithVal.toVal vF (coord x.ofVal)) := by
  let f : WithVal vK →+ WithVal vF :=
    { toFun := fun x => WithVal.toVal vF (coord x.ofVal)
      map_zero' := by simp
      map_add' := fun x y => by simp [WithVal.ofVal_add, WithVal.toVal_add] }
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
    rw [ne_eq, map_eq_zero]; exact γ.ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℤ, MonoidWithZeroHom.ValueGroup₀.embedding γ.1 = WithZero.exp m := by
    rcases eq_zero_or_exp (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) with h0 | h
    · exact absurd h0 hγ_ne
    · exact h
  obtain ⟨b, hb⟩ := hvK (WithZero.exp ((d : ℤ) * m + off))
  have hb_ne : (Valued.v (R := WithVal vK)).restrict (WithVal.toVal vK b) ≠ 0 := by
    rw [Valuation.restrict_def, ne_eq, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
    change vK b ≠ 0
    rw [hb]; exact WithZero.exp_ne_zero
  refine ⟨Units.mk0 ((Valued.v (R := WithVal vK)).restrict (WithVal.toVal vK b)) hb_ne, trivial, fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, Units.val_mk0] at hx ⊢
  rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀] at hx
  rw [hm]
  change vK x.ofVal < vK b at hx
  change vF (coord x.ofVal) < WithZero.exp m
  rw [hb] at hx
  rcases eq_zero_or_exp (vF (coord x.ofVal)) with h0 | ⟨k, hk⟩
  · rw [h0]; exact WithZero.zero_lt_coe _
  · rw [hk, WithZero.exp_lt_exp]
    have hb' := lt_of_le_of_lt (hbound x.ofVal) hx
    rw [hk, exp_pow_eq, ← WithZero.exp_add, WithZero.exp_lt_exp] at hb'
    nlinarith

-- Main completion isomorphism: K ⊗[F] vF.Completion ≃+* vK.Completion (compatible with embK on K!)
noncomputable def tensorCompletionEquiv {F K : Type u} [Field F] [Field K] [Algebra F K]
    (vF : OMA.S_mo_466255.DiscreteValuation F) (vK : OMA.S_mo_466255.DiscreteValuation K)
    (hvF : Function.Surjective vF) (hvK : Function.Surjective vK)
    (b0 b1 b2 : K) (f0 f1 f2 : K →+ F)
    (hdecomp : ∀ x : K, x = algebraMap F K (f0 x) * b0 + algebraMap F K (f1 x) * b1 + algebraMap F K (f2 x) * b2)
    (hf0 : ∀ a : F, f0 (algebraMap F K a * b0) = a ∧ f1 (algebraMap F K a * b0) = 0 ∧ f2 (algebraMap F K a * b0) = 0)
    (hf1 : ∀ a : F, f0 (algebraMap F K a * b1) = 0 ∧ f1 (algebraMap F K a * b1) = a ∧ f2 (algebraMap F K a * b1) = 0)
    (hf2 : ∀ a : F, f0 (algebraMap F K a * b2) = 0 ∧ f1 (algebraMap F K a * b2) = 0 ∧ f2 (algebraMap F K a * b2) = a)
    (d : ℕ) (hd : 0 < d) (hpow : ∀ a : F, vK (algebraMap F K a) = vF a ^ d)
    (o0 o1 o2 : ℤ)
    (hb0 : ∀ x : K, vF (f0 x) ^ d * WithZero.exp o0 ≤ vK x)
    (hb1 : ∀ x : K, vF (f1 x) ^ d * WithZero.exp o1 ≤ vK x)
    (hb2 : ∀ x : K, vF (f2 x) ^ d * WithZero.exp o2 ≤ vK x) :
    let _ : Algebra F vF.Completion :=
      ((UniformSpace.Completion.coeRingHom : WithVal vF →+* vF.Completion).comp
        (WithVal.equiv vF).symm.toRingHom).toAlgebra
    ∃ e : (K ⊗[F] vF.Completion) ≃+* vK.Completion,
      ∀ k : K, e (k ⊗ₜ[F] 1) =
        (UniformSpace.Completion.coeRingHom : WithVal vK →+* vK.Completion) ((WithVal.equiv vK).symm k) := by
  let embF : F →+* vF.Completion :=
    (UniformSpace.Completion.coeRingHom : WithVal vF →+* vF.Completion).comp
      (WithVal.equiv vF).symm.toRingHom
  let embK : K →+* vK.Completion :=
    (UniformSpace.Completion.coeRingHom : WithVal vK →+* vK.Completion).comp
      (WithVal.equiv vK).symm.toRingHom
  letI : Algebra F vF.Completion := embF.toAlgebra
  have hcont_j : Continuous (WithVal.map vF vK (algebraMap F K)) :=
    continuous_withVal_map_pow vF vK hvF d hd hpow
  let j : vF.Completion →+* vK.Completion :=
    UniformSpace.Completion.mapRingHom (WithVal.map vF vK (algebraMap F K)) hcont_j
  have hj_comp : j.comp embF = embK.comp (algebraMap F K) := by
    ext a
    change UniformSpace.Completion.mapRingHom (WithVal.map vF vK (algebraMap F K)) hcont_j
        ((WithVal.toVal vF a : WithVal vF) : vF.Completion) =
      ((WithVal.toVal vK (algebraMap F K a) : WithVal vK) : vK.Completion)
    rw [UniformSpace.Completion.mapRingHom_coe]
    rfl
  letI : Algebra F vK.Completion := (embK.comp (algebraMap F K)).toAlgebra
  let embKAlg : K →ₐ[F] vK.Completion := { embK with commutes' := fun _ => rfl }
  let jAlg : vF.Completion →ₐ[F] vK.Completion :=
    { j with commutes' := fun a => RingHom.congr_fun hj_comp a }
  let Φ : K ⊗[F] vF.Completion →ₐ[F] vK.Completion :=
    Algebra.TensorProduct.lift embKAlg jAlg (fun _ _ => mul_comm _ _)
  have hΦ_tmul : ∀ (k : K) (a : vF.Completion), Φ (k ⊗ₜ[F] a) = embK k * j a :=
    fun k a => Algebra.TensorProduct.lift_tmul embKAlg jAlg _ k a
  -- Build continuous coordinate projections ĉ0, ĉ1, ĉ2 : vK.Completion → vF.Completion
  let mkProj (f : K →+ F) (o : ℤ) (hb : ∀ x : K, vF (f x) ^ d * WithZero.exp o ≤ vK x) :
      vK.Completion →+ vF.Completion :=
    let g : WithVal vK →+ WithVal vF :=
      { toFun := fun x => WithVal.toVal vF (f x.ofVal)
        map_zero' := by simp
        map_add' := fun x y => by simp [WithVal.ofVal_add, WithVal.toVal_add] }
    have hg : UniformContinuous g :=
      uniformContinuous_addMonoidHom_of_continuous (continuous_withVal_coord vF vK hvK f d hd o hb)
    { toFun := UniformSpace.Completion.map g
      map_zero' := by
        rw [← UniformSpace.Completion.coe_zero, UniformSpace.Completion.map_coe hg, map_zero,
          UniformSpace.Completion.coe_zero]
      map_add' := fun x y =>
        UniformSpace.Completion.induction_on₂ x y
          (isClosed_eq (by fun_prop) (by fun_prop))
          (fun a b => by
            rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.map_coe hg,
              UniformSpace.Completion.map_coe hg, UniformSpace.Completion.map_coe hg,
              map_add, UniformSpace.Completion.coe_add]) }
  let c0' := mkProj f0 o0 hb0
  let c1' := mkProj f1 o1 hb1
  let c2' := mkProj f2 o2 hb2
  have hc0_cont : Continuous c0' := UniformSpace.Completion.continuous_map
  have hc1_cont : Continuous c1' := UniformSpace.Completion.continuous_map
  have hc2_cont : Continuous c2' := UniformSpace.Completion.continuous_map
  have hj_cont : Continuous j := UniformSpace.Completion.continuous_map
  have hc0_coe : ∀ x : K, c0' (embK x) = embF (f0 x) := fun x => by
    change UniformSpace.Completion.map _ (WithVal.toVal vK x : vK.Completion) = _
    rw [UniformSpace.Completion.map_coe
      (uniformContinuous_addMonoidHom_of_continuous (continuous_withVal_coord vF vK hvK f0 d hd o0 hb0))]
    rfl
  have hc1_coe : ∀ x : K, c1' (embK x) = embF (f1 x) := fun x => by
    change UniformSpace.Completion.map _ (WithVal.toVal vK x : vK.Completion) = _
    rw [UniformSpace.Completion.map_coe
      (uniformContinuous_addMonoidHom_of_continuous (continuous_withVal_coord vF vK hvK f1 d hd o1 hb1))]
    rfl
  have hc2_coe : ∀ x : K, c2' (embK x) = embF (f2 x) := fun x => by
    change UniformSpace.Completion.map _ (WithVal.toVal vK x : vK.Completion) = _
    rw [UniformSpace.Completion.map_coe
      (uniformContinuous_addMonoidHom_of_continuous (continuous_withVal_coord vF vK hvK f2 d hd o2 hb2))]
    rfl
  let Ψ : vK.Completion → K ⊗[F] vF.Completion := fun z =>
    b0 ⊗ₜ[F] c0' z + b1 ⊗ₜ[F] c1' z + b2 ⊗ₜ[F] c2' z
  have hΦΨ : ∀ z : vK.Completion, Φ (Ψ z) = z := by
    intro z
    have hcontL : Continuous (fun z : vK.Completion =>
        embK b0 * j (c0' z) + embK b1 * j (c1' z) + embK b2 * j (c2' z)) := by
      fun_prop
    have hEq : ∀ z : vK.Completion,
        embK b0 * j (c0' z) + embK b1 * j (c1' z) + embK b2 * j (c2' z) = z := by
      intro z
      refine UniformSpace.Completion.induction_on z (isClosed_eq hcontL continuous_id) (fun w => ?_)
      change embK b0 * j (c0' (embK w.ofVal)) + embK b1 * j (c1' (embK w.ofVal)) +
          embK b2 * j (c2' (embK w.ofVal)) = embK w.ofVal
      rw [hc0_coe, hc1_coe, hc2_coe]
      have hj0 := RingHom.congr_fun hj_comp (f0 w.ofVal)
      have hj1 := RingHom.congr_fun hj_comp (f1 w.ofVal)
      have hj2 := RingHom.congr_fun hj_comp (f2 w.ofVal)
      simp only [RingHom.comp_apply] at hj0 hj1 hj2
      rw [hj0, hj1, hj2]
      conv_rhs => rw [hdecomp w.ofVal]
      simp only [map_add, map_mul]
      ring
    change Φ (b0 ⊗ₜ[F] c0' z + b1 ⊗ₜ[F] c1' z + b2 ⊗ₜ[F] c2' z) = z
    rw [map_add, map_add, hΦ_tmul, hΦ_tmul, hΦ_tmul]
    exact hEq z
  have hΨΦ : ∀ w : K ⊗[F] vF.Completion, Ψ (Φ w) = w := by
    have h_basis : ∀ (a : vF.Completion),
        Ψ (Φ (b0 ⊗ₜ[F] a)) = b0 ⊗ₜ[F] a ∧
        Ψ (Φ (b1 ⊗ₜ[F] a)) = b1 ⊗ₜ[F] a ∧
        Ψ (Φ (b2 ⊗ₜ[F] a)) = b2 ⊗ₜ[F] a := by
      intro a
      have check_c : ∀ (bk : K) (c : vK.Completion →+ vF.Completion) (hc : Continuous c)
          (f : K →+ F) (hcoe : ∀ x : K, c (embK x) = embF (f x)),
          (∀ x : F, f (algebraMap F K x * bk) = x) → c (embK bk * j a) = a := by
        intro bk c hc f hcoe h_id
        refine UniformSpace.Completion.induction_on a
          (isClosed_eq (hc.comp (continuous_const.mul hj_cont)) continuous_id) (fun u => ?_)
        have hj' := RingHom.congr_fun hj_comp u.ofVal
        simp only [RingHom.comp_apply] at hj'
        change c (embK bk * j (embF u.ofVal)) = embF u.ofVal
        rw [hj', mul_comm, ← map_mul, hcoe, h_id]
      have check_z : ∀ (bk : K) (c : vK.Completion →+ vF.Completion) (hc : Continuous c)
          (f : K →+ F) (hcoe : ∀ x : K, c (embK x) = embF (f x)),
          (∀ x : F, f (algebraMap F K x * bk) = 0) → c (embK bk * j a) = 0 := by
        intro bk c hc f hcoe h_zero
        refine UniformSpace.Completion.induction_on a
          (isClosed_eq (hc.comp (continuous_const.mul hj_cont)) continuous_const) (fun u => ?_)
        have hj' := RingHom.congr_fun hj_comp u.ofVal
        simp only [RingHom.comp_apply] at hj'
        change c (embK bk * j (embF u.ofVal)) = 0
        rw [hj', mul_comm, ← map_mul, hcoe, h_zero, map_zero]
      refine ⟨?_, ?_, ?_⟩
      · change b0 ⊗ₜ[F] c0' (Φ (b0 ⊗ₜ[F] a)) + b1 ⊗ₜ[F] c1' (Φ (b0 ⊗ₜ[F] a)) +
            b2 ⊗ₜ[F] c2' (Φ (b0 ⊗ₜ[F] a)) = b0 ⊗ₜ[F] a
        rw [hΦ_tmul, check_c b0 c0' hc0_cont f0 hc0_coe (fun x => (hf0 x).1),
            check_z b0 c1' hc1_cont f1 hc1_coe (fun x => (hf0 x).2.1),
            check_z b0 c2' hc2_cont f2 hc2_coe (fun x => (hf0 x).2.2)]
        simp
      · change b0 ⊗ₜ[F] c0' (Φ (b1 ⊗ₜ[F] a)) + b1 ⊗ₜ[F] c1' (Φ (b1 ⊗ₜ[F] a)) +
            b2 ⊗ₜ[F] c2' (Φ (b1 ⊗ₜ[F] a)) = b1 ⊗ₜ[F] a
        rw [hΦ_tmul, check_z b1 c0' hc0_cont f0 hc0_coe (fun x => (hf1 x).1),
            check_c b1 c1' hc1_cont f1 hc1_coe (fun x => (hf1 x).2.1),
            check_z b1 c2' hc2_cont f2 hc2_coe (fun x => (hf1 x).2.2)]
        simp
      · change b0 ⊗ₜ[F] c0' (Φ (b2 ⊗ₜ[F] a)) + b1 ⊗ₜ[F] c1' (Φ (b2 ⊗ₜ[F] a)) +
            b2 ⊗ₜ[F] c2' (Φ (b2 ⊗ₜ[F] a)) = b2 ⊗ₜ[F] a
        rw [hΦ_tmul, check_z b2 c0' hc0_cont f0 hc0_coe (fun x => (hf2 x).1),
            check_z b2 c1' hc1_cont f1 hc1_coe (fun x => (hf2 x).2.1),
            check_c b2 c2' hc2_cont f2 hc2_coe (fun x => (hf2 x).2.2)]
        simp
    have hΨ_add : ∀ x y : vK.Completion, Ψ (x + y) = Ψ x + Ψ y := by
      intro x y
      simp only [Ψ, map_add, TensorProduct.tmul_add]
      abel
    have hΨ_zero : Ψ 0 = 0 := by simp [Ψ]
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, hΨ_zero]
    | tmul k a =>
      have hk := hdecomp k
      have ht : k ⊗ₜ[F] a = b0 ⊗ₜ[F] (embF (f0 k) * a) + b1 ⊗ₜ[F] (embF (f1 k) * a) +
          b2 ⊗ₜ[F] (embF (f2 k) * a) := by
        conv_lhs => rw [hk]
        simp only [TensorProduct.add_tmul, ← Algebra.smul_def, TensorProduct.smul_tmul]
        rfl
      rw [ht, map_add, map_add, hΨ_add, hΨ_add,
        (h_basis (embF (f0 k) * a)).1, (h_basis (embF (f1 k) * a)).2.1, (h_basis (embF (f2 k) * a)).2.2]
    | add x y hx hy => rw [map_add, hΨ_add, hx, hy]
  refine ⟨RingEquiv.ofBijective Φ.toRingHom ⟨Function.LeftInverse.injective hΨΦ, Function.RightInverse.surjective hΦΨ⟩,
    fun k => ?_⟩
  simp [Φ, embKAlg, jAlg, embK]

end CompletionIso

-- ============================================================
-- Section 4: Local Galois field obstruction (universe-polymorphic!)
-- ============================================================

section LocalObstruction

universe u

-- Helper: strict ultrametric triangle inequality in a nonarchimedean normed group
lemma norm_add_eq_left_of_lt {M : Type*} [NormedAddCommGroup M]
    (hna : IsNonarchimedean (fun x : M => ‖x‖)) {a b : M} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((hna a b).trans (max_le le_rfl h.le)) ?_
  have h1 : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
    have : a = (a + b) + (-b) := by abel
    conv_lhs => rw [this]
    exact hna _ _
  rw [norm_neg] at h1
  rcases le_max_iff.mp h1 with hle | hle
  · exact hle
  · linarith

-- Helper: finset sum bound in a nonarchimedean normed group
lemma norm_finset_sum_le_exists {ι M : Type*} [NormedAddCommGroup M]
    (hna : IsNonarchimedean (fun x : M => ‖x‖)) (f : ι → M) (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ‖∑ j ∈ s, f j‖ ≤ ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hs' : s.Nonempty
    · obtain ⟨i, hi, hle⟩ := ih hs'
      have hmax := (hna (f a) (∑ j ∈ s, f j)).trans (max_le_max_left _ hle)
      rcases le_total ‖f a‖ ‖f i‖ with h | h
      · exact ⟨i, Finset.mem_insert_of_mem hi, hmax.trans (max_eq_right h).le⟩
      · exact ⟨a, Finset.mem_insert_self _ _, hmax.trans (max_eq_left h).le⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs', Finset.sum_empty, add_zero]
      exact ⟨a, Finset.mem_insert_self _ _, le_rfl⟩

-- Helper 1: Existence of uniformizer π and ramification index e ∣ 9 for degree-9 extension M/E
lemma local_exists_uniformizer
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [Field M] [Algebra E M] [FiniteDimensional E M]
    (hdeg : Module.finrank E M = 9)
    (hval : ∀ x : E, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k)
    (hunif : ∃ u : E, ‖u‖ = (2 : ℝ) ^ (-1 : ℤ)) :
    let _ : NormedField M := spectralNorm.normedField E M
    ∃ (e : ℕ) (π : M), 0 < e ∧ e ∣ 9 ∧ π ≠ 0 ∧
      ‖π‖ = (2 : ℝ) ^ (-(1 : ℝ) / e) ∧
      ‖π‖ ^ 9 = (2 : ℝ) ^ (-((9 / e : ℕ) : ℤ)) ∧
      (∀ x : M, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ m) := by
  classical
  letI : NormedField M := spectralNorm.normedField E M
  have h_ext : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖ := spectralNorm_extends
  have hpow9 : ∀ x : M, x ≠ 0 → ∃ k : ℤ, ‖x‖ ^ 9 = (2 : ℝ) ^ k := by
    intro x hx
    have hsp : ‖x‖ = ‖(minpoly E x).coeff 0‖ ^ (1 / ((minpoly E x).natDegree : ℝ)) :=
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := E) (L := M) x
    have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
    have hd_pos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
    have hd_dvd : (minpoly E x).natDegree ∣ 9 := by
      let Ex : IntermediateField E M := IntermediateField.adjoin E {x}
      have h1 : Module.finrank E Ex = (minpoly E x).natDegree := IntermediateField.adjoin.finrank hint
      have h2 := Module.finrank_mul_finrank E Ex M
      rw [hdeg, h1] at h2
      exact ⟨Module.finrank Ex M, h2.symm⟩
    obtain ⟨c, hc⟩ := hd_dvd
    have ha0 : (minpoly E x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hx
    obtain ⟨m, hm⟩ := hval _ ha0
    refine ⟨m * c, ?_⟩
    have hpowd : ‖x‖ ^ (minpoly E x).natDegree = (2 : ℝ) ^ m := by
      rw [hsp, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (by positivity),
        Real.rpow_one, hm]
    calc ‖x‖ ^ 9 = ‖x‖ ^ ((minpoly E x).natDegree * c) := by rw [hc]
      _ = (‖x‖ ^ (minpoly E x).natDegree) ^ c := pow_mul _ _ _
      _ = ((2 : ℝ) ^ m) ^ c := by rw [hpowd]
      _ = (2 : ℝ) ^ (m * (c : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
  have hex_pos_k : ∃ k : ℕ, 0 < k ∧ ∃ x : M, x ≠ 0 ∧ ‖x‖ ^ 9 = (2 : ℝ) ^ (-(k : ℤ)) := by
    obtain ⟨u, hu⟩ := hunif
    refine ⟨9, by decide, algebraMap E M u, ?_, ?_⟩
    · intro h
      have : ‖algebraMap E M u‖ = 0 := by rw [h, norm_zero]
      rw [h_ext, hu] at this; norm_num at this
    · rw [h_ext, hu, ← zpow_natCast, ← zpow_mul]; norm_num
  let k₀ := Nat.find hex_pos_k
  have hk₀_spec : 0 < k₀ ∧ ∃ x : M, x ≠ 0 ∧ ‖x‖ ^ 9 = (2 : ℝ) ^ (-(k₀ : ℤ)) := Nat.find_spec hex_pos_k
  have hk₀_pos : 0 < k₀ := hk₀_spec.1
  obtain ⟨π, hπ0, hπ_pow⟩ := hk₀_spec.2
  have hk₀_min : ∀ k : ℕ, 0 < k → (∃ x : M, x ≠ 0 ∧ ‖x‖ ^ 9 = (2 : ℝ) ^ (-(k : ℤ))) → k₀ ≤ k :=
    fun k hk hx => Nat.find_min' hex_pos_k ⟨hk, hx⟩
  have hk₀_dvd_all : ∀ x : M, x ≠ 0 → ∀ k : ℤ, ‖x‖ ^ 9 = (2 : ℝ) ^ k → (k₀ : ℤ) ∣ k := by
    intro x hx k hk
    by_contra hndvd
    let r : ℤ := k % (k₀ : ℤ)
    have hr_pos : 0 < r := by
      have hge := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hk₀_pos.ne')
      have hne : r ≠ 0 := fun h => hndvd (Int.dvd_of_emod_eq_zero h)
      omega
    have hr_lt : r < k₀ := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hk₀_pos)
    let q' : ℤ := k / (k₀ : ℤ)
    let y : M := x⁻¹ * π ^ (-q')
    have hy0 : y ≠ 0 := mul_ne_zero (inv_ne_zero hx) (zpow_ne_zero _ hπ0)
    have hy_pow : ‖y‖ ^ 9 = (2 : ℝ) ^ (-r) := by
      have hπq : (‖π‖ ^ (-q')) ^ (9 : ℕ) = ((2 : ℝ) ^ (-(k₀ : ℤ))) ^ (-q') := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm (-q'), zpow_mul, zpow_natCast, hπ_pow]
      rw [norm_mul, norm_inv, norm_zpow, mul_pow, inv_pow, hk, hπq, ← zpow_neg, ← zpow_mul,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      have hdiv := Int.mul_ediv_add_emod k (k₀ : ℤ)
      linarith
    have hle := hk₀_min r.toNat (by omega) ⟨y, hy0, by rwa [Int.toNat_of_nonneg hr_pos.le]⟩
    omega
  have hk₀_dvd_9 : k₀ ∣ 9 := by
    obtain ⟨u, hu⟩ := hunif
    have hu0 : algebraMap E M u ≠ 0 := by
      intro h; have : ‖algebraMap E M u‖ = 0 := by rw [h, norm_zero]
      rw [h_ext, hu] at this; norm_num at this
    have hpowu : ‖algebraMap E M u‖ ^ 9 = (2 : ℝ) ^ (-9 : ℤ) := by
      rw [h_ext, hu, ← zpow_natCast, ← zpow_mul]; norm_num
    have hdvd := hk₀_dvd_all _ hu0 (-9) hpowu
    exact Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
  let e : ℕ := 9 / k₀
  have he_mul : e * k₀ = 9 := Nat.div_mul_cancel hk₀_dvd_9
  have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd (by decide) hk₀_dvd_9) hk₀_pos
  have he_dvd9 : e ∣ 9 := ⟨k₀, he_mul.symm⟩
  have h9dive : 9 / e = k₀ := Nat.div_eq_of_eq_mul_left he_pos (by rw [mul_comm]; exact he_mul.symm)
  have hπ_norm : ‖π‖ = (2 : ℝ) ^ (-(1 : ℝ) / e) := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / e) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow_eq : ‖π‖ ^ (9 : ℕ) = ((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ (9 : ℕ) := by
      rw [hπ_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
      congr 1
      have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      have hem : (e : ℝ) * (k₀ : ℝ) = 9 := by exact_mod_cast he_mul
      push_cast
      field_simp [he0]
      linarith
    exact (pow_left_inj₀ (norm_nonneg π) hpos2.le (by decide : 9 ≠ 0)).mp hpow_eq
  have hall_norm : ∀ x : M, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ m := by
    intro x hx
    obtain ⟨k, hk⟩ := hpow9 x hx
    obtain ⟨m, hm⟩ := hk₀_dvd_all x hx k hk
    refine ⟨-m, ?_⟩
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ (-m) :=
      zpow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    have hpow_eq : ‖x‖ ^ (9 : ℕ) = (((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ (-m)) ^ (9 : ℕ) := by
      rw [hk, ← zpow_natCast, ← zpow_mul, mul_comm (-m), zpow_mul, zpow_natCast, ← hπ_norm, hπ_pow,
        ← zpow_mul]
      congr 1
      rw [hm]; ring
    exact (pow_left_inj₀ (norm_nonneg x) hpos.le (by decide : 9 ≠ 0)).mp hpow_eq
  exact ⟨e, π, he_pos, he_dvd9, hπ0, hπ_norm, h9dive.symm ▸ hπ_pow, hall_norm⟩

-- Helper: residue of x ∈ 𝒪 is zero iff ‖x‖ < 1
lemma residue_valuationSubring_eq_zero_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x : (NormedField.valuation (K := K)).valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ ‖(x : K)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hle : ‖(x : K)‖ ≤ 1 := by
    have := x.2
    change ‖(x : K)‖₊ ≤ 1 at this
    exact_mod_cast this
  constructor
  · intro hnu
    refine lt_of_le_of_ne hle ?_
    intro h1
    apply hnu
    have hx0 : (x : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; norm_num)
    have hinv : (x : K)⁻¹ ∈ (NormedField.valuation (K := K)).valuationSubring := by
      change ‖(x : K)⁻¹‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, norm_inv, h1, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · intro hlt hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have h1 : (x : K) * (y : K) = 1 := congr_arg Subtype.val hy
    have hy_le : ‖(y : K)‖ ≤ 1 := by
      have := y.2; change ‖(y : K)‖₊ ≤ 1 at this; exact_mod_cast this
    have : ‖(1 : K)‖ < 1 := by
      rw [← h1, norm_mul]
      calc ‖(x : K)‖ * ‖(y : K)‖ ≤ ‖(x : K)‖ * 1 := mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)
        _ = ‖(x : K)‖ := mul_one _
        _ < 1 := hlt
    simp at this

-- Helper 2a: Lifting residue linear independence to norm equality
lemma local_lift_norm
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NormedField M] [IsUltrametricDist M] [Algebra E M]
    (h_ext : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖)
    [(NormedField.valuation (K := E)).HasExtension (NormedField.valuation (K := M))]
    {n : ℕ} (x : Fin n → (NormedField.valuation (K := M)).valuationSubring)
    (hli : LinearIndependent
      (IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring)
      (fun i => IsLocalRing.residue _ (x i)))
    (c : Fin n → E) (hc_ne : ∃ i, c i ≠ 0) :
    ∃ i₀ : Fin n, ‖∑ i, algebraMap E M (c i) * (x i : M)‖ = ‖c i₀‖ ∧ ∀ i, ‖c i‖ ≤ ‖c i₀‖ := by
  classical
  have hna : IsNonarchimedean (fun z : M => ‖z‖) := IsUltrametricDist.norm_add_le_max
  let 𝒪E := (NormedField.valuation (K := E)).valuationSubring
  let 𝒪M := (NormedField.valuation (K := M)).valuationSubring
  have hmem_𝒪M : ∀ z : M, z ∈ 𝒪M ↔ ‖z‖ ≤ 1 := fun z => by
    change ‖z‖₊ ≤ 1 ↔ ‖z‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  have hmem_𝒪E : ∀ z : E, z ∈ 𝒪E ↔ ‖z‖ ≤ 1 := fun z => by
    change ‖z‖₊ ≤ 1 ↔ ‖z‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  obtain ⟨i_ne, hi_ne⟩ := hc_ne
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i_ne, Finset.mem_univ _⟩
  have hci0 : c i₀ ≠ 0 := by
    intro h0
    have hle := hi₀_max i_ne (Finset.mem_univ _)
    rw [h0, norm_zero] at hle
    exact hi_ne (norm_le_zero_iff.mp hle)
  refine ⟨i₀, ?_, fun i => hi₀_max i (Finset.mem_univ _)⟩
  let d : Fin n → 𝒪E := fun i => ⟨c i / c i₀, (hmem_𝒪E _).mpr (by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hci0)]; exact hi₀_max i (Finset.mem_univ _))⟩
  have hsum_eq : ∑ i, algebraMap E M (c i) * (x i : M) =
      algebraMap E M (c i₀) * (∑ i, algebraMap E M (d i : E) * (x i : M)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul]
    dsimp only [d]
    rw [mul_div_cancel₀ _ hci0]
  rw [hsum_eq, norm_mul, h_ext]
  suffices h1 : ‖∑ i, algebraMap E M (d i : E) * (x i : M)‖ = 1 by rw [h1, mul_one]
  have hle1 : ‖∑ i, algebraMap E M (d i : E) * (x i : M)‖ ≤ 1 := by
    obtain ⟨j, _, hj⟩ := norm_finset_sum_le_exists hna (fun i => algebraMap E M (d i : E) * (x i : M))
      Finset.univ ⟨i₀, Finset.mem_univ _⟩
    refine hj.trans ?_
    rw [norm_mul, h_ext]
    exact mul_le_one₀ ((hmem_𝒪E _).mp (d j).2) (norm_nonneg _) ((hmem_𝒪M _).mp (x j).2)
  refine le_antisymm hle1 (le_of_not_gt fun hlt => ?_)
  let S_elem : 𝒪M := ∑ i, algebraMap 𝒪E 𝒪M (d i) * x i
  have hS_coe : (S_elem : M) = ∑ i, algebraMap E M (d i : E) * (x i : M) := by
    simp only [S_elem, AddSubmonoidClass.coe_finsetSum]
    rfl
  have hS_zero : IsLocalRing.residue 𝒪M S_elem = 0 :=
    (residue_valuationSubring_eq_zero_iff S_elem).mpr (hS_coe ▸ hlt)
  have hlin : ∑ i, (IsLocalRing.residue 𝒪E (d i)) • (IsLocalRing.residue 𝒪M (x i)) = 0 := by
    have : ∑ i, (IsLocalRing.residue 𝒪E (d i)) • (IsLocalRing.residue 𝒪M (x i)) =
        IsLocalRing.residue 𝒪M S_elem := by
      simp only [S_elem, map_sum, map_mul, Algebra.smul_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
        (NormedField.valuation (K := E)) (NormedField.valuation (K := M))]
    rw [this, hS_zero]
  have hdi0_zero := Fintype.linearIndependent_iff.mp hli (fun i => IsLocalRing.residue 𝒪E (d i)) hlin i₀
  have hdi0_one : d i₀ = 1 := Subtype.ext (div_self hci0)
  rw [hdi0_one, map_one] at hdi0_zero
  exact one_ne_zero hdi0_zero

-- Helper 2b: Abstract vector space bound from bound on linearly independent families
lemma finrank_le_of_li_mul_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    {e : ℕ} (he_pos : 0 < e)
    (hmul_le_9 : ∀ {m : ℕ} (v : Fin m → L), LinearIndependent K v → m * e ≤ 9) :
    FiniteDimensional K L ∧ e * Module.finrank K L ≤ 9 := by
  classical
  have hfin : FiniteDimensional K L := by
    by_contra hinf
    have hcard_inf : ∀ n : ℕ, ∃ v : Fin n → L, LinearIndependent K v := by
      intro n
      induction n with
      | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        have htop : Submodule.span K (Set.range v) ≠ ⊤ := by
          intro h
          have : Module.Finite K L :=
            Module.Finite.of_fg_top (h ▸ Submodule.fg_span (Set.finite_range v))
          exact hinf this
        obtain ⟨w, hw⟩ : ∃ w : L, w ∉ Submodule.span K (Set.range v) := by
          by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun z _ => hall z)
        exact ⟨Fin.cons w v, LinearIndependent.finCons' w v hv fun c y hy hcy => by
          by_contra hc0
          have hw_eq : w = (-c⁻¹) • y := by
            have : c • w = -y := eq_neg_of_add_eq_zero_left hcy
            rw [← inv_smul_smul₀ hc0 w, this, smul_neg, neg_smul]
          exact hw (hw_eq ▸ Submodule.smul_mem _ _ hy)⟩
    obtain ⟨v, hv⟩ := hcard_inf 10
    have h10 := hmul_le_9 v hv
    have : 10 ≤ 10 * e := Nat.le_mul_of_pos_right 10 he_pos
    omega
  refine ⟨hfin, ?_⟩
  let b := Module.finBasis K L
  have h := hmul_le_9 b b.linearIndependent
  simpa [mul_comm] using h

-- Helper 2: Residue field cardinality, finite-dimensionality, and e * f ≤ 9 (opaque NormedField M)
lemma local_residue_finrank_le
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NormedField M] [IsUltrametricDist M] [Algebra E M] [FiniteDimensional E M]
    (hdeg : Module.finrank E M = 9)
    (hval : ∀ x : E, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k)
    (h_ext : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖)
    [(NormedField.valuation (K := E)).HasExtension (NormedField.valuation (K := M))]
    (e : ℕ) (π : M) (he_pos : 0 < e) (he_dvd9 : e ∣ 9) (hπ0 : π ≠ 0)
    (hπ_pow : ‖π‖ ^ 9 = (2 : ℝ) ^ (-((9 / e : ℕ) : ℤ)))
    (q : ℕ)
    (hresE : ∃ S : Finset E, S.card = q ∧
      (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ‖s - t‖ = 1) ∧
      (∀ x : E, ‖x‖ ≤ 1 → ∃ s ∈ S, ‖x - s‖ < 1)) :
    let kE := IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring
    let kM := IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring
    Nat.card kE = q ∧ FiniteDimensional kE kM ∧ e * Module.finrank kE kM ≤ 9 := by
  classical
  have hna : IsNonarchimedean (fun x : M => ‖x‖) := IsUltrametricDist.norm_add_le_max
  let 𝒪E := (NormedField.valuation (K := E)).valuationSubring
  let 𝒪M := (NormedField.valuation (K := M)).valuationSubring
  let kE := IsLocalRing.ResidueField 𝒪E
  let kM := IsLocalRing.ResidueField 𝒪M
  have hmem_𝒪E : ∀ x : E, x ∈ 𝒪E ↔ ‖x‖ ≤ 1 := fun x => by
    change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  have hcard_kE : Nat.card kE = q := by
    obtain ⟨S, hScard, hSle, hSdist, hScov⟩ := hresE
    let fS : S → kE := fun s => IsLocalRing.residue 𝒪E ⟨s.1, (hmem_𝒪E s.1).mpr (hSle s.1 s.2)⟩
    have hfS_bij : Function.Bijective fS := by
      refine ⟨fun s1 s2 h => ?_, fun y => ?_⟩
      · by_contra hne
        have hsub : IsLocalRing.residue 𝒪E (⟨s1.1, (hmem_𝒪E _).mpr (hSle _ s1.2)⟩ -
            ⟨s2.1, (hmem_𝒪E _).mpr (hSle _ s2.2)⟩) = 0 := by
          rw [map_sub, sub_eq_zero]; exact h
        have hlt := (residue_valuationSubring_eq_zero_iff _).mp hsub
        have h1 := hSdist s1.1 s1.2 s2.1 s2.2 (fun he => hne (Subtype.ext he))
        change ‖s1.1 - s2.1‖ < 1 at hlt
        linarith
      · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        obtain ⟨s, hs, hlt⟩ := hScov x.1 ((hmem_𝒪E _).mp x.2)
        refine ⟨⟨s, hs⟩, ?_⟩
        symm
        rw [← sub_eq_zero, ← map_sub, residue_valuationSubring_eq_zero_iff]
        exact hlt
    rw [← Nat.card_congr (Equiv.ofBijective fS hfS_bij), Nat.card_eq_fintype_card, Fintype.card_coe, hScard]
  have hlift_norm := @local_lift_norm E M _ _ _ _ _ h_ext _
  let k₀ : ℕ := 9 / e
  have he_mul : e * k₀ = 9 := Nat.mul_div_cancel' he_dvd9
  have hk₀_pos : 0 < k₀ := Nat.div_pos (Nat.le_of_dvd (by decide) he_dvd9) he_pos
  have hmul_le_9 : ∀ {m : ℕ} (v : Fin m → kM), LinearIndependent kE v → m * e ≤ 9 := by
    intro m v hv
    choose x hx using fun i => IsLocalRing.residue_surjective (v i)
    have hv' : LinearIndependent kE (fun i => IsLocalRing.residue 𝒪M (x i)) := by
      simpa [hx] using hv
    have hli_E : LinearIndependent E (fun p : Fin m × Fin e => (x p.1 : M) * π ^ (p.2 : ℕ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      push Not at hne
      let s : Fin e → M := fun j => ∑ i : Fin m, algebraMap E M (g (i, j)) * (x i : M)
      have hs_sum : ∑ j : Fin e, s j * π ^ (j : ℕ) = 0 := by
        have h1 : ∑ p : Fin m × Fin e, g p • ((x p.1 : M) * π ^ (p.2 : ℕ)) =
            ∑ j : Fin e, s j * π ^ (j : ℕ) := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Algebra.smul_def, mul_assoc]
        rwa [← h1]
      have hs_norm : ∀ j : Fin e, s j ≠ 0 → ∃ k : ℤ, ‖s j‖ = (2 : ℝ) ^ k := by
        intro j hsj
        have hex : ∃ i : Fin m, g (i, j) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hsj (by simp [s, hall])
        obtain ⟨i₀, hi₀, _⟩ := hlift_norm x hv' (fun i => g (i, j)) hex
        change ‖s j‖ = ‖g (i₀, j)‖ at hi₀
        have hg0 : g (i₀, j) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hi₀; exact hsj (norm_eq_zero.mp hi₀)
        obtain ⟨k, hk⟩ := hval _ hg0
        exact ⟨k, hi₀.trans hk⟩
      obtain ⟨⟨i_ne, j_ne⟩, hij_ne⟩ := hne
      have hs_ne : s j_ne ≠ 0 := by
        obtain ⟨i₀, hi₀, hmax⟩ := hlift_norm x hv' (fun i => g (i, j_ne)) ⟨i_ne, hij_ne⟩
        change ‖s j_ne‖ = ‖g (i₀, j_ne)‖ at hi₀
        intro h0; rw [h0, norm_zero] at hi₀
        have hle := hmax i_ne
        rw [← hi₀] at hle
        exact hij_ne (norm_le_zero_iff.mp hle)
      obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin e => ‖s j * π ^ (j : ℕ)‖) ⟨j_ne, Finset.mem_univ _⟩
      have hj₀_pos : 0 < ‖s j₀ * π ^ (j₀ : ℕ)‖ :=
        lt_of_lt_of_le (norm_pos_iff.mpr (mul_ne_zero hs_ne (pow_ne_zero _ hπ0))) (hj₀_max j_ne (Finset.mem_univ _))
      have hj_lt : ∀ j : Fin e, j ≠ j₀ → ‖s j * π ^ (j : ℕ)‖ < ‖s j₀ * π ^ (j₀ : ℕ)‖ := by
        intro j hjne
        refine lt_of_le_of_ne (hj₀_max j (Finset.mem_univ _)) ?_
        intro heq
        have hsj0 : s j₀ ≠ 0 := fun h => by simp [h] at hj₀_pos
        have hsj : s j ≠ 0 := fun h => by rw [h, zero_mul, norm_zero] at heq; linarith
        obtain ⟨k1, hk1⟩ := hs_norm j hsj
        obtain ⟨k0, hk0⟩ := hs_norm j₀ hsj0
        have hpow_eq : ‖s j * π ^ (j : ℕ)‖ ^ 9 = ‖s j₀ * π ^ (j₀ : ℕ)‖ ^ 9 := by rw [heq]
        have hπ_j : (‖π‖ ^ (j : ℕ)) ^ 9 = (2 : ℝ) ^ (-(k₀ : ℤ) * (j : ℤ)) := by
          rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hπ_pow, ← zpow_natCast, ← zpow_mul]
        have hπ_j0 : (‖π‖ ^ (j₀ : ℕ)) ^ 9 = (2 : ℝ) ^ (-(k₀ : ℤ) * (j₀ : ℤ)) := by
          rw [← pow_mul, mul_comm (j₀ : ℕ), pow_mul, hπ_pow, ← zpow_natCast, ← zpow_mul]
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow, hk1, hk0, hπ_j, hπ_j0,
          ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hpow_eq
        have hinj := (StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) hpow_eq
        have he_dvd : (e : ℤ) ∣ ((j : ℤ) - (j₀ : ℤ)) := by
          refine ⟨k1 - k0, ?_⟩
          have hem : (e : ℤ) * (k₀ : ℤ) = 9 := by exact_mod_cast he_mul
          have hk0_nz : (k₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk₀_pos.ne'
          push_cast at hinj
          have hmul_eq : (k₀ : ℤ) * ((j : ℤ) - (j₀ : ℤ)) = (k₀ : ℤ) * ((e : ℤ) * (k1 - k0)) := by
            calc (k₀ : ℤ) * ((j : ℤ) - (j₀ : ℤ))
                = (k1 - k0) * 9 := by linarith
              _ = (k1 - k0) * ((e : ℤ) * (k₀ : ℤ)) := by rw [hem]
              _ = (k₀ : ℤ) * ((e : ℤ) * (k1 - k0)) := by ring
          exact mul_left_cancel₀ hk0_nz hmul_eq
        have hj_lt_e : (j : ℕ) < e := j.2
        have hj0_lt_e : (j₀ : ℕ) < e := j₀.2
        obtain ⟨t, ht⟩ := he_dvd
        have ht0 : t = 0 := by nlinarith
        rw [ht0, mul_zero] at ht
        have : (j : ℕ) = (j₀ : ℕ) := by omega
        exact hjne (Fin.ext this)
      have hrest_lt : ‖∑ j ∈ Finset.univ.erase j₀, s j * π ^ (j : ℕ)‖ < ‖s j₀ * π ^ (j₀ : ℕ)‖ := by
        by_cases hemp : (Finset.univ.erase j₀).Nonempty
        · obtain ⟨j, hj_mem, hj_le⟩ := norm_finset_sum_le_exists hna
            (fun j : Fin e => s j * π ^ (j : ℕ)) (Finset.univ.erase j₀) hemp
          exact lt_of_le_of_lt hj_le (hj_lt j (Finset.ne_of_mem_erase hj_mem))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, norm_zero]
          exact hj₀_pos
      have htot : ∑ j : Fin e, s j * π ^ (j : ℕ) =
          s j₀ * π ^ (j₀ : ℕ) + ∑ j ∈ Finset.univ.erase j₀, s j * π ^ (j : ℕ) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
      rw [htot] at hs_sum
      have hnorm_eq := norm_add_eq_left_of_lt hna hrest_lt
      rw [hs_sum, norm_zero] at hnorm_eq
      linarith
    have hcard_le := hli_E.fintype_card_le_finrank
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdeg] at hcard_le
    exact hcard_le
  obtain ⟨hfin_kM, hef_le⟩ := finrank_le_of_li_mul_le (K := kE) (L := kM) he_pos hmul_le_9
  exact ⟨hcard_kE, hfin_kM, hef_le⟩

-- Helper 3a: Residue field Galois action & surjectivity (opaque NormedField M)
lemma local_residue_galois_surj
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NormedField M] [IsUltrametricDist M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
    (h_ext : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖)
    (h_aut : ∀ (g : M ≃ₐ[E] M) (x : M), ‖g x‖ = ‖x‖)
    [(NormedField.valuation (K := E)).HasExtension (NormedField.valuation (K := M))]
    [Finite (IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring)]
    [FiniteDimensional
      (IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring)
      (IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring)] :
    let 𝒪M := (NormedField.valuation (K := M)).valuationSubring
    let kE := IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring
    let kM := IsLocalRing.ResidueField 𝒪M
    ∃ actRes : (M ≃ₐ[E] M) →* (kM ≃ₐ[kE] kM),
      Function.Surjective actRes ∧
      (∀ (g : M ≃ₐ[E] M) (x : 𝒪M),
        actRes g (IsLocalRing.residue 𝒪M x) =
          IsLocalRing.residue 𝒪M ⟨g x.1, by
            change ‖g x.1‖₊ ≤ 1
            rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, h_aut]
            have := x.2; change ‖(x : M)‖₊ ≤ 1 at this; exact_mod_cast this⟩) := by
  classical
  have hna : IsNonarchimedean (fun x : M => ‖x‖) := IsUltrametricDist.norm_add_le_max
  let vE : Valuation E NNReal := NormedField.valuation
  let vM : Valuation M NNReal := NormedField.valuation
  let 𝒪E := vE.valuationSubring
  let 𝒪M := vM.valuationSubring
  let kE := IsLocalRing.ResidueField 𝒪E
  let kM := IsLocalRing.ResidueField 𝒪M
  have hmem_𝒪M : ∀ x : M, x ∈ 𝒪M ↔ ‖x‖ ≤ 1 := fun x => by
    change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  have hmem_𝒪E : ∀ x : E, x ∈ 𝒪E ↔ ‖x‖ ≤ 1 := fun x => by
    change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  have : Finite kM := Module.finite_of_finite kE
  have : Fintype kM := Fintype.ofFinite kM
  let mk𝒪Equiv : (M ≃ₐ[E] M) → (𝒪M ≃+* 𝒪M) := fun g =>
    { toFun := fun x => ⟨g x.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)⟩
      invFun := fun x => ⟨g.symm x.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply x.1)
      map_mul' := fun x y => Subtype.ext (map_mul g x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add g x.1 y.1) }
  let mkResEquiv : (M ≃ₐ[E] M) → (kM ≃ₐ[kE] kM) := fun g =>
    let g𝒪 := mk𝒪Equiv g
    let f1 := @IsLocalRing.ResidueField.map _ _ _ _ _ _ g𝒪.toRingHom (IsLocalHom.of_surjective _ g𝒪.surjective)
    let f2 := @IsLocalRing.ResidueField.map _ _ _ _ _ _ g𝒪.symm.toRingHom (IsLocalHom.of_surjective _ g𝒪.symm.surjective)
    { toFun := f1
      invFun := f2
      left_inv := fun y => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        have _ : IsLocalHom g𝒪.toRingHom := IsLocalHom.of_surjective _ g𝒪.surjective
        have _ : IsLocalHom g𝒪.symm.toRingHom := IsLocalHom.of_surjective _ g𝒪.symm.surjective
        simp [f1, f2, IsLocalRing.ResidueField.map_residue, g𝒪]
      right_inv := fun y => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        have _ : IsLocalHom g𝒪.toRingHom := IsLocalHom.of_surjective _ g𝒪.surjective
        have _ : IsLocalHom g𝒪.symm.toRingHom := IsLocalHom.of_surjective _ g𝒪.symm.surjective
        simp [f1, f2, IsLocalRing.ResidueField.map_residue, g𝒪]
      map_mul' := f1.map_mul
      map_add' := f1.map_add
      commutes' := fun r => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
        rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap vE vM]
        have _ : IsLocalHom g𝒪.toRingHom := IsLocalHom.of_surjective _ g𝒪.surjective
        change f1 (IsLocalRing.residue 𝒪M (algebraMap 𝒪E 𝒪M x)) =
          IsLocalRing.residue 𝒪M (algebraMap 𝒪E 𝒪M x)
        rw [IsLocalRing.ResidueField.map_residue]
        congr 1
        exact Subtype.ext (g.commutes x.1) }
  have hmk_apply : ∀ (g : M ≃ₐ[E] M) (x : 𝒪M),
      mkResEquiv g (IsLocalRing.residue 𝒪M x) =
        IsLocalRing.residue 𝒪M ⟨g x.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)⟩ := by
    intro g x
    have _ : IsLocalHom (mk𝒪Equiv g).toRingHom := IsLocalHom.of_surjective _ (mk𝒪Equiv g).surjective
    exact IsLocalRing.ResidueField.map_residue (mk𝒪Equiv g).toRingHom x
  let actRes : (M ≃ₐ[E] M) →* (kM ≃ₐ[kE] kM) :=
    { toFun := mkResEquiv
      map_one' := by
        ext y; obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        rw [hmk_apply]; rfl
      map_mul' := fun g1 g2 => by
        ext y; obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        simp only [AlgEquiv.mul_apply, hmk_apply] }
  have hactRes_apply : ∀ (g : M ≃ₐ[E] M) (x : 𝒪M),
      actRes g (IsLocalRing.residue 𝒪M x) =
        IsLocalRing.residue 𝒪M ⟨g x.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)⟩ :=
    hmk_apply
  refine ⟨actRes, ?_, hactRes_apply⟩
  intro τ
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kMˣ)
  obtain ⟨α, hα⟩ := IsLocalRing.residue_surjective (u : kM)
  have hcoeff_inv : ∀ n : ℕ, (∏ g : M ≃ₐ[E] M, (X - C (g α.1))).coeff n ∈ Set.range (algebraMap E M) := by
    intro n
    have hfix : ∀ h : M ≃ₐ[E] M, h ((∏ g : M ≃ₐ[E] M, (X - C (g α.1))).coeff n) =
        (∏ g : M ≃ₐ[E] M, (X - C (g α.1))).coeff n := by
      intro h
      change h.toRingHom ((∏ g : M ≃ₐ[E] M, (X - C (g α.1))).coeff n) = _
      rw [← Polynomial.coeff_map]
      congr 1
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hmem : (∏ g : M ≃ₐ[E] M, (X - C (g α.1))).coeff n ∈
        IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[E] M)) :=
      fun h => hfix h.1
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  choose c hc using hcoeff_inv
  have hc_le : ∀ n : ℕ, ‖c n‖ ≤ 1 := by
    intro n
    rw [← h_ext, hc n]
    have hprod_le : ∀ s : Finset (M ≃ₐ[E] M), ∀ k : ℕ, ‖(∏ g ∈ s, (X - C (g α.1))).coeff k‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro k; rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> simp
      | insert g s hg ih =>
        intro k
        rw [Finset.prod_insert hg, Polynomial.coeff_mul]
        by_cases hemp : (Finset.HasAntidiagonal.antidiagonal k).Nonempty
        · obtain ⟨p, _, hp⟩ := norm_finset_sum_le_exists hna _ _ hemp
          refine hp.trans ?_
          rw [norm_mul]
          have h1 : ‖(X - C (g α.1)).coeff p.1‖ ≤ 1 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
            rcases p.1 with _ | _ | _
            · simp [h_aut, (hmem_𝒪M _).mp α.2]
            · simp
            · simp
          exact mul_le_one₀ h1 (norm_nonneg _) (ih p.2)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, norm_zero]
          exact zero_le_one
    exact hprod_le Finset.univ n
  let Q_M : 𝒪M[X] := ∏ g : M ≃ₐ[E] M, (X - C ⟨g α.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp α.2)⟩)
  let Q_E : 𝒪E[X] := ∑ n ∈ Finset.range (Q_M.natDegree + 1),
    Polynomial.monomial n ⟨c n, (hmem_𝒪E _).mpr (hc_le n)⟩
  have hQM_eq : Q_E.map (algebraMap 𝒪E 𝒪M) = Q_M := by
    ext n
    have hcoe_QM : ((Q_M.coeff n : 𝒪M) : M) = (∏ g : M ≃ₐ[E] M, (X - C (g α.1))).coeff n := by
      have : Q_M.map (𝒪M.subtype) = ∏ g : M ≃ₐ[E] M, (X - C (g α.1)) := by
        simp [Q_M, Polynomial.map_prod]
      rw [← this, Polynomial.coeff_map]; rfl
    rw [Polynomial.coeff_map]
    simp only [Q_E, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hn
    · rw [hcoe_QM, ← hc n]; rfl
    · have h0 : Q_M.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, map_zero]
  let Q_kE : kE[X] := Q_E.map (IsLocalRing.residue 𝒪E)
  have hQkE_map : Q_kE.map (algebraMap kE kM) =
      ∏ g : M ≃ₐ[E] M, (X - C (actRes g (u : kM))) := by
    have h1 : Q_kE.map (algebraMap kE kM) = Q_M.map (IsLocalRing.residue 𝒪M) := by
      rw [← hQM_eq, Polynomial.map_map, Polynomial.map_map]
      congr 1
    rw [h1, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← hα, hactRes_apply]
  have hroot_u : aeval (u : kM) Q_kE = 0 := by
    rw [aeval_def, ← eval_map, hQkE_map, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : M ≃ₐ[E] M)) (by simp)
  have hroot_τu : (∏ g : M ≃ₐ[E] M, (X - C (actRes g (u : kM)))).eval (τ (u : kM)) = 0 := by
    rw [← hQkE_map, eval_map, ← aeval_def, aeval_algEquiv, AlgHom.comp_apply, hroot_u, map_zero]
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot_τu
  obtain ⟨g, _, hg⟩ := hroot_τu
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hg
  refine ⟨g, ?_⟩
  ext y
  by_cases hy : y = 0
  · simp [hy]
  · obtain ⟨k, hk⟩ := hu (Units.mk0 y hy)
    have hy_eq : y = (u : kM) ^ k := by
      have := congr_arg Units.val hk.symm
      simpa [Units.val_zpow_eq_zpow_val] using this
    rw [hy_eq, map_zpow₀, map_zpow₀, hg]

-- Helper 3b: Wild inertia vanishes in char 2 for degree 9, so |I| ∣ (q^f - 1) (opaque NormedField M)
lemma local_inertia_dvd
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CharP E 2]
    [NormedField M] [IsUltrametricDist M] [Algebra E M]
    (h_aut : ∀ (g : M ≃ₐ[E] M) (x : M), ‖g x‖ = ‖x‖)
    (hcardG : Nat.card (M ≃ₐ[E] M) = 9)
    [(NormedField.valuation (K := E)).HasExtension (NormedField.valuation (K := M))]
    (e : ℕ) (π : M) (hπ0 : π ≠ 0) (hπ_norm : ‖π‖ = (2 : ℝ) ^ (-(1 : ℝ) / e))
    (hall_norm : ∀ x : M, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ m)
    (q f : ℕ)
    (hcard_kM : Nat.card (IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring) = q ^ f)
    [Finite (IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring)]
    (actRes : (M ≃ₐ[E] M) →*
      (IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring ≃ₐ[
        IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring]
      IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring))
    (hactRes_apply : ∀ (g : M ≃ₐ[E] M)
        (x : (NormedField.valuation (K := M)).valuationSubring),
      actRes g (IsLocalRing.residue _ x) =
        IsLocalRing.residue _ ⟨g x.1, by
          change ‖g x.1‖₊ ≤ 1
          rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, h_aut]
          have := x.2; change ‖(x : M)‖₊ ≤ 1 at this; exact_mod_cast this⟩) :
    Nat.card actRes.ker ∣ (q ^ f - 1) := by
  classical
  have hna : IsNonarchimedean (fun x : M => ‖x‖) := IsUltrametricDist.norm_add_le_max
  have h2_charM : (2 : M) = 0 := by
    have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
    rw [← map_ofNat (algebraMap E M) 2, h2E, map_zero]
  let 𝒪M := (NormedField.valuation (K := M)).valuationSubring
  let kM := IsLocalRing.ResidueField 𝒪M
  have hmem_𝒪M : ∀ x : M, x ∈ 𝒪M ↔ ‖x‖ ≤ 1 := fun x => by
    change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  have hresM_zero : ∀ x : 𝒪M, IsLocalRing.residue 𝒪M x = 0 ↔ ‖(x : M)‖ < 1 :=
    residue_valuationSubring_eq_zero_iff
  let I : Subgroup (M ≃ₐ[E] M) := actRes.ker
  have hI_mem : ∀ g : M ≃ₐ[E] M, g ∈ I ↔ ∀ x : M, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
    intro g
    rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
    constructor
    · intro hg x hx
      have h := hg (IsLocalRing.residue 𝒪M ⟨x, (hmem_𝒪M x).mpr hx⟩)
      rw [hactRes_apply] at h
      have hsub : IsLocalRing.residue 𝒪M (⟨g x, (hmem_𝒪M _).mpr (by rw [h_aut]; exact hx)⟩ -
          ⟨x, (hmem_𝒪M x).mpr hx⟩) = 0 := by
        rw [map_sub, sub_eq_zero]; exact h
      exact (hresM_zero _).mp hsub
    · intro hg y
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      rw [hactRes_apply, AlgEquiv.one_apply, ← sub_eq_zero, ← map_sub, hresM_zero]
      exact hg x.1 ((hmem_𝒪M _).mp x.2)
  let ψ : I →* kMˣ :=
    { toFun := fun g =>
        let u : 𝒪M := ⟨g.1 π / π, (hmem_𝒪M _).mpr (by rw [norm_div, h_aut, div_self (norm_ne_zero_iff.mpr hπ0)])⟩
        have hu_ne : IsLocalRing.residue 𝒪M u ≠ 0 := by
          rw [ne_eq, hresM_zero]
          change ¬ (‖g.1 π / π‖ < 1)
          rw [norm_div, h_aut, div_self (norm_ne_zero_iff.mpr hπ0)]
          exact lt_irrefl 1
        Units.mk0 (IsLocalRing.residue 𝒪M u) hu_ne
      map_one' := by
        apply Units.ext
        change IsLocalRing.residue 𝒪M ⟨π / π, _⟩ = 1
        have : (⟨π / π, (hmem_𝒪M _).mpr (by rw [div_self hπ0, norm_one])⟩ : 𝒪M) = 1 :=
          Subtype.ext (div_self hπ0)
        rw [this, map_one]
      map_mul' := fun g1 g2 => by
        apply Units.ext
        change IsLocalRing.residue 𝒪M ⟨g1.1 (g2.1 π) / π, _⟩ =
          IsLocalRing.residue 𝒪M ⟨g1.1 π / π, _⟩ * IsLocalRing.residue 𝒪M ⟨g2.1 π / π, _⟩
        rw [← map_mul, ← sub_eq_zero, ← map_sub, hresM_zero]
        change ‖g1.1 (g2.1 π) / π - (g1.1 π / π) * (g2.1 π / π)‖ < 1
        have hident : g1.1 (g2.1 π) / π - (g1.1 π / π) * (g2.1 π / π) =
            (g1.1 π / π) * (g1.1 (g2.1 π / π) - (g2.1 π / π)) := by
          rw [map_div₀]
          field_simp [hπ0, show g1.1 π ≠ 0 from (map_ne_zero_iff g1.1 g1.1.injective).mpr hπ0]
        rw [hident, norm_mul, norm_div, h_aut, div_self (norm_ne_zero_iff.mpr hπ0), one_mul]
        exact (hI_mem g1.1).mp g1.2 (g2.1 π / π) (by rw [norm_div, h_aut, div_self (norm_ne_zero_iff.mpr hπ0)]) }
  have _ : Finite (M ≃ₐ[E] M) := Nat.finite_of_card_ne_zero (by omega)
  have _ : Fintype I := Fintype.ofFinite I
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hg1
    have hI_dvd : Fintype.card I ∣ 9 := by
      rw [← Nat.card_eq_fintype_card, ← hcardG]; exact Subgroup.card_subgroup_dvd_card I
    have hg_pow9 : g ^ 9 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_card (x := g)) hI_dvd)
    obtain ⟨h, hh1, hh3, hψh⟩ : ∃ h : I, h ≠ 1 ∧ h ^ 3 = 1 ∧ ψ h = 1 := by
      by_cases h3 : g ^ 3 = 1
      · exact ⟨g, hg1, h3, hg⟩
      · refine ⟨g ^ 3, h3, ?_, by rw [map_pow, hg, one_pow]⟩
        rw [← pow_mul]; exact hg_pow9
    have hπ_close : ‖h.1 π / π - 1‖ < 1 := by
      have := congr_arg Units.val hψh
      change IsLocalRing.residue 𝒪M ⟨h.1 π / π, _⟩ = 1 at this
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪M), ← map_sub, hresM_zero] at this
      exact this
    have hzpow_close : ∀ m : ℤ, ‖h.1 (π ^ m) / (π ^ m) - 1‖ < 1 := by
      have hnat : ∀ n : ℕ, ‖h.1 (π ^ n) / (π ^ n) - 1‖ < 1 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          have h1 : h.1 (π ^ (k + 1)) / π ^ (k + 1) - 1 =
              (h.1 (π ^ k) / π ^ k) * (h.1 π / π - 1) + (h.1 (π ^ k) / π ^ k - 1) := by
            rw [pow_succ, map_mul]
            field_simp [hπ0, pow_ne_zero k hπ0]; ring
          rw [h1]
          refine lt_of_le_of_lt (hna _ _) (max_lt ?_ ih)
          dsimp only
          rw [norm_mul, norm_div, h_aut, div_self (norm_ne_zero_iff.mpr (pow_ne_zero k hπ0)), one_mul]
          exact hπ_close
      intro m
      rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
      · simpa using hnat n
      · have hne : h.1 (π ^ n) ≠ 0 := (map_ne_zero_iff h.1 h.1.injective).mpr (pow_ne_zero n hπ0)
        have h1 : h.1 (π ^ (-(n : ℤ))) / π ^ (-(n : ℤ)) - 1 =
            -(π ^ n / h.1 (π ^ n)) * (h.1 (π ^ n) / π ^ n - 1) := by
          rw [zpow_neg, zpow_natCast, map_inv₀]
          field_simp [pow_ne_zero n hπ0, hne]; ring
        rw [h1, norm_mul, norm_neg, norm_div, h_aut, div_self (norm_ne_zero_iff.mpr (pow_ne_zero n hπ0)), one_mul]
        exact hnat n
    have hD_lt : ∀ x : M, x ≠ 0 → ‖h.1 x - x‖ < ‖x‖ := by
      intro x hx
      obtain ⟨m, hm⟩ := hall_norm x hx
      let u : M := x / π ^ m
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, hm, norm_zpow, hπ_norm, div_self (zpow_ne_zero m (Real.rpow_pos_of_pos (by norm_num) _).ne')]
      have hu_close : ‖h.1 u / u - 1‖ < 1 := by
        have h1 : h.1 u / u - 1 = (h.1 u - u) / u := by
          rw [sub_div, div_self (norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num))]
        rw [h1, norm_div, hu_norm, div_one]
        exact (hI_mem h.1).mp h.2 u hu_norm.le
      have hx_eq : x = u * π ^ m := by dsimp only [u]; rw [div_mul_cancel₀ _ (zpow_ne_zero m hπ0)]
      have hdiv : h.1 x / x - 1 = (h.1 u / u) * (h.1 (π ^ m) / π ^ m - 1) + (h.1 u / u - 1) := by
        conv_lhs => rw [hx_eq, map_mul]
        have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
        field_simp [hu0, zpow_ne_zero m hπ0]; ring
      have hlt1 : ‖h.1 x / x - 1‖ < 1 := by
        rw [hdiv]
        refine lt_of_le_of_lt (hna _ _) (max_lt ?_ hu_close)
        dsimp only
        rw [norm_mul, norm_div, h_aut, hu_norm, div_one, one_mul]
        exact hzpow_close m
      have hmul : h.1 x - x = x * (h.1 x / x - 1) := by field_simp [hx]
      rw [hmul, norm_mul]
      calc ‖x‖ * ‖h.1 x / x - 1‖ < ‖x‖ * 1 := mul_lt_mul_of_pos_left hlt1 (norm_pos_iff.mpr hx)
        _ = ‖x‖ := mul_one _
    have hD_le : ∀ z : M, ‖h.1 z - z‖ ≤ ‖z‖ := fun z => by
      by_cases hz : z = 0
      · simp [hz]
      · exact (hD_lt z hz).le
    obtain ⟨x, hx⟩ : ∃ x : M, h.1 x ≠ x := by
      by_contra hall; push Not at hall
      exact hh1 (Subtype.ext (AlgEquiv.ext hall))
    let D : M → M := fun z => h.1 z - z
    have hDx_ne : D x ≠ 0 := sub_ne_zero.mpr hx
    have hD3 : D (D (D x)) = h.1 (D x) := by
      have hh3x : h.1 (h.1 (h.1 x)) = x := by
        have := congr_arg (fun a : I => a.1 x) hh3
        simpa [pow_succ, pow_two] using this
      simp only [D, map_sub]
      rw [hh3x]
      have : (x - h.1 (h.1 x) - (h.1 (h.1 x) - h.1 x) - (h.1 (h.1 x) - h.1 x - (h.1 x - x))) -
          (h.1 (h.1 x) - h.1 x) = (2 : M) * (-2 * h.1 (h.1 x) + 2 * h.1 x) := by ring
      rw [← sub_eq_zero, this, h2_charM, zero_mul]
    have h1 : ‖D (D (D x))‖ = ‖D x‖ := by rw [hD3, h_aut]
    have h2 : ‖D (D (D x))‖ < ‖D x‖ :=
      lt_of_le_of_lt (hD_le (D (D x))) (hD_lt (D x) hDx_ne)
    linarith
  have _ : Fintype kM := Fintype.ofFinite kM
  let H : Subgroup kMˣ := ψ.range
  have hcard_H : Nat.card H = Nat.card I :=
    Nat.card_congr (Equiv.ofBijective (ψ.rangeRestrict) ⟨fun a b h => hψ_inj (congr_arg Subtype.val h),
      ψ.rangeRestrict_surjective⟩).symm
  have hdvd : Nat.card H ∣ Nat.card kMˣ := Subgroup.card_subgroup_dvd_card H
  rw [hcard_H, Nat.card_eq_fintype_card (α := kMˣ), Fintype.card_units, ← Nat.card_eq_fintype_card, hcard_kM] at hdvd
  exact hdvd

-- Helper 3c-i: Totally ramified cubic subextension has residue field equal to kE
lemma local_cubic_residue_approx
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NormedField M] [IsUltrametricDist M] [Algebra E M]
    (hval : ∀ x : E, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k)
    (h_ext : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖)
    (K : IntermediateField E M)
    (hdegK : Module.finrank E K = 3)
    (w : K) (hw : ‖(w : M)‖ = (2 : ℝ) ^ (-(2 : ℝ) / 3)) :
    ∀ z : K, ‖(z : M)‖ ≤ 1 → ∃ a : E, ‖a‖ ≤ 1 ∧ ‖(z : M) - algebraMap E M a‖ < 1 := by
  classical
  have hna : IsNonarchimedean (fun x : M => ‖x‖) := IsUltrametricDist.norm_add_le_max
  have hdist : ∀ (u v : E) (i j : Fin 3), i ≠ j → u ≠ 0 → v ≠ 0 →
      ‖algebraMap E M u * (w : M) ^ (i : ℕ)‖ ≠ ‖algebraMap E M v * (w : M) ^ (j : ℕ)‖ := by
    intro u v i j hij hu hv heq
    obtain ⟨k1, hk1⟩ := hval _ hu
    obtain ⟨k2, hk2⟩ := hval _ hv
    have hpow3 : ‖algebraMap E M u * (w : M) ^ (i : ℕ)‖ ^ 3 =
        ‖algebraMap E M v * (w : M) ^ (j : ℕ)‖ ^ 3 := by rw [heq]
    have hwi : (‖(w : M)‖ ^ (i : ℕ)) ^ 3 = (2 : ℝ) ^ (-(2 : ℝ) * (i : ℕ)) := by
      rw [← pow_mul, hw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hwj : (‖(w : M)‖ ^ (j : ℕ)) ^ 3 = (2 : ℝ) ^ (-(2 : ℝ) * (j : ℕ)) := by
      rw [← pow_mul, hw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [norm_mul, norm_mul, h_ext, h_ext, norm_pow, norm_pow, mul_pow, mul_pow, hk1, hk2, hwi, hwj,
      ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hpow3
    have hinj := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective hpow3
    push_cast at hinj
    have hint : 3 * k1 - 2 * (i : ℤ) = 3 * k2 - 2 * (j : ℤ) := by
      have : ((3 * k1 - 2 * (i : ℤ) : ℤ) : ℝ) = ((3 * k2 - 2 * (j : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  have hli_K : LinearIndependent E (fun i : Fin 3 => (w : K) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨j_ne, hj_ne⟩ := hne
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin 3 => ‖algebraMap E M (c j) * (w : M) ^ (j : ℕ)‖) ⟨j_ne, Finset.mem_univ _⟩
    have hw0 : (w : M) ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact (Real.rpow_pos_of_pos (by norm_num) _).ne')
    have hj₀_pos : 0 < ‖algebraMap E M (c j₀) * (w : M) ^ (j₀ : ℕ)‖ := by
      refine lt_of_lt_of_le ?_ (hj₀_max j_ne (Finset.mem_univ _))
      rw [norm_mul, h_ext, norm_pow]
      exact mul_pos (norm_pos_iff.mpr hj_ne) (pow_pos (norm_pos_iff.mpr hw0) _)
    have hj_lt : ∀ j : Fin 3, j ≠ j₀ →
        ‖algebraMap E M (c j) * (w : M) ^ (j : ℕ)‖ < ‖algebraMap E M (c j₀) * (w : M) ^ (j₀ : ℕ)‖ := by
      intro j hjne
      refine lt_of_le_of_ne (hj₀_max j (Finset.mem_univ _)) ?_
      intro heq
      have hc0 : c j₀ ≠ 0 := fun h => by simp [h] at hj₀_pos
      have hcj : c j ≠ 0 := fun h => by rw [h, map_zero, zero_mul, norm_zero] at heq; linarith
      exact hdist (c j) (c j₀) j j₀ hjne hcj hc0 heq
    have hsum0 : ∑ j : Fin 3, algebraMap E M (c j) * (w : M) ^ (j : ℕ) = 0 := by
      have := congr_arg (algebraMap K M) hc
      simpa [map_sum, Algebra.smul_def] using this
    have hrest_lt : ‖∑ j ∈ Finset.univ.erase j₀, algebraMap E M (c j) * (w : M) ^ (j : ℕ)‖ <
        ‖algebraMap E M (c j₀) * (w : M) ^ (j₀ : ℕ)‖ := by
      obtain ⟨j, hj_mem, hj_le⟩ := norm_finset_sum_le_exists hna
        (fun j : Fin 3 => algebraMap E M (c j) * (w : M) ^ (j : ℕ)) (Finset.univ.erase j₀)
        (by have : (Finset.univ.erase j₀).card = 2 := by simp
            exact Finset.card_pos.mp (by omega))
      exact lt_of_le_of_lt hj_le (hj_lt j (Finset.ne_of_mem_erase hj_mem))
    have htot := (Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
      (fun j => algebraMap E M (c j) * (w : M) ^ (j : ℕ)) (Finset.mem_univ j₀)).symm
    rw [htot] at hsum0
    have hnorm_eq := norm_add_eq_left_of_lt hna hrest_lt
    rw [hsum0, norm_zero] at hnorm_eq
    linarith
  let bK : Module.Basis (Fin 3) E K :=
    basisOfLinearIndependentOfCardEqFinrank hli_K (by simp [hdegK])
  intro z hz
  let a0 := bK.repr z 0; let a1 := bK.repr z 1; let a2 := bK.repr z 2
  have hz_eq : (z : M) = algebraMap E M a0 + algebraMap E M a1 * (w : M) +
      algebraMap E M a2 * (w : M) ^ 2 := by
    have hs := bK.sum_repr z
    rw [Fin.sum_univ_three] at hs
    have := congr_arg (algebraMap K M) hs
    simpa [bK, a0, a1, a2, Algebra.smul_def] using this.symm
  have hterm_le : ‖algebraMap E M a0‖ ≤ 1 ∧ ‖algebraMap E M a1 * (w : M)‖ < 1 ∧
      ‖algebraMap E M a2 * (w : M) ^ 2‖ < 1 := by
    have hmax_eq : max ‖algebraMap E M a0‖ (max ‖algebraMap E M a1 * (w : M)‖ ‖algebraMap E M a2 * (w : M) ^ 2‖) ≤ 1 := by
      set t0 := algebraMap E M a0
      set t1 := algebraMap E M a1 * (w : M)
      set t2 := algebraMap E M a2 * (w : M) ^ 2
      have h01 : ‖t0‖ ≠ 0 → ‖t1‖ ≠ 0 → ‖t0‖ ≠ ‖t1‖ := fun h0 h1 => by
        have ha0 : a0 ≠ 0 := fun h => h0 (by simp [t0, h])
        have ha1 : a1 ≠ 0 := fun h => h1 (by simp [t1, h])
        simpa [t0, t1] using hdist a0 a1 0 1 (by decide) ha0 ha1
      have h02 : ‖t0‖ ≠ 0 → ‖t2‖ ≠ 0 → ‖t0‖ ≠ ‖t2‖ := fun h0 h2 => by
        have ha0 : a0 ≠ 0 := fun h => h0 (by simp [t0, h])
        have ha2 : a2 ≠ 0 := fun h => h2 (by simp [t2, h])
        simpa [t0, t2] using hdist a0 a2 0 2 (by decide) ha0 ha2
      have h12 : ‖t1‖ ≠ 0 → ‖t2‖ ≠ 0 → ‖t1‖ ≠ ‖t2‖ := fun h1 h2 => by
        have ha1 : a1 ≠ 0 := fun h => h1 (by simp [t1, h])
        have ha2 : a2 ≠ 0 := fun h => h2 (by simp [t2, h])
        simpa [t1, t2] using hdist a1 a2 1 2 (by decide) ha1 ha2
      have hz_norm : ‖t0 + t1 + t2‖ = max ‖t0‖ (max ‖t1‖ ‖t2‖) := by
        rcases eq_or_ne (max ‖t0‖ (max ‖t1‖ ‖t2‖)) 0 with h0 | hpos
        · have ht0 : t0 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h0.le) (norm_nonneg _))
          have ht1 : t1 = 0 := norm_eq_zero.mp (le_antisymm ((le_trans (le_max_left _ _) (le_max_right _ _)).trans h0.le) (norm_nonneg _))
          have ht2 : t2 = 0 := norm_eq_zero.mp (le_antisymm ((le_trans (le_max_right _ _) (le_max_right _ _)).trans h0.le) (norm_nonneg _))
          simp [ht0, ht1, ht2]
        · rcases max_choice ‖t0‖ (max ‖t1‖ ‖t2‖) with hM | hM
          · have h0ne : ‖t0‖ ≠ 0 := by rw [← hM]; exact hpos
            have hlt1 : ‖t1‖ < ‖t0‖ := lt_of_le_of_ne ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hM.le)
              (fun heq => h01 h0ne (heq ▸ h0ne) heq.symm)
            have hlt2 : ‖t2‖ < ‖t0‖ := lt_of_le_of_ne ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hM.le)
              (fun heq => h02 h0ne (heq ▸ h0ne) heq.symm)
            have hlt12 : ‖t1 + t2‖ < ‖t0‖ := lt_of_le_of_lt (hna t1 t2) (max_lt hlt1 hlt2)
            rw [add_assoc, norm_add_eq_left_of_lt hna hlt12, hM]
          · rcases max_choice ‖t1‖ ‖t2‖ with hM2 | hM2
            · have h1ne : ‖t1‖ ≠ 0 := by rw [← hM2, ← hM]; exact hpos
              have hlt0 : ‖t0‖ < ‖t1‖ := lt_of_le_of_ne ((le_max_left _ _).trans (hM.trans hM2).le)
                (fun heq => h01 (heq ▸ h1ne) h1ne heq)
              have hlt2 : ‖t2‖ < ‖t1‖ := lt_of_le_of_ne ((le_trans (le_max_right _ _) (le_max_right _ _)).trans (hM.trans hM2).le)
                (fun heq => h12 h1ne (heq ▸ h1ne) heq.symm)
              have hlt02 : ‖t0 + t2‖ < ‖t1‖ := lt_of_le_of_lt (hna t0 t2) (max_lt hlt0 hlt2)
              have hre : t0 + t1 + t2 = t1 + (t0 + t2) := by ring
              rw [hre, norm_add_eq_left_of_lt hna hlt02, hM, hM2]
            · have h2ne : ‖t2‖ ≠ 0 := by rw [← hM2, ← hM]; exact hpos
              have hlt0 : ‖t0‖ < ‖t2‖ := lt_of_le_of_ne ((le_max_left _ _).trans (hM.trans hM2).le)
                (fun heq => h02 (heq ▸ h2ne) h2ne heq)
              have hlt1 : ‖t1‖ < ‖t2‖ := lt_of_le_of_ne ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (hM.trans hM2).le)
                (fun heq => h12 (heq ▸ h2ne) h2ne heq)
              have hlt01 : ‖t0 + t1‖ < ‖t2‖ := lt_of_le_of_lt (hna t0 t1) (max_lt hlt0 hlt1)
              rw [add_comm (t0 + t1) t2, norm_add_eq_left_of_lt hna hlt01, hM, hM2]
      rw [← hz_norm, ← hz_eq]
      exact hz
    have h0le : ‖algebraMap E M a0‖ ≤ 1 := (le_max_left _ _).trans hmax_eq
    have h1le : ‖algebraMap E M a1 * (w : M)‖ ≤ 1 :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hmax_eq
    have h2le : ‖algebraMap E M a2 * (w : M) ^ 2‖ ≤ 1 :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hmax_eq
    have h1ne1 : ‖algebraMap E M a1 * (w : M)‖ ≠ 1 := by
      intro heq
      have ha1 : a1 ≠ 0 := fun h => by simp [h] at heq
      simpa using hdist a1 1 1 0 (by decide) ha1 one_ne_zero (by simpa using heq)
    have h2ne1 : ‖algebraMap E M a2 * (w : M) ^ 2‖ ≠ 1 := by
      intro heq
      have ha2 : a2 ≠ 0 := fun h => by simp [h] at heq
      simpa using hdist a2 1 2 0 (by decide) ha2 one_ne_zero (by simpa using heq)
    exact ⟨h0le, lt_of_le_of_ne h1le h1ne1, lt_of_le_of_ne h2le h2ne1⟩
  refine ⟨a0, by rw [← h_ext]; exact hterm_le.1, ?_⟩
  have hsub : (z : M) - algebraMap E M a0 = algebraMap E M a1 * (w : M) + algebraMap E M a2 * (w : M) ^ 2 := by
    rw [hz_eq]; ring
  rw [hsub]
  exact lt_of_le_of_lt (hna _ _) (max_lt hterm_le.2.1 hterm_le.2.2)

-- Helper 3c: Totally ramified cubic subextension cannot have fixingSubgroup = I (opaque NormedField M)
lemma local_cubic_not_inertia
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CharP E 2]
    [NormedField M] [IsUltrametricDist M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
    (hdeg : Module.finrank E M = 9)
    (hval : ∀ x : E, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k)
    (h_ext : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖)
    (h_aut : ∀ (g : M ≃ₐ[E] M) (x : M), ‖g x‖ = ‖x‖)
    [(NormedField.valuation (K := E)).HasExtension (NormedField.valuation (K := M))]
    (e : ℕ) (he_pos : 0 < e)
    (hall_norm : ∀ x : M, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ m)
    (q f : ℕ)
    (hcard_kE : Nat.card (IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring) = q)
    (hcard_kM : Nat.card (IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring) = q ^ f)
    [Finite (IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring)]
    [Finite (IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring)]
    (actRes : (M ≃ₐ[E] M) →*
      (IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring ≃ₐ[
        IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring]
      IsLocalRing.ResidueField (NormedField.valuation (K := M)).valuationSubring))
    (hactRes_apply : ∀ (g : M ≃ₐ[E] M)
        (x : (NormedField.valuation (K := M)).valuationSubring),
      actRes g (IsLocalRing.residue _ x) =
        IsLocalRing.residue _ ⟨g x.1, by
          change ‖g x.1‖₊ ≤ 1
          rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, h_aut]
          have := x.2; change ‖(x : M)‖₊ ≤ 1 at this; exact_mod_cast this⟩)
    (hcard_quot : Nat.card ((M ≃ₐ[E] M) ⧸ actRes.ker) = f)
    (K : IntermediateField E M)
    (hdegK : Module.finrank E K = 3)
    (hw_ex : ∃ w : K, ‖(w : M)‖ = (2 : ℝ) ^ (-(2 : ℝ) / 3)) :
    3 ∣ e ∧ actRes.ker ≠ K.fixingSubgroup := by
  classical
  obtain ⟨w, hw⟩ := hw_ex
  have hna : IsNonarchimedean (fun x : M => ‖x‖) := IsUltrametricDist.norm_add_le_max
  have h2_charM : (2 : M) = 0 := by
    have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
    rw [← map_ofNat (algebraMap E M) 2, h2E, map_zero]
  have hcardG : Nat.card (M ≃ₐ[E] M) = 9 := by rw [IsGalois.card_aut_eq_finrank E M, hdeg]
  let vE : Valuation E NNReal := NormedField.valuation
  let vM : Valuation M NNReal := NormedField.valuation
  let 𝒪E := vE.valuationSubring
  let 𝒪M := vM.valuationSubring
  let kE := IsLocalRing.ResidueField 𝒪E
  let kM := IsLocalRing.ResidueField 𝒪M
  have hmem_𝒪M : ∀ x : M, x ∈ 𝒪M ↔ ‖x‖ ≤ 1 := fun x => by
    change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  have hmem_𝒪E : ∀ x : E, x ∈ 𝒪E ↔ ‖x‖ ≤ 1 := fun x => by
    change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
  have hresM_zero : ∀ x : 𝒪M, IsLocalRing.residue 𝒪M x = 0 ↔ ‖(x : M)‖ < 1 :=
    residue_valuationSubring_eq_zero_iff
  let I : Subgroup (M ≃ₐ[E] M) := actRes.ker
  have h3_dvd_e : 3 ∣ e := by
    have hw0 : (w : M) ≠ 0 := by
      intro h; rw [h, norm_zero] at hw
      exact (Real.rpow_pos_of_pos (by norm_num) _).ne' hw.symm
    obtain ⟨m, hm⟩ := hall_norm (w : M) hw0
    rw [hw] at hm
    have hpow : ((2 : ℝ) ^ (-(2 : ℝ) / 3)) ^ (3 * e) = (((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ m) ^ (3 * e) := by
      rw [hm]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    have hinj := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective hpow
    have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    have hreal : -(2 : ℝ) * (e : ℝ) = -(3 : ℝ) * (m : ℝ) := by
      push_cast at hinj
      field_simp [he0] at hinj
      linarith
    have hint : (2 : ℤ) * (e : ℤ) = 3 * m := by
      have : ((2 : ℤ) * (e : ℤ) : ℝ) = ((3 * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h3 : (3 : ℤ) ∣ (2 : ℤ) * (e : ℤ) := ⟨m, hint⟩
    have h3' : (3 : ℤ) ∣ (e : ℤ) := (Int.Prime.dvd_mul' (by decide : Nat.Prime 3) h3).resolve_left (by decide)
    exact Int.ofNat_dvd.mp h3'
  refine ⟨h3_dvd_e, ?_⟩
  intro hI_eq
  have hfinKM : Module.finrank K M = 3 := by
    have h := Module.finrank_mul_finrank E K M
    rw [hdegK, hdeg] at h; omega
  have hcard_H : Nat.card K.fixingSubgroup = 3 := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank K, hfinKM]
  have hcard_I : Nat.card I = 3 := by change Nat.card actRes.ker = 3; rw [hI_eq]; exact hcard_H
  have hf3 : f = 3 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup I
    rw [hcardG, hcard_quot, hcard_I] at hmul
    omega
  have hK_res := local_cubic_residue_approx hval h_ext K hdegK w hw
  have hsurj_kE : Function.Surjective (algebraMap kE kM) := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have : Finite I := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype I := Fintype.ofFinite I
    let s : M := ∑ h : I, h.1 x.1
    have hs_in_K : s ∈ K := by
      have hfix : ∀ h' : K.fixingSubgroup, h'.1 s = s := by
        intro h'
        have h'I : h'.1 ∈ I := by change h'.1 ∈ actRes.ker; rw [hI_eq]; exact h'.2
        simp only [s, map_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft (⟨h'.1, h'I⟩ : I)) _ _ fun h => ?_
        rfl
      have hmem : s ∈ IntermediateField.fixedField K.fixingSubgroup := fun h' => hfix h'
      rwa [IsGalois.fixedField_fixingSubgroup K] at hmem
    have hs_le : ‖s‖ ≤ 1 := by
      obtain ⟨h, _, hh⟩ := norm_finset_sum_le_exists hna (fun h : I => h.1 x.1) Finset.univ
        ⟨1, Finset.mem_univ _⟩
      exact hh.trans (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)
    obtain ⟨a, ha_le, ha_lt⟩ := hK_res ⟨s, hs_in_K⟩ hs_le
    refine ⟨IsLocalRing.residue 𝒪E ⟨a, (hmem_𝒪E a).mpr ha_le⟩, ?_⟩
    rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap vE vM]
    have hres_eq : IsLocalRing.residue 𝒪M (algebraMap 𝒪E 𝒪M ⟨a, (hmem_𝒪E a).mpr ha_le⟩) =
        IsLocalRing.residue 𝒪M ⟨s, (hmem_𝒪M s).mpr hs_le⟩ := by
      symm
      rw [← sub_eq_zero, ← map_sub, hresM_zero]
      exact ha_lt
    rw [hres_eq]
    have hs_res : IsLocalRing.residue 𝒪M ⟨s, (hmem_𝒪M s).mpr hs_le⟩ =
        ∑ h : I, IsLocalRing.residue 𝒪M ⟨h.1 x.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)⟩ := by
      have hsum_𝒪 : (⟨s, (hmem_𝒪M s).mpr hs_le⟩ : 𝒪M) =
          ∑ h : I, (⟨h.1 x.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)⟩ : 𝒪M) :=
        Subtype.ext (by simp [s])
      rw [hsum_𝒪, map_sum]
    rw [hs_res]
    have hconst : ∀ h : I,
        IsLocalRing.residue 𝒪M ⟨h.1 x.1, (hmem_𝒪M _).mpr (by rw [h_aut]; exact (hmem_𝒪M _).mp x.2)⟩ =
        IsLocalRing.residue 𝒪M x := by
      intro h
      rw [← hactRes_apply]
      have hker : actRes h.1 = 1 := h.2
      rw [hker]; rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_I]
    have h2kM : (2 : kM) = 0 := by
      have h2𝒪 : (2 : 𝒪M) = 0 := Subtype.ext h2_charM
      rw [← map_ofNat (IsLocalRing.residue 𝒪M) 2, h2𝒪, map_zero]
    rw [nsmul_eq_mul]
    have h3kM : ((3 : ℕ) : kM) = 1 := by
      calc ((3 : ℕ) : kM) = 2 + 1 := by norm_num
        _ = 0 + 1 := by rw [h2kM]
        _ = 1 := zero_add 1
    rw [h3kM, one_mul]
  have hcard_le : Nat.card kM ≤ Nat.card kE := Nat.card_le_card_of_surjective _ hsurj_kE
  rw [hcard_kM, hcard_kE, hf3] at hcard_le
  have hq2 : 2 ≤ q := by
    rw [← hcard_kE]
    have h1 : (0 : kE) ≠ 1 := zero_ne_one
    have _ : Nontrivial kE := ⟨⟨0, 1, h1⟩⟩
    exact Nat.succ_le_of_lt Finite.one_lt_card
  have hq3 : q * q * q ≤ q := by simpa [pow_succ, pow_two] using hcard_le
  nlinarith

-- Helper 3: Full local Galois analysis combining Helpers 1, 2, 3a, 3b, 3c
lemma local_galois_analysis
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E 2]
    [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
    (hdeg : Module.finrank E M = 9)
    (hval : ∀ x : E, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k)
    (hunif : ∃ u : E, ‖u‖ = (2 : ℝ) ^ (-1 : ℤ))
    (q : ℕ) (hq_pos : 0 < q)
    (hresE : ∃ S : Finset E, S.card = q ∧
      (∀ s ∈ S, ‖s‖ ≤ 1) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ‖s - t‖ = 1) ∧
      (∀ x : E, ‖x‖ ≤ 1 → ∃ s ∈ S, ‖x - s‖ < 1)) :
    let _ : NormedField M := spectralNorm.normedField E M
    ∃ (e f : ℕ) (I : Subgroup (M ≃ₐ[E] M)) (_ : I.Normal),
      0 < e ∧ 0 < f ∧ e * f ≤ 9 ∧
      (∀ x : M, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ((2 : ℝ) ^ (-(1 : ℝ) / e)) ^ m) ∧
      (∃ π : M, ‖π‖ = (2 : ℝ) ^ (-(1 : ℝ) / e)) ∧
      (∀ g : M ≃ₐ[E] M, g ∈ I ↔ ∀ x : M, ‖x‖ ≤ 1 → ‖g x - x‖ < 1) ∧
      IsCyclic ((M ≃ₐ[E] M) ⧸ I) ∧
      Nat.card ((M ≃ₐ[E] M) ⧸ I) = f ∧
      Nat.card I ∣ (q ^ f - 1) ∧
      (∀ (K : IntermediateField E M),
        Module.finrank E K = 3 →
        (∃ w : K, ‖(w : M)‖ = (2 : ℝ) ^ (-(2 : ℝ) / 3)) →
        (3 ∣ e ∧ (I ≠ K.fixingSubgroup))) := by
  classical
  let _ : NormedField M := spectralNorm.normedField E M
  have hna : IsNonarchimedean (fun x : M => ‖x‖) := isNonarchimedean_spectralNorm
  have _ : IsUltrametricDist M := ⟨fun x y z => by
    change spectralNorm E M (x - z) ≤ max (spectralNorm E M (x - y)) (spectralNorm E M (y - z))
    have : x - z = (x - y) + (y - z) := by ring
    rw [this]; exact hna _ _⟩
  have h_ext : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖ := spectralNorm_extends
  have h_aut : ∀ (g : M ≃ₐ[E] M) (x : M), ‖g x‖ = ‖x‖ := fun g x => (spectralNorm_eq_of_equiv g x).symm
  have hcardG : Nat.card (M ≃ₐ[E] M) = 9 := by
    rw [IsGalois.card_aut_eq_finrank E M, hdeg]
  obtain ⟨e, π, he_pos, he_dvd9, hπ0, hπ_norm, hπ_pow, hall_norm⟩ :=
    local_exists_uniformizer (E := E) (M := M) hdeg hval hunif
  have _ : (NormedField.valuation (K := E)).HasExtension (NormedField.valuation (K := M)) := ⟨by
    rw [Valuation.isEquiv_iff_val_le_one]; intro x
    change ‖x‖₊ ≤ 1 ↔ ‖algebraMap E M x‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, coe_nnnorm, h_ext]⟩
  obtain ⟨hcard_kE, hfin_kM, hef_le⟩ :=
    local_residue_finrank_le (E := E) (M := M) hdeg hval h_ext e π he_pos he_dvd9 hπ0 hπ_pow q hresE
  let 𝒪M := (NormedField.valuation (K := M)).valuationSubring
  let kE := IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring
  let kM := IsLocalRing.ResidueField 𝒪M
  have _ : Finite kE := Nat.finite_of_card_ne_zero (by rw [hcard_kE]; exact hq_pos.ne')
  have _ : FiniteDimensional kE kM := hfin_kM
  let f : ℕ := Module.finrank kE kM
  have hf_pos : 0 < f := Module.finrank_pos
  have _ : Finite kM := Module.finite_of_finite kE
  have hcard_kM : Nat.card kM = q ^ f := by
    rw [Module.natCard_eq_pow_finrank (K := kE) (V := kM), hcard_kE]
  obtain ⟨actRes, hactRes_surj, hactRes_apply⟩ :=
    local_residue_galois_surj (E := E) (M := M) h_ext h_aut
  let I : Subgroup (M ≃ₐ[E] M) := actRes.ker
  have hI_mem : ∀ g : M ≃ₐ[E] M, g ∈ I ↔ ∀ x : M, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
    intro g
    rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
    have hmem_𝒪M : ∀ x : M, x ∈ 𝒪M ↔ ‖x‖ ≤ 1 := fun x => by
      change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1; rw [← NNReal.coe_le_coe]; simp
    constructor
    · intro hg x hx
      have h := hg (IsLocalRing.residue 𝒪M ⟨x, (hmem_𝒪M x).mpr hx⟩)
      rw [hactRes_apply] at h
      have hsub : IsLocalRing.residue 𝒪M (⟨g x, (hmem_𝒪M _).mpr (by rw [h_aut]; exact hx)⟩ -
          ⟨x, (hmem_𝒪M x).mpr hx⟩) = 0 := by
        rw [map_sub, sub_eq_zero]; exact h
      exact (residue_valuationSubring_eq_zero_iff _).mp hsub
    · intro hg y
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      rw [hactRes_apply, AlgEquiv.one_apply, ← sub_eq_zero, ← map_sub, residue_valuationSubring_eq_zero_iff]
      exact hg x.1 ((hmem_𝒪M _).mp x.2)
  let quotEquiv : ((M ≃ₐ[E] M) ⧸ I) ≃* (kM ≃ₐ[kE] kM) :=
    QuotientGroup.quotientKerEquivOfSurjective actRes hactRes_surj
  have _ : Fintype kE := Fintype.ofFinite kE
  have _ : Fintype kM := Fintype.ofFinite kM
  have hcard_gal_k : Nat.card (kM ≃ₐ[kE] kM) = f := IsGalois.card_aut_eq_finrank kE kM
  have hcard_quot : Nat.card ((M ≃ₐ[E] M) ⧸ I) = f := by
    rw [Nat.card_congr quotEquiv.toEquiv, hcard_gal_k]
  have hcyc_gal_k : IsCyclic (kM ≃ₐ[kE] kM) := by
    have hord := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (K := kE) (L := kM)
    exact isCyclic_of_orderOf_eq_card (FiniteField.frobeniusAlgEquivOfAlgebraic kE kM)
      (by rw [hord, hcard_gal_k])
  have hcyc_quot : IsCyclic ((M ≃ₐ[E] M) ⧸ I) :=
    isCyclic_of_surjective quotEquiv.symm.toMonoidHom quotEquiv.symm.surjective
  have hI_dvd_q : Nat.card I ∣ (q ^ f - 1) :=
    local_inertia_dvd (E := E) (M := M) h_aut hcardG e π hπ0 hπ_norm hall_norm q f hcard_kM actRes hactRes_apply
  refine ⟨e, f, I, inferInstance, he_pos, hf_pos, hef_le, hall_norm, ⟨π, hπ_norm⟩, hI_mem, hcyc_quot,
    hcard_quot, hI_dvd_q, fun K hdegK hw_ex =>
      local_cubic_not_inertia (E := E) (M := M) hdeg hval h_ext h_aut e he_pos hall_norm
        q f hcard_kE hcard_kM actRes hactRes_apply hcard_quot K hdegK hw_ex⟩

end LocalObstruction

-- ============================================================
-- Section 5: Lifting to Type u and assembling the disproof
-- ============================================================

section DisproofAssembly

universe u

abbrev Fᵤ := ULift.{u} F₀
abbrev Kᵤ := ULift.{u} K₀

noncomputable instance instAlgebra_Fᵤ_Kᵤ : Algebra Fᵤ.{u} Kᵤ.{u} where
  algebraMap := ((ULift.ringEquiv (R := K₀)).symm.toRingHom.comp (algebraMap F₀ K₀)).comp
    (ULift.ringEquiv (R := F₀)).toRingHom
  smul := (· • ·)
  commutes' r x := ULift.down_injective (mul_comm _ _)
  smul_def' r x := ULift.down_injective (Algebra.smul_def r.down x.down)

lemma algebraMap_Fᵤ_Kᵤ (x : Fᵤ.{u}) :
    algebraMap Fᵤ.{u} Kᵤ.{u} x = ULift.up (algebraMap F₀ K₀ x.down) := rfl

noncomputable def Yᵤ : Kᵤ.{u} := ULift.up Y

noncomputable def c₀ᵤ : Kᵤ.{u} →+ Fᵤ.{u} where
  toFun x := ULift.up (c₀ x.down)
  map_zero' := by simp [c₀_zero]; rfl
  map_add' x y := by simp [c₀_add]; rfl

noncomputable def c₁ᵤ : Kᵤ.{u} →+ Fᵤ.{u} where
  toFun x := ULift.up (c₁ x.down)
  map_zero' := by simp [c₁_zero]; rfl
  map_add' x y := by simp [c₁_add]; rfl

noncomputable def c₂ᵤ : Kᵤ.{u} →+ Fᵤ.{u} where
  toFun x := ULift.up (c₂ x.down)
  map_zero' := by simp [c₂_zero]; rfl
  map_add' x y := by simp [c₂_add]; rfl

lemma Kᵤ_decomp (x : Kᵤ.{u}) :
    x = algebraMap Fᵤ.{u} Kᵤ.{u} (c₀ᵤ x) * 1 +
      algebraMap Fᵤ.{u} Kᵤ.{u} (c₁ᵤ x) * Yᵤ +
      algebraMap Fᵤ.{u} Kᵤ.{u} (c₂ᵤ x) * Yᵤ ^ 2 := by
  apply ULift.down_injective
  simpa [algebraMap_Fᵤ_Kᵤ, c₀ᵤ, c₁ᵤ, c₂ᵤ, Yᵤ] using K₀_decomp x.down

noncomputable def basis_Fᵤ_Kᵤ : Module.Basis (Fin 3) Fᵤ.{u} Kᵤ.{u} :=
  Module.Basis.ofEquivFun
    { toFun := fun x i => match i with | ⟨0, _⟩ => c₀ᵤ x | ⟨1, _⟩ => c₁ᵤ x | ⟨2, _⟩ => c₂ᵤ x
      invFun := fun f => algebraMap Fᵤ.{u} Kᵤ.{u} (f 0) + algebraMap Fᵤ.{u} Kᵤ.{u} (f 1) * Yᵤ +
        algebraMap Fᵤ.{u} Kᵤ.{u} (f 2) * Yᵤ ^ 2
      left_inv := fun x => by simpa [mul_one] using (Kᵤ_decomp x).symm
      right_inv := fun f => by
        ext i
        have h0 := c_algebraMap (f 0).down
        have hcY := c_Y
        have hcY2 := c_Y_sq
        have hmul1 : ∀ a : F₀, c₀ (algebraMap F₀ K₀ a * Y) = 0 ∧
            c₁ (algebraMap F₀ K₀ a * Y) = a ∧ c₂ (algebraMap F₀ K₀ a * Y) = 0 := fun a => by
          rw [← Algebra.smul_def]
          exact ⟨by simp [c₀, map_smul, show (pbK₀.basis.repr Y) _ = 0 from hcY.1],
            by simp [c₁, map_smul, show (pbK₀.basis.repr Y) _ = 1 from hcY.2.1],
            by simp [c₂, map_smul, show (pbK₀.basis.repr Y) _ = 0 from hcY.2.2]⟩
        have hmul2 : ∀ a : F₀, c₀ (algebraMap F₀ K₀ a * Y ^ 2) = 0 ∧
            c₁ (algebraMap F₀ K₀ a * Y ^ 2) = 0 ∧ c₂ (algebraMap F₀ K₀ a * Y ^ 2) = a := fun a => by
          rw [← Algebra.smul_def]
          exact ⟨by simp [c₀, map_smul, show (pbK₀.basis.repr (Y ^ 2)) _ = 0 from hcY2.1],
            by simp [c₁, map_smul, show (pbK₀.basis.repr (Y ^ 2)) _ = 0 from hcY2.2.1],
            by simp [c₂, map_smul, show (pbK₀.basis.repr (Y ^ 2)) _ = 1 from hcY2.2.2]⟩
        fin_cases i
        · change c₀ (algebraMap F₀ K₀ (f 0).down + algebraMap F₀ K₀ (f 1).down * Y +
            algebraMap F₀ K₀ (f 2).down * Y ^ 2) = (f 0).down
          rw [c₀_add, c₀_add, h0.1, (hmul1 _).1, (hmul2 _).1, add_zero, add_zero]
        · change c₁ (algebraMap F₀ K₀ (f 0).down + algebraMap F₀ K₀ (f 1).down * Y +
            algebraMap F₀ K₀ (f 2).down * Y ^ 2) = (f 1).down
          rw [c₁_add, c₁_add, h0.2.1, (hmul1 _).2.1, (hmul2 _).2.1, zero_add, add_zero]
        · change c₂ (algebraMap F₀ K₀ (f 0).down + algebraMap F₀ K₀ (f 1).down * Y +
            algebraMap F₀ K₀ (f 2).down * Y ^ 2) = (f 2).down
          rw [c₂_add, c₂_add, h0.2.2, (hmul1 _).2.2, (hmul2 _).2.2, zero_add, zero_add]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [c₀ᵤ, c₁ᵤ, c₂ᵤ, c₀_add, c₁_add, c₂_add]
      map_smul' := fun r x => by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases i <;> dsimp only
        · change c₀ (r.down • x.down) = r.down * c₀ x.down
          simp [c₀]
        · change c₁ (r.down • x.down) = r.down * c₁ x.down
          simp [c₁]
        · change c₂ (r.down • x.down) = r.down * c₂ x.down
          simp [c₂] }

instance instFiniteDimensional_Fᵤ_Kᵤ : FiniteDimensional Fᵤ.{u} Kᵤ.{u} :=
  Module.Finite.of_basis basis_Fᵤ_Kᵤ

lemma finrank_Fᵤ_Kᵤ : Module.finrank Fᵤ.{u} Kᵤ.{u} = 3 := by
  rw [Module.finrank_eq_card_basis basis_Fᵤ_Kᵤ, Fintype.card_fin]

noncomputable def galEquiv_Kᵤ : (Kᵤ.{u} ≃ₐ[Fᵤ.{u}] Kᵤ.{u}) ≃* (K₀ ≃ₐ[F₀] K₀) where
  toFun τ :=
    { (ULift.ringEquiv (R := K₀)).symm.trans (τ.toRingEquiv.trans (ULift.ringEquiv (R := K₀))) with
      commutes' := fun a => by
        change (τ (ULift.up (algebraMap F₀ K₀ a))).down = algebraMap F₀ K₀ a
        have := τ.commutes (ULift.up a)
        exact congr_arg ULift.down this }
  invFun τ :=
    { (ULift.ringEquiv (R := K₀)).trans (τ.toRingEquiv.trans (ULift.ringEquiv (R := K₀)).symm) with
      commutes' := fun a => by
        apply ULift.down_injective
        exact τ.commutes a.down }
  left_inv τ := by ext x; rfl
  right_inv τ := by ext x; rfl
  map_mul' τ1 τ2 := by ext x; rfl

instance instIsGalois_Fᵤ_Kᵤ : IsGalois Fᵤ.{u} Kᵤ.{u} :=
  IsGalois.of_card_aut_eq_finrank Fᵤ.{u} Kᵤ.{u} (by
    rw [Nat.card_congr galEquiv_Kᵤ.toEquiv, natCard_gal_K₀, finrank_Fᵤ_Kᵤ])

instance instIsCyclic_Fᵤ_Kᵤ : IsCyclic (Kᵤ.{u} ≃ₐ[Fᵤ.{u}] Kᵤ.{u}) :=
  isCyclic_of_surjective galEquiv_Kᵤ.symm.toMonoidHom galEquiv_Kᵤ.symm.surjective

lemma globalWithoutRealPlaces_Fᵤ : OMA.S_mo_466255.GlobalWithoutRealPlaces Fᵤ.{u} := by
  right
  refine ⟨2, Nat.prime_two, (ULift.ringEquiv (R := F₀)).symm.toRingHom.toAlgebra, ?_⟩
  letI : Algebra (RatFunc (ZMod 2)) Fᵤ.{u} := (ULift.ringEquiv (R := F₀)).symm.toRingHom.toAlgebra
  let b : Module.Basis (Fin 1) (RatFunc (ZMod 2)) Fᵤ.{u} :=
    Module.Basis.ofEquivFun
      { toFun := fun x _ => x.down
        invFun := fun f => ULift.up (f 0)
        left_inv := fun x => rfl
        right_inv := fun f => by ext i; fin_cases i; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_basis b

noncomputable def vF₁ᵤ : OMA.S_mo_466255.DiscreteValuation Fᵤ.{u} :=
  v₁.comap (ULift.ringEquiv (R := F₀)).toRingHom
noncomputable def vF₂ᵤ : OMA.S_mo_466255.DiscreteValuation Fᵤ.{u} :=
  v₂.comap (ULift.ringEquiv (R := F₀)).toRingHom
noncomputable def vK₁ᵤ : OMA.S_mo_466255.DiscreteValuation Kᵤ.{u} :=
  vK₁.comap (ULift.ringEquiv (R := K₀)).toRingHom
noncomputable def vK₂ᵤ : OMA.S_mo_466255.DiscreteValuation Kᵤ.{u} :=
  vK₂.comap (ULift.ringEquiv (R := K₀)).toRingHom

lemma vF₁ᵤ_surj : Function.Surjective vF₁ᵤ :=
  v₁_surjective.comp (ULift.ringEquiv (R := F₀)).surjective

lemma vF₂ᵤ_surj : Function.Surjective vF₂ᵤ :=
  v₂_surjective.comp (ULift.ringEquiv (R := F₀)).surjective

lemma vK₁ᵤ_surj : Function.Surjective vK₁ᵤ :=
  vK₁_surjective.comp (ULift.ringEquiv (R := K₀)).surjective

lemma vK₂ᵤ_surj : Function.Surjective vK₂ᵤ :=
  vK₂_surjective.comp (ULift.ringEquiv (R := K₀)).surjective

lemma vK₁ᵤ_gal (τ : Kᵤ.{u} ≃ₐ[Fᵤ.{u}] Kᵤ.{u}) : vK₁ᵤ.comap τ.toRingHom = vK₁ᵤ := by
  ext x
  have h := congr_arg (fun v => v x.down) (vK₁_gal (galEquiv_Kᵤ τ))
  exact h

lemma vK₂ᵤ_gal (τ : Kᵤ.{u} ≃ₐ[Fᵤ.{u}] Kᵤ.{u}) : vK₂ᵤ.comap τ.toRingHom = vK₂ᵤ := by
  ext x
  have h := congr_arg (fun v => v x.down) (vK₂_gal (galEquiv_Kᵤ τ))
  exact h

-- Helper: endow vF.Completion with NontriviallyNormedField + IsUltrametricDist + CompleteSpace + norm = 2^k!
noncomputable def completionRankOne {F : Type u} [Field F]
    (v : OMA.S_mo_466255.DiscreteValuation F) (unif : F) (hunif : v unif = WithZero.exp (-1)) :
    Valuation.RankOne (Valued.v (R := v.Completion)) where
  hom' := (WithZeroMulInt.toNNReal (e := (2 : NNReal)) (by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (e := (2 : NNReal)) (by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨(WithVal.equiv v).symm unif, ?_, ?_⟩
    · rw [Valued.valuedCompletion_apply]
      change v unif ≠ 0
      rw [hunif]; exact WithZero.exp_ne_zero
    · rw [Valued.valuedCompletion_apply]
      change v unif ≠ 1
      rw [hunif, ← WithZero.exp_zero, ne_eq, WithZero.exp_inj]
      decide

lemma completion_norm_eq_zpow {F : Type u} [Field F]
    (v : OMA.S_mo_466255.DiscreteValuation F) (unif : F) (hunif : v unif = WithZero.exp (-1)) :
    let _ : Valuation.RankOne (Valued.v (R := v.Completion)) := completionRankOne v unif hunif
    let _ : NormedField v.Completion := Valued.toNormedField v.Completion (WithZero (Multiplicative ℤ))
    (∀ x : v.Completion, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k) ∧
    (∀ a : F, ∀ k : ℤ, v a = WithZero.exp k →
      ‖((UniformSpace.Completion.coeRingHom : WithVal v →+* v.Completion) ((WithVal.equiv v).symm a))‖ = (2 : ℝ) ^ k) ∧
    (∀ x : v.Completion, ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1) ∧
    (∀ x : v.Completion, ‖x‖ < 1 ↔ Valued.v x < 1) := by
  let _ : Valuation.RankOne (Valued.v (R := v.Completion)) := completionRankOne v unif hunif
  let _ : NormedField v.Completion := Valued.toNormedField v.Completion (WithZero (Multiplicative ℤ))
  have hnorm_of_exp : ∀ (x : v.Completion) (k : ℤ), Valued.v x = WithZero.exp k → ‖x‖ = (2 : ℝ) ^ k := by
    intro x k hk
    change ((WithZeroMulInt.toNNReal (e := (2 : NNReal)) (by norm_num)
      (MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict x)) : NNReal) : ℝ) = (2 : ℝ) ^ k
    rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
    change ((WithZeroMulInt.toNNReal (e := (2 : NNReal)) (by norm_num) (Valued.v x) : NNReal) : ℝ) = (2 : ℝ) ^ k
    rw [hk]
    change ((if hx : (WithZero.exp k : WithZero (Multiplicative ℤ)) = 0 then (0 : NNReal)
      else (2 : NNReal) ^ Multiplicative.toAdd (WithZero.unzero hx)) : ℝ) = (2 : ℝ) ^ k
    simp [WithZero.exp]
  refine ⟨fun x hx => ?_, fun a k ha => ?_, fun x => ?_, fun x => ?_⟩
  · have hv0 : Valued.v x ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
    rcases eq_zero_or_exp (Valued.v x) with h0 | ⟨k, hk⟩
    · exact absurd h0 hv0
    · exact ⟨k, hnorm_of_exp x k hk⟩
  · apply hnorm_of_exp
    change Valued.v ((WithVal.toVal v a : WithVal v) : v.Completion) = WithZero.exp k
    rw [Valued.valuedCompletion_apply]
    exact ha
  · rcases eq_zero_or_exp (Valued.v x) with h0 | ⟨k, hk⟩
    · have hx0 : x = 0 := (Valuation.zero_iff _).mp h0
      simp [hx0, h0]
    · rw [hnorm_of_exp x k hk, hk, ← WithZero.exp_zero, WithZero.exp_le_exp]
      constructor
      · intro h
        by_contra hgt; push Not at hgt
        have : (1 : ℝ) < (2 : ℝ) ^ k := by
          rw [← zpow_zero (2 : ℝ)]
          exact zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2) hgt
        linarith
      · intro hle
        rw [← zpow_zero (2 : ℝ)]
        exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone hle
  · rcases eq_zero_or_exp (Valued.v x) with h0 | ⟨k, hk⟩
    · have hx0 : x = 0 := (Valuation.zero_iff _).mp h0
      simp [hx0, h0]
    · rw [hnorm_of_exp x k hk, hk, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      constructor
      · intro h
        by_contra hge; push Not at hge
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
          rw [← zpow_zero (2 : ℝ)]
          exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone hge
        linarith
      · intro hlt
        rw [← zpow_zero (2 : ℝ)]
        exact zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2) hlt

-- Helper: from HasFullLocalDegree on K at vK, build IsField (vF.Completion ⊗[F] L)!
lemma isField_tensor_of_hasFullLocalDegree
    {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (vF : OMA.S_mo_466255.DiscreteValuation F)
    (vK : OMA.S_mo_466255.DiscreteValuation K)
    (hfull : OMA.S_mo_466255.HasFullLocalDegree (L := L) vK)
    (eK :
      let _ : Algebra F vF.Completion :=
        ((UniformSpace.Completion.coeRingHom : WithVal vF →+* vF.Completion).comp
          (WithVal.equiv vF).symm.toRingHom).toAlgebra
      ∃ e : (K ⊗[F] vF.Completion) ≃+* vK.Completion,
        ∀ k : K, e (k ⊗ₜ[F] 1) =
          (UniformSpace.Completion.coeRingHom : WithVal vK →+* vK.Completion) ((WithVal.equiv vK).symm k)) :
    let _ : Algebra F vF.Completion :=
      ((UniformSpace.Completion.coeRingHom : WithVal vF →+* vF.Completion).comp
        (WithVal.equiv vF).symm.toRingHom).toAlgebra
    IsField (vF.Completion ⊗[F] L) := by
  let _ : Algebra F vF.Completion :=
    ((UniformSpace.Completion.coeRingHom : WithVal vF →+* vF.Completion).comp
      (WithVal.equiv vF).symm.toRingHom).toAlgebra
  let _ : Algebra K vK.Completion :=
    ((UniformSpace.Completion.coeRingHom : WithVal vK →+* vK.Completion).comp
      (WithVal.equiv vK).symm.toRingHom).toAlgebra
  obtain ⟨eRingK, heRingK⟩ := eK
  let eAlgK : K ⊗[F] vF.Completion ≃ₐ[K] vK.Completion :=
    { eRingK with
      commutes' := fun k => heRingK k }
  have h1 : L ⊗[K] (K ⊗[F] vF.Completion) ≃ₐ[K] L ⊗[K] vK.Completion :=
    Algebra.TensorProduct.congr AlgEquiv.refl eAlgK
  have h2 : L ⊗[K] (K ⊗[F] vF.Completion) ≃ₐ[K] L ⊗[F] vF.Completion :=
    Algebra.TensorProduct.cancelBaseChange F K K L vF.Completion
  have h3 : L ⊗[F] vF.Completion ≃ₐ[F] vF.Completion ⊗[F] L :=
    Algebra.TensorProduct.comm F L vF.Completion
  let eRing : (L ⊗[K] vK.Completion) ≃+* (vF.Completion ⊗[F] L) :=
    (h1.symm.toRingEquiv.trans h2.toRingEquiv).trans h3.toRingEquiv
  exact eRing.symm.toMulEquiv.isField hfull

-- Helper: from IsField (E ⊗[F] L), get Field instance, finrank E (E ⊗[F] L) = finrank F L,
-- and an iso Gal(L/F) ≃* Gal((E ⊗[F] L)/E)!
lemma tensor_galois_of_isField {F L E : Type u} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [FiniteDimensional F L] [IsGalois F L]
    (hf : IsField (E ⊗[F] L)) :
    let _ : Field (E ⊗[F] L) := hf.toField
    FiniteDimensional E (E ⊗[F] L) ∧
    Module.finrank E (E ⊗[F] L) = Module.finrank F L ∧
    IsGalois E (E ⊗[F] L) ∧
    Nonempty ((L ≃ₐ[F] L) ≃* ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L))) := by
  letI : Field (E ⊗[F] L) := hf.toField
  let bL := Module.finBasis F L
  haveI : FiniteDimensional E (E ⊗[F] L) := Module.Finite.of_basis (bL.baseChange E)
  have hfin : Module.finrank E (E ⊗[F] L) = Module.finrank F L := by
    rw [Module.finrank_eq_card_basis (bL.baseChange E), Fintype.card_fin]
  let liftAut : (L ≃ₐ[F] L) →* ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L)) :=
    { toFun := fun σ =>
        let e : (E ⊗[F] L) ≃ₐ[F] (E ⊗[F] L) := Algebra.TensorProduct.congr AlgEquiv.refl σ
        { e.toRingEquiv with
          commutes' := fun r => by
            change e (r ⊗ₜ[F] 1) = r ⊗ₜ[F] 1
            simp [e] }
      map_one' := by
        ext x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Algebra.TensorProduct.congr]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
      map_mul' := fun σ τ => by
        ext x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Algebra.TensorProduct.congr]
        | add a b ha hb => rw [map_add, map_add, ha, hb] }
  have hlift_inj : Function.Injective liftAut := by
    intro σ τ h
    ext x
    have htmul : (1 : E) ⊗ₜ[F] (σ x) = (1 : E) ⊗ₜ[F] (τ x) := by
      have := AlgEquiv.congr_fun h ((1 : E) ⊗ₜ[F] x)
      simpa [liftAut] using this
    exact (Algebra.TensorProduct.includeRight (R := F) (A := E) (B := L) |>.injective) htmul
  haveI : Finite ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L)) := inferInstance
  have hcard_le : Nat.card ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L)) ≤ Module.finrank E (E ⊗[F] L) := by
    have h1 : Nat.card ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L)) ≤ Nat.card ((E ⊗[F] L) →ₐ[E] (E ⊗[F] L)) :=
      Nat.card_le_card_of_injective (fun g : (E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L) => g.toAlgHom)
        AlgEquiv.coe_toAlgHom_injective
    have h2 : Nat.card ((E ⊗[F] L) →ₐ[E] (E ⊗[F] L)) ≤ Module.finrank E (E ⊗[F] L) :=
      card_algHom_le_finrank E (E ⊗[F] L) (E ⊗[F] L)
    exact h1.trans h2
  have hcard_ge : Module.finrank F L ≤ Nat.card ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L)) := by
    rw [← IsGalois.card_aut_eq_finrank F L]
    exact Nat.card_le_card_of_injective liftAut hlift_inj
  have hcard_eq : Nat.card ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L)) = Module.finrank E (E ⊗[F] L) := by
    omega
  haveI : IsGalois E (E ⊗[F] L) := IsGalois.of_card_aut_eq_finrank E (E ⊗[F] L) hcard_eq
  have hlift_bij : Function.Bijective liftAut := by
    refine ⟨hlift_inj, ?_⟩
    haveI : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
    haveI : Fintype ((E ⊗[F] L) ≃ₐ[E] (E ⊗[F] L)) := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card liftAut).mpr ⟨hlift_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank F L, hcard_eq, hfin]⟩ |>.2
  exact ⟨inferInstance, hfin, inferInstance, ⟨MulEquiv.ofBijective liftAut hlift_bij⟩⟩

lemma hcoord_b0 (a : Fᵤ.{u}) :
    c₀ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * 1) = a ∧
    c₁ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * 1) = 0 ∧
    c₂ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * 1) = 0 := by
  have h := c_algebraMap a.down
  refine ⟨ULift.down_injective ?_, ULift.down_injective ?_, ULift.down_injective ?_⟩
  · simpa [c₀ᵤ, algebraMap_Fᵤ_Kᵤ] using h.1
  · simpa [c₁ᵤ, algebraMap_Fᵤ_Kᵤ] using h.2.1
  · simpa [c₂ᵤ, algebraMap_Fᵤ_Kᵤ] using h.2.2

lemma hcoord_b1 (a : Fᵤ.{u}) :
    c₀ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * Yᵤ) = 0 ∧
    c₁ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * Yᵤ) = a ∧
    c₂ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * Yᵤ) = 0 := by
  refine ⟨ULift.down_injective ?_, ULift.down_injective ?_, ULift.down_injective ?_⟩
  · change c₀ (algebraMap F₀ K₀ a.down * Y) = 0
    rw [← Algebra.smul_def, c₀, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change a.down * c₀ Y = 0; rw [c_Y.1, mul_zero]
  · change c₁ (algebraMap F₀ K₀ a.down * Y) = a.down
    rw [← Algebra.smul_def, c₁, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change a.down * c₁ Y = a.down; rw [c_Y.2.1, mul_one]
  · change c₂ (algebraMap F₀ K₀ a.down * Y) = 0
    rw [← Algebra.smul_def, c₂, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change a.down * c₂ Y = 0; rw [c_Y.2.2, mul_zero]

lemma hcoord_b2 (a : Fᵤ.{u}) :
    c₀ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * Yᵤ ^ 2) = 0 ∧
    c₁ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * Yᵤ ^ 2) = 0 ∧
    c₂ᵤ (algebraMap Fᵤ.{u} Kᵤ.{u} a * Yᵤ ^ 2) = a := by
  refine ⟨ULift.down_injective ?_, ULift.down_injective ?_, ULift.down_injective ?_⟩
  · change c₀ (algebraMap F₀ K₀ a.down * Y ^ 2) = 0
    rw [← Algebra.smul_def, c₀, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change a.down * c₀ (Y ^ 2) = 0; rw [c_Y_sq.1, mul_zero]
  · change c₁ (algebraMap F₀ K₀ a.down * Y ^ 2) = 0
    rw [← Algebra.smul_def, c₁, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change a.down * c₁ (Y ^ 2) = 0; rw [c_Y_sq.2.1, mul_zero]
  · change c₂ (algebraMap F₀ K₀ a.down * Y ^ 2) = a.down
    rw [← Algebra.smul_def, c₂, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change a.down * c₂ (Y ^ 2) = a.down; rw [c_Y_sq.2.2, mul_one]

-- PART 1: Analyze at v₁ (residue field F₂, q = 2) -> Gal(L/F) ≅ C₉!
lemma gal_L_isCyclic_from_v1
    {L : Type u} [Field L] [Algebra Fᵤ.{u} L] [Algebra Kᵤ.{u} L] [IsScalarTower Fᵤ.{u} Kᵤ.{u} L]
    [FiniteDimensional Fᵤ.{u} L] [IsGalois Fᵤ.{u} L]
    (hDegFL9 : Module.finrank Fᵤ.{u} L = 9)
    (hfull1 : OMA.S_mo_466255.HasFullLocalDegree (L := L) vK₁ᵤ) :
    IsCyclic (L ≃ₐ[Fᵤ.{u}] L) := by
  classical
  let E₁ := vF₁ᵤ.Completion
  let embE₁ : Fᵤ.{u} →+* E₁ :=
    (UniformSpace.Completion.coeRingHom : WithVal vF₁ᵤ →+* E₁).comp
      (WithVal.equiv vF₁ᵤ).symm.toRingHom
  let _ : Algebra Fᵤ.{u} E₁ := embE₁.toAlgebra
  have heK₁ := tensorCompletionEquiv vF₁ᵤ vK₁ᵤ vF₁ᵤ_surj vK₁ᵤ_surj 1 Yᵤ (Yᵤ ^ 2) c₀ᵤ c₁ᵤ c₂ᵤ Kᵤ_decomp
    hcoord_b0 hcoord_b1 hcoord_b2 1 (by decide)
    (fun a => by
      change max (v₁ (c₀ (algebraMap F₀ K₀ a.down))) (max (v₁ (c₁ (algebraMap F₀ K₀ a.down)))
        (v₁ (c₂ (algebraMap F₀ K₀ a.down)))) = v₁ a.down ^ 1
      have h := c_algebraMap a.down
      rw [h.1, h.2.1, h.2.2, map_zero, max_self, max_eq_left zero_le, pow_one])
    0 0 0
    (fun x => by
      change v₁ (c₀ x.down) ^ 1 * WithZero.exp 0 ≤ max (v₁ (c₀ x.down)) (max (v₁ (c₁ x.down)) (v₁ (c₂ x.down)))
      rw [pow_one, WithZero.exp_zero, mul_one]; exact le_max_left _ _)
    (fun x => by
      change v₁ (c₁ x.down) ^ 1 * WithZero.exp 0 ≤ max (v₁ (c₀ x.down)) (max (v₁ (c₁ x.down)) (v₁ (c₂ x.down)))
      rw [pow_one, WithZero.exp_zero, mul_one]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    (fun x => by
      change v₁ (c₂ x.down) ^ 1 * WithZero.exp 0 ≤ max (v₁ (c₀ x.down)) (max (v₁ (c₁ x.down)) (v₁ (c₂ x.down)))
      rw [pow_one, WithZero.exp_zero, mul_one]; exact le_trans (le_max_right _ _) (le_max_right _ _))
  have hfM₁ : IsField (E₁ ⊗[Fᵤ.{u}] L) :=
    isField_tensor_of_hasFullLocalDegree vF₁ᵤ vK₁ᵤ hfull1 heK₁
  let _ : Field (E₁ ⊗[Fᵤ.{u}] L) := hfM₁.toField
  obtain ⟨hFinM₁, hDegM₁, hGalM₁, ⟨eGal₁⟩⟩ := tensor_galois_of_isField hfM₁
  have _ := hFinM₁; have _ := hGalM₁
  let _ : Valuation.RankOne (Valued.v (R := E₁)) := completionRankOne vF₁ᵤ (ULift.up t₀) v₁_t₀
  let _ : NormedField E₁ := Valued.toNormedField E₁ (WithZero (Multiplicative ℤ))
  have _ : IsUltrametricDist E₁ := Valued.instIsUltrametricDist E₁ (WithZero (Multiplicative ℤ))
  have hnorm₁ := completion_norm_eq_zpow vF₁ᵤ (ULift.up t₀) v₁_t₀
  have hunif₁ : ‖embE₁ (ULift.up t₀)‖ = (2 : ℝ) ^ (-1 : ℤ) := hnorm₁.2.1 (ULift.up t₀) (-1) v₁_t₀
  let _ : NontriviallyNormedField E₁ :=
    { (inferInstance : NormedField E₁) with
      non_trivial := ⟨(embE₁ (ULift.up t₀))⁻¹, by rw [norm_inv, hunif₁]; norm_num⟩ }
  have _ : CharP E₁ 2 := by
    have h2E : (2 : E₁) = 0 := by
      rw [← map_ofNat embE₁ 2]
      have : (2 : Fᵤ.{u}) = 0 := ULift.down_injective two_eq_zero_F₀
      rw [this, map_zero]
    exact (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr h2E
  have hresE₁ : ∃ S₁ : Finset E₁, S₁.card = 2 ∧
      (∀ s ∈ S₁, ‖s‖ ≤ 1) ∧
      (∀ s ∈ S₁, ∀ t ∈ S₁, s ≠ t → ‖s - t‖ = 1) ∧
      (∀ x : E₁, ‖x‖ ≤ 1 → ∃ s ∈ S₁, ‖x - s‖ < 1) := by
    refine ⟨{0, 1}, by simp, ?_, ?_, ?_⟩
    · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp
    · intro s hs t ht hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all
    · intro x hx
      have hd : DenseRange (UniformSpace.Completion.coe' : WithVal vF₁ᵤ → E₁) :=
        UniformSpace.Completion.denseRange_coe
      obtain ⟨_, ⟨y, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp (hd x) 1 zero_lt_one
      have hy_lt : ‖x - (y : E₁)‖ < 1 := by rwa [dist_eq_norm] at hy_dist
      have hy_le : ‖(y : E₁)‖ ≤ 1 := by
        have : (y : E₁) = x + -(x - (y : E₁)) := by ring
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max x (-(x - (y : E₁)))).trans
          (by rw [norm_neg]; exact max_le hx hy_lt.le)
      have hvy_le : v₁ y.ofVal.down ≤ 1 := by
        have := (hnorm₁.2.2.1 (y : E₁)).mp hy_le
        rwa [Valued.valuedCompletion_apply] at this
      rcases v₁_res_trichotomy y.ofVal.down hvy_le with h0 | h1
      · refine ⟨0, by simp, ?_⟩
        have hy0 : ‖(y : E₁)‖ < 1 := by
          rw [hnorm₁.2.2.2, Valued.valuedCompletion_apply]; exact h0
        rw [sub_zero]
        have : x = (x - (y : E₁)) + (y : E₁) := by ring
        rw [this]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy_lt hy0)
      · refine ⟨1, by simp, ?_⟩
        have hy1 : ‖(y : E₁) - 1‖ < 1 := by
          have h1' : (y : E₁) - 1 = ((WithVal.toVal vF₁ᵤ (y.ofVal - 1) : WithVal vF₁ᵤ) : E₁) := by
            rw [WithVal.toVal_sub, UniformSpace.Completion.coe_sub]; rfl
          rw [h1', hnorm₁.2.2.2, Valued.valuedCompletion_apply]
          exact h1
        have : x - 1 = (x - (y : E₁)) + ((y : E₁) - 1) := by ring
        rw [this]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy_lt hy1)
  obtain ⟨e1, f1, I1, hI1_norm, he1, hf1, hef1, _, _, _, hcyc1, hcardQ1, hI1_dvd, _⟩ :=
    local_galois_analysis (E := E₁) (M := E₁ ⊗[Fᵤ.{u}] L) (by rw [hDegM₁, hDegFL9])
      hnorm₁.1 ⟨embE₁ (ULift.up t₀), hunif₁⟩ 2 (by decide) hresE₁
  have hmul1 : f1 * Nat.card I1 = 9 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup I1
    rw [IsGalois.card_aut_eq_finrank E₁ (E₁ ⊗[Fᵤ.{u}] L), hDegM₁, hDegFL9, hcardQ1] at h
    exact h.symm
  have hI1_eq1 : Nat.card I1 = 1 := by
    have hf1_cases : f1 = 1 ∨ f1 = 3 ∨ f1 = 9 := by
      have hd : f1 ∣ 9 := ⟨Nat.card I1, hmul1.symm⟩
      have hle : f1 ≤ 9 := Nat.le_of_dvd (by decide) hd
      interval_cases f1
      · left; rfl
      · exfalso; norm_num at hd
      · right; left; rfl
      · exfalso; norm_num at hd
      · exfalso; norm_num at hd
      · exfalso; norm_num at hd
      · exfalso; norm_num at hd
      · exfalso; norm_num at hd
      · right; right; rfl
    rcases hf1_cases with rfl | rfl | rfl
    · have : Nat.card I1 = 9 := by omega
      rw [this] at hI1_dvd; norm_num at hI1_dvd
    · have : Nat.card I1 = 3 := by omega
      rw [this] at hI1_dvd; norm_num at hI1_dvd
    · omega
  have _ : Subsingleton I1 := (Nat.card_eq_one_iff_unique.mp hI1_eq1).1
  have hI1_bot : I1 = ⊥ := by
    ext g; simp only [Subgroup.mem_bot]
    constructor
    · intro hg; exact congr_arg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : I1) 1)
    · rintro rfl; exact I1.one_mem
  have hcycM1 : IsCyclic ((E₁ ⊗[Fᵤ.{u}] L) ≃ₐ[E₁] (E₁ ⊗[Fᵤ.{u}] L)) := by
    let eq1 : ((E₁ ⊗[Fᵤ.{u}] L) ≃ₐ[E₁] (E₁ ⊗[Fᵤ.{u}] L)) ≃*
        (((E₁ ⊗[Fᵤ.{u}] L) ≃ₐ[E₁] (E₁ ⊗[Fᵤ.{u}] L)) ⧸ I1) :=
      (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hI1_bot.symm)
    exact isCyclic_of_surjective eq1.symm.toMonoidHom eq1.symm.surjective
  exact isCyclic_of_surjective eGal₁.symm.toMonoidHom eGal₁.symm.surjective

-- Helper: residue field of vF₂ᵤ.Completion has size 4 ({0, 1, t, t+1})
lemma resE₂_card_four :
    let _ : Valuation.RankOne (Valued.v (R := vF₂ᵤ.{u}.Completion)) :=
      completionRankOne vF₂ᵤ.{u} (ULift.up pi₀) v₂_pi₀
    let _ : NormedField vF₂ᵤ.{u}.Completion :=
      Valued.toNormedField vF₂ᵤ.{u}.Completion (WithZero (Multiplicative ℤ))
    ∃ S₂ : Finset vF₂ᵤ.{u}.Completion, S₂.card = 4 ∧
      (∀ s ∈ S₂, ‖s‖ ≤ 1) ∧
      (∀ s ∈ S₂, ∀ t ∈ S₂, s ≠ t → ‖s - t‖ = 1) ∧
      (∀ x : vF₂ᵤ.{u}.Completion, ‖x‖ ≤ 1 → ∃ s ∈ S₂, ‖x - s‖ < 1) := by
  classical
  let E₂ := vF₂ᵤ.{u}.Completion
  let embE₂ : Fᵤ.{u} →+* E₂ :=
    (UniformSpace.Completion.coeRingHom : WithVal vF₂ᵤ.{u} →+* E₂).comp
      (WithVal.equiv vF₂ᵤ.{u}).symm.toRingHom
  let _ : Valuation.RankOne (Valued.v (R := E₂)) := completionRankOne vF₂ᵤ.{u} (ULift.up pi₀) v₂_pi₀
  let _ : NormedField E₂ := Valued.toNormedField E₂ (WithZero (Multiplicative ℤ))
  have _ : IsUltrametricDist E₂ := Valued.instIsUltrametricDist E₂ (WithZero (Multiplicative ℤ))
  have hnorm₂ := completion_norm_eq_zpow vF₂ᵤ.{u} (ULift.up pi₀) v₂_pi₀
  have h2E : (2 : E₂) = 0 := by
    rw [← map_ofNat embE₂ 2]
    have : (2 : Fᵤ.{u}) = 0 := ULift.down_injective two_eq_zero_F₀
    rw [this, map_zero]
  let e0 : E₂ := 0
  let e1 : E₂ := 1
  let et : E₂ := embE₂ (ULift.up t₀)
  let et1 : E₂ := embE₂ (ULift.up (t₀ + 1))
  have ht_norm : ‖et‖ = 1 := by
    have h := hnorm₂.2.1 (ULift.up t₀) 0 (by change v₂ t₀ = WithZero.exp 0; rw [WithZero.exp_zero]; exact v₂_t₀)
    simpa [et, embE₂] using h
  have ht1_norm : ‖et1‖ = 1 := by
    have h := hnorm₂.2.1 (ULift.up (t₀ + 1)) 0
      (by change v₂ (t₀ + 1) = WithZero.exp 0; rw [WithZero.exp_zero]; exact v₂_t₀_add_one)
    simpa [et1, embE₂] using h
  have hnegE : ∀ z : E₂, -z = z := fun z => neg_eq_iff_add_eq_zero.mpr (by calc z + z = 2 * z := by ring
    _ = 0 := by rw [h2E, zero_mul])
  have het1_eq : et1 = et + 1 := by
    change embE₂ (ULift.up t₀ + 1) = embE₂ (ULift.up t₀) + 1
    rw [map_add, map_one]
  have hdist_all : ‖e0 - e1‖ = 1 ∧ ‖e0 - et‖ = 1 ∧ ‖e0 - et1‖ = 1 ∧
      ‖e1 - et‖ = 1 ∧ ‖e1 - et1‖ = 1 ∧ ‖et - et1‖ = 1 := by
    refine ⟨by simp [e0, e1], by simp [e0, ht_norm], by simp [e0, ht1_norm], ?_, ?_, ?_⟩
    · have : e1 - et = et1 := by rw [het1_eq, sub_eq_add_neg, hnegE]; simp [e1, add_comm]
      rw [this, ht1_norm]
    · have : e1 - et1 = et := by
        rw [het1_eq, sub_eq_add_neg, hnegE]; simp only [e1]
        calc 1 + (et + 1) = et + (1 + 1) := by ring
          _ = et + 2 := by norm_num
          _ = et := by rw [h2E, add_zero]
      rw [this, ht_norm]
    · have : et - et1 = 1 := by
        rw [het1_eq, sub_eq_add_neg, hnegE]
        calc et + (et + 1) = 2 * et + 1 := by ring
          _ = 1 := by rw [h2E, zero_mul, zero_add]
      rw [this, norm_one]
  have hne01 : e0 ≠ e1 := fun h => by rw [h, sub_self, norm_zero] at hdist_all; exact zero_ne_one hdist_all.1
  have hne0t : e0 ≠ et := fun h => by rw [h, sub_self, norm_zero] at hdist_all; exact zero_ne_one hdist_all.2.1
  have hne0t1 : e0 ≠ et1 := fun h => by rw [h, sub_self, norm_zero] at hdist_all; exact zero_ne_one hdist_all.2.2.1
  have hne1t : e1 ≠ et := fun h => by rw [h, sub_self, norm_zero] at hdist_all; exact zero_ne_one hdist_all.2.2.2.1
  have hne1t1 : e1 ≠ et1 := fun h => by rw [h, sub_self, norm_zero] at hdist_all; exact zero_ne_one hdist_all.2.2.2.2.1
  have hnett1 : et ≠ et1 := fun h => by rw [h, sub_self, norm_zero] at hdist_all; exact zero_ne_one hdist_all.2.2.2.2.2
  refine ⟨{e0, e1, et, et1}, by simp [hne01, hne0t, hne0t1, hne1t, hne1t1, hnett1], ?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp [e0]
    · simp [e1]
    · exact ht_norm.le
    · exact ht1_norm.le
  · intro s hs t ht hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hdist_all.1
    · exact hdist_all.2.1
    · exact hdist_all.2.2.1
    · rw [norm_sub_rev]; exact hdist_all.1
    · exact absurd rfl hne
    · exact hdist_all.2.2.2.1
    · exact hdist_all.2.2.2.2.1
    · rw [norm_sub_rev]; exact hdist_all.2.1
    · rw [norm_sub_rev]; exact hdist_all.2.2.2.1
    · exact absurd rfl hne
    · exact hdist_all.2.2.2.2.2
    · rw [norm_sub_rev]; exact hdist_all.2.2.1
    · rw [norm_sub_rev]; exact hdist_all.2.2.2.2.1
    · rw [norm_sub_rev]; exact hdist_all.2.2.2.2.2
    · exact absurd rfl hne
  · intro x hx
    have hd : DenseRange (UniformSpace.Completion.coe' : WithVal vF₂ᵤ.{u} → E₂) :=
      UniformSpace.Completion.denseRange_coe
    obtain ⟨_, ⟨y, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp (hd x) 1 zero_lt_one
    have hy_lt : ‖x - (y : E₂)‖ < 1 := by rwa [dist_eq_norm] at hy_dist
    have hy_le : ‖(y : E₂)‖ ≤ 1 := by
      have : (y : E₂) = x + -(x - (y : E₂)) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max x (-(x - (y : E₂)))).trans
        (by rw [norm_neg]; exact max_le hx hy_lt.le)
    have hvy_le : v₂ y.ofVal.down ≤ 1 := by
      have := (hnorm₂.2.2.1 (y : E₂)).mp hy_le
      rwa [Valued.valuedCompletion_apply] at this
    have hclose : ∀ a : F₀, v₂ (y.ofVal.down - a) < 1 → ‖x - embE₂ (ULift.up a)‖ < 1 := by
      intro a ha
      have hya : ‖(y : E₂) - embE₂ (ULift.up a)‖ < 1 := by
        have heq : (y : E₂) - embE₂ (ULift.up a) =
            ((WithVal.toVal vF₂ᵤ.{u} (y.ofVal - ULift.up a) : WithVal vF₂ᵤ.{u}) : E₂) := by
          rw [WithVal.toVal_sub, UniformSpace.Completion.coe_sub]; rfl
        rw [heq, hnorm₂.2.2.2, Valued.valuedCompletion_apply]
        exact ha
      have : x - embE₂ (ULift.up a) = (x - (y : E₂)) + ((y : E₂) - embE₂ (ULift.up a)) := by ring
      rw [this]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy_lt hya)
    rcases v₂_res_quadchotomy y.ofVal.down hvy_le with h0 | h1 | ht | ht1
    · refine ⟨e0, by simp, ?_⟩
      have h := hclose 0 (by simpa using h0)
      have h0eq : embE₂ (ULift.up (0 : F₀)) = e0 := embE₂.map_zero
      rwa [h0eq] at h
    · refine ⟨e1, by simp, ?_⟩
      have h := hclose 1 h1
      have h1eq : embE₂ (ULift.up (1 : F₀)) = e1 := embE₂.map_one
      rwa [h1eq] at h
    · exact ⟨et, by simp, hclose t₀ ht⟩
    · exact ⟨et1, by simp, hclose (t₀ + 1) ht1⟩

-- Helper: a cyclic group of order 9 has a unique subgroup of order 3
lemma unique_subgroup_card_3_of_cyclic_9 {G : Type*} [Group G] [IsCyclic G]
    (hcardG : Nat.card G = 9) (H₁ H₂ : Subgroup G) (h1 : Nat.card H₁ = 3) (h2 : Nat.card H₂ = 3) :
    H₁ = H₂ := by
  have h_eq_ker3 : ∀ H : Subgroup G, Nat.card H = 3 → ∀ g : G, g ∈ H ↔ g ^ 3 = 1 := by
    intro H hH
    obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
    have hord_gen : orderOf gen = 9 := by
      rw [← hcardG, ← orderOf_eq_card_of_forall_mem_zpowers hgen]
    have _ : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have _ : Fintype H := Fintype.ofFinite H
    have hsub : ∀ g ∈ H, g ^ 3 = 1 := fun g hg => by
      have hord := orderOf_dvd_card (x := (⟨g, hg⟩ : H))
      rw [← Nat.card_eq_fintype_card, hH] at hord
      have hpow := orderOf_dvd_iff_pow_eq_one.mp hord
      exact congr_arg Subtype.val hpow
    have hgen3_mem : gen ^ 3 ∈ H := by
      have hnt : ∃ x ∈ H, x ≠ 1 := by
        by_contra hall; push Not at hall
        have hcard1 : Nat.card H = 1 :=
          Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩, ⟨1⟩⟩
        omega
      obtain ⟨x, hxH, hx1⟩ := hnt
      obtain ⟨k, rfl⟩ := hgen x
      dsimp only at hxH hx1
      have hx3 : (gen ^ k) ^ 3 = 1 := hsub _ hxH
      rw [← zpow_natCast, ← zpow_mul, orderOf_dvd_iff_zpow_eq_one.symm, hord_gen] at hx3
      have h3k : (3 : ℤ) ∣ k := by omega
      obtain ⟨m, rfl⟩ := h3k
      have hm_not3 : ¬ ((3 : ℤ) ∣ m) := by
        intro h3m
        obtain ⟨r, rfl⟩ := h3m
        apply hx1
        have : gen ^ (3 * (3 * r)) = (gen ^ (9 : ℕ)) ^ r := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
        rw [this, ← hord_gen, pow_orderOf_eq_one, one_zpow]
      have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
        have h1 := Int.emod_nonneg m (by decide : (3 : ℤ) ≠ 0)
        have h2 := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 3)
        have h0 : m % 3 ≠ 0 := fun h => hm_not3 (Int.dvd_of_emod_eq_zero h)
        omega
      have hpow_mod : gen ^ (3 * m) = gen ^ (3 * (m % 3)) := by
        have hdiv := Int.mul_ediv_add_emod m 3
        have heq : 3 * m = 9 * (m / 3) + 3 * (m % 3) := by linarith
        rw [heq, zpow_add, zpow_mul]
        have h9 : gen ^ (9 : ℤ) = 1 := by
          have := pow_orderOf_eq_one gen
          rw [hord_gen] at this; exact_mod_cast this
        rw [h9, one_zpow, one_mul]
      rw [hpow_mod] at hxH
      rcases hmod with hm1 | hm2
      · rw [hm1] at hxH; simpa using hxH
      · rw [hm2] at hxH
        have hsq : (gen ^ (6 : ℤ)) ^ (2 : ℕ) ∈ H := H.pow_mem hxH 2
        have h12 : (gen ^ (6 : ℤ)) ^ (2 : ℕ) = gen ^ (3 : ℕ) := by
          rw [← zpow_natCast, ← zpow_mul]
          have : (6 : ℤ) * ((2 : ℕ) : ℤ) = 9 + 3 := by decide
          rw [this, zpow_add]
          have h9 : gen ^ (9 : ℤ) = 1 := by
            have := pow_orderOf_eq_one gen
            rw [hord_gen] at this; exact_mod_cast this
          rw [h9, one_mul]; exact zpow_natCast gen 3
        rwa [h12] at hsq
    intro g
    refine ⟨hsub g, fun hg3 => ?_⟩
    obtain ⟨k, rfl⟩ := hgen g
    dsimp only at hg3 ⊢
    rw [← zpow_natCast, ← zpow_mul, orderOf_dvd_iff_zpow_eq_one.symm, hord_gen] at hg3
    have h3k : (3 : ℤ) ∣ k := by omega
    obtain ⟨m, rfl⟩ := h3k
    have : gen ^ (3 * m) = (gen ^ (3 : ℕ)) ^ m := by
      rw [← zpow_natCast, ← zpow_mul]; rfl
    rw [this]
    exact H.zpow_mem hgen3_mem m
  ext g
  rw [h_eq_ker3 H₁ h1 g, h_eq_ker3 H₂ h2 g]

-- Helper: for a root y of X^3 + u^2 X + u^2 with ‖u‖ = 2^(-1), ‖y‖ = 2^(-2/3) and [E(y):E] = 3
lemma v2_cubic_root_norm_and_deg
    {E M : Type u} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [Field M] [Algebra E M] [FiniteDimensional E M]
    (hval : ∀ x : E, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k)
    (u : E) (hu : ‖u‖ = (2 : ℝ) ^ (-1 : ℤ))
    (y : M) (hy_eq : y ^ 3 + algebraMap E M (u ^ 2) * y + algebraMap E M (u ^ 2) = 0) :
    let _ : NormedField M := spectralNorm.normedField E M
    ‖y‖ = (2 : ℝ) ^ (-(2 : ℝ) / 3) ∧ Module.finrank E (IntermediateField.adjoin E ({y} : Set M)) = 3 := by
  let _ : NormedField M := spectralNorm.normedField E M
  have hna₂ : IsNonarchimedean (fun x : M => ‖x‖) := isNonarchimedean_spectralNorm
  have h_ext₂ : ∀ x : E, ‖algebraMap E M x‖ = ‖x‖ := spectralNorm_extends
  have hy_norm : ‖y‖ = (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    set p2 := algebraMap E M (u ^ 2)
    have hp2_norm : ‖p2‖ = (2 : ℝ) ^ (-2 : ℤ) := by
      rw [h_ext₂, norm_pow, hu, ← zpow_natCast, ← zpow_mul]; norm_num
    have hy_lt1 : ‖y‖ < 1 := by
      by_contra hge
      push Not at hge
      have hlt1 : ‖p2 * y‖ < ‖y ^ 3‖ := by
        rw [norm_mul, norm_pow, hp2_norm]
        have : (2 : ℝ) ^ (-2 : ℤ) < 1 := by norm_num
        calc (2 : ℝ) ^ (-2 : ℤ) * ‖y‖ < 1 * ‖y‖ := mul_lt_mul_of_pos_right this (by linarith)
          _ = ‖y‖ := one_mul _
          _ ≤ ‖y‖ ^ 3 := by nlinarith [sq_nonneg ‖y‖]
      have hlt2 : ‖p2‖ < ‖y ^ 3‖ := by
        rw [norm_pow, hp2_norm]
        have : (2 : ℝ) ^ (-2 : ℤ) < 1 := by norm_num
        have : (1 : ℝ) ≤ ‖y‖ ^ 3 := by nlinarith [sq_nonneg ‖y‖]
        linarith
      have hlt12 : ‖p2 * y + p2‖ < ‖y ^ 3‖ := lt_of_le_of_lt (hna₂ _ _) (max_lt hlt1 hlt2)
      have heq : ‖y ^ 3 + (p2 * y + p2)‖ = ‖y ^ 3‖ := norm_add_eq_left_of_lt hna₂ hlt12
      rw [← add_assoc, hy_eq, norm_zero, norm_pow] at heq
      have : (1 : ℝ) ≤ ‖y‖ ^ 3 := by nlinarith [sq_nonneg ‖y‖]
      linarith
    have hlt_mid : ‖p2 * y‖ < ‖p2‖ := by
      rw [norm_mul]
      calc ‖p2‖ * ‖y‖ < ‖p2‖ * 1 := mul_lt_mul_of_pos_left hy_lt1 (by rw [hp2_norm]; positivity)
        _ = ‖p2‖ := mul_one _
    have hy3_eq : ‖y ^ 3‖ = ‖p2‖ := by
      by_contra hne
      have hsum : ‖y ^ 3 + p2‖ = max ‖y ^ 3‖ ‖p2‖ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [add_comm, norm_add_eq_left_of_lt hna₂ hlt, max_eq_right hlt.le]
        · rw [norm_add_eq_left_of_lt hna₂ hgt, max_eq_left hgt.le]
      have hlt' : ‖p2 * y‖ < ‖y ^ 3 + p2‖ := by
        rw [hsum]; exact lt_of_lt_of_le hlt_mid (le_max_right _ _)
      have htot : ‖(y ^ 3 + p2) + p2 * y‖ = ‖y ^ 3 + p2‖ := norm_add_eq_left_of_lt hna₂ hlt'
      have hre : (y ^ 3 + p2) + p2 * y = 0 := by linear_combination hy_eq
      rw [hre, norm_zero, hsum] at htot
      have hp2_pos : 0 < ‖p2‖ := by rw [hp2_norm]; positivity
      have : ‖p2‖ ≤ max ‖y ^ 3‖ ‖p2‖ := le_max_right _ _
      linarith
    rw [norm_pow, hp2_norm] at hy3_eq
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow3 : ‖y‖ ^ (3 : ℕ) = ((2 : ℝ) ^ (-(2 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [hy3_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
      congr 1; norm_num
    exact (pow_left_inj₀ (norm_nonneg y) hpos.le (by decide : 3 ≠ 0)).mp hpow3
  refine ⟨hy_norm, ?_⟩
  have hint : IsIntegral E y := Algebra.IsIntegral.isIntegral _
  rw [IntermediateField.adjoin.finrank hint]
  let Q : E[X] := Polynomial.X ^ 3 + Polynomial.C (u ^ 2) * Polynomial.X + Polynomial.C (u ^ 2)
  have hQ0 : aeval y Q = 0 := by
    simp only [Q, map_add, map_pow, map_mul, aeval_X, aeval_C]
    rw [← map_pow]
    exact hy_eq
  have hQ_monic : Q.Monic := by
    have h1 : (Polynomial.C (u ^ 2) * Polynomial.X + Polynomial.C (u ^ 2)).degree < (Polynomial.X ^ 3 : E[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · calc (Polynomial.C (u ^ 2) * Polynomial.X).degree
            ≤ (Polynomial.C (u ^ 2)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
          _ < 3 := by decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have : Q = Polynomial.X ^ 3 + (Polynomial.C (u ^ 2) * Polynomial.X + Polynomial.C (u ^ 2)) := by
      simp only [Q, add_assoc]
    rw [this]
    exact (Polynomial.monic_X_pow 3).add_of_left h1
  have hQ_deg : Q.natDegree = 3 := by
    have h1 : (Polynomial.C (u ^ 2) * Polynomial.X + Polynomial.C (u ^ 2)).natDegree < (Polynomial.X ^ 3 : E[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · calc (Polynomial.C (u ^ 2) * Polynomial.X).natDegree
            ≤ (Polynomial.C (u ^ 2)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
          _ < 3 := by decide
      · rw [Polynomial.natDegree_C]; decide
    have : Q = Polynomial.X ^ 3 + (Polynomial.C (u ^ 2) * Polynomial.X + Polynomial.C (u ^ 2)) := by
      simp only [Q, add_assoc]
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hle3 : (minpoly E y).natDegree ≤ 3 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd E y hQ0) hQ_monic.ne_zero).trans hQ_deg.le
  have hd_pos : 0 < (minpoly E y).natDegree := minpoly.natDegree_pos hint
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hy_norm
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne' hy_norm.symm
  have hsp : spectralNorm E M y = ‖(minpoly E y).coeff 0‖ ^ (1 / ((minpoly E y).natDegree : ℝ)) :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := E) (L := M) y
  obtain ⟨m, hm⟩ := hval _ (minpoly.coeff_zero_ne_zero hint hy0)
  have hpowd : ((2 : ℝ) ^ (-(2 : ℝ) / 3)) ^ (minpoly E y).natDegree = (2 : ℝ) ^ m := by
    rw [← hy_norm]
    change spectralNorm E M y ^ (minpoly E y).natDegree = (2 : ℝ) ^ m
    rw [hsp, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel (by positivity), Real.rpow_one, hm]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast] at hpowd
  have hinj := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective hpowd
  have hint' : -2 * ((minpoly E y).natDegree : ℤ) = 3 * m := by
    have : ((-2 * ((minpoly E y).natDegree : ℤ) : ℤ) : ℝ) = ((3 * m : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  omega

-- Helper: finrank K M = 3 when [M:E] = 9 and [K:E] = 3 (opaque fields)
lemma finrank_intermediate_3_of_9 {E M : Type u} [Field E] [Field M] [Algebra E M]
    (K : IntermediateField E M) (hM : Module.finrank E M = 9) (hK : Module.finrank E K = 3) :
    Module.finrank K M = 3 := by
  have h := Module.finrank_mul_finrank E K M
  rw [hK, hM] at h; omega

-- PART 2: Analyze at v₂ (residue field F₄, q = 4) -> CONTRADICTION!
lemma contradiction_at_v2
    {L : Type u} [Field L] [Algebra Fᵤ.{u} L] [Algebra Kᵤ.{u} L] [IsScalarTower Fᵤ.{u} Kᵤ.{u} L]
    [FiniteDimensional Fᵤ.{u} L] [IsGalois Fᵤ.{u} L]
    (hDegFL9 : Module.finrank Fᵤ.{u} L = 9)
    (hG_cyc : IsCyclic (L ≃ₐ[Fᵤ.{u}] L))
    (hfull2 : OMA.S_mo_466255.HasFullLocalDegree (L := L) vK₂ᵤ) :
    False := by
  classical
  let E₂ := vF₂ᵤ.Completion
  let embE₂ : Fᵤ.{u} →+* E₂ :=
    (UniformSpace.Completion.coeRingHom : WithVal vF₂ᵤ →+* E₂).comp
      (WithVal.equiv vF₂ᵤ).symm.toRingHom
  let _ : Algebra Fᵤ.{u} E₂ := embE₂.toAlgebra
  have heK₂ := tensorCompletionEquiv vF₂ᵤ vK₂ᵤ vF₂ᵤ_surj vK₂ᵤ_surj 1 Yᵤ (Yᵤ ^ 2) c₀ᵤ c₁ᵤ c₂ᵤ Kᵤ_decomp
    hcoord_b0 hcoord_b1 hcoord_b2 3 (by decide)
    (fun a => by
      change v₂ (normK₀ (algebraMap F₀ K₀ a.down)) = v₂ a.down ^ 3
      rw [v₂_normK₀]
      have h := c_algebraMap a.down
      rw [h.1, h.2.1, h.2.2, map_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, zero_mul,
        max_self, max_eq_left zero_le])
    0 (-2) (-4)
    (fun x => by
      change v₂ (c₀ x.down) ^ 3 * WithZero.exp 0 ≤ v₂ (normK₀ x.down)
      rw [WithZero.exp_zero, mul_one, v₂_normK₀]; exact le_max_left _ _)
    (fun x => by
      change v₂ (c₁ x.down) ^ 3 * WithZero.exp (-2) ≤ v₂ (normK₀ x.down)
      rw [v₂_normK₀]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    (fun x => by
      change v₂ (c₂ x.down) ^ 3 * WithZero.exp (-4) ≤ v₂ (normK₀ x.down)
      rw [v₂_normK₀]; exact le_trans (le_max_right _ _) (le_max_right _ _))
  have hfM₂ : IsField (E₂ ⊗[Fᵤ.{u}] L) :=
    isField_tensor_of_hasFullLocalDegree vF₂ᵤ vK₂ᵤ hfull2 heK₂
  let _ : Field (E₂ ⊗[Fᵤ.{u}] L) := hfM₂.toField
  obtain ⟨hFinM₂, hDegM₂, hGalM₂, ⟨eGal₂⟩⟩ := tensor_galois_of_isField hfM₂
  have _ := hFinM₂; have _ := hGalM₂
  let _ : Valuation.RankOne (Valued.v (R := E₂)) := completionRankOne vF₂ᵤ (ULift.up pi₀) v₂_pi₀
  let _ : NormedField E₂ := Valued.toNormedField E₂ (WithZero (Multiplicative ℤ))
  have _ : IsUltrametricDist E₂ := Valued.instIsUltrametricDist E₂ (WithZero (Multiplicative ℤ))
  have hnorm₂ := completion_norm_eq_zpow vF₂ᵤ (ULift.up pi₀) v₂_pi₀
  have hunif₂ : ‖embE₂ (ULift.up pi₀)‖ = (2 : ℝ) ^ (-1 : ℤ) := hnorm₂.2.1 (ULift.up pi₀) (-1) v₂_pi₀
  let _ : NontriviallyNormedField E₂ :=
    { (inferInstance : NormedField E₂) with
      non_trivial := ⟨(embE₂ (ULift.up pi₀))⁻¹, by rw [norm_inv, hunif₂]; norm_num⟩ }
  have _ : CharP E₂ 2 := by
    have h2E : (2 : E₂) = 0 := by
      rw [← map_ofNat embE₂ 2]
      have : (2 : Fᵤ.{u}) = 0 := ULift.down_injective two_eq_zero_F₀
      rw [this, map_zero]
    exact (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr h2E
  obtain ⟨e2, f2, I2, hI2_norm, he2, hf2, hef2, _, _, _, _, hcardQ2, hI2_dvd, hK_prop⟩ :=
    local_galois_analysis (E := E₂) (M := E₂ ⊗[Fᵤ.{u}] L) (by rw [hDegM₂, hDegFL9])
      hnorm₂.1 ⟨embE₂ (ULift.up pi₀), hunif₂⟩ 4 (by decide) resE₂_card_four.{u}
  let embKL : Kᵤ.{u} →ₐ[Fᵤ.{u}] (E₂ ⊗[Fᵤ.{u}] L) :=
    Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom Fᵤ.{u} Kᵤ.{u} L)
  let K₂ : IntermediateField E₂ (E₂ ⊗[Fᵤ.{u}] L) :=
    IntermediateField.adjoin E₂ {embKL Yᵤ}
  have hY3 : embKL Yᵤ ^ 3 + algebraMap E₂ (E₂ ⊗[Fᵤ.{u}] L) (embE₂ (ULift.up pi₀) ^ 2) * embKL Yᵤ +
      algebraMap E₂ (E₂ ⊗[Fᵤ.{u}] L) (embE₂ (ULift.up pi₀) ^ 2) = 0 := by
    have hY0 : Y ^ 3 + algebraMap F₀ K₀ (pi₀ ^ 2) * Y + algebraMap F₀ K₀ (pi₀ ^ 2) = 0 := by
      have h := AdjoinRoot.eval₂_root P
      change Polynomial.eval₂ (algebraMap F₀ K₀) Y
        (Polynomial.X ^ 3 + Polynomial.C (pi₀ ^ 2) * Polynomial.X + Polynomial.C (pi₀ ^ 2)) = 0 at h
      simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C] using h
    have hY0u : Yᵤ.{u} ^ 3 + algebraMap Fᵤ.{u} Kᵤ.{u} (ULift.up (pi₀ ^ 2)) * Yᵤ.{u} +
        algebraMap Fᵤ.{u} Kᵤ.{u} (ULift.up (pi₀ ^ 2)) = 0 :=
      ULift.down_injective hY0
    have hmap := congr_arg embKL hY0u
    have hcomm : ∀ a : Fᵤ.{u}, embKL (algebraMap Fᵤ.{u} Kᵤ.{u} a) =
        algebraMap E₂ (E₂ ⊗[Fᵤ.{u}] L) (embE₂ a) := fun a => by
      change (1 : E₂) ⊗ₜ[Fᵤ.{u}] (algebraMap Kᵤ.{u} L (algebraMap Fᵤ.{u} Kᵤ.{u} a)) =
        (embE₂ a) ⊗ₜ[Fᵤ.{u}] (1 : L)
      rw [← IsScalarTower.algebraMap_apply Fᵤ.{u} Kᵤ.{u} L, ← mul_one (algebraMap Fᵤ.{u} L a),
        ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
    have hpi2 : embE₂ (ULift.up (pi₀ ^ 2)) = embE₂ (ULift.up pi₀) ^ 2 := by
      change embE₂ ((ULift.up pi₀) ^ 2) = _
      exact map_pow embE₂ (ULift.up pi₀) 2
    simp only [map_add, map_mul, map_zero, hcomm, hpi2] at hmap
    rw [map_pow] at hmap
    exact hmap
  obtain ⟨hw_norm, hdegK₂⟩ :=
    v2_cubic_root_norm_and_deg (E := E₂) (M := E₂ ⊗[Fᵤ.{u}] L) hnorm₂.1 (embE₂ (ULift.up pi₀)) hunif₂ (embKL Yᵤ) hY3
  obtain ⟨h3_dvd_e2, hI2_ne_K2⟩ := hK_prop K₂ hdegK₂
    ⟨⟨embKL Yᵤ, IntermediateField.mem_adjoin_simple_self E₂ (embKL Yᵤ)⟩, hw_norm⟩
  have hmul2 : f2 * Nat.card I2 = 9 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup I2
    rw [IsGalois.card_aut_eq_finrank E₂ (E₂ ⊗[Fᵤ.{u}] L), hDegM₂, hDegFL9, hcardQ2] at h
    exact h.symm
  have hI2_cases : Nat.card I2 = 1 ∨ Nat.card I2 = 3 ∨ Nat.card I2 = 9 := by
    have hd : Nat.card I2 ∣ 9 := ⟨f2, by linarith⟩
    have hle : Nat.card I2 ≤ 9 := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.card I2 := by
      by_contra h0; push Not at h0
      have : Nat.card I2 = 0 := by omega
      rw [this, mul_zero] at hmul2; omega
    generalize hI : Nat.card I2 = k at hd hle hpos ⊢
    interval_cases k
    · left; rfl
    · exfalso; norm_num at hd
    · right; left; rfl
    · exfalso; norm_num at hd
    · exfalso; norm_num at hd
    · exfalso; norm_num at hd
    · exfalso; norm_num at hd
    · exfalso; norm_num at hd
    · right; right; rfl
  rcases hI2_cases with h1 | h3 | h9
  · have hf2_9 : f2 = 9 := by rw [h1, mul_one] at hmul2; exact hmul2
    have he2_ge3 : 3 ≤ e2 := Nat.le_of_dvd he2 h3_dvd_e2
    nlinarith
  · have _ : IsCyclic ((E₂ ⊗[Fᵤ.{u}] L) ≃ₐ[E₂] (E₂ ⊗[Fᵤ.{u}] L)) :=
      isCyclic_of_surjective eGal₂.toMonoidHom eGal₂.surjective
    have hcardM2 : Nat.card ((E₂ ⊗[Fᵤ.{u}] L) ≃ₐ[E₂] (E₂ ⊗[Fᵤ.{u}] L)) = 9 := by
      rw [IsGalois.card_aut_eq_finrank E₂ (E₂ ⊗[Fᵤ.{u}] L), hDegM₂, hDegFL9]
    have hfinK2M2 : Module.finrank K₂ (E₂ ⊗[Fᵤ.{u}] L) = 3 :=
      finrank_intermediate_3_of_9 K₂ (by rw [hDegM₂, hDegFL9]) hdegK₂
    have hcard_fix : Nat.card K₂.fixingSubgroup = 3 := by
      rw [IsGalois.card_fixingSubgroup_eq_finrank K₂, hfinK2M2]
    exact hI2_ne_K2 (unique_subgroup_card_3_of_cyclic_9 hcardM2 I2 K₂.fixingSubgroup h3 hcard_fix)
  · have hf2_1 : f2 = 1 := by rw [h9] at hmul2; omega
    rw [h9, hf2_1] at hI2_dvd
    norm_num at hI2_dvd

theorem main_disproof : ¬ (∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
      [IsGalois F K] [IsCyclic (K ≃ₐ[F] K)],
      OMA.S_mo_466255.GlobalWithoutRealPlaces F →
      ∀ (r : ℕ), 1 ≤ r →
        ∀ S : Finset (OMA.S_mo_466255.DiscreteValuation K),
          (∀ v ∈ S, Function.Surjective v) →
          (∀ σ : K ≃ₐ[F] K, ∀ v ∈ S, v.comap σ.toRingHom ∈ S) →
          ∃ (L : Type u) (f : Field L),
            letI := f
            ∃ (a : Algebra F L) (b : Algebra K L),
              letI := a
              letI := b
              IsScalarTower F K L ∧ FiniteDimensional K L ∧
                Module.finrank K L = Module.finrank F K ^ r ∧
                IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) ∧ Normal F L ∧
                ∀ v ∈ S, OMA.S_mo_466255.HasFullLocalDegree (L := L) v) := by
  classical
  intro hmain
  let S : Finset (OMA.S_mo_466255.DiscreteValuation Kᵤ.{u}) := {vK₁ᵤ, vK₂ᵤ}
  have hS_surj : ∀ v ∈ S, Function.Surjective v := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact vK₁ᵤ_surj
    · exact vK₂ᵤ_surj
  have hS_gal : ∀ σ : Kᵤ.{u} ≃ₐ[Fᵤ.{u}] Kᵤ.{u}, ∀ v ∈ S, v.comap σ.toRingHom ∈ S := by
    intro σ v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · left; exact vK₁ᵤ_gal σ
    · right; exact vK₂ᵤ_gal σ
  obtain ⟨L, fL, aFL, bKL, hTower, hFinKL, hDegKL, hGalKL, hCycKL, hNormFL, hLocal⟩ :=
    hmain Fᵤ.{u} Kᵤ.{u} globalWithoutRealPlaces_Fᵤ 1 (le_refl 1) S hS_surj hS_gal
  let _ := fL; let _ := aFL; let _ := bKL
  have _ := hTower; have _ := hFinKL; have _ := hGalKL; have _ := hCycKL; have _ := hNormFL
  have hDegKL3 : Module.finrank Kᵤ.{u} L = 3 := by
    rw [hDegKL, pow_one, finrank_Fᵤ_Kᵤ]
  have _ : FiniteDimensional Fᵤ.{u} L := FiniteDimensional.trans Fᵤ.{u} Kᵤ.{u} L
  have hDegFL9 : Module.finrank Fᵤ.{u} L = 9 := by
    rw [← Module.finrank_mul_finrank Fᵤ.{u} Kᵤ.{u} L, finrank_Fᵤ_Kᵤ, hDegKL3]
  have _ : Algebra.IsSeparable Fᵤ.{u} L := Algebra.IsSeparable.trans Fᵤ.{u} Kᵤ.{u} L
  have _ : IsGalois Fᵤ.{u} L := { to_isSeparable := inferInstance, to_normal := hNormFL }
  have hG_cyc : IsCyclic (L ≃ₐ[Fᵤ.{u}] L) :=
    gal_L_isCyclic_from_v1 hDegFL9 (hLocal vK₁ᵤ (by simp [S]))
  exact contradiction_at_v2 hDegFL9 hG_cyc (hLocal vK₂ᵤ (by simp [S]))

end DisproofAssembly

end MO466255Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466255.main) :=
  MO466255Disproof.main_disproof


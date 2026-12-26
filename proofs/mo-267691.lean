import OMAStatements.S_mo_267691

open OMA.S_mo_267691
open Module.End

namespace OMA.P267691

section diag

variable {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)

/-- The holonomy as a matrix. -/
def M (g : G) : Matrix (Fin n) (Fin n) ℂ := (ρ g : Matrix (Fin n) (Fin n) ℂ)

theorem M_mul (g h : G) : M ρ (g * h) = M ρ g * M ρ h := by
  unfold M
  rw [map_mul]
  rfl

theorem M_one : M ρ 1 = 1 := by
  unfold M
  rw [map_one]
  rfl

theorem M_inv (g : G) : M ρ g⁻¹ = star (M ρ g) := by
  unfold M
  rw [map_inv]
  rfl

/-- Hermitian combinations of a holonomy and its inverse. -/
noncomputable def H (p : G × Bool) : Matrix (Fin n) (Fin n) ℂ :=
  if p.2 then M ρ p.1 + M ρ p.1⁻¹ else Complex.I • M ρ p.1 - Complex.I • M ρ p.1⁻¹

theorem H_herm (p : G × Bool) : (H ρ p).IsHermitian := by
  obtain ⟨g, b⟩ := p
  have h1 : (M ρ g).conjTranspose = M ρ g⁻¹ := (M_inv ρ g).symm
  have h2 : (M ρ g⁻¹).conjTranspose = M ρ g := by rw [← h1, Matrix.conjTranspose_conjTranspose]
  unfold Matrix.IsHermitian H
  cases b
  · simp only [Bool.false_eq_true, if_false, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1, h2,
      Complex.star_def, Complex.conj_I]
    module
  · simp only [if_true, Matrix.conjTranspose_add, h1, h2]
    exact add_comm _ _

theorem H_comm (hc : ∀ g h, M ρ g * M ρ h = M ρ h * M ρ g) (p q : G × Bool) : Commute (H ρ p) (H ρ q) := by
  have c : ∀ g h, Commute (M ρ g) (M ρ h) := hc
  have key : ∀ (g : G) (q : G × Bool), Commute (M ρ g) (H ρ q) := by
    intro g q
    unfold H
    split_ifs
    · exact (c _ _).add_right (c _ _)
    · exact ((c _ _).smul_right _).sub_right ((c _ _).smul_right _)
  unfold H
  split_ifs with h1 h2 h2
  · exact ((c _ _).add_right (c _ _)).add_left ((c _ _).add_right (c _ _))
  · exact (((c _ _).smul_right _).sub_right ((c _ _).smul_right _)).add_left
      (((c _ _).smul_right _).sub_right ((c _ _).smul_right _))
  · exact (((c _ _).add_right (c _ _)).smul_left _).sub_left (((c _ _).add_right (c _ _)).smul_left _)
  · exact ((((c _ _).smul_right _).sub_right ((c _ _).smul_right _)).smul_left _).sub_left
      ((((c _ _).smul_right _).sub_right ((c _ _).smul_right _)).smul_left _)

/-- The Hermitian matrices as operators. -/
noncomputable def T (p : G × Bool) : Module.End ℂ (EuclideanSpace ℂ (Fin n)) := Matrix.toLpLin 2 2 (H ρ p)

theorem T_comm (hc : ∀ g h, M ρ g * M ρ h = M ρ h * M ρ g) (p q : G × Bool) : Commute (T ρ p) (T ρ q) := by
  change Matrix.toLpLin 2 2 (H ρ p) ∘ₗ Matrix.toLpLin 2 2 (H ρ q) = Matrix.toLpLin 2 2 (H ρ q) ∘ₗ Matrix.toLpLin 2 2 (H ρ p)
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, (H_comm ρ hc p q).eq]

theorem joint (hc : ∀ g h, M ρ g * M ρ h = M ρ h * M ρ g) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ∀ (p : G × Bool) (k : Fin n),
      ∃ μ : ℂ, T ρ p (b k) = μ • b k := by
  classical
  have hs : ∀ p, (T ρ p).IsSymmetric := fun p => Matrix.isSymmetric_toEuclideanLin_iff.2 (H_herm ρ p)
  have hI := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs (fun p q _ => T_comm ρ hc p q)
  have hO := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  letI := hI.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hI' := DirectSum.isInternal_ne_bot_iff.2 hI
  have hO' := hO.comp (f := fun i : {i // (⨅ j, eigenspace (T ρ j) (i j)) ≠ ⊥} => i.1) Subtype.val_injective
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  refine ⟨hI'.subordinateOrthonormalBasis hn hO', fun p k => ?_⟩
  have h := hI'.subordinateOrthonormalBasis_subordinate hn k hO'
  exact ⟨_, mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 h p)⟩

theorem joint' (hc : ∀ g h, M ρ g * M ρ h = M ρ h * M ρ g) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ∀ (g : G) (k : Fin n),
      ∃ μ : ℂ, ∀ i, (M ρ g).mulVec (b k) i = μ * b k i := by
  obtain ⟨b, hb⟩ := joint ρ hc
  refine ⟨b, fun g k => ?_⟩
  obtain ⟨μ, h1⟩ := hb (g, true) k
  obtain ⟨ν, h2⟩ := hb (g, false) k
  refine ⟨(μ - Complex.I * ν) / 2, fun i => ?_⟩
  have e1 := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) h1
  have e2 := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) h2
  simp only [T, H, if_true, Bool.false_eq_true, if_false, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
  have hI := Complex.I_mul_I
  linear_combination (1 / 2) * e1 - (Complex.I / 2) * e2
    + ((M ρ g).mulVec (b k) i - (M ρ g⁻¹).mulVec (b k) i) / 2 * hI

theorem splits (hc : ∀ g h, M ρ g * M ρ h = M ρ h * M ρ g) : IsSumOfLines ρ := by
  obtain ⟨b, hb⟩ := joint' ρ hc
  choose μ hμ using hb
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => b k i
  have hU : star U * U = 1 := by
    ext j k
    have h := b.inner_eq_ite j k
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [U, Matrix.star_apply, mul_comm]
  have hU' : U * star U = 1 := mul_eq_one_comm.1 hU
  have hD : ∀ g, star U * M ρ g * U = Matrix.diagonal (μ g) := by
    intro g
    have h : M ρ g * U = U * Matrix.diagonal (μ g) := by
      ext i k
      rw [Matrix.mul_diagonal]
      have := hμ g k i
      rw [mul_comm]
      exact this
    rw [mul_assoc, h, ← mul_assoc, hU, one_mul]
  have hmul : ∀ g h k, μ (g * h) k = μ g k * μ h k := by
    intro g h k
    have e : Matrix.diagonal (μ (g * h)) = Matrix.diagonal (μ g) * Matrix.diagonal (μ h) := by
      rw [← hD, ← hD, ← hD, M_mul]
      calc star U * (M ρ g * M ρ h) * U = star U * M ρ g * 1 * M ρ h * U := by noncomm_ring
        _ = star U * M ρ g * (U * star U) * M ρ h * U := by rw [hU']
        _ = _ := by noncomm_ring
    rw [Matrix.diagonal_mul_diagonal] at e
    exact congrFun (Matrix.diagonal_injective e) k
  have hone : ∀ k, μ 1 k = 1 := by
    intro k
    have e : Matrix.diagonal (μ 1) = Matrix.diagonal (fun _ => (1 : ℂ)) := by
      rw [← hD, M_one, mul_one, hU, Matrix.diagonal_one]
    exact congrFun (Matrix.diagonal_injective e) k
  have hstar : ∀ g k, star (μ g k) = μ g⁻¹ k := by
    intro g k
    have e : Matrix.diagonal (star (μ g)) = Matrix.diagonal (μ g⁻¹) := by
      rw [← hD, M_inv, ← Matrix.diagonal_conjTranspose, ← hD]
      change star (star U * M ρ g * U) = _
      rw [star_mul, star_mul, star_star, mul_assoc]
    exact congrFun (Matrix.diagonal_injective e) k
  have hun : ∀ g k, μ g k ∈ unitary ℂ := by
    intro g k
    rw [Unitary.mem_iff, hstar, ← hmul, ← hmul, inv_mul_cancel, mul_inv_cancel]
    exact ⟨hone k, hone k⟩
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.2 hU, fun k =>
    { toFun := fun g => ⟨μ g k, hun g k⟩
      map_one' := Subtype.ext (hone k)
      map_mul' := fun g h => Subtype.ext (hmul g h k) }, fun g => hD g⟩

theorem comm_of_splits (hs : IsSumOfLines ρ) (g h : G) : ρ g * ρ h = ρ h * ρ g := by
  obtain ⟨U, hU, χ, hχ⟩ := hs
  have h1 := Matrix.mem_unitaryGroup_iff.1 hU
  have e : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℂ) = U * Matrix.diagonal (fun k => (χ k g : ℂ)) * star U := by
    intro g
    rw [← hχ g]
    calc (ρ g : Matrix (Fin n) (Fin n) ℂ) = 1 * (ρ g : Matrix (Fin n) (Fin n) ℂ) * 1 := by rw [one_mul, mul_one]
      _ = (U * star U) * (ρ g : Matrix (Fin n) (Fin n) ℂ) * (U * star U) := by rw [h1]
      _ = _ := by noncomm_ring
  have h2 := Matrix.mem_unitaryGroup_iff'.1 hU
  have p : ∀ a b : Matrix (Fin n) (Fin n) ℂ, U * a * star U * (U * b * star U) = U * (a * b) * star U := by
    intro a b
    calc U * a * star U * (U * b * star U) = U * a * (star U * U) * b * star U := by noncomm_ring
      _ = U * (a * b) * star U := by rw [h2, mul_one, mul_assoc U a b]
  apply Subtype.ext
  change (ρ g : Matrix (Fin n) (Fin n) ℂ) * (ρ h : Matrix (Fin n) (Fin n) ℂ) = (ρ h : Matrix (Fin n) (Fin n) ℂ) * (ρ g : Matrix (Fin n) (Fin n) ℂ)
  rw [e g, e h, p, p, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 3
  funext k
  exact mul_comm _ _

theorem lines_iff : IsSumOfLines ρ ↔ ∀ g h, ρ g * ρ h = ρ h * ρ g :=
  ⟨comm_of_splits ρ, fun hc => splits ρ fun g h => congrArg Subtype.val (hc g h)⟩

end diag

/-! The quaternion group. -/

/-- Powers of the imaginary unit with exponent modulo 4. -/
noncomputable def u (i : ZMod (2 * 2)) : ℂ := Complex.I ^ i.val

theorem u_add (i j : ZMod (2 * 2)) : u (i + j) = u i * u j := by
  unfold u
  rw [ZMod.val_add, ← pow_add]
  exact (Complex.I_pow_eq_pow_mod _).symm

theorem u_zero : u 0 = 1 := by
  unfold u
  rw [ZMod.val_zero, pow_zero]

theorem u_two : u ((2 : ℕ) : ZMod (2 * 2)) = -1 := by
  have : ((2 : ℕ) : ZMod (2 * 2)).val = 2 := by decide
  unfold u
  rw [this, Complex.I_sq]

theorem u_one : u 1 = Complex.I := by
  have : (1 : ZMod (2 * 2)).val = 1 := by decide
  unfold u
  rw [this, pow_one]

theorem u_neg_mul (i : ZMod (2 * 2)) : u (-i) * u i = 1 := by
  rw [← u_add, neg_add_cancel, u_zero]

theorem u_star (i : ZMod (2 * 2)) : (starRingEnd ℂ) (u i) = u (-i) := by
  have h : (starRingEnd ℂ) (u i) * u i = 1 := by
    unfold u
    rw [map_pow, ← mul_pow, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have h2 := u_neg_mul i
  have h3 : u i ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  exact mul_right_cancel₀ h3 (h.trans h2.symm)

/-- The two dimensional representation of the quaternion group. -/
noncomputable def f : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) ℂ
  | QuaternionGroup.a i => !![u i, 0; 0, u (-i)]
  | QuaternionGroup.xa i => !![0, -u (-i); u i, 0]

theorem f_mul (g h : QuaternionGroup 2) : f (g * h) = f g * f h := by
  rcases g with i | i <;> rcases h with j | j
  · rw [QuaternionGroup.a_mul_a]
    simp only [f, Matrix.mul_fin_two, neg_add, u_add]
    simp
  · rw [QuaternionGroup.a_mul_xa]
    simp only [f, Matrix.mul_fin_two, neg_add, neg_sub, sub_eq_add_neg, u_add, neg_neg]
    simp [mul_comm]
  · rw [QuaternionGroup.xa_mul_a]
    simp only [f, Matrix.mul_fin_two, neg_add, u_add]
    simp
  · rw [QuaternionGroup.xa_mul_xa]
    have e : u (-((2 : ℕ) : ZMod (2 * 2))) = -1 := by
      have h := u_neg_mul ((2 : ℕ) : ZMod (2 * 2))
      rw [u_two] at h
      linear_combination -h
    simp only [f, Matrix.mul_fin_two, neg_add, sub_eq_add_neg, u_add, neg_neg, u_two, e]
    simp [mul_comm]

theorem f_one : f 1 = 1 := by
  rw [QuaternionGroup.one_def]
  simp only [f, neg_zero, u_zero]
  exact Matrix.one_fin_two.symm

theorem f_unitary (g : QuaternionGroup 2) : f g ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rcases g with i | i
  · have h1 := u_neg_mul i
    have h2 : u i * u (-i) = 1 := by rw [mul_comm]; exact h1
    ext j k
    fin_cases j <;> fin_cases k <;> simp [f, Matrix.mul_apply, Matrix.star_apply, u_star, h1, h2]
  · have h1 := u_neg_mul i
    have h2 : u i * u (-i) = 1 := by rw [mul_comm]; exact h1
    ext j k
    fin_cases j <;> fin_cases k <;> simp [f, Matrix.mul_apply, Matrix.star_apply, u_star, h1, h2]

/-- The representation as a homomorphism to U(2). -/
noncomputable def rep : QuaternionGroup 2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨f g, f_unitary g⟩
  map_one' := Subtype.ext f_one
  map_mul' g h := Subtype.ext (f_mul g h)

theorem f_a : f (QuaternionGroup.a 1) = !![Complex.I, 0; 0, -Complex.I] := by
  have h : u (-1) = -Complex.I := by rw [← u_star, u_one, Complex.conj_I]
  simp only [f, u_one, h]

theorem f_x : f (QuaternionGroup.xa 0) = !![0, -1; 1, 0] := by
  simp only [f, neg_zero, u_zero]

theorem scalar (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ g, A * f g = f g * A) :
    ∃ z : ℂ, A = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 := h (QuaternionGroup.a 1)
  have h2 := h (QuaternionGroup.xa 0)
  rw [f_a] at h1
  rw [f_x] at h2
  rw [Matrix.eta_fin_two A, Matrix.mul_fin_two, Matrix.mul_fin_two] at h1 h2
  have a01 := congrFun (congrFun h1 0) 1
  have a10 := congrFun (congrFun h1 1) 0
  have b01 := congrFun (congrFun h2 0) 1
  simp at a01 a10 b01
  have hI := Complex.I_ne_zero
  have c01 : A 0 1 = 0 := by
    have : Complex.I * A 0 1 = 0 := by linear_combination -(1 / 2) * a01
    exact (mul_eq_zero.1 this).resolve_left hI
  have c10 : A 1 0 = 0 := by
    have : Complex.I * A 1 0 = 0 := by linear_combination (1 / 2) * a10
    exact (mul_eq_zero.1 this).resolve_left hI
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c01, c10, b01]

theorem not_comm : ¬ ∀ g h, rep g * rep h = rep h * rep g := by
  intro h
  have h1 : f (QuaternionGroup.a 1) * f (QuaternionGroup.xa 0) = f (QuaternionGroup.xa 0) * f (QuaternionGroup.a 1) :=
    congrArg Subtype.val (h (QuaternionGroup.a 1) (QuaternionGroup.xa 0))
  rw [f_a, f_x, Matrix.mul_fin_two, Matrix.mul_fin_two] at h1
  have a := congrFun (congrFun h1 0) 1
  simp at a
  have hI := Complex.I_ne_zero
  apply hI
  linear_combination -(1 / 2) * a

end OMA.P267691

open OMA.P267691 in
theorem OMA.solution : type_of% @OMA.S_mo_267691.main := by
  refine ⟨fun G _ n ρ => lines_iff ρ, fun G _ n ρ => (lines_iff ρ).2 fun g h => ?_, rep, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, mul_comm]
  · rw [lines_iff]
    exact not_comm
  · intro A hA
    exact scalar A hA

import OMAStatements.S_mo_283586

namespace OMA.P_mo_283586
open OMA.S_mo_283586
open Matrix

variable {N : ℕ}

theorem tr_cyc (A B C : Mat N) : (A * B * C).trace = (C * A * B).trace := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem pxp {P X : Mat N} (hP : P * P = P) (hX : P * X + X * P = X) : P * X * P = 0 := by
  have h := congrArg (fun M => P * M) hX
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hP] at h
  exact add_eq_left.1 h

theorem herm_comm {A B : Mat N} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • (A * B - B * A)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- The Hamiltonian vector of a gradient G. -/
noncomputable def ham (P G : Mat N) : Mat N := Complex.I • (G * P - P * G)

theorem ham_tangent {P G : Mat N} (hP : IsPoint P) (hG : G.IsHermitian) : IsTangent P (ham P G) := by
  refine ⟨herm_comm hG hP.1, ?_⟩
  rw [ham, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P G, hP.2, Matrix.mul_assoc G P P, hP.2,
    Matrix.mul_assoc P G P]
  abel

theorem omega_ham {P G Y : Mat N} (hP : IsPoint P) (hY : IsTangent P Y) :
    omega P (ham P G) Y = (G * Y).trace.re := by
  have h0 := pxp hP.2 hY.2
  have e1 : (P * (G * P * Y)).trace = 0 := by
    have : (P * (G * P * Y)).trace = (G * (P * Y * P)).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, h0, Matrix.mul_zero, Matrix.trace_zero]
  have e2 : (P * (P * G * Y)).trace = (G * (Y * P)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.2, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc]
  have e3 : (P * (Y * (G * P))).trace = (G * (P * Y)).trace := by
    have : P * (Y * (G * P)) = (P * Y) * (G * P) := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    have : G * P * (P * Y) = G * ((P * P) * Y) := by simp only [Matrix.mul_assoc]
    rw [this, hP.2]
  have e4 : (P * (Y * (P * G))).trace = 0 := by
    have : P * (Y * (P * G)) = (P * Y * P) * G := by simp only [Matrix.mul_assoc]
    rw [this, h0, Matrix.zero_mul, Matrix.trace_zero]
  have key : (P * (ham P G * Y - Y * ham P G)).trace = -(Complex.I * (G * Y).trace) := by
    rw [ham, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.sub_mul, Matrix.mul_sub Y, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, e1, e2, e3, e4]
    have : (G * Y).trace = (G * (P * Y)).trace + (G * (Y * P)).trace := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, hY.2]
    rw [this, smul_eq_mul]
    ring
  rw [omega, key]
  congr 1
  rw [mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

/-! ### The complex structure -/

theorem cplx_eq (P X : Mat N) : cplx P X = Complex.I • (P * X - X * P) := rfl

theorem cplx_tangent {P X : Mat N} (hP : IsPoint P) (hX : IsTangent P X) :
    IsTangent P (cplx P X) := by
  refine ⟨herm_comm hP.1 hX.1, ?_⟩
  rw [cplx, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P X, hP.2, Matrix.mul_assoc X P P, hP.2,
    Matrix.mul_assoc P X P]
  abel

theorem cplx_sq {P X : Mat N} (hP : IsPoint P) (hX : IsTangent P X) :
    cplx P (cplx P X) = -X := by
  have h0 := pxp hP.2 hX.2
  rw [cplx, cplx, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.I_mul_I,
    Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P X, hP.2, Matrix.mul_assoc X P P, hP.2,
    ← Matrix.mul_assoc P X P, h0, sub_zero, zero_sub, sub_neg_eq_add, hX.2, neg_one_smul]

theorem trace_cplx {P X Y : Mat N} (hP : IsPoint P) (hX : IsTangent P X) :
    (P * (cplx P X * cplx P Y)).trace = (P * (X * Y)).trace := by
  have h0 := pxp hP.2 hX.2
  have h1 : P * cplx P X = Complex.I • (P * X) := by
    rw [cplx, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, hP.2, ← Matrix.mul_assoc, h0,
      sub_zero]
  have h2 : P * X * (P * Y - Y * P) = - (P * X * Y * P) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h0, Matrix.zero_mul, zero_sub, ← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, h1, cplx, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    h2, neg_smul, one_smul, neg_neg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hP.2, Matrix.mul_assoc]

theorem omega_split (P X Y : Mat N) :
    omega P X Y = (Complex.I * ((P * (X * Y)).trace - (P * (Y * X)).trace)).re := by
  rw [omega, Matrix.mul_sub, Matrix.trace_sub]

theorem omega_cplx {P X Y : Mat N} (hP : IsPoint P) (hX : IsTangent P X) (hY : IsTangent P Y) :
    omega P (cplx P X) (cplx P Y) = omega P X Y := by
  rw [omega_split, omega_split, trace_cplx hP hX, trace_cplx hP hY]

theorem omega_pos {P X : Mat N} (hP : IsPoint P) (hX : IsTangent P X) (hne : X ≠ 0) :
    0 < omega P X (cplx P X) := by
  have h0 := pxp hP.2 hX.2
  have hc : cplx P X = ham P (-X) := by
    rw [cplx, ham]; congr 1; rw [Matrix.neg_mul, Matrix.mul_neg]; abel
  have anti : omega P X (cplx P X) = - omega P (cplx P X) X := by
    rw [omega_split, omega_split, ← Complex.neg_re]; congr 1; ring
  rw [anti, hc, omega_ham hP hX, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]
  have h1 : (X * X).trace = ∑ i, ∑ j, ((Complex.normSq (X i j) : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hX.1.apply j i, Complex.star_def, Complex.mul_conj]
  rw [h1]
  have h2 : (∑ i, ∑ j, ((Complex.normSq (X i j) : ℝ) : ℂ)).re = ∑ i, ∑ j, Complex.normSq (X i j) := by
    rw [← Complex.ofReal_re (∑ i, ∑ j, Complex.normSq (X i j))]
    congr 1
    push_cast
    rfl
  rw [h2]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hij⟩

/-! ### Derivatives of traces of powers -/

/-- The derivative at zero of (B + t C)^a. -/
def dpow (B C : Mat N) : ℕ → Mat N
  | 0 => 0
  | a + 1 => dpow B C a * B + B ^ a * C

theorem dpow_deriv (B C : Mat N) (a : ℕ) : ∀ i j,
    HasDerivAt (fun t : ℝ => ((B + (t : ℂ) • C) ^ a) i j) (dpow B C a i j) 0 := by
  induction a with
  | zero =>
    intro i j
    simp only [pow_zero, dpow]
    exact hasDerivAt_const _ _
  | succ a ih =>
    intro i j
    have e : (fun t : ℝ => ((B + (t : ℂ) • C) ^ (a + 1)) i j) =
        fun t : ℝ => ∑ k, ((B + (t : ℂ) • C) ^ a) i k * (B k j + (t : ℂ) * C k j) := by
      funext t
      rw [pow_succ, Matrix.mul_apply]
      rfl
    rw [e]
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun t : ℝ => ((B + (t : ℂ) • C) ^ a) i k * (B k j + (t : ℂ) * C k j))
          (dpow B C a i k * B k j + (B ^ a) i k * C k j) 0 := by
      intro k _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => B k j + (t : ℂ) * C k j) (C k j) 0 := by
        have := (h1.mul_const (C k j)).const_add (B k j)
        rwa [one_mul] at this
      refine ((ih i k).mul h2).congr_deriv ?_
      simp
    refine (HasDerivAt.fun_sum hk).congr_deriv ?_
    rw [Finset.sum_add_distrib, dpow, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]

theorem dpow_trace (B C : Mat N) (a : ℕ) : ∀ m,
    (dpow B C a * B ^ m).trace = (a : ℂ) * (B ^ (a - 1 + m) * C).trace := by
  induction a with
  | zero => intro m; simp [dpow]
  | succ a ih =>
    intro m
    have h1 : (B ^ a * C * B ^ m).trace = (B ^ (a + m) * C).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, add_comm]
    rw [dpow, Matrix.add_mul, Matrix.trace_add, h1, Matrix.mul_assoc, ← pow_succ', ih]
    rcases a with _ | a
    · simp
    · have : a + 1 - 1 + (m + 1) = a + 1 + m := by omega
      have h' : a + 1 + 1 - 1 + m = a + 1 + m := by omega
      rw [this, h']
      push_cast
      ring

theorem trace_pow_deriv (B C : Mat N) (a : ℕ) :
    HasDerivAt (fun t : ℝ => ((B + (t : ℂ) • C) ^ a).trace.re)
      ((a : ℂ) * (B ^ (a - 1) * C).trace).re 0 := by
  have h : HasDerivAt (fun t : ℝ => ((B + (t : ℂ) • C) ^ a).trace) (dpow B C a).trace 0 :=
    HasDerivAt.fun_sum (fun i _ => dpow_deriv B C a i i)
  have h1 := dpow_trace B C a 0
  rw [pow_zero, Matrix.mul_one, add_zero] at h1
  rw [h1] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

/-! ### The Gelfand-Zeitlin integrals -/

theorem cut_mul (k l : ℕ) (h : k ≤ l) : cut N k * cut N l = cut N k ∧ cut N l * cut N k = cut N k := by
  constructor <;>
  · rw [cut, cut, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h1 : i.1 < k
    · simp [h1, lt_of_lt_of_le h1 h]
    · simp [h1]

theorem cut_herm (k : ℕ) : (cut N k).IsHermitian := by
  rw [Matrix.IsHermitian, cut, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : i.1 < k <;> simp [h]

/-- The gradient of the Gelfand-Zeitlin integral. -/
noncomputable def grad (P : Mat N) (k a : ℕ) : Mat N :=
  (a : ℂ) • (cut N k * (cut N k * P * cut N k) ^ (a - 1) * cut N k)

theorem sub_herm {P : Mat N} (hP : P.IsHermitian) (k : ℕ) : (cut N k * P * cut N k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq,
    (cut_herm k).eq, Matrix.mul_assoc]

theorem grad_herm {P : Mat N} (hP : P.IsHermitian) (k a : ℕ) : (grad P k a).IsHermitian := by
  rw [Matrix.IsHermitian, grad, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, (sub_herm hP k).eq, (cut_herm k).eq,
    ← Matrix.mul_assoc (cut N k) _ (cut N k)]
  congr 1
  simp

theorem gz_ham {P : Mat N} (hP : IsPoint P) (k a : ℕ) :
    IsHamiltonian P (gz N k a) (ham P (grad P k a)) := by
  refine ⟨ham_tangent hP (grad_herm hP.1 k a), fun Y hY => ?_⟩
  rw [omega_ham hP hY]
  have h := trace_pow_deriv (cut N k * P * cut N k) (cut N k * Y * cut N k) a
  have e : (fun t : ℝ => gz N k a (P + (t : ℂ) • Y)) = fun t : ℝ =>
      ((cut N k * P * cut N k + (t : ℂ) • (cut N k * Y * cut N k)) ^ a).trace.re := by
    funext t
    rw [gz, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  refine h.congr_deriv ?_
  congr 1
  rw [grad, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem comm_trace {P E F G : Mat N} (h1 : E * F = F) (h2 : F * E = F) (h3 : E * G = G)
    (h4 : G * E = G) (h5 : G * (E * P * E) = (E * P * E) * G) :
    (P * (F * G)).trace = (P * (G * F)).trace := by
  have a1 : (P * (F * G)).trace = ((E * P * E) * (F * G)).trace := by
    have : (E * P * E) * (F * G) = E * (P * ((E * F) * G)) := by simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.trace_mul_comm E]
    have : P * (F * G) * E = P * (F * (G * E)) := by simp only [Matrix.mul_assoc]
    rw [this, h4]
  have a2 : (P * (G * F)).trace = ((E * P * E) * (G * F)).trace := by
    have : (E * P * E) * (G * F) = E * (P * ((E * G) * F)) := by simp only [Matrix.mul_assoc]
    rw [this, h3, Matrix.trace_mul_comm E]
    have : P * (G * F) * E = P * (G * (F * E)) := by simp only [Matrix.mul_assoc]
    rw [this, h2]
  rw [a1, a2, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h5, Matrix.mul_assoc]

theorem grad_comm (P : Mat N) {k l : ℕ} (h : k ≤ l) (a b : ℕ) :
    (P * (grad P k a * grad P l b)).trace = (P * (grad P l b * grad P k a)).trace := by
  have c1 := cut_mul (N := N) k l h
  have c2 := cut_mul (N := N) l l le_rfl
  apply comm_trace (E := cut N l)
  · rw [grad, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c1.2]
  · rw [grad, Matrix.smul_mul, Matrix.mul_assoc, c1.1]
  · rw [grad, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2.1]
  · rw [grad, Matrix.smul_mul, Matrix.mul_assoc, c2.1]
  · set B := cut N l * P * cut N l with hB
    have b1 : cut N l * B = B := by rw [hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2.1]
    have b2 : B * cut N l = B := by rw [hB, Matrix.mul_assoc, c2.1]
    rw [grad, ← hB, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    have l1 : cut N l * B ^ (b - 1) * cut N l * B = cut N l * (B ^ (b - 1) * B) := by
      rw [Matrix.mul_assoc, b1, Matrix.mul_assoc]
    have l2 : B * (cut N l * B ^ (b - 1) * cut N l) = (B * B ^ (b - 1)) * cut N l := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b2]
    rw [l1, l2, ← pow_succ, ← pow_succ', pow_succ', ← Matrix.mul_assoc, b1, ← pow_succ', pow_succ,
      Matrix.mul_assoc, b2]

theorem omega_ham_ham {P F G : Mat N} (hP : IsPoint P) (hG : G.IsHermitian)
    (h : (P * (F * G)).trace = (P * (G * F)).trace) : omega P (ham P F) (ham P G) = 0 := by
  rw [omega_ham hP (ham_tangent hP hG), ham, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
    Matrix.trace_sub]
  have e1 : (F * (G * P)).trace = (P * (F * G)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have e2 : (F * (P * G)).trace = (P * (G * F)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e1, e2, h, sub_self, smul_zero, Complex.zero_re]

theorem partA (P : Mat N) (hP : IsPoint P) :
      (∀ X, IsTangent P X → IsTangent P (cplx P X) ∧ cplx P (cplx P X) = -X ∧
        (X ≠ 0 → 0 < omega P X (cplx P X)) ∧
        ∀ Y, IsTangent P Y → omega P (cplx P X) (cplx P Y) = omega P X Y) ∧
      ∃ V : ℕ → ℕ → Mat N, (∀ k a, IsHamiltonian P (gz N k a) (V k a)) ∧
        ∀ k a l b, omega P (V k a) (V l b) = 0 := by
  refine ⟨fun X hX => ⟨cplx_tangent hP hX, cplx_sq hP hX, omega_pos hP hX,
    fun Y hY => omega_cplx hP hX hY⟩, fun k a => ham P (grad P k a), gz_ham hP, ?_⟩
  intro k a l b
  apply omega_ham_ham hP (grad_herm hP.1 l b)
  rcases le_total k l with h | h
  · exact grad_comm P h a b
  · exact (grad_comm P h b a).symm

/-! ### Projective space -/

theorem partB (v : Fin N → ℂ) (hv : ∑ i, v i * star (v i) = 1) (hne : ∀ i, v i ≠ 0) :
      let P : Mat N := Matrix.vecMulVec v (star v)
      IsPoint P ∧
      ∃ V : Fin N → Mat N, (∀ j, IsHamiltonian P (fun A => (A j j).re) (V j)) ∧
        (∀ i j, omega P (V i) (V j) = 0) ∧
        (∀ Y, IsTangent P Y → (∀ j, omega P (V j) Y = 0) → ∃ c : Fin N → ℝ,
          Y = ∑ j, (c j : ℂ) • V j) ∧
        (∀ c : Fin N → ℝ, ∑ j, (c j : ℂ) • V j = 0 ↔ ∀ i j, c i = c j) := by
  intro P
  have Pij : ∀ i j, P i j = v i * star (v j) := fun i j => rfl
  have hP : IsPoint P := by
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      rw [Pij, Pij, star_mul', star_star, mul_comm]
    · ext i j
      rw [Matrix.mul_apply, Pij]
      have : ∀ k, P i k * P k j = (v i * star (v j)) * (v k * star (v k)) := by
        intro k; rw [Pij, Pij]; ring
      rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hv, mul_one]
  let D : Fin N → Mat N := fun j => Matrix.diagonal (Pi.single j 1)
  have hD : ∀ j, (D j).IsHermitian := by
    intro j
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have trD : ∀ j (Y : Mat N), (D j * Y).trace = Y j j := by
    intro j Y
    rw [Matrix.trace, Finset.sum_eq_single j]
    · rw [Matrix.diag_apply, Matrix.diagonal_mul, Pi.single_eq_same, one_mul]
    · intro i _ h
      rw [Matrix.diag_apply, Matrix.diagonal_mul, Pi.single_eq_of_ne h, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have Vs : ∀ (c : Fin N → ℝ) (a b : Fin N),
      (∑ j, (c j : ℂ) • ham P (D j)) a b = Complex.I * ((c a : ℂ) - c b) * P a b := by
    intro c a b
    have h1 : ∀ j, ((c j : ℂ) • ham P (D j)) a b =
        Complex.I * P a b * ((c j : ℂ) * (Pi.single j (1 : ℂ) : Fin N → ℂ) a) -
          Complex.I * P a b * ((c j : ℂ) * (Pi.single j (1 : ℂ) : Fin N → ℂ) b) := by
      intro j
      rw [ham, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : ∀ a : Fin N, ∑ j, (c j : ℂ) * (Pi.single j (1 : ℂ) : Fin N → ℂ) a = c a := by
      intro a
      rw [Finset.sum_eq_single a]
      · rw [Pi.single_eq_same, mul_one]
      · intro j _ h
        rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [Matrix.sum_apply, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h2, h2]
    ring
  refine ⟨hP, fun j => ham P (D j), ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨ham_tangent hP (hD j), fun Y hY => ?_⟩
    rw [omega_ham hP hY, trD]
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (P + (t : ℂ) • Y) j j) (Y j j) 0 := by
      have := (h1.mul_const (Y j j)).const_add (P j j)
      rwa [one_mul] at this
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  · intro i j
    apply omega_ham_ham hP (hD j)
    have : D i * D j = D j * D i := by
      simp only [D, Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      exact mul_comm _ _
    rw [this]
  · intro Y hY h0
    have hd : ∀ j, (Y j j).re = 0 := by
      intro j
      have := h0 j
      rwa [omega_ham hP hY, trD] at this
    let w : Fin N → ℂ := fun a => ∑ k, Y a k * v k
    have hYab : ∀ a b, Y a b = v a * star (w b) + w a * star (v b) := by
      intro a b
      have h1 := congrFun (congrFun hY.2 a) b
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h1
      rw [← h1]
      congr 1
      · rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pij, star_mul', hY.1.apply]
        ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pij]
        ring
    have hz : ∀ a, (w a / v a).re = 0 := by
      intro a
      have h1 := hd a
      rw [hYab] at h1
      have h2 : v a * star (w a) + w a * star (v a) =
          ((2 * (w a / v a).re * Complex.normSq (v a) : ℝ) : ℂ) := by
        have h3 : w a = (w a / v a) * v a := (div_mul_cancel₀ _ (hne a)).symm
        generalize w a / v a = z at h3
        rw [h3]
        apply Complex.ext
        · simp [Complex.normSq_apply]; ring
        · simp; ring
      rw [h2, Complex.ofReal_re] at h1
      have h4 := (Complex.normSq_pos.2 (hne a)).ne'
      have h5 := (mul_eq_zero.1 h1).resolve_right h4
      linarith
    refine ⟨fun a => (w a / v a).im, ?_⟩
    ext a b
    rw [Vs, hYab, Pij]
    have e : ∀ a, w a = Complex.I * ((w a / v a).im : ℂ) * v a := by
      intro a
      have h3 : w a = (w a / v a) * v a := (div_mul_cancel₀ _ (hne a)).symm
      have h4 : w a / v a = Complex.I * ((w a / v a).im : ℂ) := by
        apply Complex.ext
        · simp [hz a]
        · simp
      rw [← h4]; exact h3
    have ea := e a
    have eb := e b
    generalize (w a / v a).im = s at ea ⊢
    generalize (w b / v b).im = t at eb ⊢
    rw [ea, eb]
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  · intro c
    constructor
    · intro h i j
      have h1 := congrFun (congrFun h i) j
      rw [Vs, Matrix.zero_apply, Pij] at h1
      have h2 : v i * star (v j) ≠ 0 := mul_ne_zero (hne i) (star_ne_zero.2 (hne j))
      have h3 := (mul_eq_zero.1 h1).resolve_right h2
      have h4 := (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
      exact Complex.ofReal_injective (sub_eq_zero.1 h4)
    · intro h
      ext i j
      rw [Vs, h i j, sub_self, mul_zero, zero_mul, Matrix.zero_apply]

end OMA.P_mo_283586

theorem OMA.solution : type_of% @OMA.S_mo_283586.main := by
  intro N
  exact ⟨fun P hP => OMA.P_mo_283586.partA P hP, fun v hv hne => OMA.P_mo_283586.partB v hv hne⟩

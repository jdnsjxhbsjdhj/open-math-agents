import OMAStatements.S_mo_128512
import Mathlib

namespace OMA.P_mo_128512

open OMA.S_mo_128512

lemma star_quad_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ψ φ : Fin n → ℂ) :
    star (dotProduct (star ψ) (M.mulVec φ)) = dotProduct (star φ) (M.conjTranspose.mulVec ψ) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma im_eq_zero_of_herm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.conjTranspose = M)
    (ψ : Fin n → ℂ) : (dotProduct (star ψ) (M.mulVec ψ)).im = 0 := by
  have h := star_quad_form M ψ ψ
  rw [hM] at h
  have hc := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hc
  linarith

lemma herm_mul_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.conjTranspose = -M)
    (ψ : Fin n → ℂ) : (Complex.I * dotProduct (star ψ) (M.mulVec ψ)).im = 0 := by
  have h := star_quad_form M ψ ψ
  rw [hM, Matrix.neg_mulVec, dotProduct_neg] at h
  have hs : star (Complex.I * dotProduct (star ψ) (M.mulVec ψ)) =
      Complex.I * dotProduct (star ψ) (M.mulVec ψ) := by
    rw [star_mul', h, Complex.star_def, Complex.conj_I]; ring
  have hc := congrArg Complex.im hs
  simp only [Complex.star_def, Complex.conj_im] at hc
  linarith

lemma gauge_bilin {m : ℕ} (M : Matrix (Fin 4) (Fin 4) ℂ) (U : Matrix (Fin m) (Fin m) ℂ)
    (ψ φ : Fin m → Fin 4 → ℂ) (α β : Fin m) :
    dotProduct (star (gaugeAct U ψ α)) (M.mulVec (gaugeAct U φ β)) =
      ∑ ρ : Fin m, ∑ σ : Fin m, star (U α ρ) * U β σ * dotProduct (star (ψ ρ)) (M.mulVec (φ σ)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, gaugeAct, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  trans (∑ ρ : Fin m, ∑ σ : Fin m, ∑ a : Fin 4, ∑ b : Fin 4,
      star (U α ρ) * U β σ * (star (ψ ρ a) * (M a b * φ σ b)))
  · rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
      arg 2; ext σ
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext σ
      rw [Finset.sum_comm]
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  · apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    simp only [Finset.mul_sum]

lemma gamma_val (μ a b : Fin 4) : gamma μ a b =
    match μ.val, a.val, b.val with
    | 0, 0, 2 | 0, 1, 3 | 0, 2, 0 | 0, 3, 1 => 1
    | 1, 0, 3 | 1, 1, 2 => 1
    | 1, 2, 1 | 1, 3, 0 => -1
    | 2, 0, 3 | 2, 3, 0 => -Complex.I
    | 2, 1, 2 | 2, 2, 1 => Complex.I
    | 3, 0, 2 | 3, 3, 1 => 1
    | 3, 1, 3 | 3, 2, 0 => -1
    | _, _, _ => 0 := by
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> rfl

lemma diag5_val (a : Fin 4) : (![-1, -1, 1, 1] : Fin 4 → ℂ) a =
    match a.val with | 0 | 1 => -1 | _ => 1 := by
  fin_cases a <;> rfl

lemma eta_val (μ : Fin 4) : eta μ =
    match μ.val with | 0 => 1 | _ => -1 := by
  fin_cases μ <;> rfl

def gToC (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

def gammaZ (μ a b : Fin 4) : ℤ × ℤ :=
  match μ.val, a.val, b.val with
  | 0, 0, 2 | 0, 1, 3 | 0, 2, 0 | 0, 3, 1 => (1, 0)
  | 1, 0, 3 | 1, 1, 2 => (1, 0)
  | 1, 2, 1 | 1, 3, 0 => (-1, 0)
  | 2, 0, 3 | 2, 3, 0 => (0, -1)
  | 2, 1, 2 | 2, 2, 1 => (0, 1)
  | 3, 0, 2 | 3, 3, 1 => (1, 0)
  | 3, 1, 3 | 3, 2, 0 => (-1, 0)
  | _, _, _ => (0, 0)

def gMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)

lemma gToC_mul (x y : ℤ × ℤ) : gToC (gMul x y) = gToC x * gToC y := by
  simp only [gToC, gMul]; push_cast; ring_nf; simp [Complex.I_sq]; ring

lemma gToC_add (x y : ℤ × ℤ) : gToC (gAdd x y) = gToC x + gToC y := by
  simp only [gToC, gAdd]; push_cast; ring

lemma gamma_eq_gToC (μ a b : Fin 4) : gamma μ a b = gToC (gammaZ μ a b) := by
  rw [gamma_val]
  fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [gammaZ, gToC]

lemma gammaZ_cliff : ∀ μ ν a b : Fin 4,
    gAdd
      (gAdd (gMul (gammaZ μ a 0) (gammaZ ν 0 b))
        (gAdd (gMul (gammaZ μ a 1) (gammaZ ν 1 b))
          (gAdd (gMul (gammaZ μ a 2) (gammaZ ν 2 b)) (gMul (gammaZ μ a 3) (gammaZ ν 3 b)))))
      (gAdd (gMul (gammaZ ν a 0) (gammaZ μ 0 b))
        (gAdd (gMul (gammaZ ν a 1) (gammaZ μ 1 b))
          (gAdd (gMul (gammaZ ν a 2) (gammaZ μ 2 b)) (gMul (gammaZ ν a 3) (gammaZ μ 3 b))))) =
    if μ = ν ∧ a = b then (if μ = 0 then (2, 0) else (-2, 0)) else (0, 0) := by
  decide

def gMatMul (A B : Fin 4 → Fin 4 → ℤ × ℤ) (a b : Fin 4) : ℤ × ℤ :=
  gAdd (gMul (A a 0) (B 0 b))
    (gAdd (gMul (A a 1) (B 1 b))
      (gAdd (gMul (A a 2) (B 2 b)) (gMul (A a 3) (B 3 b))))

lemma gammaZ_g5 : ∀ a b : Fin 4,
    gMul (0, 1) (gMatMul (gMatMul (gMatMul (gammaZ 0) (gammaZ 1)) (gammaZ 2)) (gammaZ 3) a b) =
    if a = b then (if a.val < 2 then (-1, 0) else (1, 0)) else (0, 0) := by
  decide

lemma gMatMul_eq (A B : Matrix (Fin 4) (Fin 4) ℂ) (AZ BZ : Fin 4 → Fin 4 → ℤ × ℤ)
    (hA : ∀ i j, A i j = gToC (AZ i j)) (hB : ∀ i j, B i j = gToC (BZ i j)) (a b : Fin 4) :
    (A * B) a b = gToC (gMatMul AZ BZ a b) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hA, hB, gMatMul, gToC_add, gToC_mul]; ring

lemma ymCurrent_im_zero {m : ℕ} (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.conjTranspose = M)
    (T : Matrix (Fin m) (Fin m) ℂ) (hT : T.conjTranspose = -T)
    (ψ : Fin m → Fin 4 → ℂ) :
    (Complex.I * ∑ α : Fin m, ∑ β : Fin m, T α β * dotProduct (star (ψ α)) (M.mulVec (ψ β))).im = 0 := by
  have hsum : star (∑ α : Fin m, ∑ β : Fin m, T α β * dotProduct (star (ψ α)) (M.mulVec (ψ β))) =
      -(∑ α : Fin m, ∑ β : Fin m, T α β * dotProduct (star (ψ α)) (M.mulVec (ψ β))) := by
    simp_rw [star_sum, star_mul']
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro α _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro β _
    rw [star_quad_form M (ψ β) (ψ α), hM]
    have hTba : star (T β α) = -T α β := by
      have := congrFun (congrFun hT α) β
      simpa [Matrix.conjTranspose_apply] using this
    rw [hTba]; ring
  have hst : star (Complex.I * ∑ α : Fin m, ∑ β : Fin m, T α β * dotProduct (star (ψ α)) (M.mulVec (ψ β))) =
      Complex.I * ∑ α : Fin m, ∑ β : Fin m, T α β * dotProduct (star (ψ α)) (M.mulVec (ψ β)) := by
    rw [star_mul', hsum, Complex.star_def, Complex.conj_I]; ring
  have hc := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at hc
  linarith

lemma ym_part (hcliff : ∀ μ ν : Fin 4, gamma μ * gamma ν + gamma ν * gamma μ =
        (if μ = ν then 2 * eta μ else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (hg0h : (gamma 0).conjTranspose = gamma 0)
    (hg_dirac : ∀ μ : Fin 4, gamma 0 * (gamma μ).conjTranspose * gamma 0 = gamma μ)
    (m : ℕ) (μ : Fin 4) (T U : Matrix (Fin m) (Fin m) ℂ) (ψ : Fin m → Fin 4 → ℂ)
    (hT : T.conjTranspose = -T) (hU : U.conjTranspose * U = 1) :
    (ymCurrent μ T ψ).im = 0 ∧ ymCurrent μ (U * T * U.conjTranspose) (gaugeAct U ψ) = ymCurrent μ T ψ := by
  have hg0sq : gamma 0 * gamma 0 = 1 := by
    have := hcliff 0 0; simp [eta] at this
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using this)
  have hM_herm : (gamma 0 * gamma μ).conjTranspose = gamma 0 * gamma μ := by
    rw [Matrix.conjTranspose_mul, hg0h]
    calc (gamma μ).conjTranspose * gamma 0
        = (gamma 0 * gamma 0) * (gamma μ).conjTranspose * gamma 0 := by rw [hg0sq, one_mul]
      _ = gamma 0 * (gamma 0 * (gamma μ).conjTranspose * gamma 0) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = gamma 0 * gamma μ := by rw [hg_dirac μ]
  constructor
  · exact ymCurrent_im_zero (gamma 0 * gamma μ) hM_herm T hT ψ
  · simp only [ymCurrent]
    congr 1
    simp_rw [gauge_bilin (gamma 0 * gamma μ) U ψ ψ, Finset.mul_sum]
    calc ∑ α : Fin m, ∑ β : Fin m, ∑ ρ : Fin m, ∑ σ : Fin m,
          (U * T * U.conjTranspose) α β *
            (star (U α ρ) * U β σ * dotProduct (star (ψ ρ)) ((gamma 0 * gamma μ).mulVec (ψ σ)))
        = ∑ ρ : Fin m, ∑ σ : Fin m,
            (∑ α : Fin m, ∑ β : Fin m, star (U α ρ) * (U * T * U.conjTranspose) α β * U β σ) *
              dotProduct (star (ψ ρ)) ((gamma 0 * gamma μ).mulVec (ψ σ)) := by
            trans (∑ α : Fin m, ∑ ρ : Fin m, ∑ β : Fin m, ∑ σ : Fin m,
              (U * T * U.conjTranspose) α β *
                (star (U α ρ) * U β σ * dotProduct (star (ψ ρ)) ((gamma 0 * gamma μ).mulVec (ψ σ))))
            · apply Finset.sum_congr rfl; intro α _; exact Finset.sum_comm
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro ρ _
            trans (∑ α : Fin m, ∑ σ : Fin m, ∑ β : Fin m,
              (U * T * U.conjTranspose) α β *
                (star (U α ρ) * U β σ * dotProduct (star (ψ ρ)) ((gamma 0 * gamma μ).mulVec (ψ σ))))
            · apply Finset.sum_congr rfl; intro α _; exact Finset.sum_comm
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro σ _
            simp only [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro β _
            ring
      _ = ∑ ρ : Fin m, ∑ σ : Fin m,
            (U.conjTranspose * (U * T * U.conjTranspose) * U) ρ σ *
              dotProduct (star (ψ ρ)) ((gamma 0 * gamma μ).mulVec (ψ σ)) := by
            apply Finset.sum_congr rfl; intro ρ _
            apply Finset.sum_congr rfl; intro σ _
            congr 1
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
      _ = ∑ ρ : Fin m, ∑ σ : Fin m,
            T ρ σ * dotProduct (star (ψ ρ)) ((gamma 0 * gamma μ).mulVec (ψ σ)) := by
            have hconj : U.conjTranspose * (U * T * U.conjTranspose) * U = T := by
              calc U.conjTranspose * (U * T * U.conjTranspose) * U
                  = (U.conjTranspose * U) * T * (U.conjTranspose * U) := by simp only [Matrix.mul_assoc]
                _ = T := by rw [hU, one_mul, mul_one]
            rw [hconj]

end OMA.P_mo_128512

open OMA.P_mo_128512 OMA.S_mo_128512 in
theorem OMA.solution : type_of% @OMA.S_mo_128512.main := by
  have hcliff : ∀ μ ν : Fin 4,
      gamma μ * gamma ν + gamma ν * gamma μ =
        (if μ = ν then 2 * eta μ else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro μ ν; apply Matrix.ext; intro a b
    have hc := congrArg gToC (gammaZ_cliff μ ν a b)
    simp only [gToC_add, gToC_mul, ← gamma_eq_gToC] at hc
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_four]
    rw [show gamma μ a 0 * gamma ν 0 b + gamma μ a 1 * gamma ν 1 b + gamma μ a 2 * gamma ν 2 b +
        gamma μ a 3 * gamma ν 3 b +
        (gamma ν a 0 * gamma μ 0 b + gamma ν a 1 * gamma μ 1 b + gamma ν a 2 * gamma μ 2 b +
        gamma ν a 3 * gamma μ 3 b) =
        gamma μ a 0 * gamma ν 0 b + (gamma μ a 1 * gamma ν 1 b + (gamma μ a 2 * gamma ν 2 b +
        gamma μ a 3 * gamma ν 3 b)) +
        (gamma ν a 0 * gamma μ 0 b + (gamma ν a 1 * gamma μ 1 b + (gamma ν a 2 * gamma μ 2 b +
        gamma ν a 3 * gamma μ 3 b))) by ring, hc]
    by_cases h1 : μ = ν
    · subst h1
      by_cases h2 : a = b
      · subst h2; fin_cases μ <;> simp [gToC, eta_val]
      · simp [h2, gToC]
    · simp [h1, gToC]
  have hg0h : (gamma 0).conjTranspose = gamma 0 := by
    apply Matrix.ext; intro a b
    simp only [Matrix.conjTranspose_apply, gamma_val]
    fin_cases a <;> fin_cases b <;> simp
  have hgkh : ∀ k : Fin 4, k ≠ 0 → (gamma k).conjTranspose = -gamma k := by
    intro k hk; apply Matrix.ext; intro a b
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, gamma_val]
    fin_cases k
    · exact (hk rfl).elim
    all_goals (fin_cases a <;> fin_cases b <;> simp [Complex.star_def, Complex.conj_I])
  have hg_dirac : ∀ μ : Fin 4, gamma 0 * (gamma μ).conjTranspose * gamma 0 = gamma μ := by
    intro μ
    have hg0sq : gamma 0 * gamma 0 = 1 := by
      have := hcliff 0 0; simp [eta] at this
      have h2 : (2 : ℂ) • (gamma 0 * gamma 0) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        simpa [two_smul] using this
      exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
    by_cases h0 : μ = 0
    · subst h0; rw [hg0h, hg0sq, one_mul]
    · rw [hgkh μ h0]
      have hac : gamma μ * gamma 0 = -(gamma 0 * gamma μ) := by
        have := hcliff 0 μ; rw [if_neg (Ne.symm h0), zero_smul] at this
        exact eq_neg_of_add_eq_zero_right this
      rw [mul_neg, neg_mul, mul_assoc, hac, mul_neg, neg_neg, ← mul_assoc, hg0sq, one_mul]
  have hg5_eq : gamma5 = Matrix.diagonal ![-1, -1, 1, 1] := by
    apply Matrix.ext; intro a b
    have h01 : ∀ i j, (gamma 0 * gamma 1) i j = gToC (gMatMul (gammaZ 0) (gammaZ 1) i j) :=
      gMatMul_eq _ _ _ _ (gamma_eq_gToC 0) (gamma_eq_gToC 1)
    have h012 : ∀ i j, (gamma 0 * gamma 1 * gamma 2) i j =
        gToC (gMatMul (gMatMul (gammaZ 0) (gammaZ 1)) (gammaZ 2) i j) :=
      gMatMul_eq _ _ _ _ h01 (gamma_eq_gToC 2)
    have h0123 : ∀ i j, (gamma 0 * gamma 1 * gamma 2 * gamma 3) i j =
        gToC (gMatMul (gMatMul (gMatMul (gammaZ 0) (gammaZ 1)) (gammaZ 2)) (gammaZ 3) i j) :=
      gMatMul_eq _ _ _ _ h012 (gamma_eq_gToC 3)
    have hI : Complex.I = gToC (0, 1) := by simp [gToC]
    simp only [gamma5, Matrix.smul_apply, smul_eq_mul, h0123, hI, ← gToC_mul, gammaZ_g5,
      Matrix.diagonal_apply, diag5_val]
    by_cases hab : a = b
    · subst hab; fin_cases a <;> simp [gToC]
    · simp [hab, gToC]
  have hg5_sq : gamma5 * gamma5 = 1 := by
    rw [hg5_eq]; apply Matrix.ext; intro a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_four, diag5_val]
    fin_cases a <;> fin_cases b <;> simp
  have hg5_h : gamma5.conjTranspose = gamma5 := by
    rw [hg5_eq]; apply Matrix.ext; intro a b
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, diag5_val]
    fin_cases a <;> fin_cases b <;> simp
  have hg5_ac : ∀ μ : Fin 4, gamma5 * gamma μ = -(gamma μ * gamma5) := by
    intro μ; rw [hg5_eq]; apply Matrix.ext; intro a b
    have hgl : ((Matrix.diagonal ![-1, -1, 1, 1] : Matrix (Fin 4) (Fin 4) ℂ) * gamma μ) a b =
        (match a.val with | 0 | 1 => (-1 : ℂ) | _ => 1) * gamma μ a b := by
      rw [Matrix.diagonal_mul, diag5_val]
    have hgr : (gamma μ * (Matrix.diagonal ![-1, -1, 1, 1] : Matrix (Fin 4) (Fin 4) ℂ)) a b =
        gamma μ a b * (match b.val with | 0 | 1 => (-1 : ℂ) | _ => 1) := by
      rw [Matrix.mul_diagonal, diag5_val]
    rw [Matrix.neg_apply, hgl, hgr, gamma_val]
    fin_cases μ <;> fin_cases a <;> fin_cases b <;>
      (simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ,
         mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, neg_zero])
  have hg5_tr : gamma5.trace = 0 := by
    rw [hg5_eq]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  refine ⟨hcliff, ⟨hg0h, hgkh, hg_dirac⟩, ⟨hg5_eq, hg5_sq, hg5_h, hg5_ac, hg5_tr⟩, ?_, ?_, ?_, ?_⟩
  · -- Chiral projectors P_+, P_-
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [projP, projM, ← smul_add]; rw [show (1 + gamma5) + (1 - gamma5) = (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]; norm_num
    · simp only [projP, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hg5_sq]
      rw [show (1 + gamma5) + (gamma5 + 1) = (2 : ℂ) • (1 + gamma5) by rw [two_smul]; abel, smul_smul]; norm_num
    · simp only [projM, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hg5_sq]
      rw [show (1 - gamma5) - (gamma5 - 1) = (2 : ℂ) • (1 - gamma5) by rw [two_smul]; abel, smul_smul]; norm_num
    · simp only [projP, projM, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hg5_sq]
      rw [show (1 + gamma5) - (gamma5 + 1) = (0 : Matrix (Fin 4) (Fin 4) ℂ) by abel, smul_zero]
    · simp only [projP, projM, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hg5_sq]
      rw [show (1 - gamma5) + (gamma5 - 1) = (0 : Matrix (Fin 4) (Fin 4) ℂ) by abel, smul_zero]
    · simp [projP, Matrix.conjTranspose_smul, hg5_h]
    · simp [projM, Matrix.conjTranspose_smul, hg5_h]
    · simp [projP, Matrix.trace_smul, hg5_tr, Matrix.trace_one]; norm_num
    · simp [projM, Matrix.trace_smul, hg5_tr, Matrix.trace_one]; norm_num
  · -- Lorentz spinor generators Σ^{μν}
    intro μ ν
    have hskew : (gamma 0 * spinGen μ ν).conjTranspose = -(gamma 0 * spinGen μ ν) := by
      have hstar4 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by simp
      calc (gamma 0 * spinGen μ ν).conjTranspose
          = (1 / 4 : ℂ) • ((gamma 0 * (gamma μ * gamma ν)).conjTranspose -
              (gamma 0 * (gamma ν * gamma μ)).conjTranspose) := by
                simp [spinGen, Matrix.mul_smul, Matrix.conjTranspose_smul, mul_sub, hstar4]
        _ = (1 / 4 : ℂ) • ((gamma 0 * (gamma ν * gamma μ)) - (gamma 0 * (gamma μ * gamma ν))) := by
                have hpos : ∀ a b : Fin 4, (gamma 0 * (gamma a * gamma b)).conjTranspose =
                    gamma 0 * (gamma b * gamma a) := by
                  intro a b
                  have hg0sq : gamma 0 * gamma 0 = 1 := by
                    have := hcliff 0 0; simp [eta] at this
                    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using this)
                  calc (gamma 0 * (gamma a * gamma b)).conjTranspose
                      = (gamma b).conjTranspose * (gamma a).conjTranspose * (gamma 0).conjTranspose := by
                          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                    _ = gamma 0 * (gamma 0 * (gamma b).conjTranspose * gamma 0) *
                          (gamma 0 * (gamma a).conjTranspose * gamma 0) := by
                          rw [hg0h]
                          calc (gamma b).conjTranspose * (gamma a).conjTranspose * gamma 0
                              = (gamma 0 * gamma 0) * (gamma b).conjTranspose * (gamma 0 * gamma 0) *
                                  (gamma a).conjTranspose * gamma 0 := by rw [hg0sq, one_mul, mul_one]
                            _ = _ := by simp only [Matrix.mul_assoc]
                    _ = gamma 0 * (gamma b * gamma a) := by rw [hg_dirac b, hg_dirac a, Matrix.mul_assoc]
                rw [hpos μ ν, hpos ν μ]
        _ = -(gamma 0 * spinGen μ ν) := by
                simp only [spinGen, Matrix.mul_smul, mul_sub, ← smul_neg]; congr 1; abel
    have hg5_ac' : ∀ μ : Fin 4, gamma μ * gamma5 = -(gamma5 * gamma μ) := fun μ => by
      rw [hg5_ac μ, neg_neg]
    have hcomm5 : spinGen μ ν * gamma5 = gamma5 * spinGen μ ν := by
      simp only [spinGen, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
      congr 1
      have h2 : ∀ a b : Fin 4, gamma a * gamma b * gamma5 = gamma5 * (gamma a * gamma b) := fun a b => by
        calc gamma a * gamma b * gamma5
            = gamma a * (gamma b * gamma5) := by rw [Matrix.mul_assoc]
          _ = gamma a * -(gamma5 * gamma b) := by rw [hg5_ac' b]
          _ = -(gamma a * gamma5) * gamma b := by simp [Matrix.mul_assoc]
          _ = gamma5 * gamma a * gamma b := by rw [hg5_ac' a, neg_neg]
          _ = gamma5 * (gamma a * gamma b) := by rw [Matrix.mul_assoc]
      rw [h2 μ ν, h2 ν μ]
    refine ⟨hskew, hcomm5, fun ψ φ => ?_⟩
    simp only [diracPair]
    have h1 : dotProduct (star ((spinGen μ ν).mulVec ψ)) ((gamma 0).mulVec φ) =
        dotProduct (star ψ) ((spinGen μ ν).conjTranspose * gamma 0 |>.mulVec φ) := by
      rw [← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      ring
    have h2 : (spinGen μ ν).conjTranspose * gamma 0 = -(gamma 0 * spinGen μ ν) := by
      have hs := hskew
      rw [Matrix.conjTranspose_mul, hg0h] at hs
      exact hs
    rw [h1, h2, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec, add_neg_cancel]
  · -- Reality of scalar, pseudoscalar, vector, axial currents, and positivity of J^0
    intro ψ
    have hg0sq : gamma 0 * gamma 0 = 1 := by
      have := hcliff 0 0; simp [eta] at this
      exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using this)
    refine ⟨im_eq_zero_of_herm (gamma 0) hg0h ψ,
      herm_mul_eq_zero (gamma 0 * gamma5) (by
        rw [Matrix.conjTranspose_mul, hg5_h, hg0h, hg5_ac 0]) ψ,
      fun μ => im_eq_zero_of_herm (gamma 0 * gamma μ) (by
        rw [Matrix.conjTranspose_mul, hg0h]
        calc (gamma μ).conjTranspose * gamma 0
            = gamma 0 * (gamma 0 * (gamma μ).conjTranspose * gamma 0) := by
                simp only [← Matrix.mul_assoc, hg0sq, one_mul]
          _ = gamma 0 * gamma μ := by rw [hg_dirac μ]) ψ,
      fun μ => im_eq_zero_of_herm (gamma 0 * gamma μ * gamma5) (by
        have hgmh : (gamma μ).conjTranspose * gamma 0 = gamma 0 * gamma μ := by
          calc (gamma μ).conjTranspose * gamma 0
              = gamma 0 * (gamma 0 * (gamma μ).conjTranspose * gamma 0) := by
                  simp only [← Matrix.mul_assoc, hg0sq, one_mul]
            _ = gamma 0 * gamma μ := by rw [hg_dirac μ]
        calc (gamma 0 * gamma μ * gamma5).conjTranspose
            = gamma5.conjTranspose * ((gamma μ).conjTranspose * (gamma 0).conjTranspose) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = gamma5 * (gamma 0 * gamma μ) := by rw [hg5_h, hg0h, hgmh]
          _ = -(gamma 0 * gamma5) * gamma μ := by rw [← Matrix.mul_assoc, hg5_ac 0]
          _ = gamma 0 * -(gamma5 * gamma μ) := by simp [Matrix.mul_assoc]
          _ = gamma 0 * (gamma μ * gamma5) := by rw [hg5_ac μ, neg_neg]
          _ = gamma 0 * gamma μ * gamma5 := by rw [Matrix.mul_assoc]) ψ,
      ?_⟩
    rw [hg0sq, Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, Fin.sum_univ_four, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  · exact ym_part hcliff hg0h hg_dirac

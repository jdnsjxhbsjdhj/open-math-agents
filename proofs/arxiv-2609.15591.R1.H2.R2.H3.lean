import OMAReductions.R_arxiv_2609_15591_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2609_15591_R1_H2_R2_H3

open Matrix OMA.S_arxiv_2609_15591

lemma eig_norm {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (hM : Mᵀ = M) (r : ℝ)
    (h : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' M) μ → |μ| ≤ r) (x : V → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ r ^ 2 * (x ⬝ᵥ x) := by
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM]
  set b := hH.eigenvectorBasis with hb
  have hP : ∀ y : V → ℝ, y ⬝ᵥ y = ∑ i, ((b i).ofLp ⬝ᵥ y) ^ 2 := by
    intro y
    have h1 := b.sum_sq_norm_inner_right (WithLp.toLp 2 y)
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [show y ⬝ᵥ y = ∑ i, y i ^ 2 from Finset.sum_congr rfl fun i _ => (sq (y i)).symm, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hE : ∀ i, (b i).ofLp ⬝ᵥ (M *ᵥ x) = hH.eigenvalues i * ((b i).ofLp ⬝ᵥ x) := by
    intro i
    have h1 : M *ᵥ (b i).ofLp = hH.eigenvalues i • (b i).ofLp := hH.mulVec_eigenvectorBasis i
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, h1, smul_dotProduct, smul_eq_mul]
  have hB : ∀ i, |hH.eigenvalues i| ≤ r := by
    intro i
    apply h
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (b i).ofLp)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · rw [Matrix.toLin'_apply]; exact hH.mulVec_eigenvectorBasis i
    · intro h0
      apply b.orthonormal.ne_zero i
      ext j; simpa using congrFun h0 j
  rw [hP, hP x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hE, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [neg_abs_le (hH.eigenvalues i), hB i])
    (le_trans (le_abs_self _) (hB i))) (sq_nonneg _)

lemma comm_key {V : Type} [Fintype V] [DecidableEq V] (B C : Matrix V V ℝ) (D : V → ℝ)
    (hD : ∀ v, D v * D v = 1) (hB : Bᵀ = B) (hC : Cᵀ = C) (hBC : B * C = C * B)
    (hDB : diagonal D * B = -(B * diagonal D)) (hDC : diagonal D * C = C * diagonal D) (β γ : ℝ)
    (nB : ∀ x : V → ℝ, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ β ^ 2 * (x ⬝ᵥ x))
    (nC : ∀ x : V → ℝ, (C *ᵥ x) ⬝ᵥ (C *ᵥ x) ≤ γ ^ 2 * (x ⬝ᵥ x)) (μ : ℝ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' (B + diagonal D * C)) μ) :
    μ ^ 2 ≤ β ^ 2 + γ ^ 2 := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have h1 : (B + diagonal D * C) *ᵥ x = μ • x := by
    have h0 := hx.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h0
  have hDD : diagonal D * diagonal D = (1 : Matrix V V ℝ) := by
    rw [diagonal_mul_diagonal]; simp [hD]
  have hT : (B + diagonal D * C)ᵀ = B + diagonal D * C := by
    rw [transpose_add, transpose_mul, diagonal_transpose, hB, hC, hDC]
  have hsq : (B + diagonal D * C) * (B + diagonal D * C) = B * B + C * C := by
    have e1 : B * (diagonal D * C) = -(diagonal D * (B * C)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDB, Matrix.neg_mul, neg_neg]
    have e2 : diagonal D * C * (diagonal D * C) = C * C := by
      calc diagonal D * C * (diagonal D * C) = C * diagonal D * (diagonal D * C) := by rw [← hDC]
        _ = C * (diagonal D * diagonal D) * C := by simp only [Matrix.mul_assoc]
        _ = C * C := by rw [hDD, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1, e2, Matrix.mul_assoc, hBC]
    abel
  have hq : ∀ (M : Matrix V V ℝ), Mᵀ = M → (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((M * M) *ᵥ x) := by
    intro M hM
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x M, ← Matrix.mulVec_transpose, hM]
  have h2 : μ ^ 2 * (x ⬝ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) + (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [hq B hB, hq C hC, ← dotProduct_add, ← Matrix.add_mulVec, ← hsq, ← hq _ hT, h1]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hpos : 0 < x ⬝ᵥ x := by
    have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine lt_of_le_of_ne h0 fun h' => hx.2 (dotProduct_self_eq_zero.1 h'.symm)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [h2, add_mul]
  exact add_le_add (nB x) (nC x)

open scoped Kronecker

lemma signedAdj_transpose {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → V → ℝ) (hσ : IsSigning G σ) :
    (signedAdj G σ)ᵀ = signedAdj G σ := by
  ext u v
  simp only [signedAdj, Matrix.transpose_apply, Matrix.of_apply, G.adj_comm v u, hσ.1 v u]

lemma sol : OMA.R_arxiv_2609_15591_R1_H2_R2.H3 := by
  intro V₁ V₂ _ _ _ _ G₁ G₂ _ _ _ hcol r₁ r₂ r hr hsum h₁ h₂
  obtain ⟨σ₁, hσ₁, hb₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hb₂⟩ := h₂
  obtain ⟨col⟩ := hcol
  set s : V₁ → ℝ := fun a => if col a = 0 then 1 else -1 with hs
  have hs2 : ∀ a, s a = 1 ∨ s a = -1 := by
    intro a; simp only [hs]; split_ifs <;> simp
  have hss : ∀ a, s a * s a = 1 := by
    intro a; rcases hs2 a with h | h <;> rw [h] <;> norm_num
  have hanti : ∀ a b, G₁.Adj a b → s a = -s b := by
    intro a b hab
    have hne := col.valid hab
    have : (col b = 0) ↔ ¬ (col a = 0) := by
      generalize col a = p at *
      generalize col b = q at *
      revert p q; decide
    simp only [hs]
    by_cases h0 : col a = 0
    · have h0' : ¬ col b = 0 := fun h => (this.1 h) h0
      simp [h0, h0']
    · have h0' : col b = 0 := this.2 h0
      simp [h0, h0']
  set A₁ := signedAdj G₁ σ₁ with hA₁
  set A₂ := signedAdj G₂ σ₂ with hA₂
  have t₁ : A₁ᵀ = A₁ := signedAdj_transpose G₁ σ₁ hσ₁
  have t₂ : A₂ᵀ = A₂ := signedAdj_transpose G₂ σ₂ hσ₂
  refine ⟨fun p q => if p.2 = q.2 then σ₁ p.1 q.1 else
    if p.1 = q.1 then s p.1 * σ₂ p.2 q.2 else 0, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩
    simp only
    by_cases h1 : b = b'
    · simp [h1, hσ₁.1 a a']
    · by_cases h2 : a = a'
      · simp [h1, Ne.symm h1, h2, hσ₂.1 b b']
      · simp [h1, Ne.symm h1, h2, Ne.symm h2]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    simp only [SimpleGraph.boxProd_adj] at hab
    rcases hab with ⟨h, h'⟩ | ⟨h, h'⟩
    · simpa [h'] using hσ₁.2 a a' h
    · have hne : ¬ b = b' := h.ne
      simp only [hne, if_false, h', if_true]
      rcases hs2 a' with h1 | h1 <;> rcases hσ₂.2 b b' h with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · intro μ hμ
    have hA : signedAdj (G₁ □ G₂) (fun p q => if p.2 = q.2 then σ₁ p.1 q.1 else
        if p.1 = q.1 then s p.1 * σ₂ p.2 q.2 else 0) =
        A₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ) + diagonal (fun p : V₁ × V₂ => s p.1) *
          ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ A₂) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [signedAdj, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.kroneckerMap_apply, SimpleGraph.boxProd_adj, hA₁, hA₂, Matrix.one_apply]
      by_cases h1 : b = b'
      · subst h1; simp
      · by_cases h2 : a = a'
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hA] at hμ
    have key := comm_key (A₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ A₂)
      (fun p => s p.1) (fun p => hss p.1)
      (by rw [← Matrix.kroneckerMap_transpose, t₁, Matrix.transpose_one])
      (by rw [← Matrix.kroneckerMap_transpose, t₂, Matrix.transpose_one])
      (by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp)
      (by
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp only [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal,
          Matrix.kroneckerMap_apply, hA₁, signedAdj, Matrix.of_apply]
        by_cases h1 : G₁.Adj a a'
        · rw [hanti a a' h1]; ring
        · simp [h1])
      (by
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        by_cases h1 : a = a'
        · subst h1; ring
        · simp [h1])
      r₁ r₂
      (by
        intro x
        have e1 : ∀ a b, ((A₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ)) *ᵥ x) (a, b) =
            (A₁ *ᵥ fun a' => x (a', b)) a := by
          intro a b
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
        have e2 := fun b => eig_norm A₁ t₁ r₁ hb₁ fun a' => x (a', b)
        simp only [dotProduct, Fintype.sum_prod_type_right, e1] at e2 ⊢
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => e2 b)
      (by
        intro x
        have e1 : ∀ a b, (((1 : Matrix V₁ V₁ ℝ) ⊗ₖ A₂) *ᵥ x) (a, b) =
            (A₂ *ᵥ fun b' => x (a, b')) b := by
          intro a b
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
            Matrix.one_apply, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ h; simp [Ne.symm h]
          · simp
        have e2 := fun a => eig_norm A₂ t₂ r₂ hb₂ fun b' => x (a, b')
        simp only [dotProduct, Fintype.sum_prod_type, e1] at e2 ⊢
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => e2 a) μ hμ
    exact abs_le_of_sq_le_sq (key.trans hsum) hr

end OMA.P_arxiv_2609_15591_R1_H2_R2_H3

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R2.H3 :=
  OMA.P_arxiv_2609_15591_R1_H2_R2_H3.sol

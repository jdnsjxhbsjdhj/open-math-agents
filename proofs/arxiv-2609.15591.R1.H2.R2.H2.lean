import OMAReductions.R_arxiv_2609_15591_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2609_15591_R1_H2_R2_H2

open Matrix OMA.S_arxiv_2609_15591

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

lemma deg_norm {V : Type} [Fintype V] (P : V → V → Prop) [∀ u v, Decidable (P u v)]
    (hP : ∀ u v, P u v → P v u) (b : ℕ)
    (hb : ∀ u, (Finset.univ.filter fun v => P u v).card = b) (x : V → ℝ) :
    ((Matrix.of fun u v => if P u v then (1 : ℝ) else 0) *ᵥ x) ⬝ᵥ
      ((Matrix.of fun u v => if P u v then (1 : ℝ) else 0) *ᵥ x) ≤ (b : ℝ) ^ 2 * (x ⬝ᵥ x) := by
  have hs : ∀ u, (∑ v, if P u v then (1 : ℝ) else 0) = b := by
    intro u; rw [← hb u]; simp
  have h1 : ∀ u, (∑ v, (if P u v then (1 : ℝ) else 0) * x v) ^ 2 ≤
      b * ∑ v, (if P u v then (1 : ℝ) else 0) * x v ^ 2 := by
    intro u
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => if P u v then (1 : ℝ) else 0)
      (fun v => (if P u v then (1 : ℝ) else 0) * x v)
    calc (∑ v, (if P u v then (1 : ℝ) else 0) * x v) ^ 2
        = (∑ v, (if P u v then (1 : ℝ) else 0) * ((if P u v then (1 : ℝ) else 0) * x v)) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ ≤ _ := this
      _ = _ := by
          rw [← hs u]
          congr 1
          · exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
          · exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  calc _ = ∑ u, (∑ v, (if P u v then (1 : ℝ) else 0) * x v) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, sq]
    _ ≤ ∑ u, (b * ∑ v, (if P u v then (1 : ℝ) else 0) * x v ^ 2) :=
        Finset.sum_le_sum fun u _ => h1 u
    _ = b * ∑ v, (∑ u, if P v u then (1 : ℝ) else 0) * x v ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        have : P u v ↔ P v u := ⟨hP u v, hP v u⟩
        simp [this]
    _ = _ := by
        simp_rw [hs]
        rw [← Finset.mul_sum, ← mul_assoc, sq]
        congr 1
        exact Finset.sum_congr rfl fun v _ => sq _

lemma sol : OMA.R_arxiv_2609_15591_R1_H2_R2.H2 := by
  intro d V _ _ G _ hcut
  obtain ⟨f, b, c, hbc, hb, hc, hcomm⟩ := hcut
  set D : V → ℝ := fun v => if f v then 1 else -1 with hDdef
  set B : Matrix V V ℝ := Matrix.of fun u v => if (G.Adj u v ∧ f u ≠ f v) then (1 : ℝ) else 0
    with hBdef
  set C : Matrix V V ℝ := Matrix.of fun u v => if (G.Adj u v ∧ f u = f v) then (1 : ℝ) else 0
    with hCdef
  have hD : ∀ v, D v * D v = 1 := by
    intro v; simp only [hDdef]; split_ifs <;> norm_num
  have hs1 : ∀ u v, (G.Adj u v ∧ f u ≠ f v) → (G.Adj v u ∧ f v ≠ f u) :=
    fun u v h => ⟨h.1.symm, h.2.symm⟩
  have hs2 : ∀ u v, (G.Adj u v ∧ f u = f v) → (G.Adj v u ∧ f v = f u) :=
    fun u v h => ⟨h.1.symm, h.2.symm⟩
  refine ⟨fun u v => if f u = f v then D u else 1, ⟨fun u v => ?_, fun u v _ => ?_⟩, ?_⟩
  · by_cases h : f u = f v
    · simp [h, hDdef]
    · simp [h, Ne.symm h]
  · by_cases h : f u = f v
    · simp only [h, if_true, hDdef]
      split_ifs <;> simp
    · simp [h]
  · intro μ hμ
    have hA : signedAdj G (fun u v => if f u = f v then D u else 1) = B + diagonal D * C := by
      ext u v
      simp only [signedAdj, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul, hBdef, hCdef]
      by_cases h1 : G.Adj u v <;> by_cases h2 : f u = f v <;> simp [h1, h2]
    rw [hA] at hμ
    have key := comm_key B C D hD
      (by
        ext u v
        have : (G.Adj v u ∧ f v ≠ f u) ↔ (G.Adj u v ∧ f u ≠ f v) := ⟨hs1 v u, hs1 u v⟩
        simp only [Matrix.transpose_apply, hBdef, Matrix.of_apply, this])
      (by
        ext u v
        have : (G.Adj v u ∧ f v = f u) ↔ (G.Adj u v ∧ f u = f v) := ⟨hs2 v u, hs2 u v⟩
        simp only [Matrix.transpose_apply, hCdef, Matrix.of_apply, this])
      (by
        ext u w
        have e1 : (B * C) u w = ((Finset.univ.filter fun v =>
            (G.Adj u v ∧ f u ≠ f v) ∧ (G.Adj v w ∧ f v = f w)).card : ℝ) := by
          rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [hBdef, hCdef, Matrix.of_apply]
          by_cases h1 : (G.Adj u v ∧ f u ≠ f v) <;> by_cases h2 : (G.Adj v w ∧ f v = f w) <;>
            simp only [h1, h2, and_true, true_and, and_false, false_and, if_true, if_false] <;> simp
        have e2 : (C * B) u w = ((Finset.univ.filter fun v =>
            (G.Adj u v ∧ f u = f v) ∧ (G.Adj v w ∧ f v ≠ f w)).card : ℝ) := by
          rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [hBdef, hCdef, Matrix.of_apply]
          by_cases h1 : (G.Adj u v ∧ f u = f v) <;> by_cases h2 : (G.Adj v w ∧ f v ≠ f w) <;>
            simp only [h1, h2, and_true, true_and, and_false, false_and, if_true, if_false] <;> simp
        rw [e1, e2, hcomm u w])
      (by
        ext u v
        simp only [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal, hBdef,
          Matrix.of_apply, hDdef]
        by_cases h1 : G.Adj u v <;> cases h2 : f u <;> cases h3 : f v <;> simp [h1])
      (by
        ext u v
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hCdef, Matrix.of_apply, hDdef]
        by_cases h1 : G.Adj u v <;> cases h2 : f u <;> cases h3 : f v <;> simp [h1])
      b c (deg_norm _ hs1 b hb) (deg_norm _ hs2 c hc) μ hμ
    have hbc' : (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + 4 ≤ 4 * d := by exact_mod_cast hbc
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg (b : ℝ), sq_nonneg (c : ℝ)])]
    linarith

end OMA.P_arxiv_2609_15591_R1_H2_R2_H2

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R2.H2 :=
  OMA.P_arxiv_2609_15591_R1_H2_R2_H2.sol

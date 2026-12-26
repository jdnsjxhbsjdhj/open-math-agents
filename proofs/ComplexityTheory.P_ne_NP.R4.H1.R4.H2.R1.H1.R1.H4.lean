import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1
-- Credit: @NotoriousPyro

open Finset
open scoped BigOperators

private lemma h4ExpectProd {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Finset.expect_univ, Fintype.card_prod, Fintype.sum_prod_type,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Nat.cast_mul, mul_inv,
    Finset.mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  push_cast
  ring

private lemma h4ExpectSub {α : Type*} [Fintype α] (f g : α → ℚ) :
    (𝔼 x : α, (f x - g x)) = (𝔼 x : α, f x) - 𝔼 x : α, g x := by
  exact Finset.expect_sub_distrib Finset.univ f g

private lemma h4CardProd {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    (Fintype.card α : ℚ) * (Fintype.card β : ℚ) *
      (𝔼 a : α, 𝔼 b : β, f a b) =
    ∑ a : α, ∑ b : β, f a b := by
  let F : α × β → ℚ := fun p => f p.1 p.2
  have h := Fintype.card_mul_expect F
  rw [Fintype.card_prod] at h
  rw [h4ExpectProd] at h
  simpa [F, Fintype.sum_prod_type, Nat.cast_mul, mul_assoc] using h

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1.H4 := by
  classical
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1.H4
  intro Z Seeds _ _ _ _ n k r hn hr obs base hbase hsmall hshift
  let B : ℚ := 1 / (n : ℚ) ^ (k + 1)
  let A : ℕ → ℚ := fun j => 𝔼 z : Z, 𝔼 θ : Seeds, ((obs z θ j).toNat : ℚ)
  let C : ℚ := (Fintype.card Z : ℚ) * (Fintype.card Seeds : ℚ)
  let T : ℚ := ∑ z : Z, ∑ j ∈ range r, ∑ θ : Seeds, ((obs z θ j).toNat : ℚ)
  let S : ℚ := ∑ θ : Seeds, ∑ z : Z, ∑ j ∈ range r, ((obs z θ j).toNat : ℚ)
  let N : ℕ := ∑ θ : Seeds, ∑ z : Z, ∑ j ∈ range r, (obs z θ j).toNat
  have hA (j : ℕ) (hj : j < r) : A j < 2 * B := by
    have h := hshift j hj
    rw [h4ExpectSub] at h
    rw [hbase j] at h
    change A j - (𝔼 z : Z, base z r) < B at h
    have hs : (𝔼 z : Z, base z r) < B := by
      exact hsmall
    linarith
  have hrange : (range r).Nonempty := ⟨0, Finset.mem_range.mpr hr⟩
  have hsum : ∑ j ∈ range r, A j < ∑ j ∈ range r, (2 * B) := by
    apply Finset.sum_lt_sum_of_nonempty hrange
    intro j hj
    exact hA j (Finset.mem_range.mp hj)
  have hsum' : ∑ j ∈ range r, A j < (r : ℚ) * (2 * B) := by
    simpa [nsmul_eq_mul, mul_comm] using hsum
  have hC : 0 < C := by
    dsimp [C]
    have hZ : 0 < (Fintype.card Z : ℚ) := by
      exact_mod_cast (Fintype.card_pos (α := Z))
    have hS : 0 < (Fintype.card Seeds : ℚ) := by
      exact_mod_cast (Fintype.card_pos (α := Seeds))
    exact mul_pos hZ hS
  have hnQ : (0 : ℚ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hn2Q : (2 : ℚ) ≤ n := by
    exact_mod_cast hn
  have hpow : 0 < (n : ℚ) ^ k := pow_pos hnQ k
  have hB : B * (n : ℚ) ^ k = 1 / (n : ℚ) := by
    dsimp [B]
    rw [pow_succ]
    have hnk : (n : ℚ) ^ k ≠ 0 := ne_of_gt hpow
    field_simp [ne_of_gt hnQ, hnk]
    <;> ring
  have hprod (j : ℕ) : C * A j = ∑ z : Z, ∑ θ : Seeds, ((obs z θ j).toNat : ℚ) := by
    simpa [C, A] using
      (h4CardProd (fun z : Z => fun θ : Seeds => ((obs z θ j).toNat : ℚ)))
  have hCT : C * (∑ j ∈ range r, A j) = T := by
    calc
      C * (∑ j ∈ range r, A j) = ∑ j ∈ range r, C * A j := by
        rw [Finset.mul_sum]
      _ = ∑ j ∈ range r, ∑ z : Z, ∑ θ : Seeds, ((obs z θ j).toNat : ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hprod j
      _ = T := by
        dsimp [T]
        rw [Finset.sum_comm]
  have hTS : T = S := by
    dsimp [T, S]
    rw [Finset.sum_comm_cycle]
  have hT : T < C * ((r : ℚ) * (2 * B)) := by
    rw [← hCT]
    exact mul_lt_mul_of_pos_left hsum' hC
  have hTbound : T * (n : ℚ) ^ k < C * (r : ℚ) * (2 * (1 / (n : ℚ))) := by
    calc
      T * (n : ℚ) ^ k < (C * ((r : ℚ) * (2 * B))) * (n : ℚ) ^ k :=
        mul_lt_mul_of_pos_right hT hpow
      _ = C * (r : ℚ) * (2 * (B * (n : ℚ) ^ k)) := by ring
      _ = C * (r : ℚ) * (2 * (1 / (n : ℚ))) := by rw [hB]
  have hfactor : 2 * (1 / (n : ℚ)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ hnQ]
    simpa using hn2Q
  have hCr : 0 ≤ C * (r : ℚ) :=
    mul_nonneg (le_of_lt hC) (by exact_mod_cast (Nat.zero_le r))
  have hRHS : C * (r : ℚ) * (2 * (1 / (n : ℚ))) ≤ C * (r : ℚ) := by
    have h := mul_le_mul_of_nonneg_left hfactor hCr
    simpa using h
  have hFinalQ : T * (n : ℚ) ^ k < C * (r : ℚ) :=
    lt_of_lt_of_le hTbound hRHS
  have hcast : (N : ℚ) = S := by
    simp [N, S]
  have hGoalQ : (N : ℚ) * (n : ℚ) ^ k <
      (Fintype.card Z : ℚ) * (Fintype.card Seeds : ℚ) * (r : ℚ) := by
    rw [hcast, ← hTS]
    simpa [C, mul_assoc] using hFinalQ
  change N * n ^ k < Fintype.card Z * Fintype.card Seeds * r
  exact_mod_cast hGoalQ

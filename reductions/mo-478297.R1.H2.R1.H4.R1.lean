import OMAReductions.R_mo_478297_R1_H2_R1
import Mathlib

/-!
Reduction of `mo-478297.R1.H2.R1.H4` (uniform amplified commutator bound for separable Type II_1
factors) to four modular single-operator distance-to-commutant hypotheses for self-adjoint
operators:

- `H1`: Approximately finite-dimensional (hyperfinite / AFD) separable Type II_1 factors satisfy
  the sharp distance-to-commutant bound `d(T, M') <= ||delta_T|_M||` for every self-adjoint `T`.
- `H2`: Separable Type II_1 factors admitting a cyclic vector satisfy `d(T, M') <= C_2 ||delta_T|_M||`
  for a universal constant `C_2 > 0` (Christensen 1982, Cor. 5.4).
- `H3`: Separable Type II_1 factors with Murray-von Neumann Property Gamma satisfy
  `d(T, M') <= C_3 ||delta_T|_M||` for a universal constant `C_3 > 0` (Christensen 1986;
  Christensen-Pop-Sinclair-Smith 2003).
- `H4`: Full (non-Gamma, non-AFD) separable Type II_1 factors without a cyclic vector satisfy
  `d(T, M') <= C_4 ||delta_T|_M||` for a universal constant `C_4 > 0`.

Given `H1`--`H4`, `main` eliminates all matrix amplifications (`n`, `Matrix`, `PiLp 2`, `D`, `Q`)
via the elementary bound `||D * Q - Q * D|| <= 2 * d(T, M') * ||Q||`, decomposes any `T` into its
self-adjoint real and imaginary parts `T = A + I • B` with `||delta_A|_M||, ||delta_B|_M|| <=
||delta_T|_M||` and `d(T, M') <= d(A, M') + d(B, M')`, and dispatches across the four structural
classes to derive `OMA.R_mo_478297_R1_H2_R1.H4` with constant `4 * max 1 (max C_2 (max C_3 C_4))`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1

open OMA.R_mo_478297_R1_H2_R1
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

/-- Hyperfinite (AFD) separable Type II_1 factors satisfy the sharp distance-to-commutant bound
with constant `1` for every self-adjoint operator `T`. -/
def H1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
    (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
    (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
    (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
    (∃ F : ℕ → StarSubalgebra ℂ (K →L[ℂ] K),
      (∀ m, FiniteDimensional ℂ (F m)) ∧
      (∀ m, F m ≤ F (m + 1)) ∧
      (∀ m, (F m : Set (K →L[ℂ] K)) ⊆ M) ∧
      Set.centralizer (⋃ m, (F m : Set (K →L[ℂ] K))) =
        Set.centralizer (M : Set (K →L[ℂ] K))) →
    ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
      sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
        sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

/-- Separable Type II_1 factors with a cyclic vector satisfy the distance-to-commutant bound with
a universal constant `C > 0` for every self-adjoint operator `T`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
      (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
        ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
      (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
      (∃ ξ : K, DenseRange (fun x : M => (x : K →L[ℂ] K) ξ)) →
      ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
        sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
          C * sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

/-- Separable Type II_1 factors with Murray-von Neumann Property Gamma satisfy the
distance-to-commutant bound with a universal constant `C > 0` for every self-adjoint `T`. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
      (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
        ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
      (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
      (∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε) →
      ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
        sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
          C * sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

/-- Full (non-Gamma, non-AFD) separable Type II_1 factors without a cyclic vector satisfy the
distance-to-commutant bound with a universal constant `C > 0` for every self-adjoint `T`. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
      (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
        ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
      (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
      (¬ ∃ F : ℕ → StarSubalgebra ℂ (K →L[ℂ] K),
        (∀ m, FiniteDimensional ℂ (F m)) ∧
        (∀ m, F m ≤ F (m + 1)) ∧
        (∀ m, (F m : Set (K →L[ℂ] K)) ⊆ M) ∧
        Set.centralizer (⋃ m, (F m : Set (K →L[ℂ] K))) =
          Set.centralizer (M : Set (K →L[ℂ] K))) →
      (¬ ∃ ξ : K, DenseRange (fun x : M => (x : K →L[ℂ] K) ξ)) →
      (¬ ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) → ∀ (V : Finset K) (ε : ℝ), 0 < ε →
        ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
          star v * v = p ∧ v * star v = 1 - p ∧
          ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε) →
      ∀ (T : K →L[ℂ] K), IsSelfAdjoint T →
        sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤
          C * sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

section Helpers

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def diagOp (n : ℕ) (T : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => K) i))

private lemma diagOp_apply (n : ℕ) (T : K →L[ℂ] K) (w : PiLp 2 (fun _ : Fin n => K)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_norm_le (n : ℕ) (T : K →L[ℂ] K) : ‖diagOp n T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro w
  have hsq : ‖diagOp n T w‖ ^ 2 ≤ (‖T‖ * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [diagOp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (w i)) 2
  nlinarith [norm_nonneg (diagOp n T w), mul_nonneg (norm_nonneg T) (norm_nonneg w)]

private def distToComm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sInf ((fun Z => ‖T - Z‖) '' Set.centralizer M)

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, _, hYn, rfl⟩
  have h1 : ‖T * Y‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le T Y).trans (by nlinarith [norm_nonneg T])
  have h2 : ‖Y * T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le Y T).trans (by nlinarith [norm_nonneg T])
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ + ‖T‖ := add_le_add h1 h2
    _ = 2 * ‖T‖ := by ring

private lemma zero_mem_centralizer (M : Set (K →L[ℂ] K)) :
    (0 : K →L[ℂ] K) ∈ Set.centralizer M := by
  intro Y _
  simp

private lemma distToComm_nonempty (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    ((fun Z => ‖T - Z‖) '' Set.centralizer M).Nonempty :=
  ⟨‖T - 0‖, 0, zero_mem_centralizer M, rfl⟩

private lemma distToComm_bddBelow (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddBelow ((fun Z => ‖T - Z‖) '' Set.centralizer M) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Z, _, rfl⟩
  exact norm_nonneg _

private lemma distToComm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ distToComm M T := by
  apply Real.sInf_nonneg
  rintro _ ⟨Z, _, rfl⟩
  exact norm_nonneg _

private lemma distToComm_le (M : Set (K →L[ℂ] K)) (T Z : K →L[ℂ] K)
    (hZ : Z ∈ Set.centralizer M) : distToComm M T ≤ ‖T - Z‖ :=
  csInf_le (distToComm_bddBelow M T) ⟨Z, hZ, rfl⟩

private lemma norm_amp_comm_le_two_mul_distToComm
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤ 2 * distToComm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by
  by_cases hQ0 : ‖Q‖ = 0
  · rw [hQ0, mul_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ le_rfl
    intro w
    have hQw : Q w = 0 := norm_eq_zero.mp
      (le_antisymm ((Q.le_opNorm w).trans (by rw [hQ0, zero_mul])) (norm_nonneg _))
    have hQDw : Q (D w) = 0 := norm_eq_zero.mp
      (le_antisymm ((Q.le_opNorm (D w)).trans (by rw [hQ0, zero_mul])) (norm_nonneg _))
    change ‖D (Q w) - Q (D w)‖ ≤ 0 * ‖w‖
    simp [hQw, hQDw]
  have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ0)
  have h2Q_pos : 0 < 2 * ‖Q‖ := by positivity
  suffices hdiv : ‖D * Q - Q * D‖ / (2 * ‖Q‖) ≤ distToComm (M : Set (K →L[ℂ] K)) T by
    have hmul := (div_le_iff₀ h2Q_pos).mp hdiv
    linarith
  apply le_csInf (distToComm_nonempty (M : Set (K →L[ℂ] K)) T)
  rintro _ ⟨Z, hZ, rfl⟩
  rw [div_le_iff₀ h2Q_pos]
  have hD_eq : D = diagOp n T := by
    ext w i; exact hD w i
  have hDZ_comm : diagOp n Z * Q = Q * diagOp n Z := by
    ext w i
    change Z (Q w i) = Q (diagOp n Z w) i
    rw [hQ w i, hQ (diagOp n Z w) i, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm : X i j * Z = Z * X i j := hZ (X i j) (hX i j)
    have hpt := congrArg (fun f : K →L[ℂ] K => f (w j)) hcomm.symm
    exact hpt
  have hdiff_eq : D - diagOp n Z = diagOp n (T - Z) := by
    ext w i
    simp [hD_eq, diagOp_apply]
  have hcomm_shift : D * Q - Q * D = diagOp n (T - Z) * Q - Q * diagOp n (T - Z) := by
    rw [← hdiff_eq, sub_mul, mul_sub, hDZ_comm]
    abel
  have hnorm_diag : ‖diagOp n (T - Z)‖ ≤ ‖T - Z‖ := diagOp_norm_le n (T - Z)
  rw [hcomm_shift]
  have h1 : ‖diagOp n (T - Z) * Q‖ ≤ ‖T - Z‖ * ‖Q‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hnorm_diag (norm_nonneg Q))
  have h2 : ‖Q * diagOp n (T - Z)‖ ≤ ‖Q‖ * ‖T - Z‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hnorm_diag (norm_nonneg Q))
  have hsub_le : ‖diagOp n (T - Z) * Q - Q * diagOp n (T - Z)‖ ≤
      ‖diagOp n (T - Z) * Q‖ + ‖Q * diagOp n (T - Z)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro w
    change ‖(diagOp n (T - Z) * Q) w - (Q * diagOp n (T - Z)) w‖ ≤ _
    calc ‖(diagOp n (T - Z) * Q) w - (Q * diagOp n (T - Z)) w‖
        ≤ ‖(diagOp n (T - Z) * Q) w‖ + ‖(Q * diagOp n (T - Z)) w‖ := norm_sub_le _ _
      _ ≤ ‖diagOp n (T - Z) * Q‖ * ‖w‖ + ‖Q * diagOp n (T - Z)‖ * ‖w‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ w) (ContinuousLinearMap.le_opNorm _ w)
      _ = (‖diagOp n (T - Z) * Q‖ + ‖Q * diagOp n (T - Z)‖) * ‖w‖ := by ring
  calc ‖diagOp n (T - Z) * Q - Q * diagOp n (T - Z)‖
      ≤ ‖diagOp n (T - Z) * Q‖ + ‖Q * diagOp n (T - Z)‖ := hsub_le
    _ ≤ ‖T - Z‖ * ‖Q‖ + ‖Q‖ * ‖T - Z‖ := add_le_add h1 h2
    _ = ‖T - Z‖ * (2 * ‖Q‖) := by ring

private lemma distToComm_add_smul_I_le (M : Set (K →L[ℂ] K)) (A B : K →L[ℂ] K) :
    distToComm M (A + Complex.I • B) ≤ distToComm M A + distToComm M B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨_, ⟨Z₁, hZ₁, rfl⟩, hA⟩ :=
    exists_lt_of_csInf_lt (distToComm_nonempty M A) (lt_add_of_pos_right (distToComm M A) hε2)
  obtain ⟨_, ⟨Z₂, hZ₂, rfl⟩, hB⟩ :=
    exists_lt_of_csInf_lt (distToComm_nonempty M B) (lt_add_of_pos_right (distToComm M B) hε2)
  have hZ : Z₁ + Complex.I • Z₂ ∈ Set.centralizer M := by
    intro Y hY
    have h1 : Y * Z₁ = Z₁ * Y := hZ₁ Y hY
    have h2 : Y * Z₂ = Z₂ * Y := hZ₂ Y hY
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  have hle : distToComm M (A + Complex.I • B) ≤ ‖(A + Complex.I • B) - (Z₁ + Complex.I • Z₂)‖ :=
    distToComm_le M _ _ hZ
  have hrew : (A + Complex.I • B) - (Z₁ + Complex.I • Z₂) = (A - Z₁) + Complex.I • (B - Z₂) := by
    rw [smul_sub]; abel
  have htri : ‖(A - Z₁) + Complex.I • (B - Z₂)‖ ≤ ‖A - Z₁‖ + ‖B - Z₂‖ := by
    calc ‖(A - Z₁) + Complex.I • (B - Z₂)‖
        ≤ ‖A - Z₁‖ + ‖Complex.I • (B - Z₂)‖ := norm_add_le _ _
      _ = ‖A - Z₁‖ + ‖B - Z₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  rw [hrew] at hle
  linarith

section Complete

private lemma commSeminorm_star_le (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) (star T) ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
  apply Real.sSup_le _ (commSeminorm_nonneg _ _)
  rintro _ ⟨Y, hYM, hYn, rfl⟩
  have hYsM : star Y ∈ M := star_mem hYM
  have hYsn : ‖star Y‖ ≤ 1 := by simpa [norm_star] using hYn
  have hstar_comm : star (T * star Y - star Y * T) = -(star T * Y - Y * star T) := by
    simp only [star_sub, star_mul, star_star]
    abel
  have hnorm_eq : ‖star T * Y - Y * star T‖ = ‖T * star Y - star Y * T‖ := by
    calc ‖star T * Y - Y * star T‖
        = ‖-(star T * Y - Y * star T)‖ := (norm_neg _).symm
      _ = ‖star (T * star Y - star Y * T)‖ := by rw [← hstar_comm]
      _ = ‖T * star Y - star Y * T‖ := norm_star _
  rw [hnorm_eq]
  exact le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨star Y, hYsM, hYsn, rfl⟩

private lemma commSeminorm_realPart_le (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) (((2 : ℂ)⁻¹) • (T + star T)) ≤
      commSeminorm (M : Set (K →L[ℂ] K)) T := by
  apply Real.sSup_le _ (commSeminorm_nonneg _ _)
  rintro _ ⟨Y, hYM, hYn, rfl⟩
  have hrew : ((2 : ℂ)⁻¹ • (T + star T)) * Y - Y * ((2 : ℂ)⁻¹ • (T + star T)) =
      (2 : ℂ)⁻¹ • ((T * Y - Y * T) + (star T * Y - Y * star T)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add]
    congr 1
    abel
  have h1 : ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨Y, hYM, hYn, rfl⟩
  have h2 : ‖star T * Y - Y * star T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (star T)) ⟨Y, hYM, hYn, rfl⟩).trans
      (commSeminorm_star_le M T)
  rw [hrew, norm_smul]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf]
  have htri := norm_add_le (T * Y - Y * T) (star T * Y - Y * star T)
  linarith

private lemma commSeminorm_imagPart_le (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) ≤
      commSeminorm (M : Set (K →L[ℂ] K)) T := by
  apply Real.sSup_le _ (commSeminorm_nonneg _ _)
  rintro _ ⟨Y, hYM, hYn, rfl⟩
  have hrew : ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) * Y -
        Y * ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) =
      (-Complex.I * (2 : ℂ)⁻¹) • ((T * Y - Y * T) - (star T * Y - Y * star T)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub]
    congr 1
    abel
  have h1 : ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) T) ⟨Y, hYM, hYn, rfl⟩
  have h2 : ‖star T * Y - Y * star T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (le_csSup (commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (star T)) ⟨Y, hYM, hYn, rfl⟩).trans
      (commSeminorm_star_le M T)
  rw [hrew, norm_smul]
  have hhalf : ‖-Complex.I * (2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    norm_num
  rw [hhalf]
  have htri := norm_sub_le (T * Y - Y * T) (star T * Y - Y * star T)
  linarith

private lemma isSelfAdjoint_realPart (T : K →L[ℂ] K) :
    IsSelfAdjoint (((2 : ℂ)⁻¹) • (T + star T)) := by
  change star (((2 : ℂ)⁻¹) • (T + star T)) = ((2 : ℂ)⁻¹) • (T + star T)
  rw [star_smul, star_add, star_star]
  have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  rw [h2, add_comm]

private lemma isSelfAdjoint_imagPart (T : K →L[ℂ] K) :
    IsSelfAdjoint ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) := by
  change star ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) = (-Complex.I * (2 : ℂ)⁻¹) • (T - star T)
  rw [star_smul, star_sub, star_star]
  have hcoeff : star (-Complex.I * (2 : ℂ)⁻¹) = Complex.I * (2 : ℂ)⁻¹ := by
    simp
  rw [hcoeff]
  have hneg : star T - T = -(T - star T) := by abel
  rw [hneg, smul_neg, ← neg_smul, neg_mul]

private lemma realPart_add_I_smul_imagPart (T : K →L[ℂ] K) :
    ((2 : ℂ)⁻¹) • (T + star T) + Complex.I • ((-Complex.I * (2 : ℂ)⁻¹) • (T - star T)) = T := by
  rw [smul_smul]
  have hI : Complex.I * (-Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    calc Complex.I * (-Complex.I * (2 : ℂ)⁻¹)
        = -(Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
      _ = -(-1) * (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]
      _ = (2 : ℂ)⁻¹ := by ring
  rw [hI, ← smul_add]
  have hsum : (T + star T) + (T - star T) = (2 : ℂ) • T := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

end Complete

end

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_478297_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  rcases h2 with ⟨C2, hC2_pos, h2⟩
  rcases h3 with ⟨C3, hC3_pos, h3⟩
  rcases h4 with ⟨C4, hC4_pos, h4⟩
  set C_dist : ℝ := max 1 (max C2 (max C3 C4))
  have hC_dist_pos : 0 < C_dist := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1_le : (1 : ℝ) ≤ C_dist := le_max_left _ _
  have h2_le : C2 ≤ C_dist := (le_max_left _ _).trans (le_max_right _ _)
  have h3_le : C3 ≤ C_dist := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4_le : C4 ≤ C_dist := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨4 * C_dist, by positivity, ?_⟩
  intro K _ _ _ _ M hVNA hFac hDiffuse hFin T n X D Q hX hD hQ
  have hdist_sa : ∀ (S : K →L[ℂ] K), IsSelfAdjoint S →
      distToComm (M : Set (K →L[ℂ] K)) S ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S := by
    intro S hS
    have hcs_nn : 0 ≤ commSeminorm (M : Set (K →L[ℂ] K)) S := commSeminorm_nonneg _ _
    by_cases hAFD : ∃ F : ℕ → StarSubalgebra ℂ (K →L[ℂ] K),
        (∀ m, FiniteDimensional ℂ (F m)) ∧
        (∀ m, F m ≤ F (m + 1)) ∧
        (∀ m, (F m : Set (K →L[ℂ] K)) ⊆ M) ∧
        Set.centralizer (⋃ m, (F m : Set (K →L[ℂ] K))) =
          Set.centralizer (M : Set (K →L[ℂ] K))
    · calc distToComm (M : Set (K →L[ℂ] K)) S
          ≤ commSeminorm (M : Set (K →L[ℂ] K)) S :=
            h1 K M hVNA hFac hDiffuse hFin hAFD S hS
        _ = 1 * commSeminorm (M : Set (K →L[ℂ] K)) S := (one_mul _).symm
        _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
            mul_le_mul_of_nonneg_right h1_le hcs_nn
    · by_cases hCyc : ∃ ξ : K, DenseRange (fun x : M => (x : K →L[ℂ] K) ξ)
      · calc distToComm (M : Set (K →L[ℂ] K)) S
            ≤ C2 * commSeminorm (M : Set (K →L[ℂ] K)) S :=
              h2 K M hVNA hFac hDiffuse hFin hCyc S hS
          _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
              mul_le_mul_of_nonneg_right h2_le hcs_nn
      · by_cases hGamma : ∀ (F : Finset (K →L[ℂ] K)), (∀ x ∈ F, x ∈ M) →
            ∀ (V : Finset K) (ε : ℝ), 0 < ε →
              ∃ p v : K →L[ℂ] K, p ∈ M ∧ v ∈ M ∧ IsStarProjection p ∧
                star v * v = p ∧ v * star v = 1 - p ∧
                ∀ x ∈ F, ∀ ξ ∈ V, ‖(x * p - p * x) ξ‖ < ε
        · calc distToComm (M : Set (K →L[ℂ] K)) S
              ≤ C3 * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                h3 K M hVNA hFac hDiffuse hFin hGamma S hS
            _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                mul_le_mul_of_nonneg_right h3_le hcs_nn
        · calc distToComm (M : Set (K →L[ℂ] K)) S
              ≤ C4 * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                h4 K M hVNA hFac hDiffuse hFin hAFD hCyc hGamma S hS
            _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) S :=
                mul_le_mul_of_nonneg_right h4_le hcs_nn
  set A : K →L[ℂ] K := ((2 : ℂ)⁻¹) • (T + star T)
  set B : K →L[ℂ] K := (-Complex.I * (2 : ℂ)⁻¹) • (T - star T)
  have hT_eq : A + Complex.I • B = T := realPart_add_I_smul_imagPart T
  have hdistA : distToComm (M : Set (K →L[ℂ] K)) A ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (hdist_sa A (isSelfAdjoint_realPart T)).trans
      (mul_le_mul_of_nonneg_left (commSeminorm_realPart_le M T) hC_dist_pos.le)
  have hdistB : distToComm (M : Set (K →L[ℂ] K)) B ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T :=
    (hdist_sa B (isSelfAdjoint_imagPart T)).trans
      (mul_le_mul_of_nonneg_left (commSeminorm_imagPart_le M T) hC_dist_pos.le)
  have hdistT : distToComm (M : Set (K →L[ℂ] K)) T ≤
      2 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T := by
    conv_lhs => rw [← hT_eq]
    calc distToComm (M : Set (K →L[ℂ] K)) (A + Complex.I • B)
        ≤ distToComm (M : Set (K →L[ℂ] K)) A + distToComm (M : Set (K →L[ℂ] K)) B :=
          distToComm_add_smul_I_le (M : Set (K →L[ℂ] K)) A B
      _ ≤ C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T +
          C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T := add_le_add hdistA hdistB
      _ = 2 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T := by ring
  calc ‖D * Q - Q * D‖
      ≤ 2 * distToComm (M : Set (K →L[ℂ] K)) T * ‖Q‖ :=
        norm_amp_comm_le_two_mul_distToComm M T n X D Q hX hD hQ
    _ ≤ 2 * (2 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T) * ‖Q‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg Q)
        exact mul_le_mul_of_nonneg_left hdistT (by norm_num)
    _ = 4 * C_dist * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by ring

end OMA.R_mo_478297_R1_H2_R1_H4_R1

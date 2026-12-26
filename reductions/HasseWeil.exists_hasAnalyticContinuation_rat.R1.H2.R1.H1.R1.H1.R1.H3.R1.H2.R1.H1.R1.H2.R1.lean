import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2`
(Hecke 1926 dihedral weight-1 modularity for odd irreducible 2-dimensional complex Artin
representations with determinant `chi_{-3}` and an index-2 subgroup on which `rho` is abelian)
to three classical components:

1. `H1`: Global Class Field Theory (Artin reciprocity) for 1-dimensional characters of finite
   abelian extensions of quadratic subfields `F = L^A`: produces a Galois-invariant nonzero
   conductor ideal `f` in `O_F` and a finite-order ray class character `chi : Ideal (O_F) -> C`
   (with mixed real signature `(+,-)` when `F` is real quadratic) matching `psi(Frob_p)` at
   unramified split primes and having central character `chi_F * chi_{-3}`.
2. `H2`: Hecke (1926) modularity of definite theta series for imaginary quadratic fields:
   for every non-self-conjugate finite-order ray class character `chi` of an imaginary quadratic
   field `F` with central character `chi_F * chi_{-3}`, the Dirichlet series
   `sum_{I} chi(I) q^{absNorm I}` is the q-expansion of a weight-1 cusp form on `Gamma1 K` with
   nebentypus `chi_{-3}` on `Gamma0 K`.
3. `H3`: Hecke (1926) modularity of indefinite theta series for real quadratic fields:
   for every mixed-signature `(+,-)` finite-order ray class character `chi` of a real quadratic
   field `F` with central character `chi_F * chi_{-3}`, the series
   `sum_{I} chi(I) q^{absNorm I}` is the q-expansion of a weight-1 cusp form on `Gamma1 K` with
   nebentypus `chi_{-3}` on `Gamma0 K`.

Unconditionally in `main`, we prove:
- simultaneous diagonalization of `rho|_A` into a non-self-conjugate character `psi : A ->* C*`
  and its conjugate `psi^tau`, with explicit trace/determinant formulas on and off `A` and
  signature normalization `psi(c) = 1` in the real-quadratic case `c in A`;
- construction of the quadratic fixed subfield `F = L^A` as a `Subfield C` with `finrank Q F = 2`,
  its nontrivial `Q`-automorphism `sigma_F`, and the exact real/imaginary dichotomy `c in A`;
- Dedekind-domain ideal norm arithmetic in `O_F`: algebraic integrality of `a_n = sum_{N(I)=n} chi(I)`,
  `a_1 = 1`, coprime multiplicativity, unramified prime splitting dichotomy (`p` inert vs split),
  and the exact weight-1 Hecke recurrence for `a_n` at all primes `p` not dividing `K`;
- passage from the `q`-expansion Hecke recurrence to the analytic Hecke eigenform identity on `H`
  via root-of-unity orthogonality;
- exact Frobenius trace match `a_p = tr(rho(Frob_P))` at all unramified primes `p` not dividing `K`
  (split case `sigma in A` via Artin reciprocity on `P` and `tau^{-1}(P)`; inert case `sigma not in A`
  via `a_p = 0 = tr(rho(sigma))`).
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

open Real CongruenceSubgroup Matrix.SpecialLinearGroup NumberField
open scoped Classical ModularForm MatrixGroups UpperHalfPlane

section DihedralInduction

private lemma index_two_exists_not_mem {G : Type*} [Group G] (A : Subgroup G) (hA : A.index = 2) :
    ∃ τ : G, τ ∉ A := by
  obtain ⟨τ, hτ⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hA
  exact ⟨τ, hτ.1⟩

private lemma index_two_mul_mem_of_not_mem {G : Type*} [Group G] (A : Subgroup G) (hA : A.index = 2)
    {x y : G} (hx : x ∉ A) (hy : y ∉ A) : x * y ∈ A := by
  have hiff := Subgroup.mul_mem_iff_of_index_two hA (a := x) (b := y)
  exact hiff.mpr (by simp [hx, hy])

private lemma index_two_conj_mem {G : Type*} [Group G] (A : Subgroup G) (hA : A.index = 2)
    {a : G} (ha : a ∈ A) (g : G) : g⁻¹ * a * g ∈ A := by
  have hN : A.Normal := Subgroup.normal_of_index_eq_two hA
  simpa [mul_assoc] using hN.conj_mem' a ha g

private lemma exists_eigenvector_mat2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ M.mulVec v = μ • v := by
  let t : ℂ := M 0 0 + M 1 1
  let d : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) two_pos
  let μ : ℂ := (t + s) / 2
  have hchar : (M 0 0 - μ) * (M 1 1 - μ) - M 0 1 * M 1 0 = 0 := by
    dsimp only [μ, t, d] at hs ⊢
    linear_combination hs / 4
  let N : Matrix (Fin 2) (Fin 2) ℂ := M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hN00 : N 0 0 = M 0 0 - μ := by simp [N]
  have hN01 : N 0 1 = M 0 1 := by simp [N]
  have hN10 : N 1 0 = M 1 0 := by simp [N]
  have hN11 : N 1 1 = M 1 1 - μ := by simp [N]
  have hdetN : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
    rw [hN00, hN01, hN10, hN11]; exact hchar
  have hmul_of_ker : ∀ v : Fin 2 → ℂ, N.mulVec v = 0 → M.mulVec v = μ • v := by
    intro v hv
    rw [show N.mulVec v = M.mulVec v - μ • v by
      simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]] at hv
    exact sub_eq_zero.mp hv
  by_cases hrow0 : N 0 0 ≠ 0 ∨ N 0 1 ≠ 0
  · let v : Fin 2 → ℂ := ![N 0 1, -N 0 0]
    refine ⟨μ, v, ?_, hmul_of_ker v ?_⟩
    · intro hv
      rcases hrow0 with h0 | h1
      · have := congrFun hv 1; simp [v] at this; exact h0 this
      · have := congrFun hv 0; simp [v] at this; exact h1 this
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]; ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]
        linear_combination -hdetN
  · push Not at hrow0
    by_cases hrow1 : N 1 0 ≠ 0 ∨ N 1 1 ≠ 0
    · let v : Fin 2 → ℂ := ![N 1 1, -N 1 0]
      refine ⟨μ, v, ?_, hmul_of_ker v ?_⟩
      · intro hv
        rcases hrow1 with h0 | h1
        · have := congrFun hv 1; simp [v] at this; exact h0 this
        · have := congrFun hv 0; simp [v] at this; exact h1 this
      · ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply,
            hrow0.1, hrow0.2]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]; ring
    · push Not at hrow1
      let v : Fin 2 → ℂ := ![1, 0]
      refine ⟨μ, v, ?_, hmul_of_ker v ?_⟩
      · intro hv; have := congrFun hv 0; simp [v] at this
      · ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply,
            hrow0.1, hrow0.2]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply,
            hrow1.1, hrow1.2]; ring

private lemma exists_one_dim_eigenspace_mat2 (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hns : ∀ c : ℂ, M ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ M.mulVec v = μ • v ∧
      ∀ w : Fin 2 → ℂ, M.mulVec w = μ • w → ∃ c : ℂ, w = c • v := by
  obtain ⟨μ, v, hv0, hMv⟩ := exists_eigenvector_mat2 M
  refine ⟨μ, v, hv0, hMv, ?_⟩
  let N : Matrix (Fin 2) (Fin 2) ℂ := M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hNne : N ≠ 0 := fun h => hns μ (sub_eq_zero.mp h)
  have hker_eq : ∀ u : Fin 2 → ℂ, M.mulVec u = μ • u → N.mulVec u = 0 := by
    intro u hu
    simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu, sub_self]
  have hNv : N.mulVec v = 0 := hker_eq v hMv
  intro w hMw
  have hNw : N.mulVec w = 0 := hker_eq w hMw
  have hdet0 : v 0 * w 1 - v 1 * w 0 = 0 := by
    have hv_0 : N 0 0 * v 0 + N 0 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hNv 0
    have hv_1 : N 1 0 * v 0 + N 1 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hNv 1
    have hw_0 : N 0 0 * w 0 + N 0 1 * w 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hNw 0
    have hw_1 : N 1 0 * w 0 + N 1 1 * w 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hNw 1
    have h00 : N 0 0 * (v 0 * w 1 - v 1 * w 0) = 0 := by
      linear_combination w 1 * hv_0 - v 1 * hw_0
    have h01 : N 0 1 * (v 0 * w 1 - v 1 * w 0) = 0 := by
      linear_combination v 0 * hw_0 - w 0 * hv_0
    have h10 : N 1 0 * (v 0 * w 1 - v 1 * w 0) = 0 := by
      linear_combination w 1 * hv_1 - v 1 * hw_1
    have h11 : N 1 1 * (v 0 * w 1 - v 1 * w 0) = 0 := by
      linear_combination v 0 * hw_1 - w 0 * hv_1
    by_contra hne
    apply hNne
    ext i j
    fin_cases i <;> fin_cases j
    · exact (mul_eq_zero.mp h00).resolve_right hne
    · exact (mul_eq_zero.mp h01).resolve_right hne
    · exact (mul_eq_zero.mp h10).resolve_right hne
    · exact (mul_eq_zero.mp h11).resolve_right hne
  by_cases hv00 : v 0 ≠ 0
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]; field_simp [hv00]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp [hv00]; linear_combination hdet0
  · push Not at hv00
    have hv01 : v 1 ≠ 0 := by
      intro h1; apply hv0; ext i; fin_cases i <;> assumption
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hv00, mul_zero]
      have hprod : v 1 * w 0 = 0 := by linear_combination -hdet0 + hv00 * w 1
      exact (mul_eq_zero.mp hprod).resolve_left hv01
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]; field_simp [hv01]

private lemma trace_det_diag_basis (M : Matrix (Fin 2) (Fin 2) ℂ) (v₁ v₂ : Fin 2 → ℂ)
    (hli : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (α β : ℂ)
    (h1 : M.mulVec v₁ = α • v₁) (h2 : M.mulVec v₂ = β • v₂) :
    Matrix.trace M = α + β ∧ Matrix.det M = α * β := by
  have h10 : M 0 0 * v₁ 0 + M 0 1 * v₁ 1 = α * v₁ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  have h11 : M 1 0 * v₁ 0 + M 1 1 * v₁ 1 = α * v₁ 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
  have h20 : M 0 0 * v₂ 0 + M 0 1 * v₂ 1 = β * v₂ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 0
  have h21 : M 1 0 * v₂ 0 + M 1 1 * v₂ 1 = β * v₂ 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 1
  constructor
  · have htr : (M 0 0 + M 1 1) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) =
        (α + β) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
      linear_combination v₂ 1 * h10 - v₁ 1 * h20 - v₂ 0 * h11 + v₁ 0 * h21
    have hres := mul_right_cancel₀ hli htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hres
  · let P : Matrix (Fin 2) (Fin 2) ℂ := ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
    let D : Matrix (Fin 2) (Fin 2) ℂ := ![![α, 0], ![0, β]]
    have hMP : M * P = P * D := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, P, D, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · linear_combination h10
      · linear_combination h20
      · linear_combination h11
      · linear_combination h21
    have hdet : M.det * P.det = P.det * D.det := by
      rw [← Matrix.det_mul, hMP, Matrix.det_mul]
    have hPdet : P.det = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by
      rw [Matrix.det_fin_two]; simp [P]; ring
    have hDdet : D.det = α * β := by
      rw [Matrix.det_fin_two]; simp [D]
    rw [hPdet, hDdet, mul_comm (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)] at hdet
    exact mul_right_cancel₀ hli hdet

private lemma trace_det_offdiag_basis (M : Matrix (Fin 2) (Fin 2) ℂ) (v₁ v₂ : Fin 2 → ℂ)
    (hli : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (α β : ℂ)
    (h1 : M.mulVec v₁ = α • v₂) (h2 : M.mulVec v₂ = β • v₁) :
    Matrix.trace M = 0 ∧ Matrix.det M = -(α * β) := by
  have h10 : M 0 0 * v₁ 0 + M 0 1 * v₁ 1 = α * v₂ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  have h11 : M 1 0 * v₁ 0 + M 1 1 * v₁ 1 = α * v₂ 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
  have h20 : M 0 0 * v₂ 0 + M 0 1 * v₂ 1 = β * v₁ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 0
  have h21 : M 1 0 * v₂ 0 + M 1 1 * v₂ 1 = β * v₁ 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 1
  constructor
  · have htr : (M 0 0 + M 1 1) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) =
        0 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
      linear_combination v₂ 1 * h10 - v₁ 1 * h20 - v₂ 0 * h11 + v₁ 0 * h21
    have hres := mul_right_cancel₀ hli htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hres
  · let P : Matrix (Fin 2) (Fin 2) ℂ := ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
    let D : Matrix (Fin 2) (Fin 2) ℂ := ![![0, β], ![α, 0]]
    have hMP : M * P = P * D := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, P, D, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · linear_combination h10
      · linear_combination h20
      · linear_combination h11
      · linear_combination h21
    have hdet : M.det * P.det = P.det * D.det := by
      rw [← Matrix.det_mul, hMP, Matrix.det_mul]
    have hPdet : P.det = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by
      rw [Matrix.det_fin_two]; simp [P]; ring
    have hDdet : D.det = -(α * β) := by
      rw [Matrix.det_fin_two]; simp [D]; ring
    rw [hPdet, hDdet, mul_comm (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)] at hdet
    exact mul_right_cancel₀ hli hdet

private lemma dihedral_character_induction
    (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc_conj : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ))
    (hdet : ∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ)))
    (hirred : ∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v)
    (A : Subgroup (L ≃ₐ[ℚ] L)) (hA_idx : A.index = 2)
    (hA_ab : ∀ g ∈ A, ∀ h ∈ A, ρ g * ρ h = ρ h * ρ g) :
    ∃ (τ : L ≃ₐ[ℚ] L), τ ∉ A ∧
      ∃ (ψ : A →* ℂˣ),
        (∀ a b : A, b.1 = τ⁻¹ * a.1 * τ →
          Matrix.trace (ρ a.1).1 = (ψ a : ℂ) + (ψ b : ℂ)) ∧
        (∀ a b : A, b.1 = τ⁻¹ * a.1 * τ →
          Matrix.det (ρ a.1).1 = (ψ a : ℂ) * (ψ b : ℂ)) ∧
        (∀ g : L ≃ₐ[ℚ] L, g ∉ A → Matrix.trace (ρ g).1 = 0) ∧
        (∀ g : L ≃ₐ[ℚ] L, g ∉ A → ∀ b : A, b.1 = g * g →
          Matrix.det (ρ g).1 = -(ψ b : ℂ)) ∧
        (∃ a b : A, b.1 = τ⁻¹ * a.1 * τ ∧ ψ a ≠ ψ b) ∧
        (∀ hcA : c ∈ A, (ψ ⟨c, hcA⟩ : ℂ) = 1) := by
  obtain ⟨τ, hτ⟩ := index_two_exists_not_mem A hA_idx
  have hnonscalar : ∃ a₀ : A, ∀ lam : ℂ, (ρ a₀.1).1 ≠ lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    by_contra hall
    push Not at hall
    obtain ⟨μ, v, hv0, hτv⟩ := exists_eigenvector_mat2 (ρ τ).1
    obtain ⟨σ, hσ⟩ := hirred v hv0
    by_cases hσA : σ ∈ A
    · obtain ⟨lam, hlam⟩ := hall ⟨σ, hσA⟩
      apply hσ lam
      rw [hlam, Matrix.smul_mulVec, Matrix.one_mulVec]
    · have hta : τ⁻¹ * σ ∈ A :=
        index_two_mul_mem_of_not_mem A hA_idx (fun h => hτ (inv_inv τ ▸ A.inv_mem h)) hσA
      obtain ⟨lam, hlam⟩ := hall ⟨τ⁻¹ * σ, hta⟩
      apply hσ (lam * μ)
      calc (ρ σ).1.mulVec v
          = (ρ (τ * (τ⁻¹ * σ))).1.mulVec v := by rw [mul_inv_cancel_left]
        _ = (ρ τ).1.mulVec ((ρ (τ⁻¹ * σ)).1.mulVec v) := by
            rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        _ = (ρ τ).1.mulVec (lam • v) := by rw [hlam, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (lam * μ) • v := by rw [Matrix.mulVec_smul, hτv, smul_smul]
  obtain ⟨a₀, ha₀_ns⟩ := hnonscalar
  obtain ⟨μ₀, v₁, hv₁0, hv₁_eig, hv₁_uniq⟩ := exists_one_dim_eigenspace_mat2 (ρ a₀.1).1 ha₀_ns
  have hA_eig : ∀ a : A, ∃ lam : ℂ, (ρ a.1).1.mulVec v₁ = lam • v₁ := by
    intro a
    apply hv₁_uniq
    have hcomm : (ρ a₀.1).1 * (ρ a.1).1 = (ρ a.1).1 * (ρ a₀.1).1 :=
      congrArg Units.val (hA_ab a₀.1 a₀.2 a.1 a.2)
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv₁_eig, Matrix.mulVec_smul]
  choose ψ_val hψ_val using hA_eig
  have hψ_ne : ∀ a : A, ψ_val a ≠ 0 := by
    intro a h0
    have hmul : (ρ a.1).1.mulVec v₁ = 0 := by rw [hψ_val a, h0, zero_smul]
    have hv1' : v₁ = 0 := by
      have hinv : ((ρ a.1)⁻¹).1 * (ρ a.1).1 = 1 := by
        simpa using congrArg Units.val (inv_mul_cancel (ρ a.1))
      calc v₁ = (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec v₁ := (Matrix.one_mulVec v₁).symm
        _ = (((ρ a.1)⁻¹).1 * (ρ a.1).1).mulVec v₁ := by rw [hinv]
        _ = ((ρ a.1)⁻¹).1.mulVec ((ρ a.1).1.mulVec v₁) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact hv₁0 hv1'
  have hψ_uniq : ∀ (lam₁ lam₂ : ℂ), lam₁ • v₁ = lam₂ • v₁ → lam₁ = lam₂ := by
    intro lam₁ lam₂ h
    have hsub : (lam₁ - lam₂) • v₁ = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₁0)
  let ψ₀ : A →* ℂˣ :=
    { toFun := fun a => Units.mk0 (ψ_val a) (hψ_ne a)
      map_one' := by
        apply Units.ext
        apply hψ_uniq
        have h1 := hψ_val 1
        rw [Subgroup.coe_one, map_one, Units.val_one, Matrix.one_mulVec] at h1
        simpa [one_smul] using h1.symm
      map_mul' := fun a b => by
        apply Units.ext
        apply hψ_uniq
        have hab := hψ_val (a * b)
        rw [Subgroup.coe_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
          hψ_val b, Matrix.mulVec_smul, hψ_val a, smul_smul, mul_comm] at hab
        simpa [Units.val_mul] using hab.symm }
  have hψ₀_vec : ∀ a : A, (ρ a.1).1.mulVec v₁ = (ψ₀ a : ℂ) • v₁ := fun a => hψ_val a
  let v₂ : Fin 2 → ℂ := (ρ τ).1.mulVec v₁
  have hv₂_eig : ∀ a b : A, b.1 = τ⁻¹ * a.1 * τ → (ρ a.1).1.mulVec v₂ = (ψ₀ b : ℂ) • v₂ := by
    intro a b hb
    have hmul : a.1 * τ = τ * b.1 := by rw [hb, ← mul_assoc, mul_inv_cancel_left]
    calc (ρ a.1).1.mulVec v₂
        = ((ρ a.1).1 * (ρ τ).1).mulVec v₁ := Matrix.mulVec_mulVec _ _ _
      _ = (ρ (a.1 * τ)).1.mulVec v₁ := by rw [map_mul, Units.val_mul]
      _ = (ρ (τ * b.1)).1.mulVec v₁ := by rw [hmul]
      _ = (ρ τ).1.mulVec ((ρ b.1).1.mulVec v₁) := by rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
      _ = (ρ τ).1.mulVec ((ψ₀ b : ℂ) • v₁) := by rw [hψ₀_vec b]
      _ = (ψ₀ b : ℂ) • v₂ := Matrix.mulVec_smul _ _ _
  have hli : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
    intro hdet0
    have hex : ∃ μ : ℂ, v₂ = μ • v₁ := by
      by_cases h0 : v₁ 0 ≠ 0
      · refine ⟨v₂ 0 / v₁ 0, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]; field_simp [h0]
        · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
          field_simp [h0]; linear_combination hdet0
      · push Not at h0
        have h1 : v₁ 1 ≠ 0 := by intro h1; apply hv₁0; ext i; fin_cases i <;> assumption
        refine ⟨v₂ 1 / v₁ 1, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
          have hprod : v₁ 1 * v₂ 0 = 0 := by linear_combination -hdet0 + h0 * v₂ 1
          exact (mul_eq_zero.mp hprod).resolve_left h1
        · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]; field_simp [h1]
    obtain ⟨μ, hμ⟩ := hex
    obtain ⟨σ, hσ⟩ := hirred v₁ hv₁0
    by_cases hσA : σ ∈ A
    · exact hσ (ψ₀ ⟨σ, hσA⟩ : ℂ) (hψ₀_vec ⟨σ, hσA⟩)
    · have hta : τ⁻¹ * σ ∈ A :=
        index_two_mul_mem_of_not_mem A hA_idx (fun h => hτ (inv_inv τ ▸ A.inv_mem h)) hσA
      apply hσ ((ψ₀ ⟨τ⁻¹ * σ, hta⟩ : ℂ) * μ)
      calc (ρ σ).1.mulVec v₁
          = (ρ (τ * (τ⁻¹ * σ))).1.mulVec v₁ := by rw [mul_inv_cancel_left]
        _ = (ρ τ).1.mulVec ((ρ (τ⁻¹ * σ)).1.mulVec v₁) := by
            rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        _ = (ρ τ).1.mulVec ((ψ₀ ⟨τ⁻¹ * σ, hta⟩ : ℂ) • v₁) := by rw [hψ₀_vec ⟨τ⁻¹ * σ, hta⟩]
        _ = (ψ₀ ⟨τ⁻¹ * σ, hta⟩ : ℂ) • v₂ := Matrix.mulVec_smul _ _ _
        _ = ((ψ₀ ⟨τ⁻¹ * σ, hta⟩ : ℂ) * μ) • v₁ := by rw [hμ, smul_smul]
  have htr_det_A : ∀ a b : A, b.1 = τ⁻¹ * a.1 * τ →
      Matrix.trace (ρ a.1).1 = (ψ₀ a : ℂ) + (ψ₀ b : ℂ) ∧
      Matrix.det (ρ a.1).1 = (ψ₀ a : ℂ) * (ψ₀ b : ℂ) :=
    fun a b hb => trace_det_diag_basis (ρ a.1).1 v₁ v₂ hli _ _ (hψ₀_vec a) (hv₂_eig a b hb)
  have htr_det_off : ∀ g : L ≃ₐ[ℚ] L, g ∉ A → ∀ b : A, b.1 = g * g →
      Matrix.trace (ρ g).1 = 0 ∧ Matrix.det (ρ g).1 = -(ψ₀ b : ℂ) := by
    intro g hg b hb
    have ha_mem : τ⁻¹ * g ∈ A :=
      index_two_mul_mem_of_not_mem A hA_idx (fun h => hτ (inv_inv τ ▸ A.inv_mem h)) hg
    let a : A := ⟨τ⁻¹ * g, ha_mem⟩
    have hgv₁ : (ρ g).1.mulVec v₁ = (ψ₀ a : ℂ) • v₂ := by
      calc (ρ g).1.mulVec v₁
          = (ρ (τ * a.1)).1.mulVec v₁ := by rw [show τ * a.1 = g from mul_inv_cancel_left τ g]
        _ = (ρ τ).1.mulVec ((ρ a.1).1.mulVec v₁) := by
            rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        _ = (ψ₀ a : ℂ) • v₂ := by rw [hψ₀_vec a, Matrix.mulVec_smul]
    have hgtau_mem : g * τ ∈ A := index_two_mul_mem_of_not_mem A hA_idx hg hτ
    let gt : A := ⟨g * τ, hgtau_mem⟩
    have hgv₂ : (ρ g).1.mulVec v₂ = (ψ₀ gt : ℂ) • v₁ := by
      calc (ρ g).1.mulVec v₂
          = ((ρ g).1 * (ρ τ).1).mulVec v₁ := Matrix.mulVec_mulVec _ _ _
        _ = (ρ (g * τ)).1.mulVec v₁ := by rw [map_mul, Units.val_mul]
        _ = (ψ₀ gt : ℂ) • v₁ := hψ₀_vec gt
    have hprod : (ψ₀ a : ℂ) * (ψ₀ gt : ℂ) = (ψ₀ b : ℂ) := by
      have hmul_A : gt * a = b := by
        apply Subtype.ext
        change (g * τ) * (τ⁻¹ * g) = b.1
        rw [hb, mul_assoc, mul_inv_cancel_left]
      rw [mul_comm, ← Units.val_mul, ← map_mul, hmul_A]
    have hres := trace_det_offdiag_basis (ρ g).1 v₁ v₂ hli _ _ hgv₁ hgv₂
    rw [hprod] at hres
    exact hres
  have hdistinct : ∃ a b : A, b.1 = τ⁻¹ * a.1 * τ ∧ ψ₀ a ≠ ψ₀ b := by
    by_contra heq
    push Not at heq
    obtain ⟨μ, w, hw0, hτw⟩ := exists_eigenvector_mat2 (ρ τ).1
    obtain ⟨σ, hσ⟩ := hirred w hw0
    have hscalar_A : ∀ a : A, (ρ a.1).1.mulVec w = (ψ₀ a : ℂ) • w := by
      intro a
      let b : A := ⟨τ⁻¹ * a.1 * τ, index_two_conj_mem A hA_idx a.2 τ⟩
      have hab : ψ₀ a = ψ₀ b := heq a b rfl
      have h1 := hψ₀_vec a
      have h2 := hv₂_eig a b rfl
      rw [← hab] at h2
      have hM : (ρ a.1).1 = (ψ₀ a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        let P : Matrix (Fin 2) (Fin 2) ℂ := ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
        let R : Matrix (Fin 2) (Fin 2) ℂ := (ρ a.1).1 - (ψ₀ a : ℂ) • 1
        have hRv₁ : R.mulVec v₁ = 0 := by
          simp only [R, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1, sub_self]
        have hRv₂ : R.mulVec v₂ = 0 := by
          simp only [R, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h2, sub_self]
        have hRP : R * P = 0 := by
          ext i j; rw [Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, P, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hRv₁ 0
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hRv₂ 0
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hRv₁ 1
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hRv₂ 1
        have hPdet : P.det = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by
          rw [Matrix.det_fin_two]; simp [P]; ring
        have hPunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
          (isUnit_iff_ne_zero.mpr (hPdet.symm ▸ hli))
        obtain ⟨Pinv, hPinv⟩ := hPunit.exists_right_inv
        have hzero : R = 0 := by
          calc R = R * (P * Pinv) := by rw [hPinv, mul_one]
            _ = (R * P) * Pinv := by rw [Matrix.mul_assoc]
            _ = 0 := by rw [hRP, Matrix.zero_mul]
        exact sub_eq_zero.mp hzero
      rw [hM, Matrix.smul_mulVec, Matrix.one_mulVec]
    by_cases hσA : σ ∈ A
    · exact hσ (ψ₀ ⟨σ, hσA⟩ : ℂ) (hscalar_A ⟨σ, hσA⟩)
    · have hta : τ⁻¹ * σ ∈ A :=
        index_two_mul_mem_of_not_mem A hA_idx (fun h => hτ (inv_inv τ ▸ A.inv_mem h)) hσA
      apply hσ ((ψ₀ ⟨τ⁻¹ * σ, hta⟩ : ℂ) * μ)
      calc (ρ σ).1.mulVec w
          = (ρ (τ * (τ⁻¹ * σ))).1.mulVec w := by rw [mul_inv_cancel_left]
        _ = (ρ τ).1.mulVec ((ρ (τ⁻¹ * σ)).1.mulVec w) := by
            rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        _ = (ρ τ).1.mulVec ((ψ₀ ⟨τ⁻¹ * σ, hta⟩ : ℂ) • w) := by rw [hscalar_A ⟨τ⁻¹ * σ, hta⟩]
        _ = ((ψ₀ ⟨τ⁻¹ * σ, hta⟩ : ℂ) * μ) • w := by rw [Matrix.mulVec_smul, hτw, smul_smul]
  have hc_det : Matrix.det (ρ c).1 = -1 := by
    obtain ⟨hs3, hs3_act⟩ := hdet
    have hcs3 : (c ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
        -(Complex.I * (Real.sqrt 3 : ℂ)) := by
      rw [hc_conj]; simp [Complex.conj_I, Complex.conj_ofReal]
    have hact := hs3_act c
    rw [hcs3] at hact
    have hs3_ne : Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))
    exact mul_right_cancel₀ hs3_ne (by linear_combination -hact)
  have hc_sq : c * c = 1 := by
    ext x
    change ((c (c x) : L) : ℂ) = (x : ℂ)
    rw [hc_conj (c x), hc_conj x, Complex.conj_conj]
  by_cases hcA : c ∈ A
  · have hc_sq_A : (⟨c, hcA⟩ : A) * ⟨c, hcA⟩ = 1 := Subtype.ext hc_sq
    have hψc_sq : (ψ₀ ⟨c, hcA⟩ : ℂ) ^ 2 = 1 := by
      have h1 : ψ₀ (⟨c, hcA⟩ * ⟨c, hcA⟩) = 1 := by rw [hc_sq_A, map_one]
      rw [map_mul] at h1
      have h2 := congrArg Units.val h1
      simpa [sq] using h2
    rcases sq_eq_one_iff.mp hψc_sq with hpos | hneg
    · refine ⟨τ, hτ, ψ₀, fun a b hb => (htr_det_A a b hb).1,
        fun a b hb => (htr_det_A a b hb).2,
        fun g hg => (htr_det_off g hg ⟨g * g, index_two_mul_mem_of_not_mem A hA_idx hg hg⟩ rfl).1,
        fun g hg b hb => (htr_det_off g hg b hb).2, hdistinct, fun _ => hpos⟩
    · let conjAut : A ≃* A :=
        { toFun := fun a => ⟨τ⁻¹ * a.1 * τ, index_two_conj_mem A hA_idx a.2 τ⟩
          invFun := fun a => ⟨τ * a.1 * τ⁻¹, by
            simpa [inv_inv] using index_two_conj_mem A hA_idx a.2 τ⁻¹⟩
          left_inv := fun a => by
            apply Subtype.ext; change τ * (τ⁻¹ * a.1 * τ) * τ⁻¹ = a.1
            simp [mul_assoc]
          right_inv := fun a => by
            apply Subtype.ext; change τ⁻¹ * (τ * a.1 * τ⁻¹) * τ = a.1
            simp [mul_assoc]
          map_mul' := fun a b => by
            apply Subtype.ext; change τ⁻¹ * (a.1 * b.1) * τ = (τ⁻¹ * a.1 * τ) * (τ⁻¹ * b.1 * τ)
            simp [mul_assoc] }
      let ψ₁ : A →* ℂˣ := ψ₀.comp conjAut.toMonoidHom
      have hψ₁_conj : ∀ a b : A, b.1 = τ⁻¹ * a.1 * τ → ψ₁ b = ψ₀ a := by
        intro a b hb
        apply Units.ext
        apply hψ_uniq
        have hτ2 : τ * τ ∈ A := index_two_mul_mem_of_not_mem A hA_idx hτ hτ
        have hρ_eq : ρ (conjAut b).1 = ρ a.1 := by
          have h1 : (conjAut b).1 = (τ * τ)⁻¹ * a.1 * (τ * τ) := by
            change τ⁻¹ * b.1 * τ = (τ * τ)⁻¹ * a.1 * (τ * τ)
            rw [hb, mul_inv_rev]; simp only [mul_assoc]
          calc ρ (conjAut b).1
              = (ρ (τ * τ))⁻¹ * (ρ a.1 * ρ (τ * τ)) := by rw [h1, map_mul, map_mul, map_inv, mul_assoc]
            _ = (ρ (τ * τ))⁻¹ * (ρ (τ * τ) * ρ a.1) := by rw [hA_ab a.1 a.2 (τ * τ) hτ2]
            _ = ρ a.1 := inv_mul_cancel_left _ _
        change (ψ₀ (conjAut b) : ℂ) • v₁ = (ψ₀ a : ℂ) • v₁
        rw [← hψ₀_vec (conjAut b), hρ_eq, hψ₀_vec a]
      have hψ₁_sq : ∀ g : L ≃ₐ[ℚ] L, g ∉ A → ∀ b : A, b.1 = g * g → ψ₁ b = ψ₀ b := by
        intro g hg b hb
        apply Units.ext
        apply hψ_uniq
        have h1 : τ⁻¹ * g ∈ A :=
          index_two_mul_mem_of_not_mem A hA_idx (fun h => hτ (inv_inv τ ▸ A.inv_mem h)) hg
        have h2 : g * τ ∈ A := index_two_mul_mem_of_not_mem A hA_idx hg hτ
        have hρ_eq : ρ (conjAut b).1 = ρ b.1 := by
          have hmul1 : (conjAut b).1 = (τ⁻¹ * g) * (g * τ) := by
            change τ⁻¹ * b.1 * τ = _; rw [hb]; simp only [mul_assoc]
          have hmul2 : b.1 = (g * τ) * (τ⁻¹ * g) := by
            rw [hb, mul_assoc, mul_inv_cancel_left]
          calc ρ (conjAut b).1
              = ρ (τ⁻¹ * g) * ρ (g * τ) := by rw [hmul1, map_mul]
            _ = ρ (g * τ) * ρ (τ⁻¹ * g) := hA_ab _ h1 _ h2
            _ = ρ b.1 := by rw [← map_mul, ← hmul2]
        change (ψ₀ (conjAut b) : ℂ) • v₁ = (ψ₀ b : ℂ) • v₁
        rw [← hψ₀_vec (conjAut b), hρ_eq, hψ₀_vec b]
      have hψ₁_c : (ψ₁ ⟨c, hcA⟩ : ℂ) = 1 := by
        let cb : A := conjAut ⟨c, hcA⟩
        have hd := (htr_det_A ⟨c, hcA⟩ cb rfl).2
        rw [hc_det, hneg] at hd
        change (ψ₀ cb : ℂ) = 1
        linear_combination hd
      refine ⟨τ, hτ, ψ₁, ?_, ?_, ?_, ?_, ?_, fun _ => hψ₁_c⟩
      · intro a b hb
        have h1 : ψ₁ a = ψ₀ b := by
          have : conjAut a = b := Subtype.ext hb.symm
          exact congrArg ψ₀ this
        have h2 : ψ₁ b = ψ₀ a := hψ₁_conj a b hb
        rw [h1, h2, add_comm]
        exact (htr_det_A a b hb).1
      · intro a b hb
        have h1 : ψ₁ a = ψ₀ b := by
          have : conjAut a = b := Subtype.ext hb.symm
          exact congrArg ψ₀ this
        have h2 : ψ₁ b = ψ₀ a := hψ₁_conj a b hb
        rw [h1, h2, mul_comm]
        exact (htr_det_A a b hb).2
      · intro g hg
        exact (htr_det_off g hg ⟨g * g, index_two_mul_mem_of_not_mem A hA_idx hg hg⟩ rfl).1
      · intro g hg b hb
        rw [hψ₁_sq g hg b hb]
        exact (htr_det_off g hg b hb).2
      · obtain ⟨a, b, hb, hne⟩ := hdistinct
        refine ⟨a, b, hb, ?_⟩
        have h1 : ψ₁ a = ψ₀ b := by
          have : conjAut a = b := Subtype.ext hb.symm
          exact congrArg ψ₀ this
        have h2 : ψ₁ b = ψ₀ a := hψ₁_conj a b hb
        rw [h1, h2]
        exact hne.symm
  · refine ⟨τ, hτ, ψ₀, fun a b hb => (htr_det_A a b hb).1,
      fun a b hb => (htr_det_A a b hb).2,
      fun g hg => (htr_det_off g hg ⟨g * g, index_two_mul_mem_of_not_mem A hA_idx hg hg⟩ rfl).1,
      fun g hg b hb => (htr_det_off g hg b hb).2, hdistinct, fun h => False.elim (hcA h)⟩

end DihedralInduction

section QuadraticSubfield

private lemma exists_fixed_quadratic_subfield
    (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (A : Subgroup (L ≃ₐ[ℚ] L)) (hA_idx : A.index = 2)
    (τ : L ≃ₐ[ℚ] L) (hτ : τ ∉ A) :
    ∃ (F : Subfield ℂ) (_ : NumberField F) (hFL : F ≤ L),
      Module.finrank ℚ F = 2 ∧
      (∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x) ∧
      ∃ (σ_F : F ≃ₐ[ℚ] F), σ_F ≠ 1 ∧ σ_F * σ_F = 1 ∧
        (∀ y : F, σ_F y = y → ∃ q : ℚ, algebraMap ℚ F q = y) ∧
        ∀ x : F, (σ_F x : ℂ) = (τ ⟨(x : ℂ), hFL x.2⟩ : ℂ) := by
  let K : IntermediateField ℚ L := IntermediateField.fixedField A
  let F : Subfield ℂ := K.toSubfield.map L.subtype
  have hFL : F ≤ L := by
    intro z hz
    rcases hz with ⟨x, _, rfl⟩
    exact x.2
  have hF_eq : ∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x := by
    intro x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      subst hxy
      exact (IntermediateField.mem_fixedField_iff A y).mp hy
    · intro hx
      exact ⟨x, (IntermediateField.mem_fixedField_iff A x).mpr hx, rfl⟩
  let eF : K ≃ₐ[ℚ] F :=
    { toFun := fun x => ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨⟨(y : ℂ), hFL y.2⟩, (IntermediateField.mem_fixedField_iff A _).mpr
        ((hF_eq ⟨(y : ℂ), hFL y.2⟩).mp y.2)⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => by ext; rfl }
  have hfinK : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K L
  have hfinF : FiniteDimensional ℚ F := LinearEquiv.finiteDimensional eF.toLinearEquiv
  have hnfF : NumberField F := ⟨⟩
  have hrankK : Module.finrank ℚ K = 2 := by
    have h1 : Module.finrank K L = Nat.card A := IntermediateField.finrank_fixedField_eq_card A
    have h2 : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
      Module.finrank_mul_finrank ℚ K L
    have h3 : Nat.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := IsGalois.card_aut_eq_finrank ℚ L
    have h4 : A.index * Nat.card A = Nat.card (L ≃ₐ[ℚ] L) := Subgroup.index_mul_card A
    rw [hA_idx, h3] at h4
    rw [h1] at h2
    have hpos : 0 < Nat.card A := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans h4.symm)
  have hrankF : Module.finrank ℚ F = 2 := by
    rw [← eF.toLinearEquiv.finrank_eq, hrankK]
  have hτ_mem : ∀ x : F, (τ ⟨(x : ℂ), hFL x.2⟩ : ℂ) ∈ F := by
    intro x
    rw [hF_eq]
    intro a ha
    have hxA : ∀ b ∈ A, b ⟨(x : ℂ), hFL x.2⟩ = ⟨(x : ℂ), hFL x.2⟩ :=
      (hF_eq ⟨(x : ℂ), hFL x.2⟩).mp x.2
    have hconj : τ⁻¹ * a * τ ∈ A := index_two_conj_mem A hA_idx ha τ
    have hact := hxA (τ⁻¹ * a * τ) hconj
    have h1 : (a * τ) ⟨(x : ℂ), hFL x.2⟩ = (τ * (τ⁻¹ * a * τ)) ⟨(x : ℂ), hFL x.2⟩ := by
      congr 1; rw [← mul_assoc, mul_inv_cancel_left]
    simpa [AlgEquiv.mul_apply, hact] using h1
  have hτ_inv_mem : ∀ x : F, (τ⁻¹ ⟨(x : ℂ), hFL x.2⟩ : ℂ) ∈ F := by
    intro x
    rw [hF_eq]
    intro a ha
    have hxA : ∀ b ∈ A, b ⟨(x : ℂ), hFL x.2⟩ = ⟨(x : ℂ), hFL x.2⟩ :=
      (hF_eq ⟨(x : ℂ), hFL x.2⟩).mp x.2
    have hconj : τ * a * τ⁻¹ ∈ A := by
      simpa [inv_inv] using index_two_conj_mem A hA_idx ha τ⁻¹
    have hact := hxA (τ * a * τ⁻¹) hconj
    have h1 : (a * τ⁻¹) ⟨(x : ℂ), hFL x.2⟩ = (τ⁻¹ * (τ * a * τ⁻¹)) ⟨(x : ℂ), hFL x.2⟩ := by
      congr 1; rw [← mul_assoc, inv_mul_cancel_left]
    simpa [AlgEquiv.mul_apply, hact] using h1
  let σ_F : F ≃ₐ[ℚ] F :=
    { toFun := fun x => ⟨(τ ⟨(x : ℂ), hFL x.2⟩ : ℂ), hτ_mem x⟩
      invFun := fun x => ⟨(τ⁻¹ ⟨(x : ℂ), hFL x.2⟩ : ℂ), hτ_inv_mem x⟩
      left_inv := fun x => by
        ext
        change (τ⁻¹ (τ ⟨(x : ℂ), hFL x.2⟩) : ℂ) = (x : ℂ)
        simp
      right_inv := fun x => by
        ext
        change (τ (τ⁻¹ ⟨(x : ℂ), hFL x.2⟩) : ℂ) = (x : ℂ)
        simp
      map_mul' := fun x y => by
        ext
        change (τ (⟨(x : ℂ), hFL x.2⟩ * ⟨(y : ℂ), hFL y.2⟩) : ℂ) = _
        rw [map_mul]; rfl
      map_add' := fun x y => by
        ext
        change (τ (⟨(x : ℂ), hFL x.2⟩ + ⟨(y : ℂ), hFL y.2⟩) : ℂ) = _
        rw [map_add]; rfl
      commutes' := fun r => by
        ext
        change (τ (algebraMap ℚ L r) : ℂ) = _
        rw [AlgEquiv.commutes]; rfl }
  have hσ_ne : σ_F ≠ 1 := by
    intro h1
    have hfix : τ ∈ IntermediateField.fixingSubgroup K := by
      intro ⟨x, hx⟩
      have hxF : (x : ℂ) ∈ F := ⟨x, hx, rfl⟩
      have hact := congrArg (fun f : F ≃ₐ[ℚ] F => (f ⟨(x : ℂ), hxF⟩ : ℂ)) h1
      apply Subtype.ext
      exact hact
    rw [IntermediateField.fixingSubgroup_fixedField A] at hfix
    exact hτ hfix
  have hσ_sq : σ_F * σ_F = 1 := by
    ext x
    change (τ (τ ⟨(x : ℂ), hFL x.2⟩) : ℂ) = (x : ℂ)
    have hτ2 : τ * τ ∈ A := index_two_mul_mem_of_not_mem A hA_idx hτ hτ
    have hxA := (hF_eq ⟨(x : ℂ), hFL x.2⟩).mp x.2 (τ * τ) hτ2
    simpa [AlgEquiv.mul_apply] using congrArg (Subtype.val : L → ℂ) hxA
  have hσ_fix_rat : ∀ y : F, σ_F y = y → ∃ q : ℚ, algebraMap ℚ F q = y := by
    intro y hy
    let yL : L := ⟨(y : ℂ), hFL y.2⟩
    have hyA : ∀ a ∈ A, a yL = yL := (hF_eq yL).mp y.2
    have hyτ : τ yL = yL := Subtype.ext (congrArg (Subtype.val : F → ℂ) hy)
    have hy_all : yL ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      by_cases hgA : g ∈ A
      · exact hyA g hgA
      · have hta : τ⁻¹ * g ∈ A :=
          index_two_mul_mem_of_not_mem A hA_idx (fun h => hτ (inv_inv τ ▸ A.inv_mem h)) hgA
        have hmul : g = τ * (τ⁻¹ * g) := (mul_inv_cancel_left τ g).symm
        rw [hmul, AlgEquiv.mul_apply, hyA _ hta, hyτ]
    rw [IsGalois.fixedField_top] at hy_all
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hy_all
    refine ⟨q, Subtype.ext ?_⟩
    exact congrArg (Subtype.val : L → ℂ) hq
  exact ⟨F, hnfF, hFL, hrankF, hF_eq, σ_F, hσ_ne, hσ_sq, hσ_fix_rat, fun _ => rfl⟩

end QuadraticSubfield

section QuadraticIdealArithmetic

private lemma exists_prime_dvd_and_mem_of_isPrime {F : Type*} [Field F] [NumberField F]
    {P : Ideal (𝓞 F)} (hP : P.IsPrime) (hPbot : P ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Ideal.absNorm P ∧ (q : 𝓞 F) ∈ P := by
  have haux : ∀ n : ℕ, (n : 𝓞 F) ∈ P → n ≠ 0 → n ≠ 1 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q : 𝓞 F) ∈ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | h k ih =>
      intro hmem hne0 hne1
      obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hne1
      obtain ⟨m, rfl⟩ := hqk
      have hmul_mem : ((q : 𝓞 F) * (m : 𝓞 F)) ∈ P := by simpa [Nat.cast_mul] using hmem
      rcases hP.mem_or_mem hmul_mem with hqP | hmP
      · exact ⟨q, hq, dvd_mul_right q m, hqP⟩
      · have hm0 : m ≠ 0 := right_ne_zero_of_mul hne0
        have hm_lt : m < q * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hq.one_lt
        have hm1 : m ≠ 1 := by
          intro h1; subst h1
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmP (by simp))
        obtain ⟨r, hr, hrm, hrP⟩ := ih m hm_lt hmP hm0 hm1
        exact ⟨r, hr, dvd_mul_of_dvd_right hrm q, hrP⟩
  exact haux (Ideal.absNorm P) (Ideal.absNorm_mem P)
    (Ideal.absNorm_eq_zero_iff.not.mpr hPbot)
    (Ideal.absNorm_eq_one_iff.not.mpr hP.ne_top)

private lemma prime_dvd_absNorm_iff_dvd_span {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 F)} (hP : P.IsPrime) (hPbot : P ≠ ⊥) :
    p ∣ Ideal.absNorm P ↔ P ∣ Ideal.span {(p : 𝓞 F)} := by
  constructor
  · intro hdvd
    obtain ⟨q, hq, _, hqP⟩ := exists_prime_dvd_and_mem_of_isPrime hP hPbot
    have hPdvd_q : P ∣ Ideal.span {(q : 𝓞 F)} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqP)
    have hnorm_dvd : Ideal.absNorm P ∣ q ^ Module.finrank ℤ (𝓞 F) := by
      have := map_dvd Ideal.absNorm hPdvd_q
      rwa [Ideal.absNorm_span_natCast] at this
    have hpq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hdvd.trans hnorm_dvd))
    subst hpq
    exact hPdvd_q
  · intro hdvd
    have h1 : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) :=
      map_dvd Ideal.absNorm hdvd
    rw [Ideal.absNorm_span_natCast] at h1
    have hne1 : Ideal.absNorm P ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hP.ne_top
    obtain ⟨q, hq, hqP⟩ := Nat.exists_prime_and_dvd hne1
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqP.trans h1))
    subst hqp
    exact hqP

private lemma quadratic_prime_splitting {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (σ_F : F ≃ₐ[ℚ] F) (hσ_sq : σ_F * σ_F = 1)
    (hσ_fix_rat : ∀ y : F, σ_F y = y → ∃ q : ℚ, algebraMap ℚ F q = y)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ (NumberField.discr F).natAbs)) :
    let σ_O : 𝓞 F ≃+* 𝓞 F := NumberField.RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    ((Ideal.span {(p : 𝓞 F)}).IsPrime ∧ Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ 2) ∨
    (∃ 𝔭₁ 𝔭₂ : Ideal (𝓞 F), 𝔭₁.IsPrime ∧ 𝔭₂.IsPrime ∧ 𝔭₁ ≠ ⊥ ∧ 𝔭₂ ≠ ⊥ ∧ 𝔭₁ ≠ 𝔭₂ ∧
      Ideal.span {(p : 𝓞 F)} = 𝔭₁ * 𝔭₂ ∧
      Ideal.absNorm 𝔭₁ = p ∧ Ideal.absNorm 𝔭₂ = p ∧
      𝔭₂ = 𝔭₁.map σ_O) := by
  intro σ_O
  let I₀ : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hnormI₀ : Ideal.absNorm I₀ = p ^ 2 := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg]
  have hI₀_ne : I₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hnormI₀
    exact (pow_ne_zero 2 hp.ne_zero) hnormI₀.symm
  let S : Multiset (Ideal (𝓞 F)) := UniqueFactorizationMonoid.normalizedFactors I₀
  have hS_prod : S.prod = I₀ := Ideal.prod_normalizedFactors_eq_self hI₀_ne
  have hS_norm : (S.map Ideal.absNorm).prod = p ^ 2 := by
    rw [← map_multiset_prod, hS_prod, hnormI₀]
  have hS_prime : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ (Ideal.absNorm P = p ∨ Ideal.absNorm P = p ^ 2) := by
    intro P hP
    have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hPbot : P ≠ ⊥ := hPprime.ne_zero
    have hPisP : P.IsPrime := Ideal.isPrime_of_prime hPprime
    refine ⟨hPisP, hPbot, ?_⟩
    have hPdvd : Ideal.absNorm P ∣ p ^ 2 := by
      rw [← hS_norm]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem Ideal.absNorm hP)
    have hPne1 : Ideal.absNorm P ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hPisP.ne_top
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hPdvd
    have hk_ne0 : k ≠ 0 := by intro h0; subst h0; rw [pow_zero] at hk_eq; exact hPne1 hk_eq
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · left; simpa using hk_eq
    · right; exact hk_eq
  have hS_card_pos : 0 < S.card := by
    by_contra h0
    have hS0 : S = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hS0, Multiset.map_zero, Multiset.prod_zero] at hS_norm
    have := hp.two_le
    nlinarith
  have hS_card_le : S.card ≤ 2 := by
    have hpow : ∀ (T : Multiset (Ideal (𝓞 F))), (∀ P ∈ T, p ≤ Ideal.absNorm P) →
        p ^ T.card ≤ (T.map Ideal.absNorm).prod := by
      intro T
      induction T using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hge
        simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
        have ha : p ≤ Ideal.absNorm a := hge a (Multiset.mem_cons_self a s)
        have hs : p ^ s.card ≤ (s.map Ideal.absNorm).prod :=
          ih (fun P hP => hge P (Multiset.mem_cons_of_mem hP))
        calc p ^ s.card * p = p * p ^ s.card := mul_comm _ _
          _ ≤ Ideal.absNorm a * (s.map Ideal.absNorm).prod := Nat.mul_le_mul ha hs
    have hge : ∀ P ∈ S, p ≤ Ideal.absNorm P := by
      intro P hP
      rcases (hS_prime P hP).2.2 with h1 | h2
      · omega
      · rw [h2]; exact Nat.le_self_pow (by decide : 2 ≠ 0) p
    have hle := hpow S hge
    rw [hS_norm] at hle
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  have hcard_cases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h1 | h2
  · left
    obtain ⟨P, hP⟩ := Multiset.card_eq_one.mp h1
    have hPmem : P ∈ S := by rw [hP]; simp
    have hI₀_eq : I₀ = P := by rw [← hS_prod, hP, Multiset.prod_singleton]
    refine ⟨?_, hnormI₀⟩
    change I₀.IsPrime
    rw [hI₀_eq]
    exact (hS_prime P hPmem).1
  · right
    obtain ⟨P₁, P₂, hS_eq⟩ := Multiset.card_eq_two.mp h2
    have h1mem : P₁ ∈ S := by rw [hS_eq]; simp
    have h2mem : P₂ ∈ S := by rw [hS_eq]; simp
    obtain ⟨hP₁_isP, hP₁_bot, hP₁_n⟩ := hS_prime P₁ h1mem
    obtain ⟨hP₂_isP, hP₂_bot, hP₂_n⟩ := hS_prime P₂ h2mem
    have hprod : I₀ = P₁ * P₂ := by rw [← hS_prod, hS_eq, Multiset.prod_pair]
    have hmul_norm : Ideal.absNorm P₁ * Ideal.absNorm P₂ = p ^ 2 := by
      rw [← map_mul, ← hprod, hnormI₀]
    have hP₁_norm : Ideal.absNorm P₁ = p := by
      rcases hP₁_n with h | h
      · exact h
      · rw [h] at hmul_norm
        have hP₂_1 : Ideal.absNorm P₂ = 1 :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using hmul_norm)
        exact False.elim (Ideal.absNorm_eq_one_iff.not.mpr hP₂_isP.ne_top hP₂_1)
    have hP₂_norm : Ideal.absNorm P₂ = p := by
      rw [hP₁_norm, sq] at hmul_norm
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul_norm
    have hne : P₁ ≠ P₂ := by
      intro heq
      subst heq
      have hp_int_ndvd : ¬ ((p : ℤ) ∣ NumberField.discr F) := by
        intro h
        exact hndvd (Int.ofNat_dvd_left.mp h)
      have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hunr : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) :=
        (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hp_int_prime).mp hp_int_ndvd
      have hp_mem_P₁ : ((p : ℤ) : 𝓞 F) ∈ P₁ := by
        have hle : I₀ ≤ P₁ := by rw [hprod]; exact Ideal.mul_le_right
        exact hle (by simpa [I₀] using Ideal.subset_span (Set.mem_singleton (p : 𝓞 F)))
      have hlo : P₁.LiesOver (Ideal.span {(p : ℤ)}) :=
        (Ideal.liesOver_span_iff hP₁_isP.ne_top hp_int_prime).mpr hp_mem_P₁
      have hram1 : Ideal.ramificationIdx P₁ ℤ = 1 :=
        Algebra.IsUnramifiedIn.ramificationIdx_eq_one hunr hlo
      have hmap_eq : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = I₀ := by
        simp [I₀, Ideal.map_span]
      have hcount := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        (Ideal.span {(p : ℤ)}) P₁ (hmap_eq ▸ hI₀_ne)
      rw [hram1, hmap_eq] at hcount
      change 1 = S.count P₁ at hcount
      rw [hS_eq] at hcount
      simp at hcount
    have hmap_eq : P₂ = P₁.map σ_O := by
      have hσ_I₀ : I₀.map σ_O = I₀ := by simp [I₀, Ideal.map_span]
      have hσP₁_prime : (P₁.map σ_O).IsPrime := Ideal.map_isPrime_of_equiv σ_O
      have hσP₁_dvd : P₁.map σ_O ∣ I₀ := by
        rw [← hσ_I₀, Ideal.dvd_iff_le]
        exact Ideal.map_mono (f := σ_O.toRingHom) (by rw [hprod]; exact Ideal.mul_le_left)
      have hσP₁_bot : P₁.map σ_O ≠ ⊥ := by
        intro hbot
        apply hP₁_bot
        have h1 : Ideal.map σ_O.symm.toRingHom (Ideal.map σ_O.toRingHom P₁) = ⊥ := by
          change (P₁.map σ_O).map σ_O.symm = ⊥
          rw [hbot, Ideal.map_bot]
        rw [Ideal.map_map] at h1
        have hcomp : σ_O.symm.toRingHom.comp σ_O.toRingHom = RingHom.id (𝓞 F) :=
          RingHom.ext fun z => σ_O.symm_apply_apply z
        rwa [hcomp, Ideal.map_id] at h1
      have hσP₁_cases : P₁.map σ_O = P₁ ∨ P₁.map σ_O = P₂ := by
        have h1 : P₁.map σ_O ∣ P₁ * P₂ := hprod ▸ hσP₁_dvd
        have hP1' : Prime (P₁.map σ_O) := Ideal.prime_of_isPrime hσP₁_bot hσP₁_prime
        rcases hP1'.dvd_or_dvd h1 with hd1 | hd2
        · left
          have hmax : P₁.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₁_bot hP₁_isP
          exact (hmax.eq_of_le hσP₁_prime.ne_top (Ideal.dvd_iff_le.mp hd1)).symm
        · right
          have hmax : P₂.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₂_bot hP₂_isP
          exact (hmax.eq_of_le hσP₁_prime.ne_top (Ideal.dvd_iff_le.mp hd2)).symm
      rcases hσP₁_cases with hfix | hswap
      · exfalso
        have hnot_le : ¬ (P₁ ≤ P₂) := by
          intro hle
          have hmax : P₁.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₁_bot hP₁_isP
          exact hne (hmax.eq_of_le hP₂_isP.ne_top hle)
        obtain ⟨x, hx1, hx2⟩ := SetLike.not_le_iff_exists.mp hnot_le
        have hσx1 : σ_O x ∈ P₁ := by
          rw [← hfix]
          exact Ideal.mem_map_of_mem σ_O hx1
        have hσ_fix_int : ∀ z : 𝓞 F, σ_O z = z → ∃ k : ℤ, (k : 𝓞 F) = z := by
          intro z hz
          have hzF : σ_F (z : F) = (z : F) := congrArg (Subtype.val : 𝓞 F → F) hz
          obtain ⟨q, hq⟩ := hσ_fix_rat (z : F) hzF
          have hint_q : IsIntegral ℤ q := by
            have hz_int : IsIntegral ℤ (algebraMap ℚ F q) := hq ▸ z.2
            exact (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hz_int
          obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
          refine ⟨k, ?_⟩
          apply Subtype.ext
          change ((k : 𝓞 F) : F) = (z : F)
          rw [← hq, ← hk]
          simp
        have hσ_sq_O : ∀ z : 𝓞 F, σ_O (σ_O z) = z := by
          intro z
          apply Subtype.ext
          change (σ_F * σ_F) (z : F) = (z : F)
          rw [hσ_sq]; rfl
        obtain ⟨kt, hkt⟩ := hσ_fix_int (x + σ_O x) (by rw [map_add, hσ_sq_O, add_comm])
        obtain ⟨kn, hkn⟩ := hσ_fix_int (x * σ_O x) (by rw [map_mul, hσ_sq_O, mul_comm])
        have hmem_int_P₂ : ∀ k : ℤ, (k : 𝓞 F) ∈ P₁ → (k : 𝓞 F) ∈ P₂ := by
          intro k hk1
          have hpk : (p : ℤ) ∣ k := by
            have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            have hlo : P₁.LiesOver (Ideal.span {(p : ℤ)}) :=
              (Ideal.liesOver_span_iff hP₁_isP.ne_top hp_int_prime).mpr (by
                have hle : I₀ ≤ P₁ := by rw [hprod]; exact Ideal.mul_le_left
                exact hle (by simpa [I₀] using Ideal.subset_span (Set.mem_singleton (p : 𝓞 F))))
            have hk_under : k ∈ P₁.under ℤ := hk1
            rw [← hlo.over, Ideal.mem_span_singleton] at hk_under
            exact hk_under
          obtain ⟨m, rfl⟩ := hpk
          have hp2 : ((p : ℤ) : 𝓞 F) ∈ P₂ := by
            have hle : I₀ ≤ P₂ := by rw [hprod]; exact Ideal.mul_le_right
            exact hle (by simpa [I₀] using Ideal.subset_span (Set.mem_singleton (p : 𝓞 F)))
          rw [Int.cast_mul]
          exact P₂.mul_mem_right _ hp2
        have ht2 : x + σ_O x ∈ P₂ := by
          rw [← hkt]
          exact hmem_int_P₂ kt (hkt.symm ▸ P₁.add_mem hx1 hσx1)
        have hn2 : x * σ_O x ∈ P₂ := by
          rw [← hkn]
          exact hmem_int_P₂ kn (hkn.symm ▸ P₁.mul_mem_right _ hx1)
        rcases hP₂_isP.mem_or_mem hn2 with hx2' | hσx2
        · exact hx2 hx2'
        · have hx2' : x ∈ P₂ := by
            have : x = (x + σ_O x) - σ_O x := by ring
            rw [this]
            exact P₂.sub_mem ht2 hσx2
          exact hx2 hx2'
      · exact hswap.symm
    exact ⟨P₁, P₂, hP₁_isP, hP₂_isP, hP₁_bot, hP₂_bot, hne, hprod, hP₁_norm, hP₂_norm, hmap_eq⟩

private noncomputable def idealNormSum {F : Type*} [Field F] [NumberField F]
    (χ : Ideal (𝓞 F) → ℂ) (n : ℕ) : ℂ :=
  ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1

private lemma idealNormSum_zero {F : Type*} [Field F] [NumberField F]
    (χ : Ideal (𝓞 F) → ℂ) (hbot : χ ⊥ = 0) :
    idealNormSum χ 0 = 0 := by
  unfold idealNormSum
  have h0 : ∀ J : {J : Ideal (𝓞 F) // Ideal.absNorm J = 0}, χ J.1 = 0 := by
    intro J
    have hJ : J.1 = ⊥ := Ideal.absNorm_eq_zero_iff.mp J.2
    rw [hJ, hbot]
  simp [h0]

private lemma idealNormSum_one {F : Type*} [Field F] [NumberField F]
    (χ : Ideal (𝓞 F) → ℂ) (htop : χ ⊤ = 1) :
    idealNormSum χ 1 = 1 := by
  unfold idealNormSum
  let u : {J : Ideal (𝓞 F) // Ideal.absNorm J = 1} := ⟨⊤, Ideal.absNorm_eq_one_iff.mpr rfl⟩
  have huniq : ∀ J : {J : Ideal (𝓞 F) // Ideal.absNorm J = 1}, J = u :=
    fun J => Subtype.ext (Ideal.absNorm_eq_one_iff.mp J.2)
  let _ : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = 1} :=
    ⟨{u}, fun J => by simp [huniq J]⟩
  rw [tsum_fintype]
  change ∑ J ∈ ({u} : Finset _), χ J.1 = 1
  simp [u, htop]

private lemma idealNormSum_isIntegral {F : Type*} [Field F] [NumberField F]
    (χ : Ideal (𝓞 F) → ℂ) (hint : ∀ J : Ideal (𝓞 F), IsIntegral ℤ (χ J)) (n : ℕ) :
    IsIntegral ℤ (idealNormSum χ n) := by
  unfold idealNormSum
  have : Finite {J : Ideal (𝓞 F) // Ideal.absNorm J = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  let _ : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = n} := Fintype.ofFinite _
  rw [tsum_fintype]
  change (∑ J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) ∈ integralClosure ℤ ℂ
  exact sum_mem fun J _ => hint J.1

private lemma idealNormSum_mul_coprime {F : Type*} [Field F] [NumberField F]
    (χ : Ideal (𝓞 F) → ℂ) (hmul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    idealNormSum χ (m * n) = idealNormSum χ m * idealNormSum χ n := by
  unfold idealNormSum
  have : Finite {J : Ideal (𝓞 F) // Ideal.absNorm J = m} := Ideal.finite_setOfPred_absNorm_eq m
  have : Finite {J : Ideal (𝓞 F) // Ideal.absNorm J = n} := Ideal.finite_setOfPred_absNorm_eq n
  have : Finite {J : Ideal (𝓞 F) // Ideal.absNorm J = m * n} :=
    Ideal.finite_setOfPred_absNorm_eq (m * n)
  letI : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = m} := Fintype.ofFinite _
  letI : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = n} := Fintype.ofFinite _
  letI : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = m * n} := Fintype.ofFinite _
  let φ : {J : Ideal (𝓞 F) // Ideal.absNorm J = m} × {J : Ideal (𝓞 F) // Ideal.absNorm J = n} →
      {K : Ideal (𝓞 F) // Ideal.absNorm K = m * n} :=
    fun p => ⟨p.1.1 * p.2.1, by rw [map_mul, p.1.2, p.2.2]⟩
  have hcop_prod : ∀ (T : Multiset (Ideal (𝓞 F))) (k : ℕ),
      (∀ P ∈ T, (Ideal.absNorm P).Coprime k) → (Ideal.absNorm T.prod).Coprime k := by
    intro T k
    induction T using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h1
      rw [Multiset.prod_cons, map_mul]
      exact (h1 a (Multiset.mem_cons_self a s)).mul_left
        (ih (fun P hP => h1 P (Multiset.mem_cons_of_mem hP)))
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨I₁, hI₁⟩, ⟨J₁, hJ₁⟩⟩ ⟨⟨I₂, hI₂⟩, ⟨J₂, hJ₂⟩⟩ heq
      have hprod : I₁ * J₁ = I₂ * J₂ := congrArg Subtype.val heq
      have hne1 : I₁ ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at hI₁; omega
      have hne2 : J₁ ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at hJ₁; omega
      have hne3 : I₂ ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at hI₂; omega
      have hne4 : J₂ ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at hJ₂; omega
      have hnf : UniqueFactorizationMonoid.normalizedFactors I₁ +
          UniqueFactorizationMonoid.normalizedFactors J₁ =
          UniqueFactorizationMonoid.normalizedFactors I₂ +
          UniqueFactorizationMonoid.normalizedFactors J₂ := by
        rw [← UniqueFactorizationMonoid.normalizedFactors_mul hne1 hne2,
          ← UniqueFactorizationMonoid.normalizedFactors_mul hne3 hne4, hprod]
      have hfilt_m : ∀ (I₀ : Ideal (𝓞 F)) (hI₀ : Ideal.absNorm I₀ = m)
          (J₀ : Ideal (𝓞 F)) (hJ₀ : Ideal.absNorm J₀ = n),
          (UniqueFactorizationMonoid.normalizedFactors I₀ +
            UniqueFactorizationMonoid.normalizedFactors J₀).filter
            (fun P => Ideal.absNorm P ∣ m) =
            UniqueFactorizationMonoid.normalizedFactors I₀ := by
        intro I₀ hI₀ J₀ hJ₀
        rw [Multiset.filter_add]
        have hleft : (UniqueFactorizationMonoid.normalizedFactors I₀).filter
            (fun P => Ideal.absNorm P ∣ m) = UniqueFactorizationMonoid.normalizedFactors I₀ := by
          apply Multiset.filter_eq_self.mpr
          intro P hP
          rw [← hI₀]
          exact map_dvd Ideal.absNorm (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
        have hright : (UniqueFactorizationMonoid.normalizedFactors J₀).filter
            (fun P => Ideal.absNorm P ∣ m) = 0 := by
          apply Multiset.filter_eq_nil.mpr
          intro P hP hdvd_m
          have hdvd_n : Ideal.absNorm P ∣ n := by
            rw [← hJ₀]
            exact map_dvd Ideal.absNorm (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
          have h1 : Ideal.absNorm P ∣ Nat.gcd m n := Nat.dvd_gcd hdvd_m hdvd_n
          rw [hcop.gcd_eq_one, Nat.dvd_one] at h1
          have hPprime : P.IsPrime := Ideal.isPrime_of_prime
            (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
          exact Ideal.absNorm_eq_one_iff.not.mpr hPprime.ne_top h1
        rw [hleft, hright, add_zero]
      have hI_nf : UniqueFactorizationMonoid.normalizedFactors I₁ =
          UniqueFactorizationMonoid.normalizedFactors I₂ := by
        have := congrArg (Multiset.filter (fun P : Ideal (𝓞 F) => Ideal.absNorm P ∣ m)) hnf
        rwa [hfilt_m I₁ hI₁ J₁ hJ₁, hfilt_m I₂ hI₂ J₂ hJ₂] at this
      have hI_eq : I₁ = I₂ := by
        rw [← Ideal.prod_normalizedFactors_eq_self hne1,
          ← Ideal.prod_normalizedFactors_eq_self hne3, hI_nf]
      have hJ_nf : UniqueFactorizationMonoid.normalizedFactors J₁ =
          UniqueFactorizationMonoid.normalizedFactors J₂ := by
        rw [hI_nf] at hnf
        exact add_left_cancel hnf
      have hJ_eq : J₁ = J₂ := by
        rw [← Ideal.prod_normalizedFactors_eq_self hne2,
          ← Ideal.prod_normalizedFactors_eq_self hne4, hJ_nf]
      ext <;> simp [hI_eq, hJ_eq]
    · rintro ⟨K, hK⟩
      have hK_ne : K ≠ ⊥ := fun h => by
        rw [h, Ideal.absNorm_bot] at hK; exact (Nat.mul_pos hm hn).ne' hK.symm
      let S := UniqueFactorizationMonoid.normalizedFactors K
      let S₁ := S.filter (fun P => Ideal.absNorm P ∣ m)
      let S₂ := S.filter (fun P => ¬ (Ideal.absNorm P ∣ m))
      have hS_split : S = S₁ + S₂ := (Multiset.filter_add_not _ S).symm
      let I₀ : Ideal (𝓞 F) := S₁.prod
      let J₀ : Ideal (𝓞 F) := S₂.prod
      have hIJ : I₀ * J₀ = K := by
        rw [← Multiset.prod_add, ← hS_split, Ideal.prod_normalizedFactors_eq_self hK_ne]
      have hnorm_prod : Ideal.absNorm I₀ * Ideal.absNorm J₀ = m * n := by
        rw [← map_mul, hIJ, hK]
      have hI_cop_n : (Ideal.absNorm I₀).Coprime n :=
        hcop_prod S₁ n fun P hP => hcop.coprime_dvd_left (Multiset.mem_filter.mp hP).2
      have hJ_cop_m : (Ideal.absNorm J₀).Coprime m := by
        refine hcop_prod S₂ m fun P hP => ?_
        have hPmem : P ∈ S := (Multiset.mem_filter.mp hP).1
        have hPnotm : ¬ (Ideal.absNorm P ∣ m) := (Multiset.mem_filter.mp hP).2
        have hPpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
        have hPprime : P.IsPrime := Ideal.isPrime_of_prime hPpr
        obtain ⟨q, hq, _, hqP⟩ := exists_prime_dvd_and_mem_of_isPrime hPprime hPpr.ne_zero
        have hPdvd_qpow : Ideal.absNorm P ∣ q ^ Module.finrank ℤ (𝓞 F) := by
          have := map_dvd Ideal.absNorm
            (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqP))
          rwa [Ideal.absNorm_span_natCast] at this
        obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hq).mp hPdvd_qpow
        have hPdvd_mn : Ideal.absNorm P ∣ m * n := by
          rw [← hK]
          exact map_dvd Ideal.absNorm (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem)
        have hq_not_m : ¬ (q ∣ m) := by
          intro hqm
          have hq_not_n : ¬ (q ∣ n) := fun hqn =>
            hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm hqn)
          have hP_cop_n : (Ideal.absNorm P).Coprime n := by
            rw [hk_eq]
            exact (hq.coprime_iff_not_dvd.mpr hq_not_n).pow_left k
          exact hPnotm (hP_cop_n.dvd_of_dvd_mul_right hPdvd_mn)
        rw [hk_eq]
        exact (hq.coprime_iff_not_dvd.mpr hq_not_m).pow_left k
      have hI_dvd_m : Ideal.absNorm I₀ ∣ m :=
        hI_cop_n.dvd_of_dvd_mul_right ⟨Ideal.absNorm J₀, hnorm_prod.symm⟩
      have hJ_dvd_n : Ideal.absNorm J₀ ∣ n :=
        hJ_cop_m.dvd_of_dvd_mul_left ⟨Ideal.absNorm I₀, by linarith⟩
      have hI_eq_m : Ideal.absNorm I₀ = m := by
        have hle1 : Ideal.absNorm I₀ ≤ m := Nat.le_of_dvd hm hI_dvd_m
        have hle2 : Ideal.absNorm J₀ ≤ n := Nat.le_of_dvd hn hJ_dvd_n
        have hJ_pos : 0 < Ideal.absNorm J₀ := by
          by_contra h0; push Not at h0
          have hJ0 : Ideal.absNorm J₀ = 0 := by omega
          rw [hJ0, mul_zero] at hnorm_prod
          exact (Nat.mul_pos hm hn).ne' hnorm_prod.symm
        nlinarith
      have hJ_eq_n : Ideal.absNorm J₀ = n := by
        rw [hI_eq_m] at hnorm_prod
        exact Nat.eq_of_mul_eq_mul_left hm hnorm_prod
      exact ⟨(⟨I₀, hI_eq_m⟩, ⟨J₀, hJ_eq_n⟩), Subtype.ext hIJ⟩
  rw [tsum_fintype, tsum_fintype, tsum_fintype]
  rw [← Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij)
    (fun p => χ (φ p).1) (fun K => χ K.1) (fun _ => rfl)]
  simp only [φ, hmul, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma idealNormSum_inert_pow {F : Type*} [Field F] [NumberField F]
    (χ : Ideal (𝓞 F) → ℂ) (htop : χ ⊤ = 1) (hmul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    {p : ℕ} (hp : p.Prime)
    (hinert : (Ideal.span {(p : 𝓞 F)}).IsPrime)
    (hnorm : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ 2) :
    ∀ k : ℕ,
      idealNormSum χ (p ^ k) =
        if k % 2 = 0 then (χ (Ideal.span {(p : 𝓞 F)})) ^ (k / 2) else 0 := by
  let P₀ : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hnorm' : Ideal.absNorm P₀ = p ^ 2 := hnorm
  have hP₀_ne : P₀ ≠ ⊥ := fun h => by
    rw [h, Ideal.absNorm_bot] at hnorm'; exact (pow_ne_zero 2 hp.ne_zero) hnorm'.symm
  have hP₀_max : P₀.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₀_ne hinert
  have huniq_prime : ∀ Q : Ideal (𝓞 F), Q.IsPrime → Q ≠ ⊥ → p ∣ Ideal.absNorm Q → Q = P₀ := by
    intro Q hQ hQbot hdvd
    have hQdvd : Q ∣ P₀ := (prime_dvd_absNorm_iff_dvd_span hp hQ hQbot).mp hdvd
    exact (hP₀_max.eq_of_le hQ.ne_top (Ideal.dvd_iff_le.mp hQdvd)).symm
  have hpow_only : ∀ (k : ℕ) (J : Ideal (𝓞 F)), Ideal.absNorm J = p ^ k →
      ∃ r : ℕ, k = 2 * r ∧ J = P₀ ^ r := by
    intro k J hJ
    have hJne : J ≠ ⊥ := fun h => by
      rw [h, Ideal.absNorm_bot] at hJ; exact (pow_ne_zero k hp.ne_zero) hJ.symm
    set S := UniqueFactorizationMonoid.normalizedFactors J
    have hall : ∀ Q ∈ S, Q = P₀ := by
      intro Q hQ
      have hQpr := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
      have hQdvd : Ideal.absNorm Q ∣ p ^ k :=
        hJ ▸ map_dvd Ideal.absNorm (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ)
      have hQne1 : Ideal.absNorm Q ≠ 1 :=
        Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hQpr).ne_top
      obtain ⟨q, hq, hqQ⟩ := Nat.exists_prime_and_dvd hQne1
      have hqp : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqQ.trans hQdvd))
      subst hqp
      exact huniq_prime Q (Ideal.isPrime_of_prime hQpr) hQpr.ne_zero hqQ
    have hS_eq : S = Multiset.replicate S.card P₀ := Multiset.eq_replicate_card.mpr hall
    have hJ_eq : J = P₀ ^ S.card := by
      have h1 : S.prod = J := Ideal.prod_normalizedFactors_eq_self hJne
      have h2 : S.prod = (Multiset.replicate S.card P₀).prod := congrArg Multiset.prod hS_eq
      rw [← h1, h2, Multiset.prod_replicate]
    have hnorm_eq : p ^ k = p ^ (2 * S.card) := by
      rw [← hJ, hJ_eq, map_pow, hnorm', ← pow_mul]
    have hk_eq : k = 2 * S.card := Nat.pow_right_injective hp.two_le hnorm_eq
    exact ⟨S.card, hk_eq, hJ_eq⟩
  intro k
  unfold idealNormSum
  by_cases heven : k % 2 = 0
  · rw [if_pos heven]
    have hk_eq : k = 2 * (k / 2) := by omega
    rw [tsum_eq_single (⟨P₀ ^ (k / 2), by rw [map_pow, hnorm', ← pow_mul, ← hk_eq]⟩ :
      {J : Ideal (𝓞 F) // Ideal.absNorm J = p ^ k})]
    · change χ (P₀ ^ (k / 2)) = (χ P₀) ^ (k / 2)
      induction (k / 2) with
      | zero => simpa using htop
      | succ r ih => rw [pow_succ, hmul, ih, pow_succ]
    · intro J hJ
      exfalso
      obtain ⟨r, hrk, hJr⟩ := hpow_only k J.1 J.2
      have hr : r = k / 2 := by omega
      exact hJ (Subtype.ext (by rw [hJr, hr]))
  · rw [if_neg heven]
    have hempty : IsEmpty {J : Ideal (𝓞 F) // Ideal.absNorm J = p ^ k} := by
      refine ⟨fun ⟨J, hJ⟩ => ?_⟩
      obtain ⟨r, hrk, _⟩ := hpow_only k J hJ
      omega
    exact tsum_empty

private lemma idealNormSum_split_pow {F : Type*} [Field F] [NumberField F]
    (χ : Ideal (𝓞 F) → ℂ) (htop : χ ⊤ = 1) (hmul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : Ideal (𝓞 F)} (hP₁ : P₁.IsPrime) (hP₂ : P₂.IsPrime)
    (hP₁_bot : P₁ ≠ ⊥) (hP₂_bot : P₂ ≠ ⊥) (hne : P₁ ≠ P₂)
    (hprod : Ideal.span {(p : 𝓞 F)} = P₁ * P₂)
    (hnorm₁ : Ideal.absNorm P₁ = p) (hnorm₂ : Ideal.absNorm P₂ = p) :
    ∀ k : ℕ,
      idealNormSum χ (p ^ k) =
        ∑ i ∈ Finset.range (k + 1), (χ P₁) ^ i * (χ P₂) ^ (k - i) := by
  have hP₁_max : P₁.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₁_bot hP₁
  have hP₂_max : P₂.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₂_bot hP₂
  have hχ_pow : ∀ (J : Ideal (𝓞 F)) (m : ℕ), χ (J ^ m) = (χ J) ^ m := by
    intro J m
    induction m with
    | zero => simpa using htop
    | succ r ih => rw [pow_succ, hmul, ih, pow_succ]
  have hprime_cases : ∀ Q : Ideal (𝓞 F), Q.IsPrime → Q ≠ ⊥ → p ∣ Ideal.absNorm Q →
      Q = P₁ ∨ Q = P₂ := by
    intro Q hQ hQbot hdvd
    have hQdvd : Q ∣ P₁ * P₂ := hprod ▸ (prime_dvd_absNorm_iff_dvd_span hp hQ hQbot).mp hdvd
    have hQpr : Prime Q := Ideal.prime_of_isPrime hQbot hQ
    rcases hQpr.dvd_or_dvd hQdvd with h1 | h2
    · left; exact (hP₁_max.eq_of_le hQ.ne_top (Ideal.dvd_iff_le.mp h1)).symm
    · right; exact (hP₂_max.eq_of_le hQ.ne_top (Ideal.dvd_iff_le.mp h2)).symm
  intro k
  unfold idealNormSum
  have : Finite {J : Ideal (𝓞 F) // Ideal.absNorm J = p ^ k} :=
    Ideal.finite_setOfPred_absNorm_eq (p ^ k)
  letI : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = p ^ k} := Fintype.ofFinite _
  let φ : Fin (k + 1) → {J : Ideal (𝓞 F) // Ideal.absNorm J = p ^ k} :=
    fun i => ⟨P₁ ^ i.1 * P₂ ^ (k - i.1), by
      rw [map_mul, map_pow, map_pow, hnorm₁, hnorm₂, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have heq : P₁ ^ i.1 * P₂ ^ (k - i.1) = P₁ ^ j.1 * P₂ ^ (k - j.1) :=
        congrArg Subtype.val hij
      have hne1 : P₁ ^ i.1 ≠ ⊥ := pow_ne_zero _ hP₁_bot
      have hne2 : P₂ ^ (k - i.1) ≠ ⊥ := pow_ne_zero _ hP₂_bot
      have hne3 : P₁ ^ j.1 ≠ ⊥ := pow_ne_zero _ hP₁_bot
      have hne4 : P₂ ^ (k - j.1) ≠ ⊥ := pow_ne_zero _ hP₂_bot
      have hnf := congrArg UniqueFactorizationMonoid.normalizedFactors heq
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hne1 hne2,
        UniqueFactorizationMonoid.normalizedFactors_mul hne3 hne4,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (Ideal.prime_of_isPrime hP₁_bot hP₁).irreducible,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (Ideal.prime_of_isPrime hP₂_bot hP₂).irreducible,
        normalize_eq, normalize_eq] at hnf
      have hc := congrArg (Multiset.count P₁) hnf
      simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
        Multiset.count_singleton, if_neg hne, mul_one, mul_zero, add_zero] at hc
      exact Fin.ext hc
    · rintro ⟨J, hJ⟩
      have hJne : J ≠ ⊥ := fun h => by
        rw [h, Ideal.absNorm_bot] at hJ; exact (pow_ne_zero k hp.ne_zero) hJ.symm
      set S := UniqueFactorizationMonoid.normalizedFactors J
      have hall : ∀ Q ∈ S, Q = P₁ ∨ Q = P₂ := by
        intro Q hQ
        have hQpr := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
        have hQdvd : Ideal.absNorm Q ∣ p ^ k :=
          hJ ▸ map_dvd Ideal.absNorm (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ)
        have hQne1 : Ideal.absNorm Q ≠ 1 :=
          Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hQpr).ne_top
        obtain ⟨q, hq, hqQ⟩ := Nat.exists_prime_and_dvd hQne1
        have hqp : q = p :=
          (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hqQ.trans hQdvd))
        subst hqp
        exact hprime_cases Q (Ideal.isPrime_of_prime hQpr) hQpr.ne_zero hqQ
      let S₁ := S.filter (fun Q => Q = P₁)
      let S₂ := S.filter (fun Q => Q ≠ P₁)
      have hS_split : S = S₁ + S₂ := (Multiset.filter_add_not _ S).symm
      have hS₁_eq : S₁ = Multiset.replicate S₁.card P₁ :=
        Multiset.eq_replicate_card.mpr fun Q hQ => (Multiset.mem_filter.mp hQ).2
      have hS₂_eq : S₂ = Multiset.replicate S₂.card P₂ :=
        Multiset.eq_replicate_card.mpr fun Q hQ =>
          (hall Q (Multiset.mem_filter.mp hQ).1).resolve_left (Multiset.mem_filter.mp hQ).2
      have hJ_eq : J = P₁ ^ S₁.card * P₂ ^ S₂.card := by
        have h1 : S.prod = J := Ideal.prod_normalizedFactors_eq_self hJne
        have h2 : S₁.prod = (Multiset.replicate S₁.card P₁).prod := congrArg Multiset.prod hS₁_eq
        have h3 : S₂.prod = (Multiset.replicate S₂.card P₂).prod := congrArg Multiset.prod hS₂_eq
        rw [← h1, hS_split, Multiset.prod_add, h2, h3,
          Multiset.prod_replicate, Multiset.prod_replicate]
      have hcard_sum : S₁.card + S₂.card = k := by
        have hnorm_eq : p ^ (S₁.card + S₂.card) = p ^ k := by
          calc p ^ (S₁.card + S₂.card)
              = p ^ S₁.card * p ^ S₂.card := pow_add p S₁.card S₂.card
            _ = Ideal.absNorm P₁ ^ S₁.card * Ideal.absNorm P₂ ^ S₂.card := by rw [hnorm₁, hnorm₂]
            _ = Ideal.absNorm (P₁ ^ S₁.card * P₂ ^ S₂.card) := by rw [map_mul, map_pow, map_pow]
            _ = Ideal.absNorm J := by rw [← hJ_eq]
            _ = p ^ k := hJ
        exact Nat.pow_right_injective hp.two_le hnorm_eq
      refine ⟨⟨S₁.card, by omega⟩, Subtype.ext ?_⟩
      change P₁ ^ S₁.card * P₂ ^ (k - S₁.card) = J
      have hsub : k - S₁.card = S₂.card := by omega
      rw [hsub, hJ_eq]
  rw [tsum_fintype, ← Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij)
    (fun i => χ (φ i).1) (fun J => χ J.1) (fun _ => rfl)]
  rw [Fin.sum_univ_eq_sum_range (fun i => χ (P₁ ^ i * P₂ ^ (k - i))) (k + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmul, hχ_pow, hχ_pow]

private lemma idealNormSum_hecke_recurrence {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (σ_F : F ≃ₐ[ℚ] F) (hσ_sq : σ_F * σ_F = 1)
    (hσ_fix_rat : ∀ y : F, σ_F y = y → ∃ q : ℚ, algebraMap ℚ F q = y)
    (χ : Ideal (𝓞 F) → ℂ) (htop : χ ⊤ = 1) (hbot : χ ⊥ = 0)
    (hmul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ (NumberField.discr F).natAbs))
    (ε : ℂ)
    (hcentral : χ (Ideal.span {(p : 𝓞 F)}) =
      (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) * ε) :
    ∀ n : ℕ,
      idealNormSum χ (p * n) + (if p ∣ n then ε * idealNormSum χ (n / p) else 0) =
        idealNormSum χ p * idealNormSum χ n := by
  have hpow_rec : ∀ k : ℕ,
      idealNormSum χ (p ^ (k + 1)) + (if k = 0 then 0 else ε * idealNormSum χ (p ^ (k - 1))) =
        idealNormSum χ p * idealNormSum χ (p ^ k) := by
    rcases quadratic_prime_splitting hdeg σ_F hσ_sq hσ_fix_rat hp hndvd with
      ⟨hinert, hnorm⟩ | ⟨P₁, P₂, hP₁, hP₂, hP₁_bot, hP₂_bot, hne, hprod, hnorm₁, hnorm₂, _⟩
    · have hpow := idealNormSum_inert_pow χ htop hmul hp hinert hnorm
      have hap : idealNormSum χ p = 0 := by simpa using hpow 1
      have hχp : χ (Ideal.span {(p : 𝓞 F)}) = -ε := by
        rw [hcentral, if_pos hinert]; ring
      intro k
      rw [hap, zero_mul]
      cases k with
      | zero =>
        simp only [zero_add, pow_one, ↓reduceIte, add_zero]
        exact hap
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hpow (j + 2), hpow j, hχp]
        by_cases hj : j % 2 = 0
        · have hj2 : (j + 2) % 2 = 0 := by omega
          have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
          rw [if_pos hj2, if_pos hj, hdiv, pow_succ]
          ring
        · have hj2 : (j + 2) % 2 ≠ 0 := by omega
          rw [if_neg hj2, if_neg hj, mul_zero, add_zero]
    · have hnot_prime : ¬ (Ideal.span {(p : 𝓞 F)}).IsPrime := by
        intro hpr
        have hP₁_max : P₁.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₁_bot hP₁
        have hP₂_max : P₂.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP₂_bot hP₂
        have h12 : ¬ (P₁ ≤ P₂) := fun h => hne (hP₁_max.eq_of_le hP₂.ne_top h)
        have h21 : ¬ (P₂ ≤ P₁) := fun h => hne.symm (hP₂_max.eq_of_le hP₁.ne_top h)
        obtain ⟨x, hx1, hx2⟩ := SetLike.not_le_iff_exists.mp h12
        obtain ⟨y, hy2, hy1⟩ := SetLike.not_le_iff_exists.mp h21
        have hxy : x * y ∈ Ideal.span {(p : 𝓞 F)} := by
          rw [hprod]; exact Ideal.mul_mem_mul hx1 hy2
        rcases hpr.mem_or_mem hxy with hx | hy
        · exact hx2 ((hprod ▸ Ideal.mul_le_right : Ideal.span {(p : 𝓞 F)} ≤ P₂) hx)
        · exact hy1 ((hprod ▸ Ideal.mul_le_left : Ideal.span {(p : 𝓞 F)} ≤ P₁) hy)
      have hpow := idealNormSum_split_pow χ htop hmul hp hP₁ hP₂ hP₁_bot hP₂_bot hne hprod hnorm₁ hnorm₂
      have hχp : χ P₁ * χ P₂ = ε := by
        rw [← hmul, ← hprod, hcentral, if_neg hnot_prime, one_mul]
      have hap : idealNormSum χ p = χ P₁ + χ P₂ := by
        have h1 := hpow 1
        simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one] at h1
        rw [h1, add_comm]
      intro k
      cases k with
      | zero =>
        simp only [zero_add, pow_one, ↓reduceIte, add_zero, pow_zero, idealNormSum_one χ htop, mul_one]
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hpow (j + 2), hpow (j + 1), hpow j, hap]
        set α : ℂ := χ P₁
        set β : ℂ := χ P₂
        have hαβ : α * β = ε := hχp
        rw [← hαβ, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        have hsum1 : ∑ i ∈ Finset.range (j + 2), α * (α ^ i * β ^ (j + 1 - i)) =
            ∑ i ∈ Finset.range (j + 2), α ^ (i + 1) * β ^ (j + 2 - (i + 1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsub : j + 2 - (i + 1) = j + 1 - i := by omega
          rw [hsub, pow_succ']; ring
        have hsum2 : ∑ i ∈ Finset.range (j + 2), β * (α ^ i * β ^ (j + 1 - i)) =
            β ^ (j + 2) + ∑ i ∈ Finset.range (j + 1), α * β * (α ^ i * β ^ (j - i)) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, Nat.sub_zero, one_mul, ← pow_succ']
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hsub : j + 1 - (i + 1) = j - i := by omega
          rw [hsub, pow_succ']; ring
        have hsum0 : ∑ i ∈ Finset.range (j + 3), α ^ i * β ^ (j + 2 - i) =
            β ^ (j + 2) + ∑ i ∈ Finset.range (j + 2), α ^ (i + 1) * β ^ (j + 2 - (i + 1)) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, Nat.sub_zero, one_mul]
          ring
        rw [hsum0, hsum1, hsum2]
        ring
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [idealNormSum_zero χ hbot]
  · let k : ℕ := n.factorization p
    let m : ℕ := n / p ^ k
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (pow_pos hp.pos k)
    have hndvd_m : ¬ (p ∣ m) := Nat.not_dvd_ordCompl hp hn.ne'
    have hcop : ∀ j : ℕ, (p ^ j).Coprime m := fun j =>
      (hp.coprime_iff_not_dvd.mpr hndvd_m).pow_left j
    have hpn_eq : p * n = p ^ (k + 1) * m := by rw [hn_eq, pow_succ']; ring
    rw [hpn_eq, idealNormSum_mul_coprime χ hmul (pow_pos hp.pos (k + 1)) hm_pos (hcop (k + 1))]
    conv_rhs => rw [hn_eq, idealNormSum_mul_coprime χ hmul (pow_pos hp.pos k) hm_pos (hcop k)]
    by_cases hk0 : k = 0
    · have hndvd_n : ¬ (p ∣ n) := by
        rw [hn_eq, hk0, pow_zero, one_mul]; exact hndvd_m
      rw [if_neg hndvd_n, add_zero]
      have hrec0 := hpow_rec 0
      simp only [zero_add, ↓reduceIte, add_zero] at hrec0
      rw [hk0, hrec0, mul_assoc]
    · have hdvd_n : p ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p hk0) m
      have hdiv_eq : n / p = p ^ (k - 1) * m := by
        have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        have hne_mul : n = p * (p ^ (k - 1) * m) := by
          rw [hn_eq, ← mul_assoc, ← pow_succ', hk_sub]
        rw [hne_mul, Nat.mul_div_right _ hp.pos]
      rw [if_pos hdvd_n, hdiv_eq,
        idealNormSum_mul_coprime χ hmul (pow_pos hp.pos (k - 1)) hm_pos (hcop (k - 1))]
      have hreck := hpow_rec k
      rw [if_neg hk0] at hreck
      linear_combination hreck * idealNormSum χ m

end QuadraticIdealArithmetic

section HeckeQExpansion

private lemma sum_roots_of_unity {p m : ℕ} (hp : p.Prime) :
    ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j =
      if p ∣ m then (1 : ℂ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) with hζ_def
  by_cases hdvd : p ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((p * k : ℕ) : ℂ)) / (p : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζ1, hp0]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (m : ℂ) = (r : ℂ) * (p : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * (p : ℂ)) hr
        have hlhs : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by field_simp [hp0]
        have hrhs : (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((r : ℂ) * (p : ℂ)) := by ring
        rw [hlhs, hrhs] at hmul
        exact mul_left_cancel₀ h2piI hmul
      have hm_int : (m : ℤ) = r * (p : ℤ) := by exact_mod_cast hm_eq
      exact hdvd (Int.ofNat_dvd.mp ⟨r, by linarith⟩)
    have hζp : ζ ^ p = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(m : ℤ), by push_cast; rfl⟩
    rw [if_neg hdvd, geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero]

private lemma hecke_wt1_of_coeff_rec {K p : ℕ} [NeZero K] (hp : p.Prime)
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (ε lam : ℂ)
    (hrec : ∀ n : ℕ,
      (UpperHalfPlane.qExpansion 1 f).coeff (p * n) +
        (if p ∣ n then ε * (UpperHalfPlane.qExpansion 1 f).coeff (n / p) else 0) =
        lam * (UpperHalfPlane.qExpansion 1 f).coeff n)
    (τ : ℍ) :
    ε * f (UpperHalfPlane.ofComplex ((p : ℂ) * (τ : ℂ))) +
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        f (UpperHalfPlane.ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
      lam * f τ := by
  let c : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos
  have hΓ : Γ.strictWidthInfty ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hwidth : Γ.strictWidthInfty = 1 := strictWidthInfty_Gamma1 K
  have hsum_all : ∀ z : ℍ,
      HasSum (fun m : ℕ => c m * (Function.Periodic.qParam (1 : ℝ) z) ^ m) (f z) := by
    intro z
    have hs := ModularForm.hasSum_qExpansion f hh hΓ z
    rw [hwidth] at hs
    exact hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inj : Function.Injective (fun n : ℕ => p * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab
  set q : ℂ := Function.Periodic.qParam (1 : ℝ) τ with hq_def
  have hpart1 :
      HasSum
        (fun n : ℕ => (if p ∣ n then ε * c (n / p) else 0) * q ^ n)
        (ε * f (UpperHalfPlane.ofComplex ((p : ℂ) * (τ : ℂ)))) := by
    have him1 : 0 < ((p : ℂ) * (τ : ℂ)).im := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hp_pos τ.im_pos
    have hq1 : Function.Periodic.qParam (1 : ℝ) (UpperHalfPlane.ofComplex ((p : ℂ) * (τ : ℂ))) = q ^ p := by
      rw [hq_def, Function.Periodic.qParam, Function.Periodic.qParam,
        UpperHalfPlane.ofComplex_apply_of_im_pos him1, ← Complex.exp_nat_mul]
      congr 1; simp only [Complex.ofReal_one, div_one]; ring
    have h1_base : HasSum (fun m : ℕ => ε * c m * q ^ (p * m))
        (ε * f (UpperHalfPlane.ofComplex ((p : ℂ) * (τ : ℂ)))) := by
      have hs := (hsum_all (UpperHalfPlane.ofComplex ((p : ℂ) * (τ : ℂ)))).mul_left ε
      refine hs.congr_fun fun m => ?_
      rw [hq1, ← pow_mul]; ring
    have hcomp :
        ((fun n : ℕ => (if p ∣ n then ε * c (n / p) else 0) * q ^ n) ∘
          (fun m : ℕ => p * m)) =
          fun m : ℕ => ε * c m * q ^ (p * m) := by
      funext m; simp [Nat.mul_div_right m hp.pos]
    rw [← hcomp] at h1_base
    refine (hp_inj.hasSum_iff ?_).mp h1_base
    intro n hn
    have hndvd : ¬ p ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
    simp [hndvd]
  have hpart2 :
      HasSum
        (fun n : ℕ => c (p * n) * q ^ n)
        (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
          f (UpperHalfPlane.ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
    have hsum_j : ∀ j ∈ Finset.range p,
        HasSum
          (fun m : ℕ =>
            c m * (Function.Periodic.qParam (1 : ℝ)
              (UpperHalfPlane.ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m)
          (f (UpperHalfPlane.ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) :=
      fun j _ => hsum_all _
    have hsum_all_j := (hasSum_sum hsum_j).mul_left ((p : ℂ)⁻¹)
    have hterm_eq : ∀ m : ℕ,
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            c m * (Function.Periodic.qParam (1 : ℝ)
              (UpperHalfPlane.ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
          c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
            (if p ∣ m then (1 : ℂ) else 0) := by
      intro m
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hfactor : ∀ j ∈ Finset.range p,
          c m * (Function.Periodic.qParam (1 : ℝ)
              (UpperHalfPlane.ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
            (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j := by
        intro j _
        have him_j : 0 < (((τ : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
          rw [div_eq_mul_inv, Complex.mul_im]
          have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
          have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
          rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
          exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
        rw [Function.Periodic.qParam, UpperHalfPlane.ofComplex_apply_of_im_pos him_j,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc (c m), ← Complex.exp_add]
        congr 2; simp only [Complex.ofReal_one, div_one]; field_simp [hp0]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      calc ((p : ℂ)⁻¹) *
            ((c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j)
          = (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j) := by ring
        _ = c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
              (if p ∣ m then (1 : ℂ) else 0) := by rw [sum_roots_of_unity hp]
    have hsum_simp := hsum_all_j.congr_fun fun m => (hterm_eq m).symm
    have hsupp : ∀ m ∉ Set.range (fun n : ℕ => p * n),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
          (if p ∣ m then (1 : ℂ) else 0) = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := by rintro ⟨n, rfl⟩; exact hm ⟨n, rfl⟩
      simp [hndvd]
    have hcomp2 := (hp_inj.hasSum_iff hsupp).mpr hsum_simp
    refine hcomp2.congr_fun fun n => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, mul_one]
    congr 1
    rw [hq_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [Complex.ofReal_one, div_one]; push_cast; field_simp [hp0]
  have hlhs : HasSum (fun n : ℕ => lam * (c n * q ^ n))
      (ε * f (UpperHalfPlane.ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
          f (UpperHalfPlane.ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
    refine (hpart1.add hpart2).congr_fun fun n => ?_
    have hr := hrec n
    change c (p * n) + (if p ∣ n then ε * c (n / p) else 0) = lam * c n at hr
    linear_combination -(q ^ n * hr)
  have hrhs : HasSum (fun n : ℕ => lam * (c n * q ^ n)) (lam * f τ) :=
    (hsum_all τ).mul_left lam
  exact hlhs.unique hrhs

end HeckeQExpansion

section Hypotheses

/-- Global Class Field Theory (Artin reciprocity) for 1-dimensional characters of finite abelian
extensions of quadratic subfields `F = L^A`: produces a Galois-invariant nonzero conductor ideal
`f` of `O_F` and a finite-order ray class character `chi : Ideal (O_F) -> C` matching `psi(Frob_p)`
at unramified split primes and having central character `chi_F * chi_{-3}`. -/
def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (A : Subgroup (L ≃ₐ[ℚ] L)) (τ : L ≃ₐ[ℚ] L) (ψ : A →* ℂˣ)
    (F : Subfield ℂ) [NumberField F] (hFL : F ≤ L) (σ_F : F ≃ₐ[ℚ] F),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    A.index = 2 → τ ∉ A → Module.finrank ℚ F = 2 →
    (∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x) →
    σ_F ≠ 1 → (∀ x : F, (σ_F x : ℂ) = (τ ⟨(x : ℂ), hFL x.2⟩ : ℂ)) →
    (∃ a b : A, b.1 = τ⁻¹ * a.1 * τ ∧ ψ a ≠ ψ b) →
    (let s : ℂ := Complex.I * (sqrt 3 : ℂ)
      ∃ hs3 : s ∈ L,
        (∀ a b : A, b.1 = τ⁻¹ * a.1 * τ → (a.1 ⟨s, hs3⟩ : ℂ) = (ψ a : ℂ) * (ψ b : ℂ) * s) ∧
        (∀ g, g ∉ A → ∀ b : A, b.1 = g * g → (g ⟨s, hs3⟩ : ℂ) = -(ψ b : ℂ) * s)) →
    (∀ hcA : c ∈ A, (ψ ⟨c, hcA⟩ : ℂ) = 1) →
    let σ_O := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    ∃ (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
      let M := 3 * (discr F).natAbs * Ideal.absNorm 𝔣
      𝔣 ≠ ⊥ ∧ 𝔣.map σ_O = 𝔣 ∧ χ ⊤ = 1 ∧ χ ⊥ = 0 ∧
      (∀ J₁ J₂, χ (J₁ * J₂) = χ J₁ * χ J₂) ∧
      (∀ J, ¬ IsCoprime J 𝔣 → χ J = 0) ∧
      (∀ J, IsCoprime J 𝔣 → ∃ m : ℕ, 0 < m ∧ (χ J) ^ m = 1) ∧
      (∃ J, χ (J.map σ_O) ≠ χ J) ∧
      ((c ∉ A → ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1) ∧
       (c ∈ A → ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 →
         χ (Ideal.span {α}) = if 0 < ((σ_O α : F) : ℂ).re then 1 else -1)) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ M) →
        χ (Ideal.span {(p : 𝓞 F)}) =
          (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) *
            (if p % 3 = 1 then 1 else -1)) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ M) →
        ∀ (P : Ideal (𝓞 L)), P.IsMaximal → ((p : ℤ) : 𝓞 L) ∈ P →
          (∀ g : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g (x : L) ∧ y - x ∈ P) → g = 1) →
          ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
          ∀ hσA : σ ∈ A,
            χ (P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL))) = (ψ ⟨σ, hσA⟩ : ℂ))

/-- Hecke (1926) modularity of definite theta series for imaginary quadratic fields:
every non-self-conjugate finite-order ray class character `chi` of an imaginary quadratic field `F`
with central character `chi_F * chi_{-3}` yields a weight-1 cusp form on `Gamma1 K` with
nebentypus `chi_{-3}` on `Gamma0 K` and q-expansion `sum_{J} chi(J) q^{absNorm J}`. -/
def H2 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (σ_F : F ≃ₐ[ℚ] F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) →
    σ_F ≠ 1 →
    let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    𝔣 ≠ ⊥ →
    𝔣.map σ_O = 𝔣 →
    χ ⊤ = 1 →
    χ ⊥ = 0 →
    (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
    (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
    (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ m : ℕ, 0 < m ∧ (χ J) ^ m = 1) →
    (∃ J : Ideal (𝓞 F), χ (J.map σ_O) ≠ χ J) →
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1) →
    (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * (discr F).natAbs * Ideal.absNorm 𝔣) →
      χ (Ideal.span {(p : 𝓞 F)}) =
        (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) *
          (if p % 3 = 1 then (1 : ℂ) else -1)) →
    ∃ (K : ℕ), 0 < K ∧ (3 * (discr F).natAbs * Ideal.absNorm 𝔣) ∣ K ∧
      ∃ f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
          ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ) ∧
        (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₁).coeff n =
          ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1)

/-- Hecke (1926) modularity of indefinite theta series for real quadratic fields:
every mixed-signature `(+,-)` finite-order ray class character `chi` of a real quadratic field `F`
with central character `chi_F * chi_{-3}` yields a weight-1 cusp form on `Gamma1 K` with
nebentypus `chi_{-3}` on `Gamma0 K` and q-expansion `sum_{J} chi(J) q^{absNorm J}`. -/
def H3 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (σ_F : F ≃ₐ[ℚ] F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) →
    σ_F ≠ 1 →
    let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    𝔣 ≠ ⊥ →
    𝔣.map σ_O = 𝔣 →
    χ ⊤ = 1 →
    χ ⊥ = 0 →
    (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
    (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
    (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ m : ℕ, 0 < m ∧ (χ J) ^ m = 1) →
    (∃ J : Ideal (𝓞 F), χ (J.map σ_O) ≠ χ J) →
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 →
      χ (Ideal.span {α}) = if 0 < ((σ_O α : F) : ℂ).re then (1 : ℂ) else -1) →
    (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * (discr F).natAbs * Ideal.absNorm 𝔣) →
      χ (Ideal.span {(p : 𝓞 F)}) =
        (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) *
          (if p % 3 = 1 then (1 : ℂ) else -1)) →
    ∃ (K : ℕ), 0 < K ∧ (3 * (discr F).natAbs * Ideal.absNorm 𝔣) ∣ K ∧
      ∃ f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
          ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ) ∧
        (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₁).coeff n =
          ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1)

end Hypotheses

private lemma isIntegral_of_root_or_zero {z : ℂ}
    (h : z = 0 ∨ ∃ m : ℕ, 0 < m ∧ z ^ m = 1) : IsIntegral ℤ z := by
  rcases h with rfl | ⟨m, hm, hzm⟩
  · exact isIntegral_zero
  · refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', ?_⟩
    simp [hzm]

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro hartin himag hreal L _ _ c ρ hc_conj hdet hirred hA_ex
  obtain ⟨A, hA_idx, hA_ab⟩ := hA_ex
  obtain ⟨τ, hτ, ψ, htrA, hdetA, htrOff, hdetOff, hψ_ne, hψ_c⟩ :=
    dihedral_character_induction L c ρ hc_conj hdet hirred A hA_idx hA_ab
  obtain ⟨F, hnfF, hFL, hrankF, hF_eq, σ_F, hσ_ne, hσ_sq, hσ_fix_rat, hσ_act⟩ :=
    exists_fixed_quadratic_subfield L A hA_idx τ hτ
  haveI : NumberField F := hnfF
  let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
  have hψ_det : let s : ℂ := Complex.I * (sqrt 3 : ℂ)
      ∃ hs3 : s ∈ L,
        (∀ a b : A, b.1 = τ⁻¹ * a.1 * τ → (a.1 ⟨s, hs3⟩ : ℂ) = (ψ a : ℂ) * (ψ b : ℂ) * s) ∧
        (∀ g, g ∉ A → ∀ b : A, b.1 = g * g → (g ⟨s, hs3⟩ : ℂ) = -(ψ b : ℂ) * s) := by
    obtain ⟨hs3, hs3_act⟩ := hdet
    refine ⟨hs3, fun a b hb => ?_, fun g hg b hb => ?_⟩
    · rw [hs3_act a.1, hdetA a b hb]
    · rw [hs3_act g, hdetOff g hg b hb]
  obtain ⟨𝔣, χ, h𝔣_bot, h𝔣_inv, hχ_top, hχ_bot, hχ_mul, hχ_supp, hχ_root,
      hχ_ne, ⟨hray_im, hray_re⟩, hcentral, hfrob⟩ :=
    hartin L c A τ ψ F hFL σ_F hc_conj hA_idx hτ hrankF hF_eq hσ_ne hσ_act hψ_ne hψ_det hψ_c
  have hc_iff_real : c ∈ A ↔ ∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ) := by
    constructor
    · intro hcA x
      have hxA := (hF_eq ⟨(x : ℂ), hFL x.2⟩).mp x.2 c hcA
      have h1 := congrArg (Subtype.val : L → ℂ) hxA
      rwa [hc_conj] at h1
    · intro hrealF
      have hfix : c ∈ IntermediateField.fixingSubgroup (IntermediateField.fixedField A) := by
        intro ⟨x, hx⟩
        have hxF : (x : ℂ) ∈ F := (hF_eq x).mpr ((IntermediateField.mem_fixedField_iff A x).mp hx)
        apply Subtype.ext
        change (c x : ℂ) = (x : ℂ)
        rw [hc_conj]
        exact hrealF ⟨(x : ℂ), hxF⟩
      rwa [IntermediateField.fixingSubgroup_fixedField A] at hfix
  have hmod_ex : ∃ (K : ℕ), 0 < K ∧ (3 * (discr F).natAbs * Ideal.absNorm 𝔣) ∣ K ∧
      ∃ f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 K, ∀ τ' : ℍ,
          ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ' =
            (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ') ∧
        (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₁).coeff n = idealNormSum χ n) := by
    by_cases hcA : c ∈ A
    · exact hreal F σ_F 𝔣 χ hrankF (hc_iff_real.mp hcA) hσ_ne h𝔣_bot h𝔣_inv
        hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_ne (hray_re hcA) hcentral
    · have himagF : ∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ) := by
        by_contra h
        push Not at h
        exact hcA (hc_iff_real.mpr h)
      exact himag F σ_F 𝔣 χ hrankF himagF hσ_ne h𝔣_bot h𝔣_inv
        hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_ne (hray_im hcA) hcentral
  obtain ⟨K, hK_pos, hK0_dvd, f₁, hf₁_neb, hf₁_q⟩ := hmod_ex
  haveI : NeZero K := ⟨hK_pos.ne'⟩
  have h3K : 3 ∣ K := dvd_trans ⟨(discr F).natAbs * Ideal.absNorm 𝔣, by ring⟩ hK0_dvd
  have hχ_int : ∀ J : Ideal (𝓞 F), IsIntegral ℤ (χ J) := by
    intro J
    by_cases hcop : IsCoprime J 𝔣
    · exact isIntegral_of_root_or_zero (Or.inr (hχ_root J hcop))
    · exact isIntegral_of_root_or_zero (Or.inl (hχ_supp J hcop))
  refine ⟨K, hK_pos, h3K, f₁, idealNormSum χ, hf₁_neb, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hf₁_q n]
    exact idealNormSum_isIntegral χ hχ_int n
  · rw [hf₁_q 1]
    exact idealNormSum_one χ hχ_top
  · intro p hp hpK τ'
    have hpK0 : ¬ (p ∣ 3 * (discr F).natAbs * Ideal.absNorm 𝔣) :=
      fun h => hpK (dvd_trans h hK0_dvd)
    have hp_discr : ¬ (p ∣ (discr F).natAbs) :=
      fun h => hpK0 (dvd_trans h ⟨3 * Ideal.absNorm 𝔣, by ring⟩)
    have hrec := idealNormSum_hecke_recurrence hrankF σ_F hσ_sq hσ_fix_rat χ hχ_top hχ_bot hχ_mul
      hp hp_discr (if p % 3 = 1 then (1 : ℂ) else -1) (hcentral p hp hpK0)
    refine hecke_wt1_of_coeff_rec hp f₁ (if p % 3 = 1 then (1 : ℂ) else -1) (idealNormSum χ p) ?_ τ'
    intro n
    simpa [hf₁_q] using hrec n
  · intro p hp hpK (P : Ideal (𝓞 L)) hP_max hpP hP_unram σ hσ_frob
    change (∀ τ : L ≃ₐ[ℚ] L,
      (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) at hP_unram
    change (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) at hσ_frob
    haveI : P.IsMaximal := hP_max
    haveI : P.IsPrime := hP_max.isPrime
    have hpK0 : ¬ (p ∣ 3 * (discr F).natAbs * Ideal.absNorm 𝔣) :=
      fun h => hpK (dvd_trans h hK0_dvd)
    have hp_discr : ¬ (p ∣ (discr F).natAbs) :=
      fun h => hpK0 (dvd_trans h ⟨3 * Ideal.absNorm 𝔣, by ring⟩)
    let inc : 𝓞 F →+* 𝓞 L :=
      RingOfIntegers.mapRingHom (Subfield.inclusion hFL)
    let 𝔭 : Ideal (𝓞 F) := Ideal.comap inc P
    have h𝔭_prime : 𝔭.IsPrime := Ideal.IsPrime.comap inc
    have hp_mem_𝔭 : (p : 𝓞 F) ∈ 𝔭 := by
      change inc (p : 𝓞 F) ∈ P
      have hinc_p : inc (p : 𝓞 F) = ((p : ℤ) : 𝓞 L) := by
        apply Subtype.ext; simp [inc]
      rw [hinc_p]; exact hpP
    have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hp_mem_𝔭
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp_mem_𝔭
    have h𝔭_dvd_p : 𝔭 ∣ Ideal.span {(p : 𝓞 F)} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem 𝔭).mpr hp_mem_𝔭)
    rcases quadratic_prime_splitting hrankF σ_F hσ_sq hσ_fix_rat hp hp_discr with
      ⟨hinert, hnorm⟩ | ⟨P₁, P₂, hP₁, hP₂, hP₁_bot, hP₂_bot, hne, hprod, hnorm₁, hnorm₂, hP₂_eq⟩
    · have h𝔭_eq : 𝔭 = Ideal.span {(p : 𝓞 F)} := by
        have hmax : (Ideal.span {(p : 𝓞 F)}).IsMaximal :=
          Ring.DimensionLEOne.maximalOfPrime
            (fun h => by rw [h, Ideal.absNorm_bot] at hnorm; exact (pow_ne_zero 2 hp.ne_zero) hnorm.symm)
            hinert
        exact (hmax.eq_of_le h𝔭_prime.ne_top (Ideal.dvd_iff_le.mp h𝔭_dvd_p)).symm
      have hσ_not_A : σ ∉ A := by
        intro hσA
        have hfp : ∀ x : 𝓞 F, x - x ^ p ∈ 𝔭 := by
          intro x
          obtain ⟨y, hyL, hsubP⟩ := hσ_frob (inc x)
          have hy_eq : y = inc x :=
            Subtype.ext (hyL.trans ((hF_eq (inc x : L)).mp (x : F).2 σ hσA))
          rw [hy_eq] at hsubP
          change inc (x - x ^ p) ∈ P
          rw [map_sub, map_pow]
          exact hsubP
        have h𝔭_max : 𝔭.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h𝔭_ne_bot h𝔭_prime
        letI := Ideal.Quotient.field 𝔭
        letI : Fintype (𝓞 F ⧸ 𝔭) := Fintype.ofFinite _
        have hcard_eq : Fintype.card (𝓞 F ⧸ 𝔭) = p ^ 2 := by
          rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
            h𝔭_eq, hnorm]
        let poly : Polynomial (𝓞 F ⧸ 𝔭) := Polynomial.X ^ p - Polynomial.X
        have hpoly_ne : poly ≠ 0 := by
          intro h0
          have hc := congrArg (fun f : Polynomial (𝓞 F ⧸ 𝔭) => f.coeff p) h0
          simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, if_neg hp.ne_one.symm, sub_zero, Polynomial.coeff_zero] at hc
          exact one_ne_zero hc
        have hdeg_le : poly.natDegree ≤ p := by
          calc poly.natDegree ≤ max (Polynomial.X ^ p : Polynomial (𝓞 F ⧸ 𝔭)).natDegree
                (Polynomial.X : Polynomial (𝓞 F ⧸ 𝔭)).natDegree := Polynomial.natDegree_sub_le _ _
            _ = max p 1 := by simp [Polynomial.natDegree_X]
            _ ≤ p := max_le le_rfl hp.one_le
        have hall_roots : ∀ u : 𝓞 F ⧸ 𝔭, u ∈ poly.roots.toFinset := by
          intro u
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
          simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
          rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          simpa [neg_sub] using 𝔭.neg_mem (hfp x)
        have hcard_le : Fintype.card (𝓞 F ⧸ 𝔭) ≤ p := by
          calc Fintype.card (𝓞 F ⧸ 𝔭)
              = (Finset.univ : Finset (𝓞 F ⧸ 𝔭)).card := rfl
            _ ≤ poly.roots.toFinset.card := Finset.card_le_card fun u _ => hall_roots u
            _ ≤ poly.roots.card := Multiset.toFinset_card_le _
            _ ≤ poly.natDegree := Polynomial.card_roots' poly
            _ ≤ p := hdeg_le
        rw [hcard_eq] at hcard_le
        have := hp.two_le
        nlinarith
      rw [htrOff σ hσ_not_A]
      simpa using idealNormSum_inert_pow χ hχ_top hχ_mul hp hinert hnorm 1
    · have h𝔭_cases : 𝔭 = P₁ ∨ 𝔭 = P₂ := by
        have h𝔭_pr : Prime 𝔭 := Ideal.prime_of_isPrime h𝔭_ne_bot h𝔭_prime
        rcases h𝔭_pr.dvd_or_dvd (hprod ▸ h𝔭_dvd_p) with hd1 | hd2
        · left
          exact ((Ring.DimensionLEOne.maximalOfPrime hP₁_bot hP₁).eq_of_le
            h𝔭_prime.ne_top (Ideal.dvd_iff_le.mp hd1)).symm
        · right
          exact ((Ring.DimensionLEOne.maximalOfPrime hP₂_bot hP₂).eq_of_le
            h𝔭_prime.ne_top (Ideal.dvd_iff_le.mp hd2)).symm
      have hσO_invol : ∀ z : 𝓞 F, σ_O (σ_O z) = z := by
        intro z
        apply Subtype.ext
        change (σ_F * σ_F) (z : F) = (z : F)
        rw [hσ_sq]; rfl
      have h𝔭_swap : 𝔭.map σ_O ≠ 𝔭 ∧ (𝔭 = P₁ ∧ 𝔭.map σ_O = P₂ ∨ 𝔭 = P₂ ∧ 𝔭.map σ_O = P₁) := by
        rcases h𝔭_cases with h𝔭1 | h𝔭2
        · subst h𝔭1; exact ⟨hP₂_eq ▸ hne.symm, Or.inl ⟨rfl, hP₂_eq.symm⟩⟩
        · have hmap2 : Ideal.map σ_O P₂ = P₁ := by
            change Ideal.map σ_O.toRingHom P₂ = P₁
            rw [hP₂_eq]
            change Ideal.map σ_O.toRingHom (Ideal.map σ_O.toRingHom P₁) = P₁
            rw [Ideal.map_map]
            have hcomp : σ_O.toRingHom.comp σ_O.toRingHom = RingHom.id (𝓞 F) :=
              RingHom.ext fun z => hσO_invol z
            rw [hcomp, Ideal.map_id]
          rw [h𝔭2]
          exact ⟨hmap2.symm ▸ hne, Or.inr ⟨rfl, hmap2⟩⟩
      have hσ_in_A : σ ∈ A := by
        by_contra hσ_not_A
        have hσ_eq_τ : ∀ x : F, (σ ⟨(x : ℂ), hFL x.2⟩ : ℂ) = (σ_F x : ℂ) := by
          intro x
          have ha : τ⁻¹ * σ ∈ A :=
            index_two_mul_mem_of_not_mem A hA_idx (fun h => hτ (inv_inv τ ▸ A.inv_mem h)) hσ_not_A
          have hxA := (hF_eq ⟨(x : ℂ), hFL x.2⟩).mp x.2 (τ⁻¹ * σ) ha
          have hmul : σ = τ * (τ⁻¹ * σ) := (mul_inv_cancel_left τ σ).symm
          rw [hσ_act x, hmul, AlgEquiv.mul_apply, hxA]
        have hnot_le : ¬ (𝔭 ≤ 𝔭.map σ_O) := by
          intro hle
          have hmax : 𝔭.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h𝔭_ne_bot h𝔭_prime
          have hpr' : (𝔭.map σ_O).IsPrime := Ideal.map_isPrime_of_equiv σ_O
          exact h𝔭_swap.1 (hmax.eq_of_le hpr'.ne_top hle).symm
        obtain ⟨x, hx_in, hx_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
        obtain ⟨y, hyL, hsubP⟩ := hσ_frob (inc x)
        have hy_eq : y = inc (σ_O x) := by
          apply Subtype.ext
          apply Subtype.ext
          change ((y : L) : ℂ) = ((inc (σ_O x) : L) : ℂ)
          rw [hyL]
          exact hσ_eq_τ (x : F)
        rw [hy_eq] at hsubP
        have hxp_in : (inc x) ^ p ∈ P := Ideal.pow_mem_of_mem P hx_in p hp.pos
        have hσx_in : σ_O x ∈ 𝔭 := by
          change inc (σ_O x) ∈ P
          have hsum := P.add_mem hsubP hxp_in
          simpa [sub_add_cancel] using hsum
        have hx_in_map : x ∈ 𝔭.map σ_O := by
          rw [← hσO_invol x]
          exact Ideal.mem_map_of_mem σ_O hσx_in
        exact hx_not hx_in_map
      let τ_O : 𝓞 L ≃+* 𝓞 L :=
        RingOfIntegers.mapRingEquiv τ.toRingEquiv
      let P' : Ideal (𝓞 L) := Ideal.comap τ_O P
      have hP'_max : P'.IsMaximal := Ideal.comap_isMaximal_of_surjective τ_O τ_O.surjective
      have hpP' : ((p : ℤ) : 𝓞 L) ∈ P' := by
        change τ_O ((p : ℤ) : 𝓞 L) ∈ P
        rw [map_intCast]; exact hpP
      have hP'_unram : ∀ g : L ≃ₐ[ℚ] L,
          (∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g (x : L) ∧ y - x ∈ P') → g = 1 := by
        intro g hg
        have hconj : τ * g * τ⁻¹ = 1 := by
          apply hP_unram (τ * g * τ⁻¹)
          intro x
          obtain ⟨y, hyL, hsubP'⟩ := hg (τ_O.symm x)
          refine ⟨τ_O y, ?_, ?_⟩
          · change τ (y : L) = (τ * g * τ⁻¹) (x : L)
            rw [hyL]; rfl
          · have hsub : τ_O y - (x : 𝓞 L) = τ_O (y - τ_O.symm x) := by
              rw [map_sub, τ_O.apply_symm_apply]
            change τ_O y - (x : 𝓞 L) ∈ P
            rw [hsub]
            exact hsubP'
        calc g = τ⁻¹ * (τ * g * τ⁻¹) * τ := by simp [mul_assoc]
          _ = τ⁻¹ * 1 * τ := by rw [hconj]
          _ = 1 := by simp
      let σ' : L ≃ₐ[ℚ] L := τ⁻¹ * σ * τ
      have hσ'_in_A : σ' ∈ A := index_two_conj_mem A hA_idx hσ_in_A τ
      have hσ'_frob : ∀ x : 𝓞 L,
          ∃ y : 𝓞 L, (y : L) = σ' (x : L) ∧ y - x ^ p ∈ P' := by
        intro x
        obtain ⟨y, hyL, hsubP⟩ := hσ_frob (τ_O x)
        refine ⟨τ_O.symm y, ?_, ?_⟩
        · change τ⁻¹ (y : L) = (τ⁻¹ * σ * τ) (x : L)
          rw [hyL]; rfl
        · change τ_O (τ_O.symm y - x ^ p) ∈ P
          have h1 : τ_O (τ_O.symm y - x ^ p) = y - (τ_O x) ^ p := by
            rw [map_sub, map_pow, τ_O.apply_symm_apply]
          rw [h1]
          exact hsubP
      have hP'_comap : Ideal.comap inc P' = 𝔭.map σ_O := by
        have hcomm : ∀ x : 𝓞 F, τ_O (inc x) = inc (σ_O x) := by
          intro x
          apply Subtype.ext; apply Subtype.ext
          change (τ ⟨((x : F) : ℂ), hFL (x : F).2⟩ : ℂ) = (σ_F (x : F) : ℂ)
          exact (hσ_act (x : F)).symm
        ext x
        constructor
        · intro hx
          have h1 : σ_O x ∈ 𝔭 := by
            change inc (σ_O x) ∈ P
            rw [← hcomm x]
            exact hx
          rw [← hσO_invol x]
          exact Ideal.mem_map_of_mem σ_O h1
        · intro hx
          change τ_O (inc x) ∈ P
          rw [hcomm x]
          have h1 : σ_O x ∈ Ideal.map σ_O.toRingHom (Ideal.map σ_O.toRingHom 𝔭) :=
            Ideal.mem_map_of_mem σ_O.toRingHom hx
          rw [Ideal.map_map] at h1
          have hcomp : σ_O.toRingHom.comp σ_O.toRingHom = RingHom.id (𝓞 F) :=
            RingHom.ext fun z => hσO_invol z
          rw [hcomp, Ideal.map_id] at h1
          exact h1
      have hχ1 : χ 𝔭 = (ψ ⟨σ, hσ_in_A⟩ : ℂ) :=
        hfrob p hp hpK0 P hP_max hpP hP_unram σ hσ_frob hσ_in_A
      have hχ2 : χ (𝔭.map σ_O) = (ψ ⟨σ', hσ'_in_A⟩ : ℂ) := by
        rw [← hP'_comap]
        exact hfrob p hp hpK0 P' hP'_max hpP' hP'_unram σ' hσ'_frob hσ'_in_A
      have hap_eq : idealNormSum χ p = χ P₁ + χ P₂ := by
        have h1 := idealNormSum_split_pow χ hχ_top hχ_mul hp hP₁ hP₂ hP₁_bot hP₂_bot hne hprod hnorm₁ hnorm₂ 1
        simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one] at h1
        rw [h1, add_comm]
      rw [hap_eq, htrA ⟨σ, hσ_in_A⟩ ⟨σ', hσ'_in_A⟩ rfl]
      rcases h𝔭_swap.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, hχ1, hχ2]
      · rw [← h1, ← h2, hχ1, hχ2, add_comm]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

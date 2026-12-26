import OMAStatements.S_ppt_state_schmidt_number_three_two_ququarts
import Mathlib

/-!
# Proof of `ppt-state-schmidt-number-three-two-ququarts`

We construct an explicit two-ququart PPT density matrix of Schmidt number three,
following the local-extension construction of Gurvir Singh
(*Schmidt number of two-ququart PPT states and indecomposable 2-positive maps*,
arXiv:2612.20617).

Specifically, scaling the paper's unnormalized operator `R_δ` by `9` with parameters
`s = 1/9`, `λ = 500` (so `μ = 9λ = 4500`, `h = (10, 9, 9, 81, 730)`), and
`δ = 1/2000` gives an operator `R` on `ℂ⁴ ⊗ ℂ⁴` with strictly positive real rational
entries:

  `R = ∑_{j=0}^4 h_j |X_j⟩⟨X_j| + 2μ |E_{00}⟩⟨E_{00}| + 2μ |E_{11}⟩⟨E_{11}| + μ |U⟩⟨U|`.

1. **Density matrix**: `R` is a sum of positive multiples of rank-one projectors, so
   `R` is positive semidefinite with strictly positive real trace `T`. Setting
   `ρ = T⁻¹ R` yields a density matrix.
2. **PPT**: Since `R` is real symmetric, `R^Γ` is real symmetric, so for any
   `x : Idx → ℂ`, `⟨x, R^Γ x⟩ = Q(Re x) + Q(Im x)` where `Q` is the real quadratic
   form of `R^Γ`. Bounding the `δ`-perturbation entries by AM-GM and expressing the
   remaining `δ = 0` block-diagonal matrix as an explicit sum of squares shows
   `Q(u) ≥ 0` for all `u : Idx → ℝ`, hence `ρ^Γ ≥ 0`.
3. **Schmidt number at least 3**: If `ρ` were a finite convex combination of
   projectors onto unit vectors of Schmidt rank at most `2`, rescaling yields
   `R = ∑_m |φ_m⟩⟨φ_m|` with `rank (coeffMatrix (φ_m)) ≤ 2`. Testing `⟨v, R v⟩ = 0`
   on eight sparse vectors orthogonal to all eight generators places every
   `coeffMatrix (φ_m)` in the subspace `X_δ(y, a, b, c)`. For any matrix of rank
   at most `2` in this subspace, either its bottom two rows are linearly dependent
   (forcing `y` to be proportional to `(1, z, z², z³, z⁴)` or `(0, 0, 0, 0, 1)`)
   or they span the row space (forcing the top-left `2 × 2` block to be symmetric,
   so `y₁ + 3 y₃ = 0`). In either case the quadratic form
   `q(y) = |y₀ + (81/10) y₂|² + |y₄ + (9/10) y₂|² + (7511/450)|y₂|² + (80/9)|y₃|² - 3|y₁ + 3 y₃|²`
   is nonnegative. Yet the moment equations read directly from the `5 × 5` submatrix
   of `R` on `{(2,0), (2,1), (2,2), (2,3), (3,3)}` yield `∑_m q(y_m) = -6 < 0`, a
   contradiction.
-/

namespace PPTTwoQuquarts

open OMA.S_ppt_state_schmidt_number_three_two_ququarts
open Matrix
open scoped ComplexOrder

/-- The asymmetry parameter `δ = 1/2000`. -/
noncomputable def delta : ℝ := 1 / 2000

/-- The weights `9 * (1+s, 1, 1, 9, 81+s)` with `s = 1/9`. -/
def h : Fin 5 → ℝ := ![10, 9, 9, 81, 730]

/-- The symmetric-subspace weight `μ = 9 * 500 = 4500`. -/
def mu : ℝ := 4500

/-- Real coefficient vector of `X_j` for `j ∈ Fin 5`. -/
noncomputable def Xr (j : Fin 5) : Idx → ℝ
  | (0, 1) => if j = 1 then delta else if j = 3 then 3 * delta else 0
  | (1, 0) => if j = 1 then -delta else if j = 3 then -(3 * delta) else 0
  | (0, 2) => if j = 0 then 1 else 0
  | (0, 3) => if j = 1 then 1 else 0
  | (1, 2) => if j = 1 then 1 else 0
  | (1, 3) => if j = 2 then 1 else 0
  | (2, 0) => if j = 0 then 1 else 0
  | (2, 1) => if j = 1 then 1 else 0
  | (2, 2) => if j = 2 then 1 else 0
  | (2, 3) => if j = 3 then 1 else 0
  | (3, 0) => if j = 1 then 1 else 0
  | (3, 1) => if j = 2 then 1 else 0
  | (3, 2) => if j = 3 then 1 else 0
  | (3, 3) => if j = 4 then 1 else 0
  | _ => 0

def E00r : Idx → ℝ
  | (0, 0) => 1
  | _ => 0

def E11r : Idx → ℝ
  | (1, 1) => 1
  | _ => 0

def Ur : Idx → ℝ
  | (0, 1) => 1
  | (1, 0) => 1
  | _ => 0

def ofRealVec (v : Idx → ℝ) : Idx → ℂ := fun p => (v p : ℂ)

/-- The scaled unnormalized PPT operator `R = 9 * R_δ`. -/
noncomputable def R : Matrix Idx Idx ℂ :=
  (∑ j : Fin 5, ((h j : ℂ) • projector (ofRealVec (Xr j)))) +
  ((2 * mu : ℂ) • projector (ofRealVec E00r)) +
  ((2 * mu : ℂ) • projector (ofRealVec E11r)) +
  ((mu : ℂ) • projector (ofRealVec Ur))

private lemma projector_posSemidef (v : Idx → ℂ) : (projector v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext p q
    simp [projector, Matrix.conjTranspose_apply, mul_comm]
  · intro x
    have hval : star x ⬝ᵥ (projector v).mulVec x =
        star (∑ p : Idx, star (v p) * x p) * (∑ q : Idx, star (v q) * x q) := by
      simp only [dotProduct, Matrix.mulVec, projector, Matrix.of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hval]
    have hmul : star (∑ p : Idx, star (v p) * x p) * (∑ q : Idx, star (v q) * x q) =
        ((‖∑ p : Idx, star (v p) * x p‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
      norm_cast
    rw [hmul]
    exact_mod_cast sq_nonneg ‖∑ p : Idx, star (v p) * x p‖

private lemma smul_real_posSemidef {c : ℝ} {M : Matrix Idx Idx ℂ}
    (hc : 0 ≤ c) (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, ?_⟩
  · ext p q
    have hH := congr_fun (congr_fun hM.1 p) q
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal] at hH ⊢
    rw [hH]
  · intro x
    have hx := hM.2 x
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
    exact mul_nonneg hc' hx

private lemma add_posSemidef {A B : Matrix Idx Idx ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A + B).PosSemidef :=
  hA.add hB

private lemma sum_posSemidef {ι : Type*} (s : Finset ι) (f : ι → Matrix Idx Idx ℂ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h_nonneg (j : Fin 5) : 0 ≤ h j := by
  fin_cases j <;> simp [h]

private lemma R_posSemidef : R.PosSemidef := by
  unfold R
  refine add_posSemidef (add_posSemidef (add_posSemidef ?_ ?_) ?_) ?_
  · exact sum_posSemidef _ _ fun j _ =>
      smul_real_posSemidef (h_nonneg j) (projector_posSemidef _)
  · exact_mod_cast smul_real_posSemidef (by norm_num [mu] : 0 ≤ 2 * mu) (projector_posSemidef _)
  · exact_mod_cast smul_real_posSemidef (by norm_num [mu] : 0 ≤ 2 * mu) (projector_posSemidef _)
  · exact_mod_cast smul_real_posSemidef (by norm_num [mu] : 0 ≤ mu) (projector_posSemidef _)

private lemma trace_projector_real (v : Idx → ℝ) :
    (projector (ofRealVec v)).trace = ((∑ p : Idx, (v p) ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, projector, Matrix.of_apply, ofRealVec,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, sq]
  refine Finset.sum_congr rfl fun p _ => by push_cast; rfl

/-- Exact real trace of `R`. -/
noncomputable def traceR : ℝ :=
  (∑ j : Fin 5, h j * ∑ p : Idx, (Xr j p) ^ 2) +
  2 * mu * (∑ p : Idx, (E00r p) ^ 2) +
  2 * mu * (∑ p : Idx, (E11r p) ^ 2) +
  mu * (∑ p : Idx, (Ur p) ^ 2)

private lemma R_trace_eq : R.trace = (traceR : ℂ) := by
  unfold R traceR
  simp only [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_projector_real]
  push_cast
  rfl

private lemma traceR_pos : 0 < traceR := by
  unfold traceR
  have h1 : 0 ≤ ∑ j : Fin 5, h j * ∑ p : Idx, (Xr j p) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (h_nonneg j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : 0 < 2 * mu * (∑ p : Idx, (E00r p) ^ 2) := by
    have : 0 < ∑ p : Idx, (E00r p) ^ 2 := by
      exact lt_of_lt_of_le (by norm_num [E00r] : (0 : ℝ) < (E00r (0, 0)) ^ 2)
        (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (0, 0)))
    exact mul_pos (by norm_num [mu]) this
  have h3 : 0 ≤ 2 * mu * (∑ p : Idx, (E11r p) ^ 2) :=
    mul_nonneg (by norm_num [mu]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : 0 ≤ mu * (∑ p : Idx, (Ur p) ^ 2) :=
    mul_nonneg (by norm_num [mu]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- The normalized two-ququart density matrix `ρ = traceR⁻¹ • R`. -/
noncomputable def rho : Matrix Idx Idx ℂ := ((traceR⁻¹ : ℝ) : ℂ) • R

private lemma rho_isDensityMatrix : IsDensityMatrix rho := by
  refine ⟨smul_real_posSemidef (inv_nonneg.mpr traceR_pos.le) R_posSemidef, ?_⟩
  unfold rho
  rw [Matrix.trace_smul, smul_eq_mul, R_trace_eq]
  have hne : (traceR : ℂ) ≠ 0 := by exact_mod_cast traceR_pos.ne'
  exact_mod_cast inv_mul_cancel₀ traceR_pos.ne'

/-! ### Part 2: Positivity of the partial transpose -/

/-- Real quadratic form `uᵀ (V_pt) u` for the partial transpose of a real rank-one projector. -/
private def ptQuad (v : Idx → ℝ) (u : Idx → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 4,
    (∑ l : Fin 4, v (i, l) * u (k, l)) * (∑ j : Fin 4, v (k, j) * u (i, j))

private lemma ptQuad_eq_entry_sum (v u : Idx → ℝ) :
    ptQuad v u = ∑ p : Idx, ∑ q : Idx, u p * (v (p.1, q.2) * v (q.1, p.2)) * u q := by
  unfold ptQuad
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma dot_pt_projector_real (v : Idx → ℝ) (x : Idx → ℂ) :
    star x ⬝ᵥ (partialTranspose (projector (ofRealVec v))).mulVec x =
      ((ptQuad v (fun p => (x p).re) + ptQuad v (fun p => (x p).im) : ℝ) : ℂ) := by
  rw [ptQuad_eq_entry_sum, ptQuad_eq_entry_sum]
  simp only [dotProduct, Matrix.mulVec, partialTranspose, projector, Matrix.of_apply, ofRealVec,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hre : (∑ p : Idx, ∑ q : Idx,
      (starRingEnd ℂ (x p)) * (↑(v (p.1, q.2)) * ↑(v (q.1, p.2))) * x q).re =
      ∑ p : Idx, ∑ q : Idx, (x p).re * (v (p.1, q.2) * v (q.1, p.2)) * (x q).re +
      ∑ p : Idx, ∑ q : Idx, (x p).im * (v (p.1, q.2) * v (q.1, p.2)) * (x q).im := by
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [show (↑(v (p.1, q.2)) * ↑(v (q.1, p.2)) : ℂ) = ↑(v (p.1, q.2) * v (q.1, p.2)) by push_cast; rfl]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (∑ p : Idx, ∑ q : Idx,
      (starRingEnd ℂ (x p)) * (↑(v (p.1, q.2)) * ↑(v (q.1, p.2))) * x q).im = 0 := by
    have hswap : ∀ p q : Idx,
        ((starRingEnd ℂ (x p)) * (↑(v (p.1, q.2)) * ↑(v (q.1, p.2))) * x q).im =
        -((starRingEnd ℂ (x q)) * (↑(v (q.1, p.2)) * ↑(v (p.1, q.2))) * x p).im := by
      intro p q
      rw [show (↑(v (p.1, q.2)) * ↑(v (q.1, p.2)) : ℂ) = ↑(v (p.1, q.2) * v (q.1, p.2)) by push_cast; rfl]
      rw [show (↑(v (q.1, p.2)) * ↑(v (p.1, q.2)) : ℂ) = ↑(v (p.1, q.2) * v (q.1, p.2)) by push_cast; ring]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [Complex.im_sum]
    set S : ℝ := ∑ p : Idx, ∑ q : Idx,
      ((starRingEnd ℂ (x p)) * (↑(v (p.1, q.2)) * ↑(v (q.1, p.2))) * x q).im with hS_def
    have hneg : S = -S := by
      calc S = ∑ p : Idx, ∑ q : Idx,
              -((starRingEnd ℂ (x q)) * (↑(v (q.1, p.2)) * ↑(v (p.1, q.2))) * x p).im :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hswap p q
        _ = -∑ p : Idx, ∑ q : Idx,
              ((starRingEnd ℂ (x q)) * (↑(v (q.1, p.2)) * ↑(v (p.1, q.2))) * x p).im := by
            simp only [Finset.sum_neg_distrib]
        _ = -S := by rw [Finset.sum_comm]
    linarith
  apply Complex.ext
  · simp only [Finset.mul_sum, Complex.ofReal_re]
    convert hre using 2 with p
    refine Finset.sum_congr rfl fun q _ => by ring
  · simp only [Finset.mul_sum, Complex.ofReal_im]
    convert him using 2 with p
    refine Finset.sum_congr rfl fun q _ => by ring

/-- The real quadratic form of `R^Γ`. -/
private noncomputable def quadR (u : Idx → ℝ) : ℝ :=
  (∑ j : Fin 5, h j * ptQuad (Xr j) u) +
  2 * mu * ptQuad E00r u +
  2 * mu * ptQuad E11r u +
  mu * ptQuad Ur u

private lemma ptQuad_X0 (u : Idx → ℝ) :
    ptQuad (Xr 0) u =
      2 * u (0, 0) * u (2, 2) + u (0, 2) ^ 2 + u (2, 0) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, Xr, ↓reduceIte,
    Fin.zero_ne_one, (by decide : (0 : Fin 5) ≠ 3), (by decide : (0 : Fin 5) ≠ 2),
    (by decide : (0 : Fin 5) ≠ 4), zero_mul, add_zero, zero_add]
  ring

private lemma ptQuad_X1 (u : Idx → ℝ) :
    ptQuad (Xr 1) u =
      -2 * delta ^ 2 * u (0, 0) * u (1, 1) - 2 * delta * u (0, 0) * u (1, 3) +
      2 * delta * u (0, 0) * u (3, 1) + 2 * u (0, 0) * u (3, 3) +
      delta ^ 2 * u (0, 1) ^ 2 + 2 * delta * u (0, 1) * u (0, 3) +
      2 * delta * u (0, 1) * u (2, 1) + 2 * u (0, 1) * u (2, 3) +
      2 * delta * u (0, 2) * u (1, 1) + 2 * u (0, 2) * u (1, 3) +
      u (0, 3) ^ 2 + delta ^ 2 * u (1, 0) ^ 2 -
      2 * delta * u (1, 0) * u (1, 2) - 2 * delta * u (1, 0) * u (3, 0) +
      2 * u (1, 0) * u (3, 2) - 2 * delta * u (1, 1) * u (2, 0) +
      2 * u (1, 1) * u (2, 2) + u (1, 2) ^ 2 +
      2 * u (2, 0) * u (3, 1) + u (2, 1) ^ 2 + u (3, 0) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, Xr, ↓reduceIte,
    (by decide : (1 : Fin 5) ≠ 0), (by decide : (1 : Fin 5) ≠ 2),
    (by decide : (1 : Fin 5) ≠ 3), (by decide : (1 : Fin 5) ≠ 4),
    zero_mul, add_zero, zero_add]
  ring

private lemma ptQuad_X2 (u : Idx → ℝ) :
    ptQuad (Xr 2) u =
      2 * u (1, 1) * u (3, 3) + 2 * u (1, 2) * u (2, 3) + u (1, 3) ^ 2 +
      2 * u (2, 1) * u (3, 2) + u (2, 2) ^ 2 + u (3, 1) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, Xr, ↓reduceIte,
    (by decide : (2 : Fin 5) ≠ 0), (by decide : (2 : Fin 5) ≠ 1),
    (by decide : (2 : Fin 5) ≠ 3), (by decide : (2 : Fin 5) ≠ 4),
    zero_mul, add_zero, zero_add]
  ring

private lemma ptQuad_X3 (u : Idx → ℝ) :
    ptQuad (Xr 3) u =
      -18 * delta ^ 2 * u (0, 0) * u (1, 1) + 9 * delta ^ 2 * u (0, 1) ^ 2 +
      6 * delta * u (0, 2) * u (3, 1) + 6 * delta * u (0, 3) * u (2, 1) +
      9 * delta ^ 2 * u (1, 0) ^ 2 - 6 * delta * u (1, 2) * u (3, 0) -
      6 * delta * u (1, 3) * u (2, 0) + 2 * u (2, 2) * u (3, 3) +
      u (2, 3) ^ 2 + u (3, 2) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, Xr, ↓reduceIte,
    (by decide : (3 : Fin 5) ≠ 0), (by decide : (3 : Fin 5) ≠ 1),
    (by decide : (3 : Fin 5) ≠ 2), (by decide : (3 : Fin 5) ≠ 4),
    zero_mul, add_zero, zero_add]
  ring

private lemma ptQuad_X4 (u : Idx → ℝ) :
    ptQuad (Xr 4) u = u (3, 3) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, Xr, ↓reduceIte,
    (by decide : (4 : Fin 5) ≠ 0), (by decide : (4 : Fin 5) ≠ 1),
    (by decide : (4 : Fin 5) ≠ 2), (by decide : (4 : Fin 5) ≠ 3),
    zero_mul, add_zero, zero_add]
  ring

private lemma ptQuad_E00 (u : Idx → ℝ) : ptQuad E00r u = u (0, 0) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, E00r, zero_mul, add_zero]
  ring

private lemma ptQuad_E11 (u : Idx → ℝ) : ptQuad E11r u = u (1, 1) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, E11r, zero_mul, add_zero, zero_add]
  ring

private lemma ptQuad_U (u : Idx → ℝ) :
    ptQuad Ur u = 2 * u (0, 0) * u (1, 1) + u (0, 1) ^ 2 + u (1, 0) ^ 2 := by
  simp only [ptQuad, Fin.sum_univ_four, Ur, zero_mul, add_zero, zero_add]
  ring

/-- Exact algebraic sum-of-squares expansion showing `quadR u ≥ 0` for all `u : Idx → ℝ`. -/
private lemma quadR_nonneg (u : Idx → ℝ) : 0 ≤ quadR u := by
  let u00 := u (0, 0); let u01 := u (0, 1); let u02 := u (0, 2); let u03 := u (0, 3)
  let u10 := u (1, 0); let u11 := u (1, 1); let u12 := u (1, 2); let u13 := u (1, 3)
  let u20 := u (2, 0); let u21 := u (2, 1); let u22 := u (2, 2); let u23 := u (2, 3)
  let u30 := u (3, 0); let u31 := u (3, 1); let u32 := u (3, 2); let u33 := u (3, 3)
  have hQ : quadR u =
      (9000 * u00 ^ 2 + 9000 * u11 ^ 2 + 9 * u22 ^ 2 + 730 * u33 ^ 2 +
        9000 * u00 * u11 + 20 * u00 * u22 + 18 * u00 * u33 +
        18 * u11 * u22 + 18 * u11 * u33 + 162 * u22 * u33) +
      (4500 * u01 ^ 2 + 81 * u23 ^ 2 + 9 * u12 ^ 2 + 18 * u01 * u23 + 18 * u12 * u23) +
      (4500 * u10 ^ 2 + 81 * u32 ^ 2 + 9 * u21 ^ 2 + 18 * u10 * u32 + 18 * u21 * u32) +
      (10 * u02 ^ 2 + 9 * u13 ^ 2 + 18 * u02 * u13) +
      (10 * u20 ^ 2 + 9 * u31 ^ 2 + 18 * u20 * u31) +
      (9 * u03 ^ 2 + 9 * u30 ^ 2) +
      ((369 / 2000000 : ℝ) * (u01 ^ 2 + u10 ^ 2 - 2 * u00 * u11) +
        (9 / 1000 : ℝ) * (-u00 * u13 + u00 * u31 + u01 * u03 + u01 * u21 +
          u02 * u11 - u10 * u12 - u10 * u30 - u11 * u20) +
        (243 / 1000 : ℝ) * (u02 * u31 + u03 * u21 - u12 * u30 - u13 * u20)) := by
    rw [quadR, Fin.sum_univ_five, ptQuad_X0, ptQuad_X1, ptQuad_X2, ptQuad_X3, ptQuad_X4,
      ptQuad_E00, ptQuad_E11, ptQuad_U]
    simp only [h, mu, delta, u00, u01, u02, u03, u10, u11, u12, u13, u20, u21, u22, u23,
      u30, u31, u32, u33,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
    ring
  rw [hQ]
  -- Block 4x4 - (u00^2 + u11^2)
  have hb4 : 0 ≤ (8999 * u00 ^ 2 + 8999 * u11 ^ 2 + 9 * u22 ^ 2 + 730 * u33 ^ 2 +
      9000 * u00 * u11 + 20 * u00 * u22 + 18 * u00 * u33 +
      18 * u11 * u22 + 18 * u11 * u33 + 162 * u22 * u33) := by
    have heq : (8999 * u00 ^ 2 + 8999 * u11 ^ 2 + 9 * u22 ^ 2 + 730 * u33 ^ 2 +
        9000 * u00 * u11 + 20 * u00 * u22 + 18 * u00 * u33 +
        18 * u11 * u22 + 18 * u11 * u33 + 162 * u22 * u33) =
        (3 * u22 + 27 * u33 + 3 * u11 + (10 / 3 : ℝ) * u00) ^ 2 +
        (u33 - 72 * u11 - 81 * u00) ^ 2 +
        1342 * (u00 - u11) ^ 2 +
        (9764 / 9 : ℝ) * u00 ^ 2 +
        2464 * u11 ^ 2 := by ring
    rw [heq]; positivity
  -- Blocks 3x3 - (u01^2 + (1/4) u12^2) and (u10^2 + (1/4) u21^2)
  have hb3a : 0 ≤ 4499 * u01 ^ 2 + 81 * u23 ^ 2 + (35 / 4 : ℝ) * u12 ^ 2 +
      18 * u01 * u23 + 18 * u12 * u23 := by
    have heq : 4499 * u01 ^ 2 + 81 * u23 ^ 2 + (35 / 4 : ℝ) * u12 ^ 2 +
        18 * u01 * u23 + 18 * u12 * u23 =
        (9 * u23 + u01 + u12) ^ 2 + (u01 - u12) ^ 2 +
        4497 * u01 ^ 2 + (27 / 4 : ℝ) * u12 ^ 2 := by ring
    rw [heq]; positivity
  have hb3b : 0 ≤ 4499 * u10 ^ 2 + 81 * u32 ^ 2 + (35 / 4 : ℝ) * u21 ^ 2 +
      18 * u10 * u32 + 18 * u21 * u32 := by
    have heq : 4499 * u10 ^ 2 + 81 * u32 ^ 2 + (35 / 4 : ℝ) * u21 ^ 2 +
        18 * u10 * u32 + 18 * u21 * u32 =
        (9 * u32 + u10 + u21) ^ 2 + (u10 - u21) ^ 2 +
        4497 * u10 ^ 2 + (27 / 4 : ℝ) * u21 ^ 2 := by ring
    rw [heq]; positivity
  -- Blocks 2x2 - (1/4)(u02^2 + u13^2) and (1/4)(u20^2 + u31^2)
  have hb2a : 0 ≤ (39 / 4 : ℝ) * u02 ^ 2 + (35 / 4 : ℝ) * u13 ^ 2 + 18 * u02 * u13 := by
    have heq : (39 / 4 : ℝ) * u02 ^ 2 + (35 / 4 : ℝ) * u13 ^ 2 + 18 * u02 * u13 =
        (35 / 4 : ℝ) * (u13 + (36 / 35 : ℝ) * u02) ^ 2 + (69 / 140 : ℝ) * u02 ^ 2 := by ring
    rw [heq]; positivity
  have hb2b : 0 ≤ (39 / 4 : ℝ) * u20 ^ 2 + (35 / 4 : ℝ) * u31 ^ 2 + 18 * u20 * u31 := by
    have heq : (39 / 4 : ℝ) * u20 ^ 2 + (35 / 4 : ℝ) * u31 ^ 2 + 18 * u20 * u31 =
        (35 / 4 : ℝ) * (u31 + (36 / 35 : ℝ) * u20) ^ 2 + (69 / 140 : ℝ) * u20 ^ 2 := by ring
    rw [heq]; positivity
  -- Perturbation term + diagonal slack `c`
  have hpert : 0 ≤ (u00 ^ 2 + u11 ^ 2 + u01 ^ 2 + u10 ^ 2 +
      (1 / 4 : ℝ) * (u02 ^ 2 + u03 ^ 2 + u12 ^ 2 + u13 ^ 2 +
        u20 ^ 2 + u21 ^ 2 + u30 ^ 2 + u31 ^ 2)) +
      ((369 / 2000000 : ℝ) * (u01 ^ 2 + u10 ^ 2 - 2 * u00 * u11) +
        (9 / 1000 : ℝ) * (-u00 * u13 + u00 * u31 + u01 * u03 + u01 * u21 +
          u02 * u11 - u10 * u12 - u10 * u30 - u11 * u20) +
        (243 / 1000 : ℝ) * (u02 * u31 + u03 * u21 - u12 * u30 - u13 * u20)) := by
    have heq : (u00 ^ 2 + u11 ^ 2 + u01 ^ 2 + u10 ^ 2 +
        (1 / 4 : ℝ) * (u02 ^ 2 + u03 ^ 2 + u12 ^ 2 + u13 ^ 2 +
          u20 ^ 2 + u21 ^ 2 + u30 ^ 2 + u31 ^ 2)) +
        ((369 / 2000000 : ℝ) * (u01 ^ 2 + u10 ^ 2 - 2 * u00 * u11) +
          (9 / 1000 : ℝ) * (-u00 * u13 + u00 * u31 + u01 * u03 + u01 * u21 +
            u02 * u11 - u10 * u12 - u10 * u30 - u11 * u20) +
          (243 / 1000 : ℝ) * (u02 * u31 + u03 * u21 - u12 * u30 - u13 * u20)) =
        (369 / 2000000 : ℝ) * (u00 - u11) ^ 2 +
        (9 / 2000 : ℝ) * ((u00 - u13) ^ 2 + (u00 + u31) ^ 2 + (u01 + u03) ^ 2 +
          (u01 + u21) ^ 2 + (u02 + u11) ^ 2 + (u10 - u12) ^ 2 +
          (u10 - u30) ^ 2 + (u11 - u20) ^ 2) +
        (243 / 2000 : ℝ) * ((u02 + u31) ^ 2 + (u03 + u21) ^ 2 +
          (u12 - u30) ^ 2 + (u13 - u20) ^ 2) +
        (1981631 / 2000000 : ℝ) * (u00 ^ 2 + u11 ^ 2) +
        (1982369 / 2000000 : ℝ) * (u01 ^ 2 + u10 ^ 2) +
        (31 / 250 : ℝ) * (u02 ^ 2 + u03 ^ 2 + u12 ^ 2 + u13 ^ 2 +
          u20 ^ 2 + u21 ^ 2 + u30 ^ 2 + u31 ^ 2) := by ring
    rw [heq]; positivity
  nlinarith [sq_nonneg u03, sq_nonneg u30]

private lemma partialTranspose_add (A B : Matrix Idx Idx ℂ) :
    partialTranspose (A + B) = partialTranspose A + partialTranspose B := by
  ext p q; simp [partialTranspose]

private lemma partialTranspose_smul (c : ℂ) (A : Matrix Idx Idx ℂ) :
    partialTranspose (c • A) = c • partialTranspose A := by
  ext p q; simp [partialTranspose]

private lemma partialTranspose_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix Idx Idx ℂ) :
    partialTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, partialTranspose (f i) := by
  ext p q; simp [partialTranspose, Matrix.sum_apply]

private lemma R_pt_isHermitian : (partialTranspose R).IsHermitian := by
  ext p q
  have hreal_symm : ∀ v : Idx → ℝ,
      (partialTranspose (projector (ofRealVec v)))ᴴ p q =
      partialTranspose (projector (ofRealVec v)) p q := by
    intro v
    simp only [Matrix.conjTranspose_apply, partialTranspose, projector, Matrix.of_apply, ofRealVec,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  unfold R
  rw [partialTranspose_add, partialTranspose_add, partialTranspose_add, partialTranspose_sum]
  simp only [partialTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, map_mul, map_ofNat]
  have hsum : ∑ j : Fin 5, ↑(h j) * (partialTranspose (projector (ofRealVec (Xr j))))ᴴ p q =
      ∑ j : Fin 5, ↑(h j) * partialTranspose (projector (ofRealVec (Xr j))) p q :=
    Finset.sum_congr rfl fun j _ => by rw [hreal_symm]
  rw [hsum, hreal_symm E00r, hreal_symm E11r, hreal_symm Ur]

private lemma R_isPPT : IsPPT R := by
  rw [IsPPT, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨R_pt_isHermitian, fun x => ?_⟩
  have hval : star x ⬝ᵥ (partialTranspose R).mulVec x =
      ((quadR (fun p => (x p).re) + quadR (fun p => (x p).im) : ℝ) : ℂ) := by
    unfold R quadR
    rw [partialTranspose_add, partialTranspose_add, partialTranspose_add, partialTranspose_sum]
    simp only [partialTranspose_smul, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, dot_pt_projector_real,
      Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_add, Finset.sum_add_distrib]
    ring
  rw [hval]
  exact_mod_cast add_nonneg (quadR_nonneg _) (quadR_nonneg _)

private lemma rho_isPPT : IsPPT rho := by
  unfold IsPPT rho
  rw [partialTranspose_smul]
  exact smul_real_posSemidef (inv_nonneg.mpr traceR_pos.le) R_isPPT

/-! ### Part 3: Schmidt number at least 3 -/

/-- The quadratic form `q(y)` from Lemma 1 of arXiv:2612.20617. -/
private noncomputable def qForm (y : Fin 5 → ℂ) : ℝ :=
  ‖y 0 + ((81 / 10 : ℝ) : ℂ) * y 2‖ ^ 2 +
  ‖y 4 + ((9 / 10 : ℝ) : ℂ) * y 2‖ ^ 2 +
  (7511 / 450 : ℝ) * ‖y 2‖ ^ 2 +
  (80 / 9 : ℝ) * ‖y 3‖ ^ 2 -
  3 * ‖y 1 + ((3 : ℝ) : ℂ) * y 3‖ ^ 2

private lemma qForm_nonneg_of_f_zero {y : Fin 5 → ℂ} (hf : y 1 + 3 * y 3 = 0) :
    0 ≤ qForm y := by
  unfold qForm
  have hf' : y 1 + ((3 : ℝ) : ℂ) * y 3 = 0 := by simpa using hf
  rw [hf', norm_zero]
  norm_num
  positivity

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma qForm_geom (y0 z : ℂ) :
    qForm ![y0, y0 * z, y0 * z ^ 2, y0 * z ^ 3, y0 * z ^ 4] =
      ‖y0‖ ^ 2 *
        ((‖z‖ ^ 2 - 1) ^ 2 + (‖z‖ ^ 2 * (‖z‖ ^ 2 - 9)) ^ 2 +
          2 * (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 * (‖z‖ ^ 2 - 9)) *
            ((9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2) - (1 / 18 : ℝ) * ‖z‖ ^ 2) /
              (if ‖z‖ ^ 2 = 0 then 1 else ‖z‖ ^ 2)) := by
  unfold qForm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
  have hfactor : ∀ w : ℂ, ‖y0 * w‖ ^ 2 = ‖y0‖ ^ 2 * ‖w‖ ^ 2 := fun w => by
    rw [norm_mul, mul_pow]
  have h1 : y0 + ((81 / 10 : ℝ) : ℂ) * (y0 * z ^ 2) = y0 * (1 + ((81 / 10 : ℝ) : ℂ) * z ^ 2) := by ring
  have h2 : y0 * z ^ 4 + ((9 / 10 : ℝ) : ℂ) * (y0 * z ^ 2) = y0 * (z ^ 4 + ((9 / 10 : ℝ) : ℂ) * z ^ 2) := by ring
  have h3 : y0 * z + ((3 : ℝ) : ℂ) * (y0 * z ^ 3) = y0 * (z + ((3 : ℝ) : ℂ) * z ^ 3) := by ring
  rw [h1, h2, h3, hfactor, hfactor, hfactor, hfactor, hfactor]
  by_cases hz : ‖z‖ ^ 2 = 0
  · have hzr : z.re = 0 ∧ z.im = 0 := by
      rw [norm_sq_eq] at hz
      exact ⟨by nlinarith [sq_nonneg z.re, sq_nonneg z.im],
             by nlinarith [sq_nonneg z.re, sq_nonneg z.im]⟩
    have hz0 : z = 0 := Complex.ext hzr.1 hzr.2
    subst hz0
    simp
  · rw [if_neg hz]
    set t : ℝ := z.re ^ 2 + z.im ^ 2 with ht_def
    have ht_eq : ‖z‖ ^ 2 = t := norm_sq_eq z
    have ht_ne : t ≠ 0 := by rwa [← ht_eq]
    rw [ht_eq]
    have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := norm_sq_eq
    have hz2_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have hz2_im : (z ^ 2).im = 2 * z.re * z.im := by
      rw [sq, Complex.mul_im]; ring
    have hz3_re : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
      rw [pow_succ, Complex.mul_re, hz2_re, hz2_im]; ring
    have hz3_im : (z ^ 3).im = 3 * z.re ^ 2 * z.im - z.im ^ 3 := by
      rw [pow_succ, Complex.mul_im, hz2_re, hz2_im]; ring
    have hz4_re : (z ^ 4).re = z.re ^ 4 - 6 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 := by
      rw [pow_succ, Complex.mul_re, hz3_re, hz3_im]; ring
    have hz4_im : (z ^ 4).im = 4 * z.re ^ 3 * z.im - 4 * z.re * z.im ^ 3 := by
      rw [pow_succ, Complex.mul_im, hz3_re, hz3_im]; ring
    rw [hnorm, hnorm, hnorm, hnorm, hnorm, hnorm]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      hz2_re, hz2_im, hz3_re, hz3_im, hz4_re, hz4_im]
    field_simp [ht_ne]
    rw [ht_def]
    ring

private lemma qForm_nonneg_geom (y0 z : ℂ) :
    0 ≤ qForm ![y0, y0 * z, y0 * z ^ 2, y0 * z ^ 3, y0 * z ^ 4] := by
  rw [qForm_geom]
  apply mul_nonneg (sq_nonneg _)
  by_cases hz : ‖z‖ ^ 2 = 0
  · rw [hz]; simp
  · rw [if_neg hz]
    set t : ℝ := ‖z‖ ^ 2 with ht_def
    have ht_pos : 0 < t := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    set u : ℝ := t - 1
    set v : ℝ := t * (t - 9)
    set r : ℝ := (9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2) - (1 / 18 : ℝ) * t
    have hr_bound : r ^ 2 ≤ t ^ 2 := by
      have ht_eq : t = z.re ^ 2 + z.im ^ 2 := norm_sq_eq z
      have h1 : |z.re ^ 2 - z.im ^ 2| ≤ t := by
        rw [abs_le, ht_eq]
        constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      have h2 : |r| ≤ (43 / 45 : ℝ) * t := by
        calc |r| ≤ |(9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2)| + |(1 / 18 : ℝ) * t| := by
                have := abs_sub ((9 / 10 : ℝ) * (z.re ^ 2 - z.im ^ 2)) ((1 / 18 : ℝ) * t)
                simpa [r] using this
          _ = (9 / 10 : ℝ) * |z.re ^ 2 - z.im ^ 2| + (1 / 18 : ℝ) * t := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10),
                  abs_of_pos (by norm_num : (0 : ℝ) < 1 / 18), abs_of_pos ht_pos]
          _ ≤ (9 / 10 : ℝ) * t + (1 / 18 : ℝ) * t := by linarith
          _ = (43 / 45 : ℝ) * t := by ring
      have h3 : |r| ≤ t := le_trans h2 (by linarith)
      nlinarith [sq_abs r, abs_nonneg r]
    have hnum : 0 ≤ t * (u ^ 2 + v ^ 2) + 2 * u * v * r := by
      have hprod : 0 ≤ t * (t * (u ^ 2 + v ^ 2) + 2 * u * v * r) := by
        have heq : t * (t * (u ^ 2 + v ^ 2) + 2 * u * v * r) =
            (t * u + r * v) ^ 2 + (t ^ 2 - r ^ 2) * v ^ 2 := by ring
        rw [heq]
        nlinarith [sq_nonneg (t * u + r * v), sq_nonneg v]
      nlinarith
    have hgoal : u ^ 2 + v ^ 2 + 2 * u * v * r / t =
        (t * (u ^ 2 + v ^ 2) + 2 * u * v * r) / t := by
      field_simp [ht_pos.ne']
    rw [hgoal]
    exact div_nonneg hnum ht_pos.le

private lemma qForm_nonneg_of_hankel_dep {y : Fin 5 → ℂ}
    (hdep : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ j : Fin 4, α * y j.castSucc + β * y j.succ = 0) :
    0 ≤ qForm y := by
  obtain ⟨α, β, hne, hrel⟩ := hdep
  have h0 := hrel 0
  have h1 := hrel 1
  have h2 := hrel 2
  have h3 := hrel 3
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.castSucc_one, Fin.succ_one_eq_two] at h0 h1 h2 h3
  by_cases hy0 : y 0 = 0
  · by_cases hβ : β = 0
    · have hα : α ≠ 0 := hne.resolve_right (not_not.mpr hβ)
      have hy1 : y 1 = 0 := by
        have : α * y 1 = 0 := by simpa [hβ] using h1
        exact (mul_eq_zero.mp this).resolve_left hα
      have hy2 : y 2 = 0 := by
        have : α * y 2 = 0 := by simpa [hβ] using h2
        exact (mul_eq_zero.mp this).resolve_left hα
      have hy3 : y 3 = 0 := by
        have : α * y 3 = 0 := by simpa [hβ] using h3
        exact (mul_eq_zero.mp this).resolve_left hα
      unfold qForm
      simp [hy0, hy1, hy2, hy3]
    · have hy1 : y 1 = 0 := by
        have : β * y 1 = 0 := by simpa [hy0] using h0
        exact (mul_eq_zero.mp this).resolve_left hβ
      have hy2 : y 2 = 0 := by
        have : β * y 2 = 0 := by simpa [hy1] using h1
        exact (mul_eq_zero.mp this).resolve_left hβ
      have hy3 : y 3 = 0 := by
        have : β * y 3 = 0 := by simpa [hy2] using h2
        exact (mul_eq_zero.mp this).resolve_left hβ
      unfold qForm
      simp [hy0, hy1, hy2, hy3]
  · have hβ : β ≠ 0 := by
      intro hβ0
      have hα : α ≠ 0 := hne.resolve_right (not_not.mpr hβ0)
      have : α * y 0 = 0 := by simpa [hβ0] using h0
      exact hy0 ((mul_eq_zero.mp this).resolve_left hα)
    set z : ℂ := -α / β with hz_def
    have hstep : ∀ j : Fin 4, y j.succ = z * y j.castSucc := fun j => by
      have hj := hrel j
      have hz' : z * β = -α := by rw [hz_def]; field_simp [hβ]
      have : β * (y j.succ - z * y j.castSucc) = 0 := by
        linear_combination hj - y j.castSucc * hz'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hβ)
    have hy_eq : y = ![y 0, y 0 * z, y 0 * z ^ 2, y 0 * z ^ 3, y 0 * z ^ 4] := by
      have s0 : y 1 = z * y 0 := by simpa using hstep 0
      have s1 : y 2 = z * y 1 := by simpa using hstep 1
      have s2 : y 3 = z * y 2 := by simpa using hstep 2
      have s3 : y 4 = z * y 3 := by simpa using hstep 3
      funext i
      fin_cases i
      · simp
      · simp [s0, mul_comm]
      · simp [s1, s0]; ring
      · simp [s2, s1, s0]; ring
      · simp [s3, s2, s1, s0]; ring
    rw [hy_eq]
    exact qForm_nonneg_geom (y 0) z

/-- A vector `φ : Idx → ℂ` satisfies the 8 linear defining equations of `range R`. -/
def InRangeR (φ : Idx → ℂ) : Prop :=
  φ (2, 0) = φ (0, 2) ∧
  φ (3, 0) = φ (2, 1) ∧
  φ (1, 2) = φ (2, 1) ∧
  φ (0, 3) = φ (2, 1) ∧
  φ (3, 1) = φ (2, 2) ∧
  φ (1, 3) = φ (2, 2) ∧
  φ (3, 2) = φ (2, 3) ∧
  φ (0, 1) - φ (1, 0) = ((2 * delta : ℝ) : ℂ) * (φ (2, 1) + 3 * φ (2, 3))

private lemma qForm_nonneg_of_inRange_rank_le_two {φ : Idx → ℂ}
    (hin : InRangeR φ) (hrank : schmidtRank φ ≤ 2) :
    0 ≤ qForm ![φ (2, 0), φ (2, 1), φ (2, 2), φ (2, 3), φ (3, 3)] := by
  set y : Fin 5 → ℂ := ![φ (2, 0), φ (2, 1), φ (2, 2), φ (2, 3), φ (3, 3)] with hy_def
  obtain ⟨h20, h30, h12, h03, h31, h13, h32, hskew⟩ := hin
  let M : Matrix (Fin 4) (Fin 4) ℂ := coeffMatrix φ
  have hM_rank : Mᵀ.rank ≤ 2 := by
    rw [Matrix.rank_transpose]
    exact hrank
  have hrow_mem : ∀ i : Fin 4, M i ∈ LinearMap.range Mᵀ.mulVecLin := fun i =>
    ⟨Pi.single i 1, by
      ext j
      simp⟩
  by_cases hli : LinearIndependent ℂ ![M 2, M 3]
  · -- Bottom two rows are linearly independent, so they span the row space of M.
    have hle : Submodule.span ℂ (Set.range ![M 2, M 3]) ≤ LinearMap.range Mᵀ.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hrow_mem 2
      · exact hrow_mem 3
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range ![M 2, M 3])) = 2 := by
      rw [finrank_span_eq_card hli]
      simp
    have hfin_range : Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin) ≤ 2 := hM_rank
    have heq_sub : Submodule.span ℂ (Set.range ![M 2, M 3]) = LinearMap.range Mᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hfin_span]; exact hfin_range)
    have hmem_span : ∀ i : Fin 4, ∃ a b : ℂ, M i = a • M 2 + b • M 3 := fun i => by
      have hm : M i ∈ Submodule.span ℂ (Set.range ![M 2, M 3]) := heq_sub.symm ▸ hrow_mem i
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      obtain ⟨c, hc⟩ := hm
      refine ⟨c 0, c 1, ?_⟩
      simpa [Fin.sum_univ_two] using hc.symm
    obtain ⟨l00, l01, hrow0⟩ := hmem_span 0
    obtain ⟨l10, l11, hrow1⟩ := hmem_span 1
    have e01 : M 0 1 = l00 * M 2 1 + l01 * M 3 1 := by simpa using congr_fun hrow0 1
    have e02 : M 0 2 = l00 * M 2 2 + l01 * M 3 2 := by simpa using congr_fun hrow0 2
    have e03 : M 0 3 = l00 * M 2 3 + l01 * M 3 3 := by simpa using congr_fun hrow0 3
    have e10 : M 1 0 = l10 * M 2 0 + l11 * M 3 0 := by simpa using congr_fun hrow1 0
    have e12 : M 1 2 = l10 * M 2 2 + l11 * M 3 2 := by simpa using congr_fun hrow1 2
    have e13 : M 1 3 = l10 * M 2 3 + l11 * M 3 3 := by simpa using congr_fun hrow1 3
    simp only [M, coeffMatrix, Matrix.of_apply] at e01 e02 e03 e10 e12 e13
    rw [h20, h30] at e10
    rw [h12] at e12
    rw [h03] at e03
    rw [h31] at e01
    rw [h13] at e13
    rw [h32] at e02 e12
    have hdiff : φ (0, 1) - φ (1, 0) = 0 := by
      linear_combination e01 - e10 + l00 * e12 + l01 * e13 - l10 * e02 - l11 * e03
    rw [hdiff] at hskew
    have hdelta_ne : ((2 * delta : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by norm_num [delta] : (2 * delta : ℝ) ≠ 0)
    have hf : φ (2, 1) + 3 * φ (2, 3) = 0 :=
      (mul_eq_zero.mp hskew.symm).resolve_left hdelta_ne
    exact qForm_nonneg_of_f_zero (by simpa [y] using hf)
  · -- Bottom two rows are linearly dependent.
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg_sum, i, hi⟩ := hli
    refine qForm_nonneg_of_hankel_dep ⟨g 0, g 1, ?_, fun j => ?_⟩
    · fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · have hj := congr_fun hg_sum j
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, M, coeffMatrix,
        Matrix.of_apply] at hj
      fin_cases j
      · simpa [y, h30] using hj
      · simpa [y, h31] using hj
      · simpa [y, h32] using hj
      · simpa [y] using hj

private lemma dot_R_eq_zero_of_orth {v : Idx → ℂ}
    (hX : ∀ j : Fin 5, ∑ p : Idx, star (v p) * (Xr j p : ℂ) = 0)
    (h00 : ∑ p : Idx, star (v p) * (E00r p : ℂ) = 0)
    (h11 : ∑ p : Idx, star (v p) * (E11r p : ℂ) = 0)
    (hU : ∑ p : Idx, star (v p) * (Ur p : ℂ) = 0) :
    star v ⬝ᵥ R.mulVec v = 0 := by
  have hproj : ∀ w : Idx → ℝ, ∑ p : Idx, star (v p) * (w p : ℂ) = 0 →
      star v ⬝ᵥ (projector (ofRealVec w)).mulVec v = 0 := fun w hw => by
    have hval : star v ⬝ᵥ (projector (ofRealVec w)).mulVec v =
        (∑ p : Idx, star (v p) * (w p : ℂ)) * star (∑ q : Idx, star (v q) * (w q : ℂ)) := by
      simp only [dotProduct, Matrix.mulVec, projector, Matrix.of_apply, ofRealVec,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul',
        Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hval, hw, zero_mul]
  unfold R
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hsum : ∑ j : Fin 5, (h j : ℂ) * (star v ⬝ᵥ (projector (ofRealVec (Xr j))).mulVec v) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hproj (Xr j) (hX j), mul_zero]
  rw [hsum, hproj E00r h00, hproj E11r h11, hproj Ur hU]
  simp

private lemma orth_of_decomp {n : ℕ} {φ : Fin n → Idx → ℂ}
    (hR : R = ∑ m : Fin n, projector (φ m)) {v : Idx → ℂ}
    (h0 : star v ⬝ᵥ R.mulVec v = 0) :
    ∀ m : Fin n, ∑ p : Idx, star (v p) * φ m p = 0 := by
  have hsum : ∑ m : Fin n, ‖∑ p : Idx, star (v p) * φ m p‖ ^ 2 = 0 := by
    have hre : (star v ⬝ᵥ R.mulVec v).re =
        ∑ m : Fin n, ‖∑ p : Idx, star (v p) * φ m p‖ ^ 2 := by
      rw [hR]
      simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hval : star v ⬝ᵥ (projector (φ m)).mulVec v =
          (∑ p : Idx, star (v p) * φ m p) * star (∑ q : Idx, star (v q) * φ m q) := by
        simp only [dotProduct, Matrix.mulVec, projector, Matrix.of_apply,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [hval, Complex.star_def, Complex.mul_conj']
      norm_cast
    rw [← hre, h0, Complex.zero_re]
  intro m
  have hm : ‖∑ p : Idx, star (v p) * φ m p‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum m (Finset.mem_univ m)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)

private lemma inRange_of_decomp {n : ℕ} {φ : Fin n → Idx → ℂ}
    (hR : R = ∑ m : Fin n, projector (φ m)) (m : Fin n) : InRangeR (φ m) := by
  have hker : ∀ a b : Idx,
      (∀ j : Fin 5, Xr j a = Xr j b) →
      E00r a = E00r b → E11r a = E11r b → Ur a = Ur b →
      φ m a = φ m b := by
    intro a b hX h00 h11 hU
    let v : Idx → ℂ := fun p => (if p = a then 1 else 0) - (if p = b then 1 else 0)
    have hdot : ∀ w : Idx → ℝ, w a = w b → ∑ p : Idx, star (v p) * (w p : ℂ) = 0 := fun w hw => by
      simp [v, sub_mul, Finset.sum_sub_distrib, hw]
    have hzero := orth_of_decomp hR (dot_R_eq_zero_of_orth
      (fun j => hdot _ (hX j)) (hdot _ h00) (hdot _ h11) (hdot _ hU)) m
    have heval : ∑ p : Idx, star (v p) * φ m p = φ m a - φ m b := by
      simp [v, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mp (heval ▸ hzero)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hker (2, 0) (0, 2) (fun j => by fin_cases j <;> rfl) rfl rfl rfl
  · exact hker (3, 0) (2, 1) (fun j => by fin_cases j <;> rfl) rfl rfl rfl
  · exact hker (1, 2) (2, 1) (fun j => by fin_cases j <;> rfl) rfl rfl rfl
  · exact hker (0, 3) (2, 1) (fun j => by fin_cases j <;> rfl) rfl rfl rfl
  · exact hker (3, 1) (2, 2) (fun j => by fin_cases j <;> rfl) rfl rfl rfl
  · exact hker (1, 3) (2, 2) (fun j => by fin_cases j <;> rfl) rfl rfl rfl
  · exact hker (3, 2) (2, 3) (fun j => by fin_cases j <;> rfl) rfl rfl rfl
  · let v : Idx → ℂ := fun p =>
      (if p = (0, 1) then 1 else 0) - (if p = (1, 0) then 1 else 0) -
      ((2 * delta : ℝ) : ℂ) * ((if p = (2, 1) then 1 else 0) + 3 * (if p = (2, 3) then 1 else 0))
    have hstar_ite : ∀ (a p : Idx), star (if p = a then (1 : ℂ) else 0) = if p = a then 1 else 0 :=
      fun a p => by split_ifs <;> simp
    have hdot_eval : ∀ f : Idx → ℂ,
        ∑ p : Idx, star (v p) * f p =
          f (0, 1) - f (1, 0) - ((2 * delta : ℝ) : ℂ) * (f (2, 1) + 3 * f (2, 3)) := fun f => by
      simp only [v, star_sub, star_mul', star_add, hstar_ite,
        Complex.star_def, Complex.conj_ofReal, map_ofNat]
      simp only [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hzero := orth_of_decomp hR (dot_R_eq_zero_of_orth
      (fun j => by
        rw [hdot_eval]
        have hr : Xr j (0, 1) - Xr j (1, 0) = 2 * delta * (Xr j (2, 1) + 3 * Xr j (2, 3)) := by
          fin_cases j <;> simp [Xr] <;> try ring
        have hc : (Xr j (0, 1) : ℂ) - (Xr j (1, 0) : ℂ) =
            ((2 * delta : ℝ) : ℂ) * ((Xr j (2, 1) : ℂ) + 3 * (Xr j (2, 3) : ℂ)) := by
          exact_mod_cast hr
        exact sub_eq_zero.mpr hc)
      (by rw [hdot_eval]; simp [E00r])
      (by rw [hdot_eval]; simp [E11r])
      (by rw [hdot_eval]; simp [Ur])) m
    exact sub_eq_zero.mp (hdot_eval (φ m) ▸ hzero)

private lemma schmidtRank_smul_le (c : ℂ) (ψ : Idx → ℂ) :
    schmidtRank (c • ψ) ≤ schmidtRank ψ := by
  unfold schmidtRank
  have hmat : coeffMatrix (c • ψ) = c • coeffMatrix ψ := by
    ext i j; simp [coeffMatrix]
  rw [hmat]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨c • x, by simp⟩

private lemma qForm_expand (y : Fin 5 → ℂ) :
    qForm y =
      ‖y 0‖ ^ 2 - 3 * ‖y 1‖ ^ 2 + (748 / 9 : ℝ) * ‖y 2‖ ^ 2 -
        (163 / 9 : ℝ) * ‖y 3‖ ^ 2 + ‖y 4‖ ^ 2 +
      (81 / 5 : ℝ) * (y 0 * star (y 2)).re -
      18 * (y 1 * star (y 3)).re +
      (9 / 5 : ℝ) * (y 2 * star (y 4)).re := by
  unfold qForm
  simp only [norm_sq_eq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma rho_not_schmidtNumberLe_two : ¬ HasSchmidtNumberLe rho 2 := by
  rintro ⟨n, p, ψ, hp, hp_sum, _hunit, hsr, hdecomp⟩
  let φ : Fin n → Idx → ℂ := fun m => ((Real.sqrt (traceR * p m) : ℝ) : ℂ) • ψ m
  have hR_decomp : R = ∑ m : Fin n, projector (φ m) := by
    have h1 : R = ((traceR : ℝ) : ℂ) • rho := by
      unfold rho
      rw [smul_smul]
      have : (traceR : ℂ) * ((traceR⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ traceR_pos.ne'
      rw [this, one_smul]
    rw [h1, hdecomp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ext a b
    simp only [Matrix.smul_apply, projector, Matrix.of_apply, smul_eq_mul, φ, Pi.smul_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (traceR * p m) : ℝ) : ℂ) * ((Real.sqrt (traceR * p m) : ℝ) : ℂ) =
        (traceR : ℂ) * (p m : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (mul_nonneg traceR_pos.le (hp m))
    linear_combination -(ψ m a * (starRingEnd ℂ) (ψ m b)) * hsq
  let yvec : Fin n → Fin 5 → ℂ := fun m =>
    ![φ m (2, 0), φ m (2, 1), φ m (2, 2), φ m (2, 3), φ m (3, 3)]
  have hpos_sum : 0 ≤ ∑ m : Fin n, qForm (yvec m) :=
    Finset.sum_nonneg fun m _ =>
      qForm_nonneg_of_inRange_rank_le_two (inRange_of_decomp hR_decomp m)
        (le_trans (schmidtRank_smul_le _ _) (hsr m))
  let idx5 : Fin 5 → Idx := ![(2, 0), (2, 1), (2, 2), (2, 3), (3, 3)]
  have hmom : ∀ i j : Fin 5,
      ∑ m : Fin n, (yvec m i * star (yvec m j)).re = (if i = j then h i else 0) := by
    intro i j
    have hent := congr_fun (congr_fun hR_decomp (idx5 i)) (idx5 j)
    have hre := congr_arg Complex.re hent
    have hX_idx : ∀ k a : Fin 5, Xr k (idx5 a) = if k = a then 1 else 0 := by
      intro k a; fin_cases k <;> fin_cases a <;> simp [Xr, idx5]
    have hlhs : (R (idx5 i) (idx5 j)).re = (if i = j then h i else 0) := by
      unfold R
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        projector, Matrix.of_apply, ofRealVec, Complex.star_def, Complex.conj_ofReal,
        Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, hX_idx]
      have h00 : E00r (idx5 i) = 0 := by fin_cases i <;> rfl
      have h11 : E11r (idx5 i) = 0 := by fin_cases i <;> rfl
      have hu : Ur (idx5 i) = 0 := by fin_cases i <;> rfl
      rw [h00, h11, hu]
      simp only [zero_mul, mul_zero, mul_ite, mul_one]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    have hrhs : ((∑ m : Fin n, projector (φ m)) (idx5 i) (idx5 j)).re =
        ∑ m : Fin n, (yvec m i * star (yvec m j)).re := by
      simp only [Matrix.sum_apply, Complex.re_sum, projector, Matrix.of_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      fin_cases i <;> fin_cases j <;> rfl
    linarith
  have hnorm_sum : ∀ i : Fin 5, ∑ m : Fin n, ‖yvec m i‖ ^ 2 = h i := by
    intro i
    have hm := hmom i i
    simp only [↓reduceIte] at hm
    convert hm using 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  have hneg_sum : ∑ m : Fin n, qForm (yvec m) = -6 := by
    simp_rw [qForm_expand]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hnorm_sum 0, hnorm_sum 1, hnorm_sum 2, hnorm_sum 3, hnorm_sum 4,
      hmom 0 2, hmom 1 3, hmom 2 4]
    simp [h]
    norm_num
  linarith

end PPTTwoQuquarts

theorem OMA.solution : type_of% @OMA.S_ppt_state_schmidt_number_three_two_ququarts.main :=
  ⟨PPTTwoQuquarts.rho, PPTTwoQuquarts.rho_isDensityMatrix,
    PPTTwoQuquarts.rho_isPPT, PPTTwoQuquarts.rho_not_schmidtNumberLe_two⟩

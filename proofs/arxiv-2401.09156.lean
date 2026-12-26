import OMAStatements.S_arxiv_2401_09156
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Disproof of Leslie's Conjecture 3.17 (arXiv:2401.09156)

We disprove Conjecture 3.17 of Spencer Leslie, *Symmetric varieties for endoscopic groups*
(arXiv:2401.09156v2, Section 3.4.2), using the quasi-split connected reductive symmetric pair
`(G, H)` over `(k, K) = (ℝ, ℂ)` embedded in `GL_6(ℂ)`, where
`G = Res_{ℂ/ℝ}(SL_{2,ℂ}) ×_ℝ G_{m,ℝ}`, `B = Res_{ℂ/ℝ}(B_2^+) ×_ℝ G_{m,ℝ}`,
`H₀ = Res_{ℂ/ℝ}(T_0) ×_ℝ {1}`, and `H = H₀ ⊔ H₀ h_*` with `h_* = (w, w, -1)` and
`w = [[0, 1], [-1, 0]]`. Here `Δ_{X°}^n = {2 α₁, 2 α₂}`, `Δ_{X°}^{dist} = {α₁, α₂}` (swapped by
complex conjugation), `A_X(ℂ) ≅ (({±1})² × ℂˣ) / ⟨(-1, -1, -1)⟩`, `Aut_d(X)(ℂ) ≅ μ₂`, and the
nontrivial class in `H¹(ℝ, Aut_d(X)) ≅ ℝˣ / (ℝˣ)²` fails to lift to `H¹(ℝ, A_X)` because `-1` is
not a norm from `ℂˣ` to `ℝˣ` (equivalently, Hamilton's quaternion algebra `(-1, -1)_ℝ` is
non-split).
-/

namespace Arxiv240109156Disproof

open Matrix MvPolynomial OMA.S_arxiv_2401_09156
open scoped ComplexConjugate

abbrev GL6 := Matrix.GeneralLinearGroup (Fin 6) ℂ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-! ### Part 1: `2 × 2` matrices and embedding of `Res_{ℂ/ℝ}(SL_2) ×_ℝ G_m` in `GL_6(ℂ)` -/

def m2 (a b c d : ℂ) : Mat2 := fun i j =>
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

def diag2 (s : ℂˣ) : Mat2 := m2 (s : ℂ) 0 0 ((s⁻¹ : ℂˣ) : ℂ)

def unipU (t : ℂ) : Mat2 := m2 1 t 0 1

def unipL (t : ℂ) : Mat2 := m2 1 0 t 1

def w2 : Mat2 := m2 0 1 (-1) 0

def u0 : Mat2 := m2 1 0 1 1

def IsSL2 (x : Mat2) : Prop := x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1

def IsDiag2 (x : Mat2) : Prop := x 0 1 = 0 ∧ x 1 0 = 0

def IsAnti2 (x : Mat2) : Prop := x 0 0 = 0 ∧ x 1 1 = 0

def inv2 (x : Mat2) : Mat2 := m2 (x 1 1) (-x 0 1) (-x 1 0) (x 0 0)

def conj2 (x : Mat2) : Mat2 := m2 (star (x 0 0)) (star (x 0 1)) (star (x 1 0)) (star (x 1 1))

private lemma mat2_ext {x y : Mat2} (h00 : x 0 0 = y 0 0) (h01 : x 0 1 = y 0 1)
    (h10 : x 1 0 = y 1 0) (h11 : x 1 1 = y 1 1) : x = y := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma m2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    m2 a₁ b₁ c₁ d₁ * m2 a₂ b₂ c₂ d₂ =
      m2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [m2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_eq_m2 (x : Mat2) : x = m2 (x 0 0) (x 0 1) (x 1 0) (x 1 1) :=
  mat2_ext rfl rfl rfl rfl

private lemma isSL2_one : IsSL2 (1 : Mat2) := by simp [IsSL2]

private lemma isSL2_mul {x y : Mat2} (hx : IsSL2 x) (hy : IsSL2 y) : IsSL2 (x * y) := by
  have : (x * y) 0 0 * (x * y) 1 1 - (x * y) 0 1 * (x * y) 1 0 =
      (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (y 0 0 * y 1 1 - y 0 1 * y 1 0) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [IsSL2, this, hx, hy, mul_one]

private lemma mul_inv2 {x : Mat2} (hx : IsSL2 x) : x * inv2 x = 1 := by
  rw [IsSL2] at hx
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hx
  · ring
  · ring
  · linear_combination hx

private lemma inv2_mul {x : Mat2} (hx : IsSL2 x) : inv2 x * x = 1 := by
  rw [IsSL2] at hx
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hx
  · ring
  · ring
  · linear_combination hx

private lemma isSL2_inv2 {x : Mat2} (hx : IsSL2 x) : IsSL2 (inv2 x) := by
  rw [IsSL2] at hx; simp [IsSL2, inv2, m2]; linear_combination hx

private lemma isSL2_diag2 (s : ℂˣ) : IsSL2 (diag2 s) := by simp [IsSL2, diag2, m2]

private lemma isSL2_unipU (t : ℂ) : IsSL2 (unipU t) := by simp [IsSL2, unipU, m2]

private lemma isSL2_unipL (t : ℂ) : IsSL2 (unipL t) := by simp [IsSL2, unipL, m2]

private lemma isSL2_w2 : IsSL2 w2 := by simp [IsSL2, w2, m2]

private lemma isSL2_u0 : IsSL2 u0 := by simp [IsSL2, u0, m2]

private lemma diag2_eq_of_isDiag2 {x : Mat2} (hx : IsSL2 x) (hd : IsDiag2 x) :
    ∃ s : ℂˣ, x = diag2 s := by
  have hmul : x 0 0 * x 1 1 = 1 := by rw [IsSL2, hd.1, hd.2] at hx; linear_combination hx
  refine ⟨⟨x 0 0, x 1 1, hmul, mul_comm (x 0 0) (x 1 1) ▸ hmul⟩, ?_⟩
  exact mat2_ext rfl hd.1 hd.2 rfl

private lemma anti2_eq_diag2_mul_w2 {x : Mat2} (hx : IsSL2 x) (ha : IsAnti2 x) :
    ∃ s : ℂˣ, x = diag2 s * w2 := by
  have hmul : x 0 1 * (-x 1 0) = 1 := by rw [IsSL2, ha.1, ha.2] at hx; linear_combination hx
  refine ⟨⟨x 0 1, -x 1 0, hmul, mul_comm (x 0 1) (-x 1 0) ▸ hmul⟩, ?_⟩
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp [diag2, w2, m2, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2]

/-- Assemble `(x₁, x₂, z) ∈ Mat2 × Mat2 × ℂ` (with `w` in the `(5, 5)` slot) into a `6 × 6`
matrix: the top-left `4 × 4` block is `[[A, -B], [B, A]]` with `A = (x₁ + x₂) / 2` and
`B = (x₁ - x₂) / (2 i)`, and the bottom-right `2 × 2` block is `diag(z, w)`. -/
noncomputable def rawMat (x₁ x₂ : Mat2) (z w : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  let a : Mat2 := fun p q => (x₁ p q + x₂ p q) / 2
  let b : Mat2 := fun p q => -Complex.I * (x₁ p q - x₂ p q) / 2
  match i.1, j.1 with
  | 0, 0 => a 0 0 | 0, 1 => a 0 1 | 0, 2 => -b 0 0 | 0, 3 => -b 0 1
  | 1, 0 => a 1 0 | 1, 1 => a 1 1 | 1, 2 => -b 1 0 | 1, 3 => -b 1 1
  | 2, 0 => b 0 0 | 2, 1 => b 0 1 | 2, 2 => a 0 0  | 2, 3 => a 0 1
  | 3, 0 => b 1 0 | 3, 1 => b 1 1 | 3, 2 => a 1 0  | 3, 3 => a 1 1
  | 4, 4 => z     | 5, 5 => w
  | _, _ => 0

private lemma rawMat_one : rawMat 1 1 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rawMat]

private lemma rawMat_eq_blocks (x₁ x₂ : Mat2) (z w : ℂ) :
    rawMat x₁ x₂ z w =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks ((2 : ℂ)⁻¹ • (x₁ + x₂)) (-((-Complex.I * (2 : ℂ)⁻¹) • (x₁ - x₂)))
              ((-Complex.I * (2 : ℂ)⁻¹) • (x₁ - x₂)) ((2 : ℂ)⁻¹ • (x₁ + x₂))))
          0 0 (m2 z 0 0 w)) := by
  have fs : ∀ k : Fin 6, (finSumFinEquiv.symm k : Fin 4 ⊕ Fin 2) =
      if h : k.1 < 4 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 4, by omega⟩ := fun k => by
    apply finSumFinEquiv.injective; fin_cases k <;> rfl
  have fs4 : ∀ k : Fin 4, (finSumFinEquiv.symm k : Fin 2 ⊕ Fin 2) =
      if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩ := fun k => by
    apply finSumFinEquiv.injective; fin_cases k <;> rfl
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fs]
  fin_cases i <;> fin_cases j <;> simp [fs4, rawMat, m2] <;> ring

private lemma reindex_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A B : Matrix m m ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k => A (e.symm i) k * B k (e.symm j)

private lemma rawMat_mul (x₁ x₂ y₁ y₂ : Mat2) (z₁ w₁ z₂ w₂ : ℂ) :
    rawMat x₁ x₂ z₁ w₁ * rawMat y₁ y₂ z₂ w₂ =
      rawMat (x₁ * y₁) (x₂ * y₂) (z₁ * z₂) (w₁ * w₂) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [rawMat_eq_blocks x₁ x₂, rawMat_eq_blocks y₁ y₂, rawMat_eq_blocks (x₁ * y₁),
    reindex_mul_self, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, reindex_mul_self,
    Matrix.fromBlocks_multiply, m2_mul, mul_zero, zero_mul]
  have hA : (2 : ℂ)⁻¹ • (x₁ + x₂) * ((2 : ℂ)⁻¹ • (y₁ + y₂)) +
      -((-Complex.I * (2 : ℂ)⁻¹) • (x₁ - x₂)) * ((-Complex.I * (2 : ℂ)⁻¹) • (y₁ - y₂)) =
      (2 : ℂ)⁻¹ • (x₁ * y₁ + x₂ * y₂) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, smul_neg, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; linear_combination (-(1 / 4 : ℂ) * (x₁ * y₁) p q + (1 / 4 : ℂ) * (x₁ * y₂) p q +
        (1 / 4 : ℂ) * (x₂ * y₁) p q - (1 / 4 : ℂ) * (x₂ * y₂) p q) * hI
  have hB : (-Complex.I * (2 : ℂ)⁻¹) • (x₁ - x₂) * ((2 : ℂ)⁻¹ • (y₁ + y₂)) +
      (2 : ℂ)⁻¹ • (x₁ + x₂) * ((-Complex.I * (2 : ℂ)⁻¹) • (y₁ - y₂)) =
      (-Complex.I * (2 : ℂ)⁻¹) • (x₁ * y₁ - x₂ * y₂) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hB' : (2 : ℂ)⁻¹ • (x₁ + x₂) * -((-Complex.I * (2 : ℂ)⁻¹) • (y₁ - y₂)) +
      -((-Complex.I * (2 : ℂ)⁻¹) • (x₁ - x₂)) * ((2 : ℂ)⁻¹ • (y₁ + y₂)) =
      -((-Complex.I * (2 : ℂ)⁻¹) • (x₁ * y₁ - x₂ * y₂)) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, add_comm, hB]
  have hA' : (-Complex.I * (2 : ℂ)⁻¹) • (x₁ - x₂) * -((-Complex.I * (2 : ℂ)⁻¹) • (y₁ - y₂)) +
      (2 : ℂ)⁻¹ • (x₁ + x₂) * ((2 : ℂ)⁻¹ • (y₁ + y₂)) =
      (2 : ℂ)⁻¹ • (x₁ * y₁ + x₂ * y₂) := by
    rw [Matrix.mul_neg, ← Matrix.neg_mul, add_comm, hA]
  rw [hA, hB, hB', hA']

/-- Projections from a `6 × 6` complex matrix to the three factors `(x₁, x₂, z)`. -/
noncomputable def proj1 (M : Matrix (Fin 6) (Fin 6) ℂ) : Mat2 := fun p q =>
  M ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ + Complex.I * M ⟨p.1 + 2, by omega⟩ ⟨q.1, by omega⟩

noncomputable def proj2 (M : Matrix (Fin 6) (Fin 6) ℂ) : Mat2 := fun p q =>
  M ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ - Complex.I * M ⟨p.1 + 2, by omega⟩ ⟨q.1, by omega⟩

private lemma proj1_eq (x₁ x₂ : ℂ) :
    (x₁ + x₂) / 2 + Complex.I * (-Complex.I * (x₁ - x₂) / 2) = x₁ := by
  linear_combination (-(1 / 2 : ℂ) * (x₁ - x₂)) * Complex.I_sq

private lemma proj2_eq (x₁ x₂ : ℂ) :
    (x₁ + x₂) / 2 - Complex.I * (-Complex.I * (x₁ - x₂) / 2) = x₂ := by
  linear_combination ((1 / 2 : ℂ) * (x₁ - x₂)) * Complex.I_sq

private lemma proj1_rawMat (x₁ x₂ : Mat2) (z w : ℂ) : proj1 (rawMat x₁ x₂ z w) = x₁ :=
  mat2_ext (proj1_eq _ _) (proj1_eq _ _) (proj1_eq _ _) (proj1_eq _ _)

private lemma proj2_rawMat (x₁ x₂ : Mat2) (z w : ℂ) : proj2 (rawMat x₁ x₂ z w) = x₂ :=
  mat2_ext (proj2_eq _ _) (proj2_eq _ _) (proj2_eq _ _) (proj2_eq _ _)

private lemma proj1_zero : proj1 0 = 0 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [proj1]

private lemma proj2_zero : proj2 0 = 0 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [proj2]

private lemma proj3_rawMat (x₁ x₂ : Mat2) (z w : ℂ) : rawMat x₁ x₂ z w 4 4 = z := rfl

/-- Group embedding `(x₁, x₂, z) ∈ SL_2(ℂ) × SL_2(ℂ) × ℂˣ ↦ mkG x₁ x₂ z ∈ GL_6(ℂ)`. -/
noncomputable def mkG (x₁ x₂ : Mat2) (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ) : GL6 where
  val := rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ)
  inv := rawMat (inv2 x₁) (inv2 x₂) ((z⁻¹ : ℂˣ) : ℂ) (z : ℂ)
  val_inv := by
    rw [rawMat_mul, mul_inv2 hx₁, mul_inv2 hx₂]
    simp [rawMat_one]
  inv_val := by
    rw [rawMat_mul, inv2_mul hx₁, inv2_mul hx₂]
    simp [rawMat_one]

private lemma mkG_one : mkG 1 1 isSL2_one isSL2_one 1 = 1 :=
  Units.ext rawMat_one

private lemma mkG_mul {x₁ x₂ y₁ y₂ : Mat2} (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂)
    (hy₁ : IsSL2 y₁) (hy₂ : IsSL2 y₂) (z₁ z₂ : ℂˣ) :
    mkG x₁ x₂ hx₁ hx₂ z₁ * mkG y₁ y₂ hy₁ hy₂ z₂ =
      mkG (x₁ * y₁) (x₂ * y₂) (isSL2_mul hx₁ hy₁) (isSL2_mul hx₂ hy₂) (z₁ * z₂) :=
  Units.ext (by change rawMat _ _ _ _ * rawMat _ _ _ _ = rawMat _ _ _ _; rw [rawMat_mul]; simp [mul_comm])

private lemma mkG_inv {x₁ x₂ : Mat2} (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ) :
    (mkG x₁ x₂ hx₁ hx₂ z)⁻¹ = mkG (inv2 x₁) (inv2 x₂) (isSL2_inv2 hx₁) (isSL2_inv2 hx₂) z⁻¹ :=
  Units.ext rfl

private lemma mkG_inj {x₁ x₂ y₁ y₂ : Mat2} {hx₁ : IsSL2 x₁} {hx₂ : IsSL2 x₂}
    {hy₁ : IsSL2 y₁} {hy₂ : IsSL2 y₂} {z₁ z₂ : ℂˣ}
    (h : mkG x₁ x₂ hx₁ hx₂ z₁ = mkG y₁ y₂ hy₁ hy₂ z₂) :
    x₁ = y₁ ∧ x₂ = y₂ ∧ z₁ = z₂ := by
  have hv := congrArg (fun g : GL6 => g.1) h
  refine ⟨?_, ?_, Units.ext ?_⟩
  · simpa [mkG, proj1_rawMat] using congrArg proj1 hv
  · simpa [mkG, proj2_rawMat] using congrArg proj2 hv
  · simpa [mkG, proj3_rawMat] using congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 4) hv

private lemma det_mkG {x₁ x₂ : Mat2} (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ) :
    (mkG x₁ x₂ hx₁ hx₂ z).1.det = 1 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  change (rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ)).det = 1
  rw [rawMat_eq_blocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_reindex_self]
  have hdet2 : (m2 (z : ℂ) 0 0 ((z⁻¹ : ℂˣ) : ℂ)).det = 1 := by simp [Matrix.det_fin_two, m2]
  rw [hdet2, mul_one]
  let A : Mat2 := (2 : ℂ)⁻¹ • (x₁ + x₂)
  let B : Mat2 := (-Complex.I * (2 : ℂ)⁻¹) • (x₁ - x₂)
  let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks (1 : Mat2) (Complex.I • (1 : Mat2)) (1 : Mat2) ((-Complex.I) • (1 : Mat2))
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks ((2 : ℂ)⁻¹ • (1 : Mat2)) ((2 : ℂ)⁻¹ • (1 : Mat2))
      ((-Complex.I * (2 : ℂ)⁻¹) • (1 : Mat2)) ((Complex.I * (2 : ℂ)⁻¹) • (1 : Mat2))
  have hPQ : P * Q = 1 := by
    simp only [P, Q, Matrix.fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, ← add_smul, ← Matrix.fromBlocks_one]
    have c1 : (2 : ℂ)⁻¹ + -Complex.I * (2 : ℂ)⁻¹ * Complex.I = 1 := by
      linear_combination (-(1 / 2 : ℂ)) * hI
    have c2 : (2 : ℂ)⁻¹ + Complex.I * (2 : ℂ)⁻¹ * Complex.I = 0 := by
      linear_combination (1 / 2 : ℂ) * hI
    have c3 : (2 : ℂ)⁻¹ + -Complex.I * (2 : ℂ)⁻¹ * -Complex.I = 0 := by
      linear_combination (1 / 2 : ℂ) * hI
    have c4 : (2 : ℂ)⁻¹ + Complex.I * (2 : ℂ)⁻¹ * -Complex.I = 1 := by
      linear_combination (-(1 / 2 : ℂ)) * hI
    rw [c1, c2, c3, c4, one_smul, zero_smul]
  have hconj : P * Matrix.fromBlocks A (-B) B A = Matrix.fromBlocks x₁ 0 0 x₂ * P := by
    have e1 : A + Complex.I • B = x₁ := by
      ext p q; simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (-(1 / 2 : ℂ) * (x₁ p q - x₂ p q)) * hI
    have e2 : A + (-Complex.I) • B = x₂ := by
      ext p q; simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((1 / 2 : ℂ) * (x₁ p q - x₂ p q)) * hI
    have e3 : -B + Complex.I • A = Complex.I • x₁ := by
      ext p q; simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    have e4 : -B + (-Complex.I) • A = (-Complex.I) • x₂ := by
      ext p q; simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    simp [P, Matrix.fromBlocks_multiply, ← neg_smul, e1, e2, e3, e4]
  have hdP : P.det ≠ 0 := fun h0 => zero_ne_one
    (by have := congrArg Matrix.det hPQ; rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this)
  have hd := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two,
    Matrix.det_fin_two, hx₁, hx₂, mul_one, one_mul] at hd
  exact mul_left_cancel₀ hdP (hd.trans (mul_one P.det).symm)

private lemma galActGL_conj_mkG {x₁ x₂ : Mat2} (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ) :
    ∃ (hc₂ : IsSL2 (conj2 x₂)) (hc₁ : IsSL2 (conj2 x₁)),
      galActGL Complex.conjAe (mkG x₁ x₂ hx₁ hx₂ z) =
        mkG (conj2 x₂) (conj2 x₁) hc₂ hc₁
          (Units.map Complex.conjAe.toRingHom.toMonoidHom z) := by
  have hc₁ : IsSL2 (conj2 x₁) := by
    rw [IsSL2] at hx₁ ⊢
    change star (x₁ 0 0) * star (x₁ 1 1) - star (x₁ 0 1) * star (x₁ 1 0) = 1
    rw [← star_mul, ← star_mul, ← star_sub, mul_comm (x₁ 1 1), mul_comm (x₁ 1 0), hx₁, star_one]
  have hc₂ : IsSL2 (conj2 x₂) := by
    rw [IsSL2] at hx₂ ⊢
    change star (x₂ 0 0) * star (x₂ 1 1) - star (x₂ 0 1) * star (x₂ 1 0) = 1
    rw [← star_mul, ← star_mul, ← star_sub, mul_comm (x₂ 1 1), mul_comm (x₂ 1 0), hx₂, star_one]
  refine ⟨hc₂, hc₁, Units.ext ?_⟩
  have hval : ∀ (g : GL6) (i j : Fin 6), (galActGL Complex.conjAe g).1 i j = star (g.1 i j) :=
    fun _ _ _ => rfl
  ext i j; rw [hval]
  fin_cases i <;> fin_cases j <;> simp [mkG, rawMat, conj2, m2, Complex.conj_I] <;> ring

/-! ### Part 2: The subgroups `G, B, H, H₀ ≤ GL_6(ℂ)` and their `ℝ`-definitions -/

def groupG : Subgroup GL6 where
  carrier := {g | ∃ (x₁ x₂ : Mat2) (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ),
    g = mkG x₁ x₂ hx₁ hx₂ z}
  one_mem' := ⟨1, 1, isSL2_one, isSL2_one, 1, mkG_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, x₂, hx₁, hx₂, z₁, rfl⟩ ⟨y₁, y₂, hy₁, hy₂, z₂, rfl⟩
    exact ⟨_, _, isSL2_mul hx₁ hy₁, isSL2_mul hx₂ hy₂, z₁ * z₂, mkG_mul hx₁ hx₂ hy₁ hy₂ z₁ z₂⟩
  inv_mem' := by
    rintro _ ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    exact ⟨_, _, isSL2_inv2 hx₁, isSL2_inv2 hx₂, z⁻¹, mkG_inv hx₁ hx₂ z⟩

def groupB : Subgroup GL6 where
  carrier := {g | ∃ (x₁ x₂ : Mat2) (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ),
    x₁ 1 0 = 0 ∧ x₂ 1 0 = 0 ∧ g = mkG x₁ x₂ hx₁ hx₂ z}
  one_mem' := ⟨1, 1, isSL2_one, isSL2_one, 1, rfl, rfl, mkG_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, x₂, hx₁, hx₂, z₁, h₁, h₂, rfl⟩ ⟨y₁, y₂, hy₁, hy₂, z₂, k₁, k₂, rfl⟩
    refine ⟨_, _, isSL2_mul hx₁ hy₁, isSL2_mul hx₂ hy₂, z₁ * z₂, ?_, ?_,
      mkG_mul hx₁ hx₂ hy₁ hy₂ z₁ z₂⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, k₁, k₂]
  inv_mem' := by
    rintro _ ⟨x₁, x₂, hx₁, hx₂, z, h₁, h₂, rfl⟩
    refine ⟨_, _, isSL2_inv2 hx₁, isSL2_inv2 hx₂, z⁻¹, ?_, ?_, mkG_inv hx₁ hx₂ z⟩ <;>
      simp [inv2, m2, h₁, h₂]

def groupH0 : Subgroup GL6 where
  carrier := {g | ∃ (x₁ x₂ : Mat2) (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂),
    IsDiag2 x₁ ∧ IsDiag2 x₂ ∧ g = mkG x₁ x₂ hx₁ hx₂ 1}
  one_mem' := ⟨1, 1, isSL2_one, isSL2_one, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, mkG_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, x₂, hx₁, hx₂, d₁, d₂, rfl⟩ ⟨y₁, y₂, hy₁, hy₂, e₁, e₂, rfl⟩
    refine ⟨_, _, isSL2_mul hx₁ hy₁, isSL2_mul hx₂ hy₂, ?_, ?_,
      (mkG_mul hx₁ hx₂ hy₁ hy₂ 1 1).trans (by simp)⟩
    · constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, d₁.1, d₁.2, e₁.1, e₁.2]
    · constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, d₂.1, d₂.2, e₂.1, e₂.2]
  inv_mem' := by
    rintro _ ⟨x₁, x₂, hx₁, hx₂, d₁, d₂, rfl⟩
    refine ⟨_, _, isSL2_inv2 hx₁, isSL2_inv2 hx₂, ?_, ?_,
      (mkG_inv hx₁ hx₂ 1).trans (by simp)⟩
    · exact ⟨by simp [inv2, m2, d₁.1], by simp [inv2, m2, d₁.2]⟩
    · exact ⟨by simp [inv2, m2, d₂.1], by simp [inv2, m2, d₂.2]⟩

def groupH : Subgroup GL6 where
  carrier := {g | ∃ (x₁ x₂ : Mat2) (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ),
    ((z = 1 ∧ IsDiag2 x₁ ∧ IsDiag2 x₂) ∨ (z = -1 ∧ IsAnti2 x₁ ∧ IsAnti2 x₂)) ∧
    g = mkG x₁ x₂ hx₁ hx₂ z}
  one_mem' := ⟨1, 1, isSL2_one, isSL2_one, 1, Or.inl ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, mkG_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, x₂, hx₁, hx₂, z₁, h₁, rfl⟩ ⟨y₁, y₂, hy₁, hy₂, z₂, h₂, rfl⟩
    refine ⟨_, _, isSL2_mul hx₁ hy₁, isSL2_mul hx₂ hy₂, z₁ * z₂, ?_,
      mkG_mul hx₁ hx₂ hy₁ hy₂ z₁ z₂⟩
    rcases h₁ with ⟨rfl, d₁, d₂⟩ | ⟨rfl, a₁, a₂⟩ <;>
      rcases h₂ with ⟨rfl, e₁, e₂⟩ | ⟨rfl, b₁, b₂⟩
    · refine Or.inl ⟨by simp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, d₁.1, d₁.2, d₂.1, d₂.2, e₁.1, e₁.2, e₂.1, e₂.2]
    · refine Or.inr ⟨by simp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, d₁.1, d₁.2, d₂.1, d₂.2, b₁.1, b₁.2, b₂.1, b₂.2]
    · refine Or.inr ⟨by simp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a₁.1, a₁.2, a₂.1, a₂.2, e₁.1, e₁.2, e₂.1, e₂.2]
    · refine Or.inl ⟨by ext; simp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a₁.1, a₁.2, a₂.1, a₂.2, b₁.1, b₁.2, b₂.1, b₂.2]
  inv_mem' := by
    rintro _ ⟨x₁, x₂, hx₁, hx₂, z, hz, rfl⟩
    refine ⟨_, _, isSL2_inv2 hx₁, isSL2_inv2 hx₂, z⁻¹, ?_, mkG_inv hx₁ hx₂ z⟩
    rcases hz with ⟨rfl, d₁, d₂⟩ | ⟨rfl, a₁, a₂⟩
    · exact Or.inl ⟨by simp, ⟨by simp [inv2, m2, d₁.1], by simp [inv2, m2, d₁.2]⟩,
        ⟨by simp [inv2, m2, d₂.1], by simp [inv2, m2, d₂.2]⟩⟩
    · exact Or.inr ⟨by ext; simp, ⟨by simp [inv2, m2, a₁.2], by simp [inv2, m2, a₁.1]⟩,
        ⟨by simp [inv2, m2, a₂.2], by simp [inv2, m2, a₂.1]⟩⟩

noncomputable def hStar : GL6 := mkG w2 w2 isSL2_w2 isSL2_w2 (-1)

noncomputable def g0 : GL6 := mkG u0 u0 isSL2_u0 isSL2_u0 1

/-- Defining `ℝ`-polynomials of `G ≤ GL_6(ℂ)`. -/
noncomputable def polysG : Set (MvPolynomial (Fin 6 × Fin 6) ℝ) :=
  let v : Fin 6 → Fin 6 → MvPolynomial (Fin 6 × Fin 6) ℝ := fun i j => X (i, j)
  {p | ∃ (i j : Fin 6), ((i.1 < 4 ∧ 4 ≤ j.1) ∨ (4 ≤ i.1 ∧ j.1 < 4)) ∧ p = v i j} ∪
  {v 2 2 - v 0 0, v 2 3 - v 0 1, v 3 2 - v 1 0, v 3 3 - v 1 1,
   v 0 2 + v 2 0, v 0 3 + v 2 1, v 1 2 + v 3 0, v 1 3 + v 3 1,
   (v 0 0 * v 1 1 - v 2 0 * v 3 1) - (v 0 1 * v 1 0 - v 2 1 * v 3 0) - 1,
   (v 0 0 * v 3 1 + v 2 0 * v 1 1) - (v 0 1 * v 3 0 + v 2 1 * v 1 0),
   v 4 5, v 5 4, v 4 4 * v 5 5 - 1}

private lemma groupG_eq_zeroLocus : (groupG : Set GL6) = glZeroLocus ℝ ℂ polysG := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  ext g
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩ p hp
    rcases hp with ⟨i, j, hij, rfl⟩ | hp
    · simp only [aeval_X]
      fin_cases i <;> fin_cases j <;> simp_all [mkG, rawMat]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      any_goals (simp [mkG, rawMat]; try ring)
      · have h1 := hx₁; have h2 := hx₂; rw [IsSL2] at h1 h2
        linear_combination -((x₁ 0 0 - x₂ 0 0) * (x₁ 1 1 - x₂ 1 1) -
          (x₁ 0 1 - x₂ 0 1) * (x₁ 1 0 - x₂ 1 0)) / 4 * hI + (h1 + h2) / 2
      · have h1 := hx₁; have h2 := hx₂; rw [IsSL2] at h1 h2
        linear_combination -Complex.I * (h1 - h2) / 2
  · intro hg
    have cross : ∀ (i j : Fin 6), ((i.1 < 4 ∧ 4 ≤ j.1) ∨ (4 ≤ i.1 ∧ j.1 < 4)) → g.1 i j = 0 :=
      fun i j h => by simpa using hg (X (i, j)) (Or.inl ⟨i, j, h, rfl⟩)
    let ev : MvPolynomial (Fin 6 × Fin 6) ℝ →ₐ[ℝ] ℂ :=
      aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2)
    have m0 : ∀ {p : MvPolynomial (Fin 6 × Fin 6) ℝ} {S : Set (MvPolynomial (Fin 6 × Fin 6) ℝ)},
        (∀ q ∈ insert p S, ev q = 0) → ev p = 0 ∧ (∀ q ∈ S, ev q = 0) :=
      fun h => ⟨h _ (Set.mem_insert _ _), fun q hq => h q (Set.mem_insert_of_mem _ hq)⟩
    have r0 : ∀ q ∈ _root_.id _, ev q = 0 := fun q hq => hg q (Or.inr hq)
    rcases m0 r0 with ⟨h1, r1⟩; rcases m0 r1 with ⟨h2, r2⟩
    rcases m0 r2 with ⟨h3, r3⟩; rcases m0 r3 with ⟨h4, r4⟩
    rcases m0 r4 with ⟨h5, r5⟩; rcases m0 r5 with ⟨h6, r6⟩
    rcases m0 r6 with ⟨h7, r7⟩; rcases m0 r7 with ⟨h8, r8⟩
    rcases m0 r8 with ⟨h9, r9⟩; rcases m0 r9 with ⟨h10, r10⟩
    rcases m0 r10 with ⟨h11, r11⟩; rcases m0 r11 with ⟨h12, r12⟩
    have h13 : ev ((X (4, 4) : MvPolynomial (Fin 6 × Fin 6) ℝ) * X (5, 5) - 1) = 0 := r12 _ rfl
    have e22 : g.1 2 2 = g.1 0 0 := sub_eq_zero.mp (by simpa [ev] using h1)
    have e23 : g.1 2 3 = g.1 0 1 := sub_eq_zero.mp (by simpa [ev] using h2)
    have e32 : g.1 3 2 = g.1 1 0 := sub_eq_zero.mp (by simpa [ev] using h3)
    have e33 : g.1 3 3 = g.1 1 1 := sub_eq_zero.mp (by simpa [ev] using h4)
    have e02 : g.1 0 2 = -g.1 2 0 := eq_neg_of_add_eq_zero_left (by simpa [ev] using h5)
    have e03 : g.1 0 3 = -g.1 2 1 := eq_neg_of_add_eq_zero_left (by simpa [ev] using h6)
    have e12 : g.1 1 2 = -g.1 3 0 := eq_neg_of_add_eq_zero_left (by simpa [ev] using h7)
    have e13 : g.1 1 3 = -g.1 3 1 := eq_neg_of_add_eq_zero_left (by simpa [ev] using h8)
    have edetR : (g.1 0 0 * g.1 1 1 - g.1 2 0 * g.1 3 1) -
        (g.1 0 1 * g.1 1 0 - g.1 2 1 * g.1 3 0) = 1 :=
      sub_eq_zero.mp (by simpa [ev] using h9)
    have edetI : (g.1 0 0 * g.1 3 1 + g.1 2 0 * g.1 1 1) -
        (g.1 0 1 * g.1 3 0 + g.1 2 1 * g.1 1 0) = 0 := by simpa [ev] using h10
    have e45 : g.1 4 5 = 0 := by simpa [ev] using h11
    have e54 : g.1 5 4 = 0 := by simpa [ev] using h12
    have e44 : g.1 4 4 * g.1 5 5 = 1 := sub_eq_zero.mp (by simpa [ev] using h13)
    let x₁ := proj1 g.1
    let x₂ := proj2 g.1
    have hx₁ : IsSL2 x₁ := by
      change (g.1 0 0 + Complex.I * g.1 2 0) * (g.1 1 1 + Complex.I * g.1 3 1) -
        (g.1 0 1 + Complex.I * g.1 2 1) * (g.1 1 0 + Complex.I * g.1 3 0) = 1
      have : (g.1 0 0 + Complex.I * g.1 2 0) * (g.1 1 1 + Complex.I * g.1 3 1) -
          (g.1 0 1 + Complex.I * g.1 2 1) * (g.1 1 0 + Complex.I * g.1 3 0) =
          ((g.1 0 0 * g.1 1 1 - g.1 2 0 * g.1 3 1) - (g.1 0 1 * g.1 1 0 - g.1 2 1 * g.1 3 0)) +
          Complex.I * ((g.1 0 0 * g.1 3 1 + g.1 2 0 * g.1 1 1) -
            (g.1 0 1 * g.1 3 0 + g.1 2 1 * g.1 1 0)) := by ring_nf; simp [hI]; ring
      rw [this, edetR, edetI, mul_zero, add_zero]
    have hx₂ : IsSL2 x₂ := by
      change (g.1 0 0 - Complex.I * g.1 2 0) * (g.1 1 1 - Complex.I * g.1 3 1) -
        (g.1 0 1 - Complex.I * g.1 2 1) * (g.1 1 0 - Complex.I * g.1 3 0) = 1
      have : (g.1 0 0 - Complex.I * g.1 2 0) * (g.1 1 1 - Complex.I * g.1 3 1) -
          (g.1 0 1 - Complex.I * g.1 2 1) * (g.1 1 0 - Complex.I * g.1 3 0) =
          ((g.1 0 0 * g.1 1 1 - g.1 2 0 * g.1 3 1) - (g.1 0 1 * g.1 1 0 - g.1 2 1 * g.1 3 0)) -
          Complex.I * ((g.1 0 0 * g.1 3 1 + g.1 2 0 * g.1 1 1) -
            (g.1 0 1 * g.1 3 0 + g.1 2 1 * g.1 1 0)) := by ring_nf; simp [hI]; ring
      rw [this, edetR, edetI, mul_zero, sub_zero]
    let z : ℂˣ := ⟨g.1 4 4, g.1 5 5, e44, mul_comm (g.1 4 4) (g.1 5 5) ▸ e44⟩
    have _ := hI0
    refine ⟨x₁, x₂, hx₁, hx₂, z, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [mkG, rawMat, x₁, x₂, z, proj1, proj2, Fin.isValue]
    any_goals (ring_nf; simp [hI]; try assumption; try rfl)
    all_goals exact cross _ _ (by simp)

private lemma isDefinedOver_G : IsGLDefinedOver ℝ ℂ (groupG : Set GL6) :=
  ⟨polysG, groupG_eq_zeroLocus⟩

private lemma isDefinedOver_B : IsGLDefinedOver ℝ ℂ (groupB : Set GL6) := by
  refine ⟨polysG ∪ {X (1, 0), X (3, 0)}, ?_⟩
  ext g
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, z, h₁, h₂, rfl⟩ p (hp | hp)
    · exact (groupG_eq_zeroLocus ▸ (show mkG x₁ x₂ hx₁ hx₂ z ∈ (groupG : Set GL6) from
        ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩)) p hp
    · rcases hp with rfl | rfl <;> simp [mkG, rawMat, h₁, h₂]
  · intro hg
    have hgG : g ∈ groupG := by
      rw [← SetLike.mem_coe, groupG_eq_zeroLocus]
      exact fun p hp => hg p (Or.inl hp)
    rcases hgG with ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    have h10 : rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 1 0 = 0 := by
      simpa [mkG] using hg (X (1, 0)) (Or.inr (Or.inl rfl))
    have h30 : rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 3 0 = 0 := by
      simpa [mkG] using hg (X (3, 0)) (Or.inr (Or.inr rfl))
    have hx₁0 : x₁ 1 0 = 0 := by
      rw [← proj1_rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ)]; dsimp [proj1]; simp_all
    have hx₂0 : x₂ 1 0 = 0 := by
      rw [← proj2_rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ)]; dsimp [proj2]; simp_all
    have _ := hI
    exact ⟨x₁, x₂, hx₁, hx₂, z, hx₁0, hx₂0, rfl⟩

private lemma isDefinedOver_H0 : IsGLDefinedOver ℝ ℂ (groupH0 : Set GL6) := by
  let p44 : MvPolynomial (Fin 6 × Fin 6) ℝ := X (4, 4) - 1
  refine ⟨polysG ∪ {X (0, 1), X (2, 1), X (1, 0), X (3, 0), p44}, ?_⟩
  ext g
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, d₁, d₂, rfl⟩ p (hp | hp)
    · exact (groupG_eq_zeroLocus ▸ (show mkG x₁ x₂ hx₁ hx₂ 1 ∈ (groupG : Set GL6) from
        ⟨x₁, x₂, hx₁, hx₂, 1, rfl⟩)) p hp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [p44, mkG, rawMat, d₁.1, d₁.2, d₂.1, d₂.2]
  · intro hg
    have hgG : g ∈ groupG := by
      rw [← SetLike.mem_coe, groupG_eq_zeroLocus]
      exact fun p hp => hg p (Or.inl hp)
    rcases hgG with ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    have h01 : rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 0 1 = 0 := by
      simpa [mkG] using hg (X (0, 1)) (Or.inr (by simp))
    have h21 : rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 2 1 = 0 := by
      simpa [mkG] using hg (X (2, 1)) (Or.inr (by simp))
    have h10 : rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 1 0 = 0 := by
      simpa [mkG] using hg (X (1, 0)) (Or.inr (by simp))
    have h30 : rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 3 0 = 0 := by
      simpa [mkG] using hg (X (3, 0)) (Or.inr (by simp))
    have hz : z = 1 := Units.ext (sub_eq_zero.mp (by
      simpa [p44, mkG, rawMat] using hg p44 (Or.inr (by simp))))
    subst hz
    refine ⟨x₁, x₂, hx₁, hx₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩
    · rw [← proj1_rawMat x₁ x₂ (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ)]
      dsimp [proj1]; simp_all
    · rw [← proj1_rawMat x₁ x₂ (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ)]
      dsimp [proj1]; simp_all
    · rw [← proj2_rawMat x₁ x₂ (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ)]
      dsimp [proj2]; simp_all
    · rw [← proj2_rawMat x₁ x₂ (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ)]
      dsimp [proj2]; simp_all

private lemma isDefinedOver_H : IsGLDefinedOver ℝ ℂ (groupH : Set GL6) := by
  let extra : Set (MvPolynomial (Fin 6 × Fin 6) ℝ) :=
    {(X (4, 4) - 1) * (X (4, 4) + 1),
     (X (4, 4) + 1) * X (0, 1), (X (4, 4) + 1) * X (2, 1),
     (X (4, 4) + 1) * X (1, 0), (X (4, 4) + 1) * X (3, 0),
     (X (4, 4) - 1) * X (0, 0), (X (4, 4) - 1) * X (2, 0),
     (X (4, 4) - 1) * X (1, 1), (X (4, 4) - 1) * X (3, 1)}
  refine ⟨polysG ∪ extra, ?_⟩
  ext g
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, z, hz, rfl⟩ p (hp | hp)
    · exact (groupG_eq_zeroLocus ▸ (show mkG x₁ x₂ hx₁ hx₂ z ∈ (groupG : Set GL6) from
        ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩)) p hp
    · simp only [extra, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hz with ⟨rfl, d₁, d₂⟩ | ⟨rfl, a₁, a₂⟩
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [mkG, rawMat, d₁.1, d₁.2, d₂.1, d₂.2]
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [mkG, rawMat, a₁.1, a₁.2, a₂.1, a₂.2]
  · intro hg
    have hgG : g ∈ groupG := by
      rw [← SetLike.mem_coe, groupG_eq_zeroLocus]
      exact fun p hp => hg p (Or.inl hp)
    rcases hgG with ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    have memE : ∀ p ∈ extra,
        aeval (fun ij : Fin 6 × Fin 6 => (mkG x₁ x₂ hx₁ hx₂ z).1 ij.1 ij.2) p = 0 :=
      fun p hp => hg p (Or.inr hp)
    have hzpm : ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 := by
      simpa [mkG, rawMat] using memE _ (Set.mem_insert _ _)
    rcases mul_eq_zero.mp hzpm with hz1 | hz2
    · have hz : z = 1 := Units.ext (sub_eq_zero.mp hz1)
      subst hz
      have h2 : ((1 : ℂ) + 1) ≠ 0 := by norm_num
      have get0 : ∀ i j : Fin 6, (X (4, 4) + 1) * X (i, j) ∈ extra →
          rawMat x₁ x₂ (1 : ℂ) (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) i j = 0 := fun i j hm =>
        mul_left_cancel₀ h2 (by simpa [mkG, rawMat] using memE _ hm)
      have h01 := get0 0 1 (by simp [extra]); have h21 := get0 2 1 (by simp [extra])
      have h10 := get0 1 0 (by simp [extra]); have h30 := get0 3 0 (by simp [extra])
      refine ⟨x₁, x₂, hx₁, hx₂, 1, Or.inl ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
      · rw [← proj1_rawMat x₁ x₂ (1 : ℂ) (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj1]; simp_all
      · rw [← proj1_rawMat x₁ x₂ (1 : ℂ) (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj1]; simp_all
      · rw [← proj2_rawMat x₁ x₂ (1 : ℂ) (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj2]; simp_all
      · rw [← proj2_rawMat x₁ x₂ (1 : ℂ) (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj2]; simp_all
    · have hz : z = -1 := Units.ext (eq_neg_of_add_eq_zero_left hz2)
      subst hz
      have h2 : ((-1 : ℂ) - 1) ≠ 0 := by norm_num
      have get0 : ∀ i j : Fin 6, (X (4, 4) - 1) * X (i, j) ∈ extra →
          rawMat x₁ x₂ ((-1 : ℂˣ) : ℂ) (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) i j = 0 := fun i j hm =>
        mul_left_cancel₀ h2 (by simpa [mkG, rawMat] using memE _ hm)
      have h00 := get0 0 0 (by simp [extra]); have h20 := get0 2 0 (by simp [extra])
      have h11 := get0 1 1 (by simp [extra]); have h31 := get0 3 1 (by simp [extra])
      refine ⟨x₁, x₂, hx₁, hx₂, -1, Or.inr ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
      · rw [← proj1_rawMat x₁ x₂ ((-1 : ℂˣ) : ℂ) (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj1]; simp_all
      · rw [← proj1_rawMat x₁ x₂ ((-1 : ℂˣ) : ℂ) (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj1]; simp_all
      · rw [← proj2_rawMat x₁ x₂ ((-1 : ℂˣ) : ℂ) (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj2]; simp_all
      · rw [← proj2_rawMat x₁ x₂ ((-1 : ℂˣ) : ℂ) (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)]
        dsimp [proj2]; simp_all

private lemma isClosed_of_definedOver {S : Set GL6} (h : IsGLDefinedOver ℝ ℂ S) :
    IsGLZariskiClosed ℂ S := by
  rcases h with ⟨P, rfl⟩
  refine ⟨MvPolynomial.map (algebraMap ℝ ℂ) '' P, ?_⟩
  ext g
  simp only [glZeroLocus, Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall_congr' fun p => by rw [MvPolynomial.aeval_map_algebraMap]

private lemma galActGL_mem_of_definedOver {S : Set GL6} (h : IsGLDefinedOver ℝ ℂ S)
    (σ : ℂ ≃ₐ[ℝ] ℂ) {g : GL6} (hg : g ∈ S) : galActGL σ g ∈ S := by
  rcases h with ⟨P, rfl⟩
  intro p hp
  have heq : aeval (fun ij : Fin 6 × Fin 6 => (galActGL σ g).1 ij.1 ij.2) p =
      σ (aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) p) := by
    exact (AlgHom.congr_fun (MvPolynomial.comp_aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) σ.toAlgHom) p).symm
  rw [heq, hg p hp, map_zero]

/-! ### Part 3: Zariski Irreducibility and Connectedness of `G, B, H₀` -/

/-- A subset `S ⊆ GL_6(ℂ)` is Zariski-irreducible if `S ⊆ Z₁ ∪ Z₂` (`Zᵢ` closed) implies
`S ⊆ Z₁ ∨ S ⊆ Z₂`. Every Zariski-irreducible subset is Zariski-connected. -/
def IsGLIrreducible (S : Set GL6) : Prop :=
  ∀ Z₁ Z₂ : Set GL6, IsGLZariskiClosed ℂ Z₁ → IsGLZariskiClosed ℂ Z₂ →
    S ⊆ Z₁ ∪ Z₂ → S ⊆ Z₁ ∨ S ⊆ Z₂

private lemma IsGLIrreducible.connected {S : Set GL6} (h : IsGLIrreducible S) :
    IsZariskiConnected ℂ S := fun Z₁ Z₂ h₁ h₂ hsub _ => h Z₁ Z₂ h₁ h₂ hsub

/-- A closed set containing `f t` for all `t ∈ ℂˣ` preserves that property under polynomial
specialization: if `M : ℂ → Matrix (Fin 6) (Fin 6) ℂ` has entries `t ↦ (P i j).eval t / t^m`, then
a polynomial vanishing on `M t` for all `t ≠ 0` is identically zero. -/
private lemma poly_eq_zero_of_eval_ne_zero {P : Polynomial ℂ} (h : ∀ t : ℂ, t ≠ 0 → P.eval t = 0) :
    P = 0 := by
  by_contra hne
  have hfin : ({t : ℂ | t ≠ 0} : Set ℂ).Finite :=
    (P.roots.toFinset.finite_toSet).subset fun t ht =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (h t ht))
  have hinf : ({t : ℂ | t ≠ 0} : Set ℂ).Infinite := by
    convert Set.infinite_univ.diff (Set.finite_singleton (0 : ℂ)); ext t; simp
  exact hinf hfin

private lemma closed_curve_union {Z₁ Z₂ : Set GL6} (h₁ : IsGLZariskiClosed ℂ Z₁)
    (h₂ : IsGLZariskiClosed ℂ Z₂) (γ : ℂ → GL6)
    (hpoly : ∃ (E : Fin 6 → Fin 6 → Polynomial ℂ) (m : ℕ),
      ∀ t : ℂ, t ≠ 0 → ∀ i j, (γ t).1 i j * t ^ m = (E i j).eval t)
    (hsub : ∀ t : ℂ, t ≠ 0 → γ t ∈ Z₁ ∪ Z₂) :
    (∀ t : ℂ, t ≠ 0 → γ t ∈ Z₁) ∨ (∀ t : ℂ, t ≠ 0 → γ t ∈ Z₂) := by
  by_contra hnot
  push_neg at hnot
  rcases h₁ with ⟨P₁, rfl⟩; rcases h₂ with ⟨P₂, rfl⟩
  rcases hnot with ⟨⟨t₁, ht₁, hn₁⟩, ⟨t₂, ht₂, hn₂⟩⟩
  simp only [glZeroLocus, Set.mem_setOf_eq, not_forall] at hn₁ hn₂
  rcases hn₁ with ⟨p₁, hp₁, hne₁⟩; rcases hn₂ with ⟨p₂, hp₂, hne₂⟩
  rcases hpoly with ⟨E, m, hE⟩
  -- For any `p`, `p(γ t) * t^(m * p.totalDegree)` is a polynomial `Q_p(t)`!
  have mkPoly : ∀ p : MvPolynomial (Fin 6 × Fin 6) ℂ, ∃ (Q : Polynomial ℂ) (N : ℕ),
      ∀ t : ℂ, t ≠ 0 → aeval (fun ij : Fin 6 × Fin 6 => (γ t).1 ij.1 ij.2) p * t ^ N = Q.eval t := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c, 0, fun _ _ => by simp⟩
    | add q₁ q₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨Q₁, N₁, hQ₁⟩; rcases ih₂ with ⟨Q₂, N₂, hQ₂⟩
      refine ⟨Q₁ * Polynomial.X ^ N₂ + Q₂ * Polynomial.X ^ N₁, N₁ + N₂, fun t ht => ?_⟩
      have e1 : aeval (fun ij : Fin 6 × Fin 6 => (γ t).1 ij.1 ij.2) q₁ * t ^ (N₁ + N₂) =
          Q₁.eval t * t ^ N₂ := by rw [pow_add, ← mul_assoc, hQ₁ t ht]
      have e2 : aeval (fun ij : Fin 6 × Fin 6 => (γ t).1 ij.1 ij.2) q₂ * t ^ (N₁ + N₂) =
          Q₂.eval t * t ^ N₁ := by rw [pow_add, mul_comm (t ^ N₁), ← mul_assoc, hQ₂ t ht]
      rw [map_add, add_mul, e1, e2]; simp
    | mul_X q ij ih =>
      rcases ih with ⟨Q, N, hQ⟩
      refine ⟨Q * E ij.1 ij.2, N + m, fun t ht => ?_⟩
      rw [map_mul, aeval_X, pow_add, mul_mul_mul_comm, hQ t ht, hE t ht, Polynomial.eval_mul]
  obtain ⟨Q₁, N₁, hQ₁⟩ := mkPoly p₁
  obtain ⟨Q₂, N₂, hQ₂⟩ := mkPoly p₂
  have hprod : Q₁ * Q₂ = 0 := poly_eq_zero_of_eval_ne_zero fun t ht => by
    rw [Polynomial.eval_mul, ← hQ₁ t ht, ← hQ₂ t ht]
    rcases hsub t ht with h | h
    · rw [h p₁ hp₁, zero_mul, zero_mul]
    · rw [h p₂ hp₂, zero_mul, mul_zero]
  rcases mul_eq_zero.mp hprod with h0 | h0
  · exact hne₁ (mul_right_cancel₀ (pow_ne_zero N₁ ht₁)
      (by rw [hQ₁ t₁ ht₁, h0, Polynomial.eval_zero, zero_mul]))
  · exact hne₂ (mul_right_cancel₀ (pow_ne_zero N₂ ht₂)
      (by rw [hQ₂ t₂ ht₂, h0, Polynomial.eval_zero, zero_mul]))

private lemma eval_aeval_poly (E : Fin 6 → Fin 6 → Polynomial ℂ) (M : Matrix (Fin 6) (Fin 6) ℂ)
    (t : ℂ) (hE : ∀ i j, M i j = (E i j).eval t) (q : MvPolynomial (Fin 6 × Fin 6) ℂ) :
    aeval (fun ij : Fin 6 × Fin 6 => M ij.1 ij.2) q =
      (aeval (fun ij : Fin 6 × Fin 6 => E ij.1 ij.2) q).eval t := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
  | mul_X a ij ha => rw [map_mul, map_mul, Polynomial.eval_mul, aeval_X, aeval_X, ha, hE]

private lemma closed_poly_limit {Z : Set GL6} (hZ : IsGLZariskiClosed ℂ Z) (γ : ℂ → GL6)
    (hpoly : ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j, (γ t).1 i j = (E i j).eval t)
    (hmem : ∀ t : ℂ, t ≠ 0 → γ t ∈ Z) : γ 0 ∈ Z := by
  rcases hZ with ⟨P, rfl⟩; rcases hpoly with ⟨E, hE⟩
  intro p hp
  let Q : Polynomial ℂ := aeval (fun ij : Fin 6 × Fin 6 => E ij.1 ij.2) p
  have hev : ∀ t : ℂ, Q.eval t = aeval (fun ij : Fin 6 × Fin 6 => (γ t).1 ij.1 ij.2) p := fun t => by
    simp only [Q]
    exact (eval_aeval_poly E (γ t).1 t (hE t) p).symm
  have hQ0 : Q = 0 := poly_eq_zero_of_eval_ne_zero fun t ht => (hev t).trans (hmem t ht p hp)
  rw [← hev 0, hQ0, Polynomial.eval_zero]

private lemma isClosed_iInter {ι : Type*} (Z : ι → Set GL6)
    (hZ : ∀ i, IsGLZariskiClosed ℂ (Z i)) : IsGLZariskiClosed ℂ (⋂ i, Z i) := by
  choose P hP using hZ
  refine ⟨⋃ i, P i, ?_⟩
  ext g
  simp only [Set.mem_iInter, glZeroLocus, Set.mem_setOf_eq, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h p i hp => (hP i ▸ h i) p hp, fun h i => (hP i).symm ▸ fun p hp => h p i hp⟩

private lemma isClosed_mulRight {Z : Set GL6} (hZ : IsGLZariskiClosed ℂ Z) (x : GL6) :
    IsGLZariskiClosed ℂ {g | g * x ∈ Z} := by
  rcases hZ with ⟨P, rfl⟩
  let sub : Fin 6 × Fin 6 → MvPolynomial (Fin 6 × Fin 6) ℂ := fun ij =>
    ∑ k : Fin 6, X (ij.1, k) * C (x.1 k ij.2)
  refine ⟨(aeval sub) '' P, ?_⟩
  ext g
  simp only [glZeroLocus, Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall_congr' fun p => ?_
  have heq : aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) (aeval sub p) =
      aeval (fun ij : Fin 6 × Fin 6 => (g * x).1 ij.1 ij.2) p := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1; ext ij; simp [sub, Matrix.mul_apply]
  rw [heq]

private lemma irred_mul {S T : Set GL6} (hS : IsGLIrreducible S) (hT : IsGLIrreducible T) :
    IsGLIrreducible {g | ∃ a ∈ S, ∃ b ∈ T, g = a * b} := by
  intro Z₁ Z₂ h₁ h₂ hsub
  let W₁ : Set GL6 := ⋂ b : T, {a | a * b.1 ∈ Z₁}
  let W₂ : Set GL6 := ⋂ b : T, {a | a * b.1 ∈ Z₂}
  have hW₁ : IsGLZariskiClosed ℂ W₁ := isClosed_iInter _ fun b => isClosed_mulRight h₁ b.1
  have hW₂ : IsGLZariskiClosed ℂ W₂ := isClosed_iInter _ fun b => isClosed_mulRight h₂ b.1
  have hSW : S ⊆ W₁ ∪ W₂ := fun a ha => by
    let Y₁ : Set GL6 := {b | a * b ∈ Z₁}
    let Y₂ : Set GL6 := {b | a * b ∈ Z₂}
    have hlin : ∀ Z, IsGLZariskiClosed ℂ Z → IsGLZariskiClosed ℂ {b : GL6 | a * b ∈ Z} := by
      rintro _ ⟨P, rfl⟩
      let sub : Fin 6 × Fin 6 → MvPolynomial (Fin 6 × Fin 6) ℂ := fun ij =>
        ∑ k : Fin 6, C (a.1 ij.1 k) * X (k, ij.2)
      refine ⟨(aeval sub) '' P, ?_⟩
      ext b
      simp only [glZeroLocus, Set.mem_setOf_eq, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine forall_congr' fun p => ?_
      have : aeval (fun ij : Fin 6 × Fin 6 => b.1 ij.1 ij.2) (aeval sub p) =
          aeval (fun ij : Fin 6 × Fin 6 => (a * b).1 ij.1 ij.2) p := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        congr 1; ext ij; simp [sub, Matrix.mul_apply]
      rw [this]
    rcases hT Y₁ Y₂ (hlin Z₁ h₁) (hlin Z₂ h₂) (fun b hb => hsub ⟨a, ha, b, hb, rfl⟩) with hL | hR
    · exact Or.inl (Set.mem_iInter.mpr fun b => hL b.2)
    · exact Or.inr (Set.mem_iInter.mpr fun b => hR b.2)
  rcases hS W₁ W₂ hW₁ hW₂ hSW with hL | hR
  · left; rintro _ ⟨a, ha, b, hb, rfl⟩; exact Set.mem_iInter.mp (hL ha) ⟨b, hb⟩
  · right; rintro _ ⟨a, ha, b, hb, rfl⟩; exact Set.mem_iInter.mp (hR ha) ⟨b, hb⟩

private lemma irred_units_curve (γ : ℂˣ → GL6)
    (hpoly : ∃ (E : Fin 6 → Fin 6 → Polynomial ℂ) (m : ℕ),
      ∀ (t : ℂ) (ht : t ≠ 0) (i j : Fin 6), (γ (Units.mk0 t ht)).1 i j * t ^ m = (E i j).eval t) :
    IsGLIrreducible (Set.range γ) := by
  intro Z₁ Z₂ h₁ h₂ hsub
  rcases hpoly with ⟨E, m, hE⟩
  let γ' : ℂ → GL6 := fun t => if ht : t ≠ 0 then γ (Units.mk0 t ht) else 1
  rcases closed_curve_union h₁ h₂ γ'
    ⟨E, m, fun t ht i j => by simp only [γ', dif_pos ht]; exact hE t ht i j⟩
    (fun t ht => by simp only [γ', dif_pos ht]; exact hsub ⟨Units.mk0 t ht, rfl⟩) with hL | hR
  · left; rintro _ ⟨u, rfl⟩; simpa [γ', u.ne_zero] using hL (u : ℂ) u.ne_zero
  · right; rintro _ ⟨u, rfl⟩; simpa [γ', u.ne_zero] using hR (u : ℂ) u.ne_zero

private lemma irred_affine_curve (γ : ℂ → GL6)
    (hpoly : ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j, (γ t).1 i j = (E i j).eval t) :
    IsGLIrreducible (Set.range γ) := by
  intro Z₁ Z₂ h₁ h₂ hsub
  rcases hpoly with ⟨E, hE⟩
  rcases closed_curve_union h₁ h₂ γ ⟨E, 0, fun t _ i j => by simp [hE t i j]⟩
    (fun t _ => hsub ⟨t, rfl⟩) with hL | hR
  · left; rintro _ ⟨t, rfl⟩
    by_cases ht : t = 0
    · subst ht; exact closed_poly_limit h₁ γ ⟨E, hE⟩ hL
    · exact hL t ht
  · right; rintro _ ⟨t, rfl⟩
    by_cases ht : t = 0
    · subst ht; exact closed_poly_limit h₂ γ ⟨E, hE⟩ hR
    · exact hR t ht

private lemma poly_rawMat1 (A : Fin 2 → Fin 2 → Polynomial ℂ) (m : ℕ)
    (x : ℂ → Mat2) (hx : ∀ t, t ≠ 0 → ∀ p q, x t p q * t ^ m = (A p q).eval t) :
    ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t, t ≠ 0 → ∀ i j,
      (rawMat (x t) 1 1 1) i j * t ^ m = (E i j).eval t := by
  let a : Fin 2 → Fin 2 → Polynomial ℂ := fun p q =>
    Polynomial.C (2 : ℂ)⁻¹ * (A p q + Polynomial.C ((1 : Mat2) p q) * Polynomial.X ^ m)
  let b : Fin 2 → Fin 2 → Polynomial ℂ := fun p q =>
    Polynomial.C (-Complex.I * (2 : ℂ)⁻¹) *
      (A p q - Polynomial.C ((1 : Mat2) p q) * Polynomial.X ^ m)
  refine ⟨fun i j => match i.1, j.1 with
    | 0, 0 => a 0 0 | 0, 1 => a 0 1 | 0, 2 => -b 0 0 | 0, 3 => -b 0 1
    | 1, 0 => a 1 0 | 1, 1 => a 1 1 | 1, 2 => -b 1 0 | 1, 3 => -b 1 1
    | 2, 0 => b 0 0 | 2, 1 => b 0 1 | 2, 2 => a 0 0  | 2, 3 => a 0 1
    | 3, 0 => b 1 0 | 3, 1 => b 1 1 | 3, 2 => a 1 0  | 3, 3 => a 1 1
    | 4, 4 => Polynomial.X ^ m | 5, 5 => Polynomial.X ^ m | _, _ => 0, fun t ht i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [rawMat, a, b, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero, ← hx t ht] <;> ring

private lemma poly_rawMat2 (A : Fin 2 → Fin 2 → Polynomial ℂ) (m : ℕ)
    (x : ℂ → Mat2) (hx : ∀ t, t ≠ 0 → ∀ p q, x t p q * t ^ m = (A p q).eval t) :
    ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t, t ≠ 0 → ∀ i j,
      (rawMat 1 (x t) 1 1) i j * t ^ m = (E i j).eval t := by
  let a : Fin 2 → Fin 2 → Polynomial ℂ := fun p q =>
    Polynomial.C (2 : ℂ)⁻¹ * (Polynomial.C ((1 : Mat2) p q) * Polynomial.X ^ m + A p q)
  let b : Fin 2 → Fin 2 → Polynomial ℂ := fun p q =>
    Polynomial.C (-Complex.I * (2 : ℂ)⁻¹) *
      (Polynomial.C ((1 : Mat2) p q) * Polynomial.X ^ m - A p q)
  refine ⟨fun i j => match i.1, j.1 with
    | 0, 0 => a 0 0 | 0, 1 => a 0 1 | 0, 2 => -b 0 0 | 0, 3 => -b 0 1
    | 1, 0 => a 1 0 | 1, 1 => a 1 1 | 1, 2 => -b 1 0 | 1, 3 => -b 1 1
    | 2, 0 => b 0 0 | 2, 1 => b 0 1 | 2, 2 => a 0 0  | 2, 3 => a 0 1
    | 3, 0 => b 1 0 | 3, 1 => b 1 1 | 3, 2 => a 1 0  | 3, 3 => a 1 1
    | 4, 4 => Polynomial.X ^ m | 5, 5 => Polynomial.X ^ m | _, _ => 0, fun t ht i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [rawMat, a, b, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero, ← hx t ht] <;> ring

private lemma irred_T1 :
    IsGLIrreducible (Set.range fun s : ℂˣ => mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1) := by
  apply irred_units_curve
  let A : Fin 2 → Fin 2 → Polynomial ℂ := !![Polynomial.X ^ 2, 0; 0, 1]
  obtain ⟨E, hE⟩ := poly_rawMat1 A 1
    (fun t => if ht : t ≠ 0 then diag2 (Units.mk0 t ht) else 0)
    (fun t ht p q => by
      fin_cases p <;> fin_cases q <;> simp [A, diag2, m2, ht, sq, inv_mul_cancel₀ ht])
  exact ⟨E, 1, fun t ht i j => by simpa [mkG, ht] using hE t ht i j⟩

private lemma irred_T2 :
    IsGLIrreducible (Set.range fun s : ℂˣ => mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1) := by
  apply irred_units_curve
  let A : Fin 2 → Fin 2 → Polynomial ℂ := !![Polynomial.X ^ 2, 0; 0, 1]
  obtain ⟨E, hE⟩ := poly_rawMat2 A 1
    (fun t => if ht : t ≠ 0 then diag2 (Units.mk0 t ht) else 0)
    (fun t ht p q => by
      fin_cases p <;> fin_cases q <;> simp [A, diag2, m2, ht, sq, inv_mul_cancel₀ ht])
  exact ⟨E, 1, fun t ht i j => by simpa [mkG, ht] using hE t ht i j⟩

private lemma irred_Gm :
    IsGLIrreducible (Set.range fun z : ℂˣ => mkG 1 1 isSL2_one isSL2_one z) := by
  apply irred_units_curve
  refine ⟨fun i j => match i.1, j.1 with
    | 0, 0 => Polynomial.X | 1, 1 => Polynomial.X | 2, 2 => Polynomial.X | 3, 3 => Polynomial.X
    | 4, 4 => Polynomial.X ^ 2 | 5, 5 => 1 | _, _ => 0, 1, fun t ht i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [mkG, rawMat, sq, inv_mul_cancel₀ ht]

private lemma poly_unipU1 :
    ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j,
      (mkG (unipU t) 1 (isSL2_unipU t) isSL2_one 1).1 i j = (E i j).eval t := by
  let c2 : Polynomial ℂ := Polynomial.C (2 : ℂ)⁻¹
  let ci : Polynomial ℂ := Polynomial.C (-Complex.I * (2 : ℂ)⁻¹)
  refine ⟨fun i j => match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1 | 5, 5 => 1
    | 0, 1 => c2 * Polynomial.X | 2, 3 => c2 * Polynomial.X
    | 2, 1 => ci * Polynomial.X | 0, 3 => -(ci * Polynomial.X)
    | _, _ => 0, fun t i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [mkG, rawMat, unipU, m2, c2, ci] <;> ring

private lemma poly_unipU2 :
    ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j,
      (mkG 1 (unipU t) isSL2_one (isSL2_unipU t) 1).1 i j = (E i j).eval t := by
  let c2 : Polynomial ℂ := Polynomial.C (2 : ℂ)⁻¹
  let ci : Polynomial ℂ := Polynomial.C (Complex.I * (2 : ℂ)⁻¹)
  refine ⟨fun i j => match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1 | 5, 5 => 1
    | 0, 1 => c2 * Polynomial.X | 2, 3 => c2 * Polynomial.X
    | 2, 1 => ci * Polynomial.X | 0, 3 => -(ci * Polynomial.X)
    | _, _ => 0, fun t i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [mkG, rawMat, unipU, m2, c2, ci] <;> ring

private lemma poly_unipL1 :
    ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j,
      (mkG (unipL t) 1 (isSL2_unipL t) isSL2_one 1).1 i j = (E i j).eval t := by
  let c2 : Polynomial ℂ := Polynomial.C (2 : ℂ)⁻¹
  let ci : Polynomial ℂ := Polynomial.C (-Complex.I * (2 : ℂ)⁻¹)
  refine ⟨fun i j => match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1 | 5, 5 => 1
    | 1, 0 => c2 * Polynomial.X | 3, 2 => c2 * Polynomial.X
    | 3, 0 => ci * Polynomial.X | 1, 2 => -(ci * Polynomial.X)
    | _, _ => 0, fun t i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [mkG, rawMat, unipL, m2, c2, ci] <;> ring

private lemma poly_unipL2 :
    ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j,
      (mkG 1 (unipL t) isSL2_one (isSL2_unipL t) 1).1 i j = (E i j).eval t := by
  let c2 : Polynomial ℂ := Polynomial.C (2 : ℂ)⁻¹
  let ci : Polynomial ℂ := Polynomial.C (Complex.I * (2 : ℂ)⁻¹)
  refine ⟨fun i j => match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1 | 5, 5 => 1
    | 1, 0 => c2 * Polynomial.X | 3, 2 => c2 * Polynomial.X
    | 3, 0 => ci * Polynomial.X | 1, 2 => -(ci * Polynomial.X)
    | _, _ => 0, fun t i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [mkG, rawMat, unipL, m2, c2, ci] <;> ring

private lemma sl2_cell_decomp {x : Mat2} (hx : IsSL2 x) (ha : x 0 0 ≠ 0) :
    ∃ (s : ℂˣ) (u v : ℂ), x = unipL u * diag2 s * unipU v := by
  refine ⟨Units.mk0 (x 0 0) ha, x 1 0 / x 0 0, x 0 1 / x 0 0, ?_⟩
  rw [IsSL2] at hx
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp [unipL, diag2, unipU, m2_mul, m2] <;> field_simp [ha]
  linear_combination hx

private lemma irred_SL1 :
    IsGLIrreducible {g | ∃ (x : Mat2) (hx : IsSL2 x), g = mkG x 1 hx isSL2_one 1} := by
  have hcell := irred_mul
    (irred_mul (irred_affine_curve _ poly_unipL1) irred_T1)
    (irred_affine_curve _ poly_unipU1)
  intro Z₁ Z₂ h₁ h₂ hsub
  have hcell_sub : ∀ Z : Set GL6, IsGLZariskiClosed ℂ Z →
      (∀ (s : ℂˣ) (u v : ℂ),
        mkG (unipL u) 1 (isSL2_unipL u) isSL2_one 1 *
          mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1 *
          mkG (unipU v) 1 (isSL2_unipU v) isSL2_one 1 ∈ Z) →
      ∀ (x : Mat2) (hx : IsSL2 x), mkG x 1 hx isSL2_one 1 ∈ Z := by
    intro Z hZ hall x hx
    have hne0 : ∀ (y : Mat2) (hy : IsSL2 y), y 0 0 ≠ 0 → mkG y 1 hy isSL2_one 1 ∈ Z := by
      intro y hy hya
      obtain ⟨s, u, v, rfl⟩ := sl2_cell_decomp hy hya
      simpa [mkG_mul] using hall s u v
    by_cases hxa : x 0 0 ≠ 0
    · exact hne0 x hx hxa
    · push_neg at hxa
      have hxc : x 1 0 ≠ 0 := fun h0 => by rw [IsSL2, hxa, h0] at hx; norm_num at hx
      let γ : ℂ → GL6 := fun t =>
        mkG (unipU t) 1 (isSL2_unipU t) isSL2_one 1 * mkG x 1 hx isSL2_one 1
      obtain ⟨EU, hEU⟩ := poly_unipU1
      have hγp : ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j, (γ t).1 i j = (E i j).eval t :=
        ⟨fun i j => ∑ k : Fin 6, EU i k * Polynomial.C ((mkG x 1 hx isSL2_one 1).1 k j),
          fun t i j => by simp [γ, Matrix.mul_apply, Polynomial.eval_finset_sum, hEU]⟩
      have h0 := closed_poly_limit hZ γ hγp fun t ht => by
        simp only [γ, mkG_mul, mul_one]
        apply hne0
        simp [unipU, m2, Matrix.mul_apply, Fin.sum_univ_two, hxa, ht, hxc]
      have hu0 : unipU 0 = 1 := mat2_ext rfl rfl rfl rfl
      have hγ0 : γ 0 = mkG x 1 hx isSL2_one 1 := by simp only [γ, hu0, mkG_one, one_mul]
      rwa [hγ0] at h0
  rcases hcell Z₁ Z₂ h₁ h₂ (by
    rintro _ ⟨_, ⟨_, ⟨u, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact hsub ⟨_, isSL2_mul (isSL2_mul (isSL2_unipL u) (isSL2_diag2 s)) (isSL2_unipU v),
      by simp [mkG_mul]⟩) with hL | hR
  · left; rintro _ ⟨x, hx, rfl⟩
    exact hcell_sub Z₁ h₁ (fun s u v => hL ⟨_, ⟨_, ⟨u, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, rfl⟩)
      x hx
  · right; rintro _ ⟨x, hx, rfl⟩
    exact hcell_sub Z₂ h₂ (fun s u v => hR ⟨_, ⟨_, ⟨u, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, rfl⟩)
      x hx

private lemma irred_SL2 :
    IsGLIrreducible {g | ∃ (x : Mat2) (hx : IsSL2 x), g = mkG 1 x isSL2_one hx 1} := by
  have hcell := irred_mul
    (irred_mul (irred_affine_curve _ poly_unipL2) irred_T2)
    (irred_affine_curve _ poly_unipU2)
  intro Z₁ Z₂ h₁ h₂ hsub
  have hcell_sub : ∀ Z : Set GL6, IsGLZariskiClosed ℂ Z →
      (∀ (s : ℂˣ) (u v : ℂ),
        mkG 1 (unipL u) isSL2_one (isSL2_unipL u) 1 *
          mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1 *
          mkG 1 (unipU v) isSL2_one (isSL2_unipU v) 1 ∈ Z) →
      ∀ (x : Mat2) (hx : IsSL2 x), mkG 1 x isSL2_one hx 1 ∈ Z := by
    intro Z hZ hall x hx
    have hne0 : ∀ (y : Mat2) (hy : IsSL2 y), y 0 0 ≠ 0 → mkG 1 y isSL2_one hy 1 ∈ Z := by
      intro y hy hya
      obtain ⟨s, u, v, rfl⟩ := sl2_cell_decomp hy hya
      simpa [mkG_mul] using hall s u v
    by_cases hxa : x 0 0 ≠ 0
    · exact hne0 x hx hxa
    · push_neg at hxa
      have hxc : x 1 0 ≠ 0 := fun h0 => by rw [IsSL2, hxa, h0] at hx; norm_num at hx
      let γ : ℂ → GL6 := fun t =>
        mkG 1 (unipU t) isSL2_one (isSL2_unipU t) 1 * mkG 1 x isSL2_one hx 1
      obtain ⟨EU, hEU⟩ := poly_unipU2
      have hγp : ∃ E : Fin 6 → Fin 6 → Polynomial ℂ, ∀ t i j, (γ t).1 i j = (E i j).eval t :=
        ⟨fun i j => ∑ k : Fin 6, EU i k * Polynomial.C ((mkG 1 x isSL2_one hx 1).1 k j),
          fun t i j => by simp [γ, Matrix.mul_apply, Polynomial.eval_finset_sum, hEU]⟩
      have h0 := closed_poly_limit hZ γ hγp fun t ht => by
        simp only [γ, mkG_mul, mul_one]
        apply hne0
        simp [unipU, m2, Matrix.mul_apply, Fin.sum_univ_two, hxa, ht, hxc]
      have hu0 : unipU 0 = 1 := mat2_ext rfl rfl rfl rfl
      have hγ0 : γ 0 = mkG 1 x isSL2_one hx 1 := by simp only [γ, hu0, mkG_one, one_mul]
      rwa [hγ0] at h0
  rcases hcell Z₁ Z₂ h₁ h₂ (by
    rintro _ ⟨_, ⟨_, ⟨u, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact hsub ⟨_, isSL2_mul (isSL2_mul (isSL2_unipL u) (isSL2_diag2 s)) (isSL2_unipU v),
      by simp [mkG_mul]⟩) with hL | hR
  · left; rintro _ ⟨x, hx, rfl⟩
    exact hcell_sub Z₁ h₁ (fun s u v => hL ⟨_, ⟨_, ⟨u, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, rfl⟩)
      x hx
  · right; rintro _ ⟨x, hx, rfl⟩
    exact hcell_sub Z₂ h₂ (fun s u v => hR ⟨_, ⟨_, ⟨u, rfl⟩, _, ⟨s, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, rfl⟩)
      x hx

private lemma irred_G : IsGLIrreducible (groupG : Set GL6) := by
  have heq : (groupG : Set GL6) = {g | ∃ a ∈ {g | ∃ b ∈ {g | ∃ x hx, g = mkG x 1 hx isSL2_one 1},
      ∃ c ∈ {g | ∃ y hy, g = mkG 1 y isSL2_one hy 1}, g = b * c},
      ∃ d ∈ Set.range (fun z : ℂˣ => mkG 1 1 isSL2_one isSL2_one z), g = a * d} := by
    ext g; constructor
    · rintro ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
      exact ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, _, ⟨z, rfl⟩, by simp [mkG_mul]⟩
    · rintro ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
      exact ⟨x₁, x₂, hx₁, hx₂, z, by simp [mkG_mul]⟩
  rw [heq]
  exact irred_mul (irred_mul irred_SL1 irred_SL2) irred_Gm

private lemma irred_B : IsGLIrreducible (groupB : Set GL6) := by
  have hB1 := irred_mul irred_T1 (irred_affine_curve _ poly_unipU1)
  have hB2 := irred_mul irred_T2 (irred_affine_curve _ poly_unipU2)
  have hprod := irred_mul (irred_mul hB1 hB2) irred_Gm
  have upper_decomp : ∀ (x : Mat2), IsSL2 x → x 1 0 = 0 →
      ∃ (s : ℂˣ) (v : ℂ), x = diag2 s * unipU v := fun x hx h0 => by
    have ha : x 0 0 ≠ 0 := fun ha0 => by rw [IsSL2, ha0, h0] at hx; norm_num at hx
    have hd : x 1 1 = (x 0 0)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [IsSL2, h0] at hx; linear_combination hx)
    refine ⟨Units.mk0 (x 0 0) ha, x 0 1 / x 0 0, ?_⟩
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [diag2, unipU, m2_mul, m2, h0, hd, mul_div_cancel₀ _ ha]
  convert hprod using 1
  ext g; constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, z, k₁, k₂, rfl⟩
    obtain ⟨s₁, v₁, rfl⟩ := upper_decomp x₁ hx₁ k₁
    obtain ⟨s₂, v₂, rfl⟩ := upper_decomp x₂ hx₂ k₂
    exact ⟨_, ⟨_, ⟨_, ⟨s₁, rfl⟩, _, ⟨v₁, rfl⟩, rfl⟩, _, ⟨_, ⟨s₂, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩, rfl⟩,
      _, ⟨z, rfl⟩, by simp [mkG_mul]⟩
  · rintro ⟨_, ⟨_, ⟨_, ⟨s₁, rfl⟩, _, ⟨v₁, rfl⟩, rfl⟩, _, ⟨_, ⟨s₂, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩, rfl⟩,
      _, ⟨z, rfl⟩, rfl⟩
    refine ⟨diag2 s₁ * unipU v₁, diag2 s₂ * unipU v₂, isSL2_mul (isSL2_diag2 s₁) (isSL2_unipU v₁),
      isSL2_mul (isSL2_diag2 s₂) (isSL2_unipU v₂), z, ?_, ?_, by simp [mkG_mul]⟩ <;>
      simp [diag2, unipU, m2_mul, m2]

private lemma irred_H0 : IsGLIrreducible (groupH0 : Set GL6) := by
  convert irred_mul irred_T1 irred_T2 using 1
  ext g; constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, d₁, d₂, rfl⟩
    obtain ⟨s₁, rfl⟩ := diag2_eq_of_isDiag2 hx₁ d₁
    obtain ⟨s₂, rfl⟩ := diag2_eq_of_isDiag2 hx₂ d₂
    exact ⟨_, ⟨s₁, rfl⟩, _, ⟨s₂, rfl⟩, by simp [mkG_mul]⟩
  · rintro ⟨_, ⟨s₁, rfl⟩, _, ⟨s₂, rfl⟩, rfl⟩
    exact ⟨diag2 s₁, diag2 s₂, isSL2_diag2 s₁, isSL2_diag2 s₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      by simp [mkG_mul]⟩

private lemma isClosed_reg_zero {f : GL6 → ℂ} (hf : IsRegularOnGL ℂ (groupG : Set GL6) f) :
    ∃ Z : Set GL6, IsGLZariskiClosed ℂ Z ∧ ∀ g ∈ groupG, g ∈ Z ↔ f g = 0 := by
  rcases hf with ⟨p, r, hp⟩
  refine ⟨glZeroLocus ℂ ℂ {p}, ⟨{p}, rfl⟩, fun g hg => ?_⟩
  rcases hg with ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
  have h1 := hp _ ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
  rw [det_mkG, one_pow, mul_one] at h1
  simp only [glZeroLocus, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq, ← h1]

private lemma reg_mul_eq_zero_on_G {f₁ f₂ : GL6 → ℂ}
    (h₁ : IsRegularOnGL ℂ (groupG : Set GL6) f₁) (h₂ : IsRegularOnGL ℂ (groupG : Set GL6) f₂)
    (hmul : ∀ g ∈ groupG, f₁ g * f₂ g = 0) :
    (∀ g ∈ groupG, f₁ g = 0) ∨ (∀ g ∈ groupG, f₂ g = 0) := by
  obtain ⟨Z₁, hZ₁, k₁⟩ := isClosed_reg_zero h₁
  obtain ⟨Z₂, hZ₂, k₂⟩ := isClosed_reg_zero h₂
  rcases irred_G Z₁ Z₂ hZ₁ hZ₂ (fun g hg =>
    (mul_eq_zero.mp (hmul g hg)).imp (k₁ g hg).mpr (k₂ g hg).mpr) with hL | hR
  · exact Or.inl fun g hg => (k₁ g hg).mp (hL hg)
  · exact Or.inr fun g hg => (k₂ g hg).mp (hR hg)

/-! ### Part 4: Verification of All Hypotheses of Conjecture 3.17 for `(G, B, H, H₀)` -/

private lemma rawMat_sub_one_pow (x₁ x₂ : Mat2) (z w : ℂ) (k : ℕ) :
    (rawMat x₁ x₂ z w - 1) ^ k =
      rawMat ((x₁ - 1) ^ k) ((x₂ - 1) ^ k) ((z - 1) ^ k) ((w - 1) ^ k) := by
  have hsub : rawMat x₁ x₂ z w - 1 = rawMat (x₁ - 1) (x₂ - 1) (z - 1) (w - 1) := by
    rw [← rawMat_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rawMat] <;> ring
  rw [hsub]
  induction k with
  | zero => simp [rawMat_one]
  | succ k ih => rw [pow_succ, ih, rawMat_mul]; simp [pow_succ]

private lemma sl2_trace_two_of_unip {x : Mat2} (hx : IsSL2 x) (hu : (x - 1) ^ 6 = 0) :
    x 0 0 + x 1 1 = 2 := by
  let t : ℂ := x 0 0 + x 1 1
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ
    (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1)
    (by
      have : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + (1 : Polynomial ℂ)).degree = 2 := by
        compute_degree!
      rw [this]; norm_num)
  have hμeq : μ ^ 2 - t * μ + 1 = 0 := by simpa using hμ
  -- Find nonzero eigenvector `v : Fin 2 → ℂ` with `x.mulVec v = μ • v`.
  have heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ x.mulVec v = μ • v := by
    have hdet : (x 0 0 - μ) * (x 1 1 - μ) - x 0 1 * x 1 0 = 0 := by
      rw [IsSL2] at hx; simp only [t] at hμeq; linear_combination hx + hμeq
    by_cases hb : x 0 1 ≠ 0
    · refine ⟨![x 0 1, μ - x 0 0], fun h => hb (congrFun h 0), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linear_combination -hdet
    · push_neg at hb
      have hfac : (x 0 0 - μ) * (x 1 1 - μ) = 0 := by rw [hb, zero_mul, sub_zero] at hdet; exact hdet
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have hμ0 : x 0 0 = μ := sub_eq_zero.mp h1
        by_cases hc : x 1 0 = 0
        · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hμ0, hc]
        · by_cases hd : x 1 1 = μ
          · refine ⟨![0, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, hd]
          · refine ⟨![μ - x 1 1, x 1 0], fun h => hc (congrFun h 1), ?_⟩
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, hμ0] <;> ring
      · refine ⟨![0, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, sub_eq_zero.mp h2]
  rcases heig with ⟨v, hv, hxv⟩
  have hpow : ∀ k : ℕ, ((x - 1) ^ k).mulVec v = (μ - 1) ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.sub_mulVec,
        hxv, Matrix.one_mulVec]
      nth_rw 2 [← one_smul ℂ v]
      rw [← sub_smul, smul_smul, pow_succ]
  have h6 := hpow 6
  rw [hu, Matrix.zero_mulVec] at h6
  have hμ1 : μ = 1 := by
    rcases smul_eq_zero.mp h6.symm with h0 | h0
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
    · exact absurd h0 hv
  rw [hμ1] at hμeq
  linear_combination -hμeq

private lemma isReductive_G : IsConnectedReductiveGroup ℝ ℂ groupG := by
  refine ⟨isDefinedOver_G, irred_G.connected, fun U hUG _ _ hnorm hunip => ?_⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  rcases hUG hu with ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
  have h6 := hunip _ hu
  rw [IsUnipotentGL, mkG, rawMat_sub_one_pow] at h6
  have hz1 : z = 1 := Units.ext <| sub_eq_zero.mp <| eq_zero_of_pow_eq_zero
    (show ((z : ℂ) - 1) ^ 6 = 0 by simpa [rawMat] using congrFun (congrFun h6 4) 4)
  have sl2_triv : ∀ (N : Set Mat2), (∀ x ∈ N, IsSL2 x) → (∀ x ∈ N, (x - 1) ^ 6 = 0) →
      (∀ x ∈ N, ∀ g : Mat2, IsSL2 g → g * x * inv2 g * inv2 x ∈ N) →
      ∀ x ∈ N, x = 1 := by
    intro N hSL hU hcomm x hx
    have tr_comm : ∀ y ∈ N, y 1 0 = 0 := fun y hy => by
      have hm := hcomm y hy (unipU 1) (isSL2_unipU 1)
      have htr := sl2_trace_two_of_unip (hSL _ hm) (hU _ hm)
      have hcalc : (unipU 1 * y * inv2 (unipU 1) * inv2 y) 0 0 +
          (unipU 1 * y * inv2 (unipU 1) * inv2 y) 1 1 =
          2 * (y 0 0 * y 1 1 - y 0 1 * y 1 0) + (y 1 0) ^ 2 := by
        simp [unipU, inv2, m2, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [show y 0 0 * y 1 1 - y 0 1 * y 1 0 = 1 from hSL y hy] at hcalc
      exact eq_zero_of_pow_eq_zero (show y 1 0 ^ 2 = 0 by linear_combination htr - hcalc)
    have hc : x 1 0 = 0 := tr_comm x hx
    have hb : x 0 1 = 0 := by
      have hm := hcomm x hx w2 isSL2_w2
      -- Also `w2 * x * inv2 w2` lies in `N` when `N` is conj-closed; using commutator directly:
      have htr := sl2_trace_two_of_unip (hSL _ (hcomm x hx (unipL 1) (isSL2_unipL 1)))
        (hU _ (hcomm x hx (unipL 1) (isSL2_unipL 1)))
      have hcalc : (unipL 1 * x * inv2 (unipL 1) * inv2 x) 0 0 +
          (unipL 1 * x * inv2 (unipL 1) * inv2 x) 1 1 =
          2 * (x 0 0 * x 1 1 - x 0 1 * x 1 0) + (x 0 1) ^ 2 := by
        simp [unipL, inv2, m2, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [show x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 from hSL x hx] at hcalc
      have _ := hm
      exact eq_zero_of_pow_eq_zero (show x 0 1 ^ 2 = 0 by linear_combination htr - hcalc)
    have htr := sl2_trace_two_of_unip (hSL x hx) (hU x hx)
    have hdet : x 0 0 * x 1 1 = 1 := by have := hSL x hx; rw [IsSL2, hb, hc] at this; linear_combination this
    have hsq : (x 0 0 - 1) ^ 2 = 0 := by
      have : x 0 0 * (x 0 0 + x 1 1 - 2) = (x 0 0 - 1) ^ 2 := by linear_combination hdet
      rw [← this, htr, sub_self, mul_zero]
    have ha : x 0 0 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
    have hd : x 1 1 = 1 := by rw [ha, one_mul] at hdet; exact hdet
    exact mat2_ext ha hb hc hd
  have hx₁1 : x₁ = 1 := sl2_triv
    {y | ∃ y₂ hy hy₂ w, mkG y y₂ hy hy₂ w ∈ U}
    (fun _ ⟨_, hy, _, _, _⟩ => hy)
    (fun y ⟨y₂, hy, hy₂, w, hm⟩ => by
      have h := hunip _ hm; rw [IsUnipotentGL, mkG, rawMat_sub_one_pow] at h
      simpa [proj1_rawMat, proj1_zero] using congrArg proj1 h)
    (fun y ⟨y₂, hy, hy₂, w, hm⟩ g hg => by
      have hc := U.mul_mem (hnorm _ ⟨g, 1, hg, isSL2_one, 1, rfl⟩ _ hm) (U.inv_mem hm)
      simp only [mkG_inv, mkG_mul] at hc
      exact ⟨_, _, _, _, hc⟩)
    x₁ ⟨x₂, hx₁, hx₂, z, hu⟩
  have hx₂1 : x₂ = 1 := sl2_triv
    {y | ∃ y₁ hy₁ hy w, mkG y₁ y hy₁ hy w ∈ U}
    (fun _ ⟨_, _, hy, _, _⟩ => hy)
    (fun y ⟨y₁, hy₁, hy, w, hm⟩ => by
      have h := hunip _ hm; rw [IsUnipotentGL, mkG, rawMat_sub_one_pow] at h
      simpa [proj2_rawMat, proj2_zero] using congrArg proj2 h)
    (fun y ⟨y₁, hy₁, hy, w, hm⟩ g hg => by
      have hc := U.mul_mem (hnorm _ ⟨1, g, isSL2_one, hg, 1, rfl⟩ _ hm) (U.inv_mem hm)
      simp only [mkG_inv, mkG_mul] at hc
      exact ⟨_, _, _, _, hc⟩)
    x₂ ⟨x₁, hx₁, hx₂, z, hu⟩
  subst hx₁1; subst hx₂1; subst hz1
  exact mkG_one

private lemma isSolvable_B : Group.IsSolvable groupB := by
  let U : Subgroup groupB :=
    { carrier := {b | ∃ t₁ t₂ : ℂ, b.1 = mkG (unipU t₁) (unipU t₂) (isSL2_unipU t₁)
        (isSL2_unipU t₂) 1}
      one_mem' := ⟨0, 0, by
        have h1 : unipU 0 = 1 := mat2_ext rfl rfl rfl rfl
        simp [h1, mkG_one]⟩
      mul_mem' := by
        rintro _ _ ⟨s₁, s₂, hs⟩ ⟨t₁, t₂, ht⟩
        have hu : ∀ a b : ℂ, unipU a * unipU b = unipU (a + b) := fun a b => by
          refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [unipU, m2_mul, m2, add_comm]
        exact ⟨s₁ + t₁, s₂ + t₂, by
          change _ * _ = _; rw [hs, ht, mkG_mul]; simp [hu]⟩
      inv_mem' := by
        rintro _ ⟨t₁, t₂, ht⟩
        have hi : ∀ a : ℂ, inv2 (unipU a) = unipU (-a) := fun a =>
          mat2_ext rfl rfl (by simp [inv2, unipU, m2]) rfl
        exact ⟨-t₁, -t₂, by change (_)⁻¹ = _; rw [ht, mkG_inv]; simp only [hi, inv_one]⟩ }
  have hU_comm : ∀ a b : groupB, a ∈ U → b ∈ U → a * b = b * a := by
    rintro a b ⟨s₁, s₂, hs⟩ ⟨t₁, t₂, ht⟩
    have hu : ∀ x y : ℂ, unipU x * unipU y = unipU (x + y) := fun x y => by refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [unipU, m2_mul, m2, add_comm]
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [hs, ht, mkG_mul, mkG_mul]; simp only [hu, add_comm t₁ s₁, add_comm t₂ s₂]
  have hder1 : derivedSeries groupB 1 ≤ U := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    rintro a - b -
    rcases a.2 with ⟨x₁, x₂, hx₁, hx₂, z₁, k₁, k₂, ha⟩
    rcases b.2 with ⟨y₁, y₂, hy₁, hy₂, z₂, l₁, l₂, hb⟩
    have up : ∀ (x y : Mat2), IsSL2 x → IsSL2 y → x 1 0 = 0 → y 1 0 = 0 →
        ∃ t : ℂ, x * y * inv2 x * inv2 y = unipU t := fun x y hx hy h0 l0 => by
      have dx : x 0 0 * x 1 1 = 1 := by rw [IsSL2, h0] at hx; linear_combination hx
      have dy : y 0 0 * y 1 1 = 1 := by rw [IsSL2, l0] at hy; linear_combination hy
      refine ⟨(x * y * inv2 x * inv2 y) 0 1, mat2_ext ?_ rfl ?_ ?_⟩ <;>
        simp [unipU, inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, h0, l0]
      · linear_combination x 0 0 * x 1 1 * dy + dx
      · linear_combination x 0 0 * x 1 1 * dy + dx
    obtain ⟨t₁, ht₁⟩ := up x₁ y₁ hx₁ hy₁ k₁ l₁
    obtain ⟨t₂, ht₂⟩ := up x₂ y₂ hx₂ hy₂ k₂ l₂
    refine ⟨t₁, t₂, ?_⟩
    change a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = _
    rw [ha, hb, mkG_inv, mkG_inv, mkG_mul, mkG_mul, mkG_mul]
    have hz : z₁ * z₂ * z₁⁻¹ * z₂⁻¹ = 1 := by
      rw [mul_comm z₁ z₂, mul_inv_cancel_right, mul_inv_cancel]
    exact Units.ext (by simp only [mkG, ht₁, ht₂, hz])
  refine ⟨⟨2, ?_⟩⟩
  rw [derivedSeries_succ, Subgroup.eq_bot_iff_forall]
  intro g hg
  have hle : derivedSeries groupB 2 ≤ ⊥ := by
    rw [derivedSeries_succ, Subgroup.commutator_le]
    intro a ha b hb
    rw [Subgroup.mem_bot, commutatorElement_def, hU_comm a b (hder1 ha) (hder1 hb),
      mul_inv_cancel_right, mul_inv_cancel]
  exact Subgroup.mem_bot.mp (hle hg)

private lemma isBorel_B : IsBorelSubgroup ℂ groupG groupB := by
  have hBG : groupB ≤ groupG := fun _ ⟨x₁, x₂, hx₁, hx₂, z, _, _, h⟩ => ⟨x₁, x₂, hx₁, hx₂, z, h⟩
  refine ⟨hBG, isClosed_of_definedOver isDefinedOver_B, irred_B.connected, isSolvable_B,
    fun B' hBB' hB'G _ _ hsolv => le_antisymm (fun g hg => ?_) hBB'⟩
  rcases hB'G hg with ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
  have max_sl2 : ∀ (P : Subgroup GL6), (∀ (y : Mat2) (hy : IsSL2 y), y 1 0 = 0 →
        mkG y 1 hy isSL2_one 1 ∈ P) →
      Group.IsSolvable P →
      ∀ (y : Mat2) (hy : IsSL2 y) (y₂ : Mat2) (hy₂ : IsSL2 y₂) (w : ℂˣ),
        mkG y y₂ hy hy₂ w ∈ P → y 1 0 = 0 := by
    intro P hup ⟨⟨n, hn⟩⟩ y hy y₂ hy₂ w hm
    by_contra hc
    -- Bruhat gives `w_c = m2 0 (-c⁻¹) c 0` in `proj1 P`, hence all `unipL t` and `unipU t` in `P`!
    have hwc : ∃ (y₂' : Mat2) (hy₂' : IsSL2 y₂') (w' : ℂˣ) (hwc1 : IsSL2 (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0)),
        mkG (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0) y₂' hwc1 hy₂' w' ∈ P := by
      have hwc1 : IsSL2 (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0) := by
        simp [IsSL2, m2, inv_mul_cancel₀ hc]
      have h1 := hup (unipU (-y 0 0 / y 1 0)) (isSL2_unipU _) rfl
      have h2 := hup (unipU (-y 1 1 / y 1 0)) (isSL2_unipU _) rfl
      have hm' := P.mul_mem (P.mul_mem h1 hm) h2
      simp only [mkG_mul, mul_one, one_mul] at hm'
      have heq : unipU (-y 0 0 / y 1 0) * y * unipU (-y 1 1 / y 1 0) =
          m2 0 (-(y 1 0)⁻¹) (y 1 0) 0 := by
        rw [IsSL2] at hy
        refine mat2_ext ?_ ?_ ?_ ?_ <;>
          simp [unipU, m2, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hc] <;> try ring
        linear_combination -hy
      refine ⟨y₂, hy₂, w, hwc1, ?_⟩
      have hmeq : mkG (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0) y₂ hwc1 hy₂ w =
          mkG (unipU (-y 0 0 / y 1 0) * y * unipU (-y 1 1 / y 1 0)) y₂
            (isSL2_mul (isSL2_mul (isSL2_unipU _) hy) (isSL2_unipU _)) hy₂ w :=
        Units.ext (by simp only [mkG, heq])
      rwa [hmeq]
    rcases hwc with ⟨y₂', hy₂', w', hwc1, hwcP⟩
    have hunipL : ∀ t : ℂ, mkG (unipL t) 1 (isSL2_unipL t) isSL2_one 1 ∈ P := fun t => by
      let gU := mkG (unipU (-t / (y 1 0) ^ 2)) 1 (isSL2_unipU _) isSL2_one 1

      have heq : m2 0 (-(y 1 0)⁻¹) (y 1 0) 0 * unipU (-t / (y 1 0) ^ 2) *
          inv2 (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0) = unipL t := by
        refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [unipU, inv2, unipL, m2_mul, m2] <;>
          field_simp [hc]
      have hmeq : mkG (unipL t) 1 (isSL2_unipL t) isSL2_one 1 =
          mkG (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0 * unipU (-t / y 1 0 ^ 2) *
            inv2 (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0)) 1
            (isSL2_mul (isSL2_mul hwc1 (isSL2_unipU _)) (isSL2_inv2 hwc1)) isSL2_one 1 :=
        Units.ext (by simp only [mkG, heq])
      have h1e : y₂' * 1 * inv2 y₂' = 1 := by rw [mul_one, mul_inv2 hy₂']
      have hwe : w' * 1 * w'⁻¹ = 1 := by group
      have hc' : mkG (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0 * unipU (-t / y 1 0 ^ 2) *
            inv2 (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0)) 1
            (isSL2_mul (isSL2_mul hwc1 (isSL2_unipU _)) (isSL2_inv2 hwc1)) isSL2_one 1 =
          mkG (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0) y₂' hwc1 hy₂' w' * gU *
            (mkG (m2 0 (-(y 1 0)⁻¹) (y 1 0) 0) y₂' hwc1 hy₂' w')⁻¹ := by
        rw [mkG_inv, mkG_mul, mkG_mul]; exact Units.ext (by simp only [mkG, h1e, hwe])
      rw [hmeq, hc']
      exact P.mul_mem (P.mul_mem hwcP (hup _ (isSL2_unipU _) rfl)) (P.inv_mem hwcP)
    let s2 : ℂˣ := Units.mk0 2 (by norm_num)
    let pU : ℂ → P := fun t => ⟨mkG (unipU t) 1 (isSL2_unipU t) isSL2_one 1, hup _ (isSL2_unipU t) rfl⟩
    let pL : ℂ → P := fun t => ⟨mkG (unipL t) 1 (isSL2_unipL t) isSL2_one 1, hunipL t⟩
    have hd2P : mkG (diag2 s2) 1 (isSL2_diag2 s2) isSL2_one 1 ∈ P :=
      hup _ (isSL2_diag2 s2) rfl
    let pD : P := ⟨mkG (diag2 s2) 1 (isSL2_diag2 s2) isSL2_one 1, hd2P⟩
    have hfacD : pD = pU 1 * pL 1 * pU (-1 / 2) * pL (-2) := by
      apply Subtype.ext
      change mkG (diag2 s2) 1 (isSL2_diag2 s2) isSL2_one 1 =
        ((pU 1).1 * (pL 1).1) * (pU (-1 / 2)).1 * (pL (-2)).1
      simp only [pU, pL, mkG_mul, mul_one]
      have hi1 : inv2 1 = 1 := mat2_ext rfl (by simp [inv2, m2]) (by simp [inv2, m2]) rfl
      refine Units.ext (by simp only [mkG, hi1, mul_one]; congr 1; refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp [diag2, s2, unipU, unipL, m2_mul, m2] <;> norm_num)
    have hdiag_mem : ∀ k : ℕ, (∀ t, pU t ∈ derivedSeries P k) ∧
        (∀ t, pL t ∈ derivedSeries P k) := fun k => by
      induction k with
      | zero => exact ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩
      | succ k ih =>
        have hd2 : pD ∈ derivedSeries P k := by
          rw [hfacD]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (ih.1 _) (ih.2 _))
            (ih.1 _)) (ih.2 _)
        refine ⟨fun t => ?_, fun t => ?_⟩
        · have hcU : (pD * pU (t / 3) * pD⁻¹ * (pU (t / 3))⁻¹) ∈ derivedSeries P (k + 1) := by
            rw [derivedSeries_succ]; exact Subgroup.commutator_mem_commutator hd2 (ih.1 _)
          have heq : (pD * pU (t / 3) * pD⁻¹ * (pU (t / 3))⁻¹) = pU t := Subtype.ext (by
            change pD.1 * (pU (t / 3)).1 * pD.1⁻¹ * (pU (t / 3)).1⁻¹ = (pU t).1
            simp only [pD, pU, mkG_inv, mkG_mul, mul_one, mul_inv_cancel]
            have hi1 : inv2 1 = 1 := mat2_ext rfl (by simp [inv2, m2]) (by simp [inv2, m2]) rfl
            refine Units.ext (by simp only [mkG, hi1, mul_one]; congr 1; refine mat2_ext ?_ ?_ ?_ ?_ <;>
              simp [diag2, s2, unipU, inv2, m2_mul, m2] <;> ring))
          rwa [heq] at hcU
        · have hcL : (pD * pL (-4 * t / 3) * pD⁻¹ * (pL (-4 * t / 3))⁻¹) ∈ derivedSeries P (k + 1) := by
            rw [derivedSeries_succ]; exact Subgroup.commutator_mem_commutator hd2 (ih.2 _)
          have heq : (pD * pL (-4 * t / 3) * pD⁻¹ * (pL (-4 * t / 3))⁻¹) = pL t := Subtype.ext (by
            change pD.1 * (pL (-4 * t / 3)).1 * pD.1⁻¹ * (pL (-4 * t / 3)).1⁻¹ = (pL t).1
            simp only [pD, pL, mkG_inv, mkG_mul, mul_one, mul_inv_cancel]
            have hi1 : inv2 1 = 1 := mat2_ext rfl (by simp [inv2, m2]) (by simp [inv2, m2]) rfl
            refine Units.ext (by simp only [mkG, hi1, mul_one]; congr 1; refine mat2_ext ?_ ?_ ?_ ?_ <;>
              simp [diag2, s2, unipL, inv2, m2_mul, m2] <;> ring))
          rwa [heq] at hcL
    have hbot : pU 1 = 1 := by have := (hdiag_mem n).1 1; rwa [hn, Subgroup.mem_bot] at this
    have h1' : (pU 1).1 = mkG 1 1 isSL2_one isSL2_one 1 := (congrArg Subtype.val hbot).trans mkG_one.symm
    have hmat : unipU 1 = (1 : Mat2) :=
      (@mkG_inj _ _ _ _ (isSL2_unipU 1) isSL2_one isSL2_one isSL2_one 1 1 h1').1
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [unipU, m2] using congrFun (congrFun hmat 0) 1)
  have h1 : x₁ 1 0 = 0 := max_sl2 B'
    (fun y hy h0 => hBB' ⟨y, 1, hy, isSL2_one, 1, h0, rfl, rfl⟩) hsolv x₁ hx₁ x₂ hx₂ z hg
  -- Swap factors 1 and 2 via `Complex.conjAe` or a factor-swap automorphism on `B'`!
  let Jmat : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal ![1, 1, -1, -1, 1, 1]
  have hJsq : Jmat * Jmat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat]
  let J : GL6 := ⟨Jmat, Jmat, hJsq, hJsq⟩
  have hJswap : ∀ (a₁ a₂ : Mat2) (ha₁ : IsSL2 a₁) (ha₂ : IsSL2 a₂) (w : ℂˣ),
      J * mkG a₁ a₂ ha₁ ha₂ w * J⁻¹ = mkG a₂ a₁ ha₂ ha₁ w := fun a₁ a₂ ha₁ ha₂ w => by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Jmat, mkG, rawMat, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring
  let swapB' : Subgroup GL6 := B'.map (MulAut.conj J).toMonoidHom
  have h2 : x₂ 1 0 = 0 := max_sl2 swapB'
    (fun y hy h0 => ⟨mkG 1 y isSL2_one hy 1, hBB' ⟨1, y, isSL2_one, hy, 1, rfl, h0, rfl⟩,
      hJswap 1 y isSL2_one hy 1⟩)
    (by
      haveI := hsolv
      let ψ : B' →* swapB' :=
        { toFun := fun b => ⟨J * b.1 * J⁻¹, b.1, b.2, rfl⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by
            change J * (a.1 * b.1) * J⁻¹ = J * a.1 * J⁻¹ * (J * b.1 * J⁻¹); group) }
      exact solvable_of_surjective (f := ψ) fun ⟨_, b, hb, h⟩ => ⟨⟨b, hb⟩, Subtype.ext h⟩) x₂ hx₂ x₁ hx₁ z ⟨mkG x₁ x₂ hx₁ hx₂ z, hg, hJswap x₁ x₂ hx₁ hx₂ z⟩
  exact ⟨x₁, x₂, hx₁, hx₂, z, h1, h2, rfl⟩

private lemma h_le_G : groupH ≤ groupG :=
  fun _ ⟨x₁, x₂, hx₁, hx₂, z, _, h⟩ => ⟨x₁, x₂, hx₁, hx₂, z, h⟩

private lemma hStar_mem_H : hStar ∈ groupH :=
  ⟨w2, w2, isSL2_w2, isSL2_w2, -1, Or.inr ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩

private lemma isIdentityComponent_H0 : IsIdentityComponent ℂ groupH groupH0 := by
  classical
  have hle : groupH0 ≤ groupH := fun _ ⟨x₁, x₂, hx₁, hx₂, d₁, d₂, h⟩ =>
    ⟨x₁, x₂, hx₁, hx₂, 1, Or.inl ⟨rfl, d₁, d₂⟩, h⟩
  refine ⟨hle, isClosed_of_definedOver isDefinedOver_H0, irred_H0.connected, ?_,
    ⟨{1, hStar}, ?_, ?_⟩⟩
  · rintro _ ⟨x₁, x₂, hx₁, hx₂, z, hz, rfl⟩ _ ⟨y₁, y₂, hy₁, hy₂, e₁, e₂, rfl⟩
    simp only [mkG_inv, mkG_mul, mul_one, mul_inv_cancel]
    refine ⟨_, _, _, _, ?_, ?_, rfl⟩
    · rcases hz with ⟨_, d₁, _⟩ | ⟨_, a₁, _⟩
      · constructor <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, d₁.1, d₁.2, e₁.1, e₁.2]
      · constructor <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, a₁.1, a₁.2, e₁.1, e₁.2]
    · rcases hz with ⟨_, _, d₂⟩ | ⟨_, _, a₂⟩
      · constructor <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, d₂.1, d₂.2, e₂.1, e₂.2]
      · constructor <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, a₂.1, a₂.2, e₂.1, e₂.2]
  · intro g hg
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact groupH.one_mem
    · exact hStar_mem_H
  · rintro _ ⟨x₁, x₂, hx₁, hx₂, z, hz, rfl⟩
    rcases hz with ⟨rfl, d₁, d₂⟩ | ⟨rfl, a₁, a₂⟩
    · exact ⟨1, by simp, by simp only [inv_one, mul_one]; exact ⟨x₁, x₂, hx₁, hx₂, d₁, d₂, rfl⟩⟩
    · refine ⟨hStar, by simp, ?_⟩
      simp only [hStar, mkG_inv, mkG_mul]
      have hz1 : (-1 : ℂˣ) * (-1 : ℂˣ)⁻¹ = 1 := by simp
      rw [hz1]
      refine ⟨_, _, _, _, ?_, ?_, rfl⟩ <;>
        (constructor <;> simp [w2, inv2, m2, Matrix.mul_apply, Fin.sum_univ_two,
          a₁.1, a₁.2, a₂.1, a₂.2])

private lemma open_orbit_sl2 {x : Mat2} (hx : IsSL2 x) :
    (x 0 0 ≠ 0 ∧ x 1 0 ≠ 0) ↔
      ∃ (s : ℂˣ) (b : Mat2), IsSL2 b ∧ b 1 0 = 0 ∧ x = diag2 s * u0 * b := by
  constructor
  · rintro ⟨ha, hc⟩
    obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ
      (Polynomial.X ^ 2 - Polynomial.C (x 0 0 / x 1 0))
      (by rw [Polynomial.degree_X_pow_sub_C two_pos]; norm_num)
    have hsq : s0 ^ 2 = x 0 0 / x 1 0 := sub_eq_zero.mp (by simpa using hs0)
    have hs0_ne : s0 ≠ 0 := fun h0 => div_ne_zero ha hc (by rw [← hsq, h0, zero_pow two_ne_zero])
    let s : ℂˣ := Units.mk0 s0 hs0_ne
    let b : Mat2 := m2 (x 0 0 / s0) (x 0 1 / s0) 0 (s0 / x 0 0)
    have hb : IsSL2 b := by simp [IsSL2, b, m2]; field_simp [ha, hs0_ne]
    refine ⟨s, b, hb, rfl, ?_⟩
    rw [IsSL2] at hx
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [diag2, u0, b, s, m2_mul, m2]
    · exact (mul_div_cancel₀ _ hs0_ne).symm
    · exact (mul_div_cancel₀ _ hs0_ne).symm
    · have : s0⁻¹ * (x 0 0 / s0) = x 0 0 / s0 ^ 2 := by ring
      rw [this, hsq]; field_simp [ha, hc]
    · have h1 : s0⁻¹ * (x 0 1 / s0) + s0⁻¹ * (s0 / x 0 0) = x 0 1 / s0 ^ 2 + (x 0 0)⁻¹ := by
        field_simp [ha, hs0_ne]
      rw [h1, hsq]; field_simp [ha, hc]; linear_combination hx
  · rintro ⟨s, b, hb, hb0, rfl⟩
    have hba : b 0 0 ≠ 0 := fun h0 => by rw [IsSL2, h0, hb0] at hb; norm_num at hb
    simp [diag2, u0, m2_mul, m2, Matrix.mul_apply, Fin.sum_univ_two, hb0, s.ne_zero, hba]

/-- Coordinate `ℂ`-polynomials for `proj1`, `proj2`, and `proj3`. -/
noncomputable def p1Poly (p q : Fin 2) : MvPolynomial (Fin 6 × Fin 6) ℂ :=
  X (⟨p.1, by omega⟩, ⟨q.1, by omega⟩) + C Complex.I * X (⟨p.1 + 2, by omega⟩, ⟨q.1, by omega⟩)

noncomputable def p2Poly (p q : Fin 2) : MvPolynomial (Fin 6 × Fin 6) ℂ :=
  X (⟨p.1, by omega⟩, ⟨q.1, by omega⟩) - C Complex.I * X (⟨p.1 + 2, by omega⟩, ⟨q.1, by omega⟩)

private lemma aeval_p1Poly (g : GL6) (p q : Fin 2) :
    aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) (p1Poly p q) = proj1 g.1 p q := by
  simp [p1Poly, proj1]

private lemma aeval_p2Poly (g : GL6) (p q : Fin 2) :
    aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) (p2Poly p q) = proj2 g.1 p q := by
  simp [p2Poly, proj2]

noncomputable def pOrb : MvPolynomial (Fin 6 × Fin 6) ℂ :=
  p1Poly 0 0 * p1Poly 1 0 * p2Poly 0 0 * p2Poly 1 0

private lemma eval_pOrb (g : GL6) :
    aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) pOrb =
      proj1 g.1 0 0 * proj1 g.1 1 0 * proj2 g.1 0 0 * proj2 g.1 1 0 := by
  simp only [pOrb, map_mul, aeval_p1Poly, aeval_p2Poly]

private lemma mem_zeroLocus_pOrb (g : GL6) :
    g ∈ glZeroLocus ℂ ℂ {pOrb} ↔
      proj1 g.1 0 0 * proj1 g.1 1 0 * proj2 g.1 0 0 * proj2 g.1 1 0 = 0 := by
  simp only [glZeroLocus, Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq, eval_pOrb]

private lemma open_orbit_H0 (g : GL6) :
    (g ∈ groupG ∧ g ∉ glZeroLocus ℂ ℂ {pOrb}) ↔
      ∃ h ∈ groupH0, ∃ b ∈ groupB, g = h * g0 * b := by
  constructor
  · rintro ⟨⟨x₁, x₂, hx₁, hx₂, z, rfl⟩, hnz⟩
    have hprod : x₁ 0 0 * x₁ 1 0 * x₂ 0 0 * x₂ 1 0 ≠ 0 := by
      rw [mem_zeroLocus_pOrb] at hnz; simpa [mkG, proj1_rawMat, proj2_rawMat] using hnz
    have h10 : x₁ 0 0 ≠ 0 := fun h => hprod (by simp [h])
    have h11 : x₁ 1 0 ≠ 0 := fun h => hprod (by simp [h])
    have h20 : x₂ 0 0 ≠ 0 := fun h => hprod (by simp [h])
    have h21 : x₂ 1 0 ≠ 0 := fun h => hprod (by simp [h])
    obtain ⟨s₁, b₁, hb₁, k₁, rfl⟩ := (open_orbit_sl2 hx₁).mp ⟨h10, h11⟩
    obtain ⟨s₂, b₂, hb₂, k₂, rfl⟩ := (open_orbit_sl2 hx₂).mp ⟨h20, h21⟩
    exact ⟨mkG (diag2 s₁) (diag2 s₂) (isSL2_diag2 s₁) (isSL2_diag2 s₂) 1,
      ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      mkG b₁ b₂ hb₁ hb₂ z, ⟨b₁, b₂, hb₁, hb₂, z, k₁, k₂, rfl⟩, by simp [g0, mkG_mul]⟩
  · rintro ⟨_, ⟨h₁, h₂, hh₁, hh₂, d₁, d₂, rfl⟩, _, ⟨b₁, b₂, hb₁, hb₂, z, k₁, k₂, rfl⟩, rfl⟩
    obtain ⟨s₁, rfl⟩ := diag2_eq_of_isDiag2 hh₁ d₁
    obtain ⟨s₂, rfl⟩ := diag2_eq_of_isDiag2 hh₂ d₂
    have e1 := (open_orbit_sl2 (isSL2_mul (isSL2_mul (isSL2_diag2 s₁) isSL2_u0) hb₁)).mpr
      ⟨s₁, b₁, hb₁, k₁, rfl⟩
    have e2 := (open_orbit_sl2 (isSL2_mul (isSL2_mul (isSL2_diag2 s₂) isSL2_u0) hb₂)).mpr
      ⟨s₂, b₂, hb₂, k₂, rfl⟩
    refine ⟨⟨_, _, isSL2_mul (isSL2_mul (isSL2_diag2 s₁) isSL2_u0) hb₁,
      isSL2_mul (isSL2_mul (isSL2_diag2 s₂) isSL2_u0) hb₂, z, by simp [g0, mkG_mul]⟩, ?_⟩
    rw [mem_zeroLocus_pOrb]
    have hprod : mkG (diag2 s₁) (diag2 s₂) (isSL2_diag2 s₁) (isSL2_diag2 s₂) 1 * g0 *
        mkG b₁ b₂ hb₁ hb₂ z = mkG (diag2 s₁ * u0 * b₁) (diag2 s₂ * u0 * b₂)
          (isSL2_mul (isSL2_mul (isSL2_diag2 s₁) isSL2_u0) hb₁)
          (isSL2_mul (isSL2_mul (isSL2_diag2 s₂) isSL2_u0) hb₂) z := by
      simp only [g0, mkG_mul, one_mul]
    rw [hprod]; simp only [mkG, proj1_rawMat, proj2_rawMat]
    exact _root_.mul_ne_zero (_root_.mul_ne_zero (_root_.mul_ne_zero e1.1 e1.2) e2.1) e2.2

private lemma g0_mem_G : g0 ∈ groupG := ⟨u0, u0, isSL2_u0, isSL2_u0, 1, rfl⟩

private lemma g0_not_in_orbZ : g0 ∉ glZeroLocus ℂ ℂ {pOrb} := by
  rw [mem_zeroLocus_pOrb]; simp [g0, mkG, proj1_rawMat, proj2_rawMat, u0, m2]

private lemma isSpherical_H : IsSphericalSubgroup ℂ groupG groupB groupH := by
  refine ⟨g0, glZeroLocus ℂ ℂ {pOrb}, g0_mem_G, ⟨{pOrb}, rfl⟩,
    fun hsub => g0_not_in_orbZ (hsub g0_mem_G), ?_⟩
  ext g; constructor
  · intro hg
    obtain ⟨h, hh, b, hb, rfl⟩ := (open_orbit_H0 g).mp hg
    exact ⟨h, isIdentityComponent_H0.1 hh, b, hb, rfl⟩
  · rintro ⟨_, ⟨h₁, h₂, hh₁, hh₂, z₀, hz₀, rfl⟩, b, hb, rfl⟩
    rcases hz₀ with ⟨rfl, d₁, d₂⟩ | ⟨rfl, a₁, a₂⟩
    · exact (open_orbit_H0 _).mpr ⟨_, ⟨h₁, h₂, hh₁, hh₂, d₁, d₂, rfl⟩, b, hb, rfl⟩
    · obtain ⟨s₁, rfl⟩ := anti2_eq_diag2_mul_w2 hh₁ a₁
      obtain ⟨s₂, rfl⟩ := anti2_eq_diag2_mul_w2 hh₂ a₂
      rcases hb with ⟨b₁, b₂, hb₁, hb₂, z, k₁, k₂, rfl⟩
      have e1 := (open_orbit_sl2 (isSL2_mul (isSL2_mul (isSL2_diag2 s₁) isSL2_u0) hb₁)).mpr
        ⟨s₁, b₁, hb₁, k₁, rfl⟩
      have e2 := (open_orbit_sl2 (isSL2_mul (isSL2_mul (isSL2_diag2 s₂) isSL2_u0) hb₂)).mpr
        ⟨s₂, b₂, hb₂, k₂, rfl⟩
      have wmul : ∀ (s : ℂˣ) (b : Mat2), (diag2 s * w2 * u0 * b) 0 0 =
          (s : ℂ) * (diag2 1 * u0 * b) 1 0 ∧
          (diag2 s * w2 * u0 * b) 1 0 = -((s⁻¹ : ℂˣ) : ℂ) * (diag2 1 * u0 * b) 0 0 := fun s b => by
        constructor <;> simp [diag2, w2, u0, m2_mul, m2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have e1' := (open_orbit_sl2 (isSL2_mul (isSL2_mul (isSL2_diag2 1) isSL2_u0) hb₁)).mpr
        ⟨1, b₁, hb₁, k₁, rfl⟩
      have e2' := (open_orbit_sl2 (isSL2_mul (isSL2_mul (isSL2_diag2 1) isSL2_u0) hb₂)).mpr
        ⟨1, b₂, hb₂, k₂, rfl⟩

      refine ⟨⟨_, _, isSL2_mul (isSL2_mul (isSL2_mul (isSL2_diag2 s₁) isSL2_w2) isSL2_u0) hb₁,
        isSL2_mul (isSL2_mul (isSL2_mul (isSL2_diag2 s₂) isSL2_w2) isSL2_u0) hb₂,
        -1 * z, by simp [g0, mkG_mul]⟩, ?_⟩
      rw [mem_zeroLocus_pOrb]
      have hprod : mkG (diag2 s₁ * w2) (diag2 s₂ * w2) hh₁ hh₂ (-1) * g0 *
          mkG b₁ b₂ hb₁ hb₂ z = mkG (diag2 s₁ * w2 * u0 * b₁) (diag2 s₂ * w2 * u0 * b₂)
            (isSL2_mul (isSL2_mul hh₁ isSL2_u0) hb₁)
            (isSL2_mul (isSL2_mul hh₂ isSL2_u0) hb₂) (-1 * z) := by
        simp only [g0, mkG_mul, mul_one]
      rw [hprod]; simp only [mkG, proj1_rawMat, proj2_rawMat,
        (wmul s₁ b₁).1, (wmul s₁ b₁).2, (wmul s₂ b₂).1, (wmul s₂ b₂).2]
      simp [s₁.ne_zero, s₂.ne_zero, e1'.1, e1'.2, e2'.1, e2'.2]

/-- Quadratic `T_0`-invariants `φ₁(x) = x₀₀ x₁₀, φ₂(x) = x₀₁ x₁₁, φ₃(x) = x₀₀ x₁₁ + x₀₁ x₁₀`. -/
def phi1 (x : Mat2) : ℂ := x 0 0 * x 1 0
def phi2 (x : Mat2) : ℂ := x 0 1 * x 1 1
def phi3 (x : Mat2) : ℂ := x 0 0 * x 1 1 + x 0 1 * x 1 0

private lemma phi_diag2 (s : ℂˣ) (x : Mat2) :
    phi1 (diag2 s * x) = phi1 x ∧ phi2 (diag2 s * x) = phi2 x ∧ phi3 (diag2 s * x) = phi3 x := by
  have hs : (s : ℂ) * ((s⁻¹ : ℂˣ) : ℂ) = 1 := s.val_inv
  refine ⟨?_, ?_, ?_⟩ <;> simp [phi1, phi2, phi3, diag2, m2, Matrix.mul_apply, Fin.sum_univ_two]
  · have hs' : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ s.ne_zero
    linear_combination x 0 0 * x 1 0 * hs'
  · have hs' : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ s.ne_zero
    linear_combination x 0 1 * x 1 1 * hs'
  · have hs' : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ s.ne_zero
    linear_combination (x 0 0 * x 1 1 + x 0 1 * x 1 0) * hs'

private lemma phi_w2 (x : Mat2) :
    phi1 (w2 * x) = -phi1 x ∧ phi2 (w2 * x) = -phi2 x ∧ phi3 (w2 * x) = -phi3 x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [phi1, phi2, phi3, w2, m2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2_same_phi {x y : Mat2} (hx : IsSL2 x) (hy : IsSL2 y)
    (h1 : phi1 x = phi1 y) (h2 : phi2 x = phi2 y) (h3 : phi3 x = phi3 y) :
    ∃ s : ℂˣ, y = diag2 s * x := by
  rw [IsSL2] at hx hy; simp only [phi1, phi2, phi3] at h1 h2 h3
  have had : x 0 0 * x 1 1 = y 0 0 * y 1 1 := by linear_combination (h3 + hx - hy) / 2
  have hbc : x 0 1 * x 1 0 = y 0 1 * y 1 0 := by linear_combination (h3 - hx + hy) / 2
  by_cases ha : x 0 0 ≠ 0
  · have hya : y 0 0 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h1 had
      have hc : x 1 0 = 0 := (mul_eq_zero.mp h1).resolve_left ha
      have hd : x 1 1 = 0 := (mul_eq_zero.mp had).resolve_left ha
      rw [hc, hd] at hx; norm_num at hx
    let s : ℂˣ := Units.mk0 (y 0 0 / x 0 0) (div_ne_zero hya ha)
    refine ⟨s, mat2_ext ?_ ?_ ?_ ?_⟩ <;>
      simp [diag2, m2, s, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (div_mul_cancel₀ _ ha).symm
    · by_cases hd : x 1 1 ≠ 0
      · have hyd : y 1 1 = x 0 0 * x 1 1 / y 0 0 := (eq_div_iff hya).mpr (mul_comm (y 0 0) _ ▸ had.symm)
        have hyd0 : y 1 1 ≠ 0 := by rw [hyd]; exact div_ne_zero (mul_ne_zero ha hd) hya
        apply mul_right_cancel₀ hyd0
        rw [← h2, hyd]; field_simp [ha, hya]
      · push_neg at hd
        have hc : x 1 0 ≠ 0 := fun h0 => by rw [hd, h0] at hx; norm_num at hx
        have hyc : y 1 0 = x 0 0 * x 1 0 / y 0 0 := (eq_div_iff hya).mpr (mul_comm (y 0 0) _ ▸ h1.symm)
        have hyc0 : y 1 0 ≠ 0 := by rw [hyc]; exact div_ne_zero (mul_ne_zero ha hc) hya
        apply mul_right_cancel₀ hyc0
        rw [← hbc, hyc]; field_simp [ha, hya]
    · apply mul_left_cancel₀ hya; rw [← h1]; field_simp [ha, hya]
    · apply mul_left_cancel₀ hya; rw [← had]; field_simp [ha, hya]
  · push_neg at ha
    have hb : x 0 1 ≠ 0 := fun h0 => by rw [ha, h0] at hx; norm_num at hx
    have hc : x 1 0 ≠ 0 := fun h0 => by rw [ha, h0] at hx; norm_num at hx
    have hyb : y 0 1 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hbc; exact mul_ne_zero hb hc hbc
    have hyc : y 1 0 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hbc; exact mul_ne_zero hb hc hbc
    have hya : y 0 0 = 0 := (mul_eq_zero.mp (by rw [← h1, ha, zero_mul])).resolve_right hyc
    let s : ℂˣ := Units.mk0 (y 0 1 / x 0 1) (div_ne_zero hyb hb)
    refine ⟨s, mat2_ext (by simp [diag2, m2, s, Matrix.mul_apply, Fin.sum_univ_two, ha, hya])
      ?_ ?_ ?_⟩ <;> simp [diag2, m2, s, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (div_mul_cancel₀ _ hb).symm
    · apply mul_left_cancel₀ hyb; rw [← hbc]; field_simp [hb, hyb]
    · apply mul_left_cancel₀ hyb; rw [← h2]; field_simp [hb, hyb]

private lemma isReg_of_poly (p : MvPolynomial (Fin 6 × Fin 6) ℂ) :
    IsRegularOnGL ℂ (groupG : Set GL6)
      (fun g => aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) p) :=
  ⟨p, 0, fun _ _ => by simp⟩

private lemma isQuasiAffine_H : IsQuasiAffineQuotient ℂ groupG groupH := by
  rintro _ ⟨x₁, y₁, hx₁, hy₁, z₁, rfl⟩ _ ⟨x₂, y₂, hx₂, hy₂, z₂, rfl⟩ hsep
  have hinvH : ∀ (q : MvPolynomial (Fin 6 × Fin 6) ℂ),
      (∀ (x y : Mat2) (hx : IsSL2 x) (hy : IsSL2 y) (z : ℂˣ) (s₁ s₂ : ℂˣ),
        aeval (fun ij : Fin 6 × Fin 6 =>
          (mkG (diag2 s₁ * x) (diag2 s₂ * y) (isSL2_mul (isSL2_diag2 s₁) hx)
            (isSL2_mul (isSL2_diag2 s₂) hy) z).1 ij.1 ij.2) q =
        aeval (fun ij : Fin 6 × Fin 6 => (mkG x y hx hy z).1 ij.1 ij.2) q) →
      (∀ (x y : Mat2) (hx : IsSL2 x) (hy : IsSL2 y) (z : ℂˣ),
        aeval (fun ij : Fin 6 × Fin 6 =>
          (mkG (w2 * x) (w2 * y) (isSL2_mul isSL2_w2 hx)
            (isSL2_mul isSL2_w2 hy) (-z)).1 ij.1 ij.2) q =
        -aeval (fun ij : Fin 6 × Fin 6 => (mkG x y hx hy z).1 ij.1 ij.2) q) →
      (z₁ : ℂ) * aeval (fun ij : Fin 6 × Fin 6 => (mkG x₁ y₁ hx₁ hy₁ z₁).1 ij.1 ij.2) q =
      (z₂ : ℂ) * aeval (fun ij : Fin 6 × Fin 6 => (mkG x₂ y₂ hx₂ hy₂ z₂).1 ij.1 ij.2) q := by
    intro q hD hW
    have hh := hsep (fun g => aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) (X (4, 4) * q))
        (isReg_of_poly _) (by
          rintro _ ⟨h₁, h₂, hh₁, hh₂, z₀, hz₀, rfl⟩ _ ⟨x, y, hx, hy, z, rfl⟩
          rcases hz₀ with ⟨rfl, d₁, d₂⟩ | ⟨rfl, a₁, a₂⟩
          · obtain ⟨s₁, rfl⟩ := diag2_eq_of_isDiag2 hh₁ d₁
            obtain ⟨s₂, rfl⟩ := diag2_eq_of_isDiag2 hh₂ d₂
            rw [mkG_mul, one_mul, map_mul, map_mul, aeval_X, aeval_X, hD]; rfl
          · obtain ⟨s₁, rfl⟩ := anti2_eq_diag2_mul_w2 hh₁ a₁
            obtain ⟨s₂, rfl⟩ := anti2_eq_diag2_mul_w2 hh₂ a₂
            have ha1 : diag2 s₁ * w2 * x = diag2 s₁ * (w2 * x) := Matrix.mul_assoc _ _ _
            have ha2 : diag2 s₂ * w2 * y = diag2 s₂ * (w2 * y) := Matrix.mul_assoc _ _ _
            have hmeq : mkG (diag2 s₁ * w2 * x) (diag2 s₂ * w2 * y)
                (isSL2_mul hh₁ hx) (isSL2_mul hh₂ hy) (-1 * z) =
                mkG (diag2 s₁ * (w2 * x)) (diag2 s₂ * (w2 * y))
                (isSL2_mul (isSL2_diag2 s₁) (isSL2_mul isSL2_w2 hx))
                (isSL2_mul (isSL2_diag2 s₂) (isSL2_mul isSL2_w2 hy)) (-z) :=
              Units.ext (by simp only [mkG, ha1, ha2, neg_one_mul])
            rw [mkG_mul, hmeq, map_mul, map_mul, aeval_X, aeval_X,
              hD (w2 * x) (w2 * y) (isSL2_mul isSL2_w2 hx) (isSL2_mul isSL2_w2 hy) (-z) s₁ s₂,
              hW x y hx hy z]
            change (-(z : ℂ)) * (-_) = (z : ℂ) * _; ring)
    change aeval (fun ij : Fin 6 × Fin 6 => (mkG x₁ y₁ hx₁ hy₁ z₁).1 ij.1 ij.2) (X (4, 4) * q) =
      aeval (fun ij : Fin 6 × Fin 6 => (mkG x₂ y₂ hx₂ hy₂ z₂).1 ij.1 ij.2) (X (4, 4) * q) at hh
    rw [map_mul, map_mul, aeval_X, aeval_X] at hh; exact hh
  have hzsq : (z₁ : ℂ) ^ 2 = (z₂ : ℂ) ^ 2 := by
    simpa [sq, mkG, rawMat] using (hinvH (X (4, 4)) (fun _ _ _ _ _ _ _ => by simp [mkG, rawMat])
      (fun _ _ _ _ _ => by simp [mkG, rawMat]))
  have ep1 : ∀ (a b : Mat2) (ha : IsSL2 a) (hb : IsSL2 b) (w : ℂˣ) (i j : Fin 2),
      aeval (fun ij : Fin 6 × Fin 6 => (mkG a b ha hb w).1 ij.1 ij.2) (p1Poly i j) = a i j :=
    fun a b ha hb w i j => by rw [aeval_p1Poly]; simp [mkG, proj1_rawMat]
  have ep2 : ∀ (a b : Mat2) (ha : IsSL2 a) (hb : IsSL2 b) (w : ℂˣ) (i j : Fin 2),
      aeval (fun ij : Fin 6 × Fin 6 => (mkG a b ha hb w).1 ij.1 ij.2) (p2Poly i j) = b i j :=
    fun a b ha hb w i j => by rw [aeval_p2Poly]; simp [mkG, proj2_rawMat]
  have get1 : (z₁ : ℂ) * phi1 x₁ = (z₂ : ℂ) * phi1 x₂ ∧
      (z₁ : ℂ) * phi2 x₁ = (z₂ : ℂ) * phi2 x₂ ∧
      (z₁ : ℂ) * phi3 x₁ = (z₂ : ℂ) * phi3 x₂ :=
    ⟨by simpa only [map_mul, ep1, phi1] using (hinvH (p1Poly 0 0 * p1Poly 1 0)
        (fun x _ _ _ _ s₁ _ => by simp only [map_mul, ep1]; exact (phi_diag2 s₁ x).1)
        (fun x _ _ _ _ => by simp only [map_mul, ep1]; exact (phi_w2 x).1)),
     by simpa only [map_mul, ep1, phi2] using (hinvH (p1Poly 0 1 * p1Poly 1 1)
        (fun x _ _ _ _ s₁ _ => by simp only [map_mul, ep1]; exact (phi_diag2 s₁ x).2.1)
        (fun x _ _ _ _ => by simp only [map_mul, ep1]; exact (phi_w2 x).2.1)),
     by simpa only [map_add, map_mul, ep1, phi3] using
        (hinvH (p1Poly 0 0 * p1Poly 1 1 + p1Poly 0 1 * p1Poly 1 0)
        (fun x _ _ _ _ s₁ _ => by simp only [map_add, map_mul, ep1]; exact (phi_diag2 s₁ x).2.2)
        (fun x _ _ _ _ => by simp only [map_add, map_mul, ep1]; exact (phi_w2 x).2.2))⟩
  have get2 : (z₁ : ℂ) * phi1 y₁ = (z₂ : ℂ) * phi1 y₂ ∧
      (z₁ : ℂ) * phi2 y₁ = (z₂ : ℂ) * phi2 y₂ ∧
      (z₁ : ℂ) * phi3 y₁ = (z₂ : ℂ) * phi3 y₂ :=
    ⟨by simpa only [map_mul, ep2, phi1] using (hinvH (p2Poly 0 0 * p2Poly 1 0)
        (fun _ y _ _ _ _ s₂ => by simp only [map_mul, ep2]; exact (phi_diag2 s₂ y).1)
        (fun _ y _ _ _ => by simp only [map_mul, ep2]; exact (phi_w2 y).1)),
     by simpa only [map_mul, ep2, phi2] using (hinvH (p2Poly 0 1 * p2Poly 1 1)
        (fun _ y _ _ _ _ s₂ => by simp only [map_mul, ep2]; exact (phi_diag2 s₂ y).2.1)
        (fun _ y _ _ _ => by simp only [map_mul, ep2]; exact (phi_w2 y).2.1)),
     by simpa only [map_add, map_mul, ep2, phi3] using
        (hinvH (p2Poly 0 0 * p2Poly 1 1 + p2Poly 0 1 * p2Poly 1 0)
        (fun _ y _ _ _ _ s₂ => by simp only [map_add, map_mul, ep2]; exact (phi_diag2 s₂ y).2.2)
        (fun _ y _ _ _ => by simp only [map_add, map_mul, ep2]; exact (phi_w2 y).2.2))⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzsq with hzeq | hzneg
  · have hz : z₁ = z₂ := Units.ext hzeq; subst hz
    obtain ⟨s₁, rfl⟩ := sl2_same_phi hx₁ hx₂ (mul_left_cancel₀ z₁.ne_zero get1.1)
      (mul_left_cancel₀ z₁.ne_zero get1.2.1) (mul_left_cancel₀ z₁.ne_zero get1.2.2)
    obtain ⟨s₂, rfl⟩ := sl2_same_phi hy₁ hy₂ (mul_left_cancel₀ z₁.ne_zero get2.1)
      (mul_left_cancel₀ z₁.ne_zero get2.2.1) (mul_left_cancel₀ z₁.ne_zero get2.2.2)
    exact ⟨mkG (diag2 s₁) (diag2 s₂) (isSL2_diag2 s₁) (isSL2_diag2 s₂) 1,
      isIdentityComponent_H0.1 ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, by simp [mkG_mul]⟩
  · have hz : z₂ = -z₁ := Units.ext (by change (z₂ : ℂ) = -(z₁ : ℂ); linear_combination hzneg)
    subst hz
    have neg_c : ∀ a b : ℂ, (z₁ : ℂ) * a = -(z₁ : ℂ) * b → -a = b := fun a b h =>
      mul_left_cancel₀ z₁.ne_zero (by linear_combination -h)
    obtain ⟨s₁, hs₁⟩ := sl2_same_phi (isSL2_mul isSL2_w2 hx₁) hx₂
      ((phi_w2 x₁).1.trans (neg_c _ _ get1.1)) ((phi_w2 x₁).2.1.trans (neg_c _ _ get1.2.1))
      ((phi_w2 x₁).2.2.trans (neg_c _ _ get1.2.2))
    obtain ⟨s₂, hs₂⟩ := sl2_same_phi (isSL2_mul isSL2_w2 hy₁) hy₂
      ((phi_w2 y₁).1.trans (neg_c _ _ get2.1)) ((phi_w2 y₁).2.1.trans (neg_c _ _ get2.2.1))
      ((phi_w2 y₁).2.2.trans (neg_c _ _ get2.2.2))
    subst hs₁; subst hs₂
    exact ⟨mkG (diag2 s₁) (diag2 s₂) (isSL2_diag2 s₁) (isSL2_diag2 s₂) 1 * hStar,
      groupH.mul_mem (isIdentityComponent_H0.1 ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩)
        hStar_mem_H, by simp [hStar, mkG_mul, mul_assoc]⟩

/-! ### Part 5: Spherical Weights, Knop Root Monoid, and Distinguished Spherical Roots -/

/-- Algebraic characters of `ℂ` and `ℂˣ`: every nowhere-zero polynomial on `ℂ` is constant, and
every nowhere-zero Laurent polynomial `t ↦ P(t) / t^m` on `ℂˣ` is `c · t^d`. -/
private lemma poly_eq_C_of_forall_ne_zero {P : Polynomial ℂ} (h : ∀ t : ℂ, P.eval t ≠ 0) :
    P = Polynomial.C (P.eval 0) := by
  by_cases hdeg : P.degree ≤ 0
  · rw [Polynomial.eq_C_of_degree_le_zero hdeg]; simp
  · push_neg at hdeg
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg.ne'
    exact absurd hr (h r)

private lemma poly_eq_C_mul_X_pow_aux : ∀ (n : ℕ) (P : Polynomial ℂ), P.natDegree = n →
    (∀ t : ℂ, t ≠ 0 → P.eval t ≠ 0) → ∃ (c : ℂ) (k : ℕ), P = Polynomial.C c * Polynomial.X ^ k
  | 0, P, hn, _ => ⟨P.coeff 0, 0, by simpa using Polynomial.eq_C_of_natDegree_eq_zero hn⟩
  | n + 1, P, hn, h => by
    have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hn
    have hdeg : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hP0, hn]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
    have hr0 : r = 0 := by_contra fun hne => h r hne hr
    subst hr0
    rcases (show Polynomial.X ∣ P by simpa using Polynomial.dvd_iff_isRoot.mpr hr) with ⟨Q, rfl⟩
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hP0
    have hQn : Q.natDegree = n := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQ0, Polynomial.natDegree_X, add_comm] at hn
      exact Nat.succ.inj hn
    obtain ⟨c, k, rfl⟩ := poly_eq_C_mul_X_pow_aux n Q hQn (fun t ht hQt => h t ht (by simp [hQt]))
    exact ⟨c, k + 1, by rw [pow_succ]; ring⟩

private lemma units_char_eq_zpow (ψ : ℂˣ →* ℂˣ) (P : Polynomial ℂ) (m : ℕ)
    (hP : ∀ t : ℂˣ, (ψ t : ℂ) * (t : ℂ) ^ m = P.eval (t : ℂ)) :
    ∃ d : ℤ, ∀ t : ℂˣ, ψ t = t ^ d := by
  obtain ⟨c, k, rfl⟩ := poly_eq_C_mul_X_pow_aux P.natDegree P rfl fun t ht => by
    change P.eval (Units.mk0 t ht : ℂ) ≠ 0
    rw [← hP (Units.mk0 t ht)]
    exact mul_ne_zero (ψ _).ne_zero (pow_ne_zero m ht)
  have hc1 : c = 1 := by simpa using (hP 1).symm
  subst hc1
  refine ⟨(k : ℤ) - (m : ℤ), fun t => Units.ext ?_⟩
  have h := hP t
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_mul] at h
  rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ t.ne_zero, zpow_natCast, zpow_natCast]
  exact (eq_div_iff (pow_ne_zero m t.ne_zero)).mpr h

/-- Extracting units `(b₁ 0 0, b₂ 0 0, z)` from any `b ∈ groupB`. -/
noncomputable def bCoord1 (b : groupB) : ℂˣ :=
  Units.mk0 (proj1 b.1.1 0 0) (by
    rcases b.2 with ⟨x₁, x₂, hx₁, _, z, k₁, _, hb⟩
    simp only [hb, mkG, proj1_rawMat]
    intro h0; rw [IsSL2, h0, k₁] at hx₁; norm_num at hx₁)

noncomputable def bCoord2 (b : groupB) : ℂˣ :=
  Units.mk0 (proj2 b.1.1 0 0) (by
    rcases b.2 with ⟨x₁, x₂, _, hx₂, z, _, k₂, hb⟩
    simp only [hb, mkG, proj2_rawMat]
    intro h0; rw [IsSL2, h0, k₂] at hx₂; norm_num at hx₂)

noncomputable def bCoord3 (b : groupB) : ℂˣ :=
  Units.mk0 (b.1.1 4 4) (by
    rcases b.2 with ⟨_, _, _, _, z, _, _, hb⟩; simp [hb, mkG, rawMat])

/-- The character `charB c₁ c₂ c₃ : groupB →* ℂˣ` sending `(b₁, b₂, z) ↦ t₁^(2 c₁) t₂^(2 c₂) z^c₃`. -/
noncomputable def charB (c₁ c₂ c₃ : ℤ) : groupB →* ℂˣ where
  toFun b := bCoord1 b ^ (2 * c₁) * bCoord2 b ^ (2 * c₂) * bCoord3 b ^ c₃
  map_one' := by
    have h1 : bCoord1 1 = 1 := Units.ext (by change proj1 (1 : GL6).1 0 0 = 1; simp [← mkG_one, mkG, proj1_rawMat])
    have h2 : bCoord2 1 = 1 := Units.ext (by change proj2 (1 : GL6).1 0 0 = 1; simp [← mkG_one, mkG, proj2_rawMat])
    have h3 : bCoord3 1 = 1 := Units.ext rfl
    simp [h1, h2, h3]
  map_mul' a b := by
    rcases a.2 with ⟨x₁, x₂, hx₁, hx₂, z₁, k₁, k₂, ha⟩
    rcases b.2 with ⟨y₁, y₂, hy₁, hy₂, z₂, l₁, l₂, hb⟩
    have hab : (a * b).1 = mkG (x₁ * y₁) (x₂ * y₂) (isSL2_mul hx₁ hy₁)
        (isSL2_mul hx₂ hy₂) (z₁ * z₂) := by change a.1 * b.1 = _; rw [ha, hb, mkG_mul]
    have e1 : bCoord1 (a * b) = bCoord1 a * bCoord1 b := Units.ext (by
      simp [bCoord1, hab, ha, hb, mkG, proj1_rawMat, Matrix.mul_apply, Fin.sum_univ_two, l₁])
    have e2 : bCoord2 (a * b) = bCoord2 a * bCoord2 b := Units.ext (by
      simp [bCoord2, hab, ha, hb, mkG, proj2_rawMat, Matrix.mul_apply, Fin.sum_univ_two, l₂])
    have e3 : bCoord3 (a * b) = bCoord3 a * bCoord3 b := Units.ext (by
      simp [bCoord3, hab, ha, hb, mkG, rawMat])
    rw [e1, e2, e3, mul_zpow, mul_zpow, mul_zpow]
    simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma charB_mkG (c₁ c₂ c₃ : ℤ) {x₁ x₂ : Mat2} (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂)
    (z : ℂˣ) (k₁ : x₁ 1 0 = 0) (k₂ : x₂ 1 0 = 0) :
    (charB c₁ c₂ c₃ ⟨mkG x₁ x₂ hx₁ hx₂ z, ⟨x₁, x₂, hx₁, hx₂, z, k₁, k₂, rfl⟩⟩ : ℂ) =
      (x₁ 0 0) ^ (2 * c₁) * (x₂ 0 0) ^ (2 * c₂) * (z : ℂ) ^ c₃ := by
  simp [charB, bCoord1, bCoord2, bCoord3, mkG, proj1_rawMat, proj2_rawMat, rawMat]

private lemma charB_mul (a₁ a₂ a₃ b₁ b₂ b₃ : ℤ) :
    charB a₁ a₂ a₃ * charB b₁ b₂ b₃ = charB (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  ext b
  simp only [MonoidHom.mul_apply, charB, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    mul_add, zpow_add]
  ring

private lemma charB_inv (a₁ a₂ a₃ : ℤ) :
    (charB a₁ a₂ a₃)⁻¹ = charB (-a₁) (-a₂) (-a₃) := by
  ext b
  simp only [MonoidHom.inv_apply, charB, MonoidHom.coe_mk, OneHom.coe_mk, mul_neg, zpow_neg,
    Units.val_mul, Units.val_inv_eq_inv_val, _root_.mul_inv_rev]
  ring

private lemma charB_pow (a₁ a₂ a₃ : ℤ) (m : ℕ) :
    charB a₁ a₂ a₃ ^ m = charB (m * a₁) (m * a₂) (m * a₃) := by
  induction m with
  | zero => ext b; simp [charB]
  | succ m ih =>
    have hps : charB a₁ a₂ a₃ ^ (m + 1) = charB a₁ a₂ a₃ ^ m * charB a₁ a₂ a₃ := by
      ext b; simp [pow_succ]
    rw [hps, ih, charB_mul]; push_cast; congr 1 <;> ring

private lemma zpow_two_eq_one {d : ℤ} (h : (2 : ℂ) ^ d = 1) : d = 0 := by
  have hr : (2 : ℝ) ^ d = 1 := by
    have h1 : (((2 : ℝ) ^ d : ℝ) : ℂ) = 1 := by simpa using h
    exact_mod_cast h1
  exact (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp
    (hr.trans (zpow_zero 2).symm)

private lemma charB_inj {a₁ a₂ a₃ b₁ b₂ b₃ : ℤ}
    (h : charB a₁ a₂ a₃ = charB b₁ b₂ b₃) : a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  let s : ℂˣ := Units.mk0 2 (by norm_num)
  have e1 : (2 : ℂ) ^ (2 * a₁) = (2 : ℂ) ^ (2 * b₁) := by
    have := congrArg (fun χ : groupB →* ℂˣ =>
      (χ ⟨mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1, ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ : ℂ)) h
    simpa [charB_mkG, diag2, m2, s] using this
  have e2 : (2 : ℂ) ^ (2 * a₂) = (2 : ℂ) ^ (2 * b₂) := by
    have := congrArg (fun χ : groupB →* ℂˣ =>
      (χ ⟨mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1, ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ : ℂ)) h
    simpa [charB_mkG, diag2, m2, s] using this
  have e3 : (2 : ℂ) ^ a₃ = (2 : ℂ) ^ b₃ := by
    have := congrArg (fun χ : groupB →* ℂˣ =>
      (χ ⟨mkG 1 1 isSL2_one isSL2_one s, ⟨_, _, _, _, s, rfl, rfl, rfl⟩⟩ : ℂ)) h
    simpa [charB_mkG, s] using this
  have zeq : ∀ x y : ℤ, (2 : ℂ) ^ x = (2 : ℂ) ^ y → x = y := fun x y hxy =>
    sub_eq_zero.mp (zpow_two_eq_one (by rw [zpow_sub₀ (by norm_num), hxy, div_self (zpow_ne_zero _ (by norm_num))]))
  have r1 := zeq _ _ e1; have r2 := zeq _ _ e2; have r3 := zeq _ _ e3
  exact ⟨by omega, by omega, r3⟩

private lemma isAlgCharacter_iff (χ : groupB →* ℂˣ) :
    IsAlgCharacter ℂ groupB χ ↔ ∃ d₁ d₂ d₃ : ℤ, ∀ b : groupB,
      χ b = bCoord1 b ^ d₁ * bCoord2 b ^ d₂ * bCoord3 b ^ d₃ := by
  constructor
  · rintro ⟨f, ⟨p, r, hp⟩, hf⟩
    have evalB : ∀ b : groupB, (χ b : ℂ) = aeval (fun ij : Fin 6 × Fin 6 => b.1.1 ij.1 ij.2) p :=
      fun b => by
        rcases b.2 with ⟨x₁, x₂, hx₁, hx₂, z, _, _, hb⟩
        have h := hp b.1 b.2
        rw [hf b, hb, det_mkG, one_pow, mul_one] at h
        rwa [← hb] at h
    have mkPull : ∀ (γ : ℂ → groupB) (E : Fin 6 → Fin 6 → Polynomial ℂ) (m : ℕ),
        (∀ t, t ≠ 0 → ∀ i j, (γ t).1.1 i j * t ^ m = (E i j).eval t) →
        ∃ (Q : Polynomial ℂ) (N : ℕ), ∀ t, t ≠ 0 → (χ (γ t) : ℂ) * t ^ N = Q.eval t := by
      intro γ E m hE
      have aux : ∀ q : MvPolynomial (Fin 6 × Fin 6) ℂ, ∃ (Q : Polynomial ℂ) (N : ℕ),
          ∀ t, t ≠ 0 → aeval (fun ij : Fin 6 × Fin 6 => (γ t).1.1 ij.1 ij.2) q * t ^ N = Q.eval t := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => exact ⟨Polynomial.C c, 0, fun _ _ => by simp⟩
        | add q₁ q₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨Q₁, N₁, h₁⟩; rcases ih₂ with ⟨Q₂, N₂, h₂⟩
          exact ⟨Q₁ * Polynomial.X ^ N₂ + Q₂ * Polynomial.X ^ N₁, N₁ + N₂, fun t ht => by
            have e1 : aeval (fun ij : Fin 6 × Fin 6 => (γ t).1.1 ij.1 ij.2) q₁ * t ^ (N₁ + N₂) =
                Q₁.eval t * t ^ N₂ := by rw [pow_add, ← mul_assoc, h₁ t ht]
            have e2 : aeval (fun ij : Fin 6 × Fin 6 => (γ t).1.1 ij.1 ij.2) q₂ * t ^ (N₁ + N₂) =
                Q₂.eval t * t ^ N₁ := by rw [pow_add, mul_comm (t ^ N₁), ← mul_assoc, h₂ t ht]
            rw [map_add, add_mul, e1, e2]; simp⟩
        | mul_X q ij ih =>
          rcases ih with ⟨Q, N, hQ⟩
          exact ⟨Q * E ij.1 ij.2, N + m, fun t ht => by
            rw [map_mul, aeval_X, pow_add, mul_mul_mul_comm, hQ t ht, hE t ht]; simp⟩
      obtain ⟨Q, N, hQ⟩ := aux p
      exact ⟨Q, N, fun t ht => by rw [evalB]; exact hQ t ht⟩

    -- Trivial on `unipU1` and `unipU2`:
    have hu1 : ∀ t : ℂ, χ ⟨mkG (unipU t) 1 (isSL2_unipU t) isSL2_one 1,
        ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ = 1 := fun t => by
      obtain ⟨E, hE⟩ := poly_unipU1
      let Q : Polynomial ℂ := aeval (fun ij : Fin 6 × Fin 6 => E ij.1 ij.2) p
      have hev : ∀ s : ℂ, (χ ⟨mkG (unipU s) 1 (isSL2_unipU s) isSL2_one 1,
          ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ : ℂ) = Q.eval s := fun s => by
        rw [evalB]; simp only [Q]
        exact eval_aeval_poly E _ s (hE s) p
      have hQ := poly_eq_C_of_forall_ne_zero fun s => (hev s) ▸ (χ _).ne_zero
      have h0 : Q.eval 0 = 1 := by
        rw [← hev 0]
        have : (⟨mkG (unipU 0) 1 (isSL2_unipU 0) isSL2_one 1,
            ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ : groupB) = 1 :=
          Subtype.ext (by have : unipU 0 = 1 := mat2_ext rfl rfl rfl rfl; simp [this, mkG_one])
        rw [this, map_one]; rfl
      exact Units.ext (by rw [hev t, hQ, h0, Polynomial.eval_C]; rfl)
    have hu2 : ∀ t : ℂ, χ ⟨mkG 1 (unipU t) isSL2_one (isSL2_unipU t) 1,
        ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ = 1 := fun t => by
      obtain ⟨E, hE⟩ := poly_unipU2
      let Q : Polynomial ℂ := aeval (fun ij : Fin 6 × Fin 6 => E ij.1 ij.2) p
      have hev : ∀ s : ℂ, (χ ⟨mkG 1 (unipU s) isSL2_one (isSL2_unipU s) 1,
          ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ : ℂ) = Q.eval s := fun s => by
        rw [evalB]; simp only [Q]
        exact eval_aeval_poly E _ s (hE s) p
      have hQ := poly_eq_C_of_forall_ne_zero fun s => (hev s) ▸ (χ _).ne_zero
      have h0 : Q.eval 0 = 1 := by
        rw [← hev 0]
        have : (⟨mkG 1 (unipU 0) isSL2_one (isSL2_unipU 0) 1,
            ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ : groupB) = 1 :=
          Subtype.ext (by have : unipU 0 = 1 := mat2_ext rfl rfl rfl rfl; simp [this, mkG_one])
        rw [this, map_one]; rfl
      exact Units.ext (by rw [hev t, hQ, h0, Polynomial.eval_C]; rfl)
    -- Characters on `T1`, `T2`, `Gm`:
    let emb1 : ℂˣ →* groupB :=
      { toFun := fun s => ⟨mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1, ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩
        map_one' := Subtype.ext (by have : diag2 1 = 1 := mat2_ext rfl rfl rfl rfl; simp [this, mkG_one])
        map_mul' := fun a b => Subtype.ext (by
          have hd : diag2 (a * b) = diag2 a * diag2 b := by
            refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [diag2, m2_mul, m2, mul_comm]
          exact (Units.ext (by simp only [mkG, hd, mul_one]) : _).trans
            (mkG_mul (isSL2_diag2 a) isSL2_one (isSL2_diag2 b) isSL2_one 1 1).symm) }
    let emb2 : ℂˣ →* groupB :=
      { toFun := fun s => ⟨mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1, ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩
        map_one' := Subtype.ext (by have : diag2 1 = 1 := mat2_ext rfl rfl rfl rfl; simp [this, mkG_one])
        map_mul' := fun a b => Subtype.ext (by
          have hd : diag2 (a * b) = diag2 a * diag2 b := by
            refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [diag2, m2_mul, m2, mul_comm]
          exact (Units.ext (by simp only [mkG, hd, mul_one]) : _).trans
            (mkG_mul isSL2_one (isSL2_diag2 a) isSL2_one (isSL2_diag2 b) 1 1).symm) }
    let emb3 : ℂˣ →* groupB :=
      { toFun := fun z => ⟨mkG 1 1 isSL2_one isSL2_one z, ⟨_, _, _, _, z, rfl, rfl, rfl⟩⟩
        map_one' := Subtype.ext mkG_one
        map_mul' := fun a b => Subtype.ext (by
          exact (Units.ext (by simp only [mkG, mul_one]) : _).trans
            (mkG_mul isSL2_one isSL2_one isSL2_one isSL2_one a b).symm) }
    obtain ⟨E₁, hE₁⟩ := poly_rawMat1 !![Polynomial.X ^ 2, 0; 0, 1] 1
      (fun t => if ht : t ≠ 0 then diag2 (Units.mk0 t ht) else 0)
      (fun t ht i j => by fin_cases i <;> fin_cases j <;> simp [diag2, m2, ht, sq, inv_mul_cancel₀ ht])
    obtain ⟨Q₁, N₁, hQ₁⟩ := mkPull (fun t => if ht : t ≠ 0 then emb1 (Units.mk0 t ht) else 1) E₁ 1
      (fun t ht i j => by simpa [emb1, mkG, ht] using hE₁ t ht i j)
    obtain ⟨d₁, hd₁⟩ := units_char_eq_zpow (χ.comp emb1) Q₁ N₁
      (fun s => by simpa [s.ne_zero] using hQ₁ (s : ℂ) s.ne_zero)
    obtain ⟨E₂, hE₂⟩ := poly_rawMat2 !![Polynomial.X ^ 2, 0; 0, 1] 1
      (fun t => if ht : t ≠ 0 then diag2 (Units.mk0 t ht) else 0)
      (fun t ht i j => by fin_cases i <;> fin_cases j <;> simp [diag2, m2, ht, sq, inv_mul_cancel₀ ht])
    obtain ⟨Q₂, N₂, hQ₂⟩ := mkPull (fun t => if ht : t ≠ 0 then emb2 (Units.mk0 t ht) else 1) E₂ 1
      (fun t ht i j => by simpa [emb2, mkG, ht] using hE₂ t ht i j)
    obtain ⟨d₂, hd₂⟩ := units_char_eq_zpow (χ.comp emb2) Q₂ N₂
      (fun s => by simpa [s.ne_zero] using hQ₂ (s : ℂ) s.ne_zero)
    obtain ⟨Q₃, N₃, hQ₃⟩ := mkPull (fun t => if ht : t ≠ 0 then emb3 (Units.mk0 t ht) else 1)
      (fun i j => match i.1, j.1 with
        | 0, 0 => Polynomial.X | 1, 1 => Polynomial.X | 2, 2 => Polynomial.X | 3, 3 => Polynomial.X
        | 4, 4 => Polynomial.X ^ 2 | 5, 5 => 1 | _, _ => 0) 1
      (fun t ht i j => by fin_cases i <;> fin_cases j <;> simp [emb3, mkG, rawMat, ht, sq, inv_mul_cancel₀ ht])
    obtain ⟨d₃, hd₃⟩ := units_char_eq_zpow (χ.comp emb3) Q₃ N₃
      (fun z => by simpa [z.ne_zero] using hQ₃ (z : ℂ) z.ne_zero)
    refine ⟨d₁, d₂, d₃, fun b => ?_⟩
    rcases b.2 with ⟨x₁, x₂, hx₁, hx₂, z, k₁, k₂, hb⟩
    have s1 : bCoord1 b = Units.mk0 (x₁ 0 0) (by intro h0; rw [IsSL2, h0, k₁] at hx₁; norm_num at hx₁) :=
      Units.ext (by simp [bCoord1, hb, mkG, proj1_rawMat])
    have s2 : bCoord2 b = Units.mk0 (x₂ 0 0) (by intro h0; rw [IsSL2, h0, k₂] at hx₂; norm_num at hx₂) :=
      Units.ext (by simp [bCoord2, hb, mkG, proj2_rawMat])
    have s3 : bCoord3 b = z := Units.ext (by simp [bCoord3, hb, mkG, rawMat])
    have fac1 : x₁ = diag2 (bCoord1 b) * unipU (x₁ 0 1 / (bCoord1 b : ℂ)) := by
      have hd : x₁ 1 1 = (bCoord1 b : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right
        (by rw [s1]; simp; rw [IsSL2, k₁] at hx₁; linear_combination hx₁)
      have hv : (bCoord1 b : ℂ) = x₁ 0 0 := by rw [s1]; rfl
      have h10 : x₁ 0 0 ≠ 0 := by rw [← hv]; exact (bCoord1 b).ne_zero
      refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp [diag2, unipU, m2_mul, m2, k₁, hd, hv, mul_div_cancel₀ _ h10]
    have fac2 : x₂ = diag2 (bCoord2 b) * unipU (x₂ 0 1 / (bCoord2 b : ℂ)) := by
      have hd : x₂ 1 1 = (bCoord2 b : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right
        (by rw [s2]; simp; rw [IsSL2, k₂] at hx₂; linear_combination hx₂)
      have hv : (bCoord2 b : ℂ) = x₂ 0 0 := by rw [s2]; rfl
      have h20 : x₂ 0 0 ≠ 0 := by rw [← hv]; exact (bCoord2 b).ne_zero
      refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp [diag2, unipU, m2_mul, m2, k₂, hd, hv, mul_div_cancel₀ _ h20]
    have hbfac : b = emb1 (bCoord1 b) *
        ⟨mkG (unipU (x₁ 0 1 / (bCoord1 b : ℂ))) 1 (isSL2_unipU _) isSL2_one 1,
          ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩ *
        (emb2 (bCoord2 b) *
          ⟨mkG 1 (unipU (x₂ 0 1 / (bCoord2 b : ℂ))) isSL2_one (isSL2_unipU _) 1,
            ⟨_, _, _, _, 1, rfl, rfl, rfl⟩⟩) * emb3 z := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, emb1, emb2, emb3, MonoidHom.coe_mk, OneHom.coe_mk,
        mkG_mul, mul_one, one_mul]
      rw [hb]; exact Units.ext (by simp only [mkG, ← fac1, ← fac2])
    have hblhs := congrArg χ hbfac
    have e1 : χ (emb1 (bCoord1 b)) = bCoord1 b ^ d₁ := hd₁ (bCoord1 b)
    have e2 : χ (emb2 (bCoord2 b)) = bCoord2 b ^ d₂ := hd₂ (bCoord2 b)
    have e3 : χ (emb3 z) = z ^ d₃ := hd₃ z
    rw [map_mul, map_mul, map_mul, map_mul, hu1, hu2, mul_one, mul_one, e1, e2, e3, ← s3] at hblhs
    exact hblhs
  · rintro ⟨d₁, d₂, d₃, hχ⟩
    let q1 : MvPolynomial (Fin 6 × Fin 6) ℂ := if 0 ≤ d₁ then p1Poly 0 0 ^ d₁.natAbs else p1Poly 1 1 ^ d₁.natAbs
    let q2 : MvPolynomial (Fin 6 × Fin 6) ℂ := if 0 ≤ d₂ then p2Poly 0 0 ^ d₂.natAbs else p2Poly 1 1 ^ d₂.natAbs
    let q3 : MvPolynomial (Fin 6 × Fin 6) ℂ := if 0 ≤ d₃ then X (4, 4) ^ d₃.natAbs else X (5, 5) ^ d₃.natAbs
    refine ⟨fun g => aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) (q1 * q2 * q3),
      ⟨q1 * q2 * q3, 0, fun _ _ => by simp⟩, fun b => ?_⟩
    rw [hχ b]
    rcases b.2 with ⟨x₁, x₂, hx₁, hx₂, z, k₁, k₂, hb⟩
    have inv1 : x₁ 1 1 = (bCoord1 b : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right (by
      simp [bCoord1, hb, mkG, proj1_rawMat]; rw [IsSL2, k₁] at hx₁; linear_combination hx₁)
    have inv2' : x₂ 1 1 = (bCoord2 b : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right (by
      simp [bCoord2, hb, mkG, proj2_rawMat]; rw [IsSL2, k₂] at hx₂; linear_combination hx₂)
    have evpow : ∀ (u : ℂˣ) (d : ℤ) (qpos qneg : MvPolynomial (Fin 6 × Fin 6) ℂ),
        aeval (fun ij : Fin 6 × Fin 6 => b.1.1 ij.1 ij.2) qpos = (u : ℂ) →
        aeval (fun ij : Fin 6 × Fin 6 => b.1.1 ij.1 ij.2) qneg = (u : ℂ)⁻¹ →
        aeval (fun ij : Fin 6 × Fin 6 => b.1.1 ij.1 ij.2)
          (if 0 ≤ d then qpos ^ d.natAbs else qneg ^ d.natAbs) = (u : ℂ) ^ d := by
      intro u d qp qn hp hn; split_ifs with hd
      · rw [map_pow, hp, ← zpow_natCast, Int.natAbs_of_nonneg hd]
      · rw [map_pow, hn, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
    simp only [map_mul, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rw [evpow (bCoord1 b) d₁ (p1Poly 0 0) (p1Poly 1 1) (aeval_p1Poly _ 0 0)
        (by rw [aeval_p1Poly]; simp [hb, mkG, proj1_rawMat, inv1]),
      evpow (bCoord2 b) d₂ (p2Poly 0 0) (p2Poly 1 1) (aeval_p2Poly _ 0 0)
        (by rw [aeval_p2Poly]; simp [hb, mkG, proj2_rawMat, inv2']),
      evpow (bCoord3 b) d₃ (X (4, 4)) (X (5, 5)) (by simp [bCoord3])
        (by simp [bCoord3, hb, mkG, rawMat])]

/-- Canonical regular `B`-semi-invariant of weight `charB c₁ c₂ c₃` (`c₁, c₂ ≥ 0, c₃ ∈ ℤ`). -/
noncomputable def stdSemi (c₁ c₂ : ℕ) (c₃ : ℤ) (g : GL6) : ℂ :=
  phi1 (proj1 g.1) ^ c₁ * phi1 (proj2 g.1) ^ c₂ * (g.1 4 4) ^ c₃

private lemma isRegSemi_stdSemi (c₁ c₂ : ℕ) (c₃ : ℤ) :
    IsRegBSemiInvariant ℂ groupG groupB groupH0 (charB c₁ c₂ c₃) (stdSemi c₁ c₂ c₃) := by
  refine ⟨(isAlgCharacter_iff _).mpr ⟨2 * c₁, 2 * c₂, c₃, fun _ => rfl⟩, ?_,
    ⟨⟨g0, g0_mem_G⟩, by simp [stdSemi, g0, mkG, proj1_rawMat, proj2_rawMat, rawMat, phi1, u0, m2]⟩,
    ?_, ?_⟩
  · let q3 : MvPolynomial (Fin 6 × Fin 6) ℂ :=
      if 0 ≤ c₃ then X (4, 4) ^ c₃.natAbs else X (5, 5) ^ c₃.natAbs
    refine ⟨(p1Poly 0 0 * p1Poly 1 0) ^ c₁ * (p2Poly 0 0 * p2Poly 1 0) ^ c₂ * q3, 0, ?_⟩
    rintro _ ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    have hq3 : aeval (fun ij : Fin 6 × Fin 6 => (mkG x₁ x₂ hx₁ hx₂ z).1 ij.1 ij.2) q3 =
        (z : ℂ) ^ c₃ := by
      dsimp only [q3]; split_ifs with hc
      · rw [map_pow, aeval_X, ← zpow_natCast, Int.natAbs_of_nonneg hc]; rfl
      · rw [map_pow, aeval_X]
        change (((z⁻¹ : ℂˣ) : ℂ)) ^ c₃.natAbs = (z : ℂ) ^ c₃
        rw [Units.val_inv_eq_inv_val, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
    simp only [pow_zero, mul_one, stdSemi, map_mul, map_pow, hq3, aeval_p1Poly, aeval_p2Poly]
    simp only [mkG, proj1_rawMat, proj2_rawMat, phi1]; rfl
  · rintro ⟨_, ⟨h₁, h₂, hh₁, hh₂, d₁, d₂, rfl⟩⟩ ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩
    obtain ⟨s₁, rfl⟩ := diag2_eq_of_isDiag2 hh₁ d₁
    obtain ⟨s₂, rfl⟩ := diag2_eq_of_isDiag2 hh₂ d₂
    change stdSemi c₁ c₂ c₃ (mkG (diag2 s₁) (diag2 s₂) hh₁ hh₂ 1 * mkG x₁ x₂ hx₁ hx₂ z) = _
    rw [mkG_mul, one_mul]
    simp only [stdSemi, mkG, proj1_rawMat, proj2_rawMat, (phi_diag2 s₁ x₁).1, (phi_diag2 s₂ x₂).1]
    rfl
  · rintro ⟨_, ⟨b₁, b₂, hb₁, hb₂, w, k₁, k₂, rfl⟩⟩ ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩
    have pb : ∀ (x b : Mat2), b 1 0 = 0 → phi1 (x * b) = (b 0 0) ^ 2 * phi1 x := fun x b h0 => by
      simp [phi1, Matrix.mul_apply, Fin.sum_univ_two, h0]; ring
    rw [charB_mkG _ _ _ hb₁ hb₂ w k₁ k₂]
    change stdSemi c₁ c₂ c₃ (mkG x₁ x₂ hx₁ hx₂ z * mkG b₁ b₂ hb₁ hb₂ w) = _
    rw [mkG_mul]
    have e1 : (b₁ 0 0) ^ (2 * (c₁ : ℤ)) = (b₁ 0 0) ^ (2 * c₁) := by
      exact_mod_cast zpow_natCast (b₁ 0 0) (2 * c₁)
    have e2 : (b₂ 0 0) ^ (2 * (c₂ : ℤ)) = (b₂ 0 0) ^ (2 * c₂) := by
      exact_mod_cast zpow_natCast (b₂ 0 0) (2 * c₂)
    have e3 : ((z * w : ℂˣ) : ℂ) ^ c₃ = (z : ℂ) ^ c₃ * (w : ℂ) ^ c₃ := by
      rw [Units.val_mul, mul_zpow]
    simp only [stdSemi, mkG, proj1_rawMat, proj2_rawMat, pb x₁ b₁ k₁, pb x₂ b₂ k₂, mul_pow,
      ← pow_mul, e1, e2]
    change _ * ((z * w : ℂˣ) : ℂ) ^ c₃ = _ * (_ * (z : ℂ) ^ c₃)
    rw [e3]; ring

private lemma sphericalWeights_eq :
    sphericalWeights ℂ groupG groupB groupH0 =
      {χ | ∃ c₁ c₂ c₃ : ℤ, χ = charB c₁ c₂ c₃} := by
  ext χ; constructor
  · rintro ⟨P, Q, halg, hP, hQ, ⟨⟨g₁, hg₁⟩, hPg₁, hQg₁⟩, hH, hB⟩
    obtain ⟨d₁, d₂, d₃, hχ⟩ := (isAlgCharacter_iff χ).mp halg
    -- Show `P g₁ * Q g₁ ≠ 0` holds at some `g_* ∈ groupG \ Z_orb` by irreducibility!
    have hex : ∃ g ∈ groupG, g ∉ glZeroLocus ℂ ℂ {pOrb} ∧ P g ≠ 0 ∧ Q g ≠ 0 := by
      by_contra hall; push_neg at hall
      have hmulPQ : ∀ g ∈ groupG,
          (aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) pOrb * P g) * Q g = 0 := fun g hg => by
        by_cases ho : g ∈ glZeroLocus ℂ ℂ {pOrb}
        · rw [show aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) pOrb = 0 from ho pOrb rfl, zero_mul, zero_mul]
        · by_cases hp0 : P g = 0
          · rw [hp0, mul_zero, zero_mul]
          · rw [hall g hg ho hp0, mul_zero]
      have hreg_mul : ∀ {u v : GL6 → ℂ}, IsRegularOnGL ℂ (groupG : Set GL6) u →
          IsRegularOnGL ℂ (groupG : Set GL6) v →
          IsRegularOnGL ℂ (groupG : Set GL6) (fun g => u g * v g) := by
        rintro u v ⟨pu, ru, hpu⟩ ⟨pv, rv, hpv⟩
        exact ⟨pu * pv, ru + rv, fun g hg => by
          rw [pow_add, mul_mul_mul_comm, hpu g hg, hpv g hg, map_mul]⟩
      rcases reg_mul_eq_zero_on_G (hreg_mul (isReg_of_poly pOrb) hP) hQ hmulPQ with hL | hR
      · rcases reg_mul_eq_zero_on_G (isReg_of_poly pOrb) hP hL with h0 | h0
        · exact g0_not_in_orbZ fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact h0 g0 g0_mem_G
        · exact hPg₁ (h0 g₁ hg₁)
      · exact hQg₁ (hR g₁ hg₁)
    let _ := hex
    have even_of : ∀ (e : GL6) (heH : e ∈ groupH0) (heB : e ∈ groupB),
        (∀ g ∈ groupG, e * g = g * e) → (χ ⟨e, heB⟩ : ℂ) = 1 := fun e heH heB hcomm => by
      have heG : e ∈ groupG := h_le_G (isIdentityComponent_H0.1 heH)
      have hQe_reg : IsRegularOnGL ℂ (groupG : Set GL6) (fun g => Q (e * g)) := by
        rcases hQ with ⟨pq, rq, hpq⟩
        let sub : Fin 6 × Fin 6 → MvPolynomial (Fin 6 × Fin 6) ℂ := fun ij =>
          ∑ k : Fin 6, C (e.1 ij.1 k) * X (k, ij.2)
        refine ⟨aeval sub pq, 0, fun g hg => ?_⟩
        have h := hpq (e * g) (groupG.mul_mem heG hg)
        have hd : (e * g).1.det = 1 := by
          rcases groupG.mul_mem heG hg with ⟨_, _, _, _, _, heq⟩; rw [heq]; exact det_mkG _ _ _
        rw [hd, one_pow, mul_one] at h; dsimp only; rw [pow_zero, mul_one, h]
        have hc := AlgHom.congr_fun (MvPolynomial.comp_aeval sub
          (aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2))) pq
        exact (hc.trans (by congr 1; ext ij; simp [sub, Matrix.mul_apply])).symm
      have hex' : ∃ g ∈ groupG, P g ≠ 0 ∧ Q (e * g) ≠ 0 := by
        by_contra hall; push_neg at hall
        rcases reg_mul_eq_zero_on_G hP hQe_reg (fun g hg => by
          by_cases hp : P g = 0; · simp [hp]
          · simp [hall g hg hp]) with h0 | h0
        · exact hPg₁ (h0 g₁ hg₁)
        · have := h0 (e⁻¹ * g₁) (groupG.mul_mem (groupG.inv_mem heG) hg₁)
          rw [mul_inv_cancel_left] at this; exact hQg₁ this
      rcases hex' with ⟨g, hg, hPg, hQeg⟩
      have h1' : P (g * e) * Q g = (χ ⟨e, heB⟩ : ℂ) * (P g * Q (g * e)) := hB ⟨e, heB⟩ ⟨g, hg⟩
      have h2' : P (e * g) * Q g = P g * Q (e * g) := hH ⟨e, heH⟩ ⟨g, hg⟩
      rw [← hcomm g hg, h2'] at h1'
      exact mul_right_cancel₀ (_root_.mul_ne_zero hPg hQeg) (h1'.symm.trans (one_mul _).symm)
    let neg1 : Mat2 := diag2 (-1)
    have he1 := even_of (mkG neg1 1 (isSL2_diag2 (-1)) isSL2_one 1)
      ⟨neg1, 1, isSL2_diag2 (-1), isSL2_one, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      ⟨neg1, 1, isSL2_diag2 (-1), isSL2_one, 1, rfl, rfl, rfl⟩
      (by
        rintro _ ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
        rw [mkG_mul, mkG_mul]
        have hnc : ∀ y : Mat2, neg1 * y = y * neg1 := fun y => by
          refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [neg1, diag2, m2, Matrix.mul_apply, Fin.sum_univ_two]
        exact Units.ext (by simp only [mkG, hnc, one_mul, mul_one]))
    have he2 := even_of (mkG 1 neg1 isSL2_one (isSL2_diag2 (-1)) 1)
      ⟨1, neg1, isSL2_one, isSL2_diag2 (-1), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      ⟨1, neg1, isSL2_one, isSL2_diag2 (-1), 1, rfl, rfl, rfl⟩
      (by
        rintro _ ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
        rw [mkG_mul, mkG_mul]
        have hnc : ∀ y : Mat2, neg1 * y = y * neg1 := fun y => by
          refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [neg1, diag2, m2, Matrix.mul_apply, Fin.sum_univ_two]
        exact Units.ext (by simp only [mkG, hnc, one_mul, mul_one]))
    have ev_d : ∀ d : ℤ, (-1 : ℂ) ^ d = 1 → ∃ c : ℤ, d = 2 * c := fun d hd => by
      rcases Int.even_or_odd d with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨c, by ring⟩
      · exfalso
        have h2 : (-1 : ℂ) ^ (2 * c) = 1 := by rw [zpow_mul]; norm_num
        rw [zpow_add₀ (by norm_num), h2, zpow_one, one_mul] at hd; norm_num at hd
    obtain ⟨c₁, rfl⟩ := ev_d d₁ (by
      rw [hχ] at he1
      simpa [bCoord1, bCoord2, bCoord3, mkG, proj1_rawMat, proj2_rawMat, rawMat, neg1, diag2, m2]
        using he1)
    obtain ⟨c₂, rfl⟩ := ev_d d₂ (by
      rw [hχ] at he2
      simpa [bCoord1, bCoord2, bCoord3, mkG, proj1_rawMat, proj2_rawMat, rawMat, neg1, diag2, m2]
        using he2)
    exact ⟨c₁, c₂, d₃, MonoidHom.ext hχ⟩
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    let P := stdSemi c₁.natAbs c₂.natAbs c₃
    have rat_of_reg : ∀ {η f}, IsRegBSemiInvariant ℂ groupG groupB groupH0 η f →
        IsRatBSemiInvariant ℂ groupG groupB groupH0 η f (fun _ => 1) :=
      fun ⟨h1, h2, ⟨g, hg⟩, h4, h5⟩ =>
        ⟨h1, h2, ⟨1, 0, fun _ _ => by simp⟩, ⟨g, hg, one_ne_zero⟩,
          fun h g => by simp [h4 h g], fun b g => by simp [h5 b g]⟩
    have rat_inv : ∀ {η P Q}, IsRatBSemiInvariant ℂ groupG groupB groupH0 η P Q →
        IsRatBSemiInvariant ℂ groupG groupB groupH0 η⁻¹ Q P :=
      by
        intro η P Q ⟨⟨f, ⟨pf, rf, hpf⟩, hf⟩, hP, hQ, ⟨g, hPg, hQg⟩, hH, hB⟩
        obtain ⟨d₁, d₂, d₃, hη⟩ := (isAlgCharacter_iff _).mp ⟨f, ⟨pf, rf, hpf⟩, hf⟩
        refine ⟨(isAlgCharacter_iff _).mpr ⟨-d₁, -d₂, -d₃, fun b => by
            simp [hη b, zpow_neg, _root_.mul_inv_rev, mul_comm, mul_left_comm]⟩,
          hQ, hP, ⟨g, hQg, hPg⟩, fun h g => by linear_combination -(hH h g),
          fun b g => ?_⟩
        have hb := hB b g
        have h0 : (η b : ℂ) ≠ 0 := (η b).ne_zero
        simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
        field_simp [h0]; linear_combination -hb
    have rat_mul : ∀ {η₁ η₂ P₁ Q₁ P₂ Q₂},
        IsRatBSemiInvariant ℂ groupG groupB groupH0 η₁ P₁ Q₁ →
        IsRatBSemiInvariant ℂ groupG groupB groupH0 η₂ P₂ Q₂ →
        IsRatBSemiInvariant ℂ groupG groupB groupH0 (η₁ * η₂)
          (fun g => P₁ g * P₂ g) (fun g => Q₁ g * Q₂ g) := by
      rintro η₁ η₂ P₁ Q₁ P₂ Q₂ ⟨a₁, p₁, q₁, ⟨⟨g₁, hg₁⟩, hp1, hq1⟩, h₁, b₁⟩
        ⟨a₂, p₂, q₂, ⟨⟨g₂, hg₂⟩, hp2, hq2⟩, h₂, b₂⟩
      obtain ⟨d₁, d₂, d₃, e₁⟩ := (isAlgCharacter_iff _).mp a₁
      obtain ⟨k₁, k₂, k₃, e₂⟩ := (isAlgCharacter_iff _).mp a₂
      have rmul : ∀ {u v : GL6 → ℂ}, IsRegularOnGL ℂ (groupG : Set GL6) u →
          IsRegularOnGL ℂ (groupG : Set GL6) v → IsRegularOnGL ℂ (groupG : Set GL6) (fun g => u g * v g) :=
        fun ⟨pu, ru, hu⟩ ⟨pv, rv, hv⟩ => ⟨pu * pv, ru + rv, fun g hg => by
          rw [pow_add, mul_mul_mul_comm, hu g hg, hv g hg, map_mul]⟩
      have hnz : ∃ g : groupG, P₁ g.1 * P₂ g.1 ≠ 0 ∧ Q₁ g.1 * Q₂ g.1 ≠ 0 := by
        by_contra hall; push_neg at hall
        have hm : ∀ g ∈ groupG, ((P₁ g * P₂ g) * Q₁ g) * Q₂ g = 0 := fun g hg => by
          by_cases h : P₁ g * P₂ g = 0
          · simp [h]
          · rw [mul_assoc (P₁ g * P₂ g), hall ⟨g, hg⟩ h, mul_zero]
        rcases reg_mul_eq_zero_on_G (rmul (rmul p₁ p₂) q₁) q₂ hm with hL | hR
        · rcases reg_mul_eq_zero_on_G (rmul p₁ p₂) q₁ hL with hL2 | hR2
          · rcases reg_mul_eq_zero_on_G p₁ p₂ hL2 with h0 | h0
            · exact hp1 (h0 g₁ hg₁)
            · exact hp2 (h0 g₂ hg₂)
          · exact hq1 (hR2 g₁ hg₁)
        · exact hq2 (hR g₂ hg₂)
      refine ⟨(isAlgCharacter_iff _).mpr ⟨d₁ + k₁, d₂ + k₂, d₃ + k₃, fun b => by
          simp only [MonoidHom.mul_apply, e₁ b, e₂ b, zpow_add]; ac_rfl⟩,
        rmul p₁ p₂, rmul q₁ q₂, hnz,
        fun h g => by
          calc P₁ (h.1 * g.1) * P₂ (h.1 * g.1) * (Q₁ g.1 * Q₂ g.1)
              = (P₁ (h.1 * g.1) * Q₁ g.1) * (P₂ (h.1 * g.1) * Q₂ g.1) := by ring
            _ = (P₁ g.1 * Q₁ (h.1 * g.1)) * (P₂ g.1 * Q₂ (h.1 * g.1)) := by rw [h₁ h g, h₂ h g]
            _ = P₁ g.1 * P₂ g.1 * (Q₁ (h.1 * g.1) * Q₂ (h.1 * g.1)) := by ring,
        fun b g => by
          calc P₁ (g.1 * b.1) * P₂ (g.1 * b.1) * (Q₁ g.1 * Q₂ g.1)
              = (P₁ (g.1 * b.1) * Q₁ g.1) * (P₂ (g.1 * b.1) * Q₂ g.1) := by ring
            _ = (η₁ b : ℂ) * (P₁ g.1 * Q₁ (g.1 * b.1)) *
                  ((η₂ b : ℂ) * (P₂ g.1 * Q₂ (g.1 * b.1))) := by rw [b₁ b g, b₂ b g]
            _ = ((η₁ * η₂) b : ℂ) * (P₁ g.1 * P₂ g.1 * (Q₁ (g.1 * b.1) * Q₂ (g.1 * b.1))) := by
                  simp only [MonoidHom.mul_apply, Units.val_mul]; ring⟩
    let _ := P
    have r1 : charB c₁ 0 0 ∈ sphericalWeights ℂ groupG groupB groupH0 := by
      by_cases h : 0 ≤ c₁
      · exact ⟨_, _, by convert rat_of_reg (isRegSemi_stdSemi c₁.natAbs 0 0) using 1; congr 1 <;> omega⟩
      · exact ⟨fun _ => 1, stdSemi c₁.natAbs 0 0, by
          convert rat_inv (rat_of_reg (isRegSemi_stdSemi c₁.natAbs 0 0)) using 1
          rw [charB_inv]; congr 1 <;> omega⟩
    have r2 : charB 0 c₂ 0 ∈ sphericalWeights ℂ groupG groupB groupH0 := by
      by_cases h : 0 ≤ c₂
      · exact ⟨_, _, by convert rat_of_reg (isRegSemi_stdSemi 0 c₂.natAbs 0) using 1; congr 1 <;> omega⟩
      · exact ⟨fun _ => 1, stdSemi 0 c₂.natAbs 0, by
          convert rat_inv (rat_of_reg (isRegSemi_stdSemi 0 c₂.natAbs 0)) using 1
          rw [charB_inv]; congr 1 <;> omega⟩
    have r3 : charB 0 0 c₃ ∈ sphericalWeights ℂ groupG groupB groupH0 :=
      ⟨_, _, by simpa using rat_of_reg (isRegSemi_stdSemi 0 0 c₃)⟩
    rcases r1 with ⟨P₁, Q₁, h1⟩
    rcases r2 with ⟨P₂, Q₂, h2⟩
    rcases r3 with ⟨P₃, Q₃, h3⟩
    have h123 := rat_mul (rat_mul h1 h2) h3
    have hceq : charB c₁ 0 0 * charB 0 c₂ 0 * charB 0 0 c₃ = charB c₁ c₂ c₃ := by
      rw [charB_mul, charB_mul]; congr 1 <;> ring
    rw [hceq] at h123
    exact ⟨_, _, h123⟩

private lemma rawMat_affine (a₁ b₁ a₂ b₂ : Mat2) (z w t : ℂ) (i j : Fin 6) :
    rawMat (a₁ + t • b₁) (a₂ + t • b₂) z w i j =
      rawMat a₁ a₂ z w i j + rawMat b₁ b₂ 0 0 i j * t := by
  fin_cases i <;> fin_cases j <;> simp [rawMat] <;> ring

/-- Characterization of regular `B`-semi-invariants on `H₀ \ G`. -/
private lemma regSemi_structure {χ : groupB →* ℂˣ} {f : GL6 → ℂ}
    (hf : IsRegBSemiInvariant ℂ groupG groupB groupH0 χ f) :
    ∃ (c₁ c₂ : ℕ) (c₃ : ℤ), χ = charB c₁ c₂ c₃ ∧ f g0 ≠ 0 ∧
      ∀ g ∈ groupG, f g = f g0 * stdSemi c₁ c₂ c₃ g := by
  have hmem : χ ∈ sphericalWeights ℂ groupG groupB groupH0 :=
    ⟨f, fun _ => 1, hf.1, hf.2.1, ⟨1, 0, fun _ _ => by simp⟩,
      let ⟨g, hg⟩ := hf.2.2.1; ⟨g, hg, one_ne_zero⟩,
      fun h g => by simp [hf.2.2.2.1 h g], fun b g => by simp [hf.2.2.2.2 b g]⟩
  rw [sphericalWeights_eq] at hmem
  rcases hmem with ⟨c₁, c₂, c₃, rfl⟩
  have hfg0 : f g0 ≠ 0 := by
    intro h0
    have horb : ∀ g ∈ groupG, aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) pOrb * f g = 0 := by
      intro g hg
      by_cases ho : g ∈ glZeroLocus ℂ ℂ {pOrb}
      · rw [show aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) pOrb = 0 from ho pOrb rfl, zero_mul]
      · obtain ⟨h, hh, b, hb, rfl⟩ := (open_orbit_H0 g).mp ⟨hg, ho⟩
        have h1 := hf.2.2.2.2 ⟨b, hb⟩ ⟨h * g0, groupG.mul_mem (h_le_G (isIdentityComponent_H0.1 hh)) g0_mem_G⟩
        have h2 := hf.2.2.2.1 ⟨h, hh⟩ ⟨g0, g0_mem_G⟩
        simp only [h1, h2, h0, mul_zero]
    rcases reg_mul_eq_zero_on_G (isReg_of_poly pOrb) hf.2.1 horb with hL | hR
    · exact g0_not_in_orbZ fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact hL g0 g0_mem_G
    · rcases hf.2.2.1 with ⟨g, hg⟩; exact hg (hR g.1 g.2)
  -- Test polynomial curves `t ↦ mkG (m2 t (-1) 1 0) u0 1` and `t ↦ mkG u0 (m2 t (-1) 1 0) 1`!
  have curve_val : ∀ t : ℂ, t ≠ 0 →
      f (mkG (m2 t (-1) 1 0) u0 (by simp [IsSL2, m2]) isSL2_u0 1) = t ^ c₁ * f g0 ∧
      f (mkG u0 (m2 t (-1) 1 0) isSL2_u0 (by simp [IsSL2, m2]) 1) = t ^ c₂ * f g0 := fun t ht => by
    obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ
      (Polynomial.X ^ 2 - Polynomial.C t) (by rw [Polynomial.degree_X_pow_sub_C two_pos]; norm_num)
    have hsq : s0 ^ 2 = t := sub_eq_zero.mp (by simpa using hs0)
    have hs0_ne : s0 ≠ 0 := fun h0 => ht (by rw [← hsq, h0, zero_pow two_ne_zero])
    let s : ℂˣ := Units.mk0 s0 hs0_ne
    let b : Mat2 := m2 s0 (-s0⁻¹) 0 s0⁻¹
    have hb : IsSL2 b := by simp [IsSL2, b, m2, mul_inv_cancel₀ hs0_ne]
    have hfac : m2 t (-1) 1 0 = diag2 s * u0 * b := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [diag2, u0, b, s, m2_mul, m2, mul_inv_cancel₀ hs0_ne,
        inv_mul_cancel₀ hs0_ne]
      exact (sq s0 ▸ hsq).symm
    have hpow : (s0 : ℂ) ^ (2 * c₁) = t ^ c₁ := by rw [zpow_mul, ← hsq, sq, zpow_two]
    have hpow2 : (s0 : ℂ) ^ (2 * c₂) = t ^ c₂ := by rw [zpow_mul, ← hsq, sq, zpow_two]
    constructor
    · have hgeq : mkG (m2 t (-1) 1 0) u0 (by simp [IsSL2, m2]) isSL2_u0 1 =
          mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1 * g0 *
            mkG b 1 hb isSL2_one 1 := by
        simp only [g0, mkG_mul, one_mul, mul_one]; congr 1
      rw [hgeq]
      have h1 := hf.2.2.2.2 ⟨mkG b 1 hb isSL2_one 1, ⟨b, 1, hb, isSL2_one, 1, rfl, rfl, rfl⟩⟩
        ⟨mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1 * g0,
          groupG.mul_mem ⟨_, _, _, _, 1, rfl⟩ g0_mem_G⟩
      have h2 := hf.2.2.2.1 ⟨mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1,
        ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩⟩ ⟨g0, g0_mem_G⟩
      change f _ = _ * f _ at h1; change f _ = f g0 at h2
      rw [h1, h2, charB_mkG _ _ _ hb isSL2_one 1 rfl rfl, show b 0 0 = s0 from rfl, hpow]; simp
    · have hgeq : mkG u0 (m2 t (-1) 1 0) isSL2_u0 (by simp [IsSL2, m2]) 1 =
          mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1 * g0 *
            mkG 1 b isSL2_one hb 1 := by
        simp only [g0, mkG_mul, one_mul, mul_one]; congr 1
      rw [hgeq]
      have h1 := hf.2.2.2.2 ⟨mkG 1 b isSL2_one hb 1, ⟨1, b, isSL2_one, hb, 1, rfl, rfl, rfl⟩⟩
        ⟨mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1 * g0,
          groupG.mul_mem ⟨_, _, _, _, 1, rfl⟩ g0_mem_G⟩
      have h2 := hf.2.2.2.1 ⟨mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1,
        ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩⟩ ⟨g0, g0_mem_G⟩
      change f _ = _ * f _ at h1; change f _ = f g0 at h2
      rw [h1, h2, charB_mkG _ _ _ isSL2_one hb 1 rfl rfl, show b 0 0 = s0 from rfl, hpow2]; simp
  rcases hf.2.1 with ⟨pf, rf, hpf⟩
  have hc₁_nn : 0 ≤ c₁ := by
    by_contra hlt; push_neg at hlt
    let γ : ℂ → GL6 := fun t => mkG (m2 t (-1) 1 0) u0 (by simp [IsSL2, m2]) isSL2_u0 1
    let E : Fin 6 → Fin 6 → Polynomial ℂ := fun i j =>
      Polynomial.C ((γ 0).1 i j) +
        Polynomial.C (rawMat (m2 1 0 0 0) 0 0 0 i j) * Polynomial.X
    have hE : ∀ t i j, (γ t).1 i j = (E i j).eval t := fun t i j => by
      simp only [E, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hm : m2 t (-1) 1 0 = m2 0 (-1) 1 0 + t • m2 1 0 0 0 :=
        mat2_ext (by simp [m2]) (by simp [m2]) (by simp [m2]) (by simp [m2])
      have hu : u0 = u0 + t • (0 : Mat2) := by simp
      change rawMat (m2 t (-1) 1 0) u0 (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ) i j =
        rawMat (m2 0 (-1) 1 0) u0 (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ) i j +
          rawMat (m2 1 0 0 0) 0 0 0 i j * t
      rw [hm]; conv_lhs => rw [hu]
      exact rawMat_affine _ _ _ _ _ _ t i j
    let Q : Polynomial ℂ := aeval (fun ij : Fin 6 × Fin 6 => E ij.1 ij.2) pf
    have hQ : ∀ t, f (γ t) = Q.eval t := fun t => by
      have h := hpf (γ t) ⟨_, _, _, _, 1, rfl⟩
      have hd : (γ t).1.det = 1 := det_mkG _ _ _
      rw [hd, one_pow, mul_one] at h; rw [h]
      exact eval_aeval_poly E (γ t).1 t (hE t) pf
    have hpoly_eq : Q * Polynomial.X ^ c₁.natAbs - Polynomial.C (f g0) = 0 :=
      poly_eq_zero_of_eval_ne_zero fun t ht => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, ← hQ t]
        rw [(curve_val t ht).1]
        have htp : t ^ c₁ * t ^ c₁.natAbs = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ ht, show c₁ + (c₁.natAbs : ℤ) = 0 by omega, zpow_zero]
        rw [mul_right_comm, htp, one_mul, sub_self]
    have h0 := congrArg (Polynomial.eval 0) hpoly_eq
    have hpos : c₁.natAbs ≠ 0 := by omega
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, zero_pow hpos, mul_zero, zero_sub, neg_eq_zero,
      Polynomial.eval_zero] at h0
    exact hfg0 h0
  have hc₂_nn : 0 ≤ c₂ := by
    by_contra hlt; push_neg at hlt
    let γ : ℂ → GL6 := fun t => mkG u0 (m2 t (-1) 1 0) isSL2_u0 (by simp [IsSL2, m2]) 1
    let E : Fin 6 → Fin 6 → Polynomial ℂ := fun i j =>
      Polynomial.C ((γ 0).1 i j) +
        Polynomial.C (rawMat 0 (m2 1 0 0 0) 0 0 i j) * Polynomial.X
    have hE : ∀ t i j, (γ t).1 i j = (E i j).eval t := fun t i j => by
      simp only [E, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hm : m2 t (-1) 1 0 = m2 0 (-1) 1 0 + t • m2 1 0 0 0 :=
        mat2_ext (by simp [m2]) (by simp [m2]) (by simp [m2]) (by simp [m2])
      have hu : u0 = u0 + t • (0 : Mat2) := by simp
      change rawMat u0 (m2 t (-1) 1 0) (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ) i j =
        rawMat u0 (m2 0 (-1) 1 0) (1 : ℂ) ((1⁻¹ : ℂˣ) : ℂ) i j +
          rawMat 0 (m2 1 0 0 0) 0 0 i j * t
      rw [hm]; conv_lhs => rw [hu]
      exact rawMat_affine _ _ _ _ _ _ t i j
    let Q : Polynomial ℂ := aeval (fun ij : Fin 6 × Fin 6 => E ij.1 ij.2) pf
    have hQ : ∀ t, f (γ t) = Q.eval t := fun t => by
      have h := hpf (γ t) ⟨_, _, _, _, 1, rfl⟩
      have hd : (γ t).1.det = 1 := det_mkG _ _ _
      rw [hd, one_pow, mul_one] at h; rw [h]
      exact eval_aeval_poly E (γ t).1 t (hE t) pf
    have hpoly_eq : Q * Polynomial.X ^ c₂.natAbs - Polynomial.C (f g0) = 0 :=
      poly_eq_zero_of_eval_ne_zero fun t ht => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, ← hQ t]
        rw [(curve_val t ht).2]
        have htp : t ^ c₂ * t ^ c₂.natAbs = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ ht, show c₂ + (c₂.natAbs : ℤ) = 0 by omega, zpow_zero]
        rw [mul_right_comm, htp, one_mul, sub_self]
    have h0 := congrArg (Polynomial.eval 0) hpoly_eq
    have hpos : c₂.natAbs ≠ 0 := by omega
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, zero_pow hpos, mul_zero, zero_sub, neg_eq_zero,
      Polynomial.eval_zero] at h0
    exact hfg0 h0
  have hc1e : (c₁.natAbs : ℤ) = c₁ := Int.natAbs_of_nonneg hc₁_nn
  have hc2e : (c₂.natAbs : ℤ) = c₂ := Int.natAbs_of_nonneg hc₂_nn
  refine ⟨c₁.natAbs, c₂.natAbs, c₃, by rw [hc1e, hc2e], hfg0, ?_⟩
  have hstd := isRegSemi_stdSemi c₁.natAbs c₂.natAbs c₃
  have hdiff_reg : IsRegularOnGL ℂ (groupG : Set GL6)
      (fun g => f g - f g0 * stdSemi c₁.natAbs c₂.natAbs c₃ g) := by
    rcases hstd.2.1 with ⟨ps, rs, hps⟩
    refine ⟨pf - C (f g0) * ps, 0, fun g hg => ?_⟩
    rcases hg with ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    have e1 := hpf _ ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    have e2 := hps _ ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩
    rw [det_mkG, one_pow, mul_one] at e1 e2 ⊢
    simp [e1, e2]
  have hprod0 : ∀ g ∈ groupG, aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) pOrb *
      (f g - f g0 * stdSemi c₁.natAbs c₂.natAbs c₃ g) = 0 := fun g hg => by
    by_cases ho : g ∈ glZeroLocus ℂ ℂ {pOrb}
    · rw [show aeval (fun ij : Fin 6 × Fin 6 => g.1 ij.1 ij.2) pOrb = 0 from ho pOrb rfl, zero_mul]
    · obtain ⟨h, hh, b, hb, rfl⟩ := (open_orbit_H0 g).mp ⟨hg, ho⟩
      have hhg0 : h * g0 ∈ groupG := groupG.mul_mem (h_le_G (isIdentityComponent_H0.1 hh)) g0_mem_G
      rw [hf.2.2.2.2 ⟨b, hb⟩ ⟨h * g0, hhg0⟩, hf.2.2.2.1 ⟨h, hh⟩ ⟨g0, g0_mem_G⟩,
        hstd.2.2.2.2 ⟨b, hb⟩ ⟨h * g0, hhg0⟩, hstd.2.2.2.1 ⟨h, hh⟩ ⟨g0, g0_mem_G⟩,
        hc1e, hc2e,
        show stdSemi c₁.natAbs c₂.natAbs c₃ g0 = 1 by
          simp [stdSemi, g0, mkG, proj1_rawMat, proj2_rawMat, rawMat, phi1, u0, m2]]
      ring
  rcases reg_mul_eq_zero_on_G (isReg_of_poly pOrb) hdiff_reg hprod0 with hL | hR
  · exfalso; exact g0_not_in_orbZ fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact hL g0 g0_mem_G
  · exact fun g hg => sub_eq_zero.mp (hR g hg)

private lemma knopRootMonoid_eq :
    (knopRootMonoid ℂ groupG groupB groupH0 : Set (groupB →* ℂˣ)) =
      {γ | ∃ k₁ k₂ : ℕ, γ = charB (2 * k₁) (2 * k₂) 0} := by
  let M : Submonoid (groupB →* ℂˣ) :=
    { carrier := {γ | ∃ k₁ k₂ : ℕ, γ = charB (2 * k₁) (2 * k₂) 0}
      one_mem' := ⟨0, 0, by ext b; simp [charB]⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, a₂, rfl⟩ ⟨b₁, b₂, rfl⟩
        exact ⟨a₁ + b₁, a₂ + b₂, by rw [charB_mul]; push_cast; congr 1 <;> ring⟩ }
  suffices h : knopRootMonoid ℂ groupG groupB groupH0 = M by rw [h]; rfl
  apply le_antisymm
  · rw [knopRootMonoid, Submonoid.closure_le]
    rintro _ ⟨χ₁, χ₂, χ₃, f₁, f₂, f₃, hf₁, hf₂, hf₃, hspan, rfl⟩
    obtain ⟨a₁, a₂, a₃, rfl, h10, he₁⟩ := regSemi_structure hf₁
    obtain ⟨b₁, b₂, b₃, rfl, h20, he₂⟩ := regSemi_structure hf₂
    obtain ⟨c₁, c₂, c₃, rfl, h30, he₃⟩ := regSemi_structure hf₃
    have hf₃_mem : (fun g : groupG => f₃ g.1) ∈ rightTranslateSpan ℂ groupG f₃ :=
      Submodule.subset_span ⟨1, funext fun g => by simp⟩
    have hprod_mem := hspan hf₃_mem
    -- Generic left-translation eigenvalue test on `rightTranslateSpan`!
    have left_eig : ∀ (e : groupG) (μ : ℕ → ℕ → ℤ → ℂ),
        (∀ n₁ n₂ n₃ (g : groupG), stdSemi n₁ n₂ n₃ (e.1 * g.1) = μ n₁ n₂ n₃ * stdSemi n₁ n₂ n₃ g.1) →
        μ c₁ c₂ c₃ = μ a₁ a₂ a₃ * μ b₁ b₂ b₃ := by
      intro e μ hμ
      have on_span : ∀ {f n₁ n₂ n₃}, (∀ g ∈ groupG, f g = f g0 * stdSemi n₁ n₂ n₃ g) →
          ∀ u ∈ rightTranslateSpan ℂ groupG f, ∀ g : groupG, u (e * g) = μ n₁ n₂ n₃ * u g := by
        intro f n₁ n₂ n₃ hef u hu
        refine Submodule.span_induction ?_ (fun _ => by simp)
          (fun u v _ _ hu hv g => by simp [hu g, hv g, mul_add])
          (fun r u _ hu g => by simp [hu g, mul_left_comm]) hu
        rintro _ ⟨x, rfl⟩ g
        change f ((e.1 * g.1) * x.1) = μ n₁ n₂ n₃ * f (g.1 * x.1)
        rw [mul_assoc, hef _ (groupG.mul_mem e.2 (groupG.mul_mem g.2 x.2)),
          hef _ (groupG.mul_mem g.2 x.2), hμ n₁ n₂ n₃ ⟨g.1 * x.1, groupG.mul_mem g.2 x.2⟩]; ring
      let Esub : Submodule ℂ (groupG → ℂ) :=
        { carrier := {h | ∀ g : groupG, h (e * g) = (μ a₁ a₂ a₃ * μ b₁ b₂ b₃) * h g}
          zero_mem' := fun _ => by simp
          add_mem' := fun hu hv g => by simp [Pi.add_apply, hu g, hv g, mul_add]
          smul_mem' := fun r u hu g => by simp [Pi.smul_apply, hu g, mul_left_comm] }
      have hsub : Submodule.span ℂ {h | ∃ u ∈ rightTranslateSpan ℂ groupG f₁,
          ∃ v ∈ rightTranslateSpan ℂ groupG f₂, h = u * v} ≤ Esub := by
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩ g
        simp only [Pi.mul_apply, on_span he₁ u hu g, on_span he₂ v hv g]; ring
      have hev := hsub hprod_mem ⟨g0, g0_mem_G⟩
      have hL := on_span he₃ _ hf₃_mem ⟨g0, g0_mem_G⟩
      exact mul_right_cancel₀ h30 (hL.symm.trans hev)
    -- 1. Parity of `a₁ + b₁ - c₁` via `mkG w2 1 1`:
    have hp1 : (-1 : ℂ) ^ c₁ = (-1 : ℂ) ^ a₁ * (-1 : ℂ) ^ b₁ :=
      left_eig ⟨mkG w2 1 isSL2_w2 isSL2_one 1, ⟨_, _, _, _, 1, rfl⟩⟩ (fun n₁ _ _ => (-1 : ℂ) ^ n₁)
        (fun n₁ n₂ n₃ ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ => by
          change stdSemi n₁ n₂ n₃ (mkG w2 1 isSL2_w2 isSL2_one 1 * mkG x₁ x₂ hx₁ hx₂ z) = _
          rw [mkG_mul, one_mul z]
          simp only [stdSemi, mkG, proj1_rawMat, proj2_rawMat, one_mul, (phi_w2 x₁).1]
          rw [show (-phi1 x₁) ^ n₁ = (-1 : ℂ) ^ n₁ * phi1 x₁ ^ n₁ by
            rw [← neg_one_mul, mul_pow]]
          have hr4 : ∀ a b : Mat2, rawMat a b (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 4 4 = (z : ℂ) := fun _ _ => rfl
          simp only [hr4]; ring)
    -- 2. Parity of `a₂ + b₂ - c₂` via `mkG 1 w2 1`:
    have hp2 : (-1 : ℂ) ^ c₂ = (-1 : ℂ) ^ a₂ * (-1 : ℂ) ^ b₂ :=
      left_eig ⟨mkG 1 w2 isSL2_one isSL2_w2 1, ⟨_, _, _, _, 1, rfl⟩⟩ (fun _ n₂ _ => (-1 : ℂ) ^ n₂)
        (fun n₁ n₂ n₃ ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ => by
          change stdSemi n₁ n₂ n₃ (mkG 1 w2 isSL2_one isSL2_w2 1 * mkG x₁ x₂ hx₁ hx₂ z) = _
          rw [mkG_mul, one_mul z]
          simp only [stdSemi, mkG, proj1_rawMat, proj2_rawMat, one_mul, (phi_w2 x₂).1]
          rw [show (-phi1 x₂) ^ n₂ = (-1 : ℂ) ^ n₂ * phi1 x₂ ^ n₂ by
            rw [← neg_one_mul, mul_pow]]
          have hr4 : ∀ a b : Mat2, rawMat a b (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 4 4 = (z : ℂ) := fun _ _ => rfl
          simp only [hr4]; ring)
    -- 3. `a₃ + b₃ = c₃` via `mkG 1 1 2`:
    have hp3 : (2 : ℂ) ^ c₃ = (2 : ℂ) ^ a₃ * (2 : ℂ) ^ b₃ :=
      left_eig ⟨mkG 1 1 isSL2_one isSL2_one (Units.mk0 2 (by norm_num)), ⟨_, _, _, _, _, rfl⟩⟩
        (fun _ _ n₃ => (2 : ℂ) ^ n₃)
        (fun n₁ n₂ n₃ ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ => by
          let u2 : ℂˣ := Units.mk0 2 (by norm_num)
          change stdSemi n₁ n₂ n₃ (mkG 1 1 isSL2_one isSL2_one u2 * mkG x₁ x₂ hx₁ hx₂ z) = _
          rw [mkG_mul]
          have hz : ((u2 * z : ℂˣ) : ℂ) ^ n₃ = (2 : ℂ) ^ n₃ * (z : ℂ) ^ n₃ := by
            rw [Units.val_mul, mul_zpow]; rfl
          simp only [stdSemi, mkG, proj1_rawMat, proj2_rawMat, one_mul]
          have hr4 : rawMat x₁ x₂ (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 4 4 = (z : ℂ) := rfl
          change _ * ((u2 * z : ℂˣ) : ℂ) ^ n₃ = _; rw [hz, hr4]; ring)
    have hc3_eq : a₃ + b₃ - c₃ = 0 := by
      apply zpow_two_eq_one
      rw [zpow_sub₀ (by norm_num), hp3, ← zpow_add₀ (by norm_num),
        div_self (zpow_ne_zero _ (by norm_num))]
    -- 4. Degree bound `c₁ ≤ a₁ + b₁` along `γ₁(t) = mkG (m2 t (-1) 1 0) u0 1`:
    have deg_bound : ∀ (γ : ℂ → groupG) (idx : ℕ → ℕ → ℕ),
        (∀ n₁ n₂ n₃ (x : groupG), ∃ P : Polynomial ℂ, P.natDegree ≤ idx n₁ n₂ ∧
          ∀ t, stdSemi n₁ n₂ n₃ ((γ t).1 * x.1) = P.eval t) →
        (∀ t, stdSemi c₁ c₂ c₃ (γ t).1 = t ^ idx c₁ c₂) →
        idx c₁ c₂ ≤ idx a₁ a₂ + idx b₁ b₂ := by
      intro γ idx hdeg hmon
      let Dsub : ℕ → Submodule ℂ (groupG → ℂ) := fun d =>
        { carrier := {h | ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ t, h (γ t) = P.eval t}
          zero_mem' := ⟨0, by simp, fun _ => by simp⟩
          add_mem' := fun ⟨P, hP, eP⟩ ⟨Q, hQ, eQ⟩ =>
            ⟨P + Q, (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ),
              fun t => by simp [eP t, eQ t]⟩
          smul_mem' := fun r _ ⟨P, hP, eP⟩ =>
            ⟨Polynomial.C r * P, Polynomial.natDegree_C_mul_le r P |>.trans hP,
              fun t => by simp [eP t]⟩ }
      have span_le : ∀ {f n₁ n₂ n₃}, (∀ g ∈ groupG, f g = f g0 * stdSemi n₁ n₂ n₃ g) →
          rightTranslateSpan ℂ groupG f ≤ Dsub (idx n₁ n₂) := by
        intro f n₁ n₂ n₃ hef
        rw [rightTranslateSpan, Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        obtain ⟨P, hP, eP⟩ := hdeg n₁ n₂ n₃ x
        exact ⟨Polynomial.C (f g0) * P, (Polynomial.natDegree_C_mul_le _ _).trans hP,
          fun t => by simp [hef _ (groupG.mul_mem (γ t).2 x.2), eP t]⟩
      have hprod_le : Submodule.span ℂ {h | ∃ u ∈ rightTranslateSpan ℂ groupG f₁,
          ∃ v ∈ rightTranslateSpan ℂ groupG f₂, h = u * v} ≤ Dsub (idx a₁ a₂ + idx b₁ b₂) := by
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        obtain ⟨P, hP, eP⟩ := span_le he₁ hu
        obtain ⟨Q, hQ, eQ⟩ := span_le he₂ hv
        exact ⟨P * Q, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hQ),
          fun t => by simp [eP t, eQ t]⟩
      obtain ⟨P, hP, eP⟩ := hprod_le hprod_mem
      have hPeq : P = Polynomial.C (f₃ g0) * Polynomial.X ^ idx c₁ c₂ := by
        apply sub_eq_zero.mp; apply poly_eq_zero_of_eval_ne_zero; intro t _
        rw [Polynomial.eval_sub, ← eP t]; dsimp only; rw [he₃ _ (γ t).2, hmon t]; simp
      rw [hPeq, Polynomial.natDegree_C_mul h30, Polynomial.natDegree_X_pow] at hP
      exact hP
    have hle1 : c₁ ≤ a₁ + b₁ := deg_bound
      (fun t => ⟨mkG (m2 t (-1) 1 0) u0 (by simp [IsSL2, m2]) isSL2_u0 1, ⟨_, _, _, _, 1, rfl⟩⟩)
      (fun n₁ _ => n₁)
      (fun n₁ n₂ n₃ ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ => by
        let L : Polynomial ℂ := Polynomial.C (x₁ 0 0 ^ 2) * Polynomial.X -
          Polynomial.C (x₁ 0 0 * x₁ 1 0)
        refine ⟨L ^ n₁ * Polynomial.C (phi1 (u0 * x₂) ^ n₂ * (z : ℂ) ^ n₃), ?_, fun t => ?_⟩
        · refine (Polynomial.natDegree_mul_C_le _ _).trans
            ((Polynomial.natDegree_pow_le).trans ?_)
          have hL : L.natDegree ≤ 1 := by simp only [L]; compute_degree!
          exact (Nat.mul_le_mul_left n₁ hL).trans (by simp)
        · have hsl : IsSL2 (m2 t (-1) 1 0) := by simp [IsSL2, m2]
          change stdSemi n₁ n₂ n₃ (mkG (m2 t (-1) 1 0) u0 hsl isSL2_u0 1 * mkG x₁ x₂ hx₁ hx₂ z) = _
          rw [mkG_mul, one_mul z]
          have hr4 : rawMat (m2 t (-1) 1 0 * x₁) (u0 * x₂) (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 4 4 = z := rfl
          simp only [stdSemi, mkG, proj1_rawMat, proj2_rawMat, hr4,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, mul_assoc]
          congr 2; simp [L, phi1, m2, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      (fun t => by simp [stdSemi, mkG, proj1_rawMat, proj2_rawMat, rawMat, phi1, m2, u0])
    have hle2 : c₂ ≤ a₂ + b₂ := deg_bound
      (fun t => ⟨mkG u0 (m2 t (-1) 1 0) isSL2_u0 (by simp [IsSL2, m2]) 1, ⟨_, _, _, _, 1, rfl⟩⟩)
      (fun _ n₂ => n₂)
      (fun n₁ n₂ n₃ ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ => by
        let L : Polynomial ℂ := Polynomial.C (x₂ 0 0 ^ 2) * Polynomial.X -
          Polynomial.C (x₂ 0 0 * x₂ 1 0)
        refine ⟨Polynomial.C (phi1 (u0 * x₁) ^ n₁) * L ^ n₂ * Polynomial.C ((z : ℂ) ^ n₃),
          ?_, fun t => ?_⟩
        · have hL : L.natDegree ≤ 1 := by simp only [L]; compute_degree!
          exact (Polynomial.natDegree_mul_C_le _ _).trans
            ((Polynomial.natDegree_C_mul_le _ _).trans
              (Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left n₂ hL).trans (by simp))))
        · have hsl : IsSL2 (m2 t (-1) 1 0) := by simp [IsSL2, m2]
          change stdSemi n₁ n₂ n₃ (mkG u0 (m2 t (-1) 1 0) isSL2_u0 hsl 1 * mkG x₁ x₂ hx₁ hx₂ z) = _
          rw [mkG_mul, one_mul z]
          have hr4 : rawMat (u0 * x₁) (m2 t (-1) 1 0 * x₂) (z : ℂ) ((z⁻¹ : ℂˣ) : ℂ) 4 4 = z := rfl
          simp only [stdSemi, mkG, proj1_rawMat, proj2_rawMat, hr4,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
          congr 2; simp [L, phi1, m2, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      (fun t => by simp [stdSemi, mkG, proj1_rawMat, proj2_rawMat, rawMat, phi1, m2, u0])
    have even_diff : ∀ a b c : ℕ, c ≤ a + b → (-1 : ℂ) ^ c = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b →
        ∃ k : ℕ, (a : ℤ) + b - c = 2 * k := fun a b c hle hp => by
      rw [← pow_add] at hp
      rcases Nat.even_or_odd (a + b - c) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, by omega⟩
      · exfalso
        have : a + b = c + (2 * k + 1) := by omega
        rw [this, pow_add, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow,
          pow_one, one_mul, mul_neg_one] at hp
        have hne : (-1 : ℂ) ^ c ≠ 0 := pow_ne_zero c (by norm_num)
        exact hne (by linear_combination hp / 2)
    obtain ⟨k₁, hk₁⟩ := even_diff a₁ b₁ c₁ hle1 hp1
    obtain ⟨k₂, hk₂⟩ := even_diff a₂ b₂ c₂ hle2 hp2
    refine ⟨k₁, k₂, ?_⟩
    rw [charB_mul, charB_inv, charB_mul]
    have e1 : (a₁ : ℤ) + b₁ + -c₁ = 2 * k₁ := by omega
    have e2 : (a₂ : ℤ) + b₂ + -c₂ = 2 * k₂ := by omega
    have e3 : a₃ + b₃ + -c₃ = 0 := by omega
    rw [e1, e2, e3]
  · -- Show `charB 2 0 0 ∈ knopRootMonoid` and `charB 0 2 0 ∈ knopRootMonoid`!
    have gen1 : charB 2 0 0 ∈ knopRootMonoid ℂ groupG groupB groupH0 := by
      apply Submonoid.subset_closure
      refine ⟨charB 1 0 0, charB 1 0 0, charB 0 0 0, stdSemi 1 0 0, stdSemi 1 0 0, stdSemi 0 0 0,
        by simpa using isRegSemi_stdSemi 1 0 0, by simpa using isRegSemi_stdSemi 1 0 0,
        by simpa using isRegSemi_stdSemi 0 0 0, ?_, by simp [charB_mul, charB_inv]⟩
      rw [rightTranslateSpan, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have heq1 : (fun g : groupG => stdSemi 0 0 0 (g.1 * w.1)) = (1 : groupG → ℂ) :=
        funext fun _ => by simp [stdSemi]
      change (fun g : groupG => stdSemi 0 0 0 (g.1 * w.1)) ∈ _
      rw [heq1]
      let V := rightTranslateSpan ℂ groupG (stdSemi 1 0 0)
      let fA : groupG → ℂ := fun g => phi1 (proj1 g.1)
      let fB : groupG → ℂ := fun g => phi2 (proj1 g.1)
      let fU : groupG → ℂ := fun g => phi1 (proj1 (g.1 * mkG u0 1 isSL2_u0 isSL2_one 1).1)
      have hA : fA ∈ V := Submodule.subset_span ⟨1, funext fun g => by simp [fA, stdSemi]⟩
      have hB : fB ∈ V := Submodule.subset_span
        ⟨⟨mkG w2 1 isSL2_w2 isSL2_one 1, ⟨_, _, _, _, 1, rfl⟩⟩, funext fun ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ => by
          dsimp only [fB]
          change stdSemi 1 0 0 (mkG x₁ x₂ hx₁ hx₂ z * mkG w2 1 isSL2_w2 isSL2_one 1) =
            phi2 (proj1 (mkG x₁ x₂ hx₁ hx₂ z).1)
          rw [mkG_mul]
          simp [stdSemi, mkG, proj1_rawMat, phi1, phi2, w2, m2,
            Matrix.mul_apply, Fin.sum_univ_two]⟩
      have hU : fU ∈ V := Submodule.subset_span
        ⟨⟨mkG u0 1 isSL2_u0 isSL2_one 1, ⟨_, _, _, _, 1, rfl⟩⟩, funext fun g => by simp [fU, stdSemi]⟩
      have hC : fU - fA - fB ∈ V := V.sub_mem (V.sub_mem hU hA) hB
      let S := Submodule.span ℂ {h : groupG → ℂ | ∃ u ∈ V, ∃ v ∈ V, h = u * v}
      have h1_eq : (1 : groupG → ℂ) = (fU - fA - fB) * (fU - fA - fB) + (-4 : ℂ) • (fA * fB) := by
        funext ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩
        have hCeq : phi1 (x₁ * u0) - phi1 x₁ - phi2 x₁ = phi3 x₁ := by
          simp [phi1, phi2, phi3, u0, m2, Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hfU : fU ⟨mkG x₁ x₂ hx₁ hx₂ z, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ = phi1 (x₁ * u0) := by
          change phi1 (proj1 (mkG x₁ x₂ hx₁ hx₂ z * mkG u0 1 isSL2_u0 isSL2_one 1).1) = _
          rw [mkG_mul]; simp [mkG, proj1_rawMat]
        have hfA : fA ⟨mkG x₁ x₂ hx₁ hx₂ z, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ = phi1 x₁ := by
          change phi1 (proj1 (mkG x₁ x₂ hx₁ hx₂ z).1) = _; simp [mkG, proj1_rawMat]
        have hfB : fB ⟨mkG x₁ x₂ hx₁ hx₂ z, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ = phi2 x₁ := by
          change phi2 (proj1 (mkG x₁ x₂ hx₁ hx₂ z).1) = _; simp [mkG, proj1_rawMat]
        simp only [Pi.one_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hfU, hfA, hfB]
        rw [hCeq]
        simp only [phi1, phi2, phi3]
        have hdet : x₁ 0 0 * x₁ 1 1 - x₁ 0 1 * x₁ 1 0 = 1 := hx₁
        linear_combination -(((x₁ 0 0 * x₁ 1 1 - x₁ 0 1 * x₁ 1 0) + 1) * hdet)
      rw [h1_eq]
      exact S.add_mem (Submodule.subset_span ⟨_, hC, _, hC, rfl⟩)
        (S.smul_mem (-4) (Submodule.subset_span ⟨_, hA, _, hB, rfl⟩))
    have gen2 : charB 0 2 0 ∈ knopRootMonoid ℂ groupG groupB groupH0 := by
      apply Submonoid.subset_closure
      refine ⟨charB 0 1 0, charB 0 1 0, charB 0 0 0, stdSemi 0 1 0, stdSemi 0 1 0, stdSemi 0 0 0,
        by simpa using isRegSemi_stdSemi 0 1 0, by simpa using isRegSemi_stdSemi 0 1 0,
        by simpa using isRegSemi_stdSemi 0 0 0, ?_, by simp [charB_mul, charB_inv]⟩
      rw [rightTranslateSpan, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have heq1 : (fun g : groupG => stdSemi 0 0 0 (g.1 * w.1)) = (1 : groupG → ℂ) :=
        funext fun _ => by simp [stdSemi]
      change (fun g : groupG => stdSemi 0 0 0 (g.1 * w.1)) ∈ _
      rw [heq1]
      let V := rightTranslateSpan ℂ groupG (stdSemi 0 1 0)
      let fA : groupG → ℂ := fun g => phi1 (proj2 g.1)
      let fB : groupG → ℂ := fun g => phi2 (proj2 g.1)
      let fU : groupG → ℂ := fun g => phi1 (proj2 (g.1 * mkG 1 u0 isSL2_one isSL2_u0 1).1)
      have hA : fA ∈ V := Submodule.subset_span ⟨1, funext fun g => by simp [fA, stdSemi]⟩
      have hB : fB ∈ V := Submodule.subset_span
        ⟨⟨mkG 1 w2 isSL2_one isSL2_w2 1, ⟨_, _, _, _, 1, rfl⟩⟩, funext fun ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ => by
          dsimp only [fB]
          change stdSemi 0 1 0 (mkG x₁ x₂ hx₁ hx₂ z * mkG 1 w2 isSL2_one isSL2_w2 1) =
            phi2 (proj2 (mkG x₁ x₂ hx₁ hx₂ z).1)
          rw [mkG_mul]
          simp [stdSemi, mkG, proj2_rawMat, phi1, phi2, w2, m2,
            Matrix.mul_apply, Fin.sum_univ_two]⟩
      have hU : fU ∈ V := Submodule.subset_span
        ⟨⟨mkG 1 u0 isSL2_one isSL2_u0 1, ⟨_, _, _, _, 1, rfl⟩⟩, funext fun g => by simp [fU, stdSemi]⟩
      have hC : fU - fA - fB ∈ V := V.sub_mem (V.sub_mem hU hA) hB
      let S := Submodule.span ℂ {h : groupG → ℂ | ∃ u ∈ V, ∃ v ∈ V, h = u * v}
      have h1_eq : (1 : groupG → ℂ) = (fU - fA - fB) * (fU - fA - fB) + (-4 : ℂ) • (fA * fB) := by
        funext ⟨_, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩
        have hCeq : phi1 (x₂ * u0) - phi1 x₂ - phi2 x₂ = phi3 x₂ := by
          simp [phi1, phi2, phi3, u0, m2, Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hfU : fU ⟨mkG x₁ x₂ hx₁ hx₂ z, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ = phi1 (x₂ * u0) := by
          change phi1 (proj2 (mkG x₁ x₂ hx₁ hx₂ z * mkG 1 u0 isSL2_one isSL2_u0 1).1) = _
          rw [mkG_mul]; simp [mkG, proj2_rawMat]
        have hfA : fA ⟨mkG x₁ x₂ hx₁ hx₂ z, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ = phi1 x₂ := by
          change phi1 (proj2 (mkG x₁ x₂ hx₁ hx₂ z).1) = _; simp [mkG, proj2_rawMat]
        have hfB : fB ⟨mkG x₁ x₂ hx₁ hx₂ z, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩ = phi2 x₂ := by
          change phi2 (proj2 (mkG x₁ x₂ hx₁ hx₂ z).1) = _; simp [mkG, proj2_rawMat]
        simp only [Pi.one_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hfU, hfA, hfB]
        rw [hCeq]
        simp only [phi1, phi2, phi3]
        have hdet : x₂ 0 0 * x₂ 1 1 - x₂ 0 1 * x₂ 1 0 = 1 := hx₂
        linear_combination -(((x₂ 0 0 * x₂ 1 1 - x₂ 0 1 * x₂ 1 0) + 1) * hdet)
      rw [h1_eq]
      exact S.add_mem (Submodule.subset_span ⟨_, hC, _, hC, rfl⟩)
        (S.smul_mem (-4) (Submodule.subset_span ⟨_, hA, _, hB, rfl⟩))
    rintro _ ⟨k₁, k₂, rfl⟩
    have hfac : charB (2 * k₁) (2 * k₂) 0 = charB 2 0 0 ^ k₁ * charB 0 2 0 ^ k₂ := by
      rw [charB_pow, charB_pow, charB_mul]; congr 1 <;> ring
    rw [hfac]
    exact Submonoid.mul_mem _ (Submonoid.pow_mem _ gen1 k₁) (Submonoid.pow_mem _ gen2 k₂)

private lemma charB_zero : charB 0 0 0 = 1 := by ext b; simp [charB]

private lemma nSphericalRoots_eq :
    nSphericalRoots ℂ groupG groupB groupH0 = {charB 2 0 0, charB 0 2 0} := by
  have hmem : ∀ β, β ∈ knopRootMonoid ℂ groupG groupB groupH0 ↔
      ∃ k₁ k₂ : ℕ, β = charB (2 * k₁) (2 * k₂) 0 := fun β => by
    rw [← SetLike.mem_coe, knopRootMonoid_eq]; rfl
  ext β; constructor
  · rintro ⟨hβ, hne, hind⟩
    obtain ⟨k₁, k₂, rfl⟩ := (hmem β).mp hβ
    have hk : k₁ + k₂ = 1 := by
      by_cases h0 : k₁ = 0
      · subst h0
        have hk₂ : k₂ ≠ 0 := fun h => hne (by subst h; simp [charB_zero])
        by_contra h2
        rcases hind (charB 0 2 0) ((hmem _).mpr ⟨0, 1, by simp⟩)
          (charB 0 (2 * ((k₂ - 1 : ℕ) : ℤ)) 0) ((hmem _).mpr ⟨0, k₂ - 1, rfl⟩)
          (by rw [charB_mul]; congr 1 <;> omega) with h | h <;>
          (have := charB_inj (h.trans charB_zero.symm); omega)
      · by_cases h0' : k₂ = 0
        · subst h0'
          by_contra h1
          rcases hind (charB 2 0 0) ((hmem _).mpr ⟨1, 0, by simp⟩)
            (charB (2 * ((k₁ - 1 : ℕ) : ℤ)) 0 0) ((hmem _).mpr ⟨k₁ - 1, 0, rfl⟩)
            (by rw [charB_mul]; congr 1 <;> omega) with h | h <;>
            (have := charB_inj (h.trans charB_zero.symm); omega)
        · exfalso
          rcases hind (charB (2 * k₁) 0 0) ((hmem _).mpr ⟨k₁, 0, by simp⟩)
            (charB 0 (2 * k₂) 0) ((hmem _).mpr ⟨0, k₂, by simp⟩)
            (by simp [charB_mul]) with h | h <;>
            (have := charB_inj (h.trans charB_zero.symm); omega)
    rcases (show (k₁ = 1 ∧ k₂ = 0) ∨ (k₁ = 0 ∧ k₂ = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  · rintro (rfl | rfl)
    · refine ⟨(hmem _).mpr ⟨1, 0, by simp⟩,
        fun h => by have := charB_inj (h.trans charB_zero.symm); omega, ?_⟩
      intro β₁ h₁ β₂ h₂ hmul
      obtain ⟨a₁, a₂, rfl⟩ := (hmem β₁).mp h₁; obtain ⟨b₁, b₂, rfl⟩ := (hmem β₂).mp h₂
      rw [charB_mul] at hmul; have := charB_inj hmul
      rcases (show (a₁ = 0 ∧ a₂ = 0) ∨ (b₁ = 0 ∧ b₂ = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [charB_zero])
      · exact Or.inr (by simp [charB_zero])
    · refine ⟨(hmem _).mpr ⟨0, 1, by simp⟩,
        fun h => by have := charB_inj (h.trans charB_zero.symm); omega, ?_⟩
      intro β₁ h₁ β₂ h₂ hmul
      obtain ⟨a₁, a₂, rfl⟩ := (hmem β₁).mp h₁; obtain ⟨b₁, b₂, rfl⟩ := (hmem β₂).mp h₂
      rw [charB_mul] at hmul; have := charB_inj hmul
      rcases (show (a₁ = 0 ∧ a₂ = 0) ∨ (b₁ = 0 ∧ b₂ = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [charB_zero])
      · exact Or.inr (by simp [charB_zero])

private lemma distSphericalRoots_eq :
    distSphericalRoots ℂ groupG groupB groupH0 = {charB 1 0 0, charB 0 1 0} := by
  have center_sq : ∀ z : groupB, (∀ g : groupG, z.1 * g.1 = g.1 * z.1) →
      (proj1 z.1.1 0 0) ^ 2 = 1 ∧ (proj2 z.1.1 0 0) ^ 2 = 1 := fun z hz => by
    rcases z.2 with ⟨b₁, b₂, hb₁, hb₂, w, k₁, k₂, hzeq⟩
    have c1 : b₁ * w2 = w2 * b₁ := (mkG_inj (by
      simpa [hzeq, mkG_mul] using hz ⟨mkG w2 1 isSL2_w2 isSL2_one 1, ⟨_, _, _, _, 1, rfl⟩⟩)).1
    have c2 : b₂ * w2 = w2 * b₂ := (mkG_inj (by
      simpa [hzeq, mkG_mul] using hz ⟨mkG 1 w2 isSL2_one isSL2_w2 1, ⟨_, _, _, _, 1, rfl⟩⟩)).2.1
    have eq11 : b₁ 0 0 = b₁ 1 1 := by
      have := congrFun (congrFun c1 0) 1
      simp [w2, m2, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
    have eq22 : b₂ 0 0 = b₂ 1 1 := by
      have := congrFun (congrFun c2 0) 1
      simp [w2, m2, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
    simp only [hzeq, mkG, proj1_rawMat, proj2_rawMat]
    exact ⟨by rw [IsSL2, k₁, ← eq11] at hb₁; linear_combination hb₁,
      by rw [IsSL2, k₂, ← eq22] at hb₂; linear_combination hb₂⟩
  ext χ; constructor
  · rintro ⟨hsw, _, _, hsq, _⟩
    rw [sphericalWeights_eq] at hsw; rcases hsw with ⟨c₁, c₂, c₃, rfl⟩
    rw [nSphericalRoots_eq, charB_pow] at hsq
    rcases hsq with h | h
    · have := charB_inj h
      exact Or.inl (by rw [show c₁ = 1 by omega, show c₂ = 0 by omega, show c₃ = 0 by omega])
    · have := charB_inj h
      exact Or.inr (Set.mem_singleton_iff.mpr
        (by rw [show c₁ = 0 by omega, show c₂ = 1 by omega, show c₃ = 0 by omega]))
  · rintro (rfl | rfl)
    · refine ⟨by rw [sphericalWeights_eq]; exact ⟨1, 0, 0, rfl⟩,
        fun h => by have := charB_inj (h.trans charB_zero.symm); omega,
        fun m hm η hη hpow => ?_,
        by rw [nSphericalRoots_eq, charB_pow]; simp,
        fun z hz => Units.ext (by
          rcases z.2 with ⟨b₁, b₂, hb₁, hb₂, w, k₁, k₂, hzeq⟩
          have cs := (center_sq z hz).1
          have hz' : z = ⟨mkG b₁ b₂ hb₁ hb₂ w, ⟨b₁, b₂, hb₁, hb₂, w, k₁, k₂, rfl⟩⟩ := Subtype.ext hzeq
          rw [hz', charB_mkG _ _ _ hb₁ hb₂ w k₁ k₂]
          simp [hzeq, mkG, proj1_rawMat] at cs; simp [cs])⟩
      rw [sphericalWeights_eq] at hη; rcases hη with ⟨a₁, a₂, a₃, rfl⟩
      rw [charB_pow] at hpow
      have h1 := (charB_inj hpow).1
      have hdvd : (m : ℕ) ∣ 1 := Int.natCast_dvd_natCast.mp ⟨a₁, h1.symm⟩
      exact Nat.dvd_one.mp hdvd
    · refine ⟨by rw [sphericalWeights_eq]; exact ⟨0, 1, 0, rfl⟩,
        fun h => by have := charB_inj (h.trans charB_zero.symm); omega,
        fun m hm η hη hpow => ?_,
        by rw [nSphericalRoots_eq, charB_pow]; simp,
        fun z hz => Units.ext (by
          rcases z.2 with ⟨b₁, b₂, hb₁, hb₂, w, k₁, k₂, hzeq⟩
          have cs := (center_sq z hz).2
          have hz' : z = ⟨mkG b₁ b₂ hb₁ hb₂ w, ⟨b₁, b₂, hb₁, hb₂, w, k₁, k₂, rfl⟩⟩ := Subtype.ext hzeq
          rw [hz', charB_mkG _ _ _ hb₁ hb₂ w k₁ k₂]
          simp [hzeq, mkG, proj2_rawMat] at cs; simp [cs])⟩
      rw [sphericalWeights_eq] at hη; rcases hη with ⟨a₁, a₂, a₃, rfl⟩
      rw [charB_pow] at hpow
      have h2 := (charB_inj hpow).2.1
      have hdvd : (m : ℕ) ∣ 1 := Int.natCast_dvd_natCast.mp ⟨a₂, h2.symm⟩
      exact Nat.dvd_one.mp hdvd

/-! ### Part 6: Normalizers, `Aut_d(X) ≅ μ₂`, Induced `Gal(ℂ/ℝ)`-Actions, and Non-Surjectivity -/

private lemma norm_T0_sl2 {x : Mat2} (hx : IsSL2 x)
    (hn : ∀ s : ℂˣ, IsDiag2 (x * diag2 s * inv2 x)) : IsDiag2 x ∨ IsAnti2 x := by
  let s : ℂˣ := Units.mk0 2 (by norm_num)
  rcases hn s with ⟨h01, h10⟩
  have e1 : x 0 0 * x 0 1 = 0 := by
    simp [diag2, inv2, m2, s, Matrix.mul_apply, Fin.sum_univ_two] at h01
    linear_combination (-2 / 3 : ℂ) * h01
  have e2 : x 1 0 * x 1 1 = 0 := by
    simp [diag2, inv2, m2, s, Matrix.mul_apply, Fin.sum_univ_two] at h10
    linear_combination (2 / 3 : ℂ) * h10
  rcases mul_eq_zero.mp e1 with a0 | b0 <;> rcases mul_eq_zero.mp e2 with c0 | d0
  · exfalso; rw [IsSL2, a0, c0] at hx; norm_num at hx
  · exact Or.inr ⟨a0, d0⟩
  · exact Or.inl ⟨b0, c0⟩
  · exfalso; rw [IsSL2, b0, d0] at hx; norm_num at hx

private lemma mem_normalizerIn_H0_iff (g : GL6) :
    g ∈ normalizerIn groupG groupH0 ↔
      ∃ (x₁ x₂ : Mat2) (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ),
        (IsDiag2 x₁ ∨ IsAnti2 x₁) ∧ (IsDiag2 x₂ ∨ IsAnti2 x₂) ∧ g = mkG x₁ x₂ hx₁ hx₂ z := by
  constructor
  · rintro ⟨hnorm, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩
    have n1 : IsDiag2 x₁ ∨ IsAnti2 x₁ := norm_T0_sl2 hx₁ fun s => by
      have hm : mkG (diag2 s) 1 (isSL2_diag2 s) isSL2_one 1 ∈ groupH0 :=
        ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      rcases (hnorm _).mp hm with ⟨y₁, y₂, hy₁, hy₂, d₁, d₂, heq⟩
      simp only [mkG_inv, mkG_mul, mul_one, mul_inv_cancel] at heq
      have := (mkG_inj heq).1; rwa [this]
    have n2 : IsDiag2 x₂ ∨ IsAnti2 x₂ := norm_T0_sl2 hx₂ fun s => by
      have hm : mkG 1 (diag2 s) isSL2_one (isSL2_diag2 s) 1 ∈ groupH0 :=
        ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      rcases (hnorm _).mp hm with ⟨y₁, y₂, hy₁, hy₂, d₁, d₂, heq⟩
      simp only [mkG_inv, mkG_mul, mul_one, mul_inv_cancel] at heq
      have := (mkG_inj heq).2.1; rwa [this]
    exact ⟨x₁, x₂, hx₁, hx₂, z, n1, n2, rfl⟩
  · rintro ⟨x₁, x₂, hx₁, hx₂, z, n₁, n₂, rfl⟩
    have conj_diag : ∀ (x y : Mat2), IsDiag2 x ∨ IsAnti2 x → IsDiag2 y →
        IsDiag2 (x * y * inv2 x) := fun x y hx hy => by
      rcases hx with d | a
      · constructor <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, d.1, d.2, hy.1, hy.2]
      · constructor <;> simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, a.1, a.2, hy.1, hy.2]
    have conj_inv : ∀ (x : Mat2), IsDiag2 x ∨ IsAnti2 x → IsDiag2 (inv2 x) ∨ IsAnti2 (inv2 x) :=
      fun x hx => hx.imp
        (fun d => ⟨by simp [inv2, m2, d.1], by simp [inv2, m2, d.2]⟩)
        (fun a => ⟨by simp [inv2, m2, a.2], by simp [inv2, m2, a.1]⟩)
    refine ⟨fun h => ⟨fun hh => ?_, fun hh => ?_⟩, ⟨x₁, x₂, hx₁, hx₂, z, rfl⟩⟩
    · rcases hh with ⟨y₁, y₂, hy₁, hy₂, d₁, d₂, rfl⟩
      exact ⟨_, _, isSL2_mul (isSL2_mul hx₁ hy₁) (isSL2_inv2 hx₁),
        isSL2_mul (isSL2_mul hx₂ hy₂) (isSL2_inv2 hx₂),
        conj_diag x₁ y₁ n₁ d₁, conj_diag x₂ y₂ n₂ d₂, by simp [mkG_inv, mkG_mul]⟩
    · rcases hh with ⟨y₁, y₂, hy₁, hy₂, d₁, d₂, heq⟩
      have : h = (mkG x₁ x₂ hx₁ hx₂ z)⁻¹ *
          (mkG x₁ x₂ hx₁ hx₂ z * h * (mkG x₁ x₂ hx₁ hx₂ z)⁻¹) *
          mkG x₁ x₂ hx₁ hx₂ z := by group
      rw [this, heq, mkG_inv]
      have hi1 : inv2 (inv2 x₁) = x₁ := mat2_ext rfl (by simp [inv2, m2]) (by simp [inv2, m2]) rfl
      have hi2 : inv2 (inv2 x₂) = x₂ := mat2_ext rfl (by simp [inv2, m2]) (by simp [inv2, m2]) rfl
      refine ⟨_, _, isSL2_mul (isSL2_mul (isSL2_inv2 hx₁) hy₁) hx₁,
        isSL2_mul (isSL2_mul (isSL2_inv2 hx₂) hy₂) hx₂,
        by have h := conj_diag (inv2 x₁) y₁ (conj_inv x₁ n₁) d₁; rwa [hi1] at h,
        by have h := conj_diag (inv2 x₂) y₂ (conj_inv x₂ n₂) d₂; rwa [hi2] at h,
        by simp [mkG_mul]⟩

private lemma normalizerIn_H0_le_both :
    normalizerIn groupG groupH0 ≤ normalizerInBoth groupG groupH groupH0 := by
  intro g hg
  obtain ⟨x₁, x₂, hx₁, hx₂, z, n₁, n₂, rfl⟩ := (mem_normalizerIn_H0_iff g).mp hg
  have conj_da : ∀ (x y : Mat2), IsDiag2 x ∨ IsAnti2 x →
      (IsDiag2 y → IsDiag2 (x * y * inv2 x)) ∧ (IsAnti2 y → IsAnti2 (x * y * inv2 x)) :=
    fun x y hx => by
      rcases hx with d | a
      · exact ⟨fun e => ⟨by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, d.1, d.2, e.1, e.2],
            by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, d.1, d.2, e.1, e.2]⟩,
          fun e => ⟨by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, d.1, d.2, e.1, e.2],
            by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, d.1, d.2, e.1, e.2]⟩⟩
      · exact ⟨fun e => ⟨by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, a.1, a.2, e.1, e.2],
            by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, a.1, a.2, e.1, e.2]⟩,
          fun e => ⟨by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, a.1, a.2, e.1, e.2],
            by simp [inv2, m2, Matrix.mul_apply, Fin.sum_univ_two, a.1, a.2, e.1, e.2]⟩⟩
  have conj_mem : ∀ {a₁ a₂ : Mat2} (ha₁ : IsSL2 a₁) (ha₂ : IsSL2 a₂) (w : ℂˣ),
      IsDiag2 a₁ ∨ IsAnti2 a₁ → IsDiag2 a₂ ∨ IsAnti2 a₂ →
      ∀ h ∈ groupH, mkG a₁ a₂ ha₁ ha₂ w * h * (mkG a₁ a₂ ha₁ ha₂ w)⁻¹ ∈ groupH := by
    rintro a₁ a₂ ha₁ ha₂ w m₁ m₂ _ ⟨y₁, y₂, hy₁, hy₂, z₀, hz₀, rfl⟩
    refine ⟨_, _, isSL2_mul (isSL2_mul ha₁ hy₁) (isSL2_inv2 ha₁),
      isSL2_mul (isSL2_mul ha₂ hy₂) (isSL2_inv2 ha₂), z₀, ?_, by
      simp only [mkG_inv, mkG_mul]
      have : w * z₀ * w⁻¹ = z₀ := by rw [mul_comm w z₀, mul_inv_cancel_right]
      rw [this]⟩
    exact hz₀.imp (fun ⟨hz, e₁, e₂⟩ => ⟨hz, (conj_da a₁ y₁ m₁).1 e₁, (conj_da a₂ y₂ m₂).1 e₂⟩)
      (fun ⟨hz, e₁, e₂⟩ => ⟨hz, (conj_da a₁ y₁ m₁).2 e₁, (conj_da a₂ y₂ m₂).2 e₂⟩)
  refine ⟨⟨fun h => ⟨conj_mem hx₁ hx₂ z n₁ n₂ h, fun hh => ?_⟩, hg.1⟩, hg.2⟩
  have hinv := conj_mem (a₁ := inv2 x₁) (a₂ := inv2 x₂) (isSL2_inv2 hx₁) (isSL2_inv2 hx₂) z⁻¹
    (n₁.imp (fun d => ⟨by simp [inv2, m2, d.1], by simp [inv2, m2, d.2]⟩)
      (fun a => ⟨by simp [inv2, m2, a.2], by simp [inv2, m2, a.1]⟩))
    (n₂.imp (fun d => ⟨by simp [inv2, m2, d.1], by simp [inv2, m2, d.2]⟩)
      (fun a => ⟨by simp [inv2, m2, a.2], by simp [inv2, m2, a.1]⟩)) _ hh
  rw [← mkG_inv hx₁ hx₂ z] at hinv
  have heq : (mkG x₁ x₂ hx₁ hx₂ z)⁻¹ * (mkG x₁ x₂ hx₁ hx₂ z * h * (mkG x₁ x₂ hx₁ hx₂ z)⁻¹) *
      ((mkG x₁ x₂ hx₁ hx₂ z)⁻¹)⁻¹ = h := by group
  rwa [heq] at hinv

private lemma fixesDist_iff {x₁ x₂ : Mat2} (hx₁ : IsSL2 x₁) (hx₂ : IsSL2 x₂) (z : ℂˣ)
    (n₁ : IsDiag2 x₁ ∨ IsAnti2 x₁) (n₂ : IsDiag2 x₂ ∨ IsAnti2 x₂) :
    FixesDistinguishedRoots ℂ groupG groupB groupH0 (mkG x₁ x₂ hx₁ hx₂ z) ↔
      IsDiag2 x₁ ∧ IsDiag2 x₂ := by
  constructor
  · intro hfix
    have rat_of_reg : ∀ {η f}, IsRegBSemiInvariant ℂ groupG groupB groupH0 η f →
        IsRatBSemiInvariant ℂ groupG groupB groupH0 η f (fun _ => 1) :=
      fun ⟨h1, h2, ⟨g, hg⟩, h4, h5⟩ =>
        ⟨h1, h2, ⟨1, 0, fun _ _ => by simp⟩, ⟨g, hg, one_ne_zero⟩,
          fun h g => by simp [h4 h g], fun b g => by simp [h5 b g]⟩
    refine ⟨n₁.resolve_right fun a₁ => ?_, n₂.resolve_right fun a₂ => ?_⟩
    · obtain ⟨s₁, rfl⟩ := anti2_eq_diag2_mul_w2 hx₁ a₁
      have h := hfix (charB 1 0 0) (by rw [distSphericalRoots_eq]; simp)
        (stdSemi 1 0 0) (fun _ => 1) (by simpa using rat_of_reg (isRegSemi_stdSemi 1 0 0))
        ⟨g0, g0_mem_G⟩
      have hval : stdSemi 1 0 0 (mkG (diag2 s₁ * w2) x₂ hx₁ hx₂ z * g0) * 1 =
          stdSemi 1 0 0 g0 * 1 := h
      rw [g0, mkG_mul] at hval
      simp only [stdSemi, mkG, proj1_rawMat, Matrix.mul_assoc, (phi_diag2 s₁ _).1,
        (phi_w2 u0).1, pow_one, pow_zero, zpow_zero, mul_one] at hval
      simp [phi1, u0, m2] at hval; norm_num at hval
    · obtain ⟨s₂, rfl⟩ := anti2_eq_diag2_mul_w2 hx₂ a₂
      have h := hfix (charB 0 1 0) (by rw [distSphericalRoots_eq]; simp)
        (stdSemi 0 1 0) (fun _ => 1) (by simpa using rat_of_reg (isRegSemi_stdSemi 0 1 0))
        ⟨g0, g0_mem_G⟩
      have hval : stdSemi 0 1 0 (mkG x₁ (diag2 s₂ * w2) hx₁ hx₂ z * g0) * 1 =
          stdSemi 0 1 0 g0 * 1 := h
      rw [g0, mkG_mul] at hval
      simp only [stdSemi, mkG, proj2_rawMat, Matrix.mul_assoc, (phi_diag2 s₂ _).1,
        (phi_w2 u0).1, pow_one, pow_zero, zpow_zero, mul_one, one_mul] at hval
      simp [phi1, u0, m2] at hval; norm_num at hval
  · rintro ⟨d₁, d₂⟩ χ hχ P Q hPQ g
    let h0 : groupH0 := ⟨mkG x₁ x₂ hx₁ hx₂ 1, ⟨x₁, x₂, hx₁, hx₂, d₁, d₂, rfl⟩⟩
    let cz : groupB := ⟨mkG 1 1 isSL2_one isSL2_one z, ⟨1, 1, isSL2_one, isSL2_one, z, rfl, rfl, rfl⟩⟩
    have hχz : (χ cz : ℂ) = 1 := by
      rw [distSphericalRoots_eq] at hχ
      rcases hχ with rfl | rfl <;> simp [cz, charB_mkG]
    have hcomm : ∀ y : groupG, cz.1 * y.1 = y.1 * cz.1 := fun y => by
      rcases y.2 with ⟨y₁, y₂, hy₁, hy₂, w, hy⟩
      simp [cz, hy, mkG_mul, mul_comm z w]
    have hx_eq : mkG x₁ x₂ hx₁ hx₂ z = h0.1 * cz.1 := by simp [h0, cz, mkG_mul]
    have hmul0 : ∀ y ∈ groupG,
        (P (h0.1 * cz.1 * y) * Q y - P y * Q (h0.1 * cz.1 * y)) * Q (cz.1 * y) = 0 := by
      intro y hy
      have e1 := hPQ.2.2.2.2.1 h0 ⟨cz.1 * y, groupG.mul_mem ⟨1, 1, isSL2_one, isSL2_one, z, rfl⟩ hy⟩
      have e2 := hPQ.2.2.2.2.2 cz ⟨y, hy⟩
      rw [hχz, one_mul, ← hcomm ⟨y, hy⟩] at e2
      rw [mul_assoc h0.1 cz.1 y]
      calc (P (h0.1 * (cz.1 * y)) * Q y - P y * Q (h0.1 * (cz.1 * y))) * Q (cz.1 * y)
          = (P (h0.1 * (cz.1 * y)) * Q (cz.1 * y)) * Q y -
              P y * Q (h0.1 * (cz.1 * y)) * Q (cz.1 * y) := by ring
        _ = (P (cz.1 * y) * Q y) * Q (h0.1 * (cz.1 * y)) -
              P y * Q (h0.1 * (cz.1 * y)) * Q (cz.1 * y) := by rw [e1]; ring
        _ = 0 := by rw [e2]; ring
    have reg_l : ∀ {u : GL6 → ℂ} (a : GL6), a ∈ groupG →
        IsRegularOnGL ℂ (groupG : Set GL6) u →
        IsRegularOnGL ℂ (groupG : Set GL6) (fun y => u (a * y)) := by
      rintro u a ha ⟨pu, ru, hpu⟩
      let sub : Fin 6 × Fin 6 → MvPolynomial (Fin 6 × Fin 6) ℂ := fun ij =>
        ∑ k : Fin 6, C (a.1 ij.1 k) * X (k, ij.2)
      refine ⟨aeval sub pu, 0, fun y hy => ?_⟩
      have hay := groupG.mul_mem ha hy
      have h := hpu (a * y) hay
      rcases hay with ⟨a₁, a₂, ha₁, ha₂, w, heq⟩
      rw [heq, det_mkG, one_pow, mul_one] at h; rw [← heq] at h
      dsimp only; rw [pow_zero, mul_one, h]
      have hc := AlgHom.congr_fun (MvPolynomial.comp_aeval sub
        (aeval (fun ij : Fin 6 × Fin 6 => y.1 ij.1 ij.2))) pu
      exact (hc.trans (by congr 1; ext ij; simp [sub, Matrix.mul_apply])).symm
    have reg_diff : IsRegularOnGL ℂ (groupG : Set GL6)
        (fun y => P (h0.1 * cz.1 * y) * Q y - P y * Q (h0.1 * cz.1 * y)) := by
      have hxG : h0.1 * cz.1 ∈ groupG := ⟨x₁, x₂, hx₁, hx₂, z, hx_eq.symm⟩
      rcases reg_l _ hxG hPQ.2.1 with ⟨p1, r1, hp1⟩
      rcases hPQ.2.2.1 with ⟨q0, rq, hq0⟩
      rcases hPQ.2.1 with ⟨p0, rp, hp0⟩
      rcases reg_l _ hxG hPQ.2.2.1 with ⟨q1, r2, hq1⟩
      refine ⟨p1 * q0 - p0 * q1, 0, fun y hy => ?_⟩
      have hd : y.1.det = 1 := by rcases hy with ⟨_, _, _, _, _, rfl⟩; exact det_mkG _ _ _
      have e1 := hp1 y hy; have e2 := hq0 y hy; have e3 := hp0 y hy; have e4 := hq1 y hy
      simp only [hd, one_pow, mul_one] at e1 e2 e3 e4 ⊢
      simp [e1, e2, e3, e4]
    have hczG : cz.1 ∈ groupG := ⟨1, 1, isSL2_one, isSL2_one, z, rfl⟩
    rcases reg_mul_eq_zero_on_G reg_diff (reg_l cz.1 hczG hPQ.2.2.1) hmul0 with hL | hR
    · rw [hx_eq]; exact sub_eq_zero.mp (hL g.1 g.2)
    · exfalso
      rcases hPQ.2.2.2.1 with ⟨g₁, _, hQg₁⟩
      have := hR (cz.1⁻¹ * g₁.1) (groupG.mul_mem (groupG.inv_mem hczG) g₁.2)
      rw [mul_inv_cancel_left] at this
      exact hQg₁ this

/-- Doubling sign homomorphism `N_G(H₀) →* ℤˣ` sending `mkG x₁ x₂ z ↦ ε(x₁) · ε(x₂)`. -/
noncomputable def rawSign (x : normalizerIn groupG groupH0) : ℤˣ :=
  open scoped Classical in
  (if IsDiag2 (proj1 x.1.1) then (1 : ℤˣ) else -1) *
    (if IsDiag2 (proj2 x.1.1) then (1 : ℤˣ) else -1)

private lemma not_diag_and_anti {x : Mat2} (hx : IsSL2 x) (hd : IsDiag2 x) (ha : IsAnti2 x) :
    False := by
  rw [IsSL2, hd.1, ha.1] at hx; norm_num at hx

private lemma rawSignHom_mul (a b : normalizerIn groupG groupH0) :
    rawSign (a * b) = rawSign a * rawSign b := by
  classical
  obtain ⟨x₁, x₂, hx₁, hx₂, z₁, n₁, n₂, ha⟩ := (mem_normalizerIn_H0_iff a.1).mp a.2
  obtain ⟨y₁, y₂, hy₁, hy₂, z₂, m₁, m₂, hb⟩ := (mem_normalizerIn_H0_iff b.1).mp b.2
  have hab : (a * b).1 = mkG (x₁ * y₁) (x₂ * y₂) (isSL2_mul hx₁ hy₁)
      (isSL2_mul hx₂ hy₂) (z₁ * z₂) := by change a.1 * b.1 = _; rw [ha, hb, mkG_mul]
  have fac : ∀ (x y : Mat2), IsSL2 x → IsSL2 y → (IsDiag2 x ∨ IsAnti2 x) →
      (IsDiag2 y ∨ IsAnti2 y) →
      (if IsDiag2 (x * y) then (1 : ℤˣ) else -1) =
        (if IsDiag2 x then 1 else -1) * (if IsDiag2 y then 1 else -1) := by
    intro x y hx hy nx ny
    rcases nx with dx | ax <;> rcases ny with dy | ay
    · have dxy : IsDiag2 (x * y) :=
        ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, dx.1, dy.1],
          by simp [Matrix.mul_apply, Fin.sum_univ_two, dx.2, dy.2]⟩
      simp [dx, dy, dxy]
    · have axy : IsAnti2 (x * y) :=
        ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, dx.1, ay.1],
          by simp [Matrix.mul_apply, Fin.sum_univ_two, dx.2, ay.2]⟩
      simp [dx, show ¬ IsDiag2 y from fun h => not_diag_and_anti hy h ay,
        show ¬ IsDiag2 (x * y) from fun h => not_diag_and_anti (isSL2_mul hx hy) h axy]
    · have axy : IsAnti2 (x * y) :=
        ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ax.1, dy.2],
          by simp [Matrix.mul_apply, Fin.sum_univ_two, ax.2, dy.1]⟩
      simp [dy, show ¬ IsDiag2 x from fun h => not_diag_and_anti hx h ax,
        show ¬ IsDiag2 (x * y) from fun h => not_diag_and_anti (isSL2_mul hx hy) h axy]
    · have dxy : IsDiag2 (x * y) :=
        ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, ax.1, ay.2],
          by simp [Matrix.mul_apply, Fin.sum_univ_two, ax.2, ay.1]⟩
      simp [dxy, show ¬ IsDiag2 x from fun h => not_diag_and_anti hx h ax,
        show ¬ IsDiag2 y from fun h => not_diag_and_anti hy h ay]
  simp only [rawSign, hab, ha, hb, mkG, proj1_rawMat, proj2_rawMat,
    fac x₁ y₁ hx₁ hy₁ n₁ m₁, fac x₂ y₂ hx₂ hy₂ n₂ m₂]
  exact mul_mul_mul_comm _ _ _ _

noncomputable def rawSignHom : normalizerIn groupG groupH0 →* ℤˣ where
  toFun := rawSign
  map_one' := by
    classical
    have d1 : IsDiag2 (1 : Mat2) := ⟨rfl, rfl⟩
    change (if IsDiag2 (proj1 (1 : GL6).1) then (1 : ℤˣ) else -1) *
      (if IsDiag2 (proj2 (1 : GL6).1) then 1 else -1) = 1
    simp [← mkG_one, mkG, proj1_rawMat, proj2_rawMat, d1]
  map_mul' := rawSignHom_mul

private lemma autDPrekernel_eq_ker :
    autDPrekernel ℂ groupG groupB groupH groupH0 = rawSignHom.ker := by
  classical
  apply le_antisymm
  · rw [autDPrekernel]; apply Subgroup.normalClosure_le_normal
    rintro x (hxH | hxF)
    · rcases hxH with ⟨x₁, x₂, hx₁, hx₂, z, hz, hx⟩
      change rawSign x = 1
      simp only [rawSign, hx, mkG, proj1_rawMat, proj2_rawMat]
      rcases hz with ⟨_, d₁, d₂⟩ | ⟨_, a₁, a₂⟩
      · simp [d₁, d₂]
      · simp [show ¬ IsDiag2 x₁ from fun h => not_diag_and_anti hx₁ h a₁,
          show ¬ IsDiag2 x₂ from fun h => not_diag_and_anti hx₂ h a₂]
    · obtain ⟨x₁, x₂, hx₁, hx₂, z, n₁, n₂, hx⟩ := (mem_normalizerIn_H0_iff x.1).mp x.2
      change FixesDistinguishedRoots ℂ groupG groupB groupH0 x.1 at hxF; rw [hx] at hxF
      obtain ⟨d₁, d₂⟩ := (fixesDist_iff hx₁ hx₂ z n₁ n₂).mp hxF
      change rawSign x = 1
      simp [rawSign, hx, mkG, proj1_rawMat, proj2_rawMat, d₁, d₂]
  · intro x hx
    obtain ⟨x₁, x₂, hx₁, hx₂, z, n₁, n₂, hxeq⟩ := (mem_normalizerIn_H0_iff x.1).mp x.2
    change rawSign x = 1 at hx
    simp only [rawSign, hxeq, mkG, proj1_rawMat, proj2_rawMat] at hx
    rcases n₁ with d₁ | a₁ <;> rcases n₂ with d₂ | a₂
    · exact Subgroup.subset_normalClosure (Or.inr (by
        change FixesDistinguishedRoots ℂ groupG groupB groupH0 x.1
        rw [hxeq]; exact (fixesDist_iff hx₁ hx₂ z (Or.inl d₁) (Or.inl d₂)).mpr ⟨d₁, d₂⟩))
    · simp [d₁, show ¬ IsDiag2 x₂ from fun h => not_diag_and_anti hx₂ h a₂] at hx
    · simp [d₂, show ¬ IsDiag2 x₁ from fun h => not_diag_and_anti hx₁ h a₁] at hx
    · let xH : normalizerIn groupG groupH0 :=
        ⟨mkG x₁ x₂ hx₁ hx₂ (-1), (mem_normalizerIn_H0_iff _).mpr
          ⟨x₁, x₂, hx₁, hx₂, -1, Or.inr a₁, Or.inr a₂, rfl⟩⟩
      let xZ : normalizerIn groupG groupH0 :=
        ⟨mkG 1 1 isSL2_one isSL2_one (-z), (mem_normalizerIn_H0_iff _).mpr
          ⟨1, 1, isSL2_one, isSL2_one, -z, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
      have hfac : x = xH * xZ := Subtype.ext (by
        change x.1 = xH.1 * xZ.1; simp [hxeq, xH, xZ, mkG_mul])
      rw [hfac]
      exact Subgroup.mul_mem _
        (Subgroup.subset_normalClosure (Or.inl ⟨x₁, x₂, hx₁, hx₂, -1, Or.inr ⟨rfl, a₁, a₂⟩, rfl⟩))
        (Subgroup.subset_normalClosure (Or.inr ((fixesDist_iff isSL2_one isSL2_one (-z)
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).mpr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)))

noncomputable def signD : autD ℂ groupG groupB groupH groupH0 →* ℤˣ :=
  QuotientGroup.lift (autDPrekernel ℂ groupG groupB groupH groupH0) rawSignHom
    (fun _ hx => autDPrekernel_eq_ker ▸ hx)

private lemma signD_injective : Function.Injective signD := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂' q₁ q₂ (fun a b hab => ?_) h
  apply QuotientGroup.eq.mpr
  rw [autDPrekernel_eq_ker, MonoidHom.mem_ker, map_mul, map_inv]
  exact inv_mul_eq_one.mpr hab

/-- Every `σ : ℂ ≃ₐ[ℝ] ℂ` is either `1` or `Complex.conjAe` (since `σ(i) = ±i` and `1, i` span `ℂ`). -/
private lemma gal_CR_eq (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  have hsq : (σ Complex.I) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left; ext z
    rw [← Complex.re_add_im z, map_add, map_mul, hpos, AlgEquiv.one_apply]
    have hr : ∀ r : ℝ, σ (r : ℂ) = (r : ℂ) := σ.commutes
    rw [hr, hr, Complex.re_add_im]
  · right; ext z
    rw [← Complex.re_add_im z, map_add, map_mul, hneg]
    have hr : ∀ r : ℝ, σ (r : ℂ) = (r : ℂ) := σ.commutes
    rw [hr, hr]
    have hcr : Complex.conjAe z = (z.re : ℂ) + (z.im : ℂ) * (-Complex.I) := by
      have hrc : ∀ r : ℝ, Complex.conjAe (r : ℂ) = (r : ℂ) := Complex.conjAe.commutes
      conv_lhs => rw [← Complex.re_add_im z]
      rw [map_add, map_mul, hrc, hrc]; simp [Complex.conj_I]
    rw [Complex.re_add_im z]; exact hcr.symm

private lemma galActGL_norm_both (σ : ℂ ≃ₐ[ℝ] ℂ) {g : GL6}
    (hg : g ∈ normalizerInBoth groupG groupH groupH0) :
    galActGL σ g ∈ normalizerInBoth groupG groupH groupH0 := by
  have hinv_mem : ∀ {S : Set GL6}, IsGLDefinedOver ℝ ℂ S →
      g ∈ Subgroup.normalizer S → galActGL σ g ∈ Subgroup.normalizer S := fun hS hn x => by
    have hmap : ∀ (τ : ℂ ≃ₐ[ℝ] ℂ) (a b : GL6),
        galActGL τ (a * b) = galActGL τ a * galActGL τ b :=
      fun τ a b => map_mul (Matrix.GeneralLinearGroup.map τ.toRingHom) a b
    have hmapi : ∀ (τ : ℂ ≃ₐ[ℝ] ℂ) (a : GL6), galActGL τ a⁻¹ = (galActGL τ a)⁻¹ :=
      fun τ a => map_inv (Matrix.GeneralLinearGroup.map τ.toRingHom) a
    have hback : ∀ a : GL6, galActGL σ (galActGL σ.symm a) = a := fun a =>
      Units.ext (by ext i j; simp [galActGL])
    constructor
    · intro hx
      have := galActGL_mem_of_definedOver hS σ ((hn (galActGL σ.symm x)).mp
        (galActGL_mem_of_definedOver hS σ.symm hx))
      rw [hmap, hmap, hmapi, hback] at this; exact this
    · intro hx
      have := galActGL_mem_of_definedOver hS σ.symm hx
      have hback' : ∀ a : GL6, galActGL σ.symm (galActGL σ a) = a := fun a =>
        Units.ext (by ext i j; exact σ.symm_apply_apply _)
      rw [hmap, hmap, hmapi, hback'] at this
      exact galActGL_mem_of_definedOver hS σ ((hn (galActGL σ.symm x)).mpr this) |> fun h => by
        rwa [hback] at h
  exact ⟨⟨hinv_mem isDefinedOver_H hg.1.1, hinv_mem isDefinedOver_H0 hg.1.2⟩,
    galActGL_mem_of_definedOver isDefinedOver_G σ hg.2⟩

private lemma galActGL_norm_H0 (σ : ℂ ≃ₐ[ℝ] ℂ) {g : GL6}
    (hg : g ∈ normalizerIn groupG groupH0) :
    galActGL σ g ∈ normalizerIn groupG groupH0 := by
  have := galActGL_norm_both σ (normalizerIn_H0_le_both hg)
  exact ⟨this.1.2, this.2⟩

private lemma rawSign_galActGL (σ : ℂ ≃ₐ[ℝ] ℂ) (x : normalizerIn groupG groupH0) :
    rawSign ⟨galActGL σ x.1, galActGL_norm_H0 σ x.2⟩ = rawSign x := by
  classical
  rcases gal_CR_eq σ with rfl | rfl
  · exact congrArg rawSign (Subtype.ext (Units.ext (by ext i j; rfl)))
  · obtain ⟨x₁, x₂, hx₁, hx₂, z, _, _, hx⟩ := (mem_normalizerIn_H0_iff x.1).mp x.2
    obtain ⟨hc₂, hc₁, hconj⟩ := galActGL_conj_mkG hx₁ hx₂ z
    have dconj : ∀ y : Mat2, IsDiag2 (conj2 y) ↔ IsDiag2 y := fun y => by
      simp [IsDiag2, conj2, m2]
    have hgx : galActGL Complex.conjAe x.1 = mkG (conj2 x₂) (conj2 x₁) hc₂ hc₁
        (Units.map Complex.conjAe.toRingHom.toMonoidHom z) := by rw [hx, hconj]
    change (if IsDiag2 (proj1 (galActGL Complex.conjAe x.1).1) then (1 : ℤˣ) else -1) *
        (if IsDiag2 (proj2 (galActGL Complex.conjAe x.1).1) then (1 : ℤˣ) else -1) =
      (if IsDiag2 (proj1 x.1.1) then (1 : ℤˣ) else -1) *
        (if IsDiag2 (proj2 x.1.1) then (1 : ℤˣ) else -1)
    rw [hgx, hx]
    simp only [mkG, proj1_rawMat, proj2_rawMat, dconj]
    exact mul_comm _ _

private lemma not_doublingH1Surjective :
    ¬ IsDoublingH1Surjective ℝ ℂ groupG groupB groupH groupH0 := by
  classical
  intro hsurj
  -- Explicit induced `Gal(ℂ/ℝ)`-actions on `autGroup` and `autD`:
  let nActA : (ℂ ≃ₐ[ℝ] ℂ) → normalizerInBoth groupG groupH groupH0 →*
      normalizerInBoth groupG groupH groupH0 := fun σ =>
    { toFun := fun x => ⟨galActGL σ x.1, galActGL_norm_both σ x.2⟩
      map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map σ.toRingHom))
      map_mul' := fun a b => Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map σ.toRingHom) a.1 b.1) }
  let actA : (ℂ ≃ₐ[ℝ] ℂ) → autGroup groupG groupH groupH0 → autGroup groupG groupH groupH0 :=
    fun σ => QuotientGroup.map (stabSubgroup groupG groupH groupH0)
      (stabSubgroup groupG groupH groupH0) (nActA σ)
      (fun x hx => galActGL_mem_of_definedOver isDefinedOver_H σ hx)
  let nActD : (ℂ ≃ₐ[ℝ] ℂ) → normalizerIn groupG groupH0 →* normalizerIn groupG groupH0 :=
    fun σ =>
      { toFun := fun x => ⟨galActGL σ x.1, galActGL_norm_H0 σ x.2⟩
        map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map σ.toRingHom))
        map_mul' := fun a b => Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map σ.toRingHom) a.1 b.1) }
  let actD : (ℂ ≃ₐ[ℝ] ℂ) → autD ℂ groupG groupB groupH groupH0 →
      autD ℂ groupG groupB groupH groupH0 :=
    fun σ => QuotientGroup.map (autDPrekernel ℂ groupG groupB groupH groupH0)
      (autDPrekernel ℂ groupG groupB groupH groupH0) (nActD σ)
      (fun x hx => by
        rw [autDPrekernel_eq_ker] at hx ⊢
        change rawSign ⟨galActGL σ x.1, _⟩ = 1
        rw [rawSign_galActGL]; exact hx)
  have hIndA : IsInducedGalAction ℝ ℂ (normalizerInBoth groupG groupH groupH0)
      (stabSubgroup groupG groupH groupH0) actA :=
    ⟨fun σ x => galActGL_norm_both σ x.2, fun σ x y hy => by
      change QuotientGroup.mk (nActA σ x) = QuotientGroup.mk y
      congr 1; exact Subtype.ext hy.symm⟩
  have hIndD : IsInducedGalAction ℝ ℂ (normalizerIn groupG groupH0)
      (autDPrekernel ℂ groupG groupB groupH groupH0) actD :=
    ⟨fun σ x => galActGL_norm_H0 σ x.2, fun σ x y hy => by
      change QuotientGroup.mk (nActD σ x) = QuotientGroup.mk y
      congr 1; exact Subtype.ext hy.symm⟩
  have hactD_id : ∀ σ q, actD σ q = q := fun σ q =>
    signD_injective (Quotient.inductionOn' q fun x => rawSign_galActGL σ x)
  -- The nontrivial continuous `1`-cocycle `d : Gal(ℂ/ℝ) → Aut_d(X)` sending `conj ↦ [mkG w2 1 1]`:
  let e1 : normalizerIn groupG groupH0 :=
    ⟨mkG w2 1 isSL2_w2 isSL2_one 1, (mem_normalizerIn_H0_iff _).mpr
      ⟨w2, 1, isSL2_w2, isSL2_one, 1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  have hsign_e1 : signD (QuotientGroup.mk e1) = -1 := by
    change rawSign e1 = -1
    have nw : ¬ IsDiag2 w2 := fun h => one_ne_zero h.1
    have d1 : IsDiag2 (1 : Mat2) := ⟨rfl, rfl⟩
    simp [rawSign, e1, mkG, proj1_rawMat, proj2_rawMat, nw, d1]
  let d : (ℂ ≃ₐ[ℝ] ℂ) → autD ℂ groupG groupB groupH groupH0 := fun σ =>
    if σ Complex.I = Complex.I then 1 else QuotientGroup.mk e1
  have hd : IsContOneCocycle actD d := by
    refine ⟨fun σ => ?_, fun σ τ => ?_⟩
    · let L : IntermediateField ℝ ℂ := IntermediateField.adjoin ℝ ({Complex.I} : Set ℂ)
      haveI : FiniteDimensional ℝ L :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral Complex.I)
      have ho : IsOpen (L.fixingSubgroup : Set (ℂ ≃ₐ[ℝ] ℂ)) := L.fixingSubgroup_isOpen
      have h1mem : (σ⁻¹ * σ) ∈ (L.fixingSubgroup : Set (ℂ ≃ₐ[ℝ] ℂ)) := by
        rw [inv_mul_cancel]; exact L.fixingSubgroup.one_mem
      have hmul : Continuous (fun τ : ℂ ≃ₐ[ℝ] ℂ => σ⁻¹ * τ) := continuous_const.mul continuous_id
      refine Filter.mem_of_superset
        (hmul.continuousAt.preimage_mem_nhds (ho.mem_nhds h1mem))
        (fun τ hτ => ?_)
      have h1 : (σ⁻¹ * τ) Complex.I = Complex.I :=
        hτ ⟨Complex.I, IntermediateField.mem_adjoin_simple_self ℝ Complex.I⟩
      have h2 : τ Complex.I = σ Complex.I := by
        have := congrArg σ h1
        simpa [AlgEquiv.mul_apply] using this
      simp [d, h2]
    · rw [hactD_id]
      apply signD_injective
      have hIne : -Complex.I ≠ Complex.I := fun h =>
        Complex.I_ne_zero (by linear_combination -h / 2)
      rcases gal_CR_eq σ with rfl | rfl <;> rcases gal_CR_eq τ with rfl | rfl <;>
        simp [d, map_mul, hsign_e1, Complex.conj_I, hIne]
  obtain ⟨c, hc, b, hb⟩ := hsurj actA actD hIndA hIndD d hd
  -- Evaluate at `1` and `Complex.conjAe`!
  have hc1 : c 1 = 1 := by
    have h := hc.2 1 1
    have hact1 : actA 1 (c 1) = c 1 := Quotient.inductionOn' (c 1) fun x => by
      change QuotientGroup.mk (nActA 1 x) = QuotientGroup.mk x
      exact congrArg QuotientGroup.mk (Subtype.ext (Units.ext (by ext i j; rfl)))
    rw [one_mul, hact1] at h
    exact mul_left_cancel (h.symm.trans (mul_one (c 1)).symm)
  have hsign_c : signD (toAutD ℂ groupG groupB groupH groupH0 (c Complex.conjAe)) = -1 := by
    have h := congrArg signD (hb Complex.conjAe)
    dsimp only at h
    rw [hactD_id, map_mul, map_mul, map_inv] at h
    have hcancel : ∀ u v : ℤˣ, u⁻¹ * v * u = v := fun u v => by
      rw [mul_comm (u⁻¹) v, inv_mul_cancel_right]
    rw [hcancel] at h
    have hIne : -Complex.I ≠ Complex.I := fun h0 =>
      Complex.I_ne_zero (by linear_combination -h0 / 2)
    simpa [d, Complex.conj_I, hIne, hsign_e1] using h.symm
  obtain ⟨y, hy⟩ := Quotient.exists_rep (c Complex.conjAe)
  have hy_eq : c Complex.conjAe = QuotientGroup.mk y := hy.symm
  obtain ⟨x₁, x₂, hx₁, hx₂, z, n₁, n₂, hyval⟩ :=
    (mem_normalizerIn_H0_iff y.1).mp ⟨y.2.1.2, y.2.2⟩
  have hy_sign : rawSign ⟨y.1, ⟨y.2.1.2, y.2.2⟩⟩ = -1 := by
    rw [hy_eq] at hsign_c; exact hsign_c
  have hconj2 : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) :=
    AlgEquiv.ext Complex.conj_conj
  have hcoc := hc.2 Complex.conjAe Complex.conjAe
  rw [hconj2, hc1, hy_eq] at hcoc
  have hmemH : y.1 * galActGL Complex.conjAe y.1 ∈ groupH := by
    have h1 : QuotientGroup.mk (s := stabSubgroup groupG groupH groupH0)
        (y * nActA Complex.conjAe y) = 1 := hcoc.symm
    exact (QuotientGroup.eq_one_iff (y * nActA Complex.conjAe y)).mp h1
  obtain ⟨hc₂, hc₁, hgal⟩ := galActGL_conj_mkG hx₁ hx₂ z
  rw [hyval, hgal, mkG_mul] at hmemH
  -- Since `rawSign y = -1`, `x₁` and `x₂` have opposite types, so `x₁ * conj2 x₂` is antidiagonal!
  have hanti : IsAnti2 (x₁ * conj2 x₂) := by
    simp only [rawSign, hyval, mkG, proj1_rawMat, proj2_rawMat] at hy_sign
    rcases n₁ with d₁ | a₁ <;> rcases n₂ with d₂ | a₂
    · simp [d₁, d₂] at hy_sign
    · exact ⟨by simp [conj2, m2, Matrix.mul_apply, Fin.sum_univ_two, d₁.1, a₂.1],
        by simp [conj2, m2, Matrix.mul_apply, Fin.sum_univ_two, d₁.2, a₂.2]⟩
    · exact ⟨by simp [conj2, m2, Matrix.mul_apply, Fin.sum_univ_two, a₁.1, d₂.2],
        by simp [conj2, m2, Matrix.mul_apply, Fin.sum_univ_two, a₁.2, d₂.1]⟩
    · simp [show ¬ IsDiag2 x₁ from fun h => not_diag_and_anti hx₁ h a₁,
        show ¬ IsDiag2 x₂ from fun h => not_diag_and_anti hx₂ h a₂] at hy_sign
  rcases hmemH with ⟨u₁, u₂, hu₁, hu₂, w, hw, heq⟩
  rcases mkG_inj heq.symm with ⟨rfl, -, rfl⟩
  rcases hw with ⟨_, d₁, _⟩ | ⟨hw_neg, _, _⟩
  · exact not_diag_and_anti (isSL2_mul hx₁ hc₂) d₁ hanti
  · -- Contradiction: `Complex.normSq z = z * star z = -1`, yet `0 ≤ Complex.normSq z`!
    have hval : (z : ℂ) * star (z : ℂ) = -1 := by
      simpa using congrArg (fun u : ℂˣ => (u : ℂ)) hw_neg
    rw [Complex.star_def, Complex.mul_conj] at hval
    have hre : Complex.normSq (z : ℂ) = -1 := by simpa using congrArg Complex.re hval
    linarith [Complex.normSq_nonneg (z : ℂ)]

end Arxiv240109156Disproof

/-- Disproof of Spencer Leslie (2024), Conjecture 3.17 (`arXiv:2401.09156v2`, Section 3.4.2). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_09156.main) := fun h =>
  Arxiv240109156Disproof.not_doublingH1Surjective
    (h ℝ ℂ 6 Arxiv240109156Disproof.groupG Arxiv240109156Disproof.groupB
      Arxiv240109156Disproof.groupH Arxiv240109156Disproof.groupH0
      Arxiv240109156Disproof.isReductive_G
      Arxiv240109156Disproof.isBorel_B
      Arxiv240109156Disproof.isDefinedOver_B
      Arxiv240109156Disproof.h_le_G
      Arxiv240109156Disproof.isDefinedOver_H
      Arxiv240109156Disproof.isIdentityComponent_H0
      Arxiv240109156Disproof.isSpherical_H
      Arxiv240109156Disproof.isQuasiAffine_H)

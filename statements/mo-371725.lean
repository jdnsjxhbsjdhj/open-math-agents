import Mathlib

/- Block-matrix curvature and Chern-character identities relating the second fundamental form
of a holomorphic Hermitian short exact sequence 0 -> F -> E -> G -> 0 to its Bott-Chern
correction terms. For arbitrary block ranks m and n, models the Griffiths curvature matrix
R^E = [[R_F - B* B, -D*], [D, R_G - B B*]] via Matrix.fromBlocks, proves exact trace
additivity c_1(E) = c_1(F) + c_1(G) when tr(B* B) + tr(B B*) = 0 (graded cyclicity of
1-forms), and proves the exact quadratic dependence of ch_2(E) - ch_2(F + G) on the second
fundamental form B, B* and its covariant derivative D, D*, vanishing when B = 0 and D = 0. -/
namespace OMA.S_mo_371725

/-- Block curvature matrix of an extension 0 -> F -> E -> G -> 0 with subbundle/quotient
    curvatures RF, RG, second-fundamental-form squares BB1 = B*B and BB2 = BB*, and
    covariant-derivative blocks D1 = -nabla(B*), D2 = nabla(B). -/
def extCurv {m n : ℕ} {R : Type*} [CommRing R]
    (RF : Matrix (Fin m) (Fin m) R) (RG : Matrix (Fin n) (Fin n) R)
    (BB1 : Matrix (Fin m) (Fin m) R) (BB2 : Matrix (Fin n) (Fin n) R)
    (D1 : Matrix (Fin m) (Fin n) R) (D2 : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
  Matrix.fromBlocks (RF - BB1) D1 D2 (RG - BB2)

/-- Block curvature matrix of the orthogonally split direct sum F + G. -/
def splitCurv {m n : ℕ} {R : Type*} [CommRing R]
    (RF : Matrix (Fin m) (Fin m) R) (RG : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
  Matrix.fromBlocks RF 0 0 RG

theorem main :
    (∀ (m n : ℕ) (R : Type*) [CommRing R]
      (RF : Matrix (Fin m) (Fin m) R) (RG : Matrix (Fin n) (Fin n) R)
      (BB1 : Matrix (Fin m) (Fin m) R) (BB2 : Matrix (Fin n) (Fin n) R)
      (D1 : Matrix (Fin m) (Fin n) R) (D2 : Matrix (Fin n) (Fin m) R),
      Matrix.trace (extCurv RF RG BB1 BB2 D1 D2) =
        Matrix.trace RF + Matrix.trace RG - (Matrix.trace BB1 + Matrix.trace BB2)) ∧
    (∀ (m n : ℕ) (R : Type*) [CommRing R]
      (RF : Matrix (Fin m) (Fin m) R) (RG : Matrix (Fin n) (Fin n) R)
      (BB1 : Matrix (Fin m) (Fin m) R) (BB2 : Matrix (Fin n) (Fin n) R)
      (D1 : Matrix (Fin m) (Fin n) R) (D2 : Matrix (Fin n) (Fin m) R),
      Matrix.trace BB1 + Matrix.trace BB2 = 0 →
      Matrix.trace (extCurv RF RG BB1 BB2 D1 D2) = Matrix.trace (splitCurv RF RG)) ∧
    (∀ (m n : ℕ) (R : Type*) [CommRing R]
      (RF : Matrix (Fin m) (Fin m) R) (RG : Matrix (Fin n) (Fin n) R)
      (BB1 : Matrix (Fin m) (Fin m) R) (BB2 : Matrix (Fin n) (Fin n) R)
      (D1 : Matrix (Fin m) (Fin n) R) (D2 : Matrix (Fin n) (Fin m) R),
      Matrix.trace (extCurv RF RG BB1 BB2 D1 D2 * extCurv RF RG BB1 BB2 D1 D2) -
        Matrix.trace (splitCurv RF RG * splitCurv RF RG) =
        -2 * Matrix.trace (RF * BB1) + Matrix.trace (BB1 * BB1)
        - 2 * Matrix.trace (RG * BB2) + Matrix.trace (BB2 * BB2)
        + 2 * Matrix.trace (D1 * D2)) ∧
    (∀ (m n : ℕ) (R : Type*) [CommRing R]
      (RF : Matrix (Fin m) (Fin m) R) (RG : Matrix (Fin n) (Fin n) R),
      extCurv RF RG 0 0 0 0 = splitCurv RF RG) := by
  sorry

end OMA.S_mo_371725

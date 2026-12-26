import Mathlib

/-!
# Holonomy of Hypercomplex Manifolds: SL(n, ℍ) Characterization and the Obata Connection

Source: https://mathoverflow.net/questions/297497

We formalize three foundational theorems underlying the holonomy of hypercomplex manifolds
and the Barberis–Dotti–Verbitsky theory of `SL(n, ℍ)`-holonomy:
1. **Complexification and `SL(n, ℍ)` Characterization**: The natural embedding
   `quatToComplex n : Matrix (Fin n) (Fin n) (Quaternion ℝ) → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ`
   is an injective `ℝ`-algebra homomorphism whose image is precisely the commutant
   `{M | M * JMat n = JMat n * M.map (starRingEnd ℂ)}` of the quaternionic structure `JMat n`;
   every matrix in the image has real determinant (`(M.det).im = 0`), for `n = 1` the determinant
   equals the quaternion norm squared `a² + b² + c² + d² ≥ 0`, and `SL(n, ℍ)` is closed under
   multiplication and identity with trivial determinant action on the canonical line.
2. **Obata's Existence and Uniqueness Theorem on Hypercomplex Lie Algebras**: For any real Lie
   algebra `L` with an integrable hypercomplex structure `(I, J, K)` (`I² = J² = K² = -id`,
   `I ∘ J = K`, vanishing Nijenhuis tensors `N_I = N_J = N_K = 0`), there exists a unique
   `ℝ`-bilinear connection `∇ : L →ₗ[ℝ] L →ₗ[ℝ] L` that is torsion-free (`∇ X Y - ∇ Y X = ⁅X, Y⁆`)
   and preserves `I, J, K`, given explicitly by Obata's formula.
3. **Flatness and Trivial Obata Holonomy on 2-Step Nilpotent Hypercomplex Lie Algebras**:
   Whenever the `(I, J, K)`-span of `[L, L]` is central, Obata's connection satisfies
   `∇_X (∇_Y Z) = 0`, `∇_⁅X, Y⁆ Z = 0`, and identically vanishing Obata curvature `R(X, Y) Z = 0`.
-/

namespace OMA.S_mo_297497

noncomputable section

/-- The standard `2 × 2` complex matrix representation of a real quaternion `q = z + w j`. -/
def qToC2 (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, -⟨q.imJ, q.imK⟩; ⟨q.imJ, -q.imK⟩, ⟨q.re, -q.imI⟩]

/-- The blockwise complexification `M_n(ℍ) → M_{2n}(ℂ)`. -/
def quatToComplex (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun p q => qToC2 (A p.1 q.1) p.2 q.2

/-- The standard block-diagonal complex structure `J_n ∈ M_{2n}(ℂ)` with `J_n² = -1`. -/
def JMat (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      if p.2 = 0 ∧ q.2 = 1 then -1
      else if p.2 = 1 ∧ q.2 = 0 then 1
      else 0
    else 0

/-- The subgroup predicate defining `SL(n, ℍ) ⊂ M_n(ℍ)`: complex determinant equal to `1`. -/
def isSLH (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : Prop :=
  (quatToComplex n A).det = 1

/-- The Nijenhuis tensor of a linear endomorphism `I` on a real Lie algebra `L`. -/
def nijenhuis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : L →ₗ[ℝ] L) (X Y : L) : L :=
  ⁅I X, I Y⁆ - ⁅X, Y⁆ - I (⁅I X, Y⁆ + ⁅X, I Y⁆)

/-- An integrable hypercomplex structure `(I, J, K)` on a real Lie algebra `L`. -/
structure HypercomplexLie (L : Type*) [LieRing L] [LieAlgebra ℝ L] where
  I : L →ₗ[ℝ] L
  J : L →ₗ[ℝ] L
  K : L →ₗ[ℝ] L
  I_sq : I.comp I = -LinearMap.id
  J_sq : J.comp J = -LinearMap.id
  IJ_eq_K : I.comp J = K
  JI_eq_neg_K : J.comp I = -K
  N_I : ∀ X Y : L, nijenhuis I X Y = 0
  N_J : ∀ X Y : L, nijenhuis J X Y = 0
  N_K : ∀ X Y : L, nijenhuis K X Y = 0

/-- A bilinear connection `∇ : L →ₗ[ℝ] L →ₗ[ℝ] L` is an Obata connection for `H` if it is
torsion-free and preserves `I`, `J`, `K`. -/
def IsObataConn {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (H : HypercomplexLie L) (nabla : L →ₗ[ℝ] L →ₗ[ℝ] L) : Prop :=
  (∀ X Y : L, nabla X Y - nabla Y X = ⁅X, Y⁆) ∧
  (∀ X Y : L, nabla X (H.I Y) = H.I (nabla X Y)) ∧
  (∀ X Y : L, nabla X (H.J Y) = H.J (nabla X Y)) ∧
  (∀ X Y : L, nabla X (H.K Y) = H.K (nabla X Y))

/-- Explicit Obata connection formula on an integrable hypercomplex Lie algebra. -/
def obataConn {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (H : HypercomplexLie L) (X Y : L) : L :=
  (1 / 2 : ℝ) • (⁅X, Y⁆ + H.I ⁅H.I X, Y⁆ - H.J ⁅X, H.J Y⁆ + H.K ⁅H.I X, H.J Y⁆)

/-- Curvature tensor `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_⁅X, Y⁆ Z` of a left-invariant
connection on a Lie algebra. -/
def connCurvature {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (nabla : L →ₗ[ℝ] L →ₗ[ℝ] L) (X Y Z : L) : L :=
  nabla X (nabla Y Z) - nabla Y (nabla X Z) - nabla ⁅X, Y⁆ Z

/-- Main theorem on `SL(n, ℍ)`-holonomy and the Obata connection of hypercomplex manifolds:
1. Complexification `quatToComplex n : M_n(ℍ) → M_{2n}(ℂ)` is injective, preserves `1`, `+`, `*`,
   and `ℝ`-scalar multiplication, has exact image `{M | M * JMat n = JMat n * M.map conj}`,
   every matrix in this image has real determinant, for `n = 1` the determinant equals
   `q.re² + q.imI² + q.imJ² + q.imK²`, and `SL(n, ℍ)` contains `1` and is closed under `*`.
2. Every integrable hypercomplex Lie algebra `(L, H)` admits a unique Obata connection `∇`,
   given explicitly by `obataConn H`.
3. On any 2-step nilpotent hypercomplex Lie algebra where the `(I, J, K)`-span of `[L, L]` is
   central, the Obata connection satisfies `∇_X (∇_Y Z) = 0` and has zero curvature
   `connCurvature ∇ X Y Z = 0`. -/
theorem main :
    -- (1) Complexification M_n(ℍ) ↪ M_{2n}(ℂ) and SL(n, ℍ) structure
    (∀ n : ℕ,
      Function.Injective (quatToComplex n) ∧
      quatToComplex n 1 = 1 ∧
      (∀ A B, quatToComplex n (A + B) = quatToComplex n A + quatToComplex n B) ∧
      (∀ A B, quatToComplex n (A * B) = quatToComplex n A * quatToComplex n B) ∧
      (∀ M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ,
        (∃ A, quatToComplex n A = M) ↔ M * JMat n = JMat n * M.map (starRingEnd ℂ)) ∧
      (∀ M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ,
        M * JMat n = JMat n * M.map (starRingEnd ℂ) → (M.det).im = 0) ∧
      isSLH n 1 ∧
      (∀ A B, isSLH n A → isSLH n B → isSLH n (A * B))) ∧
    (∀ q : Quaternion ℝ,
      (qToC2 q).det = ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : ℝ) : ℂ)) ∧
    -- (2) Obata's existence and uniqueness theorem on hypercomplex Lie algebras
    (∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (H : HypercomplexLie L),
      ∃! nabla : L →ₗ[ℝ] L →ₗ[ℝ] L,
        IsObataConn H nabla ∧ ∀ X Y, nabla X Y = obataConn H X Y) ∧
    -- (3) Flatness of the Obata connection on 2-step nilpotent hypercomplex Lie algebras
    (∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (H : HypercomplexLie L)
       (nabla : L →ₗ[ℝ] L →ₗ[ℝ] L),
      IsObataConn H nabla →
      (∀ X Y Z : L, ⁅X, ⁅Y, Z⁆⁆ = 0 ∧ ⁅X, H.I ⁅Y, Z⁆⁆ = 0 ∧
        ⁅X, H.J ⁅Y, Z⁆⁆ = 0 ∧ ⁅X, H.K ⁅Y, Z⁆⁆ = 0) →
      ∀ X Y Z : L, nabla X (nabla Y Z) = 0 ∧ connCurvature nabla X Y Z = 0) := by
  sorry

end

end OMA.S_mo_297497

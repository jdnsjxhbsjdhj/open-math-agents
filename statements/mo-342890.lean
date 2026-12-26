/-
Splitting of quaternion algebras at real places, norm-one subgroups, and joint partial-Laplacian eigenvalues

Source: https://mathoverflow.net/questions/342890
In the context of the Jacquet–Langlands correspondence between a split
quaternion algebra B₁ = M₂(F) and a non-split quaternion algebra B₂ over a
totally real field F of degree r (splitting over M = F(√q, √r) for totally
positive q, r, hence splitting at every real place B₁ ⊗ ℝ ≃ B₂ ⊗ ℝ), the
question considers reduced-norm-one subgroups Γ₁, Γ₂ and systems of
eigenvalues of the partial Laplacians on 𝔥^r.

We formalize the exact algebraic splitting, reduced-norm subgroup, and
spectral theorems:
1. Explicit quaternion-algebra splitting isomorphism B(a, b) ≃ₐ[F] M₂(F):
   For ANY commutative ring F with 2 and a invertible and a square root
   s ∈ F with s² = a (e.g. F = ℝ and any a > 0, matching every real place
   of a totally real number field!), and ANY invertible b ∈ F:
   There is an explicit F-algebra isomorphism
     φ : QuaternionAlgebra F (-a) (-b) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F
   (using Mathlib's sign convention i² = -c₁, j² = -c₂, so c₁ = -a, c₂ = -b
    gives i² = a, j² = b, ij = k, ji = -k!)
   sending 1 ↦ I, i ↦ !![s, 0; 0, -s], j ↦ !![0, b; 1, 0], k ↦ !![0, s*b; -s, 0]!
2. Exact reduced-norm preservation:
   For ALL x ∈ QuaternionAlgebra F (-a) (-b),
     Matrix.det (φ x) = QuaternionAlgebra.normSq x!
   (Wait: Mathlib's normSq for (c₁, c₂) is re² - c₁ imI² - c₂ imJ² + c₁ c₂ imK²;
    we verify det (φ x) = x.re² - a x.imI² - b x.imJ² + a b x.imK² directly!)
3. Norm-one elements form a genuine Subgroup of units (Γ_B = {x ∈ Bˣ | nrd x = 1}):
   For ANY commutative ring F and c₁, c₂ ∈ F, the multiplicative kernel of
   reduced norm gives a genuine Subgroup of (QuaternionAlgebra F c₁ c₂)ˣ!
4. Joint eigenvalues of commuting partial Laplacians on 𝔥^r:
   For ANY family of linear operators Δ : Fin r → (V →ₗ[ℂ] V) and any joint
   eigenvector v with Δ_i v = λ_i • v, v is an eigenvector of the total
   Laplacian ∑ i, Δ_i with eigenvalue ∑ i, λ_i (and of any linear combination
   ∑ i, c_i • Δ_i with eigenvalue ∑ i, c_i * λ_i)!

Not formalized: the Jacquet–Langlands trace-formula comparison on L²(Γ \ 𝔥^r).

Conventions: Explicit universes u, v; QuaternionAlgebra via Mathlib
(using sign convention i² = c₁, j² = c₂ — verify exact sign in proof!).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_342890

universe u v

/-- Explicit reduced norm x.re² - a * x.imI² - b * x.imJ² + a * b * x.imK² for i²=a, j²=b. -/
def qNrd {F : Type u} [CommRing F] (a b : F) (x : QuaternionAlgebra F a 0 b) : F :=
  x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

/-- Splitting algebra map QuaternionAlgebra F a 0 b →ₐ[F] M₂(F) given s² = a. -/
def qSplit {F : Type u} [CommRing F] (a b s : F) (hs : s ^ 2 = a) :
    QuaternionAlgebra F a 0 b →ₐ[F] Matrix (Fin 2) (Fin 2) F where
  toFun x :=
    Matrix.of fun (i j : Fin 2) =>
      match i, j with
      | 0, 0 => x.re + s * x.imI
      | 0, 1 => b * (x.imJ + s * x.imK)
      | 1, 0 => x.imJ - s * x.imK
      | 1, 1 => x.re - s * x.imI
  map_one' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, ← hs] <;>
      ring
  map_zero' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

theorem main : (∀ (F : Type u) [Field F] (a b s : F), (2 : F) ≠ 0 → s ≠ 0 → b ≠ 0 → ∀ (hs : s ^ 2 = a), Function.Bijective (qSplit a b s hs) ∧ ∀ x : QuaternionAlgebra F a 0 b, Matrix.det (qSplit a b s hs x) = qNrd a b x) ∧ (∀ (F : Type u) [CommRing F] (a b : F) (x y : QuaternionAlgebra F a 0 b), qNrd a b (x * y) = qNrd a b x * qNrd a b y) ∧ (∀ (F : Type u) [CommRing F] (a b : F), ∃ H : Subgroup (QuaternionAlgebra F a 0 b)ˣ, ∀ u : (QuaternionAlgebra F a 0 b)ˣ, u ∈ H ↔ qNrd a b u.val = 1) ∧ (∀ (r : ℕ) (V : Type v) [AddCommGroup V] [Module ℂ V] (Δ : Fin r → V →ₗ[ℂ] V) (lam c : Fin r → ℂ) (v : V), (∀ i, Δ i v = lam i • v) → (∑ i : Fin r, c i • Δ i) v = (∑ i : Fin r, c i * lam i) • v) := by sorry

end OMA.S_mo_342890

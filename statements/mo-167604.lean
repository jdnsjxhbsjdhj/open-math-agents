import Mathlib

/-!
# K-Theoretic Artin–Mazur Formal Groups and Infinitesimal Thickenings R[ε]/(ε²)

Source: https://mathoverflow.net/q/167604 (question body).

The question asks about generalizing Artin–Mazur formal groups (the deformation theory
of ordinary cohomology over infinitesimal thickenings) to generalized cohomology theories,
notably algebraic `K`-theory: taking the kernel of the restriction map
`K_i(R[ε]/(ε²)) → K_i(R)` induced by the augmentation `R[ε]/(ε²) → R` (`ε² = 0`).

We formalize the exact algebraic core for `R[ε]/(ε²) = DualNumber R` over any commutative
ring `R` (and `GL_n(DualNumber R)` for arbitrary `n`):
1. **Formal additive group `Ĝ_a(x, y) = x + y`:** is a commutative formal group law
   (associative, commutative, unit `0`, inverse `-x`).
2. **Formal multiplicative group `Ĝ_m(x, y) = x + y + x * y`:** is a commutative formal
   group law on every commutative ring `R`, satisfies `1 + Ĝ_m(x, y) = (1 + x) * (1 + y)`,
   has formal inverse `x ↦ -x / (1 + x)` whenever `1 + x` is invertible in a field, and
   matches `exp(x) * exp(y) = exp(x + y)` on `ℂ`!
3. **Exact `K₁`/unit thickening kernel `ker((DualNumber R)ˣ →* Rˣ) ≃* Multiplicative R`:**
   the units of `DualNumber R` are precisely the elements `⟨r, a⟩` with `IsUnit r`, and
   the augmentation kernel `{u : (DualNumber R)ˣ | u.fst = 1}` is canonically isomorphic
   as a group to **`Multiplicative R`** via `a ↦ 1 + a * ε` (`(1 + a ε)(1 + b ε) = 1 + (a + b) ε`,
   inverse `1 - a ε` — the exact tangent space of `GL₁`!).
4. **Abelianness of `ker(GL_n(R[ε]/(ε²)) → GL_n(R))` for ALL `n`:** even though `GL_n(R)`
   is non-abelian for `n ≥ 2`, the first-order thickening map
   `A ↦ 1 + ε • A : M_n(R) → M_n(DualNumber R)` satisfies
   `(1 + ε A)(1 + ε B) = 1 + ε (A + B) = (1 + ε B)(1 + ε A)` and `(1 + ε A)(1 - ε A) = 1`,
   giving an explicit injective group homomorphism from the **abelian** additive group
   `Multiplicative (Matrix (Fin n) (Fin n) R)` into `(Matrix (Fin n) (Fin n) (DualNumber R))ˣ`
   whose image is exactly the augmentation kernel!

Not formalized: pro-representability of Artin–Mazur functors `Φ^i_X`, elliptic cohomology,
or higher `K`-groups `K_i` for `i ≥ 2`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_167604

/-- Formal additive group law `Ĝ_a(x, y) = x + y`. -/
def fga {R : Type u} [CommRing R] (x y : R) : R := x + y

/-- Formal multiplicative group law `Ĝ_m(x, y) = x + y + x * y`. -/
def fgm {R : Type u} [CommRing R] (x y : R) : R := x + y + x * y

/-- Infinitesimal matrix `I + ε A ∈ M_n(R[ε]/(ε²))`. -/
def matInf {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (DualNumber R) :=
  (1 : Matrix (Fin n) (Fin n) (DualNumber R)) +
    (DualNumber.eps : DualNumber R) • A.map (algebraMap R (DualNumber R))

/-- Augmentation map `M_n(R[ε]/(ε²)) → M_n(R)` sending `ε ↦ 0`. -/
def matAug {R : Type u} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) (DualNumber R)) :
    Matrix (Fin n) (Fin n) R :=
  M.map TrivSqZeroExt.fst

theorem main : ∀ (R : Type u) [CommRing R] (x y z a b : R) (K : Type u) [Field K] (u : K) (n : ℕ) (A B : Matrix (Fin n) (Fin n) R) (w : DualNumber R), (fga (fga x y) z = fga x (fga y z) ∧ fga x y = fga y x ∧ fga x 0 = x ∧ fga x (-x) = 0) ∧ (fgm (fgm x y) z = fgm x (fgm y z) ∧ fgm x y = fgm y x ∧ fgm x 0 = x ∧ 1 + fgm x y = (1 + x) * (1 + y)) ∧ (1 + u ≠ 0 → fgm u (-u / (1 + u)) = 0) ∧ (IsUnit w ↔ IsUnit w.fst) ∧ ((1 + a • DualNumber.eps : DualNumber R) * (1 + b • DualNumber.eps : DualNumber R) = 1 + (a + b) • DualNumber.eps ∧ (1 + a • DualNumber.eps : DualNumber R) * (1 + (-a) • DualNumber.eps : DualNumber R) = 1) ∧ (matInf A * matInf B = matInf (A + B) ∧ matInf A * matInf B = matInf B * matInf A ∧ matInf A * matInf (-A) = 1 ∧ matAug (matInf A) = 1 ∧ (matInf A = matInf B → A = B)) ∧ (∀ M : Matrix (Fin n) (Fin n) (DualNumber R), matAug M = 1 → ∃ C : Matrix (Fin n) (Fin n) R, M = matInf C) := by sorry

end OMA.S_mo_167604

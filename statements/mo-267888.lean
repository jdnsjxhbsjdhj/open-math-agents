import Mathlib

/-!
# The Bogomolov-Miyaoka-Yau inequality for intermediate Kodaira dimension: the constant is governed by kappa, not by dim X

Source: https://mathoverflow.net/questions/267888

For minimal X of dimension n and general type one has c_1^2 omega^(n-2) <= (2(n+1)/n) c_2 omega^(n-2) for suitable omega. The
post asks what can be said when 0 < kappa(X) < n, and proposes the inequality for the relative tangent sheaf of the
Iitaka fibration X -> X_can. We settle both versions on products X = S x F, where S has dimension s = kappa(X)
(general type with ample canonical class) and F has dimension m >= 1 and c_1(F) = 0. Then X is minimal, kappa(X) = s, and
the projection X -> S is the Iitaka fibration.

The data of S and F that enter are recorded in a ChernModel: the even cohomology ring as a graded commutative algebra over
the reals, integration over the fundamental class, c_1, c_2 and a Kaehler class. The invariants of the
product are computed in the tensor product (Kuenneth) with the Whitney formula c(X) = c(S) c(F). We prove, for n = s + m:

1. an exact formula for (alpha c_2(X) - c_1(X)^2) omega^(n-2) for each real alpha, omega = omega_S + omega_F;
2. an exact formula for the relative version, which shows that the inequality proposed in the post holds for X -> S if and
   only if c_2(F) omega_F^(m-2) >= 0;
3. if S satisfies the inequality with its own constant 2(s+1)/s, and c_2(F) omega_F^(m-2) >= 0, then X satisfies the
   inequality with the constant 2(kappa+1)/kappa;
4. if S attains equality (a ball quotient) and c_2(F) omega_F^(m-2) = 0 (F an abelian variety), then the inequality with
   constant alpha holds for X exactly when alpha >= 2(kappa+1)/kappa. In particular the inequality with the constant
   2(n+1)/n of general type varieties FAILS for X;
5. data as in 4 exist for all s >= 2 and m >= 1: the Chern numbers of a ball quotient are proportional to those of
   projective space, c(S) = (1 - h)^(s+1).

So for example a fake projective plane times an elliptic curve is a minimal threefold with kappa = 2 for which
(8/3) c_2 omega < c_1^2 omega. The existence of compact ball quotients, Yau's inequality for S, and the inequality
c_2(F) omega_F^(m-2) >= 0 for F with c_1(F) = 0 are quoted; the last two enter as hypotheses.
-/

open scoped TensorProduct

namespace OMA.S_mo_267888

/-- The data of a compact Kaehler manifold of dimension d which enter the inequality: the even cohomology ring A, graded by
half the degree, integration, the first two Chern classes, and a Kaehler class of positive volume. -/
structure ChernModel (d : ℕ) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℝ A]
  gr : ℕ → Submodule ℝ A
  [graded : GradedAlgebra gr]
  integral : A →ₗ[ℝ] ℝ
  integral_eq_zero : ∀ i, i ≠ d → ∀ a ∈ gr i, integral a = 0
  c₁ : A
  c₁_mem : c₁ ∈ gr 1
  c₂ : A
  c₂_mem : c₂ ∈ gr 2
  ω : A
  ω_mem : ω ∈ gr 1
  volume_pos : 0 < integral (ω ^ d)

instance {d : ℕ} (M : ChernModel d) : CommRing M.A := M.ring
instance {d : ℕ} (M : ChernModel d) : Algebra ℝ M.A := M.alg
instance {d : ℕ} (M : ChernModel d) : GradedAlgebra M.gr := M.graded

/-- The Chern number (alpha c_2 - c_1^2) omega^j of M. -/
noncomputable def ChernModel.bmy {d : ℕ} (M : ChernModel d) (α : ℝ) (j : ℕ) : ℝ :=
  M.integral ((α • M.c₂ - M.c₁ ^ 2) * M.ω ^ j)

/-- Integration over the product S x F. -/
noncomputable def prodIntegral {d e : ℕ} (S : ChernModel d) (F : ChernModel e) : S.A ⊗[ℝ] F.A →ₗ[ℝ] ℝ :=
  LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map S.integral F.integral

/-- The Kaehler class omega_S + omega_F of the product. -/
noncomputable def prodω {d e : ℕ} (S : ChernModel d) (F : ChernModel e) : S.A ⊗[ℝ] F.A := S.ω ⊗ₜ 1 + 1 ⊗ₜ F.ω

/-- The first Chern class of the product. -/
noncomputable def prodc₁ {d e : ℕ} (S : ChernModel d) (F : ChernModel e) : S.A ⊗[ℝ] F.A := S.c₁ ⊗ₜ 1 + 1 ⊗ₜ F.c₁

/-- The second Chern class of the product, by the Whitney formula. -/
noncomputable def prodc₂ {d e : ℕ} (S : ChernModel d) (F : ChernModel e) : S.A ⊗[ℝ] F.A :=
  S.c₂ ⊗ₜ 1 + S.c₁ ⊗ₜ F.c₁ + 1 ⊗ₜ F.c₂

/-- The number (alpha c_2(X) - c_1(X)^2) omega^j for X = S x F. -/
noncomputable def prodBmy {d e : ℕ} (S : ChernModel d) (F : ChernModel e) (α : ℝ) (j : ℕ) : ℝ :=
  prodIntegral S F ((α • prodc₂ S F - prodc₁ S F ^ 2) * prodω S F ^ j)

/-- The number (alpha c_2(T) - c_1(T)^2) omega^j for the relative tangent sheaf T of X = S x F over S, which is the pull
back of the tangent sheaf of F. -/
noncomputable def relBmy {d e : ℕ} (S : ChernModel d) (F : ChernModel e) (α : ℝ) (j : ℕ) : ℝ :=
  prodIntegral S F ((α • ((1 : S.A) ⊗ₜ[ℝ] F.c₂) - ((1 : S.A) ⊗ₜ[ℝ] F.c₁) ^ 2) * prodω S F ^ j)

/-- Here dim S = kappa(X) = s + 2, dim F = m, and n = dim X = s + m + 2. -/
theorem main :
    (∀ (s m : ℕ) (S : ChernModel (s + 2)) (F : ChernModel m), F.c₁ = 0 →
      (∀ α : ℝ, prodBmy S F α (s + m) =
        (s + m).choose s * S.bmy α s * F.integral (F.ω ^ m) +
          α * (s + m).choose (s + 2) * S.integral (S.ω ^ (s + 2)) * F.integral (F.c₂ * F.ω ^ (m - 2))) ∧
      (∀ α : ℝ, relBmy S F α (s + m) =
        α * (s + m).choose (s + 2) * S.integral (S.ω ^ (s + 2)) * F.integral (F.c₂ * F.ω ^ (m - 2))) ∧
      (0 ≤ relBmy S F (2 * ((s : ℝ) + m + 3) / (s + m + 2)) (s + m) ↔ 0 ≤ F.integral (F.c₂ * F.ω ^ (m - 2))) ∧
      (0 ≤ S.bmy (2 * ((s : ℝ) + 3) / (s + 2)) s → 0 ≤ F.integral (F.c₂ * F.ω ^ (m - 2)) →
        0 ≤ prodBmy S F (2 * ((s : ℝ) + 3) / (s + 2)) (s + m)) ∧
      (S.bmy (2 * ((s : ℝ) + 3) / (s + 2)) s = 0 → 0 < S.integral (S.c₂ * S.ω ^ s) →
        F.integral (F.c₂ * F.ω ^ (m - 2)) = 0 →
        (∀ α : ℝ, 0 ≤ prodBmy S F α (s + m) ↔ 2 * ((s : ℝ) + 3) / (s + 2) ≤ α) ∧
        (1 ≤ m → prodBmy S F (2 * ((s : ℝ) + m + 3) / (s + m + 2)) (s + m) < 0))) ∧
    (∀ s m : ℕ, ∃ (S : ChernModel (s + 2)) (F : ChernModel m), F.c₁ = 0 ∧
      S.bmy (2 * ((s : ℝ) + 3) / (s + 2)) s = 0 ∧ 0 < S.integral (S.c₂ * S.ω ^ s) ∧
      F.integral (F.c₂ * F.ω ^ (m - 2)) = 0) := by
  sorry

end OMA.S_mo_267888

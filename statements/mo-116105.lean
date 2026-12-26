import Mathlib

/-!
# Weil-Deligne monodromy representation Sp(r), L-factor quotient, and quadratic base change

Source: https://mathoverflow.net/questions/116105
Credit: @Kay0k1

For a p-adic field F with residue cardinality q, an unramified character rho of GL_1(F) with
Frobenius eigenvalue alpha, and a Zelevinsky segment Delta = [rho, rho * nu, ..., rho * nu^{r-1}]
of length r >= 1, the induced representation Ind_P^{GL_r}(sigma) (with sigma = rho ⊗ ... ⊗ rho*nu^{r-1})
has:
- full Weil-Deligne parameter space V = K^r with Frobenius F(e_j) = (alpha * q^{-j}) e_j,
- nilpotent monodromy operator N(e_j) = e_{j-1} for j >= 1 and N(e_0) = 0 (representing the
  generalized Steinberg representation St_r(rho), the Langlands quotient Q(Delta)),
- while the trivial-monodromy parameter (N = 0) shares the full Frobenius eigenvalues of sigma.

We prove:
1. Weil-Deligne relations on V = Fin r -> K (for r >= 1, nonzero q in K):
   - N o F = q^{-1} • (F o N),
   - N^r = 0 (nilpotent of index r).
2. Exact kernel of monodromy: for every r >= 1, ker(N) consists exactly of the vectors supported
   at index 0 (1-dimensional, spanned by e_0), on which F acts by scalar multiplication by alpha.
3. Exact L-factor identity (inverse Euler polynomials):
     det(I_r - T • F) = prod_{j=0}^{r-1} (1 - T * alpha * q^{-j})
                      = (1 - T * alpha) * prod_{j=1}^{r-1} (1 - T * alpha * q^{-j}),
   so the ratio L(s, sigma) / L(s, Q(Delta)) equals prod_{j=1}^{r-1} (1 - T * alpha * q^{-j})^{-1},
   and equals 1 precisely when r = 1.
4. Quadratic base change (inert prime, f = 2): replacing Frobenius F by F^2 preserves the
   modified Weil-Deligne relation N o F^2 = q^{-2} • (F^2 o N), leaves ker(N) unchanged, and
   replaces each Euler factor (1 - T * alpha * q^{-j}) by (1 - T * alpha^2 * q^{-2j}).

Scope: exact Weil-Deligne Sp(r) monodromy algebra, kernel dimension, Euler-factor polynomial
factorization, and inert quadratic base-change formula over any field K. Does not construct
smooth representations of p-adic GL_n(F) or unitary groups U(n) globally.
-/

namespace OMA.S_mo_116105

open Matrix

def frobDiag {K : Type} [Field K] (r : ℕ) (α q : K) : Matrix (Fin r) (Fin r) K :=
  diagonal (fun j : Fin r => α * (q⁻¹) ^ (j : ℕ))

def monodromyMat {K : Type} [Field K] (r : ℕ) : Matrix (Fin r) (Fin r) K :=
  of fun i j : Fin r => if i.val + 1 = j.val then 1 else 0

theorem main :
    -- (1) Weil-Deligne relation N * F = q⁻¹ • (F * N) and nilpotency N^r = 0
    (∀ (K : Type) [Field K] (r : ℕ) (α q : K),
      q ≠ 0 →
      monodromyMat (K := K) r * frobDiag r α q =
        q⁻¹ • (frobDiag r α q * monodromyMat (K := K) r) ∧
      (monodromyMat (K := K) r) ^ r = 0) ∧
    -- (2) Exact monodromy kernel: v ∈ ker(N) iff v j = 0 for all j >= 1, and F acts by α on ker(N)
    (∀ (K : Type) [Field K] (r : ℕ) (α q : K) (v : Fin r → K),
      (monodromyMat (K := K) r *ᵥ v = 0 ↔ ∀ j : Fin r, 1 ≤ j.val → v j = 0) ∧
      (∀ (hr : 0 < r), monodromyMat (K := K) r *ᵥ v = 0 →
        frobDiag r α q *ᵥ v = α • v)) ∧
    -- (3) Exact inverse L-factor factorization for Sp(r) ⊗ rho
    (∀ (K : Type) [Field K] (r : ℕ) (α q T : K),
      1 ≤ r →
      (1 - T • frobDiag r α q).det = ∏ j : Fin r, (1 - T * α * (q⁻¹) ^ (j : ℕ)) ∧
      (1 - T • frobDiag r α q).det =
        (1 - T * α) * ∏ j ∈ Finset.Ico 1 r, (1 - T * α * (q⁻¹) ^ j)) ∧
    -- (4) Inert quadratic base change (F ↦ F^2): Weil-Deligne relation and squared Euler factors
    (∀ (K : Type) [Field K] (r : ℕ) (α q T : K),
      q ≠ 0 →
      monodromyMat (K := K) r * (frobDiag r α q) ^ 2 =
        (q⁻¹) ^ 2 • ((frobDiag r α q) ^ 2 * monodromyMat (K := K) r) ∧
      (1 - T • (frobDiag r α q) ^ 2).det =
        ∏ j : Fin r, (1 - T * α ^ 2 * (q⁻¹) ^ (2 * (j : ℕ)))) := by
  sorry

end OMA.S_mo_116105

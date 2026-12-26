import Mathlib

/-!
# Operator b-positivity conjecture for stable Jack characters

Source: https://arxiv.org/abs/2611.26439 (v2, 28 November 2026)
(Jean-Yves Thibon, An operator b-positivity conjecture for Jack characters, Section 1.2 and
Conjecture 2.3)
Credit: @TurtlesMaster1

Let `Λ` be the ring of symmetric functions over `ℚ(α)` in the power-sum basis `{p_λ}`, with
`b = α - 1`, Hall inner product `⟨p_λ, p_ν⟩₁ = δ_{λν} z_λ`, and Jack inner product
`⟨p_λ, p_ν⟩_α = δ_{λν} z_λ α^{ℓ(λ)}`. For each `N` and `α > 0`, the integral Jack symmetric
functions `{J_λ^(α) : λ ⊢ N}` are uniquely characterized by:
- dominance triangularity in the monomial basis (`[m_μ] J_λ^(α) = 0` unless `λ ▷eq μ`),
- orthogonality with respect to `⟨·, ·⟩_α` for distinct `λ ≠ ν`, and
- normalization `[p_{1^N}] J_λ^(α) = 1`.

The deformed class product `f ×_α g` on degree-`N` homogeneous symmetric functions is defined by
`⟨f ×_α g, J_λ^(α)⟩₁ = (1 / N!) ⟨f, J_λ^(α)⟩₁ ⟨g, J_λ^(α)⟩₁` for all `λ ⊢ N`.
For a partition `μ ⊢ M`, the stable series `p̂_μ = M! p_μ / (1 - p_1)^{M + 1}` has degree-`N`
component `(N! / (N - M)!) p_{μ ∪ 1^{N - M}}` for `N ≥ M` (and `0` for `N < M`), and defines the
linear operator `Δ_μ(α)(f) = p̂_μ ×_α f`.

With `D_r = r ∂/∂p_r`, `p_I = ∏_{a ∈ I} p_a`, and `D_J = ∏_{b ∈ J} D_b`, the operator `Δ_μ(1 + b)`
has a unique normally ordered expansion `Δ_μ(1 + b) = ∑_{|I| = |J|} c^μ_{I, J}(b) p_I D_J`,
acting on each degree-`N` power-sum basis element `p_ν` by a finite sum over `|I| = |J| ≤ N`.
Since the expansion is unique and polynomials are determined by their values at `b = α - 1` for
all rational `α > 0`, Conjecture 2.3 (operator `b`-positivity) states that for every partition `μ`,
there exists a family of polynomials `c^μ_{I, J}(b) ∈ ℕ[b]` (`Polynomial ℕ`) realizing the
normally ordered expansion of `Δ_μ(1 + b)` on every homogeneous degree `N` and every `α > 0`.
-/

namespace OMA.S_operator_b_positivity_jack_characters

open BigOperators

/-- Centralizer size `z_λ = ∏_r r^{m_r(λ)} (m_r(λ))!` of a partition `λ`. -/
def zPart {N : ℕ} (lam : Nat.Partition N) : ℕ :=
  ∏ r ∈ lam.parts.toFinset, r ^ (lam.parts.count r) * Nat.factorial (lam.parts.count r)

/-- Dominance order `lam ▷eq mu` on partitions of `N`, expressed via the conjugate-sum
characterization `∀ t, ∑_{r ∈ mu} (r - t) ≤ ∑_{r ∈ lam} (r - t)` (with truncated subtraction
on `ℕ`). -/
def Dominates {N : ℕ} (lam mu : Nat.Partition N) : Prop :=
  ∀ t : ℕ, (mu.parts.map (· - t)).sum ≤ (lam.parts.map (· - t)).sum

/-- Transition coefficient `[m_μ] p_ν` from power-sum symmetric functions to monomial symmetric
functions: the number of assignments of the parts of `ν` to the parts of `μ` whose block sums
match `μ`. -/
noncomputable def pToMCoeff {N : ℕ} (nu mu : Nat.Partition N) : ℕ :=
  let nuL := nu.parts.toList
  let muL := mu.parts.toList
  (Finset.univ.filter (fun f : Fin nuL.length → Fin muL.length =>
    ∀ j : Fin muL.length,
      (∑ i ∈ Finset.univ.filter (fun i => f i = j), nuL.get i) = muL.get j)).card

/-- Coefficient `[m_μ] f` in the monomial basis for a degree-`N` symmetric function `f` given in
the power-sum basis (`f = ∑_ν f ν · p_ν`). -/
noncomputable def monomialCoeff {N : ℕ} (f : Nat.Partition N → ℚ) (mu : Nat.Partition N) : ℚ :=
  ∑ nu : Nat.Partition N, f nu * (pToMCoeff nu mu : ℚ)

/-- The Jack scalar product `⟨f, g⟩_α = ∑_ν f(ν) g(ν) z_ν α^{ℓ(ν)}` on degree-`N` symmetric
functions in the power-sum basis. -/
def jackInner {N : ℕ} (α : ℚ) (f g : Nat.Partition N → ℚ) : ℚ :=
  ∑ nu : Nat.Partition N, f nu * g nu * (zPart nu : ℚ) * α ^ nu.parts.card

/-- The Hall scalar product `⟨f, g⟩₁ = ∑_ν f(ν) g(ν) z_ν` (case `α = 1`). -/
def hallInner {N : ℕ} (f g : Nat.Partition N → ℚ) : ℚ :=
  ∑ nu : Nat.Partition N, f nu * g nu * (zPart nu : ℚ)

/-- `J` is the family of integral Jack symmetric functions `{J_λ^(α) : λ ⊢ N}` in the power-sum
basis: triangular in the monomial basis with respect to dominance order, pairwise orthogonal
under `⟨·, ·⟩_α`, and normalized so that `[p_{1^N}] J_λ^(α) = 1`. -/
def IsJackFamily (N : ℕ) (α : ℚ) (J : Nat.Partition N → Nat.Partition N → ℚ) : Prop :=
  (∀ lam mu : Nat.Partition N, ¬ Dominates lam mu → monomialCoeff (J lam) mu = 0) ∧
  (∀ lam nu : Nat.Partition N, lam ≠ nu → jackInner α (J lam) (J nu) = 0) ∧
  (∀ lam nu : Nat.Partition N, (∀ r ∈ nu.parts, r = 1) → J lam nu = 1)

/-- The power-sum basis element `p_ν` in degree `N`. -/
def basisVec {N : ℕ} (nu : Nat.Partition N) : Nat.Partition N → ℚ :=
  fun tau => if tau.parts = nu.parts then 1 else 0

/-- Degree-`N` homogeneous component of `p̂_μ = |μ|! p_μ / (1 - p_1)^{|μ| + 1}`, namely
`(N! / (N - M)!) p_{μ ∪ 1^{N - M}}` for `N ≥ M` and `0` for `N < M`. -/
def pHatComponent {M : ℕ} (mu : Nat.Partition M) (N : ℕ) : Nat.Partition N → ℚ :=
  fun nu =>
    if M ≤ N ∧ nu.parts = mu.parts + Multiset.replicate (N - M) 1 then
      (Nat.factorial N : ℚ) / (Nat.factorial (N - M) : ℚ)
    else 0

/-- `res = Δ_μ(α)(f) = p̂_μ ×_α f` in degree `N`, characterized by the defining diagonal identity
`⟨res, J_λ^(α)⟩₁ = (1 / N!) ⟨p̂_{μ, N}, J_λ^(α)⟩₁ ⟨f, J_λ^(α)⟩₁` for all `λ ⊢ N`. -/
def IsDeltaAction {M : ℕ} (mu : Nat.Partition M) (N : ℕ)
    (J : Nat.Partition N → Nat.Partition N → ℚ)
    (f res : Nat.Partition N → ℚ) : Prop :=
  ∀ lam : Nat.Partition N,
    hallInner res (J lam) =
      (1 / (Nat.factorial N : ℚ)) * hallInner (pHatComponent mu N) (J lam) * hallInner f (J lam)

/-- Action of a normally ordered Heisenberg monomial `p_I D_J` (`|I| = |J| = k`) on the
power-sum basis element `p_ν` (`ν ⊢ N`), where `D_r = r ∂/∂p_r`. -/
def heisenbergTerm {k N : ℕ} (I J : Nat.Partition k) (nu : Nat.Partition N) :
    Nat.Partition N → ℚ :=
  fun tau =>
    if J.parts ≤ nu.parts ∧ tau.parts = (nu.parts - J.parts) + I.parts then
      ∏ r ∈ J.parts.toFinset,
        (r : ℚ) ^ (J.parts.count r) *
          (Nat.descFactorial (nu.parts.count r) (J.parts.count r) : ℚ)
    else 0

/-- Evaluation of a polynomial `P ∈ ℕ[b]` at `x : ℚ`. -/
def evalNatPoly (P : Polynomial ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℚ) * x ^ i

/-- Action of the normally ordered operator `∑_{|I| = |J|} c_{I, J}(b) p_I D_J` evaluated at
`b = α - 1` on the power-sum basis element `p_ν` (`ν ⊢ N`). -/
def normalOrderAction (c : ∀ k : ℕ, Nat.Partition k → Nat.Partition k → Polynomial ℕ)
    (α : ℚ) {N : ℕ} (nu : Nat.Partition N) : Nat.Partition N → ℚ :=
  fun tau =>
    ∑ k ∈ Finset.range (N + 1),
      ∑ I : Nat.Partition k, ∑ J : Nat.Partition k,
        evalNatPoly (c k I J) (α - 1) * heisenbergTerm I J nu tau

/-- Conjecture 2.3 (Thibon, arXiv:2611.26439): for every partition `μ`, the normally ordered
expansion `Δ_μ(1 + b) = ∑_{|I| = |J|} c^μ_{I, J}(b) p_I D_J` has all coefficients
`c^μ_{I, J}(b) ∈ ℕ[b]`. -/
theorem main :
    ∀ (M : ℕ) (mu : Nat.Partition M),
      ∃ c : ∀ k : ℕ, Nat.Partition k → Nat.Partition k → Polynomial ℕ,
        ∀ (N : ℕ) (α : ℚ), 0 < α →
          ∀ (J : Nat.Partition N → Nat.Partition N → ℚ), IsJackFamily N α J →
            ∀ nu : Nat.Partition N,
              IsDeltaAction mu N J (basisVec nu) (normalOrderAction c α nu) := by
  sorry

end OMA.S_operator_b_positivity_jack_characters

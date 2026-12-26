import Mathlib

/-!
# Chen Iterated Integrals, Shuffle Identity, and Truncated Path Signature Group

Source: https://mathoverflow.net/q/385301 (question body).

The question discusses Kapranov's path groupoid model and associates to a path
`γ` in a coordinate patch `{x_i}` the formal power series of Chen iterated
integrals `E_γ = ∑_{p=0}^∞ ∑_{i₁,...,i_p} (∫_γ dx_{i₁} ... dx_{i_p}) D_{i₁} ... D_{i_p}`.

We formalize both the exact analytic calculus of Chen iterated integrals up to
degree `2` (via Mathlib's `intervalIntegral`) and the exact algebraic group law
of the truncated signature `T_{≤2}(R^n)`:
1. Degree-1 iterated integral (Fundamental Theorem of Calculus):
   `I₁ γ' i a b = ∫ t in a..b, γ' t i = γ b i - γ a i`, satisfying
   concatenation `I₁(a, c) = I₁(a, b) + I₁(b, c)` and reversal `I₁(b, a) = -I₁(a, b)`.
2. Degree-2 shuffle identity (integration by parts): for `C^1` paths `γ` with
   continuous derivative `γ'`, setting
   `I₂ γ γ' i j a b = ∫ t in a..b, (γ t i - γ a i) * γ' t j`, we have
   `I₂ γ γ' i j a b + I₂ γ γ' j i a b = I₁ γ' i a b * I₁ γ' j a b`.
3. Chen's multiplicative identity at degree `2`:
   `I₂ γ γ' i j a c = I₂ γ γ' i j a b + I₁ γ' i a b * I₁ γ' j b c + I₂ γ γ' i j b c`.
4. Group law on the truncated tensor algebra `{(v, M)}` representing
   `1 + v + M`: multiplication `(v, M) ⋆ (w, N) = (v + w, M + v ⊗ w + N)` is
   associative with identity `(0, 0)`, exact inverse `(-v, v ⊗ v - M)` (matching
   path reversal), and preserves the shuffle locus `{ M i j + M j i = v i * v j }`.

Not stated: Kapranov's formal neighborhood of `M̄_{0,2}(X, β)` and Lie algebroid
`P_X`, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_385301

/-- Degree-1 Chen iterated integral `∫_a^b γ'_i(t) dt`. -/
noncomputable def iter1 {n : ℕ} (γ' : ℝ → Fin n → ℝ) (i : Fin n) (a b : ℝ) : ℝ :=
  ∫ t in a..b, γ' t i

/-- Degree-2 Chen iterated integral `∫_a^b (γ_i(t) - γ_i(a)) γ'_j(t) dt`. -/
noncomputable def iter2 {n : ℕ} (γ γ' : ℝ → Fin n → ℝ) (i j : Fin n) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (γ t i - γ a i) * γ' t j

/-- Multiplication in the truncated tensor group `T_{≤2}(R^n)` (constant term `1`). -/
def sigMul {n : ℕ} (p q : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (fun i => p.1 i + q.1 i, fun i j => p.2 i j + p.1 i * q.1 j + q.2 i j)

/-- Inverse in the truncated tensor group `T_{≤2}(R^n)`. -/
def sigInv {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    (Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (fun i => -p.1 i, fun i j => p.1 i * p.1 j - p.2 i j)

theorem main : (∀ (n : ℕ) (γ γ' : ℝ → Fin n → ℝ) (a b c : ℝ), (∀ t i, HasDerivAt (fun s => γ s i) (γ' t i) t) → (∀ i, Continuous (fun t => γ' t i)) → (∀ i, iter1 γ' i a b = γ b i - γ a i ∧ iter1 γ' i a c = iter1 γ' i a b + iter1 γ' i b c ∧ iter1 γ' i b a = -iter1 γ' i a b) ∧ (∀ i j, iter2 γ γ' i j a b + iter2 γ γ' j i a b = iter1 γ' i a b * iter1 γ' j a b) ∧ (∀ i j, iter2 γ γ' i j a c = iter2 γ γ' i j a b + iter1 γ' i a b * iter1 γ' j b c + iter2 γ γ' i j b c)) ∧ (∀ (n : ℕ) (p q r : (Fin n → ℝ) × (Fin n → Fin n → ℝ)), sigMul (sigMul p q) r = sigMul p (sigMul q r) ∧ sigMul p (0, 0) = p ∧ sigMul (0, 0) p = p ∧ sigMul p (sigInv p) = (0, 0) ∧ sigMul (sigInv p) p = (0, 0)) ∧ (∀ (n : ℕ) (p q : (Fin n → ℝ) × (Fin n → Fin n → ℝ)), (∀ i j, p.2 i j + p.2 j i = p.1 i * p.1 j) → (∀ i j, q.2 i j + q.2 j i = q.1 i * q.1 j) → (∀ i j, (sigMul p q).2 i j + (sigMul p q).2 j i = (sigMul p q).1 i * (sigMul p q).1 j) ∧ (∀ i j, (sigInv p).2 i j + (sigInv p).2 j i = (sigInv p).1 i * (sigInv p).1 j)) := by sorry

end OMA.S_mo_385301

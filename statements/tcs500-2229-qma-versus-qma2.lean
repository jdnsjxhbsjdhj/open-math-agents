import Mathlib

namespace OMA.S_tcs500_2229_qma_versus_qma2

/-- Inner product `⟨u | v⟩ = ∑ i, conj(u i) * v i` on `α → ℂ`. -/
def ip {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ i : α, star (u i) * v i

/-- Normalization condition for a pure quantum state `ψ : α → ℂ` (`‖ψ‖₂² = 1`). -/
def IsUnitState {α : Type*} [Fintype α] (ψ : α → ℂ) : Prop :=
  ∑ x : α, ‖ψ x‖ ^ 2 = 1

/-- Unentangled two-Merlin tensor product proof state `|u⟩ ⊗ |v⟩` on `Fin d₁ × Fin d₂`. -/
def tensorProd {d₁ d₂ : ℕ} (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ) : Fin d₁ × Fin d₂ → ℂ :=
  fun p => u p.1 * v p.2

/-- Real part of the quadratic form `⟨ψ | M | ψ⟩` giving the acceptance probability of a
verifier POVM effect `M` on state `ψ`. -/
def acceptProb {α : Type*} [Fintype α] (M : Matrix α α ℂ) (ψ : α → ℂ) : ℝ :=
  (∑ p : α, ∑ q : α, star (ψ p) * M p q * ψ q).re

/-- Embedding `M₁ ⊗ I_{d₂}` of a single-proof `QMA` verifier `M₁` into a two-proof `QMA(2)`
verifier space `Fin d₁ × Fin d₂`. -/
def embedLeft {d₁ d₂ : ℕ} (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then M₁ p.1 q.1 else 0

/-- Two-register SWAP operator `SWAP |i, j⟩ = |j, i⟩` on `Fin d × Fin d`. -/
def swapMat (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if (p.2, p.1) = q then 1 else 0

/-- Symmetric subspace projector `P_sym = (I + SWAP) / 2` (the SWAP-test accepting POVM). -/
noncomputable def symProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 + swapMat d)

/-- Antisymmetric subspace projector `P_anti = (I - SWAP) / 2`. -/
noncomputable def antiProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 - swapMat d)

/-- Maximally entangled Bell singlet state `|Ψ⁻⟩ = (|0, 1⟩ - |1, 0⟩) / √2` in `ℂ^d ⊗ ℂ^d`
for any `d ≥ 2`. -/
noncomputable def singletState (d : ℕ) (hd : 2 ≤ d) : Fin d × Fin d → ℂ :=
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  fun p =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      if p = (e0, e1) then 1 else if p = (e1, e0) then -1 else 0

/-- Core structural & operator-theoretic theorems for `QMA` vs `QMA(2)` (`tcs500-2229`):
1. **Exact `QMA ⊆ QMA(2)` Completeness & Soundness Preservation**: Embedding any `QMA`
   verifier `M₁` on `ℂ^{d₁}` as `M₁ ⊗ I_{d₂}` (`d₂ ≥ 1`) preserves exact acceptance probability
   on every product state `u ⊗ v` AND preserves any soundness upper bound `s` across all
   entangled bipartite states `ψ`.
2. **SWAP Test & Symmetric/Antisymmetric Projector Algebra**: `P_sym` and `P_anti` form an
   orthogonal Hermitian resolution of identity (`P_sym + P_anti = I`, idempotent, Hermitian),
   and on every pair of unit proofs `(u, v)`,
   `acceptProb (symProj d) (u ⊗ v) = (1 + |⟨u | v⟩|²) / 2` and
   `acceptProb (antiProj d) (u ⊗ v) = (1 - |⟨u | v⟩|²) / 2`.
3. **Universal Entangled-vs-Product Separation (`ω_ent = 1` vs `ω_prod = 1/2`)**:
   For every dimension `d ≥ 2`, `antiProj d` satisfies `acceptProb (antiProj d) (u ⊗ v) ≤ 1/2`
   for ALL unit product proofs `(u, v)` (tight: achieved by orthogonal basis states), whereas
   the entangled Bell singlet `|Ψ⁻⟩` achieves `acceptProb (antiProj d) |Ψ⁻⟩ = 1`.
4. **Pure-Product Optimality over Separable Mixed Proofs (`SEP` = Pure Product States)**:
   For any verifier `M` and any finite convex mixture of product proofs `(w, u, v)`
   (`w r ≥ 0`, `∑ w r = 1`), some single pure product proof `u r ⊗ v r` achieves at least
   the mixture's acceptance probability. -/
theorem main :
    (∀ (d₁ d₂ : ℕ) (M₁ : Matrix (Fin d₁) (Fin d₁) ℂ),
      (∀ (u : Fin d₁ → ℂ) (v : Fin d₂ → ℂ),
        IsUnitState u → IsUnitState v →
        IsUnitState (tensorProd u v) ∧
        acceptProb (embedLeft M₁) (tensorProd u v) = acceptProb M₁ u) ∧
      (∀ (s : ℝ), (∀ u : Fin d₁ → ℂ, IsUnitState u → acceptProb M₁ u ≤ s) →
        ∀ ψ : Fin d₁ × Fin d₂ → ℂ, IsUnitState ψ →
          acceptProb (embedLeft M₁) ψ ≤ s)) ∧
    (∀ (d : ℕ),
      symProj d + antiProj d = 1 ∧
      symProj d * symProj d = symProj d ∧
      antiProj d * antiProj d = antiProj d ∧
      (symProj d).conjTranspose = symProj d ∧
      (antiProj d).conjTranspose = antiProj d ∧
      ∀ (u v : Fin d → ℂ), IsUnitState u → IsUnitState v →
        acceptProb (symProj d) (tensorProd u v) = (1 + ‖ip u v‖ ^ 2) / 2 ∧
        acceptProb (antiProj d) (tensorProd u v) = (1 - ‖ip u v‖ ^ 2) / 2) ∧
    (∀ (d : ℕ) (hd : 2 ≤ d),
      (∀ (u v : Fin d → ℂ), IsUnitState u → IsUnitState v →
        acceptProb (antiProj d) (tensorProd u v) ≤ 1 / 2) ∧
      (∃ (u v : Fin d → ℂ), IsUnitState u ∧ IsUnitState v ∧
        acceptProb (antiProj d) (tensorProd u v) = 1 / 2) ∧
      IsUnitState (singletState d hd) ∧
      acceptProb (antiProj d) (singletState d hd) = 1) ∧
    (∀ (d₁ d₂ m : ℕ) (M : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
      (w : Fin m → ℝ) (u : Fin m → (Fin d₁ → ℂ)) (v : Fin m → (Fin d₂ → ℂ)),
      (∀ r, 0 ≤ w r) → ∑ r : Fin m, w r = 1 →
      ∃ r : Fin m,
        ∑ j : Fin m, w j * acceptProb M (tensorProd (u j) (v j)) ≤
          acceptProb M (tensorProd (u r) (v r))) := by
  sorry

end OMA.S_tcs500_2229_qma_versus_qma2

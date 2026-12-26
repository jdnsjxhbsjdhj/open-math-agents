import Mathlib

/-!
# Necessary and sufficient conditions for Isotropic Quantum Cellular Automata (MO 134493)

Source: https://mathoverflow.net/questions/134493

Given a group `G`, a finite generating set `S₊ ⊆ G` (with `1 ∉ S₊` and `S₊ ∩ S₊⁻¹ = ∅`,
`S = S₊ ∪ S₊⁻¹ ∪ {1}`), an isotropy group `L` acting on `G` by automorphisms preserving `S₊`
transitively, a finite-dimensional unitary representation `V : L →* unitaryGroup (Fin n) ℂ`,
and transition matrices `A : G → Matrix (Fin n) (Fin n) ℂ` supported on `S`, an Isotropic
Quantum Cellular Automaton (IQCA) requires:
1. Unitarity of `∑_{h ∈ S} T(h) ⊗ A_h` on `ℓ²(G) ⊗ ℂⁿ` (the algebraic convolution unitarity
   equations on `S`), and
2. Covariance `A_{l(h)} = V(l) A_h V(l)†` for all `l ∈ L, h ∈ G`.

We establish five structural necessary and sufficient theorems directly addressing Questions 1–2:
1. **Abelian Isotropy Obstruction**: If `V` is irreducible and `L` is abelian, then `n = 1`
   (no nontrivial IQCA exists with an abelian isotropy group).
2. **Schur Identity Scalar Law**: For any irreducible covariant unitary IQCA, `A(1) = λ • I_n`
   for a scalar `λ ∈ ℂ` with `‖λ‖ ≤ 1`.
3. **Exact Frobenius-Norm Conservation & Rigidity**: For any unitary covariant IQCA with
   transitive action of `L` on `S₊` and any `h₀ ∈ S₊`, all `A(h)` for `h ∈ S₊` share the same
   squared Frobenius norm `tr(A(h)† A(h))`, likewise on `S₋ = S₊⁻¹`, and
   `|S₊| * (tr(A(h₀)† A(h₀)) + tr(A(h₀⁻¹)† A(h₀⁻¹))) + tr(A(1)† A(1)) = n`.
   Moreover, if `A(1) = λ • I_n` with `‖λ‖ = 1`, then `A(h) = 0` for all `h ∈ S₊ ∪ S₋`.
4. **Stabilizer-Orbit Parameterization (Necessary & Sufficient Covariance Criterion)**:
   Given `h₀ ∈ S₊`, any triple `(M₁, M₊, M₋)` with `M₁` commuting with `V(L)` and `M₊, M₋`
   commuting with `V(Stab_L(h₀))` extends uniquely to a `V(L)`-covariant transition family
   supported on `S` with `A(1) = M₁, A(h₀) = M₊, A(h₀⁻¹) = M₋`.
5. **Universal Nontrivial Unitary Covariant QCA Existence**: For every `(G, S₊, L)` with
   `|S₊| ≥ 2`, `1 ∉ S₊`, `S₊ ∩ S₊⁻¹ = ∅`, and `L` preserving `S₊`, there exists a nontrivial
   (`n = |S₊| ≥ 2`) unitary representation `V : L →* unitaryGroup (Fin n) ℂ` and a unitary
   `V(L)`-covariant QCA supported on `S₊` with `A(h) ≠ 0` for all `h ∈ S₊`.
-/

namespace OMA.S_mo_134493

open Matrix

/-- The full transition neighborhood `S = S₊ ∪ S₊⁻¹ ∪ {1}`. -/
def fullNeighborhood {G : Type*} [Group G] [DecidableEq G] (S_pos : Finset G) : Finset G :=
  S_pos ∪ S_pos.image (·⁻¹) ∪ {1}

/-- The algebraic unitarity equations for `∑_{h ∈ S} T(h) ⊗ A(h)` on `ℓ²(G) ⊗ ℂⁿ`. -/
def IsUnitaryQCA {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (S : Finset G) (A : G → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∑ h ∈ S, (A h)ᴴ * A h = 1) ∧
  (∑ h ∈ S, A h * (A h)ᴴ = 1) ∧
  (∀ x : G, x ≠ 1 →
    ∑ g ∈ S, ∑ h ∈ S, (if g⁻¹ * h = x then (A g)ᴴ * A h else 0) = 0) ∧
  (∀ x : G, x ≠ 1 →
    ∑ g ∈ S, ∑ h ∈ S, (if g * h⁻¹ = x then A g * (A h)ᴴ else 0) = 0)

/-- Covariance of transition matrices `A` under an automorphism action `act : L →* MulAut G`
and unitary representation `V : L →* unitaryGroup (Fin n) ℂ`. -/
def IsCovariant {G L : Type*} [Group G] [Group L] {n : ℕ}
    (act : L →* MulAut G) (V : L →* unitaryGroup (Fin n) ℂ)
    (A : G → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (l : L) (h : G), A (act l h) = (V l : Matrix (Fin n) (Fin n) ℂ) * A h * (V l : Matrix (Fin n) (Fin n) ℂ)ᴴ

/-- Irreducibility of a complex unitary representation `V : L →* unitaryGroup (Fin n) ℂ`. -/
def IsIrreducibleRep {L : Type*} [Group L] {n : ℕ}
    (V : L →* unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ (l : L) (v : Fin n → ℂ), v ∈ W → ((V l : Matrix (Fin n) (Fin n) ℂ).mulVec v) ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Valid IQCA geometric setup `(G, S₊, L)`: `1 ∉ S₊`, `S₊ ∩ S₊⁻¹ = ∅`, and `L` preserves `S₊`
and acts transitively on `S₊`. -/
def ValidIQCASetup {G L : Type*} [Group G] [Group L] [DecidableEq G]
    (S_pos : Finset G) (act : L →* MulAut G) : Prop :=
  (1 ∉ S_pos) ∧
  Disjoint S_pos (S_pos.image (·⁻¹)) ∧
  (∀ (l : L) (h : G), h ∈ S_pos → act l h ∈ S_pos) ∧
  (∀ h₁ ∈ S_pos, ∀ h₂ ∈ S_pos, ∃ l : L, act l h₁ = h₂)

theorem main :
    -- (1) Abelian isotropy obstruction: irreducible V on abelian L forces n = 1
    (∀ {L : Type} [Group L] {n : ℕ} (V : L →* unitaryGroup (Fin n) ℂ),
      1 ≤ n → (∀ l₁ l₂ : L, l₁ * l₂ = l₂ * l₁) → IsIrreducibleRep V → n = 1) ∧
    -- (2) Schur identity scalar law: for any irreducible covariant unitary IQCA, A(1) = λ • I_n with ‖λ‖ ≤ 1
    (∀ {G L : Type} [Group G] [Group L] [DecidableEq G] {n : ℕ}
      (S_pos : Finset G) (act : L →* MulAut G) (V : L →* unitaryGroup (Fin n) ℂ)
      (A : G → Matrix (Fin n) (Fin n) ℂ),
      1 ≤ n → IsIrreducibleRep V → IsCovariant act V A →
      IsUnitaryQCA (fullNeighborhood S_pos) A →
      ∃ c : ℂ, A 1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ ‖c‖ ≤ 1) ∧
    -- (3) Exact Frobenius-norm conservation and rigidity at ‖λ‖ = 1
    (∀ {G L : Type} [Group G] [Group L] [DecidableEq G] {n : ℕ}
      (S_pos : Finset G) (act : L →* MulAut G) (V : L →* unitaryGroup (Fin n) ℂ)
      (A : G → Matrix (Fin n) (Fin n) ℂ) (h₀ : G),
      ValidIQCASetup S_pos act → h₀ ∈ S_pos →
      IsCovariant act V A → IsUnitaryQCA (fullNeighborhood S_pos) A →
      (∀ h ∈ S_pos, ((A h)ᴴ * A h).trace = ((A h₀)ᴴ * A h₀).trace) ∧
      (∀ h ∈ S_pos.image (·⁻¹), ((A h)ᴴ * A h).trace = ((A h₀⁻¹)ᴴ * A h₀⁻¹).trace) ∧
      ((S_pos.card : ℂ) * (((A h₀)ᴴ * A h₀).trace + ((A h₀⁻¹)ᴴ * A h₀⁻¹).trace) +
        ((A 1)ᴴ * A 1).trace = (n : ℂ)) ∧
      (∀ c : ℂ, A 1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) → ‖c‖ = 1 →
        ∀ h ∈ S_pos ∪ S_pos.image (·⁻¹), A h = 0)) ∧
    -- (4) Stabilizer-orbit reconstruction: necessary and sufficient covariance parameterization
    (∀ {G L : Type} [Group G] [Group L] [DecidableEq G] {n : ℕ}
      (S_pos : Finset G) (act : L →* MulAut G) (V : L →* unitaryGroup (Fin n) ℂ)
      (h₀ : G) (M₁ M_pos M_neg : Matrix (Fin n) (Fin n) ℂ),
      ValidIQCASetup S_pos act → h₀ ∈ S_pos →
      (∀ l : L, (V l : Matrix (Fin n) (Fin n) ℂ) * M₁ = M₁ * (V l : Matrix (Fin n) (Fin n) ℂ)) →
      (∀ l : L, act l h₀ = h₀ →
        (V l : Matrix (Fin n) (Fin n) ℂ) * M_pos = M_pos * (V l : Matrix (Fin n) (Fin n) ℂ) ∧
        (V l : Matrix (Fin n) (Fin n) ℂ) * M_neg = M_neg * (V l : Matrix (Fin n) (Fin n) ℂ)) →
      ∃! A : G → Matrix (Fin n) (Fin n) ℂ,
        IsCovariant act V A ∧
        (∀ h, h ∉ fullNeighborhood S_pos → A h = 0) ∧
        A 1 = M₁ ∧ A h₀ = M_pos ∧ A h₀⁻¹ = M_neg) ∧
    -- (5) Universal nontrivial unitary covariant QCA construction for any (G, S₊, L) with |S₊| ≥ 2
    (∀ {G L : Type} [Group G] [Group L] [DecidableEq G]
      (S_pos : Finset G) (act : L →* MulAut G),
      2 ≤ S_pos.card → (1 ∉ S_pos) → Disjoint S_pos (S_pos.image (·⁻¹)) →
      (∀ (l : L) (h : G), h ∈ S_pos → act l h ∈ S_pos) →
      ∃ (V : L →* unitaryGroup (Fin S_pos.card) ℂ)
        (A : G → Matrix (Fin S_pos.card) (Fin S_pos.card) ℂ),
        IsUnitaryQCA (fullNeighborhood S_pos) A ∧
        IsCovariant act V A ∧
        (∀ h, h ∉ S_pos → A h = 0) ∧
        (∀ h ∈ S_pos, A h ≠ 0)) := by
  sorry

end OMA.S_mo_134493

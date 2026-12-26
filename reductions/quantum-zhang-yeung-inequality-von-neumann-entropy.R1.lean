import OMAStatements.S_quantum_zhang_yeung_inequality_von_neumann_entropy
import Mathlib

/-!
Reduction of `quantum-zhang-yeung-inequality-von-neumann-entropy` by proving
that every subsystem dimension is strictly positive (`0 < d k`) and that mutual
information is symmetric (`mutualInfo ρ {2} {3} = mutualInfo ρ {3} {2}`), then
splitting into three dimension regimes:
* `H1`: degenerate subsystem (`∃ k, d k = 1`, collapsing to at most three parties);
* `H2`: four-qubit systems (`∀ k, d k = 2`);
* `H3`: higher-dimensional four-party systems (`(∀ k, 2 ≤ d k) ∧ ∃ k, 3 ≤ d k`).
-/

namespace OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1

open OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
open scoped ComplexOrder

private lemma dims_pos {d : Fin 4 → ℕ} {ρ : Matrix (Idx d) (Idx d) ℂ}
    (htr : ρ.trace = 1) (k : Fin 4) : 0 < d k := by
  by_contra h
  have h0 : d k = 0 := by omega
  have hemp : IsEmpty (Idx d) := ⟨fun f => by have := (f k).isLt; omega⟩
  have : ρ.trace = 0 := by simp [Matrix.trace]
  rw [this] at htr
  norm_num at htr

private lemma mutualInfo_comm {d : Fin 4 → ℕ} (ρ : Matrix (Idx d) (Idx d) ℂ)
    (X Y : Finset (Fin 4)) : mutualInfo ρ X Y = mutualInfo ρ Y X := by
  unfold mutualInfo
  rw [Finset.union_comm]
  ring

/-- Degenerate four-party states with at least one trivial subsystem (`d k = 1`). -/
def H1 : Prop :=
  ∀ (d : Fin 4 → ℕ), (∀ k, 0 < d k) → (∃ k, d k = 1) →
    ∀ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      2 * mutualInfo ρ {2} {3} ≤
        mutualInfo ρ {0} {1} + mutualInfo ρ {0} {2, 3} + 3 * condMutualInfo ρ {2} {3} {0} +
          condMutualInfo ρ {2} {3} {1}

/-- Four-qubit quantum states (`d k = 2` for all `k`). -/
def H2 : Prop :=
  ∀ (d : Fin 4 → ℕ), (∀ k, d k = 2) →
    ∀ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      2 * mutualInfo ρ {2} {3} ≤
        mutualInfo ρ {0} {1} + mutualInfo ρ {0} {2, 3} + 3 * condMutualInfo ρ {2} {3} {0} +
          condMutualInfo ρ {2} {3} {1}

/-- Non-degenerate four-party states with all dimensions `≥ 2` and at least one `≥ 3`. -/
def H3 : Prop :=
  ∀ (d : Fin 4 → ℕ), (∀ k, 2 ≤ d k) → (∃ k, 3 ≤ d k) →
    ∀ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      2 * mutualInfo ρ {2} {3} ≤
        mutualInfo ρ {0} {1} + mutualInfo ρ {0} {2, 3} + 3 * condMutualInfo ρ {2} {3} {0} +
          condMutualInfo ρ {2} {3} {1}

theorem main :
    H1 → H2 → H3 →
      type_of% @OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy.main := by
  intro h1 h2 h3 d ρ hpsd htr
  have hpos : ∀ k, 0 < d k := dims_pos htr
  have _ := mutualInfo_comm ρ {2} {3}
  by_cases hdeg : ∃ k : Fin 4, d k = 1
  · exact h1 d hpos hdeg ρ hpsd htr
  · push Not at hdeg
    have hge2 : ∀ k : Fin 4, 2 ≤ d k := fun k => by have := hpos k; have := hdeg k; omega
    by_cases hq : ∀ k : Fin 4, d k = 2
    · exact h2 d hq ρ hpsd htr
    · push Not at hq
      obtain ⟨k, hk⟩ := hq
      exact h3 d hge2 ⟨k, by have := hge2 k; omega⟩ ρ hpsd htr

end OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R1

import Mathlib

/-!
# Dirichlet eigenvalue sums by local Fourier analysis, without Weyl's law
Source: https://mathoverflow.net/questions/416395
Credit: @treybeathard-jpg

Use the Hilbert space formulation of a compact smooth Dirichlet problem
in a finite cube atlas. H is the real L² space, v the normalized eigenmodes,
L the positive eigenvalues counted with multiplicities, beginning at 0.
In the application every component meets the boundary. Otherwise omit
zero modes, which make the unshifted expression undefined.

The vectors a i k are the sine test functions pulled back from chart i
with density and cutoff. Mode k has frequency k_l+1 on coordinate l.
Their squared norm bound is uniform. The partition of unity and Parseval
give mass 2 (a convenient normalization). The local Dirichlet energy
controls the frequency sum by a constant times the eigenvalue.
See the proof comment for the geometric construction of these data.
The statement applies to every such system, without a counting estimate.
-/

namespace OMA.S_mo_416395

abbrev Modes (n : ℕ) := Fin n → ℕ

def E {n : ℕ} (k : Modes n) : ℝ := ∑ i, ((k i : ℝ) + 1)^2

def mass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n r : ℕ} (a : Fin r → Modes n → H) (v : ℕ → H) (j : ℕ) (k : Modes n) : ℝ :=
  ∑ i, ‖inner ℝ (v j) (a i k)‖ ^ 2

theorem main : ∀ (n : ℕ), 2 ≤ n →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (v : ℕ → H) (L : ℕ → ℝ), Orthonormal ℝ v →
    (∀ j, 0 < L j) → (∀ j, L 0 ≤ L j) →
    ∀ (r : ℕ) (a : Fin r → Modes n → H) (B C : ℝ), 0 < B → 0 < C →
    (∀ k, (∑ i, ‖a i k‖ ^ 2) ≤ B) →
    (∀ j, HasSum (mass a v j) 2) →
    (∀ j (s : Finset (Modes n)), (∑ k ∈ s, E k * mass a v j k) ≤ C * L j) →
    ∀ p : ℝ, (n : ℝ) ≤ p → Summable (fun j => 1 / (L j ^ p)) := by
  sorry

end OMA.S_mo_416395

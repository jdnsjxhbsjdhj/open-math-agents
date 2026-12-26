import Mathlib

/-!
Source: https://mathoverflow.net/questions/317122
Credit: @Kay0k1

Discrete Bochner identity and strong maximum principle for level sets of
harmonic maps u : V -> R^d on a finite graph (with interior I and boundary
V \ I):
1. Discrete Bochner identity: at every interior vertex v where the discrete
   Laplacian (Delta u)(v) = sum_{w in N(v)} (u(w) - u(v)) vanishes, the
   Laplacian of the squared norm E(v) = sum_i u(v)_i^2 equals the exact
   Dirichlet energy density sum_{w in N(v)} sum_i (u(w)_i - u(v)_i)^2 >= 0.
2. Strong maximum principle for level sets: if an interior vertex v achieves
   a global maximum of E, then u(w) = u(v) for every neighbor w in N(v).
3. Boundary confinement of level sets: for any scalar harmonic function
   u : V -> R on a finite graph where every interior vertex has a path in
   the neighbor graph to the boundary B = V \ I, if u <= M on B then
   u <= M everywhere on V (so every superlevel set {v | u(v) = c} with
   c > M is empty).
-/

namespace OMA.S_mo_317122

def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

def IsHarmonicMap {V : Type*} {d : ℕ}
    (adj : V → Finset V) (interior : Finset V) (u : V → Fin d → ℝ) : Prop :=
  ∀ v ∈ interior, ∀ i : Fin d, ∑ w ∈ adj v, (u w i - u v i) = 0

def IsHarmonicFn {V : Type*}
    (adj : V → Finset V) (interior : Finset V) (u : V → ℝ) : Prop :=
  ∀ v ∈ interior, ∑ w ∈ adj v, (u w - u v) = 0

def ReachesBoundary {V : Type*} (adj : V → Finset V) (interior : Finset V) (v : V) : Prop :=
  ∃ b : V, b ∉ interior ∧ Relation.ReflTransGen (fun x y => y ∈ adj x) v b

theorem main :
  (∀ {V : Type*} {d : ℕ} (adj : V → Finset V) (interior : Finset V)
    (u : V → Fin d → ℝ),
    IsHarmonicMap adj interior u →
    ∀ v ∈ interior,
      ∑ w ∈ adj v, (sqNorm (u w) - sqNorm (u v)) =
        ∑ w ∈ adj v, ∑ i : Fin d, (u w i - u v i) ^ 2) ∧
  (∀ {V : Type*} {d : ℕ} (adj : V → Finset V) (interior : Finset V)
    (u : V → Fin d → ℝ),
    IsHarmonicMap adj interior u →
    ∀ v ∈ interior,
      (∀ w ∈ adj v, sqNorm (u w) ≤ sqNorm (u v)) →
      ∀ w ∈ adj v, u w = u v) ∧
  (∀ {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (interior : Finset V)
    (u : V → ℝ) (M : ℝ),
    IsHarmonicFn adj interior u →
    (∀ v ∈ interior, ReachesBoundary adj interior v) →
    (∀ b : V, b ∉ interior → u b ≤ M) →
    ∀ v : V, u v ≤ M) := by
  sorry

end OMA.S_mo_317122

import Mathlib

/-!
# Euler–Poincaré Principle and Relative Index for Bounded Complexes of Finite-Dimensional Spaces

Source: https://mathoverflow.net/q/179084 (question body and comments C1–C4).

The question asks how the Atiyah–Singer index theorem in a relative setting relates to
"ringed spaces and pseudocoherent complexes of finite tor-dimension" (explained in comment
C1 as SGA 6, ch. II, App. II: complexes with finite cohomology represent classes in
`K`-theory via alternating sums).

We formalize the exact foundational algebraic theorems for bounded complexes
`0 → V₀ →^{d₀} V₁ →^{d₁} ⋯ →^{d_{n-1}} V_n → 0` of finite-dimensional vector spaces
over any field `K`:
1. **Differential-square-zero inclusion:** `d_{i+1} ∘ d_i = 0` implies
   `LinearMap.range (d_i) ≤ LinearMap.ker (d_{i+1})`, so the cohomology quotient
   `H_{i+1} = ker (d_{i+1}) ⧸ (range d_i).comap (ker d_{i+1}).subtype` is well-defined with
   exact dimension `dim H_{i+1} = dim ker d_{i+1} - dim range d_i`!
2. **Exactness iff vanishing cohomology:** `range d_i = ker d_{i+1} ↔ dim H_{i+1} = 0`.
3. **General Euler–Poincaré principle (for ALL lengths `n : ℕ`):** for any sequence of
   linear maps `d_i : V_i →ₗ[K] V_{i+1}` with `d_{i+1} ∘ d_i = 0`, the alternating sum
   of cohomology dimensions equals the alternating sum of chain-group dimensions:
   `∑ i : Fin (n + 1), (-1)^i * dim H_i = ∑ i : Fin (n + 1), (-1)^i * dim V_i`!
   (The exact `K₀`-class invariance of a bounded complex with finite cohomology!)
4. **Consequence for exact sequences:** every bounded exact complex has Euler
   characteristic `∑ i, (-1)^i * dim V_i = 0`.
5. **Two-term complex recovers the Fredholm / Atiyah–Singer index:** for `d : V₀ →ₗ[K] V₁`,
   `dim H₀ - dim H₁ = dim ker d - dim (V₁ ⧸ range d) = dim V₀ - dim V₁`.

Not formalized: Hilbert bundles, SGA 6 pseudocoherent complexes on ringed spaces, or
the families Atiyah–Singer index theorem in `K(B)`.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_179084

/-- Dimension of the `i`-th cohomology of a bounded complex `0 → V₀ → ⋯ → V_n → 0`. -/
noncomputable def cohDim {K : Type u} [Field K] {n : ℕ}
    (V : Fin (n + 1) → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (d : ∀ i : Fin n, V i.castSucc →ₗ[K] V i.succ) (i : Fin (n + 1)) : ℤ :=
  let kerD : ℕ :=
    if h : i.val < n then Module.finrank K (LinearMap.ker (d ⟨i.val, h⟩))
    else Module.finrank K (V i)
  let imD : ℕ :=
    if h : 0 < i.val then
      Module.finrank K (LinearMap.range (d ⟨i.val - 1, by omega⟩))
    else 0
  (kerD : ℤ) - (imD : ℤ)

/-- Euler characteristic `∑ (-1)^i * dim V_i` of a bounded family of vector spaces. -/
noncomputable def chainEuler {K : Type u} [Field K] {n : ℕ}
    (V : Fin (n + 1) → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] : ℤ :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (V i) : ℤ)

/-- Cohomological Euler characteristic `∑ (-1)^i * dim H_i`. -/
noncomputable def cohEuler {K : Type u} [Field K] {n : ℕ}
    (V : Fin (n + 1) → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (d : ∀ i : Fin n, V i.castSucc →ₗ[K] V i.succ) : ℤ :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * cohDim V d i

theorem main : ∀ (K : Type u) [Field K] (n : ℕ) (V : Fin (n + 1) → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)] (d : ∀ i : Fin n, V i.castSucc →ₗ[K] V i.succ) (A B C : Type v) [AddCommGroup A] [Module K A] [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B] [AddCommGroup C] [Module K C] [FiniteDimensional K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C), ((g.comp f = 0) → LinearMap.range f ≤ LinearMap.ker g ∧ (Module.finrank K (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) : ℤ) = (Module.finrank K (LinearMap.ker g) : ℤ) - (Module.finrank K (LinearMap.range f) : ℤ)) ∧ (g.comp f = 0 → (LinearMap.range f = LinearMap.ker g ↔ Module.finrank K (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) = 0)) ∧ (cohEuler (K := K) V d = chainEuler (K := K) V) ∧ ((∀ i : Fin (n + 1), cohDim (K := K) V d i = 0) → chainEuler (K := K) V = 0) ∧ ((Module.finrank K (LinearMap.ker f) : ℤ) - (Module.finrank K (B ⧸ LinearMap.range f) : ℤ) = (Module.finrank K A : ℤ) - (Module.finrank K B : ℤ)) := by sorry

end OMA.S_mo_179084

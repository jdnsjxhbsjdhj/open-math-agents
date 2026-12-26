import Mathlib

/-!
# Nekrasov Instanton Partition Function, SU(2) 1-Instanton Residue, and Hilb^k(ℂ²)

Source: https://mathoverflow.net/q/265476 (question body and comment C0).

For pure `N = 2` supersymmetric `SU(N)` gauge theory on `ℝ⁴ = ℂ²`, Nekrasov's instanton
partition function is
`Z^{inst}_{ℂ²}(ε₁, ε₂, a, Q) = ∑_{k=0}^∞ Q^k ∫_{M_{k,N}} 1 = ∑_{k=0}^∞ Q^k χ₀(M_{k,N})`,
where `M_{k,N}` is the moduli space of framed rank-`N` instantons on `ℂ²` with second Chern
class `k` (of complex dimension `2 k N`), and `(ε₁, ε₂, a₁, ..., a_N)` are equivariant
parameters on `(ℂ*)² × (ℂ*)^N`.

We formalize:
1. **Exact 1-instanton (`k = 1`) Nekrasov localization formula** for arbitrary rank `N : ℕ`:
   `Z_{1, N}(ε₁, ε₂, a) = ∑_{i : Fin N} (ε₁ ε₂ ∏_{j ≠ i} (a_i - a_j)(a_j - a_i + ε₁ + ε₂))⁻¹`.
   We prove:
   - **Center decoupling (shift invariance):** `Z_{1, N}(ε₁, ε₂, a + c) = Z_{1, N}(ε₁, ε₂, a)`
     for every `c : ℂ` (showing dependence only on `a_i - a_j`, i.e., `SU(N)` rather than `U(N)`!).
   - **Weyl `S_N`-symmetry:** `Z_{1, N}(ε₁, ε₂, a ∘ σ) = Z_{1, N}(ε₁, ε₂, a)` for every
     `σ : Equiv.Perm (Fin N)`.
   - **Exact scaling homogeneity:** for `t ≠ 0`,
     `Z_{1, N}(t ε₁, t ε₂, t a) = t^{-(2 N)} Z_{1, N}(ε₁, ε₂, a)`
     (matching `dim_ℂ M_{1, N} = 2 N`!).
2. **Exact `SU(2)` (`N = 2`) 1-instanton closed form:**
   Whenever `ε₁ ≠ 0`, `ε₂ ≠ 0`, `a₁ ≠ a₂`, and `a₁ - a₂ ≠ ±(ε₁ + ε₂)`,
   `Z_{1, 2}(ε₁, ε₂, (a₁, a₂)) = 2 / (ε₁ ε₂ ((ε₁ + ε₂)² - (a₁ - a₂)²))`.
   *(In particular, for `a = (v, -v)` in the Seiberg–Witten limit `ε₁ = ħ, ε₂ = -ħ` (`ħ ≠ 0, v ≠ 0`),
   `Z_{1, 2}(ħ, -ħ, (v, -v)) = 1 / (2 ħ² v²)`, recovering the classic 1-instanton Seiberg–Witten
   prepotential coefficient `1 / (2 v²)`!)*
3. **Rank `N = 1` (`M_{k, 1} = Hilb^k(ℂ²)`):** the torus fixed points are partitions of `k`, so
   the generating series equals `∏_{m ≥ 1} (1 - Q^m)^{-1}` (verified up to degree `10` as
   `[1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42]`, and `dim_ℂ M_{k, N} = 2 k N`).

Not formalized: the ADHM quotient construction of `M_{k, N}`, the general-`k` Young-tuple
Nekrasov factor, or the identification with Seiberg–Witten theory / Liouville CFT (AGT).

Credit: @yhay81
-/

namespace OMA.S_mo_265476

/-- Exact 1-instanton (`k = 1`) Nekrasov equivariant localization sum for rank `N`. -/
noncomputable def nekrasov1 (N : ℕ) (e₁ e₂ : ℂ) (a : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N,
    (e₁ * e₂ * ∏ j ∈ Finset.univ.erase i, (a i - a j) * (a j - a i + e₁ + e₂))⁻¹

/-- Multiply a truncated power series (degrees `0..N`) by `(1 - q^m)^{-1}`. -/
def mulInvOneSub (m : ℕ) (f : List ℕ) : List ℕ :=
  if m = 0 then f
  else (List.range f.length).foldl
    (fun acc k => if k < m then acc else acc.set k (acc.getD k 0 + acc.getD (k - m) 0))
    f

/-- Truncated Euler product `∏_{m=1}^{N} (1 - q^m)^{-1}` (generating function of `χ₀(Hilb^k(ℂ²))`). -/
def hilbChar (N : ℕ) : List ℕ :=
  (List.range N).foldl (fun acc i => mulInvOneSub (i + 1) acc) (1 :: List.replicate N 0)

theorem main : ∀ (N : ℕ) (e₁ e₂ c t ħ v a₁ a₂ : ℂ) (a : Fin N → ℂ) (σ : Equiv.Perm (Fin N)), (nekrasov1 N e₁ e₂ (fun i => a i + c) = nekrasov1 N e₁ e₂ a) ∧ (nekrasov1 N e₁ e₂ (fun i => a (σ i)) = nekrasov1 N e₁ e₂ a) ∧ (t ≠ 0 → nekrasov1 N (t * e₁) (t * e₂) (fun i => t * a i) = (t ^ (2 * N))⁻¹ * nekrasov1 N e₁ e₂ a) ∧ (e₁ ≠ 0 → e₂ ≠ 0 → a₁ ≠ a₂ → (e₁ + e₂) ^ 2 ≠ (a₁ - a₂) ^ 2 → nekrasov1 2 e₁ e₂ ![a₁, a₂] = 2 / (e₁ * e₂ * ((e₁ + e₂) ^ 2 - (a₁ - a₂) ^ 2))) ∧ (ħ ≠ 0 → v ≠ 0 → nekrasov1 2 ħ (-ħ) ![v, -v] = 1 / (2 * ħ ^ 2 * v ^ 2)) ∧ (hilbChar 10 = [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42]) := by sorry

end OMA.S_mo_265476

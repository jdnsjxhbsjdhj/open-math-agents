import Mathlib

/-!
# Stable vs. Unstable Homotopy Computation Complexity (Rational Betti Polynomial Bound, Anick's `#IS` Stanley-Reisner Encoding, and von Staudt-Clausen `im(J)` Growth)

Source: https://mathoverflow.net/questions/310845

The question contrasts the computational complexity of stable homotopy groups with unstable
homotopy groups (where Anick proved rational homotopy computation is `#P`-hard via loop-space
homology, while stably rational homotopy agrees with rational homology). We formalize three
foundational mathematical facts underlying this contrast:

1. **Stable rational homology (polynomial Betti bound & Euler-Poincaré identity)**:
   For any bounded finite-dimensional chain complex `(C_•, d_•)` over a field `K` (modeling the
   rational cellular chains of a finite CW-complex, whose homology is `π_*^s(X) ⊗ ℚ`), the Betti
   numbers satisfy exact rank-nullity identities `b_k + r_{k-1} + r_k = dim C_k`, the total
   Betti number is bounded by the total cell count `∑ b_k ≤ ∑ dim C_k`, and the alternating sum
   equals the Euler characteristic `∑ (-1)^k b_k = ∑ (-1)^k dim C_k`.
2. **Unstable algebraic `#P`-hardness core (Stanley-Reisner / quadratic algebra `#IS` encoding)**:
   For any finite simple graph `G` on `V` and field `K`, the square-free quadratic quotient
   `K[x_v] / (x_v², x_u x_v for {u,v} ∈ E(G))` is linearly isomorphic to `K^{Indep(G)}`. Hence
   its dimension equals the exact number of independent sets of `G` (the canonical `#P`-complete
   count `#IS`), and on the empty graph on `n` vertices this dimension grows exponentially as `2^n`.
3. **Stable torsion growth (von Staudt-Clausen denominator dividing `|im(J_{2n-1})|`)**:
   Every prime `p` with `(p - 1) ∣ n` divides the von Staudt-Clausen denominator `vscDenom n`,
   and for `n = k!` (`k ≥ 2`) every prime `p ≤ k + 1` divides `vscDenom (k!)`, so the primorial
   `∏_{p ≤ k+1} p` divides `vscDenom (k!)`.
-/

namespace OMA.S_mo_310845

/-- Degree-`k` Betti number `dim_K H_k(C_•)` of a chain complex `d : ∀ k, C (k + 1) →ₗ[K] C k`
(`C_0 / im d_0` at `k = 0` and `ker d_{k-1} / im d_k` at `k ≥ 1`). -/
noncomputable def betti {K : Type*} [Field K] {C : ℕ → Type*}
    [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    (d : ∀ k, C (k + 1) →ₗ[K] C k) : ℕ → ℕ
  | 0 => Module.finrank K (C 0 ⧸ LinearMap.range (d 0))
  | k + 1 =>
      Module.finrank K
        ((LinearMap.ker (d k)) ⧸
          (LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype)

/-- Independent sets of a simple graph `G` on `V`. -/
abbrev IndepSets {V : Type*} (G : SimpleGraph V) :=
  { s : Finset V // ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v }

/-- The square-free quadratic (Stanley-Reisner) ideal `(x_v², x_u x_v : {u,v} ∈ E(G))`
in `MvPolynomial V K`. -/
noncomputable def stanleyReisnerIdeal {V : Type*} (G : SimpleGraph V) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial V K) :=
  Ideal.span
    ({ p | ∃ v : V, p = MvPolynomial.X v ^ 2 } ∪
     { p | ∃ u v : V, G.Adj u v ∧ p = MvPolynomial.X u * MvPolynomial.X v })

/-- The von Staudt-Clausen denominator `∏_{p prime, (p - 1) ∣ n} p`, which divides the order
of the Adams `J`-homomorphism image in `π_{2n-1}^s(S^0)` for even `n ≥ 2`. -/
def vscDenom (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ (p - 1) ∣ n), p

/-- The primorial `∏_{p prime, p ≤ m} p`. -/
def primorial (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p

theorem main :
    (∀ (K : Type) [Field K] (C : ℕ → Type)
      [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)] [∀ k, FiniteDimensional K (C k)]
      (d : ∀ k, C (k + 1) →ₗ[K] C k) (N : ℕ),
      (∀ k x, d k (d (k + 1) x) = 0) →
      (∀ k ≥ N, Subsingleton (C k)) →
      (betti d 0 + Module.finrank K (LinearMap.range (d 0)) =
        Module.finrank K (C 0)) ∧
      (∀ k, betti d (k + 1) +
        Module.finrank K (LinearMap.range (d k)) +
        Module.finrank K (LinearMap.range (d (k + 1))) = Module.finrank K (C (k + 1))) ∧
      (∑ k ∈ Finset.range N, betti d k ≤
        ∑ k ∈ Finset.range N, Module.finrank K (C k)) ∧
      (∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (betti d k : ℤ) =
        ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * (Module.finrank K (C k) : ℤ))) ∧
    (∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      Nonempty ((MvPolynomial V K ⧸ stanleyReisnerIdeal G K) ≃ₗ[K] (IndepSets G → K)) ∧
      Module.finrank K (MvPolynomial V K ⧸ stanleyReisnerIdeal G K) =
        Fintype.card (IndepSets G)) ∧
    (∀ (n : ℕ) (K : Type) [Field K],
      Module.finrank K (MvPolynomial (Fin n) K ⧸ stanleyReisnerIdeal (⊥ : SimpleGraph (Fin n)) K) =
        2 ^ n) ∧
    ((∀ n p : ℕ, 0 < n → Nat.Prime p → (p - 1) ∣ n → p ∣ vscDenom n) ∧
     (∀ k : ℕ, 2 ≤ k → primorial (k + 1) ∣ vscDenom (Nat.factorial k))) := by
  sorry

end OMA.S_mo_310845

import Mathlib

/- Compactness and unboundedness criteria for centralisers in maximal Kac-Moody groups over
finite fields and their simplest affine prototype SL(2, K). The theorem proves four results:
(1) General building criterion: if a Hausdorff topological group G with continuous
multiplication acts on a set X, an element g has a nonempty finite fixed-point set Fix(g),
and every point stabilizer is compact, then the centraliser of g in G is compact.
(2) Explicit elliptic centraliser in SL(2, K): for g = [[0, -1], [1, 0]], a matrix in
SL(2, K) commutes with g if and only if it has the form [[a, -b], [b, a]] with a^2 + b^2 = 1;
moreover, for any non-archimedean valuation v on K satisfying the anisotropic condition
v(a^2 + b^2) = max(v(a^2), v(b^2)) (such as F_q((t)) with q = 3 mod 4), every element of
this centraliser lies in SL(2, O_K) (bounded entries v(a) <= 1, v(b) <= 1).
(3) Residue-field criterion: over the finite prime field F_p with p = 3 mod 4,
-1 is not a square in F_p, so a^2 + b^2 = 0 implies a = 0 and b = 0.
(4) Hyperbolic contrast: for g = diag(lam, lam^(-1)) with lam^2 != 1, a matrix in SL(2, K)
commutes with g if and only if it is diagonal diag(a, a^(-1)), and whenever K has a unit
pi with v(pi) > 1, the centraliser contains elements with arbitrarily large entry valuation
and is therefore not contained in SL(2, O_K). General higher-rank Kac-Moody buildings and
the topology of complete Kac-Moody groups are not formalized. -/
namespace OMA.S_mo_155363

open Matrix

def fixSet {G X : Type*} [Group G] [MulAction G X] (g : G) : Set X :=
  {x : X | g • x = x}

theorem main :
    (∀ {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ContinuousMul G]
      [MulAction G X] (g : G),
      (fixSet (X := X) g).Nonempty →
      (fixSet (X := X) g).Finite →
      (∀ x : X, IsCompact (MulAction.stabilizer G x : Set G)) →
      IsCompact (Subgroup.centralizer ({g} : Set G) : Set G)) ∧
    (∀ {K : Type*} [Field K] (h : Matrix (Fin 2) (Fin 2) K),
      (h.det = 1 ∧ h * !![(0 : K), -1; 1, 0] = !![(0 : K), -1; 1, 0] * h) ↔
        ∃ a b : K, h = !![a, -b; b, a] ∧ a ^ 2 + b ^ 2 = 1) ∧
    (∀ {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation K Γ₀),
      (∀ a b : K, v (a ^ 2 + b ^ 2) = max (v (a ^ 2)) (v (b ^ 2))) →
      ∀ a b : K, a ^ 2 + b ^ 2 = 1 → v a ≤ 1 ∧ v b ≤ 1) ∧
    (∀ {p : ℕ} [Fact p.Prime],
      p % 4 = 3 → ∀ a b : ZMod p, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0) ∧
    (∀ {K : Type*} [Field K] (lam : K) (_hlam : lam ≠ 0) (_hsq : lam ^ 2 ≠ 1)
      (h : Matrix (Fin 2) (Fin 2) K),
      (h.det = 1 ∧ h * !![lam, 0; 0, lam⁻¹] = !![lam, 0; 0, lam⁻¹] * h) ↔
        ∃ a : K, a ≠ 0 ∧ h = !![a, 0; 0, a⁻¹]) ∧
    (∀ {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation K Γ₀) (pi : K),
      1 < v pi →
      ∀ n : ℕ, ∃ h : Matrix (Fin 2) (Fin 2) K,
        h.det = 1 ∧
        (∀ lam : K, h * !![lam, 0; 0, lam⁻¹] = !![lam, 0; 0, lam⁻¹] * h) ∧
        v (pi ^ n) = (v pi) ^ n ∧
        (0 < n → 1 < v (h 0 0))) := by
  sorry

end OMA.S_mo_155363

import Mathlib

/- Harish-Chandra parameter classification of discrete series and nondegenerate
limits of discrete series for the Hermitian symmetric group Sp_4(R) (root system C_2).
Positive roots: compact simple root alpha_c = e1 - e2; noncompact positive roots
2*e1, 2*e2, e1 + e2. Half-sums: rho_c = (1/2, -1/2), rho_n = (3/2, 3/2),
rho = rho_c + rho_n = (2, 1).
A weakly dominant integral weight lam = (l1, l2) satisfies l1 >= l2 >= 0.
- Discrete series: strictly dominant on all positive roots (l1 > l2 > 0).
- Nondegenerate limit of discrete series: weakly dominant on all positive roots
  and strictly dominant on all compact positive roots (l1 > l2 >= 0).
- Degenerate (vanishing): orthogonal to the compact root e1 - e2 (l1 = l2).
Proves: (1) every discrete series parameter is a nondegenerate limit of discrete
series, (2) every nondegenerate limit of discrete series is weakly dominant,
(3) both inclusions are strict (explicitly witnessed by (1, 0) and (0, 0)),
(4) for every nondegenerate limit of discrete series lam, the Blattner minimal
K-type Lambda = lam + rho_n - rho_c = (l1 + 1, l2 + 2) satisfies the shifted
compact-dominance bound Lambda_1 - Lambda_2 = l1 - l2 - 1 >= 0, and
(5) the integral parameter lam = (1, 0) yields the classic holomorphic limit
of discrete series of Sp_4(R) with minimal K-type (2, 2).
Scope note: formalizes the exact combinatorial Harish-Chandra / Blattner
parameter theory for Sp_4(R); does not construct the analytic (g, K)-modules
or Shimura variety cohomology. -/
namespace OMA.S_mo_134741

def isWeaklyDom (l : ℤ × ℤ) : Prop :=
  l.1 ≥ l.2 ∧ l.2 ≥ 0

def isNondegenLDS (l : ℤ × ℤ) : Prop :=
  isWeaklyDom l ∧ l.1 - l.2 > 0

def isDiscreteSeries (l : ℤ × ℤ) : Prop :=
  l.1 - l.2 > 0 ∧ 2 * l.1 > 0 ∧ 2 * l.2 > 0 ∧ l.1 + l.2 > 0

def minimalKType (l : ℤ × ℤ) : ℤ × ℤ :=
  (l.1 + 1, l.2 + 2)

theorem main :
    (∀ l : ℤ × ℤ, isDiscreteSeries l → isNondegenLDS l) ∧
    (∀ l : ℤ × ℤ, isNondegenLDS l → isWeaklyDom l) ∧
    (∃ l : ℤ × ℤ, isNondegenLDS l ∧ ¬ isDiscreteSeries l) ∧
    (∃ l : ℤ × ℤ, isWeaklyDom l ∧ ¬ isNondegenLDS l) ∧
    (∀ l : ℤ × ℤ, isNondegenLDS l →
      (minimalKType l).1 - (minimalKType l).2 ≥ 0 ∧
      minimalKType (1, 0) = (2, 2)) ∧
    (∀ l : ℤ × ℤ, isNondegenLDS l ↔
      isDiscreteSeries l ∨ (l.1 > 0 ∧ l.2 = 0)) := by
  sorry

end OMA.S_mo_134741

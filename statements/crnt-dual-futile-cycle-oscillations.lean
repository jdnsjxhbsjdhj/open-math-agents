import Mathlib

/-!
# Does the dual futile cycle with mass-action kinetics oscillate?

Source: https://arxiv.org/abs/1905.08129
Credit: @0xnoag

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_crnt_dual_futile_cycle_oscillations

/-!
Encoding of species and reactions.

Species are indexed by `Fin 9`:
0 = S0, 1 = S1, 2 = S2, 3 = E, 4 = F, 5 = ES0, 6 = ES1, 7 = FS1, 8 = FS2.
(The source writes K for E and KS0, KS1 for ES0, ES1; the site renames them E, ES0, ES1.)

The twelve independent reactions of the dual futile cycle, with the source rate constants
k1,...,k12 attached (each reversible arrow is split into two independent reactions):

0: S0 + E -> ES0        (k1)
1: ES0 -> S0 + E        (k2)
2: ES0 -> S1 + E        (k3)
3: S1 + E -> ES1        (k4)
4: ES1 -> S1 + E        (k5)
5: ES1 -> S2 + E        (k6)
6: S2 + F -> FS2        (k7)
7: FS2 -> S2 + F        (k8)
8: FS2 -> S1 + F        (k9)
9: S1 + F -> FS1        (k10)
10: FS1 -> S1 + F       (k11)
11: FS1 -> S0 + F       (k12)

`ComplexVec n` is the type of complexes in Z_{>=0}^n and `e i` is the i-th standard basis vector.
`massAction k x` is the right-hand side sum over reactions i of
k i * prod_j (x j)^(source_i j) * (target_i - source_i),
with the integer stoichiometric coefficients cast to real numbers before subtraction.
-/

abbrev ComplexVec (n : Nat) := Fin n → Nat

def e (i : Fin 9) : ComplexVec 9 := Pi.single i 1

def reactions : Fin 12 → ComplexVec 9 × ComplexVec 9 :=
  ![(e 0 + e 3, e 5), (e 5, e 0 + e 3), (e 5, e 1 + e 3), (e 1 + e 3, e 6),
    (e 6, e 1 + e 3), (e 6, e 2 + e 3), (e 2 + e 4, e 8), (e 8, e 2 + e 4),
    (e 8, e 1 + e 4), (e 1 + e 4, e 7), (e 7, e 1 + e 4), (e 7, e 0 + e 4)]

def massAction (k : Fin 12 → ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun s => ∑ i : Fin 12,
    k i * (∏ j : Fin 9, x j ^ (reactions i).1 j) *
      (((reactions i).2 s : ℝ) - ((reactions i).1 s : ℝ))

theorem main :
    ∃ k : Fin 12 → ℝ, (∀ i, 0 < k i) ∧
      ∃ (x : ℝ → Fin 9 → ℝ) (T : ℝ), 0 < T ∧ Function.Periodic x T ∧
        (∃ t1 t2, x t1 ≠ x t2) ∧
        (∀ t, HasDerivAt x (massAction k (x t)) t) ∧
        (∀ t i, 0 < x t i) := by
  sorry

end OMA.S_crnt_dual_futile_cycle_oscillations

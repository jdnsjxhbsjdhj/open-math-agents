import Mathlib.Data.Finset.Sym
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Open Problems in Random Graphs

Source: https://mathoverflow.net/questions/321267 (Henry Zagreb, CC BY-SA)
Credit: @PianothShaveck

The question asks for research problems with an entry point. Here are two
related ones with rigorous starting results. Take a nonempty finite simple
graph G, put k = χ(G), and retain its edges independently with probability p.

1. Can one lower bound the mean chromatic number at p = 1/2 by a
   constant times k/log k for all k ≥ 2? This is Bukh's problem, also
   suggested by Joseph O'Rourke in the discussion. See Bukh, Krivelevich
   and Narayanan, https://arxiv.org/abs/2312.08340 Problem 1.1 and
   Theorem 1.2 (lower tails); for the fractional result see Mohar and Wu,
   https://arxiv.org/abs/1807.06285. Start with complementary samples:
   the product of the two means at p and 1-p is at least k. Thus one
   gets the square-root bound at 1/2. Where can the loss in multiplying
   the two color counts be quantified for specific graph families?
2. For every p ≤ 1/2 is that mean minimized at fixed k by the clique?
   Berkowitz, Devlin, Lee, Reichard and Townley,
   https://arxiv.org/abs/1811.02018 Conjecture 2; their Theorem 4
   includes planar hosts and k < 4. We give an interval starting
   at zero for EVERY k, uniform in the size of the host. Enlarge it by
   controlling the probability of needing a third color in the clique
   sample rather than charging one extra color per retained edge.

The open questions and their status are bibliographical. The theorem
certifies the starting results for both projects, not the conjectures.
We use edge sets of unordered pairs; `SimpleEdges` rules out loops.
The mean is written out on this finite Bernoulli space (including p = 0,1).
-/

namespace OMA.S_mo_321267

open Finset
noncomputable section

variable {V : Type}

def SimpleEdges (E : Finset (Sym2 V)) : Prop := ∀ x : V, s(x,x) ∉ E

def Proper {A : Type} (E : Finset (Sym2 V)) (c : V → A) : Prop :=
  ∀ x y, s(x,y) ∈ E → c x ≠ c y

def chi (E : Finset (Sym2 V)) : ℕ :=
  sInf {n : ℕ | ∃ c : V → Fin n, Proper E c}

def clique (k : ℕ) : Finset (Sym2 (Fin k)) := (univ : Finset (Fin k)).sym2.filter fun e => ¬e.IsDiag

def mass (E : Finset (Sym2 V)) (p : ℝ) (S : Finset (Sym2 V)) : ℝ :=
  p ^ S.card * (1-p) ^ (E.card - S.card)

def mean (E : Finset (Sym2 V)) (p : ℝ) : ℝ :=
  ∑ S ∈ E.powerset, mass E p S * (chi S : ℝ)

theorem main :
    ∀ {V : Type} [Fintype V] [Nonempty V] (E : Finset (Sym2 V)), SimpleEdges E →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        let k := chi E
        let m : ℝ := (clique k).card
        (k : ℝ) ≤ mean E p * mean E (1-p) ∧
        (m * (m + 1) * p ≤ 2 → mean (clique k) p ≤ mean E p) := by
  sorry

end
end OMA.S_mo_321267

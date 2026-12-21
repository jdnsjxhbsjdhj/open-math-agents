import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Number of wirings of N two-input NOR gates with M circuit inputs

A wiring of `N` labelled 2-input NOR gates and `M` labelled circuit inputs assigns to each of the
two input slots of each gate a source: either one of the `M` circuit inputs or the output of one
of the `N` gates (feedback and self-loops allowed). Such a wiring is a function
`Fin N -> Fin 2 -> (Fin M ⊕ Fin N)`.

The question asks how many wirings there are (an upper bound on the number of circuits). This
formalizes the exact count of all such wirings (ordered input slots, labelled gates and inputs,
no identification of equivalent circuits): it is `(M + N)^(2 N)`. The restriction to circuits
that use "some or all" of the inputs and gates is addressed by the companion definitions below.

Source: https://mathoverflow.net/questions/120381

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_120381

/-!
## Nonempty subsets of labelled NOR gates (MO 120381)
Source: https://mathoverflow.net/questions/120381 and issue #167294.
Two distinct pin positions, repeated sources and feedback allowed. The chosen
gates, including unused ones, are part of the diagram. No output is designated.
The active labels are a subset of Fin N of size k+1. Each active gate has two
pins and each pin chooses either an external input or an active gate.
-/
namespace NORSubset
open Finset

abbrev Gates (N k : ℕ) := {s : Finset (Fin N) // s.card = k}

abbrev Diagram (N M : ℕ) :=
  Σ i : Fin N, Σ s : Gates N (i.val+1), (↥s.val → Fin 2 → (Fin M ⊕ ↥s.val))

/-- Sources are chosen as a multiset of size two for each receiver. -/
abbrev Unordered (N M : ℕ) :=
  Σ i : Fin N, Σ s : Gates N (i.val+1), (↥s.val → Sym2 (Fin M ⊕ ↥s.val))

end NORSubset

theorem main : ∀ N M : ℕ,
    Fintype.card (Fin N → Fin 2 → (Fin M ⊕ Fin N)) = (M + N) ^ (2 * N) := by sorry

end OMA.S_mo_120381

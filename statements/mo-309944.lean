import Mathlib

/- Limits of Hex on finer boards. Sequences of games always have a subsequence along which every move converges, so limit games exist. The limit need not be a legal game, because distinct moves can collapse to one point. A naive continuous rule with point stones does not work: countably many stones never contain a connected set joining two opposite sides, and if instead a side wins when the closure of its stones connects, there are plays with all moves distinct in which both closures are the whole square. The statement does not determine what the limits of optimal play look like, which is open. -/

namespace OMA.S_mo_309944

open unitInterval Filter Topology

abbrev Square := I × I

theorem main :
    (∀ g : ℕ → ℕ → Square, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ lim : ℕ → Square,
      ∀ k, Tendsto (fun n => g (φ n) k) atTop (𝓝 (lim k))) ∧
    (∃ g : ℕ → ℕ → Square, (∀ n, Function.Injective (g n)) ∧
      ∃ c : Square, ∀ k, Tendsto (fun n => g n k) atTop (𝓝 c)) ∧
    (∀ m : ℕ → Square, ∀ C : Set Square, C ⊆ Set.range m → IsPreconnected C →
      ¬ ∃ a ∈ C, ∃ b ∈ C, a.1 = 0 ∧ b.1 = 1) ∧
    (∃ m : ℕ → Square, Function.Injective m ∧
      closure (Set.range fun k => m (2 * k)) = Set.univ ∧
      closure (Set.range fun k => m (2 * k + 1)) = Set.univ) := by
  sorry

end OMA.S_mo_309944

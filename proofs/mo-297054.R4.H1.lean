import OMAReductions.R_mo_297054_R4

/-!
Adapted under the MIT License from Mira-Cult/math, "Lean proof of the Krzyż coefficient conjecture"
(https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/analysis/krzyz/lean).
Original MIT License notice:
  Copyright (c) 2026 Mira and the respective contributors
  Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
  associated documentation files (the "Software"), to deal in the Software without restriction, including
  without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
  following conditions: The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.
Statement mo-297054 credited to @Dugongue.
This closed 5-file atomic reduction tree partitions the 150-module formal proof of Krzyż's conjecture
into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/

noncomputable section
namespace Krzyz.Phase
open Polynomial
open scoped Topology
variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f)

private theorem _proof_1 (hn : 1 ≤ n) : ∑ w ∈ (numerator a n).roots.toFinset, (numerator a n).rootMultiplicity w = 2 * N := by

  simp_rw [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, numerator_card_roots a hn]

end Krzyz.Phase
end

theorem OMA.solution : OMA.R_mo_297054_R4.H1 := by
  exact @Krzyz.Phase._proof_1

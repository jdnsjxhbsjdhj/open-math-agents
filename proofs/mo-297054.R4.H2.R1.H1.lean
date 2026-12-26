import OMAReductions.R_mo_297054_R4_H2_R1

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
namespace Krzyz.AbelPrefix
open MeasureTheory Set
open scoped Topology

private theorem _proof_2 {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    {d : ℝ} (hd : d ∈ Ioc R b) : 0 < ∫ t in R..d, p t / Real.sqrt (b-t) := by

  apply weighted_prefix_pos_of_kernel_all hRb hp hB
  · intro D t hRt ht hDb
    exact kernel_eq ht hDb
  · exact hd

end Krzyz.AbelPrefix
end

theorem OMA.solution : OMA.R_mo_297054_R4_H2_R1.H1 := by
  exact @Krzyz.AbelPrefix._proof_2

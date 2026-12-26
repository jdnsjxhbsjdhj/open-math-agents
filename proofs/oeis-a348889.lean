import OMAStatements.S_oeis_a348889

-- m = 22, k = 2, 4: 2^2 + 2 = 2 * 3, 4^2 + 2 = 2 * 3^2 and 22^2 + 2 = 2 * 3^5 all have prime
-- factors {2, 3}, as in the merged proof. The kernel checks the whole witness directly.

theorem OMA.solution : type_of% @OMA.S_oeis_a348889.main :=
  ⟨22, 2, 4, by decide +kernel⟩

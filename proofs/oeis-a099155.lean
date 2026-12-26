import OMAStatements.S_oeis_a099155

open OMA.S_oeis_a099155

-- Vertex i is a running XOR of bit flips; the flips are the base-8 digits of a hexadecimal numeral (coordinates relabelled to shorten it).
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a099155.main) := (·.not_gt (le_csSup ⟨256, fun l ⟨p, q, _⟩ => (by simpa using Fintype.card_le_of_injective p q : l < 256).le⟩ ⟨fun i b => (i.1.rec 0 fun k c => c ^^^ 2 ^ (0x14c886c6667017378c88bc067a6039910d8cc4e02e2f1913780cf717018bc2233a113e80b / 8 ^ k % 8) : ℕ).testBit b, by delta IsSnake QAdj; decide +kernel⟩ : 98 ≤ a 8))

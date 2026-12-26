import OMAStatements.S_mo_80532
import Mathlib

-- Problem: maximum directed cut in planar graphs (MathOverflow 80532)
-- Upstream: statements/mo-80532.lean (declaration OMA.S_mo_80532.main)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Disproof. In `let offset := ∑ v : Fin n, out A v - 1` the big operator binds tighter than `-`
-- (its body is parsed at precedence 67), so offset = (∑ v, out A v) - 1 = |A| - 1, not
-- ∑ v, (out A v - 1). Counterexample: n = 3, A = {0 → 1, 2 → 1}, k = 2. The set {0, 2} is
-- independent of size 2, so the right side of the threshold equivalence holds, while
-- k + offset = 3 exceeds the maximum cut of the gadget, which is 2 (the statement's own last
-- conjunct bounds every cut by `compensated A s ≤ 2`).

open OMA.S_mo_80532 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80532.main) := fun h => by
  let A3 : Finset (Fin 3 × Fin 3) := {(0, 1), (2, 1)}
  obtain ⟨-, -, h3⟩ := h 3 A3 (by decide)
  obtain ⟨hiff, hbound⟩ := h3 2
  obtain ⟨t, ht⟩ := hiff.2 ⟨{0, 2}, by decide, by decide⟩
  rw [(by decide : (∑ v : Fin 3, out A3 v - 1) = 1)] at ht
  let s : Finset (Fin 3) := Finset.univ.filter fun v => Sum.inl v ∈ t
  have := ((hbound s).2 t (fun v => by simp [s])).trans ((by decide : ∀ s : Finset (Fin 3), compensated A3 s ≤ 2) s)
  omega

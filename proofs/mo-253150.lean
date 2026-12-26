import OMAStatements.S_mo_253150

open Subgroup

-- The n-th derived subgroup of the closure K lies in the closure of the n-th derived subgroup of H
-- (induction on n, by continuity of the commutator map); for the last n the latter is the closure of 1.
theorem OMA.solution : type_of% @OMA.S_mo_253150.main := fun G _ _ _ _ H c ⟨n, s⟩ => by
  let K := H.topologicalClosure
  have k : derivedSeries K n ≤ ((derivedSeries H n).map H.subtype).topologicalClosure.comap K.subtype :=
    n.rec (by simp [K, ← MonoidHom.range_eq_map]) fun n i => by
      rw [derivedSeries_succ H, map_commutator]
      exact commutator_le.2 fun a x b y => map_mem_closure₂ (f := fun a b => a * b * a⁻¹ * b⁻¹)
        (by fun_prop) (i x) (i y) fun a x b y => commutator_mem_commutator x y
  have q : Group.IsSolvable K := ⟨n, eq_bot_iff.2 fun x h => by
    simpa [s, coe_subgroupOf, ← SetLike.mem_coe] using k h⟩
  exact ⟨⟨c.closure, q⟩, fun h => h K subset_closure c.closure q ▸ isClosed_closure⟩

import OMAStatements.S_mo_443374

/-!
Source: https://mathoverflow.net/questions/443374
Credit: @Kay0k1

Conditional complement criterion for oriented Schoenflies spheres. An additive complete invariant given by ordered side classes, with side sum zero and reversal swapping sides, forces reversal to be the unique inverse. Even for a noncancellative commutative side monoid the first side alone then separates classes. Completeness and geometric compatibility are hypotheses. No historical priority claim.
-/

open OMA.S_mo_443374

theorem OMA.solution : type_of% @OMA.S_mo_443374.main := by
  intro S M _ _ L R rev glue swap complete
  have inj : Function.Injective L := by
    intro s t h
    apply complete s t h
    calc
      R s = R s + (L t + R t) := by rw [glue, add_zero]
      _ = (L s + R s) + R t := by rw [h]; ac_rfl
      _ = R t := by rw [glue, zero_add]
  have inv (s : S) : s + rev s = 0 := by
    apply inj
    rw [map_add, swap, glue, map_zero]
  have unique (s t : S) (h : s + t = 0) : t = rev s := by
    calc
      t = (s + rev s) + t := by rw [inv, zero_add]
      _ = (s + t) + rev s := by ac_rfl
      _ = rev s := by rw [h, zero_add]
  exact ⟨inj, fun s => (unique (rev s) s (by rw [add_comm, inv])).symm,
    fun s t => ⟨unique s t, fun h => h.symm ▸ inv s⟩⟩

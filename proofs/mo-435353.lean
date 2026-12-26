import OMAStatements.S_mo_435353

/-!
Source: https://mathoverflow.net/questions/435353
Credit: @Kay0k1

Unpointed unknot and a positive curl, forgetting quantum grading. The
two-term merge complex A tensor A to A for A = Z[X]/X² retracts onto
the crossingless group A. Transporting multiplication via the displayed
projection and inclusion gives an associative nonunital DGA (products
involving degree one vanish, and the differential kills all products).
This supplies a strict special case, without general link invariance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435353.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    simp [Prod.ext_iff]
  · intro v
    ext <;> simp <;> ring
  · intro v w
    simp [Prod.ext_iff]
  · intro u v w
    ext <;> ring

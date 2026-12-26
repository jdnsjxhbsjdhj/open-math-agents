import OMAStatements.S_mo_247632

/-!
Source: https://mathoverflow.net/questions/247632
Credit: @Kay0k1

Spectral cancellation for the two by two product Dirac blocks with base mode a and vertical mode b. A quarter turn pairs opposite eigenvectors. Under a paired indexing the signed eta sum vanishes. No spectral decomposition, continuation or claim for twisted sphere bundles.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_247632.main := by
  constructor
  · intro a b x y t hx hy hn
    refine ⟨by linarith, by linarith, ?_⟩
    simpa [or_comm] using hn
  · intro I e v h s
    have a := e.tsum_eq (fun i => v i / |v i| ^ (s+1))
    simp only [h,abs_neg,neg_div,tsum_neg] at a
    linarith

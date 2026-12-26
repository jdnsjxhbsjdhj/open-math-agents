import OMAStatements.S_mo_443936

/-!
Source: https://mathoverflow.net/questions/443936
Credit: @Kay0k1

Finite pair groupoid after 1-truncation. Convolution on complex kernels is matrix multiplication and involution is conjugate transpose. Every kernel has a unique expansion in the arrow basis. No higher universal property or general completion is claimed.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_443936.main := by
  intro I _ _ A B
  refine ⟨fun i j => Matrix.mul_apply, star_mul A B, ?_⟩
  have f (c : I → I → ℂ) (x y : I) :
      (∑ i, ∑ j, Matrix.single i j (c i j)) x y = c x y := by
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  refine ⟨fun i j => A i j, ?_, ?_⟩
  · ext i j
    rw [f]
  · intro c h
    funext i j
    exact (f c i j).symm.trans (congrArg (fun M : Matrix I I ℂ => M i j) h.symm)

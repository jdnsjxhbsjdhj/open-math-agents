import OMAStatements.S_arxiv_2207_07559

open OMA.S_arxiv_2207_07559

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_07559.main := by
  intro V N _ _ _ _ s hs x y z w
  have h₁ : extrinsic s x w z y = extrinsic s y z x w := by
    unfold extrinsic
    rw [hs z y, real_inner_comm (s y z) (s x w)]
  have h₂ : extrinsic s x z w y = extrinsic s z x y w := by
    unfold extrinsic
    rw [hs x z, hs w y]
  have h₃ : extrinsic s x y w z = extrinsic s x y z w := by
    unfold extrinsic
    rw [hs w z]
  unfold symmetrization gaussCurvature
  rw [h₁, h₂, h₃]
  ring

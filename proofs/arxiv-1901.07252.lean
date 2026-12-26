import OMAStatements.S_arxiv_1901_07252

open OMA.S_arxiv_1901_07252

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_07252.main := by
  intro Q hSymm _ hCross ω ω'
  have hCross' (i j : Fin 7) : Q (.inr i) (.inl j) = 0 :=
    (hSymm.apply (.inl j) (.inr i)).trans (hCross j i)
  have hLR (i j : Index) (a b : Index × Index) :
      leftPol ω i a * wedgePair Q a b * rightPol ω' j b = 0 := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    cases i <;> cases j <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp [leftPol, rightPol, wedgePair, hCross]
  have hRL (i j : Index) (a b : Index × Index) :
      rightPol ω' i a * wedgePair Q a b * leftPol ω j b = 0 := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    cases i <;> cases j <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp [leftPol, rightPol, wedgePair, hCross']
  have hEntry (i j : Index) (a b : Index × Index) :
      (leftPol ω - rightPol ω') i a * wedgePair Q a b * (leftPol ω - rightPol ω') j b =
        leftPol ω i a * wedgePair Q a b * leftPol ω j b +
          rightPol ω' i a * wedgePair Q a b * rightPol ω' j b := by
    change (leftPol ω i a - rightPol ω' i a) * wedgePair Q a b *
      (leftPol ω j b - rightPol ω' j b) = _
    rw [sub_mul, sub_mul, mul_sub, mul_sub, hLR i j a b, hRL i j a b]
    ring
  have hContract :
      contract Q (leftPol ω - rightPol ω') (leftPol ω - rightPol ω') =
        contract Q (leftPol ω) (leftPol ω) + contract Q (rightPol ω') (rightPol ω') := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, contract, hEntry, Finset.sum_add_distrib]
  rw [theta, theta, theta, hContract, Matrix.add_mul, smul_add]

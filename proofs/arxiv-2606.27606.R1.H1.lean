import OMAReductions.R_arxiv_2606_27606_R1

private theorem bern {x l y h : ℝ} (p : l ≤ x) (q : y ≤ h) (i j : ℕ) :
    0 ≤ (x-l)^i*(h-y)^j :=
  mul_nonneg (pow_nonneg (sub_nonneg.2 p) i) (pow_nonneg (sub_nonneg.2 q) j)

private theorem rootBound {L X Y r : ℝ} (x : 0 ≤ X) (y : 0 ≤ Y) (hr : 0 ≤ r)
    (test : L^2 ≤ r^2*(X+Y) ∨ (L^2 - r^2*(X+Y))^2 ≤ 4*r^4*X*Y) :
    L ≤ r*(√X + √Y) := by
  rw [← Real.sq_sqrt x, ← Real.sq_sqrt y] at test
  have := mul_nonneg (mul_nonneg (sq_nonneg r) (Real.sqrt_nonneg X)) (Real.sqrt_nonneg Y)
  refine le_of_sq_le_sq ?_ (by positivity)
  rcases test with h|h <;> nlinarith

theorem OMA.solution : OMA.R_arxiv_2606_27606_R1.H1 := by
  intro a b ha hab
  have hb := ha.trans hab
  refine rootBound (mul_nonneg (by nlinarith [mul_nonneg hb (sub_nonneg.2 hab)]) (by positivity))
    (by positivity) (by positivity) ?_
  split_ifs with h
  · have g := bern h hab
    right
    linarith [g 0 12, g 1 11, g 2 10, g 3 9, g 4 8, g 5 7, g 6 6, g 7 5, g 8 4, g 9 3, g 10 2,
      g 11 1, g 12 0]
  rcases le_total (1000*a) (13*b) with h1|h1
  · have g := bern ha h1
    left
    linarith [g 0 6, g 1 5, g 2 4, g 3 3, g 4 2, g 5 1, g 6 0]
  right
  rcases le_total (1000*a) (63*b) with h2|h2
  · have g := bern h1 h2
    linarith [g 0 12, g 1 11, g 2 10, g 3 9, g 4 8, g 5 7, g 6 6, g 7 5, g 8 4, g 9 3, g 10 2,
      g 11 1, g 12 0]
  have g := bern h2 (not_le.1 h).le
  linarith [g 0 12, g 1 11, g 2 10, g 3 9, g 4 8, g 5 7, g 6 6, g 7 5, g 8 4, g 9 3, g 10 2,
    g 11 1, g 12 0]

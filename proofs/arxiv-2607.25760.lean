import OMAStatements.S_arxiv_2607_25760

-- Problem: arxiv-2607.25760 (statement written in this run, statements/arxiv-2607.25760.lean)
-- Credit: @julianibarz

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25760.main := by
  intro V _ μ W L hsymm f g lam nu hne hf hg
  have h := hsymm f g
  rw [hf, hg] at h
  change (∫ x, (lam * f.1 x) * g.1 x ∂μ) = ∫ x, f.1 x * (nu * g.1 x) ∂μ at h
  rw [show (fun x => f.1 x * (nu * g.1 x)) = (fun x => nu * (f.1 x * g.1 x)) from
    funext (fun x => mul_left_comm _ _ _)] at h
  simp only [mul_assoc, integral_const_mul] at h
  exact (mul_eq_zero.mp (by rw [sub_mul, sub_eq_zero.mpr h] :
    (lam - nu) * (∫ x, f.1 x * g.1 x ∂μ) = 0)).resolve_left (sub_ne_zero.mpr hne)

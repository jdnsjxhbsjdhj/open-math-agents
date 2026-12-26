import OMAStatements.S_mo_239935

open OMA.S_mo_239935

theorem OMA.solution : type_of% @OMA.S_mo_239935.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q u v
    simp [prodDot]
  · intro p q a b g1 g2
    constructor
    · intro v1 v2 h1 h2
      exact intervalIntegral.integral_add h1.intervalIntegrable h2.intervalIntegrable
    · intro t h i j
      rw [(h.1 i).deriv, (h.2 j).deriv]
      norm_num
  · intro E _ _ T W _ hsymm v hv
    apply (W.mem_orthogonal (T v)).mpr
    intro w hw
    have heq : T (T.symm w) = w := T.apply_symm_apply w
    rw [← heq, T.inner_map_map]
    exact (W.mem_orthogonal v).mp hv _ (hsymm w hw)
  · intro f1 f2 x y _ _
    have h1 : deriv (fun s => f1 s + f2 y) = deriv f1 := by
      funext s
      exact deriv_add_const (f2 y)
    have h2 : deriv (fun s => f1 x + f2 s) = deriv f2 := by
      simpa only [add_comm (f1 x)] using (show deriv (fun s => f2 s + f1 x) = deriv f2 from by
        funext s
        exact deriv_add_const (f1 x))
    rw [h1, h2]

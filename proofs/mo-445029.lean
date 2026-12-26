import OMAStatements.S_mo_445029

/-!
Source: https://mathoverflow.net/questions/445029
Credit: @Kay0k1

Equivariance of the Poisson transform, right H-invariance for an H-fixed vector,
equivariance of the Fourier transform and the adjointness of the two, for a
unitary representation of a finite group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445029.main := by
  intro G _ _ E _ _ π v
  have hmul : ∀ (a b : G) (y : E), π (a * b) y = π a (π b y) := by
    intro a b y
    rw [map_mul]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g x w
    have h : π g (π g⁻¹ (π x v)) = π x v := by
      rw [← hmul, mul_inv_cancel, map_one]
      rfl
    rw [hmul, ← LinearIsometryEquiv.inner_map_map (π g) (π g⁻¹ (π x v)) w, h]
  · intro H hv x h hh w
    rw [hmul, hv h hh]
  · intro f g
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft g) (fun x => f (g⁻¹ * x) • π x v)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp
  · intro f w
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [inner_smul_left]

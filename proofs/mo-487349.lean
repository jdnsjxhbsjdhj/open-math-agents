import OMAStatements.S_mo_487349

/-!
Source: https://mathoverflow.net/questions/487349
Credit: @Kay0k1

Genus one, rank one, zero twist. For abelian holonomies the surface
relation is automatic and conjugation trivial. Given the torus exterior
algebra presentation over a commutative coefficient ring (in particular
the circle representation ring), compute the product and characterize
units by the scalar term using an explicit inverse. The topological
Kunneth identification and nonzero twists are outside this calculation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487349.main := by
  intro G _ R _
  refine ⟨?_, ?_, ?_⟩
  · intro a b g
    simp [mul_comm, mul_left_comm, mul_assoc]
  · intro a b c
    ext <;> dsimp <;> ring
  · rintro ⟨x,y,z,w⟩
    constructor
    · rintro ⟨b,h,_⟩
      have e : x * b.1 = 1 := congrArg Prod.fst h
      exact ⟨⟨x,b.1,e,by rw [mul_comm,e]⟩,rfl⟩
    · intro h
      obtain ⟨u,hu⟩ := h
      change (u : R) = x at hu
      let t : R := ↑(u⁻¹)
      have ht : x*t = 1 := by rw [← hu]; exact u.val_inv
      refine ⟨(t,-t^2*y,-t^2*z,-t^2*w), ?_, ?_⟩
      all_goals
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · first | exact ht | exact (mul_comm t x).trans ht
        · dsimp
          linear_combination -t*y * ht
        · dsimp
          linear_combination -t*z * ht
        · dsimp
          linear_combination -t*w * ht

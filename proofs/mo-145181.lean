import OMAStatements.S_mo_145181

/-!
Source: https://mathoverflow.net/questions/145181
Credit: @Kay0k1

Conditional reduced spin AHSS obstruction for CP² in total degree three. Given a sole filtration piece at (2,1) and incoming d₂ sending the integral generator to one mod two, its cokernel and the filtered group vanish, while the E₂ term survives odd localization. The differential and convergence are topological inputs.
-/

open OMA.S_mo_145181

theorem OMA.solution : type_of% @OMA.S_mo_145181.main := by
  intro B _ d q hd hq hs
  have h : q 1 = 0 := hd ▸ hq 1
  constructor
  · intro b
    obtain ⟨x,rfl⟩ := hs b
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl
    · exact map_zero q
    · exact h
  · rintro k ⟨m,rfl⟩
    have e : (2 : ZMod 2) = 0 := by decide
    simp [nsmul_eq_mul, e]

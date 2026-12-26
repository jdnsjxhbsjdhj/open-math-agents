import OMAStatements.S_mo_133390

/-!
Source: https://mathoverflow.net/questions/133390
Credit: @Kay0k1

Complete free-loop invariant for a discrete group-valued path model. Under arbitrary block compression and cyclic cut moves the product conjugacy class is complete. Compression encodes equality of based transports, including inverse cancellation. No continuous signature injectivity or measure result.
-/

open OMA.S_mo_133390

theorem OMA.solution : type_of% @OMA.S_mo_133390.main := by
  intro G _ r eq rot comp sound u v
  refine ⟨sound u v, ?_⟩
  rintro ⟨g,hg⟩
  have collapse (w : List G) : r w [w.prod] := by simpa using comp [] w []
  let a := u.prod * g⁻¹
  have ha : a*g = u.prod := by simp [a]
  have hb : g*a = v.prod := by rw [show a = u.prod*g⁻¹ from rfl, ← mul_assoc,hg,mul_assoc]; simp
  have p : r [a,g] [u.prod] := by simpa [ha] using collapse [a,g]
  have q : r [g,a] [v.prod] := by simpa [hb] using collapse [g,a]
  exact eq.trans (collapse u) (eq.trans (eq.symm p)
    (eq.trans (rot [a] [g]) (eq.trans q (eq.symm (collapse v)))))

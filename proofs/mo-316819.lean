import OMAStatements.S_mo_316819

/-!
Source: https://mathoverflow.net/questions/316819
Credit: @Kay0k1

Six-dimensional cup-product test in rank two. For a symmetric integral triple form, a nonsingular real Lefschetz pairing forces one of three explicit integral classes to have nonsingular pairing and one of four to have nonzero cube. This rules out two elementary obstructions in that case, without deciding projective realization.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_316819.main := by
  rintro a b c d ⟨x,y,h⟩
  constructor
  · by_contra! he
    obtain ⟨u,v,w⟩ := he
    apply h
    have u' : (a:ℝ)*c-b^2=0 := by exact_mod_cast u
    have v' : (b:ℝ)*d-c^2=0 := by exact_mod_cast v
    have w' : ((a:ℝ)+b)*(c+d)-(b+c)^2=0 := by exact_mod_cast w
    linear_combination (x^2-x*y)*u' + (y^2-x*y)*v' + x*y*w'
  · by_contra! he
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    simp [ha,hb,hc,hd] at h

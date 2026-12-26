import OMAStatements.S_mo_203763

theorem OMA.solution : type_of% @OMA.S_mo_203763.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    simpa using hn
  · intro H1 _ f ⟨g, hg⟩ n hn hzero
    have hcomp (k : ℤ) : g (f k) = k := by
      calc
        g (f k) = g (f (k • (1 : ℤ))) := by simp
        _ = k := by rw [map_zsmul, map_zsmul, hg]; simp
    apply hn
    rw [← hcomp n, hzero, map_zero]
  · intro p q d hp hq hd
    exact ⟨by omega, by omega, by omega⟩
  · norm_num

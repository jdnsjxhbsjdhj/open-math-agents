import OMAStatements.S_mo_369973

open OMA.S_mo_369973

theorem OMA.solution : type_of% @OMA.S_mo_369973.main := by
  intro m n
  constructor
  · rintro ⟨e, _, h⟩
    have test (a b : ℤ) (z : ℤ × ℤ) (hz : square a z = b) (ha : a % 2 = 0) : b % 2 = 0 := by
      obtain ⟨k,hk⟩ : ∃ k, a = 2*k := ⟨a/2, by omega⟩
      have : b = 2*(z.1*z.2+k*z.2^2) := by rw [← hz, hk]; unfold square; ring
      omega
    have hm := test n m (e (0,1)) (by rw [h]; simp [square])
    have hn := test m n (e.symm (0,1)) (by rw [← h, e.apply_symm_apply]; simp [square])
    exact ⟨(m-n)/2, by omega⟩
  · rintro ⟨k,hk⟩
    let e : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
      { toFun := fun z => (z.1+k*z.2,z.2)
        invFun := fun z => (z.1-k*z.2,z.2)
        left_inv := by intro z; simp
        right_inv := by intro z; simp
        map_add' := by intro x y; ext <;> simp <;> ring }
    refine ⟨e, ?_, ?_⟩
    · change (2-m+k*2, (2:ℤ)) = (2-n,2)
      congr 1 <;> omega
    · intro z
      change 2*(z.1+k*z.2)*z.2+n*z.2^2 = _
      unfold square
      rw [show m = n+2*k by omega]
      ring

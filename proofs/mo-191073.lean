import OMAStatements.S_mo_191073

open OMA.S_mo_191073 WeierstrassCurve

private theorem secondSame {A V : Type} [AddCommGroup A] [AddCommGroup V]
    {g : A} {z w : A × V} (h : sameClass (g,0) z w) : z.2 = w.2 := by
  rcases h with h | h
  · rw [h]
  · rw [h, Prod.snd_add, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_191073.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro R _
    refine ⟨?_,?_,?_,?_,?_⟩
    · unfold modelE WeierstrassCurve.Δ b₂ b₄ b₆ b₈
      norm_num
    · rw [Projective.equation_iff]
      change (0:R)^2*1 + 1*0*0*1 + 0*0*1^2 -
        (0^3 + (-4)*0^2*1 + (-1)*0*1^2 + 0*1^3) = 0
      ring
    · rw [Projective.equation_iff]
      change (1:R)^2*8 + 1*(-2)*1*8 + 0*1*8^2 -
        ((-2)^3 + (-4)*(-2)^2*8 + (-1)*(-2)*8^2 + 0*8^3) = 0
      ring
    · funext i
      fin_cases i
      · rfl
      · change -(0:R) - 1*0 - 0*1 = 0
        ring
      · rfl
    · funext i
      fin_cases i
      · rfl
      · change -(1:R) - 1*(-2) - 0*8 = 1
        ring
      · rfl
  · intro K _
    constructor
    · intro c h
      have he := congrFun h 2
      change (1:K) = c * 0 at he
      simp at he
    · intro hn c h
      have he := congrFun h 0
      change -(2:K) = c * 0 at he
      simp [hn] at he
  · constructor
    · funext i
      fin_cases i <;> decide
    · decide
  · intro A _ P Q
    have hh (x y : A) :
        sameClass (P,Q) (x,0) (y,0) ↔ x = y ∨ (x = y+P ∧ Q = 0) := by
      simp [sameClass, Prod.mk_add_mk, eq_comm (a := (0:A))]
    refine ⟨hh, ?_⟩
    intro hp
    constructor
    · intro inj h
      exact hp (inj P 0 ((hh _ _).mpr (.inr ⟨(zero_add _).symm,h⟩)))
    · intro h x y he
      exact ((hh _ _).mp he).resolve_right fun t => h t.2
  · intro R A V _ _ _ _ P Q
    constructor
    · rintro ⟨z,v⟩ h
      refine ⟨v,?_,?_⟩
      · rcases h with h | h
        · exact .inl (Prod.ext h rfl)
        · exact .inr (Prod.ext h (add_zero v).symm)
      · intro w hw
        exact (secondSame hw).symm
    · refine ⟨LinearMap.fst R V V,?_⟩
      intro v w h
      have he : (v,0) = w := secondSame h
      rw [← he]
      rfl

import OMAStatements.S_mo_202441

open OMA.S_mo_202441

theorem OMA.solution : type_of% @OMA.S_mo_202441.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C D _ _ _ _ f g h k commute
    constructor
    · ext a
      change h (f a) - k (g a) = 0
      exact sub_eq_zero.mpr (DFunLike.congr_fun commute a)
    · rintro ⟨injective, exactness⟩
      rw [← exactness]
      exact ⟨AddMonoidHom.ofInjective injective⟩
  · intro k _ K1 K0UV K0U K0V K0cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      δ α β hδ ex₁ ex₂ hβ
    have d := LinearMap.finrank_range_of_inj hδ
    have a := α.finrank_range_add_finrank_ker
    have b := β.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hβ, finrank_top, ← ex₂, Module.finrank_prod] at b
    rw [← ex₁, d] at a
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b eq
      exact congrArg Prod.fst eq
    · ext p
      change (∃ m : ℤ, (m, -m) = p) ↔ (p.1 + p.2, p.1 + p.2) = (0, 0)
      constructor
      · rintro ⟨m, rfl⟩
        simp
      · intro hp
        have hz := congrArg Prod.fst hp
        refine ⟨p.1, Prod.ext rfl ?_⟩
        change p.1 + p.2 = 0 at hz
        omega
    · ext p
      change (∃ q : ℤ × ℤ, (q.1 + q.2, q.1 + q.2) = p) ↔ p.1 - p.2 = 0
      constructor
      · rintro ⟨q, rfl⟩
        exact sub_self _
      · intro hp
        refine ⟨(p.1, 0), Prod.ext (add_zero _) ?_⟩
        change p.1 + 0 = p.2
        omega
    · intro z
      exact ⟨(z, 0), sub_zero z⟩
    · intro injective
      have eq : p1Alpha (1, -1) = p1Alpha (0, 0) := rfl
      have hz : (1 : ℤ) = 0 := congrArg Prod.fst (injective eq)
      omega

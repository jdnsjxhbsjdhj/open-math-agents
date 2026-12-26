import OMAStatements.S_mo_449955

open OMA.S_mo_449955

namespace O269E

variable {k V0 V1 : Type} [Field k] [AddCommGroup V0] [Module k V0] [AddCommGroup V1]
  [Module k V1]

theorem a_neg (V : TwoTerm k V0 V1) (hV : IsLInf V) (x : V0) (h : V1) :
    V.a x (-h) = - V.a x h := by
  have := hV.2.2.2.2.2.1 (-1) x h
  simpa using this

theorem a_add (V : TwoTerm k V0 V1) (hV : IsLInf V) (x : V0) (h h' : V1) :
    V.a x (h + h') = V.a x h + V.a x h' := hV.2.2.2.2.1 x h h'

theorem a_zero (V : TwoTerm k V0 V1) (hV : IsLInf V) (x : V0) : V.a x 0 = 0 := by
  have := a_add V hV x 0 0
  simp only [add_zero] at this
  simpa using this

theorem part1 (V : TwoTerm k V0 V1) (hV : IsLInf V) (ω : V0 →ₗ[k] V0 →ₗ[k] V1)
    (hω : ∀ x y, ω x y = - ω y x) :
    IsHom (twist V ω) V LinearMap.id LinearMap.id (fun x y => ω x y) ∧
    IsHom V (twist V ω) LinearMap.id LinearMap.id (fun x y => - ω x y) := by
  refine ⟨⟨fun h => rfl, hω, fun x y z => by simp, fun c x y => by simp, ?_, ?_, ?_⟩,
    ⟨fun h => rfl, fun x y => by rw [neg_neg, hω y x], fun x y z => by simp; abel,
      fun c x y => by simp, ?_, ?_, ?_⟩⟩
  · intro x y
    simp only [twist, LinearMap.id_coe, id_eq]
    abel
  · intro x h
    simp only [twist, LinearMap.id_coe, id_eq]
    abel
  · intro x y z
    simp only [twist, LinearMap.id_coe, id_eq]
    abel
  · intro x y
    simp only [twist, LinearMap.id_coe, id_eq, map_neg]
    abel
  · intro x h
    simp only [twist, LinearMap.id_coe, id_eq]
    abel
  · intro x y z
    simp only [twist, LinearMap.id_coe, id_eq, map_neg, map_add, LinearMap.add_apply,
      LinearMap.neg_apply, a_neg V hV, a_add V hV]
    rw [hω y (V.d (ω x z)), hω z (V.d (ω x y))]
    abel

theorem part2 (V : TwoTerm k V0 V1) (hV : IsLInf V) (ω ω' : V0 →ₗ[k] V0 →ₗ[k] V1)
    (hω : ∀ x y, ω x y = - ω y x) :
    twist V 0 = V ∧ twist (twist V ω) ω' = twist V (ω + ω') := by
  have az := a_zero V hV
  have aa := a_add V hV
  constructor
  · obtain ⟨d, b, a, l3⟩ := V
    simp only [twist, TwoTerm.mk.injEq] at az aa ⊢
    refine ⟨trivial, ?_, ?_, ?_⟩
    · funext x y; simp
    · funext x h; simp
    · funext x y z; simp [az]
  · obtain ⟨d, b, a, l3⟩ := V
    simp only [twist, TwoTerm.mk.injEq] at az aa ⊢
    refine ⟨trivial, ?_, ?_, ?_⟩
    · funext x y; simp only [LinearMap.add_apply, map_add]; abel
    · funext x h; simp only [LinearMap.add_apply]; abel
    · funext x y z
      simp only [LinearMap.add_apply, map_add, aa]
      rw [hω y (d (ω' x z)), hω z (d (ω' x y))]
      abel

end O269E

open O269E in
theorem OMA.solution : type_of% @OMA.S_mo_449955.main := by
  refine ⟨fun k V0 V1 _ _ _ _ _ V ω hω hV => ?_, fun k V0 V1 _ _ _ _ _ V ω ω' hω hV =>
    part2 V hV ω ω' hω, fun k _ => ?_⟩
  · obtain ⟨h1, h2⟩ := part1 V hV ω hω
    exact ⟨h1, h2, fun x y => neg_add_cancel _⟩
  · have hne : (twist (abelian k) (det2 k)).b (1, 0) (0, 1) ≠ 0 := by
      simp [twist, abelian, det2]
    refine ⟨?_, ?_, fun x y => rfl, hne, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> simp [abelian]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> (try refine ⟨?_, ?_⟩) <;> (try ext) <;> simp [twist, abelian, det2] <;> ring
    · rintro ⟨f0, f1, hinj, hh⟩
      have e := hh.2.2.2.2.1 (1, 0) (0, 1)
      simp only [abelian, map_zero, sub_zero] at e
      exact hne (hinj (by rw [map_zero]; exact e.symm))
    · rintro ⟨f0, f1, hsurj, hh⟩
      obtain ⟨x, hx⟩ := hsurj (1, 0)
      obtain ⟨y, hy⟩ := hsurj (0, 1)
      have e := hh.2.2.2.2.1 x y
      simp only [abelian, map_zero, zero_sub, hx, hy] at e
      exact hne (neg_eq_zero.1 e.symm)

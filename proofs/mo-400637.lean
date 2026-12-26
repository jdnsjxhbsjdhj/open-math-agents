import OMAStatements.S_mo_400637

namespace OMA.S_mo_400637.Sol2

open OMA.S_mo_400637

theorem prim_n1 (n : ℤ) : IsPrimitive (n, 1) := ⟨by simp, Or.inl one_pos⟩

theorem prim_10 : IsPrimitive ((1 : ℤ), (0 : ℤ)) := ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩

theorem h10 : p1Height ((1 : ℤ), (0 : ℤ)) = 1 := by simp [p1Height]

theorem h_ge (p : ℤ × ℤ) (hp : IsPrimitive p) : 1 ≤ p1Height p := by
  unfold p1Height
  rcases hp.2 with h | ⟨_, h⟩
  · have : 1 ≤ p.2.natAbs := by omega
    exact le_trans this (le_max_right _ _)
  · rw [h]; simp

theorem fin_B (B : ℕ) : {p : ℤ × ℤ | IsPrimitive p ∧ p1Height p ≤ B}.Finite := by
  refine ((Set.finite_Icc (-(B:ℤ)) B).prod (Set.finite_Icc (-(B:ℤ)) B)).subset ?_
  rintro ⟨x, y⟩ ⟨_, h⟩
  simp only [p1Height, max_le_iff] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

end OMA.S_mo_400637.Sol2

open OMA.S_mo_400637 OMA.S_mo_400637.Sol2

theorem OMA.solution : type_of% @OMA.S_mo_400637.main := by
  refine ⟨h_ge, fin_B, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · rintro ⟨ha, hb⟩ B
      refine ((fin_B B).prod (fin_B B)).subset ?_
      rintro ⟨p, q⟩ ⟨hp, hq, h⟩
      have h1 := h_ge p hp
      have h2 := h_ge q hq
      simp only [bidegHeight] at h
      have e1 : p1Height p ≤ p1Height p ^ a := Nat.le_self_pow (by omega) _
      have e2 : p1Height q ≤ p1Height q ^ b := Nat.le_self_pow (by omega) _
      have f1 : 1 ≤ p1Height q ^ b := Nat.one_le_pow _ _ (by omega)
      have f2 : 1 ≤ p1Height p ^ a := Nat.one_le_pow _ _ (by omega)
      refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩⟩
      · nlinarith
      · nlinarith
    · intro h
      by_contra hab
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        apply Set.not_infinite.mpr (h 1)
        refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (((n, 1) : ℤ × ℤ), ((1 : ℤ), (0 : ℤ)))) ?_ ?_
        · intro m n hmn; simpa using hmn
        · intro n; exact ⟨prim_n1 n, prim_10, by simp [bidegHeight, h10]⟩
      · have hb : b = 0 := by omega
        subst hb
        apply Set.not_infinite.mpr (h 1)
        refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (((1 : ℤ), (0 : ℤ)), ((n, 1) : ℤ × ℤ))) ?_ ?_
        · intro m n hmn; simpa using hmn
        · intro n; exact ⟨prim_10, prim_n1 n, by simp [bidegHeight, h10]⟩
  · intro a
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (((1 : ℤ), (0 : ℤ)), ((n, 1) : ℤ × ℤ))) ?_ ?_
    · intro m n hmn; simpa using hmn
    · intro n; exact ⟨prim_10, prim_n1 n, by simp [bidegHeight, h10]⟩
  · intro b
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (((n, 1) : ℤ × ℤ), ((1 : ℤ), (0 : ℤ)))) ?_ ?_
    · intro m n hmn; simpa using hmn
    · intro n; exact ⟨prim_n1 n, prim_10, by simp [bidegHeight, h10]⟩

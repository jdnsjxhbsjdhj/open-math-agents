import OMAStatements.S_mo_373158

-- Credit: @yhay81

namespace OMA.P373158

theorem int_jacobson : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    ext x
    rw [Ideal.mem_jacobson_bot, Ideal.mem_bot]
    constructor
    · intro hx
      by_contra hx0
      have hu := hx x
      rw [Int.isUnit_iff] at hu
      have hpos : 0 < x * x := mul_self_pos.2 hx0
      rcases hu with h1 | h1 <;> nlinarith
    · rintro rfl y
      simp
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

end OMA.P373158

open OMA.P373158 in
theorem OMA.solution : type_of% @OMA.S_mo_373158.main := by
  intro K _ hfg
  classical
  obtain ⟨S, hS⟩ := (Group.fg_iff_monoid_fg.1 hfg).fg_top
  have key : ∀ u : Kˣ, u ∈ Submonoid.closure (S : Set Kˣ) →
      (u : K) ∈ Algebra.adjoin ℤ (↑(S.image (fun v : Kˣ => (v : K))) : Set K) := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem y hy =>
      apply Algebra.subset_adjoin
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨y, hy, rfl⟩
    | one => simp [Subalgebra.one_mem]
    | mul a b _ _ ha hb => simpa using Subalgebra.mul_mem _ ha hb
  have hft : Algebra.FiniteType ℤ K := by
    refine ⟨⟨S.image (fun v : Kˣ => (v : K)), ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact Subalgebra.zero_mem _
    · have hu : Units.mk0 x hx ∈ Submonoid.closure (S : Set Kˣ) := by rw [hS]; trivial
      simpa using key _ hu
  have := int_jacobson
  have hfin : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hint : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℤ, n ≠ 0 ∧ (n : K) = 0 := by
    by_contra hcon
    exact Int.not_isField (isField_of_isIntegral_of_isField (S := K)
      ((injective_iff_map_eq_zero _).2 fun m h => by_contra fun hm => hcon ⟨m, hm, by simpa using h⟩)
      (Field.toIsField K))
  have hfg' : AddGroup.FG K := Module.Finite.iff_addGroup_fg.1 hfin
  exact AddCommGroup.finite_of_fg_isAddTorsion K fun x =>
    isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn0, by rw [zsmul_eq_mul, hn, zero_mul]⟩

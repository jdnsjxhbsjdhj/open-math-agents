import OMAStatements.S_mo_422360

open OMA.S_mo_422360 Polynomial

namespace OMA.P422360

theorem root_fixed (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] (f : ZMod l →+* Ω) (p : (ZMod l)[X])
    (hp : p.Monic) (μ : Ω) (h : Polynomial.eval₂ f μ p = 0) : ∃ m : ℕ, 0 < m ∧ μ ^ (l ^ m) = μ := by
  letI : Algebra (ZMod l) Ω := f.toAlgebra
  have hint : IsIntegral (ZMod l) μ := ⟨p, hp, h⟩
  haveI : FiniteDimensional (ZMod l) (IntermediateField.adjoin (ZMod l) {μ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod l) {μ}) := Module.finite_of_finite (ZMod l)
  haveI : Fintype (IntermediateField.adjoin (ZMod l) {μ}) := Fintype.ofFinite _
  have hmem : μ ∈ IntermediateField.adjoin (ZMod l) {μ} := IntermediateField.mem_adjoin_simple_self (ZMod l) μ
  have h1 := FiniteField.pow_card (⟨μ, hmem⟩ : IntermediateField.adjoin (ZMod l) {μ})
  rw [Module.card_eq_pow_finrank (K := ZMod l), ZMod.card] at h1
  refine ⟨Module.finrank (ZMod l) (IntermediateField.adjoin (ZMod l) {μ}), Module.finrank_pos, ?_⟩
  have h2 := congrArg (fun x : IntermediateField.adjoin (ZMod l) {μ} => (x : Ω)) h1
  simpa using h2

theorem laurent_fixed (l : ℕ) [Fact l.Prime] (m : ℕ) (hm : 0 < m) (μ : LaurentSeries (ZMod l))
    (h : μ ^ (l ^ m) = μ) : ∃ c : ZMod l, μ = HahnSeries.C c := by
  haveI : CharP (LaurentSeries (ZMod l)) l :=
    charP_of_injective_ringHom (f := (HahnSeries.C : ZMod l →+* LaurentSeries (ZMod l))) HahnSeries.C_injective l
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hN : 2 ≤ l ^ m := le_trans hl (Nat.le_self_pow hm.ne' l)
  have ord0 : ∀ ν : LaurentSeries (ZMod l), ν ^ (l ^ m) = ν → ν.order = 0 := by
    intro ν hν
    have h1 := congrArg HahnSeries.order hν
    rw [HahnSeries.order_pow, nsmul_eq_mul] at h1
    have h2 : (2 : ℤ) ≤ ((l ^ m : ℕ) : ℤ) := by exact_mod_cast hN
    have h3 : (((l ^ m : ℕ) : ℤ) - 1) * ν.order = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exfalso; linarith
    · exact h4
  refine ⟨μ.coeff 0, ?_⟩
  by_contra hne
  have hν0 : μ - HahnSeries.C (μ.coeff 0) ≠ 0 := sub_ne_zero.2 hne
  have hC : (HahnSeries.C (μ.coeff 0) : LaurentSeries (ZMod l)) ^ (l ^ m) = HahnSeries.C (μ.coeff 0) := by
    rw [← map_pow, ZMod.pow_card_pow]
  have hν : (μ - HahnSeries.C (μ.coeff 0)) ^ (l ^ m) = μ - HahnSeries.C (μ.coeff 0) := by
    rw [sub_pow_char_pow, h, hC]
  have ho := ord0 _ hν
  have h5 : (μ - HahnSeries.C (μ.coeff 0)).coeff (μ - HahnSeries.C (μ.coeff 0)).order ≠ 0 :=
    fun h6 => hν0 (HahnSeries.coeff_order_eq_zero.1 h6)
  rw [ho] at h5
  apply h5
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]

theorem part2 (l : ℕ) [Fact l.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod l))
    (Ω : Type) [Field Ω] [Algebra (LaurentSeries (ZMod l)) Ω] (μ : Ω)
    (h : ((extend A).charpoly.map (algebraMap (LaurentSeries (ZMod l)) Ω)).IsRoot μ) :
    ∃ m : ℕ, 0 < m ∧ μ ^ (l ^ m) = μ := by
  have h1 : Polynomial.eval μ ((A.charpoly.map (algebraMap (ZMod l) (LaurentSeries (ZMod l)))).map
      (algebraMap (LaurentSeries (ZMod l)) Ω)) = 0 := by
    rw [← Matrix.charpoly_map]; exact h
  rw [Polynomial.map_map, Polynomial.eval_map] at h1
  exact root_fixed l Ω _ A.charpoly (Matrix.charpoly_monic A) μ h1

theorem part3 (l : ℕ) [Fact l.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod l))
    (μ : LaurentSeries (ZMod l)) (h : (extend A).charpoly.IsRoot μ) :
    ∃ c : ZMod l, A.charpoly.IsRoot c ∧ μ = algebraMap (ZMod l) (LaurentSeries (ZMod l)) c := by
  have h1 : Polynomial.eval μ (A.charpoly.map (algebraMap (ZMod l) (LaurentSeries (ZMod l)))) = 0 := by
    rw [← Matrix.charpoly_map]; exact h
  rw [Polynomial.eval_map] at h1
  obtain ⟨m, hm, hfix⟩ := root_fixed l _ _ A.charpoly (Matrix.charpoly_monic A) μ h1
  obtain ⟨c, hc⟩ := laurent_fixed l m hm μ hfix
  have hc' : μ = algebraMap (ZMod l) (LaurentSeries (ZMod l)) c := by
    rw [hc]
    first
      | exact (LaurentSeries.algebraMap_apply (ZMod l) c).symm
      | exact (LaurentSeries.algebraMap_apply (K := ZMod l) c).symm
      | rfl
      | simp [RingHom.algebraMap_toAlgebra]
  refine ⟨c, ?_, hc'⟩
  rw [hc', Polynomial.eval₂_at_apply] at h1
  have h2 : Polynomial.eval c A.charpoly = 0 := by
    apply (algebraMap (ZMod l) (LaurentSeries (ZMod l))).injective
    rw [h1, map_zero]
  exact h2

theorem frobE_charpoly : frobE.charpoly = X ^ 2 - X + C 2 := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  have ht : frobE.trace = 1 := by simp [frobE, Matrix.trace_fin_two]
  have hd : frobE.det = -1 := by simp [frobE, Matrix.det_fin_two]
  rw [Matrix.charpoly_fin_two, ht, hd, h2]
  simp

theorem frobE_no_root : ∀ c : ZMod 3, ¬ frobE.charpoly.IsRoot c := by
  intro c
  rw [frobE_charpoly, Polynomial.IsRoot.def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C]
  revert c
  decide

end OMA.P422360

open OMA.P422360 in
theorem OMA.solution : type_of% @OMA.S_mo_422360.main := by
  refine ⟨?_, frobE_charpoly, ?_, by decide⟩
  · intro l _ n A
    exact ⟨Matrix.charpoly_map A _, fun Ω _ _ μ h => part2 l n A Ω μ h, fun μ h => part3 l n A μ h⟩
  · intro μ h
    obtain ⟨c, hc, -⟩ := part3 3 2 frobE μ h
    exact frobE_no_root c hc

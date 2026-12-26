import OMAStatements.S_mo_297936
import Mathlib

open scoped TensorProduct

namespace OMA_Helpers

theorem one {W O : Type} [CommRing W] [CommRing O] [Algebra W O] (p : W) (ϖ u : O) (e : ℕ)
    (hu : IsUnit u) (h : algebraMap W O p = u * ϖ ^ e) (a : ℕ) :
    Nonempty ((O ⊗[W] (W ⧸ Ideal.span {p ^ a})) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ (e * a)})) := by
  have hI : (Ideal.span {p ^ a}).map (algebraMap W O) = Ideal.span {ϖ ^ (e * a)} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, h, mul_pow, ← pow_mul]
    exact Ideal.span_singleton_mul_left_unit (hu.pow a) _
  exact ⟨((Algebra.TensorProduct.quotIdealMapEquivTensorQuot O
    (Ideal.span {p ^ a})).symm.toLinearEquiv).trans (Submodule.quotEquivOfEq _ _ hI)⟩

theorem two {W O : Type} [CommRing W] [CommRing O] [Algebra W O] (p : W) (ϖ u : O) (e : ℕ)
    (hu : IsUnit u) (h : algebraMap W O p = u * ϖ ^ e) (ι : Type) [Fintype ι] (a : ι → ℕ) :
    Nonempty ((O ⊗[W] (∀ i, W ⧸ Ideal.span {p ^ a i})) ≃ₗ[O]
      (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)})) := by
  classical
  exact ⟨(TensorProduct.piRight W O O (fun i => W ⧸ Ideal.span {p ^ a i})).trans
    (LinearEquiv.piCongrRight fun i => (one p ϖ u e hu h (a i)).some)⟩

theorem three {O : Type} [CommRing O] [IsDomain O] (ϖ : O) (e : ℕ)
    (h0 : ϖ ≠ 0) (h1 : ¬ IsUnit ϖ) (ι : Type) [Fintype ι] (a : ι → ℕ) (m : ℕ)
    (f : (O ⧸ Ideal.span {ϖ ^ m}) ≃ₗ[O] (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)})) : e ∣ m := by
  have kill : ∀ n k : ℕ, n ≤ k → ∀ x : O ⧸ Ideal.span {ϖ ^ n}, ϖ ^ k • x = 0 := by
    intro n k hnk x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (ϖ ^ k * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (pow_dvd_pow ϖ hnk).mul_right y
  have le : ∀ n k : ℕ, ϖ ^ k • (Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) 1) = 0 → n ≤ k := by
    intro n k h
    change Ideal.Quotient.mk _ (ϖ ^ k * 1) = 0 at h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_one] at h
    exact (pow_dvd_pow_iff h0 h1).1 h
  have lower : ∀ i, e * a i ≤ m := by
    intro i
    apply le
    have h : ϖ ^ m • (fun i => Ideal.Quotient.mk (Ideal.span {ϖ ^ (e * a i)}) 1) = 0 := by
      apply f.symm.injective
      rw [map_smul, map_zero]
      exact kill m m le_rfl _
    exact congrFun h i
  have upper : m ≤ e * Finset.univ.sup a := by
    apply le
    apply f.injective
    rw [map_smul, map_zero]
    funext i
    exact kill _ _ (Nat.mul_le_mul_left e (Finset.le_sup (Finset.mem_univ i))) _
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : m = 0 := by simpa using upper
    simp [this]
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty a
    rw [hi] at upper
    exact ⟨a i, le_antisymm upper (lower i)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_297936.main := by
  intro W O _ _ _ _ p ϖ u e hu h h0 h1
  have key : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ) (m : ℕ),
      Nonempty ((O ⧸ Ideal.span {ϖ ^ m}) ≃ₗ[O]
        (O ⊗[W] (∀ i, W ⧸ Ideal.span {p ^ a i}))) → e ∣ m := by
    rintro ι _ a m ⟨f⟩
    exact OMA_Helpers.three ϖ e h0 h1 ι a m
      (f.trans (OMA_Helpers.two p ϖ u e hu h ι a).some)
  refine ⟨OMA_Helpers.one p ϖ u e hu h, fun ι _ a => OMA_Helpers.two p ϖ u e hu h ι a, key, ?_⟩
  intro q hq he ι _ a
  refine ⟨fun f => ?_⟩
  have h2 := Nat.le_of_dvd (by omega) (key ι a q ⟨f⟩)
  rw [he] at h2
  nlinarith

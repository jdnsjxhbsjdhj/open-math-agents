import OMAStatements.S_mo_288943
import Mathlib

open AlgebraicGeometry TensorProduct

namespace OMA_Helpers
open OMA.S_mo_288943

theorem no_pair {A B : Type} [AddCommGroup A] [AddCommGroup B] (a : A) (ha : a ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (h : n • a = 0) (p : A →ₗ[ℤ] B →ₗ[ℤ] ℤ) :
    ¬ Function.Injective p ∧ ¬ p.IsPerfPair := by
  have key : ¬ Function.Injective p := by
    intro hp
    apply ha
    apply hp
    rw [map_zero]
    ext b
    have h1 : n • (p a b) = 0 := by
      rw [← LinearMap.smul_apply, ← map_nsmul, h]
      simp
    simpa [hn] using h1
  exact ⟨key, fun hp => key hp.bijective_left.injective⟩

theorem not_inj {k : Type} [Field k] {M : Type} [AddCommGroup M] (a b : kˣ)
    (hab : (a : k) + b = 1) (f : UnitsSquare k →+ M)
    (hf : f (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) ≠ 0) :
    ¬ Function.Injective (QuotientAddGroup.mk : UnitsSquare k → MilnorK2 k) := by
  intro h
  apply hf
  have : Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b = (0 : UnitsSquare k) := by
    apply h
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨a, b, hab, rfl⟩)
  rw [this, map_zero]

/-- 2-adic valuation on units. -/
noncomputable def val2 : Additive ℚˣ →+ ℤ where
  toFun a := padicValRat 2 (a.toMul : ℚ)
  map_zero' := by simp
  map_add' a b := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simp [padicValRat.mul]

end OMA_Helpers

open OMA.S_mo_288943 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_288943.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X x hx B _ p
    refine no_pair (Additive.ofMul (-1 : Γ(X, ⊤)ˣ)) ?_ 2 two_ne_zero ?_ p
    · intro h
      have h1 : (-1 : Γ(X, ⊤)ˣ) = 1 := h
      have h2 : (-1 : Γ(X, ⊤)) = 1 := by simpa using congrArg Units.val h1
      have h3 := congrArg (X.Γevaluation x).hom h2
      rw [map_neg, map_one] at h3
      apply hx
      rw [← one_add_one_eq_two]
      nth_rewrite 1 [← h3]
      exact neg_add_cancel _
    · rw [← ofMul_pow]; simp
  · intro R _ _ c hc hfin B _ p
    refine no_pair (Additive.ofMul c) hc (orderOf c) hfin.orderOf_pos.ne' ?_ p
    rw [← ofMul_pow, pow_orderOf_eq_one]; rfl
  · refine not_inj (M := Additive ℚˣ) (Units.mk0 2 two_ne_zero) (-1) (by norm_num)
      (TensorProduct.lift ((LinearMap.lsmul ℤ (Additive ℚˣ)).comp
        val2.toIntLinearMap)).toAddMonoidHom ?_
    have h2 : val2 (Additive.ofMul (Units.mk0 2 two_ne_zero)) = 1 := by
      have := padicValRat.self (p := 2) (by norm_num)
      simpa [val2] using this
    change val2 (Additive.ofMul (Units.mk0 2 two_ne_zero)) • Additive.ofMul (-1 : ℚˣ) ≠ 0
    rw [h2, one_smul]
    intro h
    have h1 : (-1 : ℚˣ) = 1 := h
    have := congrArg Units.val h1
    norm_num at this
  · intro k _ _ hk
    have hn : 1 < Nat.card (Additive kˣ) := by
      have := Nat.card_units k
      change 1 < Nat.card kˣ
      omega
    haveI : Fact (1 < Nat.card (Additive kˣ)) := ⟨hn⟩
    let φ : Additive kˣ ≃+ ZMod (Nat.card (Additive kˣ)) :=
      (zmodAddCyclicAddEquiv (G := Additive kˣ) inferInstance).symm
    obtain ⟨g, hg⟩ := φ.surjective 1
    have hg1 : ((g.toMul : kˣ) : k) ≠ 1 := by
      intro h
      have h0 : g = 0 := Units.ext h
      rw [h0, map_zero] at hg
      exact zero_ne_one hg
    refine not_inj g.toMul (Units.mk0 (1 - (g.toMul : k)) (sub_ne_zero.2 hg1.symm)) (by simp)
      (TensorProduct.lift ((LinearMap.mul ℤ (ZMod (Nat.card (Additive kˣ)))).compl₁₂
        φ.toAddMonoidHom.toIntLinearMap φ.toAddMonoidHom.toIntLinearMap)).toAddMonoidHom ?_
    change φ g * φ (Additive.ofMul (Units.mk0 (1 - (g.toMul : k)) (sub_ne_zero.2 hg1.symm))) ≠ 0
    rw [hg, one_mul]
    intro h
    have h1 := (map_eq_zero_iff φ φ.injective).1 h
    have h2 := congrArg Units.val
      (show Units.mk0 (1 - (g.toMul : k)) (sub_ne_zero.2 hg1.symm) = 1 from h1)
    simp at h2

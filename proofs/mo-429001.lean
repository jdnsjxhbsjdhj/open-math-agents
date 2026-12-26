import OMAStatements.S_mo_429001
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_429001

theorem noeth {R : Type*} [Ring R] (A : ℤ → AddSubgroup R) (d : ℕ)
    (h : IsPeriodicFiniteGradedComm A d) : IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ := by
  obtain ⟨u, hu, hu'⟩ := h.period_unit
  have hd := h.pos_d
  have hv : ((u * u : Rˣ) : R) ∈ A (2 * d) := by
    have := h.graded_mul hu hu
    rw [← two_mul] at this
    simpa using this
  have hw : (((u * u)⁻¹ : Rˣ) : R) ∈ A (-(2 * d)) := by
    have := h.graded_mul hu' hu'
    rw [show (-(d : ℤ) + -(d : ℤ)) = -(2 * d) by ring] at this
    simpa using this
  generalize u * u = v at hv hw
  have cent : ∀ (k : ℤ) (x : R), x ∈ A (2 * k) → x ∈ Subring.center R := by
    intro k x hx
    rw [Subring.mem_center_iff]
    intro g
    have hg : g ∈ ⨆ n : ℤ, A n := by rw [h.graded_span]; trivial
    induction hg using AddSubgroup.iSup_induction' with
    | hp i y hy =>
      have h1 := h.graded_comm hx hy
      have h2 : Even (2 * k * i).natAbs := by
        rw [Int.natAbs_even, mul_assoc]; exact even_two_mul _
      rw [h2.neg_one_pow, one_smul] at h1
      exact h1.symm
    | h1 => simp
    | hadd y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  have cv := cent d _ hv
  have cw := cent (-d) (v⁻¹ : Rˣ) (by rw [mul_neg]; exact hw)
  let φ : MvPolynomial (Fin 2) ℤ →+* R := (Subring.center R).subtype.comp
    (MvPolynomial.aeval (R := ℤ) ![(⟨_, cv⟩ : Subring.center R), ⟨_, cw⟩]).toRingHom
  letI : Algebra (MvPolynomial (Fin 2) ℤ) R := φ.toAlgebra' (fun c x =>
    ((Subring.mem_center_iff.1 (Subtype.property _)) x).symm)
  have e0 : ∀ x : R, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) • x = v * x := by
    intro x
    change φ _ * x = _
    simp [φ]
  have e1 : ∀ x : R, (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) • x = (v⁻¹ : Rˣ) * x := by
    intro x
    change φ _ * x = _
    simp [φ]
  let S : Set R := ⋃ n ∈ Set.Ico (0 : ℤ) (2 * d), (A n : Set R)
  have hS : S.Finite := (Set.finite_Ico _ _).biUnion (fun n _ => by
    haveI := h.deg_finite n
    exact Set.toFinite (A n : Set R))
  let M := Submodule.span (MvPolynomial (Fin 2) ℤ) S
  have key : ∀ m : ℤ, 0 ≤ m → m < 2 * d → ∀ k : ℤ, ∀ a ∈ A (m + 2 * d * k), a ∈ M := by
    intro m h0 h1 k
    induction k using Int.induction_on with
    | zero =>
      intro a ha
      rw [mul_zero, add_zero] at ha
      exact Submodule.subset_span (Set.mem_biUnion (Set.mem_Ico.2 ⟨h0, h1⟩) ha)
    | succ k ih =>
      intro a ha
      have := h.graded_mul hw ha
      rw [show -(2 * (d : ℤ)) + (m + 2 * d * (k + 1)) = m + 2 * d * k by ring] at this
      have := M.smul_mem (MvPolynomial.X 0) (ih _ this)
      rwa [e0, Units.mul_inv_cancel_left] at this
    | pred k ih =>
      intro a ha
      have := h.graded_mul hv ha
      rw [show (2 * (d : ℤ)) + (m + 2 * d * (-k - 1)) = m + 2 * d * (-k) by ring] at this
      have := M.smul_mem (MvPolynomial.X 1) (ih _ this)
      rwa [e1, Units.inv_mul_cancel_left] at this
  have top : M = ⊤ := by
    have : (⨆ n : ℤ, A n) ≤ M.toAddSubgroup := iSup_le (fun n a ha => by
      refine key (n % (2 * d)) (Int.emod_nonneg _ (by omega))
        (Int.emod_lt_of_pos _ (by omega)) (n / (2 * d)) a ?_
      rwa [Int.emod_add_mul_ediv])
    rw [h.graded_span] at this
    exact eq_top_iff.2 (fun x _ => this (AddSubgroup.mem_top x))
  haveI : Module.Finite (MvPolynomial (Fin 2) ℤ) R := ⟨Submodule.fg_def.2 ⟨S, hS, top⟩⟩
  haveI : Module.Finite (MvPolynomial (Fin 2) ℤ) Rᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv (MvPolynomial (Fin 2) ℤ))
  exact ⟨isNoetherian_of_tower (MvPolynomial (Fin 2) ℤ) inferInstance,
    isNoetherian_of_tower (MvPolynomial (Fin 2) ℤ) inferInstance⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_429001.main := by
  refine ⟨?_, ?_, fun A d h => OMA_Helpers.noeth A d h⟩
  · intro A B C f g hf hg hfg hA hC
    have hcard : ∀ n, Nat.card (B.G n) = Nat.card (A.G n) * Nat.card (C.G n) := by
      intro n
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (g n).ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (g n) (hg n)).toEquiv,
        hfg n, ← Nat.card_congr (AddMonoidHom.ofInjective (hf n)).toEquiv, mul_comm]
    refine ⟨fun n => ?_, hcard⟩
    haveI := hA n
    haveI := hC n
    apply Nat.finite_of_card_ne_zero
    rw [hcard n]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  · intro d A B i r pB hri hc hB
    refine ⟨fun n => ?_, ⟨⟨fun n => ?_⟩⟩⟩
    · haveI := hB n
      exact Finite.of_injective (i n) (Function.LeftInverse.injective (hri n))
    · refine
        { toFun := fun a => r (n + d) (pB.shift n (i n a))
          invFun := fun a => r n ((pB.shift n).symm (i (n + d) a))
          left_inv := fun a => ?_
          right_inv := fun a => ?_
          map_add' := fun a b => by simp only [map_add] }
      · have := hc n (i n a)
        rw [hri] at this
        change r n ((pB.shift n).symm (i (n + d) (r (n + d) (pB.shift n (i n a))))) = a
        rw [← this, AddEquiv.symm_apply_apply, hri]
      · change r (n + d) (pB.shift n (i n (r n ((pB.shift n).symm (i (n + d) a))))) = a
        rw [hc, AddEquiv.apply_symm_apply, hri, hri]

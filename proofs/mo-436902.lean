import OMAStatements.S_mo_436902
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_436902.main := by
  intro K _ _ M _ _ _ D hD
  have hD0 : D 0 = 0 := by simpa using hD 0 0
  have hstab : ∀ (q : K[X]) (m : M), q ≠ 0 → q • m = 0 → ∃ r : K[X], r ≠ 0 ∧ r • D m = 0 := by
    intro q m hq h
    refine ⟨q * q, mul_ne_zero hq hq, ?_⟩
    have h1 := hD q m
    rw [h, hD0] at h1
    have h2 : q • (derivative q • m + q • D m) = 0 := by rw [← h1, smul_zero]
    rw [smul_add, smul_comm q (derivative q) m, h, smul_zero, zero_add] at h2
    rw [mul_smul, h2]
  have key : ∀ (n : ℕ) (p : K[X]), p.natDegree = n → p ≠ 0 →
      (∀ (q : K[X]) (m : M), q ≠ 0 → q • m = 0 → p • m = 0) →
      ∀ (q : K[X]) (m : M), q ≠ 0 → q • m = 0 → m = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hpn hp hann
      by_cases hd : p.natDegree = 0
      · intro q m hq h
        obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd
        have hc : c ≠ 0 := by rintro rfl; simp at hp
        have h1 := hann q m hq h
        have h2 : (C c⁻¹ : K[X]) • ((C c : K[X]) • m) = 0 := by rw [h1, smul_zero]
        rwa [← mul_smul, ← C_mul, inv_mul_cancel₀ hc, C_1, one_smul] at h2
      · refine ih _ (hpn ▸ natDegree_derivative_lt hd) (derivative p) rfl ?_ ?_
        · intro h0
          exact hd (natDegree_eq_zero_of_derivative_eq_zero h0)
        · intro q m hq h
          obtain ⟨r, hr, hr'⟩ := hstab q m hq h
          have h1 := hD p m
          rw [hann q m hq h, hD0, hann r (D m) hr hr', add_zero] at h1
          exact h1.symm
  have tf : ∀ (p : K[X]) (m : M), p ≠ 0 → p • m = 0 → m = 0 := by
    obtain ⟨p, hp1, hp2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
      (Submodule.torsion_isTorsion (R := K[X]) (M := M))
    refine key _ p rfl (nonZeroDivisors.ne_zero hp2) ?_
    intro q m hq h
    have hm : m ∈ Submodule.torsion K[X] M :=
      ⟨⟨q, mem_nonZeroDivisors_of_ne_zero hq⟩, h⟩
    have := Submodule.mem_annihilator.mp hp1 ⟨m, hm⟩ trivial
    exact congrArg Subtype.val this
  refine ⟨tf, ?_⟩
  haveI : Module.IsTorsionFree K[X] M := by
    refine ⟨fun r hr a b hab => ?_⟩
    have h : r • (a - b) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp (tf r _ hr.ne_zero h)
  exact Module.free_of_finite_type_torsion_free'

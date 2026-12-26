import OMAStatements.S_mo_159439
import Mathlib

open OMA.S_mo_159439

theorem OMA.solution : type_of% @OMA.S_mo_159439.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Chain complex range ≤ ker and homology vanishing iff every cycle bounds
    intro R C3 C2 C1 _ _ _ _ _ _ _ d3 d2 hcomp
    have hle : LinearMap.range d3 ≤ LinearMap.ker d2 := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact DFunLike.congr_fun hcomp x
    refine ⟨hle, ?_⟩
    constructor
    · intro hsub z hz
      have hq : (Submodule.Quotient.mk ⟨z, hz⟩ :
          (LinearMap.ker d2) ⧸ ((LinearMap.range d3).comap (LinearMap.ker d2).subtype)) = 0 :=
        Subsingleton.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at hq
      exact hq
    · intro hall
      refine ⟨fun a b => ?_⟩
      obtain ⟨⟨z₁, hz₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨⟨z₂, hz₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have h1 : (Submodule.Quotient.mk ⟨z₁, hz₁⟩ :
          (LinearMap.ker d2) ⧸ ((LinearMap.range d3).comap (LinearMap.ker d2).subtype)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hall z₁ hz₁)
      have h2 : (Submodule.Quotient.mk ⟨z₂, hz₂⟩ :
          (LinearMap.ker d2) ⧸ ((LinearMap.range d3).comap (LinearMap.ker d2).subtype)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hall z₂ hz₂)
      exact h1.trans h2.symm
  · -- (2) Normal-surface cone closure under N-scaling
    intro m n A Q x c ⟨hnn, hmul, hquad⟩
    refine ⟨fun j => mul_nonneg (Int.natCast_nonneg c) (hnn j), ?_, ?_⟩
    · ext r
      have hr := congrFun hmul r
      change (∑ j : Fin n, A r j * ((c : ℤ) * x j)) = 0
      have hfact : (∑ j : Fin n, A r j * ((c : ℤ) * x j)) =
          (c : ℤ) * ∑ j : Fin n, A r j * x j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfact, show (∑ j : Fin n, A r j * x j) = 0 from hr, mul_zero]
    · intro p hp
      calc (c : ℤ) * x p.1 * ((c : ℤ) * x p.2)
          = (c : ℤ) ^ 2 * (x p.1 * x p.2) := by ring
        _ = 0 := by rw [hquad p hp, mul_zero]
  · -- (3) Vertex-link solution satisfies balanced matching equations
    intro m nt nq A hbal
    ext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mul_one, mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply]
    exact hbal r
  · -- (4) Kneser smoothing regularity vs double-curve singularity
    intro ε x y
    refine ⟨fun hε hxy h0 => ?_, ⟨by norm_num, rfl⟩⟩
    have hy : y = 0 := congrArg Prod.fst h0
    rw [hy, mul_zero] at hxy
    linarith

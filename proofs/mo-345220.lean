import OMAStatements.S_mo_345220
import Mathlib

-- Problem: mo-345220
-- Upstream: https://mathoverflow.net/questions/345220
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial OMA.S_mo_345220

namespace OMA.Aux_mo_345220

lemma line (k : Type) [Field k] (A : Type) [CommRing A] [Algebra (Polynomial k) A]
    (a c : A) :
    IsInvariantLine k A a c ↔
      a = -(algebraMap (Polynomial k) A X * c) ∧
      algebraMap (Polynomial k) A X * (c * (1 - c)) = 0 := by
  simp [IsInvariantLine, xOp, yOp, Prod.smul_mk]
  constructor
  · rintro ⟨⟨_, hc⟩, ha⟩
    constructor
    · linear_combination ha
    · linear_combination -hc - c * ha
  · rintro ⟨rfl, h⟩
    refine ⟨⟨?_, ?_⟩, by ring⟩
    · linear_combination algebraMap (Polynomial k) A X * h
    · linear_combination -h

end OMA.Aux_mo_345220

open OMA.Aux_mo_345220

theorem OMA.solution : type_of% @OMA.S_mo_345220.main := by
  intro k _
  refine ⟨fun v => by simp [xOp, yOp, Prod.smul_mk], ?_, ?_⟩
  · let p : Polynomial (Polynomial k) := C X * (X * (1 - X))
    let B := AdjoinRoot p
    let z := AdjoinRoot.root p
    let t := algebraMap (Polynomial k) B X
    have hz : t * (z * (1 - z)) = 0 := by
      have h : aeval z p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simpa only [p, map_mul, map_sub, map_one, aeval_C, aeval_X] using h
    refine ⟨B, inferInstance, inferInstance, (-(t * z), z), (line k B _ _).mpr ⟨rfl, hz⟩, ?_, ?_⟩
    · intro A _ _ a c h
      obtain ⟨rfl, hc⟩ := (line k A a c).mp h
      have he : aeval c p = 0 := by
        simpa only [p, map_mul, map_sub, map_one, aeval_C, aeval_X] using hc
      let f := AdjoinRoot.liftAlgHom p (Algebra.ofId (Polynomial k) A) c he
      have hf : f z = c := AdjoinRoot.liftAlgHom_root ..
      refine ⟨f, ⟨?_, hf⟩, fun g hg => AdjoinRoot.algHom_ext (hg.2.trans hf.symm)⟩
      change f (-(t * z)) = _
      rw [map_neg, map_mul, hf, show f t = _ from f.commutes X]
    · intro flat
      have hs : (X : Polynomial k) • (z * (1 - z)) = 0 := by
        rw [Algebra.smul_def]
        exact hz
      have h := (smul_eq_zero.mp hs).resolve_left X_ne_zero
      let e : Polynomial k →+* Polynomial k := C.comp (evalRingHom 0)
      have he : p.eval₂ e X = 0 := by simp [p, e]
      have hh := congrArg (AdjoinRoot.lift e X he) h
      simp only [map_mul, map_sub, map_one, map_zero, z, AdjoinRoot.lift_root] at hh
      exact (mul_ne_zero X_ne_zero (sub_ne_zero.mpr (by intro h1; simpa using congrArg (eval (0 : k)) h1))) hh
  · intro t
    let : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
    have ht : algebraMap (Polynomial k) k X = t := aeval_X t
    constructor
    · intro h c
      simp [line, ht, h]
    · intro h a c
      rw [line, ht]
      simp only [mul_eq_zero, h, false_or, sub_eq_zero]
      grind

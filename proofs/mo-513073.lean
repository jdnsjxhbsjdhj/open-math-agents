import OMAStatements.S_mo_513073
import Mathlib

open OMA.S_mo_513073

theorem OMA.solution : type_of% @OMA.S_mo_513073.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k M I _ _ _ N _ _ W
    rw [LinearMap.ker_pi]
  · intro k M I A _ _ _ N _ _ Q _ _ W R hker hrec
    have hmem : ∀ m : M, LinearMap.pi W m ∈ ⨅ α, LinearMap.ker (R α) := by
      intro m
      rw [Submodule.mem_iInf]
      intro α
      exact hrec α m
    let e : M →ₗ[k] ↥(⨅ α, LinearMap.ker (R α)) :=
      (LinearMap.pi W).codRestrict (⨅ α, LinearMap.ker (R α)) hmem
    refine ⟨e, ?_⟩
    intro x y hxy
    have h1 : LinearMap.pi W x = LinearMap.pi W y := congrArg Subtype.val hxy
    have h2 : x - y ∈ LinearMap.ker (LinearMap.pi W) := by
      rw [LinearMap.mem_ker, map_sub, h1, sub_self]
    rw [hker, Submodule.mem_bot] at h2
    exact sub_eq_zero.mp h2
  · intro k _ _
    refine ⟨?_, ?_, ?_⟩
    · intro m
      simp [coeffFamily]
    · intro i
      fin_cases i
      · intro hbot
        dsimp at hbot
        have hm : ((0 : k), (1 : k)) ∈ LinearMap.ker (coeffFamily k 0) := by
          simp [coeffFamily]
        rw [hbot, Submodule.mem_bot] at hm
        have : (1 : k) = 0 := congrArg Prod.snd hm
        exact one_ne_zero this
      · intro hbot
        dsimp at hbot
        have hm : ((1 : k), (0 : k)) ∈ LinearMap.ker (coeffFamily k 1) := by
          simp [coeffFamily]
        rw [hbot, Submodule.mem_bot] at hm
        have : (1 : k) = 0 := congrArg Prod.fst hm
        exact one_ne_zero this
      · intro hbot
        dsimp at hbot
        have hm : ((1 : k), (-1 : k)) ∈ LinearMap.ker (coeffFamily k 2) := by
          simp [coeffFamily]
        rw [hbot, Submodule.mem_bot] at hm
        have : (1 : k) = 0 := congrArg Prod.fst hm
        exact one_ne_zero this
    · ext m
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hm
        have h0 := congrFun hm 0
        have h1 := congrFun hm 1
        simp [coeffFamily] at h0 h1
        exact Prod.ext h0 h1
      · intro hm
        subst hm
        simp

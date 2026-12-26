import OMAStatements.S_mo_413988
import Mathlib

open KaehlerDifferential

theorem OMA.solution : type_of% @OMA.S_mo_413988.main := by
  refine ⟨?_, ?_⟩
  · intro R A B _ _ _ _ _ _ _ ι ω hω
    set S : Submodule B Ω[B⁄R] := Submodule.span B (Set.range fun i => map R R A B (ω i))
    have hS_eq : S = LinearMap.range (mapBaseChange R A B) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨1 ⊗ₜ ω i, by simp [mapBaseChange_tmul]⟩
      · rintro _ ⟨x, rfl⟩
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
        | tmul b y =>
          rw [mapBaseChange_tmul]
          refine S.smul_mem b ?_
          have hy : y ∈ Submodule.span A (Set.range ω) := by rw [hω]; trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
          · simp
          · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
          · intro a u _ hu
            rw [map_smul, ← algebraMap_smul B a]
            exact S.smul_mem (algebraMap A B a) hu
    rw [hS_eq, range_mapBaseChange, Algebra.formallyUnramified_iff]
    constructor
    · intro hker
      refine ⟨fun x y => ?_⟩
      obtain ⟨x', rfl⟩ := map_surjective R A B x
      obtain ⟨y', rfl⟩ := map_surjective R A B y
      have hx : x' ∈ LinearMap.ker (map R A B B) := by rw [hker]; trivial
      have hy : y' ∈ LinearMap.ker (map R A B B) := by rw [hker]; trivial
      rw [LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hy]
    · intro hsub
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
      exact Subsingleton.elim _ _
  · intro R A B C _ _ _ _ _ _ _ _ _ _ _ _ ι κ ω η hω hη
    set S : Submodule C Ω[C⁄R] := Submodule.span C
      (Set.range (fun i => map R R A C (ω i)) ∪ Set.range (fun j => map R R B C (η j)))
    have hA : ∀ a : A, D R C (algebraMap A C a) ∈ S := by
      intro a
      rw [show D R C (algebraMap A C a) = map R R A C (D R A a) by simp]
      have ha : D R A a ∈ Submodule.span A (Set.range ω) := by rw [hω]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
      · simp
      · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
      · intro r u _ hu; rw [map_smul, ← algebraMap_smul C r]; exact S.smul_mem (algebraMap A C r) hu
    have hB : ∀ b : B, D R C (algebraMap B C b) ∈ S := by
      intro b
      rw [show D R C (algebraMap B C b) = map R R B C (D R B b) by simp]
      have hb : D R B b ∈ Submodule.span B (Set.range η) := by rw [hη]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
      · simp
      · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
      · intro r u _ hu; rw [map_smul, ← algebraMap_smul C r]; exact S.smul_mem (algebraMap B C r) hu
    have hD : ∀ c : C, D R C c ∈ S := by
      have hpo := Algebra.IsPushout.out (R := R) (S := A) (R' := B) (S' := C)
      intro c
      obtain ⟨x, rfl⟩ := hpo.equiv.surjective c
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add]; exact S.add_mem hx hy
      | tmul a b =>
        have hval : hpo.equiv (a ⊗ₜ[R] b) = algebraMap A C a * algebraMap B C b := by
          simp [IsBaseChange.equiv_tmul, Algebra.smul_def]
        rw [hval, (D R C).leibniz]
        exact S.add_mem (S.smul_mem _ (hB b)) (S.smul_mem _ (hA a))
    have htop : (⊤ : Submodule C Ω[C⁄R]) ≤ S := by
      rw [← span_range_derivation R C, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact hD c
    exact top_unique htop

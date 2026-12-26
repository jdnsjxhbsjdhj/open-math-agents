import OMAStatements.S_mo_430428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430428.main := by
  intro ℓ
  dsimp only
  let I : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  constructor
  · intro M _ instM
    have hmod : instM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
    subst hmod
    refine ⟨?_, AdicCompletion.of_injective_iff, ?_⟩
    · intro x
      ext n
      change (LinearMap.id : M →ₗ[ℤ] M).reduceModIdeal (I ^ n) (x.val n) = x.val n
      obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule ℤ M)) (x.val n)
      rw [← hm]; rfl
    · intro hdiv
      have hdiv_pow : ∀ n : ℕ, ∀ m : M, ∃ y : M, ((ℓ : ℤ) ^ n) • y = m := by
        intro n
        induction n with
        | zero => intro m; exact ⟨m, by simp⟩
        | succ n ih =>
          intro m
          obtain ⟨y, hy⟩ := ih m
          obtain ⟨z, hz⟩ := hdiv y
          exact ⟨z, by rw [pow_succ, mul_smul, hz, hy]⟩
      refine ⟨fun x y ↦ ?_⟩
      ext n
      have hmem : ∀ m : M, m ∈ (I ^ n • (⊤ : Submodule ℤ M)) := by
        intro m
        obtain ⟨z, hz⟩ := hdiv_pow n m
        have hIpow : (ℓ : ℤ) ^ n ∈ I ^ n := by
          rw [show I ^ n = Ideal.span {((ℓ : ℤ) ^ n)} from Ideal.span_singleton_pow (ℓ : ℤ) n]
          exact Ideal.subset_span (Set.mem_singleton _)
        rw [← hz]
        exact Submodule.smul_mem_smul hIpow (Submodule.mem_top : z ∈ (⊤ : Submodule ℤ M))
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule ℤ M)) (x.val n)
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule ℤ M)) (y.val n)
      rw [← ha, ← hb]
      exact (Submodule.Quotient.eq (I ^ n • (⊤ : Submodule ℤ M))).mpr (hmem (a - b))
  · intro M N P _ _ _ _ _ _ f g
    constructor
    · intro x
      ext n
      change (g.comp f).reduceModIdeal (I ^ n) (x.val n) =
        g.reduceModIdeal (I ^ n) (f.reduceModIdeal (I ^ n) (x.val n))
      obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule ℤ M)) (x.val n)
      rw [← hm]; rfl
    · intro m
      ext n
      rfl

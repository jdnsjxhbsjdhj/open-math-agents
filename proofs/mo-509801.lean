import OMAStatements.S_mo_509801
import Mathlib

open OMA.S_mo_509801

theorem OMA.solution : type_of% @OMA.S_mo_509801.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Split surjectivity of precomposition along a retraction
    intro R A B C _ _ _ _ _ _ _ i r hri
    have hcomp : (precomp C i).comp (precomp C r) = LinearMap.id := by
      ext φ a
      change φ (r (i a)) = φ a
      have := DFunLike.congr_fun hri a
      change r (i a) = a at this
      rw [this]
    refine ⟨hcomp, fun φ => ⟨precomp C r φ, ?_⟩⟩
    exact DFunLike.congr_fun hcomp φ
  · -- (2) Over a field with nontrivial target, i* surjective iff i injective
    intro K A B C _ _ _ _ _ _ _ hC i
    constructor
    · intro hsurj
      have hker : LinearMap.ker i = ⊥ := by
        ext a
        simp only [LinearMap.mem_ker, Submodule.mem_bot]
        refine ⟨fun ha => ?_, fun ha => by rw [ha, map_zero]⟩
        by_contra hne
        obtain ⟨c₀, c₁, hcne⟩ := exists_pair_ne C
        have hc0 : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr hcne.symm
        have hex : ∃ φ : A →ₗ[K] C, φ a ≠ 0 := by
          have hlin : LinearIndependent K (fun _ : Unit => a) :=
            linearIndependent_unique_iff.mpr hne
          let b : Module.Basis Unit K (Submodule.span K (Set.range fun _ : Unit => a)) :=
            Module.Basis.span hlin
          let g : (Submodule.span K (Set.range fun _ : Unit => a)) →ₗ[K] C :=
            b.constr K (fun _ => c₁ - c₀)
          obtain ⟨φ, hφ⟩ := g.exists_extend
          refine ⟨φ, ?_⟩
          have ha_mem : a ∈ Submodule.span K (Set.range fun _ : Unit => a) :=
            Submodule.subset_span ⟨(), rfl⟩
          have h1 : φ a = g ⟨a, ha_mem⟩ := DFunLike.congr_fun hφ ⟨a, ha_mem⟩
          have h2 : b () = ⟨a, ha_mem⟩ := by simp [b, Module.Basis.span_apply]
          rw [h1, ← h2, Module.Basis.constr_basis]
          exact hc0
        obtain ⟨φ, hφa⟩ := hex
        obtain ⟨ψ, hψ⟩ := hsurj φ
        have := DFunLike.congr_fun hψ a
        change ψ (i a) = φ a at this
        rw [ha, map_zero] at this
        exact hφa this.symm
      exact LinearMap.ker_eq_bot.mp hker
    · intro hinj φ
      let g : LinearMap.range i →ₗ[K] C := φ.comp (LinearEquiv.ofInjective i hinj).symm.toLinearMap
      obtain ⟨ψ, hψ⟩ := g.exists_extend
      refine ⟨ψ, ?_⟩
      ext a
      have h1 := DFunLike.congr_fun hψ ⟨i a, ⟨a, rfl⟩⟩
      change ψ (i a) = g ⟨i a, ⟨a, rfl⟩⟩ at h1
      change ψ (i a) = φ a
      rw [h1]
      change φ ((LinearEquiv.ofInjective i hinj).symm (LinearEquiv.ofInjective i hinj a)) = φ a
      rw [LinearEquiv.symm_apply_apply]
  · -- (3) Chromatic degree arithmetic at p = 2
    simp [vnDeg]
  · -- (4) Multiplication by 2 on Z (injective) vs ZMod 2 (zero)
    refine ⟨fun x y h => by dsimp only at h; omega, fun x => ?_⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]

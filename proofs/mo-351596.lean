import OMAStatements.S_mo_351596
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Add

-- Problem: mo-351596
-- Upstream: formal-conjectures statements/mo-351596.lean:0 (declaration OMA.S_mo_351596.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/351596 (ronggang)
-- Background: R. P. Langlands, Harish-Chandra (1923-1983).
-- Crux: pull stable spaces back along the coefficient map. At zero this
-- tests injectivity, and at the spherical function it tests generation.

open OMA.S_mo_351596

theorem OMA.solution : type_of% @OMA.S_mo_351596.main := by
  intro G E J _ _ _ π K γ D V hfin hd hinv hirr v l hv hl hn
  let C := coeff π l
  have act (x : E) (g k : G) : C x (g * k) = l (π g (π k x)) := by
    change l (π (g * k) x) = _
    rw [map_mul]
    rfl
  have trans (x : E) (k : G) : C (π k x) = fun g => C x (g * k) := by
    funext g
    exact (act x g k).symm
  have diff (x : E) (hx : x ∈ V) (j : J) :
      C (D j x) = fun g => deriv (fun t : ℝ => C x (g * γ j (.ofAdd t))) 0 := by
    funext g
    simp only [act]
    let L := (l.comp (π g)).restrictScalars ℝ
    exact (L.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (hd x hx j)).deriv.symm
  have pull (W : Submodule ℂ (G → ℂ)) (hw : stable K γ W) :
      V ⊓ W.comap C = ⊥ ∨ V ⊓ W.comap C = V := by
    apply hirr _ inf_le_left
    constructor
    · intro x hx k hk
      refine ⟨hinv.1 x hx.1 k hk, ?_⟩
      change C (π k x) ∈ W
      rw [trans]
      exact hw.1 _ hx.2 k hk
    · intro x hx j
      refine ⟨hinv.2 x hx.1 j, ?_⟩
      change C (D j x) ∈ W
      rw [diff x hx.1]
      exact hw.2 _ hx.2 j
  have hvV : v ∈ V := by
    apply (hfin v).mpr
    apply Module.Finite.span_of_finite
    apply (Set.finite_singleton v).subset
    rintro _ ⟨k, rfl⟩
    exact hv k k.property
  have norm : C v 1 = 1 := by
    change l (π 1 v) = 1
    rw [map_one]
    exact hn
  have zero : stable K γ (⊥ : Submodule ℂ (G → ℂ)) := by
    constructor
    · intro f hf k _
      rw [Submodule.mem_bot] at hf ⊢
      subst f
      rfl
    · intro f hf j
      rw [Submodule.mem_bot] at hf ⊢
      subst f
      funext g
      simp
  refine ⟨?_, ?_, ?_, ⟨⟨v, hvV, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro g k k' hk hk'
    rw [act, hv _ hk', map_mul]
    exact hl k hk (π g v)
  · intro x hx y hy he
    change C x = C y at he
    rcases pull ⊥ zero with h | h
    · have hxy : x - y ∈ V ⊓ (⊥ : Submodule ℂ (G → ℂ)).comap C := by
        refine ⟨V.sub_mem hx hy, ?_⟩
        change C (x - y) ∈ (⊥ : Submodule ℂ (G → ℂ))
        rw [map_sub, he, sub_self]
        exact Submodule.zero_mem _
      rw [h, Submodule.mem_bot] at hxy
      exact sub_eq_zero.mp hxy
    · have hmem : v ∈ V ⊓ (⊥ : Submodule ℂ (G → ℂ)).comap C := h.symm ▸ hvV
      have hnul : C v = 0 := by
        have heq : C v ∈ (⊥ : Submodule ℂ (G → ℂ)) := hmem.2
        rwa [Submodule.mem_bot] at heq
      rw [hnul] at norm
      exact (zero_ne_one norm).elim
  · intro x hx
    exact ⟨fun k _ g => congrFun (trans x k) g, fun j g => congrFun (diff x hx j) g⟩
  · rintro _ ⟨x, hx, rfl⟩ k hk
    exact ⟨π k x, hinv.1 x hx k hk, trans x k⟩
  · rintro _ ⟨x, hx, rfl⟩ j
    exact ⟨D j x, hinv.2 x hx j, diff x hx j⟩
  · intro W hw
    have hvw : v ∈ V ⊓ W.comap C := ⟨hvV, hw.1⟩
    rcases pull W hw.2 with h | h
    · rw [h, Submodule.mem_bot] at hvw
      rw [hvw, map_zero] at hn
      exact (zero_ne_one hn).elim
    · rintro _ ⟨x, hx, rfl⟩
      have hmem : x ∈ V ⊓ W.comap C := by rw [h]; exact hx
      exact hmem.2

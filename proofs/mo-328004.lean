import OMAStatements.S_mo_328004
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set OMA.S_mo_328004

theorem OMA.solution : type_of% @OMA.S_mo_328004.main := by
  intro E F Ω m P ℱ X τ ψ a b S n N A dn tests hp hm f j hf hA hd
  have hn (x : E) (hx : x ∈ S) : dn (f ∘ ψ) x =
      Real.sqrt ((a x)^2+(b x)^2) * normal (j (ψ x)) (N (ψ x)) := by
    rw [hd x hx, hp x hx]
    simp only [normal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨hn, ?_⟩
  intro hN
  have zero (x : E) (hx : x ∈ S) : dn (f ∘ ψ) x = 0 := by
    rw [hn x hx, hN _ (mem_image_of_mem ψ hx), mul_zero]
  let L := fun y => ((a (ψ.symm y))^2+(b (ψ.symm y))^2) * ((j y).xx+(j y).yy) / 2
  have chain : A (f ∘ ψ) = L ∘ ψ := by
    funext x
    rw [hA]
    simp only [Function.comp_apply, L, Equiv.symm_apply_apply, axis]
    ring
  have h := hm _ hf zero
  rw [chain] at h
  exact h

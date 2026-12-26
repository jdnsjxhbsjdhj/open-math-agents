import OMAStatements.S_mo_309111

open OMA.S_mo_309111
open Set

theorem OMA.solution : type_of% @OMA.S_mo_309111.main := by
  intro R X1 X2 Y1 Y2 _ _ _ _ f1 f2 A1 A2 φ
  have suff : (∀ p x, f1 x ∈ A1 p → f2 (φ x) ∈ A2 p) →
      ∀ p n, ∀ c ∈ Filt (R := R) f2 (A2 p) n, pull φ n c ∈ Filt f1 (A1 p) n := by
    intro h p n c hc s hs
    exact hc (φ.comp s) (fun t => h p _ (hs t))
  have comm : ∀ n (c : Simp n X2 → R),
      coboundary n (pull φ n c) = pull φ (n + 1) (coboundary n c) := by
    intro n c
    rfl
  have sub : ∀ (p n : ℕ), ∀ c ∈ Filt (R := R) f2 (A2 p) n, coboundary n c ∈ Filt f2 (A2 p) (n + 1) := by
    intro p n c hc s hs
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hc (s.comp (face n i)) (fun t => hs _), mul_zero]
  refine ⟨⟨?_, suff⟩, comm, sub, ?_, ?_⟩
  · intro h p x hx
    classical
    let c : Simp 0 X2 → R := fun s => if ∀ t, f2 (s t) ∈ A2 p then 0 else 1
    have hc : c ∈ Filt (R := R) f2 (A2 p) 0 := fun s hs => if_pos hs
    have h0 := h p 0 c hc (ContinuousMap.const _ x) (fun _ => hx)
    by_contra hne
    have : ¬ ∀ t : stdSimplex ℝ (Fin (0 + 1)), f2 ((φ.comp (ContinuousMap.const _ x)) t) ∈ A2 p := by
      intro hall
      exact hne (hall (stdSimplex.vertex 0))
    simp only [pull, c, if_neg this] at h0
    exact one_ne_zero h0
  · intro h p q n b hb hdb
    refine ⟨suff h q n b hb, ?_⟩
    rw [comm]
    exact suff h p (n + 1) _ hdb
  · intro ψ hsq hψ p x hx
    rw [hsq]
    exact hψ p hx

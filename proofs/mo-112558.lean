import OMAStatements.S_mo_112558

/-!
Source: https://mathoverflow.net/questions/112558
Credit: @Kay0k1

One-variable polynomial algebra k[x], constant Hilbert polynomial r. Model a graded module by its pieces and multiplication by x. Given eventual surjectivity (generation in bounded degrees) and eventual dimension r, the entire tail is isomorphic to the constant rank r tower with identity transitions. Thus a single model suffices modulo finite initial pieces, even without semistability. The graded-module inputs are expressed directly as tower conditions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_112558.main := by
  intro k _ M _ _ _ x r N hs hd
  have step (j : ℕ) : Function.Bijective (x (N+j)) := by
    have eq : Module.finrank k (M (N+j)) = Module.finrank k (M (N+j+1)) := by
      rw [hd _ (by omega), hd _ (by omega)]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr (hs _ (by omega)), hs _ (by omega)⟩
  let base : (Fin r → k) ≃ₗ[k] M N := LinearEquiv.ofFinrankEq _ _ (by simp [hd N le_rfl])
  let e : ∀ j : ℕ, (Fin r → k) ≃ₗ[k] M (N+j) :=
    Nat.rec (motive := fun j => (Fin r → k) ≃ₗ[k] M (N+j)) base
      (fun j prev => prev.trans (LinearEquiv.ofBijective _ (step j)))
  exact ⟨e, fun _ _ => rfl⟩

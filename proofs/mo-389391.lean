import OMAStatements.S_mo_389391

/-!
# Semilinear Frobenius invariants and cofinite place intersections in Ogus conjecture

Source: https://mathoverflow.net/questions/389391
Credit: @Kay0k1

Proof that sigma-semilinear Frobenius eigenspaces form W^sigma-submodules (with an exact
obstruction to W-linearity), that cofinite intersections of submodules form submodules
contained in the union, and an explicit counterexample showing unions fail additivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389391.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W M _ _ _ σ Φ hsemi c
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro x hx y hy
      simp [map_add, smul_add]
      rw [hx, hy]
    · intro x hx
      simp [map_neg, smul_neg]
      rw [hx]
    · intro w hw z hz
      show Φ (w • z) = c • (w • z)
      rw [hsemi, hw, hz, smul_smul, smul_smul, mul_comm]
    · intro w z hz hne hmem
      apply hne
      have h1 : σ w • (c • z) = c • (w • z) := by
        rw [← hz, ← hsemi]
        exact hmem
      have h2 : (c * σ w) • z = (c * w) • z := by
        simpa [smul_smul, mul_comm] using h1
      rw [mul_sub, sub_smul, h2, sub_self]
  · intro R M I _ _ _ S
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ∀ᶠ v in Filter.cofinite, (0 : M) ∈ S v
      exact Filter.Eventually.of_forall fun v => (S v).zero_mem
    · intro x hx y hy
      change ∀ᶠ v in Filter.cofinite, x + y ∈ S v
      filter_upwards [hx, hy] with v hvx hvy
      exact (S v).add_mem hvx hvy
    · intro x hx
      change ∀ᶠ v in Filter.cofinite, -x ∈ S v
      filter_upwards [hx] with v hvx
      exact (S v).neg_mem hvx
    · intro r x hx
      change ∀ᶠ v in Filter.cofinite, r • x ∈ S v
      filter_upwards [hx] with v hvx
      exact (S v).smul_mem r hvx
    · intro _ x hx
      have hne : (Filter.cofinite : Filter I).NeBot := Filter.cofinite_neBot
      exact (Filter.Eventually.exists (f := Filter.cofinite) hx)
  · let S : Bool → Submodule ℤ (ℤ × ℤ)
      | false => LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
      | true => LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
    refine ⟨S, (1, 0), (0, 1), ⟨1, rfl⟩, ⟨1, rfl⟩, ?_⟩
    rintro ⟨b, hb⟩
    cases b
    · rcases hb with ⟨a, ha⟩
      have : (0 : ℤ) = 1 := congrArg Prod.snd ha
      omega
    · rcases hb with ⟨a, ha⟩
      have : (0 : ℤ) = 1 := congrArg Prod.fst ha
      omega

import OMAStatements.S_mo_201423
import Mathlib

open OMA.S_mo_201423

theorem OMA.solution : type_of% @OMA.S_mo_201423.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ S P _ T
    let Ψ : G × P ≃ {q : P × P // T.proj q.1 = T.proj q.2} :=
      { toFun := fun gp => ⟨(gp.1 • gp.2, gp.2), T.proj_smul gp.1 gp.2⟩
        invFun := fun ⟨⟨p₁, p₂⟩, h⟩ => ((T.fiber_trans p₂ p₁ h.symm).choose, p₂)
        left_inv := fun ⟨g, p⟩ => by
          apply Prod.ext
          · exact ((T.fiber_trans p (g • p) (T.proj_smul g p).symm).unique
              (T.fiber_trans p (g • p) (T.proj_smul g p).symm).choose_spec.1 rfl)
          · rfl
        right_inv := fun ⟨⟨p₁, p₂⟩, h⟩ => by
          apply Subtype.ext; apply Prod.ext
          · exact (T.fiber_trans p₂ p₁ h.symm).choose_spec.1
          · rfl }
    exact ⟨Ψ, fun _ _ => rfl⟩
  · intro G _ S P _ T
    constructor
    · rintro ⟨e, hproj, _⟩
      exact ⟨fun s => e (1, s), fun s => hproj 1 s⟩
    · rintro ⟨sec, hsec⟩
      let e : G × S ≃ P :=
        { toFun := fun gs => gs.1 • sec gs.2
          invFun := fun p => ((T.fiber_trans (sec (T.proj p)) p (hsec (T.proj p))).choose, T.proj p)
          left_inv := fun ⟨g, s⟩ => by
            have hp : T.proj (g • sec s) = s := by rw [T.proj_smul, hsec]
            apply Prod.ext
            · have hspec := (T.fiber_trans (sec (T.proj (g • sec s))) (g • sec s)
                (hsec (T.proj (g • sec s)))).choose_spec.1
              have hsame : g • sec (T.proj (g • sec s)) = g • sec s := by rw [hp]
              exact (T.fiber_trans (sec (T.proj (g • sec s))) (g • sec s)
                (hsec (T.proj (g • sec s)))).unique hspec hsame
            · exact hp
          right_inv := fun p =>
            (T.fiber_trans (sec (T.proj p)) p (hsec (T.proj p))).choose_spec.1 }
      exact ⟨e, fun g s => by dsimp [e]; rw [T.proj_smul, hsec],
        fun g h s => mul_smul g h (sec s)⟩
  · intro k _ x y hxy
    exact ⟨fun z => z, ⟨Polynomial.X, by funext z; simp⟩, hxy⟩
  · intro k _ x y hxy
    refine ⟨fun z : kˣ => (z : k), ⟨LaurentPolynomial.T 1, ?_⟩, fun h => hxy (Units.ext h)⟩
    funext z
    simpa [pow_one] using LaurentPolynomial.eval₂_T_n (RingHom.id k) z 1
  · intro X k hnt F hconst hsep
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨f, hf, hne⟩ := hsep x y hxy
    obtain ⟨c, rfl⟩ := hconst f hf
    exact hne rfl

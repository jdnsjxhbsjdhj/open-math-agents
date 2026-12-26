import OMAStatements.S_mo_265572

/-!
# Free action with embedding graph map: a continuous section gives a continuous trivialization

Source: https://mathoverflow.net/questions/265572
Credit: @Kay0k1

The post asks why a free holomorphic action of G = GL_n(C) on X for which the map
gamma : X x G -> X x X, (x, g) -> (x, g x), is an isomorphism onto a closed subspace makes
X -> X/G a principal G-bundle. The rough idea: freeness gives a division map on the image of
gamma, the embedding property makes it continuous (holomorphic), and then every local section
of the quotient map trivializes the action over its domain. Main proves this key step in the
topological category for an arbitrary group G acting on a space X: assume the action is free
and gamma is a topological embedding, and let s : X -> X be continuous with s(x) in the orbit
of x (a slice retraction; think of X as the preimage of a small open set of X/G over which a
section exists). Then there is a CONTINUOUS map tau : X -> G with tau(x) s(x) = x; it is
equivariant, tau(g x) = g tau(x) whenever s(g x) = s(x); and x -> (s(x), tau(x)) is injective.
So X is identified, continuously in both directions, with (image of s) x G compatibly with G.
Scope: only this step. The existence of local slices or sections, the complex structure on
X/G and the role of closedness of the image (Hausdorff quotient) are not formalized, and the
statement is topological rather than holomorphic. Partial fit, flagged.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265572.main := by
  intro G X _ _ _ _ hfree hemb s hs hsec
  choose τ hτ using hsec
  have hcont : Continuous fun x => (s x, τ x) := by
    rw [hemb.continuous_iff]
    have : ((fun p : X × G => (p.1, p.2 • p.1)) ∘ fun x => (s x, τ x)) = fun x => (s x, x) := by
      funext x
      simp [hτ]
    rw [this]
    exact hs.prodMk continuous_id
  refine ⟨τ, continuous_snd.comp hcont, hτ, ?_, ?_⟩
  · intro g x hgx
    have h1 : (τ (g • x))⁻¹ * (g * τ x) = 1 := hfree _ (s x) (by
      rw [mul_smul, mul_smul, hτ x, inv_smul_eq_iff, ← hgx]
      exact (hτ (g • x)).symm)
    exact inv_mul_eq_one.mp h1
  · intro x y h
    simp only [Prod.mk.injEq] at h
    calc x = τ x • s x := (hτ x).symm
      _ = τ y • s y := by rw [h.1, h.2]
      _ = y := hτ y

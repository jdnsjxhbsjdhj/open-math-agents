import OMAStatements.S_mo_97032

/-!
Source: https://mathoverflow.net/questions/97032
Credit: @Student, @Kay0k1

Normalized 2-cocycles, gauge (coboundary) conjugation, twisted group algebras
(Galois objects), and the lifting obstruction for nontrivial central extensions.

Proved:
1. Associativity of the twisted basis multiplication on k_sigma[G] holds iff
   sigma satisfies the 2-cocycle identity.
2. The basis rescaling map e_g |-> u(g) e_g intertwines the twisted
   multiplication of gauge u sigma with that of sigma.
3. Pointwise inverse of a normalized 2-cocycle cancels it in Z^2(G, k^x).
4. Transgression/coboundary characterization of lifted 2-cocycles on a
   central extension with factor set f and character chi.

Scope caveat: Formalizes the group/central-extension level of 2-cocycles,
twisted group Galois objects, gauge conjugation, and lifting obstructions.
Does not formalize full non-group-like Nichols algebras or Doi twists of
arbitrary finite-dimensional Hopf algebras.
-/

open OMA.S_mo_97032

theorem OMA.solution : type_of% @OMA.S_mo_97032.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G k _ _ σ
    constructor
    · intro h x y z
      have hxyz := h x y z
      have heval := congrArg (fun f : G →₀ k => f (x * y * z)) hxyz
      simp only [twistedMul, twistedBasisMul, Finsupp.sum_single_index, zero_mul, mul_zero,
        Finsupp.single_zero, Finsupp.sum_zero_index, one_mul, mul_assoc] at heval
      ext
      simpa [Units.val_mul] using heval
    · intro h x y z
      simp only [twistedMul, twistedBasisMul, Finsupp.sum_single_index, zero_mul, mul_zero,
        Finsupp.single_zero, Finsupp.sum_zero_index, one_mul, mul_assoc]
      congr 1
      have h' := congrArg (fun u : kˣ => (u : k)) (h x y z)
      simpa [Units.val_mul] using h'
  · intro G k _ _ u σ x y
    simp only [gaugeMap, twistedBasisMul, twistedMul, Finsupp.sum_single_index,
      zero_mul, mul_zero, Finsupp.single_zero, Finsupp.sum_zero_index, one_mul,
      OMA.S_mo_97032.gauge]
    congr 1
    change ((u x * u y * (u (x * y))⁻¹ * σ x y : kˣ) : k) * (u (x * y) : k) =
      (u x : k) * (u y : k) * (σ x y : k)
    have hunit : u x * u y * (u (x * y))⁻¹ * σ x y * u (x * y) = u x * u y * σ x y := by
      calc u x * u y * (u (x * y))⁻¹ * σ x y * u (x * y)
          = u x * u y * ((u (x * y))⁻¹ * u (x * y)) * σ x y := by ac_rfl
        _ = u x * u y * σ x y := by rw [inv_mul_cancel, mul_one]
    simpa [Units.val_mul] using congrArg (fun v : kˣ => (v : k)) hunit
  · intro G k _ _ σ
    ext x y
    simp [mulCocycle, invCocycle]
  · intro G N k _ _ _ σ f χ c hc g h
    unfold liftedCocycle
    rw [hc g h, mul_assoc, mul_inv_cancel, mul_one]
  · intro G N k _ _ _ σ f χ c hl g h
    have h1 := hl g h
    unfold liftedCocycle at h1
    have h2 : χ (f g h) * (c g * c h * (c (g * h))⁻¹) = 1 := by
      exact mul_left_cancel (show σ g h * (χ (f g h) * (c g * c h * (c (g * h))⁻¹)) = σ g h * 1 by
        rw [← mul_assoc, mul_one]; exact h1)
    exact eq_inv_of_mul_eq_one_right h2

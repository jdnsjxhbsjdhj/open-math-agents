import OMAStatements.S_mo_373078

-- Credit: @pankajarm

open MvPolynomial OMA.S_mo_373078

namespace OMA.P_mo_373078

noncomputable section

private lemma law_two {R : Type} [Semiring R] (a : ℕ × ℕ → R) (x y : R) :
    law 2 a x y = x + y + a (0, 0) * x * y := by
  simp [law]

private lemma coord_two {R : Type} [Semiring R] (b : ℕ → R) (x : R) :
    coord 2 b x = x + b 0 * x ^ 2 := by
  simp [coord]

private abbrev exponentTwo : Fin 2 →₀ ℕ := Finsupp.single 0 2

private lemma coeff_two_quartic {R : Type} [CommRing R] (a b c : R) :
    let x : MvPolynomial (Fin 2) R := X 0
    coeff exponentTwo (x + x + C a * x ^ 2 + C b * x ^ 3 + C c * x ^ 4) = a := by
  simp [coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff]

private lemma coeff_two_transport_left {R : Type} [CommRing R] (a b : R) :
    let x : MvPolynomial (Fin 2) R := X 0
    let s := x + x + C a * x * x
    coeff exponentTwo (s + C b * s ^ 2) = a + 4 * b := by
  dsimp only
  rw [← coeff_two_quartic (a + 4 * b) (4 * a * b) (a ^ 2 * b)]
  apply congrArg (coeff exponentTwo)
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma coeff_two_transport_right {R : Type} [CommRing R] (b t : R) :
    let x : MvPolynomial (Fin 2) R := X 0
    let z := x + C b * x ^ 2
    coeff exponentTwo (z + z + C t * z * z) = 2 * b + t := by
  dsimp only
  rw [← coeff_two_quartic (2 * b + t) (2 * t * b) (t * b ^ 2)]
  apply congrArg (coeff exponentTwo)
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma v1_two : v1 2 = lawCoeff 2 (0, 0) := by
  let x : MvPolynomial (Fin 2) (Lazard 2) := X 0
  have hs : nSeries 2 2 2 = x + x + C (lawCoeff 2 (0, 0)) * x ^ 2 := by
    simp only [nSeries, law_two, zero_add, mul_zero, zero_mul, add_zero, x]
    ring
  rw [v1, hs]
  simp [x, coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff]

private lemma transport_two (f : Lazard 2 → Target 2)
    (hf : ClassifiesTransport 2 f) :
    f (lawCoeff 2 (0, 0)) = bott 2 - 2 * coordCoeff 2 0 := by
  have h := hf 2 (X 0) (X 0) exponentTwo (by simp) (by simp) (by simp)
  dsimp only at h
  rw [law_two] at h
  simp only [coord_two] at h
  rw [coeff_two_transport_left, coeff_two_transport_right] at h
  linear_combination h

private def localIntToRat : LocalInt 2 →+* ℚ :=
  IsLocalization.lift (M := denominators 2) (g := Int.castRingHom ℚ) (by
    intro z
    apply isUnit_iff_ne_zero.mpr
    have hz : (z : ℤ) ≠ 0 := by
      intro h
      have hu := z.property
      change IsUnit ((z : ℤ) : ZMod 2) at hu
      simp [h] at hu
    change ((z : ℤ) : ℚ) ≠ 0
    exact_mod_cast hz)

private def evalPoly : TargetPoly 2 →+* ℚ :=
  MvPolynomial.eval₂Hom localIntToRat (fun
    | none => 2
    | some _ => 1)

private def evalTarget : Target 2 →+* ℚ :=
  Localization.awayLift evalPoly (bottVar 2) (by
    apply isUnit_iff_ne_zero.mpr
    norm_num [evalPoly, bottVar])

private lemma eval_bott : evalTarget (bott 2) = 2 := by
  rw [bott, evalTarget, IsLocalization.Away.lift_eq]
  simp [evalPoly, bottVar]

private lemma eval_coord : evalTarget (coordCoeff 2 0) = 1 := by
  rw [coordCoeff, evalTarget, IsLocalization.Away.lift_eq]
  simp [evalPoly]

private lemma unit_in_away {R : Type} [CommRing R] (a : R) :
    IsUnit (Localization.mk a (1 : Submonoid.powers a)) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a

theorem no_extension (f : LocalLazard 2 →+* Target 2)
    (hf : ClassifiesTransport 2 (fun r => f (intoLocalLazard 2 r))) :
    False := by
  have hu : IsUnit (intoLocalLazard 2 (v1 2)) := unit_in_away (v1 2)
  have hz : evalTarget (f (intoLocalLazard 2 (v1 2))) = 0 := by
    calc
      _ = evalTarget (f (intoLocalLazard 2 (lawCoeff 2 (0, 0)))) :=
        congrArg (fun r => evalTarget (f (intoLocalLazard 2 r))) v1_two
      _ = evalTarget (bott 2 - 2 * coordCoeff 2 0) :=
        congrArg evalTarget (transport_two _ hf)
      _ = 0 := by norm_num [map_ofNat, eval_bott, eval_coord]
  exact (isUnit_iff_ne_zero.mp ((hu.map f).map evalTarget)) hz

end

end OMA.P_mo_373078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373078.main) := by
  intro h
  obtain ⟨f, hf, _⟩ := h 2 Nat.prime_two
  exact OMA.P_mo_373078.no_extension f hf

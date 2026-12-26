import OMAStatements.S_mo_231284
import Mathlib

open OMA.S_mo_231284

namespace OMAMo231284Proof

private lemma scaled_comm_zero {k g : Type} [Field k] [LieRing g] [LieAlgebra k g]
    (x y : ScaledLie (k := k) g 0) :
    UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y =
    UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x := by
  letI : LieRing (UniversalEnvelopingAlgebra k (ScaledLie (k := k) g 0)) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k (ScaledLie (k := k) g 0)) := LieAlgebra.ofAssociativeAlgebra
  have h := (UniversalEnvelopingAlgebra.ι k).map_lie x y
  have h0 : ⁅x, y⁆ = (0 : ScaledLie (k := k) g 0) := by
    let x' : g := x; let y' : g := y
    change (0 : k) • ⁅x', y'⁆ = 0; exact zero_smul _ _
  rw [h0, map_zero] at h
  change 0 = UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
    UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x at h
  exact sub_eq_zero.mp h.symm

private lemma scaled_equiv_ne_zero {k g : Type} [Field k] [LieRing g] [LieAlgebra k g]
    (ħ : k) (hħ : ħ ≠ 0) :
    Nonempty (UniversalEnvelopingAlgebra k (ScaledLie (k := k) g ħ) ≃ₐ[k]
      UniversalEnvelopingAlgebra k g) := by
  let f : ScaledLie (k := k) g ħ →ₗ⁅k⁆ g :=
    { toFun := fun x => ħ • (x : g)
      map_add' := fun x y => smul_add ħ (x : g) (y : g)
      map_smul' := fun c x => by
        change ħ • (c • (x : g)) = c • (ħ • (x : g))
        exact smul_comm ħ c (x : g)
      map_lie' := fun {x y} => by
        let x' : g := x; let y' : g := y
        change ħ • (ħ • ⁅x', y'⁆) = ⁅ħ • x', ħ • y'⁆
        rw [smul_lie, lie_smul] }
  let fi : g →ₗ⁅k⁆ ScaledLie (k := k) g ħ :=
    { toFun := fun x => ħ⁻¹ • x
      map_add' := fun x y => smul_add ħ⁻¹ x y
      map_smul' := fun c x => smul_comm ħ⁻¹ c x
      map_lie' := fun {x y} => by
        change ħ⁻¹ • ⁅x, y⁆ = ħ • ⁅ħ⁻¹ • x, ħ⁻¹ • y⁆
        rw [smul_lie, lie_smul, smul_smul, smul_smul]
        rw [show ħ * ħ⁻¹ * ħ⁻¹ = ħ⁻¹ by field_simp [hħ]] }
  letI : LieRing (UniversalEnvelopingAlgebra k g) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k g) := LieAlgebra.ofAssociativeAlgebra
  letI : LieRing (UniversalEnvelopingAlgebra k (ScaledLie (k := k) g ħ)) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (UniversalEnvelopingAlgebra k (ScaledLie (k := k) g ħ)) := LieAlgebra.ofAssociativeAlgebra
  let φ : UniversalEnvelopingAlgebra k (ScaledLie (k := k) g ħ) →ₐ[k]
      UniversalEnvelopingAlgebra k g :=
    UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp f)
  let ψ : UniversalEnvelopingAlgebra k g →ₐ[k]
      UniversalEnvelopingAlgebra k (ScaledLie (k := k) g ħ) :=
    UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp fi)
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext; intro x
    change φ (ψ (UniversalEnvelopingAlgebra.ι k x)) = UniversalEnvelopingAlgebra.ι k x
    rw [show ψ (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k (fi x) by
      simp [ψ, UniversalEnvelopingAlgebra.lift_ι_apply]]
    rw [show φ (UniversalEnvelopingAlgebra.ι k (fi x)) = UniversalEnvelopingAlgebra.ι k (f (fi x)) by
      simp [φ, UniversalEnvelopingAlgebra.lift_ι_apply]]
    congr 1; change ħ • (ħ⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hħ, one_smul]
  · apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext; intro x
    change ψ (φ (UniversalEnvelopingAlgebra.ι k x)) = UniversalEnvelopingAlgebra.ι k x
    rw [show φ (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k (f x) by
      simp [φ, UniversalEnvelopingAlgebra.lift_ι_apply]]
    rw [show ψ (UniversalEnvelopingAlgebra.ι k (f x)) = UniversalEnvelopingAlgebra.ι k (fi (f x)) by
      simp [ψ, UniversalEnvelopingAlgebra.lift_ι_apply]]
    congr 1; change ħ⁻¹ • (ħ • (x : g)) = (x : g); rw [smul_smul, inv_mul_cancel₀ hħ, one_smul]

private lemma pderiv_comm3 {k : Type} [Field k] (i j : Fin 3) (f : MvPolynomial (Fin 3) k) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
    MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p a ih =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [ih]
    have hpd_ite : ∀ (r : Fin 3) (P : Prop) [Decidable P],
        MvPolynomial.pderiv r (if P then (1 : MvPolynomial (Fin 3) k) else 0) = 0 := by
      intro r P _; split_ifs <;> simp
    simp only [hpd_ite, mul_zero, add_zero]
    ring

private lemma pderiv_2_3 {k : Type} [Field k] (i : Fin 3) :
    MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) k) = 0 := by
  rw [show (2 : MvPolynomial (Fin 3) k) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]

private lemma pderiv_4_3 {k : Type} [Field k] (i : Fin 3) :
    MvPolynomial.pderiv i (4 : MvPolynomial (Fin 3) k) = 0 := by
  rw [show (4 : MvPolynomial (Fin 3) k) = 2 + 2 by norm_num, map_add, pderiv_2_3, add_zero]

private lemma poisson_props {k : Type} [Field k] (p q r : MvPolynomial (Fin 3) k) :
    poissonSl2 p q = -poissonSl2 q p ∧
    poissonSl2 p (q * r) = poissonSl2 p q * r + q * poissonSl2 p r ∧
    poissonSl2 p (poissonSl2 q r) + poissonSl2 q (poissonSl2 r p) + poissonSl2 r (poissonSl2 p q) = 0 ∧
    poissonSl2 p (casimirPoly k) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold poissonSl2; ring
  · unfold poissonSl2
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
    ring
  · unfold poissonSl2
    simp only [map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul,
      MvPolynomial.pderiv_X, pderiv_2_3, pderiv_4_3]
    simp only [Pi.single_apply, Fin.reduceEq, ite_false, ite_true,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    have c01 : ∀ f : MvPolynomial (Fin 3) k, MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) =
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) := fun f => pderiv_comm3 0 1 f
    have c02 : ∀ f : MvPolynomial (Fin 3) k, MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 f) =
        MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 f) := fun f => pderiv_comm3 0 2 f
    have c12 : ∀ f : MvPolynomial (Fin 3) k, MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 f) =
        MvPolynomial.pderiv 2 (MvPolynomial.pderiv 1 f) := fun f => pderiv_comm3 1 2 f
    simp only [c01 p, c02 p, c12 p, c01 q, c02 q, c12 q, c01 r, c02 r, c12 r]
    ring
  · unfold poissonSl2 casimirPoly
    have h0 : MvPolynomial.pderiv (0 : Fin 3)
        (MvPolynomial.X 2 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) k) =
        4 * MvPolynomial.X 1 := by
      simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, pderiv_4_3]; ring
    have h1 : MvPolynomial.pderiv (1 : Fin 3)
        (MvPolynomial.X 2 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) k) =
        4 * MvPolynomial.X 0 := by
      simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, pderiv_4_3]
    have h2 : MvPolynomial.pderiv (2 : Fin 3)
        (MvPolynomial.X 2 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) k) =
        2 * MvPolynomial.X 2 := by
      simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, pderiv_4_3]; ring
    rw [h0, h1, h2]; ring

private lemma sl2_sym_identities {k A : Type} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (E F H : A) (h : IsSl2Triple (k := k) E F H) :
    (casimirElem (k := k) E F H * E = E * casimirElem (k := k) E F H ∧
     casimirElem (k := k) E F H * F = F * casimirElem (k := k) E F H ∧
     casimirElem (k := k) E F H * H = H * casimirElem (k := k) E F H) ∧
    symC2 (k := k) E F H = casimirElem (k := k) E F H ^ 2 - (4 / 3 : k) • casimirElem (k := k) E F H ∧
    casimirElem (k := k) E F H ^ 2 - symC2 (k := k) E F H = (4 / 3 : k) • casimirElem (k := k) E F H := by
  rcases h with ⟨hHE, hHF, hEF⟩
  have hEH : E * H = H * E - 2 * E := by rw [← hHE]; abel
  have hHF' : H * F = F * H - 2 * F := by
    have := eq_add_of_sub_eq hHF
    rw [this]; noncomm_ring
  have hFH : F * H = H * F + 2 * F := by rw [hHF']; abel
  have hFE : F * E = E * F - H := by rw [← hEF]; abel
  have hHE' : H * E = E * H + 2 * E := by rw [hEH]; abel
  set X : A := E * F
  have hHX : H * X = X * H := by
    calc H * (E * F) = (H * E) * F := by rw [mul_assoc]
      _ = (E * H + 2 * E) * F := by rw [hHE']
      _ = E * (H * F) + 2 * (E * F) := by noncomm_ring
      _ = E * (F * H - 2 * F) + 2 * (E * F) := by rw [hHF']
      _ = (E * F) * H := by noncomm_ring
  have hΩ_eq : casimirElem (k := k) E F H = H ^ 2 + 4 * X - 2 * H := by
    unfold casimirElem; rw [hFE]; noncomm_ring
  have hΩE : casimirElem (k := k) E F H * E = E * casimirElem (k := k) E F H := by
    rw [hΩ_eq]
    have hH2E : H ^ 2 * E = E * H ^ 2 + 4 * E * H + 4 * E := by
      calc H ^ 2 * E = H * (H * E) := by rw [sq, mul_assoc]
        _ = H * (E * H + 2 * E) := by rw [hHE']
        _ = (H * E) * H + 2 * (H * E) := by noncomm_ring
        _ = (E * H + 2 * E) * H + 2 * (E * H + 2 * E) := by rw [hHE']
        _ = E * H ^ 2 + 4 * E * H + 4 * E := by rw [sq]; noncomm_ring
    have hXE : X * E = E * X - E * H := by
      calc E * F * E = E * (F * E) := by rw [mul_assoc]
        _ = E * (E * F - H) := by rw [hFE]
        _ = E * X - E * H := by noncomm_ring
    calc (H ^ 2 + 4 * X - 2 * H) * E
        = H ^ 2 * E + 4 * (X * E) - 2 * (H * E) := by noncomm_ring
      _ = (E * H ^ 2 + 4 * E * H + 4 * E) + 4 * (E * X - E * H) - 2 * (E * H + 2 * E) := by
          rw [hH2E, hXE, hHE']
      _ = E * (H ^ 2 + 4 * X - 2 * H) := by noncomm_ring
  have hΩF : casimirElem (k := k) E F H * F = F * casimirElem (k := k) E F H := by
    rw [hΩ_eq]
    have hH2F : H ^ 2 * F = F * H ^ 2 - 4 * F * H + 4 * F := by
      calc H ^ 2 * F = H * (H * F) := by rw [sq, mul_assoc]
        _ = H * (F * H - 2 * F) := by rw [hHF']
        _ = (H * F) * H - 2 * (H * F) := by noncomm_ring
        _ = (F * H - 2 * F) * H - 2 * (F * H - 2 * F) := by rw [hHF']
        _ = F * H ^ 2 - 4 * F * H + 4 * F := by rw [sq]; noncomm_ring
    have hXF : X * F = F * X + F * H - 2 * F := by
      calc E * F * F = (F * E + H) * F := by rw [show E * F = F * E + H by rw [← hEF]; abel]
        _ = F * (E * F) + H * F := by noncomm_ring
        _ = F * X + (F * H - 2 * F) := by rw [hHF']
        _ = F * X + F * H - 2 * F := by noncomm_ring
    calc (H ^ 2 + 4 * X - 2 * H) * F
        = H ^ 2 * F + 4 * (X * F) - 2 * (H * F) := by noncomm_ring
      _ = (F * H ^ 2 - 4 * F * H + 4 * F) + 4 * (F * X + F * H - 2 * F) - 2 * (F * H - 2 * F) := by
          rw [hH2F, hXF, hHF']
      _ = F * (H ^ 2 + 4 * X - 2 * H) := by noncomm_ring
  have hΩH : casimirElem (k := k) E F H * H = H * casimirElem (k := k) E F H := by
    rw [hΩ_eq]
    calc (H ^ 2 + 4 * X - 2 * H) * H
        = H ^ 2 * H + 4 * (X * H) - 2 * H * H := by noncomm_ring
      _ = H ^ 2 * H + 4 * (H * X) - 2 * H * H := by rw [← hHX]
      _ = H * (H ^ 2 + 4 * X - 2 * H) := by noncomm_ring
  have hsym : symC2 (k := k) E F H = casimirElem (k := k) E F H ^ 2 - (4 / 3 : k) • casimirElem (k := k) E F H := by
    have h12_ne : (12 : k) ≠ 0 := by norm_num
    have h6_ne : (6 : k) ≠ 0 := by norm_num
    have h3_ne : (3 : k) ≠ 0 := by norm_num
    have hHEHF : H * E * H * F = (H ^ 2 - 2 * H) * X := by
      calc H * E * H * F = H * (E * H) * F := by noncomm_ring
        _ = H * (H * E - 2 * E) * F := by rw [hEH]
        _ = (H ^ 2 - 2 * H) * X := by noncomm_ring
    have hHEFH : H * E * F * H = H ^ 2 * X := by
      calc H * E * F * H = H * (X * H) := by simp only [X, mul_assoc]
        _ = H * (H * X) := by rw [← hHX]
        _ = H ^ 2 * X := by noncomm_ring
    have hEHHF : E * H * H * F = (H ^ 2 - 4 * H + 4) * X := by
      calc E * H * H * F = (E * H) * H * F := rfl
        _ = (H * E - 2 * E) * H * F := by rw [hEH]
        _ = H * (E * H) * F - 2 * (E * H) * F := by noncomm_ring
        _ = H * (H * E - 2 * E) * F - 2 * (H * E - 2 * E) * F := by rw [hEH]
        _ = (H ^ 2 - 4 * H + 4) * X := by noncomm_ring
    have hEHFH : E * H * F * H = (H ^ 2 - 2 * H) * X := by
      calc E * H * F * H = (E * H) * F * H := rfl
        _ = (H * E - 2 * E) * F * H := by rw [hEH]
        _ = (H - 2) * (X * H) := by dsimp only [X]; noncomm_ring
        _ = (H - 2) * (H * X) := by rw [← hHX]
        _ = (H ^ 2 - 2 * H) * X := by noncomm_ring
    have hEFHH : E * F * H * H = H ^ 2 * X := by
      calc X * H * H = (X * H) * H := rfl
        _ = (H * X) * H := by rw [← hHX]
        _ = H * (X * H) := by rw [mul_assoc]
        _ = H * (H * X) := by rw [← hHX]
        _ = H ^ 2 * X := by noncomm_ring
    have hHFHE : H * F * H * E = (H ^ 2 + 2 * H) * (X - H) := by
      calc H * F * H * E = H * (F * H) * E := by noncomm_ring
        _ = H * (H * F + 2 * F) * E := by rw [hFH]
        _ = (H ^ 2 + 2 * H) * (F * E) := by noncomm_ring
        _ = (H ^ 2 + 2 * H) * (X - H) := by rw [hFE]
    have hHFEH : H * F * E * H = H ^ 2 * (X - H) := by
      calc H * F * E * H = H * (X - H) * H := by rw [mul_assoc H F E, hFE]
        _ = H * (X * H - H ^ 2) := by noncomm_ring
        _ = H * (H * X - H ^ 2) := by rw [← hHX]
        _ = H ^ 2 * (X - H) := by noncomm_ring
    have hFHHE : F * H * H * E = (H ^ 2 + 4 * H + 4) * (X - H) := by
      calc F * H * H * E = (H * F + 2 * F) * H * E := by rw [hFH]
        _ = H * (F * H) * E + 2 * (F * H) * E := by noncomm_ring
        _ = H * (H * F + 2 * F) * E + 2 * (H * F + 2 * F) * E := by rw [hFH]
        _ = (H ^ 2 + 4 * H + 4) * (F * E) := by noncomm_ring
        _ = (H ^ 2 + 4 * H + 4) * (X - H) := by rw [hFE]
    have hFHEH : F * H * E * H = (H ^ 2 + 2 * H) * (X - H) := by
      calc F * H * E * H = (H * F + 2 * F) * E * H := by rw [hFH]
        _ = (H + 2) * ((F * E) * H) := by noncomm_ring
        _ = (H + 2) * ((X - H) * H) := by rw [hFE]
        _ = (H + 2) * (X * H - H ^ 2) := by noncomm_ring
        _ = (H + 2) * (H * X - H ^ 2) := by rw [← hHX]
        _ = (H ^ 2 + 2 * H) * (X - H) := by noncomm_ring
    have hFEHH : F * E * H * H = H ^ 2 * (X - H) := by
      calc (F * E) * H * H = (X - H) * H * H := by rw [hFE]
        _ = (X * H) * H - H ^ 3 := by noncomm_ring
        _ = (H * X) * H - H ^ 3 := by rw [← hHX]
        _ = H * (X * H) - H ^ 3 := by noncomm_ring
        _ = H * (H * X) - H ^ 3 := by rw [← hHX]
        _ = H ^ 2 * (X - H) := by noncomm_ring
    have hEEFF : E * E * F * F = X ^ 2 + (H - 2) * X := by
      calc E * E * F * F = E * (E * F) * F := by noncomm_ring
        _ = E * (F * E + H) * F := by rw [show E * F = F * E + H by rw [← hEF]; abel]
        _ = X ^ 2 + (E * H) * F := by dsimp only [X]; noncomm_ring
        _ = X ^ 2 + (H * E - 2 * E) * F := by rw [hEH]
        _ = X ^ 2 + (H - 2) * X := by noncomm_ring
    have hEFFE : E * F * F * E = X ^ 2 - H * X := by
      calc E * F * F * E = X * (F * E) := by simp only [X, mul_assoc]
        _ = X * (X - H) := by rw [hFE]
        _ = X ^ 2 - X * H := by noncomm_ring
        _ = X ^ 2 - H * X := by rw [← hHX]
    have hFEEF : F * E * E * F = X ^ 2 - H * X := by
      calc F * E * E * F = (F * E) * X := by noncomm_ring
        _ = (X - H) * X := by rw [hFE]
        _ = X ^ 2 - H * X := by noncomm_ring
    have hFEFE : F * E * F * E = X ^ 2 - 2 * H * X + H ^ 2 := by
      calc F * E * F * E = (F * E) * (F * E) := by noncomm_ring
        _ = (X - H) * (X - H) := by rw [hFE]
        _ = X ^ 2 - X * H - H * X + H ^ 2 := by noncomm_ring
        _ = X ^ 2 - 2 * H * X + H ^ 2 := by rw [← hHX]; noncomm_ring
    have hFFEE : F * F * E * E = X ^ 2 - 3 * H * X - 2 * X + 2 * H ^ 2 + 2 * H := by
      calc F * F * E * E = F * (F * E) * E := by noncomm_ring
        _ = F * (E * F - H) * E := by rw [hFE]
        _ = (F * E) * (F * E) - (F * H) * E := by noncomm_ring
        _ = (X - H) * (X - H) - (H * F + 2 * F) * E := by rw [hFE, hFH]
        _ = X ^ 2 - X * H - H * X + H ^ 2 - (H + 2) * (F * E) := by noncomm_ring
        _ = X ^ 2 - H * X - H * X + H ^ 2 - (H + 2) * (X - H) := by rw [← hHX, hFE]
        _ = X ^ 2 - 3 * H * X - 2 * X + 2 * H ^ 2 + 2 * H := by noncomm_ring
    have hsum12 : (12 : k) • symH2EF (k := k) E F H =
        (12 * H ^ 2 + 8) * X - (6 * H ^ 3 + 8 * H ^ 2 + 4 * H) := by
      unfold symH2EF
      rw [smul_smul, mul_inv_cancel₀ h12_ne, one_smul]
      rw [show H * H * E * F = H ^ 2 * X by noncomm_ring,
          hHEHF, hHEFH, hEHHF, hEHFH, hEFHH,
          show H * H * F * E = H ^ 2 * (X - H) by rw [mul_assoc (H * H) F E, hFE]; noncomm_ring,
          hHFHE, hHFEH, hFHHE, hFHEH, hFEHH]
      noncomm_ring
    have hsum6 : (6 : k) • symE2F2 (k := k) E F =
        6 * X ^ 2 - (6 * H + 4) * X + (3 * H ^ 2 + 2 * H) := by
      unfold symE2F2
      rw [smul_smul, mul_inv_cancel₀ h6_ne, one_smul]
      rw [hEEFF, show E * F * E * F = X ^ 2 by dsimp only [X]; rw [sq, mul_assoc],
        hEFFE, hFEEF, hFEFE, hFFEE]
      noncomm_ring
    have h3eq : (3 : k) • symC2 (k := k) E F H =
        (3 : k) • casimirElem (k := k) E F H ^ 2 - (4 : k) • casimirElem (k := k) E F H := by
      unfold symC2
      have h8 : (3 : k) • ((8 : A) * symH2EF (k := k) E F H) =
          (2 : A) * ((12 : k) • symH2EF (k := k) E F H) := by
        simp only [Algebra.smul_def, map_ofNat]
        rw [← mul_assoc, ← mul_assoc]; norm_num
      have h16 : (3 : k) • ((16 : A) * symE2F2 (k := k) E F) =
          (8 : A) * ((6 : k) • symE2F2 (k := k) E F) := by
        simp only [Algebra.smul_def, map_ofNat]
        rw [← mul_assoc, ← mul_assoc]; norm_num
      rw [smul_add, smul_add, h8, h16, hsum12, hsum6, hΩ_eq]
      simp only [Algebra.smul_def, map_ofNat]
      have hXH : X * H = H * X := hHX.symm
      have hXH2 : X * H ^ 2 = H ^ 2 * X := by rw [sq, ← mul_assoc, hXH, mul_assoc, hXH, ← mul_assoc]
      calc 3 * H ^ 4 + 2 * ((12 * H ^ 2 + 8) * X - (6 * H ^ 3 + 8 * H ^ 2 + 4 * H)) +
              8 * (6 * X ^ 2 - (6 * H + 4) * X + (3 * H ^ 2 + 2 * H))
          = 3 * (H ^ 2 + 4 * X - 2 * H) ^ 2 - 4 * (H ^ 2 + 4 * X - 2 * H) := by
              rw [show (H ^ 2 + 4 * X - 2 * H) ^ 2 = H ^ 4 + 4 * H ^ 2 * X - 2 * H ^ 3 +
                  4 * (X * H ^ 2) + 16 * X ^ 2 - 8 * (X * H) - 2 * H ^ 3 - 8 * H * X + 4 * H ^ 2 by
                rw [sq]; noncomm_ring]
              rw [hXH2, hXH]
              noncomm_ring
        _ = _ := by rw [← hΩ_eq]
    calc symC2 (k := k) E F H
        = (3 : k)⁻¹ • ((3 : k) • symC2 (k := k) E F H) := by rw [smul_smul, inv_mul_cancel₀ h3_ne, one_smul]
      _ = (3 : k)⁻¹ • ((3 : k) • casimirElem (k := k) E F H ^ 2 - (4 : k) • casimirElem (k := k) E F H) := by rw [h3eq]
      _ = casimirElem (k := k) E F H ^ 2 - (4 / 3 : k) • casimirElem (k := k) E F H := by
          rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h3_ne, one_smul,
            show (3 : k)⁻¹ * 4 = 4 / 3 by ring]
  refine ⟨⟨hΩE, hΩF, hΩH⟩, hsym, by rw [hsym]; abel⟩

private lemma duflo_evals {k : Type} [Field k] [CharZero k] :
    dufloOp (1 : MvPolynomial (Fin 3) k) = 1 ∧
    dufloOp (casimirPoly k) = casimirPoly k + 1 ∧
    dufloOp (casimirPoly k ^ 2) = casimirPoly k ^ 2 + (10 / 3 : k) • casimirPoly k + 1 := by
  have hp0 : ∀ i : Fin 3, MvPolynomial.pderiv i (1 : MvPolynomial (Fin 3) k) = 0 := fun i => by simp
  have hc0 : MvPolynomial.pderiv (0 : Fin 3) (casimirPoly k) = 4 * MvPolynomial.X 1 := by
    unfold casimirPoly
    simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, pderiv_4_3]; ring
  have hc1 : MvPolynomial.pderiv (1 : Fin 3) (casimirPoly k) = 4 * MvPolynomial.X 0 := by
    unfold casimirPoly
    simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, pderiv_4_3]
  have hc2 : MvPolynomial.pderiv (2 : Fin 3) (casimirPoly k) = 2 * MvPolynomial.X 2 := by
    unfold casimirPoly
    simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, pderiv_4_3]; ring
  have hlapC : casimirLap (casimirPoly k) = 6 := by
    unfold casimirLap; rw [hc2, hc1]
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, pderiv_2_3, pderiv_4_3]; norm_num
  have hlapConst : ∀ c : k, casimirLap (MvPolynomial.C c : MvPolynomial (Fin 3) k) = 0 := fun c => by
    unfold casimirLap; simp
  have hlapC2 : casimirLap (casimirPoly k ^ 2) = (20 : k) • casimirPoly k := by
    unfold casimirLap
    have hd2 : MvPolynomial.pderiv (2 : Fin 3) (casimirPoly k ^ 2) = 2 * casimirPoly k * (2 * MvPolynomial.X 2) := by
      simp only [sq, Derivation.leibniz, smul_eq_mul, hc2]; ring
    have hd1 : MvPolynomial.pderiv (1 : Fin 3) (casimirPoly k ^ 2) = 2 * casimirPoly k * (4 * MvPolynomial.X 0) := by
      simp only [sq, Derivation.leibniz, smul_eq_mul, hc1]; ring
    rw [hd2, hd1]
    simp only [Derivation.leibniz, smul_eq_mul, hc0, hc2,
      MvPolynomial.pderiv_X, pderiv_2_3, pderiv_4_3, Pi.single_apply,
      Fin.reduceEq, ite_false, ite_true, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_ofNat]
    unfold casimirPoly; ring
  have hlap2C2 : casimirLap (casimirLap (casimirPoly k ^ 2)) = 120 := by
    rw [hlapC2]
    have hsm : casimirLap ((20 : k) • casimirPoly k) = (20 : k) • casimirLap (casimirPoly k) := by
      unfold casimirLap; simp [smul_add]
    rw [hsm, hlapC, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_ofNat]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold dufloOp
    have h1 : casimirLap (1 : MvPolynomial (Fin 3) k) = 0 := by simpa using hlapConst 1
    have h0 : casimirLap (0 : MvPolynomial (Fin 3) k) = 0 := by simpa using hlapConst 0
    rw [h1, h0]; simp
  · unfold dufloOp
    have h6 : casimirLap (6 : MvPolynomial (Fin 3) k) = 0 := by
      rw [show (6 : MvPolynomial (Fin 3) k) = MvPolynomial.C (6 : k) from (map_ofNat _ 6).symm]
      exact hlapConst 6
    rw [hlapC, h6]
    simp only [smul_zero, add_zero, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [mul_zero, add_zero, ← map_ofNat (MvPolynomial.C (σ := Fin 3) (R := k)) 6, ← map_mul,
      inv_mul_cancel₀ (by norm_num : (6 : k) ≠ 0), map_one]
  · unfold dufloOp
    rw [hlap2C2, hlapC2, smul_smul,
      show (6 : k)⁻¹ * 20 = 10 / 3 by norm_num,
      show (120 : k)⁻¹ • (120 : MvPolynomial (Fin 3) k) = 1 by
        rw [show (120 : MvPolynomial (Fin 3) k) = (120 : k) • 1 by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_ofNat, mul_one],
          smul_smul, inv_mul_cancel₀ (by norm_num : (120 : k) ≠ 0), one_smul]]

end OMAMo231284Proof

theorem OMA.solution : type_of% @OMA.S_mo_231284.main := by
  intro k _ _
  refine ⟨?_, OMAMo231284Proof.poisson_props, ?_, OMAMo231284Proof.duflo_evals, ?_⟩
  · intro g _ _
    exact ⟨OMAMo231284Proof.scaled_comm_zero, OMAMo231284Proof.scaled_equiv_ne_zero⟩
  · intro A _ _ E F H h
    exact OMAMo231284Proof.sl2_sym_identities E F H h
  · letI : LieRing (Matrix (Fin 2) (Fin 2) k) := LieRing.ofAssociativeRing
    letI : LieAlgebra k (Matrix (Fin 2) (Fin 2) k) := LieAlgebra.ofAssociativeAlgebra
    letI : LieRing (UniversalEnvelopingAlgebra k (sl2Sub k)) := LieRing.ofAssociativeRing
    letI : LieAlgebra k (UniversalEnvelopingAlgebra k (sl2Sub k)) := LieAlgebra.ofAssociativeAlgebra
    let E : UniversalEnvelopingAlgebra k (sl2Sub k) := UniversalEnvelopingAlgebra.ι k (sl2E k)
    let F : UniversalEnvelopingAlgebra k (sl2Sub k) := UniversalEnvelopingAlgebra.ι k (sl2F k)
    let H : UniversalEnvelopingAlgebra k (sl2Sub k) := UniversalEnvelopingAlgebra.ι k (sl2H k)
    let Ω : UniversalEnvelopingAlgebra k (sl2Sub k) := casimirElem (k := k) E F H
    have htriple : IsSl2Triple (k := k) E F H := by
      refine ⟨?_, ?_, ?_⟩
      · have hlie : ⁅sl2H k, sl2E k⁆ = (2 : k) • sl2E k := by
          apply Subtype.ext; ext i j
          change ((sl2H k).val * (sl2E k).val - (sl2E k).val * (sl2H k).val) i j = _
          fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
        have hi := ((UniversalEnvelopingAlgebra.ι k).map_lie (sl2H k) (sl2E k)).symm
        rw [hlie, map_smul] at hi
        exact hi.trans (by rw [Algebra.smul_def, map_ofNat])
      · have hlie : ⁅sl2H k, sl2F k⁆ = (-2 : k) • sl2F k := by
          apply Subtype.ext; ext i j
          change ((sl2H k).val * (sl2F k).val - (sl2F k).val * (sl2H k).val) i j = _
          fin_cases i <;> fin_cases j <;> simp [sl2H, sl2F] <;> norm_num
        have hi := ((UniversalEnvelopingAlgebra.ι k).map_lie (sl2H k) (sl2F k)).symm
        rw [hlie, map_smul] at hi
        exact hi.trans (by rw [Algebra.smul_def, map_neg, map_ofNat])
      · have hlie : ⁅sl2E k, sl2F k⁆ = sl2H k := by
          apply Subtype.ext; ext i j
          change ((sl2E k).val * (sl2F k).val - (sl2F k).val * (sl2E k).val) i j = _
          fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F, sl2H, Matrix.mul_apply, Fin.sum_univ_two]
        have hi := (UniversalEnvelopingAlgebra.ι k).map_lie (sl2E k) (sl2F k)
        rw [hlie] at hi
        exact hi.symm
    obtain ⟨⟨hΩE, hΩF, hΩH⟩, hsym, hdiff⟩ := OMAMo231284Proof.sl2_sym_identities E F H htriple
    have hcent : Ω ∈ Subalgebra.center k (UniversalEnvelopingAlgebra k (sl2Sub k)) := by
      rw [Subalgebra.mem_center_iff]
      let C : Subalgebra k (UniversalEnvelopingAlgebra k (sl2Sub k)) :=
        { carrier := {a | a * Ω = Ω * a}
          mul_mem' := fun ha hb => by
            change _ * Ω = Ω * _; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
          one_mem' := by change 1 * Ω = Ω * 1; simp
          add_mem' := fun ha hb => by
            change _ * Ω = Ω * _; rw [add_mul, mul_add, ha, hb]
          zero_mem' := by change 0 * Ω = Ω * 0; simp
          algebraMap_mem' := fun c => by
            change algebraMap k _ c * Ω = Ω * algebraMap k _ c; exact Algebra.commutes c Ω }
      have hgen : ∀ x : sl2Sub k, UniversalEnvelopingAlgebra.ι k x ∈ C := by
        intro x
        have htr : x.val 0 0 + x.val 1 1 = 0 := by
          have hx := x.prop; change Matrix.trace x.val = 0 at hx
          simpa [Matrix.trace_fin_two] using hx
        have hx : x = x.val 0 1 • sl2E k + x.val 1 0 • sl2F k + x.val 0 0 • sl2H k := by
          apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F, sl2H]
          linear_combination htr
        rw [hx, map_add, map_add, map_smul, map_smul, map_smul]
        exact C.add_mem (C.add_mem (C.smul_mem hΩE.symm _) (C.smul_mem hΩF.symm _)) (C.smul_mem hΩH.symm _)
      letI : LieRing C := LieRing.ofAssociativeRing
      letI : LieAlgebra k C := LieAlgebra.ofAssociativeAlgebra
      let incl : sl2Sub k →ₗ⁅k⁆ C :=
        { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι k x, hgen x⟩
          map_add' := fun x y => Subtype.ext (map_add _ x y)
          map_smul' := fun c x => Subtype.ext (map_smul _ c x)
          map_lie' := fun {x y} => Subtype.ext ((UniversalEnvelopingAlgebra.ι k).map_lie x y) }
      have hid : C.val.comp (UniversalEnvelopingAlgebra.lift k incl) =
          AlgHom.id k (UniversalEnvelopingAlgebra k (sl2Sub k)) := by
        apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro x
        simp [incl, UniversalEnvelopingAlgebra.lift_ι_apply]
      intro a
      have ha : a = (UniversalEnvelopingAlgebra.lift k incl a).val :=
        (AlgHom.congr_fun hid a).symm
      rw [ha]; exact (UniversalEnvelopingAlgebra.lift k incl a).prop
    have hΩ_ne : Ω ≠ 0 := by
      intro h0
      let ρ := UniversalEnvelopingAlgebra.lift k (sl2Sub k).incl
      have hρ := congr_arg ρ h0
      have hρE : ρ E = (sl2E k).val := UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
      have hρF : ρ F = (sl2F k).val := UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
      have hρH : ρ H = (sl2H k).val := UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
      simp only [Ω, casimirElem, map_add, map_mul, map_pow, map_ofNat, map_zero,
        hρE, hρF, hρH] at hρ
      have h00 := congr_fun (congr_fun hρ 0) 0
      simp [sl2E, sl2F, sl2H, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply] at h00
      norm_num at h00
    have hne : symC2 (k := k) E F H ≠ Ω ^ 2 := by
      intro heq
      rw [heq, sub_self] at hdiff
      have h43 : (4 / 3 : k) ≠ 0 := by norm_num
      exact hΩ_ne ((smul_eq_zero.mp hdiff.symm).resolve_left h43)
    refine ⟨htriple, hcent, hΩ_ne, hne, ?_⟩
    dsimp only
    simp only [Fin.reduceEq, ite_false, ite_true, one_smul]
    rw [hsym, show (1 : UniversalEnvelopingAlgebra k (sl2Sub k)) + (10 / 3 : k) • Ω +
        (Ω ^ 2 - (4 / 3 : k) • Ω) = Ω ^ 2 + ((10 / 3 : k) - (4 / 3 : k)) • Ω + 1 by
          rw [sub_smul]; abel]
    rw [show (10 / 3 : k) - (4 / 3 : k) = 2 by norm_num,
      show (2 : k) • Ω = 2 * Ω by rw [Algebra.smul_def, map_ofNat]]
    noncomm_ring

import OMAStatements.S_mo_111605
import Mathlib

namespace OMA_H_S
open OMA.S_mo_111605

universe u

lemma deg_one {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : Function.Surjective φ)
    (p : PrimeSpectrum S) : degree φ p = 1 := by
  unfold degree
  letI := (Ideal.ResidueField.map (p.asIdeal.comap φ) p.asIdeal φ rfl).toAlgebra
  have hs : Function.Surjective (algebraMap (p.asIdeal.comap φ).ResidueField p.asIdeal.ResidueField) := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S ⧸ p.asIdeal) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, rfl⟩ := hφ a
    obtain ⟨b, rfl⟩ := hφ b
    refine ⟨algebraMap R (p.asIdeal.comap φ).ResidueField a / algebraMap R (p.asIdeal.comap φ).ResidueField b, ?_⟩
    rw [map_div₀]
    simp only [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap]
    rfl
  have e := LinearEquiv.ofBijective (Algebra.linearMap (p.asIdeal.comap φ).ResidueField p.asIdeal.ResidueField)
    ⟨(algebraMap (p.asIdeal.comap φ).ResidueField p.asIdeal.ResidueField).injective, hs⟩
  rw [← e.finrank_eq, Module.finrank_self]

lemma push_single {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (p : PrimeSpectrum S) (n : ℤ) :
    push φ (Finsupp.single p n) = Finsupp.single (⟨p.asIdeal.comap φ, inferInstance⟩ : PrimeSpectrum R) ((degree φ p : ℤ) * n) := by
  simp [push]

lemma map_comp' {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T)
    (I : Ideal R) (J : Ideal S) (K : Ideal T) [I.IsPrime] [J.IsPrime] [K.IsPrime]
    (h1 : I = J.comap φ) (h2 : J = K.comap ψ) (h3 : I = K.comap (ψ.comp φ)) :
    Ideal.ResidueField.map I K (ψ.comp φ) h3 =
      (Ideal.ResidueField.map J K ψ h2).comp (Ideal.ResidueField.map I J φ h1) := by
  apply Ideal.ResidueField.ringHom_ext
  refine RingHom.ext fun r => ?_
  simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]

lemma deg_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T)
    (p : PrimeSpectrum T) :
    degree (ψ.comp φ) p = degree φ ⟨p.asIdeal.comap ψ, inferInstance⟩ * degree ψ p := by
  unfold degree
  letI a1 := (Ideal.ResidueField.map (p.asIdeal.comap (ψ.comp φ)) (p.asIdeal.comap ψ) φ rfl).toAlgebra
  letI a2 := (Ideal.ResidueField.map (p.asIdeal.comap ψ) p.asIdeal ψ rfl).toAlgebra
  letI a3 := (Ideal.ResidueField.map (p.asIdeal.comap (ψ.comp φ)) p.asIdeal (ψ.comp φ) rfl).toAlgebra
  have : IsScalarTower (p.asIdeal.comap (ψ.comp φ)).ResidueField (p.asIdeal.comap ψ).ResidueField
      p.asIdeal.ResidueField := by
    apply IsScalarTower.of_algebraMap_eq'
    exact map_comp' φ ψ _ _ _ rfl rfl rfl
  exact (Module.finrank_mul_finrank (p.asIdeal.comap (ψ.comp φ)).ResidueField
    (p.asIdeal.comap ψ).ResidueField p.asIdeal.ResidueField).symm

end OMA_H_S

open OMA.S_mo_111605 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_111605.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _
    have hp : ∀ x : FieldPoint R, (RingHom.ker x.hom).IsPrime := fun x => RingHom.ker_isPrime _
    let f : Quot (Extends (R := R)) → PrimeSpectrum R :=
      Quot.lift (fun x => ⟨RingHom.ker x.hom, hp x⟩) (by
        rintro x y ⟨ι, h⟩
        apply PrimeSpectrum.ext
        change RingHom.ker x.hom = RingHom.ker y.hom
        rw [← h]
        ext r
        simp [RingHom.mem_ker, map_eq_zero])
    let g : PrimeSpectrum R → Quot (Extends (R := R)) := fun p =>
      Quot.mk _ { K := p.asIdeal.ResidueField, hom := algebraMap R p.asIdeal.ResidueField }
    refine ⟨⟨f, g, ?_, ?_⟩, fun x => rfl⟩
    · intro q
      induction q using Quot.ind with
      | _ x =>
        have := hp x
        apply Quot.sound
        refine ⟨Ideal.ResidueField.lift (RingHom.ker x.hom) x.hom le_rfl (fun r hr => IsUnit.mk0 (x.hom r) (fun h => hr (RingHom.mem_ker.mpr h))), ?_⟩
        · ext r
          exact Ideal.ResidueField.lift_algebraMap (RingHom.ker x.hom) x.hom le_rfl
            (fun r hr => IsUnit.mk0 (x.hom r) (fun h => hr (RingHom.mem_ker.mpr h))) r
    · intro p
      apply PrimeSpectrum.ext
      exact Ideal.ker_algebraMap_residueField p.asIdeal
  · intro R _
    apply Finsupp.addHom_ext
    intro p n
    rw [push_single, deg_one _ (fun x => ⟨x, rfl⟩)]
    simp
  · intro R S T _ _ _ φ ψ
    apply Finsupp.addHom_ext
    intro p n
    rw [AddMonoidHom.comp_apply, push_single, push_single, push_single, deg_comp]
    push_cast
    rw [mul_assoc]
    rfl
  · intro R S _ _ φ hφ
    refine ⟨deg_one φ hφ, ?_⟩
    have : push φ = Finsupp.mapDomain.addMonoidHom (PrimeSpectrum.comap φ) := by
      apply Finsupp.addHom_ext
      intro p n
      rw [push_single, deg_one φ hφ]
      simp [Finsupp.mapDomain_single]
      rfl
    rw [this]
    exact Finsupp.mapDomain_injective (PrimeSpectrum.comap_injective_of_surjective φ hφ)

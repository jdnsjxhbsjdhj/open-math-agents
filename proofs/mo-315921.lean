import OMAStatements.S_mo_315921
import Mathlib

open Polynomial IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_315921.main := by
  intro R _ _ S _ _ _ φ₀
  have hp : (RingHom.ker φ₀).IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hg, H⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker φ₀)
  have P : StandardEtalePresentation R (Localization.Away g) :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let ρ : R →ₐ[R] ResidueField R := Algebra.ofId R _
  have hρ : ∀ r, ρ r = residue R r := fun r => rfl
  have key : ∀ {T : Type} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T), IsUnit (φ g) →
      ∃ ψ : Localization.Away g →ₐ[R] T, ∀ s, ψ (algebraMap S _ s) = φ s := by
    intro T _ _ φ h
    exact ⟨IsLocalization.Away.liftAlgHom (f := φ) g h, fun s => by simp⟩
  have hg0 : φ₀ g ≠ 0 := fun h => hg h
  obtain ⟨ψ₀, hψ₀⟩ := key φ₀ (isUnit_iff_ne_zero.mpr hg0)
  have hm := P.hasMap.map ψ₀
  have hE : ∀ ψ₁ ψ₂ : Localization.Away g →ₐ[R] ResidueField R,
      (∀ s, ψ₁ (algebraMap S _ s) = ψ₂ (algebraMap S _ s)) → ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ h
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext s
    exact h s
  have hunit : ∀ r : R, residue R r ≠ 0 → IsUnit r := fun r h =>
    (residue_ne_zero_iff_isUnit r).mp h
  have hens : ∀ f : R[X], f.Monic → ∀ a₀ : ResidueField R, aeval a₀ f = 0 →
      aeval a₀ (derivative f) ≠ 0 → ∃ a : R, f.IsRoot a ∧ residue R a = a₀ :=
    ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp inferInstance
  obtain ⟨a, ha, ha'⟩ := hens P.f P.monic_f (ψ₀ P.x)
    hm.1 hm.isUnit_derivative_f.ne_zero
  have hma : P.HasMap a := by
    refine ⟨by simpa [aeval_def] using ha, hunit _ ?_⟩
    rw [← hρ, ← aeval_algHom_apply, hρ, ha']
    exact hm.2.ne_zero
  let ψ : Localization.Away g →ₐ[R] R := (P.lift a hma).comp P.equivRing.toAlgHom
  have hψx : ψ P.x = a := by simp [ψ]
  have hψ : ρ.comp ψ = ψ₀ := P.hom_ext (by simp [hψx, hρ, ha'])
  refine ⟨ψ.comp (IsScalarTower.toAlgHom R S _), fun x => ?_, ?_⟩
  · rw [← hψ₀, ← hψ]; rfl
  · intro φ hφ
    obtain ⟨χ, hχ⟩ := key φ (hunit _ (by rw [hφ]; exact hg0))
    have h1 : ρ.comp χ = ψ₀ := hE _ _ fun s => by
      rw [hψ₀, ← hφ, ← hχ]; rfl
    have h2 : χ = ψ := by
      apply P.hom_ext
      rw [hψx]
      set b := χ P.x with hb
      have hbr : residue R b = residue R a := by
        rw [ha', ← h1]; rfl
      have hfb : P.f.eval b = 0 := by
        simpa [aeval_def] using (P.hasMap.map χ).1
      have hfa : P.f.eval a = 0 := ha
      have hd : IsUnit (P.f.derivative.eval a) := by
        simpa [aeval_def] using hma.isUnit_derivative_f
      obtain ⟨c, hc⟩ := P.f.binomExpansion a (b - a)
      rw [add_sub_cancel, hfb, hfa] at hc
      have hu : IsUnit (P.f.derivative.eval a + c * (b - a)) := by
        apply hunit
        rw [map_add, map_mul, map_sub, hbr, sub_self, mul_zero, add_zero]
        exact (hd.map _).ne_zero
      have : (P.f.derivative.eval a + c * (b - a)) * (b - a) = 0 := by
        linear_combination -hc
      exact sub_eq_zero.mp ((hu.mul_right_eq_zero).mp this)
    ext s
    rw [← hχ, h2]; rfl

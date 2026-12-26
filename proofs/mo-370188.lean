import OMAStatements.S_mo_370188
import Mathlib

namespace OMA.P_mo_370188
open LaurentPolynomial S_mo_370188

private lemma laurent_unit_eq_C_mul_T {K : Type u} [Field K] (u : (LaurentPolynomial K)ˣ) :
    ∃ (c : Kˣ) (d : ℤ), u.1 = C (c : K) * T d := by
  obtain ⟨n, p, hp⟩ := exists_T_pow u.1
  obtain ⟨m, q, hq⟩ := exists_T_pow u.inv
  have : p * q = Polynomial.X ^ (n + m) := Polynomial.toLaurent_injective (by
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, u.val_inv, one_mul, ← T_add,
      Nat.cast_add])
  obtain ⟨i, -, w, hw⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro q this)
  obtain ⟨r, hr, hc⟩ := Polynomial.isUnit_iff.mp (w⁻¹).isUnit
  refine ⟨hr.unit, i - n, (isUnit_T (n : ℤ)).mul_left_inj.1 ?_⟩
  rw [← hp, mul_T_assoc, sub_add_cancel, ← Polynomial.toLaurent_C_mul_X_pow, hr.unit_spec, hc,
    mul_comm, ← hw, Units.mul_inv_cancel_right]

private noncomputable def laurentDeg {K : Type u} [Field K] : (LaurentPolynomial K)ˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun u => Multiplicative.ofAdd (u.1.degree.unbotD 0)) fun u v => by
    obtain ⟨a, m, hu⟩ := laurent_unit_eq_C_mul_T u
    obtain ⟨b, n, hv⟩ := laurent_unit_eq_C_mul_T v
    simp only [Units.val_mul, hu, hv]
    rw [mul_mul_mul_comm, ← map_mul C, ← T_add, degree_C_mul_T _ _ (mul_ne_zero a.ne_zero b.ne_zero),
      degree_C_mul_T _ _ a.ne_zero, degree_C_mul_T _ _ b.ne_zero]
    rfl

private lemma laurentDeg_TUnit {K : Type u} [Field K] (d : ℤ) :
    laurentDeg (TUnit K d) = Multiplicative.ofAdd d := by
  simp [laurentDeg, TUnit]

private lemma ker_laurentDeg_eq {K : Type u} [Field K] : laurentDeg.ker = coboundarySubgroup K := by
  refine le_antisymm (fun u hu => ?_) (sup_le ?_ ?_)
  · obtain ⟨c, d, h⟩ := laurent_unit_eq_C_mul_T u
    obtain rfl : d = 0 := by simpa [laurentDeg, h] using hu
    exact Subgroup.mem_sup_left ⟨Units.map Polynomial.C.toMonoidHom c, trivial,
      Units.ext (by simp [h, res₀])⟩
  all_goals
    rintro _ ⟨g, -, rfl⟩
    obtain ⟨r, hr, hc⟩ := Polynomial.isUnit_iff.mp g.isUnit
    simp [laurentDeg, res₀, res₁, ← hc, degree_C hr.ne_zero]

end OMA.P_mo_370188

theorem OMA.solution : type_of% @OMA.S_mo_370188.main := by
  intro K _
  have hT1_ne : (OMA.S_mo_370188.TUnit K 1 : OMA.S_mo_370188.PicP1 K) ≠ 1 := by
    simp [← OMA.P_mo_370188.ker_laurentDeg_eq, OMA.P_mo_370188.laurentDeg_TUnit]
  have : IsPrincipalIdealRing (LaurentPolynomial K) := ⟨fun I => IsLocalization.map_under
    (.powers (Polynomial.X (R := K))) _ I ▸ (IsPrincipalIdealRing.principal _).map_ringHom _⟩
  refine ⟨inferInstance, inferInstance,
    ⟨(QuotientGroup.quotientMulEquivOfEq OMA.P_mo_370188.ker_laurentDeg_eq.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective OMA.P_mo_370188.laurentDeg fun z =>
        ⟨_, OMA.P_mo_370188.laurentDeg_TUnit z⟩)⟩,
    hT1_ne, fun ⟨f, hf⟩ => hT1_ne (hf (Subsingleton.elim _ _)), fun X U₀ U₁ hcov F =>
    (and_iff_left_of_imp fun H ⟨eTop⟩ ⟨e₀⟩ ⟨e₁⟩ hF => ?_).2 fun hF s₁ s₂ h =>
      TopCat.Sheaf.eq_of_locally_eq₂ ⟨F, hF⟩ _ _ hcov.ge _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  have := e₀.subsingleton
  have := e₁.subsingleton
  exact hT1_ne (eTop.symm.injective (H hF (Subsingleton.elim _ _)))

import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
The global Artin map supplies an ideal character by composition with the induced
character on the abelianization. The central character follows from relative
Frobenius, quadratic prime splitting, and the action on the third roots of unity.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Real NumberField
open scoped Classical Pointwise

private def FrobeniusAt {L : Subfield ℂ} (P : Ideal (𝓞 L))
    (g : L ≃ₐ[ℚ] L) (n : ℕ) : Prop :=
  ∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g (x : L) ∧ y - x ^ n ∈ P

private noncomputable def primeBelow {F L : Subfield ℂ} (hFL : F ≤ L) (P : Ideal (𝓞 L)) : Ideal (𝓞 F) :=
  P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL))

private noncomputable def modulusNorm (F : Subfield ℂ) [NumberField F] (𝔣 : Ideal (𝓞 F)) : ℕ :=
  3 * (discr F).natAbs * Ideal.absNorm 𝔣


private def coprimeIdeals {R : Type*} [CommRing R] (𝔣 : Ideal R) : Submonoid (Ideal R) where
  carrier := {J | IsCoprime J 𝔣}
  one_mem' := isCoprime_one_left
  mul_mem' := IsCoprime.mul_left

-- Global Artin reciprocity for the maximal abelian subextension of L over F.
-- The finite modulus includes the primes of the absolute discriminant of L.
-- For a proof of the reciprocity input in a separate library, see
-- ClassFieldTheory.finiteAbelianGlobalReciprocity and InfinitePlaceArtin in NYLL.
def H1 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (A : Subgroup (L ≃ₐ[ℚ] L)) (τ : L ≃ₐ[ℚ] L)
    (F : Subfield ℂ) [NumberField F] (hFL : F ≤ L) (σ_F : F ≃ₐ[ℚ] F),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    A.index = 2 → τ ∉ A → Module.finrank ℚ F = 2 →
    (∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x) →
    σ_F ≠ 1 → (∀ x : F, (σ_F x : ℂ) = (τ ⟨(x : ℂ), hFL x.2⟩ : ℂ)) →
    let σ_O := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    ∃ (𝔣 : Ideal (𝓞 F)) (artin : coprimeIdeals 𝔣 →* Abelianization A),
      𝔣 ≠ ⊥ ∧ 𝔣 ≠ ⊤ ∧ 𝔣.map σ_O = 𝔣 ∧ (discr L).natAbs ∣ Ideal.absNorm 𝔣 ∧
      Function.Surjective artin ∧
      (∀ (a b : A) (J J' : coprimeIdeals 𝔣), b.1 = τ⁻¹ * a.1 * τ →
        J'.1 = J.1.map σ_O → artin J = Abelianization.of a → artin J' = Abelianization.of b) ∧
      (∀ (α : 𝓞 F), α ≠ 0 → α - 1 ∈ 𝔣 →
        ∃ hα : IsCoprime (Ideal.span {α}) 𝔣,
          (c ∉ A → artin ⟨_, hα⟩ = 1) ∧
          (∀ hcA : c ∈ A, ∀ b : A, b.1 = τ⁻¹ * c * τ →
            artin ⟨_, hα⟩ =
              (if 0 < ((α : F) : ℂ).re then 1 else Abelianization.of ⟨c, hcA⟩) *
              (if 0 < ((σ_O α : F) : ℂ).re then 1 else Abelianization.of b))) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ modulusNorm F 𝔣) →
        ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
          ∀ a : A, FrobeniusAt P a.1 (Ideal.absNorm (primeBelow hFL P)) →
            ∃ hQ : IsCoprime (primeBelow hFL P) 𝔣, artin ⟨_, hQ⟩ = Abelianization.of a)

-- Existence of an arithmetic Frobenius over a rational prime.
def H2 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L] (p : ℕ), p.Prime →
    ∃ (P : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L),
      P.IsMaximal ∧ (p : 𝓞 L) ∈ P ∧ FrobeniusAt P g p

-- Relative Frobenius and factorization in the split and inert cases.
def H3 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (A : Subgroup (L ≃ₐ[ℚ] L)) (τ : L ≃ₐ[ℚ] L)
    (F : Subfield ℂ) [NumberField F] (hFL : F ≤ L) (σ_F : F ≃ₐ[ℚ] F),
    A.index = 2 → τ ∉ A → Module.finrank ℚ F = 2 →
    (∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x) →
    σ_F ≠ 1 → (∀ x : F, (σ_F x : ℂ) = (τ ⟨(x : ℂ), hFL x.2⟩ : ℂ)) →
    ∀ p : ℕ, p.Prime → ¬ (p ∣ (discr F).natAbs) →
      ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
        ∀ g : L ≃ₐ[ℚ] L, FrobeniusAt P g p →
          let Q := primeBelow hFL P
          let J : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
          (g ∈ A → ¬ J.IsPrime ∧ Ideal.absNorm Q = p ∧
            ∃ P' : Ideal (𝓞 L), P'.IsMaximal ∧ (p : 𝓞 L) ∈ P' ∧
              FrobeniusAt P' (τ⁻¹ * g * τ) p ∧
              Ideal.absNorm (primeBelow hFL P') = p ∧ J = Q * primeBelow hFL P') ∧
          (g ∉ A → J.IsPrime ∧ Q = J ∧ Ideal.absNorm Q = p ^ 2 ∧
            FrobeniusAt P (g * g) (p ^ 2))

-- Arithmetic Frobenius action on the quadratic cyclotomic subfield.
def H4 : Prop :=
  ∀ (L : Subfield ℂ) (P : Ideal (𝓞 L)), P.IsMaximal →
    ∀ p : ℕ, p.Prime → p ≠ 3 → (p : 𝓞 L) ∈ P →
      ∀ g : L ≃ₐ[ℚ] L, FrobeniusAt P g p →
        ∀ (s : L), s ^ 2 = -3 → ∀ δ : ℤ, (δ = 1 ∨ δ = -1) →
          g s = (δ : L) * s → δ = if p % 3 = 1 then 1 else -1


section Verification

private theorem member_sq {G : Type*} [Group G] (A : Subgroup G)
    (h : A.index = 2) {g : G} (hg : g ∉ A) : g * g ∈ A :=
  (Subgroup.mul_mem_iff_of_index_two h).mpr (by simp [hg])

private theorem member_conj {G : Type*} [Group G] (A : Subgroup G)
    (h : A.index = 2) {g : G} (hg : g ∈ A) (τ : G) : τ⁻¹ * g * τ ∈ A := by
  simpa [inv_inv] using A.normal_of_index_eq_two h |>.conj_mem g hg τ⁻¹

private theorem frobenius_scalar (h4 : H4)
    {L : Subfield ℂ} {P : Ideal (𝓞 L)} (hP : P.IsMaximal)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hpP : (p : 𝓞 L) ∈ P)
    {g : L ≃ₐ[ℚ] L} (hg : FrobeniusAt P g p)
    (s : L) (hs : s ^ 2 = -3) (v : ℂ) (ha : (g s : ℂ) = v * (s : ℂ)) :
    v = if p % 3 = 1 then 1 else -1 := by
  have hsC : (s : ℂ) ^ 2 = -3 := by
    change (L.subtype s) ^ 2 = -3
    simpa only [map_pow, map_neg, map_ofNat] using congrArg (Subfield.subtype L) hs
  have hgs : (g s) ^ 2 = -3 := by rw [← map_pow, hs, map_neg, map_ofNat]
  have hgsC : (g s : ℂ) ^ 2 = -3 := by
    change (L.subtype (g s)) ^ 2 = -3
    simpa only [map_pow, map_neg, map_ofNat] using congrArg (Subfield.subtype L) hgs
  rw [ha, mul_pow, hsC] at hgsC
  have hv : v ^ 2 = 1 := by linear_combination hgsC / (-3)
  rcases sq_eq_one_iff.mp hv with hv | hv
  · have h1 : g s = (1 : ℤ) * s := by
      apply Subtype.ext
      simpa [hv] using ha
    have hd := h4 L P hP p hp hp3 hpP g hg s hs 1 (Or.inl rfl) h1
    split_ifs at hd ⊢; simp_all
  · have h1 : g s = (-1 : ℤ) * s := by
      apply Subtype.ext
      simpa [hv] using ha
    have hd := h4 L P hP p hp hp3 hpP g hg s hs (-1) (Or.inr rfl) h1
    split_ifs at hd ⊢; simp_all

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 L _ _ c A τ ψ F _ hFL σ_F hc hA hτ hdeg hfix hσne hσ ha hdet hcA
  let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨hs, hdet_in, hdet_out⟩ := hdet
  let s : L := ⟨Complex.I * (sqrt 3 : ℂ), hs⟩
  have hs_sq : s ^ 2 = -3 := by
    apply Subtype.ext
    change (Complex.I * (sqrt 3 : ℂ)) ^ 2 = -3
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsignature (hc' : c ∈ A) (b : A) (hb : b.1 = τ⁻¹ * c * τ) :
      (ψ b : ℂ) = -1 := by
    have he := hdet_in ⟨c, hc'⟩ b hb
    rw [hc s, hcA hc', one_mul] at he
    have he' : -(s : ℂ) = (ψ b : ℂ) * (s : ℂ) := by
      simpa [s, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] using he
    have hn : (s : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne')
    apply mul_right_cancel₀ hn
    simpa only [neg_one_mul] using he'.symm

  let σO := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
  obtain ⟨𝔣, artin, hf, hfproper, hfmap, _, hsurj, hconj, hprincipal, hprime⟩ :=
    h1 L c A τ F hFL σ_F hc hA hτ hdeg hfix hσne hσ
  let ψab := Abelianization.lift ψ
  let χ : Ideal (𝓞 F) → ℂ := fun J =>
    if hJ : IsCoprime J 𝔣 then (ψab (artin ⟨J, hJ⟩) : ℂ) else 0
  have hχ {J : Ideal (𝓞 F)} (hJ : IsCoprime J 𝔣) : χ J = (ψab (artin ⟨J, hJ⟩) : ℂ) :=
    dif_pos hJ
  have htop : χ ⊤ = 1 := by
    rw [← Ideal.one_eq_top, hχ isCoprime_one_left]
    change (ψab (artin 1) : ℂ) = 1
    rw [map_one, map_one, Units.val_one]
  have hzero {J : Ideal (𝓞 F)} (hJ : ¬ IsCoprime J 𝔣) : χ J = 0 := dif_neg hJ
  have hbot : χ ⊥ = 0 := hzero (by simpa [Ideal.isCoprime_iff_sup_eq] using hfproper)
  have hmul (J K : Ideal (𝓞 F)) : χ (J * K) = χ J * χ K := by
    by_cases hJ : IsCoprime J 𝔣 <;> by_cases hK : IsCoprime K 𝔣
    · rw [hχ (hJ.mul_left hK), hχ hJ, hχ hK]
      change (ψab (artin ((⟨J, hJ⟩ : coprimeIdeals 𝔣) * ⟨K, hK⟩)) : ℂ) = _
      rw [map_mul, map_mul, Units.val_mul]
    · rw [hzero (fun h => hK h.of_mul_left_right), hzero hK, mul_zero]
    · rw [hzero (fun h => hJ h.of_mul_left_left), hzero hJ, zero_mul]
    · rw [hzero (fun h => hJ h.of_mul_left_left), hzero hJ, zero_mul]
  have hroot (J : Ideal (𝓞 F)) (hJ : IsCoprime J 𝔣) :
      ∃ m : ℕ, 0 < m ∧ χ J ^ m = 1 := by
    have : Finite (Abelianization A) := inferInstance
    refine ⟨Nat.card (Abelianization A), Nat.card_pos, ?_⟩
    rw [hχ hJ, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  obtain ⟨a, b, hab, hψ⟩ := ha
  obtain ⟨J, hJa⟩ := hsurj (Abelianization.of a)
  have hJcop : IsCoprime (J.1.map σO) 𝔣 := by
    have h := (show IsCoprime J.1 𝔣 from J.2).map (Ideal.mapHom σO)
    change IsCoprime (J.1.map σO) (𝔣.map σO) at h
    rwa [hfmap] at h
  have hχne : χ (J.1.map σO) ≠ χ J.1 := by
    rw [hχ hJcop, hχ J.2, hJa, hconj a b J ⟨_, hJcop⟩ hab rfl hJa]
    exact fun he => hψ (Units.ext he.symm)
  have hsign :
      (c ∉ A → ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1) ∧
      (c ∈ A → ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 →
        χ (Ideal.span {α}) = if 0 < ((σO α : F) : ℂ).re then 1 else -1) := by
    constructor
    · intro hc' α hα hcongr
      obtain ⟨hcop, him, _⟩ := hprincipal α hα hcongr
      rw [hχ hcop, him hc', map_one, Units.val_one]
    · intro hc' α hα hcongr
      obtain ⟨hcop, _, hre⟩ := hprincipal α hα hcongr
      let b : A := ⟨τ⁻¹ * c * τ, member_conj A hA hc' τ⟩
      rw [hχ hcop, hre hc' b rfl, map_mul, Units.val_mul]
      have hfirst :
          (ψab (if 0 < ((α : F) : ℂ).re then 1 else Abelianization.of ⟨c, hc'⟩) : ℂ) = 1 := by
        split_ifs
        · rw [map_one, Units.val_one]
        · exact hcA hc'
      have hsecond :
          (ψab (if 0 < ((σO α : F) : ℂ).re then 1 else Abelianization.of b) : ℂ) =
            if 0 < ((σO α : F) : ℂ).re then 1 else -1 := by
        split_ifs
        · rw [map_one, Units.val_one]
        · exact hsignature hc' b rfl
      rw [hfirst, one_mul, hsecond]
  have hartin (p : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ modulusNorm F 𝔣)
      (P : Ideal (𝓞 L)) (hP : P.IsMaximal) (hpP : (p : 𝓞 L) ∈ P) (a : A)
      (ha : FrobeniusAt P a.1 (Ideal.absNorm (primeBelow hFL P))) :
      χ (primeBelow hFL P) = (ψ a : ℂ) := by
    obtain ⟨hcop, he⟩ := hprime p hp hpM P hP hpP a ha
    rw [hχ hcop, he]
    rfl
  refine ⟨𝔣, χ, hf, hfmap, htop, hbot, hmul, (fun _ => hzero), hroot, ⟨J.1, hχne⟩, hsign, ?_, ?_⟩
  · intro p hp hpM
    have hp3 : p ≠ 3 := fun h => by
      subst p
      exact hpM (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _)
    have hdisc : ¬ p ∣ (discr F).natAbs :=
      fun h => hpM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 3) _)
    obtain ⟨P, g, hP, hpP, hg⟩ := h2 L p hp
    obtain ⟨split, inert⟩ := h3 L A τ F hFL σ_F hA hτ hdeg hfix hσne hσ p hp hdisc P hP hpP g hg
    by_cases hgA : g ∈ A
    · obtain ⟨hJp, hn, P', hP', hpP', hg', hn', heq⟩ := split hgA
      let a : A := ⟨g, hgA⟩
      let b : A := ⟨τ⁻¹ * g * τ, member_conj A hA hgA τ⟩
      have hχa := hartin p hp hpM P hP hpP a (hn.symm ▸ hg)
      have hχb := hartin p hp hpM P' hP' hpP' b (hn'.symm ▸ hg')
      have hsign' := frobenius_scalar h4 hP hp hp3 hpP hg s hs_sq _
        (hdet_in a b rfl)
      rw [if_neg hJp, one_mul, heq, hmul, hχa, hχb, hsign']
    · obtain ⟨hJp, heq, hn, hg₂⟩ := inert hgA
      let b : A := ⟨g * g, member_sq A hA hgA⟩
      have hχb := hartin p hp hpM P hP hpP b (hn.symm ▸ hg₂)
      have hsign' := frobenius_scalar h4 hP hp hp3 hpP hg s hs_sq _
        (hdet_out g hgA b rfl)
      rw [if_pos hJp, ← heq, hχb, ← hsign']
      ring
  · intro p hp hpM P hP hpP _ g hg hgA
    have hdisc : ¬ p ∣ (discr F).natAbs :=
      fun h => hpM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 3) _)
    obtain ⟨split, _⟩ := h3 L A τ F hFL σ_F hA hτ hdeg hfix hσne hσ p hp hdisc P hP
      (by exact_mod_cast hpP) g hg
    exact hartin p hp hpM P hP (by exact_mod_cast hpP) ⟨g, hgA⟩ ((split hgA).2.1.symm ▸ hg)

end Verification

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

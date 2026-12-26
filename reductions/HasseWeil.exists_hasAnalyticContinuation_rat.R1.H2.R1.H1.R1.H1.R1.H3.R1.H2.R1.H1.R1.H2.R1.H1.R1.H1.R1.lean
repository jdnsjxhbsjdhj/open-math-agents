import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a21e8c2de4416a9a66bea77eacdec584ac085071/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean

/-!
The principal-ideal reciprocity law and the prime values specify the
Artin map. Relative Chebotarev yields surjectivity. Equivariance on
arbitrary ideals follows by unique factorisation and compatibility of
relative Frobenius elements at conjugate primes.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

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

/-- Reciprocity for ideals prime to a stable modulus, with the signs at infinity. -/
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
      (∀ (α : 𝓞 F), α ≠ 0 → α - 1 ∈ 𝔣 →
        ∃ hα : IsCoprime (Ideal.span {α}) 𝔣,
          (c ∉ A → artin ⟨_, hα⟩ = 1) ∧
          (∀ hcA : c ∈ A, ∀ b : A, b.1 = τ⁻¹ * c * τ →
            artin ⟨_, hα⟩ =
              (if 0 < ((α : F) : ℂ).re then 1 else Abelianization.of ⟨c, hcA⟩) *
              (if 0 < ((σ_O α : F) : ℂ).re then 1 else Abelianization.of b))) ∧
      (∀ (P : Ideal (𝓞 L)), P.IsMaximal →
        ∀ a : A, FrobeniusAt P a.1 (Ideal.absNorm (primeBelow hFL P)) →
        ∀ hQ : IsCoprime (primeBelow hFL P) 𝔣, artin ⟨_, hQ⟩ = Abelianization.of a)

/-- Existence of primes with prescribed relative Frobenius outside a finite set. -/
def H2 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (A : Subgroup (L ≃ₐ[ℚ] L)) (τ : L ≃ₐ[ℚ] L)
    (F : Subfield ℂ) [NumberField F] (hFL : F ≤ L) (σ_F : F ≃ₐ[ℚ] F),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    A.index = 2 → τ ∉ A → Module.finrank ℚ F = 2 →
    (∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x) →
    σ_F ≠ 1 → (∀ x : F, (σ_F x : ℂ) = (τ ⟨(x : ℂ), hFL x.2⟩ : ℂ)) →
    ∀ a : A, ∀ m : ℕ, m ≠ 0 →
      ∃ (p : ℕ) (P : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ m ∧ P.IsMaximal ∧ (p : 𝓞 L) ∈ P ∧
        FrobeniusAt P a.1 (Ideal.absNorm (primeBelow hFL P))

/-- Relative Frobenius at a prime and its conjugate. -/
def H3 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (A : Subgroup (L ≃ₐ[ℚ] L)) (τ : L ≃ₐ[ℚ] L)
    (F : Subfield ℂ) [NumberField F] (hFL : F ≤ L) (σ_F : F ≃ₐ[ℚ] F),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    A.index = 2 → τ ∉ A → Module.finrank ℚ F = 2 →
    (∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x) →
    σ_F ≠ 1 → (∀ x : F, (σ_F x : ℂ) = (τ ⟨(x : ℂ), hFL x.2⟩ : ℂ)) →
    let σ_O := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    ∀ (Q : Ideal (𝓞 F)), Prime Q →
      ∃ (P P' : Ideal (𝓞 L)) (a b : A), P.IsMaximal ∧ P'.IsMaximal ∧
        primeBelow hFL P = Q ∧ primeBelow hFL P' = Q.map σ_O ∧
        FrobeniusAt P a.1 (Ideal.absNorm (primeBelow hFL P)) ∧
        FrobeniusAt P' b.1 (Ideal.absNorm (primeBelow hFL P')) ∧
        b.1 = τ⁻¹ * a.1 * τ

private lemma congruent_map {F : Subfield ℂ} {𝔣 : Ideal (𝓞 F)}
    (σ : 𝓞 F ≃+* 𝓞 F) (hσ : 𝔣.map σ = 𝔣)
    {J : Ideal (𝓞 F)} (hJ : IsCoprime J 𝔣) : IsCoprime (J.map σ) 𝔣 := by
  rw [Ideal.isCoprime_iff_sup_eq, ← hσ, ← Ideal.map_sup, hJ.sup_eq, Ideal.map_top]

private lemma coprime_below {L F : Subfield ℂ} [NumberField F]
    (hFL : F ≤ L) (𝔣 : Ideal (𝓞 F)) (P : Ideal (𝓞 L))
    {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ Ideal.absNorm 𝔣) (hpP : (p : 𝓞 L) ∈ P) :
    IsCoprime (primeBelow hFL P) 𝔣 := by
  have hpQ : (p : 𝓞 F) ∈ primeBelow hFL P := by
    simpa [primeBelow, Ideal.mem_comap] using hpP
  have hco : IsCoprime (p : 𝓞 F) (Ideal.absNorm 𝔣 : 𝓞 F) := by
    simpa only [map_natCast] using (hp.coprime_iff_not_dvd.mpr h).isCoprime.map (Int.castRingHom (𝓞 F))
  obtain ⟨a, b, hab⟩ := hco
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_, Ideal.mul_mem_left _ a hpQ, _, Ideal.mul_mem_left _ b 𝔣.absNorm_mem, hab⟩

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hrec hcheb hfrob L _ _ c A τ F _ hFL σ hc hA hτ hdeg hfix hσ hrestrict
  let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  obtain ⟨𝔣, art, hne, hprop, hstable, hdisc, hprincipal, hprime⟩ :=
    hrec L c A τ F hFL σ hc hA hτ hdeg hfix hσ hrestrict
  have coverage := hcheb L c A τ F hFL σ hc hA hτ hdeg hfix hσ hrestrict
  have lift := hfrob L c A τ F hFL σ hc hA hτ hdeg hfix hσ hrestrict
  letI : A.Normal := Subgroup.normal_of_index_eq_two hA
  let φ := (MulAut.conjNormal (H := A) τ).symm.toMonoidHom
  let ψ := Abelianization.map φ
  have hψ (a b : A) (hb : b.1 = τ⁻¹ * a.1 * τ) :
      ψ (Abelianization.of a) = Abelianization.of b := by
    change Abelianization.map φ _ = _
    rw [Abelianization.map_of]
    apply congrArg Abelianization.of
    exact Subtype.ext ((MulAut.conjNormal_symm_apply τ a).trans hb.symm)
  have hmap (J : Ideal (𝓞 F)) (hJ : IsCoprime J 𝔣) :
      art ⟨J.map σO, congruent_map σO hstable hJ⟩ = ψ (art ⟨J,hJ⟩) := by
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      exact (hprop (by simpa using hJ.sup_eq)).elim
    | h₂ J hunit =>
      have htop : J = ⊤ := Ideal.isUnit_iff.mp hunit
      subst J
      have hone : (⟨(⊤ : Ideal (𝓞 F)).map σO, congruent_map σO hstable hJ⟩ : coprimeIdeals 𝔣) = 1 :=
        by
          apply Subtype.ext
          change (⊤ : Ideal (𝓞 F)).map σO = 1
          rw [Ideal.map_top, Ideal.one_eq_top]
      rw [hone, map_one]
      have htop1 : (⟨⊤,hJ⟩ : coprimeIdeals 𝔣) = 1 := Subtype.ext Ideal.one_eq_top.symm
      rw [htop1, map_one, map_one]
    | h₃ J Q _ hQ ih =>
      have hq := hJ.of_mul_left_left
      have hj := hJ.of_mul_left_right
      obtain ⟨P,P',a,b,hP,hP',e,e',ha,hb,hba⟩ := lift Q hQ
      have hval : art ⟨Q,hq⟩ = Abelianization.of a := by
        have hn : IsCoprime (primeBelow hFL P) 𝔣 := e.symm ▸ hq
        exact (congrArg art (Subtype.ext e.symm)).trans (hprime P hP a ha hn)
      have hval' : art ⟨Q.map σO,congruent_map σO hstable hq⟩ = Abelianization.of b := by
        have hn : IsCoprime (primeBelow hFL P') 𝔣 := e'.symm ▸ congruent_map σO hstable hq
        exact (congrArg art (Subtype.ext e'.symm)).trans (hprime P' hP' b hb hn)
      have hd : (⟨(Q*J).map σO, congruent_map σO hstable hJ⟩ : coprimeIdeals 𝔣) =
          ⟨Q.map σO,congruent_map σO hstable hq⟩ * ⟨J.map σO,congruent_map σO hstable hj⟩ :=
        Subtype.ext (Ideal.map_mul σO Q J)
      rw [hd, map_mul, hval', ih hj]
      change _ = ψ (art ((⟨Q,hq⟩ : coprimeIdeals 𝔣) * ⟨J,hj⟩))
      rw [map_mul, hval, map_mul, hψ a b hba]
  refine ⟨𝔣, art, hne, hprop, hstable, hdisc, ?_, ?_, hprincipal, ?_⟩
  · rintro ⟨a⟩
    obtain ⟨p,P,hp,hn,hP,hpP,hf⟩ := coverage a (Ideal.absNorm 𝔣) (mt Ideal.absNorm_eq_zero_iff.mp hne)
    have hq := coprime_below hFL 𝔣 P hp hn hpP
    exact ⟨⟨_, hq⟩, hprime P hP a hf hq⟩
  · intro a b J J' hb hj ha
    have he : J' = ⟨J.1.map σO, congruent_map σO hstable J.property⟩ := Subtype.ext hj
    exact (congrArg art he).trans <| (hmap J.1 J.property).trans <|
      (congrArg ψ ha).trans (hψ a b hb)
  · intro p hp hn P hP hpP a hf
    have hq := coprime_below hFL 𝔣 P hp (fun h => hn (dvd_mul_of_dvd_right h _)) hpP
    exact ⟨hq, hprime P hP a hf hq⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1


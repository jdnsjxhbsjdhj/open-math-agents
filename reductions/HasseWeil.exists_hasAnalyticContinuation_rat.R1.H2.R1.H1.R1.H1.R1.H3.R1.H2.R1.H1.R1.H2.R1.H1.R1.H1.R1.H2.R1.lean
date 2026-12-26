import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Relative Frobenius from a cyclic extension

Given the required element, pass to the fixed field of its cyclic
subgroup. Represent the element by an ideal under cyclic reciprocity,
then choose a degree-one prime in the same narrow ray class, avoiding
the prescribed finite set. The invariant-ring Frobenius theorem gives
a lift. Its value under reciprocity identifies the lift with the required
element. The prime below in the quadratic field has the same norm by
injectivity of the map between residue rings.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open NumberField

private lemma cb_below {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    (ι : 𝓞 F →+* 𝓞 K) (Q : Ideal (𝓞 K)) (hq : (Ideal.absNorm Q).Prime) :
    Ideal.absNorm (Q.comap ι) = Ideal.absNorm Q := by
  have hi : Function.Injective (Ideal.quotientMap Q ι (le_refl _)) :=
    Ideal.quotientMap_injective
  have hdiv : Ideal.absNorm (Q.comap ι) ∣ Ideal.absNorm Q :=
    AddSubgroup.card_dvd_of_injective (Ideal.quotientMap Q ι (le_refl _)).toAddMonoidHom hi
  rcases (Nat.dvd_prime hq).mp hdiv with h | h
  · have hone : (1 : 𝓞 F) ∈ Q.comap ι := by rw [Ideal.absNorm_eq_one_iff.mp h]; trivial
    have hq1 : (1 : 𝓞 K) ∈ Q := by simpa using Ideal.mem_comap.mp hone
    exact (hq.ne_one (Ideal.absNorm_eq_one_iff.mpr (Q.eq_top_iff_one.mpr hq1))).elim
  · exact h

private lemma cb_fix {L F : Subfield ℂ} (hFL : F ≤ L) (σ : L ≃ₐ[ℚ] L)
    (hσ : ∀ x : F, σ (Subfield.inclusion hFL x) = Subfield.inclusion hFL x) :
    ∃ ι : F →+* IntermediateField.fixedField (Subgroup.zpowers σ),
      ∀ x : F, (ι x : L) = Subfield.inclusion hFL x := by
  let K := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hin (x : F) : Subfield.inclusion hFL x ∈ K := by
    rw [IntermediateField.mem_fixedField_iff]
    have he : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) (Subfield.inclusion hFL x) :=
      Subgroup.zpowers_le.mpr (hσ x)
    exact fun g hg => he hg
  exact ⟨(Subfield.inclusion hFL).codRestrict K hin, fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
private lemma cb_lift (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (C : Subgroup (L ≃ₐ[ℚ] L))
    (Q : Ideal (𝓞 (IntermediateField.fixedField C))) (hQ : Q.IsMaximal) :
    ∃ (P : Ideal (𝓞 L)) (a : C), P.IsMaximal ∧
      P.comap (algebraMap (𝓞 (IntermediateField.fixedField C)) (𝓞 L)) = Q ∧
      ∀ x : 𝓞 L, a • x - x ^ Ideal.absNorm Q ∈ P := by
  let K := IntermediateField.fixedField C
  let ι := algebraMap (𝓞 K) (𝓞 L)
  have fixed (x : 𝓞 K) (a : C) : a • ι x = ι x := by
    apply RingOfIntegers.ext
    exact (IntermediateField.mem_fixedField_iff _ _).mp (x : K).property a.1 a.2
  letI : SMulCommClass C (𝓞 K) (𝓞 L) := by
    constructor
    intro a x y
    change a • (ι x * y) = ι x * (a • y)
    rw [smul_mul', fixed]
  letI : Algebra.IsInvariant (𝓞 K) (𝓞 L) C := by
    constructor
    intro y hy
    have hyK : (y : L) ∈ K := by
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro g hg
      exact congrArg (fun z : 𝓞 L => (z : L)) (hy ⟨g,hg⟩)
    let x : K := ⟨(y : L),hyK⟩
    have hx : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
      exact y.isIntegral_coe
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) Q
    ((RingOfIntegers.ker_algebraMap_eq_bot K L).le.trans bot_le)
  change P.comap ι = Q at hPQ
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) C P
  refine ⟨P,a,hP,hPQ,fun x => ?_⟩
  have frob : a • x - x ^ Ideal.absNorm (P.comap ι) ∈ P := ha x
  rwa [hPQ] at frob

/-- Cyclic Artin reciprocity over the fixed field of a single element.
Only invariance under positive principal ideals in the ray and the value
on unramified primes are needed. -/
def H1 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L] (σ : L ≃ₐ[ℚ] L),
    let C := Subgroup.zpowers σ
    let K := IntermediateField.fixedField C
    ∃ (𝔣 : Ideal (𝓞 K)) (A : Ideal (𝓞 K) → C),
      𝔣 ≠ ⊥ ∧ 𝔣 ≠ ⊤ ∧
      (∀ g : C, ∃ I : Ideal (𝓞 K), IsCoprime I 𝔣 ∧ A I = g) ∧
      (∀ I : Ideal (𝓞 K), IsCoprime I 𝔣 →
        ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ 𝔣 → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
          A (Ideal.span {α} * I) = A I) ∧
      (∀ P : Ideal (𝓞 L), P.IsMaximal →
        let Q := P.comap (algebraMap (𝓞 K) (𝓞 L))
        IsCoprime Q 𝔣 → ∀ g : C, (∀ x : 𝓞 L, g • x - x ^ Ideal.absNorm Q ∈ P) → A Q = g)

/-- The degree-one prime theorem for narrow ray classes. The equality of
integral ideals clears denominators in the ray relation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (𝔣 I : Ideal (𝓞 K)),
    𝔣 ≠ ⊥ → 𝔣 ≠ ⊤ → IsCoprime I 𝔣 → ∀ m : ℕ, m ≠ 0 →
    ∃ Q : Ideal (𝓞 K), Q.IsMaximal ∧ (Ideal.absNorm Q).Prime ∧ ¬ Ideal.absNorm Q ∣ m ∧
      IsCoprime Q 𝔣 ∧ ∃ α β : 𝓞 K, α ≠ 0 ∧ β ≠ 0 ∧ α - 1 ∈ 𝔣 ∧ β - 1 ∈ 𝔣 ∧
        (∀ τ : K →+* ℝ, 0 < τ (α : K)) ∧ (∀ τ : K →+* ℝ, 0 < τ (β : K)) ∧
        Ideal.span {α} * I = Ideal.span {β} * Q

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hcyc hpr L _ _ c A τ F _ hFL σF _ _ _ _ hfix _ _ a m hm
  let σ := a.1
  let C := Subgroup.zpowers σ
  let K := IntermediateField.fixedField C
  let i := algebraMap (𝓞 K) (𝓞 L)
  let s : C := ⟨σ, Subgroup.mem_zpowers σ⟩
  obtain ⟨𝔣, art, hf0, hf1, hsur, hprin, hval⟩ := hcyc L σ
  obtain ⟨I,hI,hart⟩ := hsur s
  obtain ⟨Q,hQ,hp,havoid,hcop,α,β,hα,hβ,hαf,hβf,hαr,hβr,he⟩ :=
    hpr K 𝔣 I hf0 hf1 hI m hm
  have hv : art Q = s := by
    rw [← hprin Q hcop β hβ hβf hβr, ← he, hprin I hI α hα hαf hαr, hart]
  obtain ⟨P,g,hP,hPQ,hg⟩ := cb_lift L C Q hQ
  have hval' := hval P hP
  dsimp only at hval'
  rw [hPQ] at hval'
  have hgs : g = s := (hval' hcop g hg).symm.trans hv
  rw [hgs] at hg
  have hpP : (Ideal.absNorm Q : 𝓞 L) ∈ P := by
    have hz : (Ideal.absNorm Q : 𝓞 K) ∈ P.comap i := by rw [hPQ]; exact Ideal.absNorm_mem Q
    simpa using Ideal.mem_comap.mp hz
  have fixed (x : F) : σ (Subfield.inclusion hFL x) = Subfield.inclusion hFL x :=
    (hfix _).mp x.2 a.1 a.2
  obtain ⟨j,hj⟩ := cb_fix hFL σ fixed
  let j' := RingOfIntegers.mapRingHom j
  have hbelow : P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL)) = Q.comap j' := by
    rw [← hPQ]
    apply Ideal.ext
    intro x
    change RingOfIntegers.mapRingHom (Subfield.inclusion hFL) x ∈ P ↔ i (j' x) ∈ P
    have hh : i (j' x) = RingOfIntegers.mapRingHom (Subfield.inclusion hFL) x := by
      apply RingOfIntegers.ext
      exact hj (x : F)
    rw [hh]
  have hnorm : Ideal.absNorm (P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL))) =
      Ideal.absNorm Q := by rw [hbelow,cb_below j' Q hp]
  refine ⟨Ideal.absNorm Q,P,hp,havoid,hP,hpP,fun x => ?_⟩
  refine ⟨s • x,rfl,?_⟩
  change s • x - x ^ Ideal.absNorm (P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL))) ∈ P
  rw [hnorm]
  exact hg x

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

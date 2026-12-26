import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9645649cbee71f8c61004f7b4c1d2c1153df4812/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean

/-!
# Recovering reciprocity from cyclic extensions

For each character of the abelianisation, descend to the cyclic
subextension cut out by its kernel. The prime and the two infinite
places restrict to that field. A common multiple of the conductors then
allows the scalar laws to be combined, since characters separate points
of a finite abelian group.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

noncomputable section

open NumberField UniqueFactorizationMonoid
open scoped Classical

private lemma cy_lift (L F : Subfield ℂ) [NumberField L] [NumberField F] [IsGalois ℚ L]
    (hFL : F ≤ L) (A : Subgroup (L ≃ₐ[ℚ] L))
    (hfix : ∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x)
    (Q : Ideal (𝓞 F)) (hQ : Prime Q) :
    ∃ (P : Ideal (𝓞 L)) (a : A), P.IsMaximal ∧
      Q = P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL)) ∧
      ∀ x : 𝓞 L, a • x - x ^ Ideal.absNorm Q ∈ P := by
  letI : Algebra F L := (Subfield.inclusion hFL).toAlgebra
  let ι := algebraMap (𝓞 F) (𝓞 L)
  have fixed (x : 𝓞 F) (a : A) : a • ι x = ι x := by
    apply RingOfIntegers.ext
    exact (hfix (ι x : L)).mp (x : F).property a.1 a.2
  letI : SMulCommClass A (𝓞 F) (𝓞 L) := by
    constructor
    intro a x y
    change a • (ι x * y) = ι x * (a • y)
    rw [smul_mul', fixed]
  letI : Algebra.IsInvariant (𝓞 F) (𝓞 L) A := by
    constructor
    intro y hy
    have hyF : ((y : L) : ℂ) ∈ F := by
      apply (hfix (y : L)).mpr
      intro g hg
      exact congrArg (fun z : 𝓞 L => (z : L)) (hy ⟨g, hg⟩)
    let x : F := ⟨((y : L) : ℂ), hyF⟩
    have hx : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (algebraMap F L).injective).mp
      exact y.isIntegral_coe
    exact ⟨⟨x, hx⟩, rfl⟩
  letI : Q.IsMaximal := (Ideal.isPrime_of_prime hQ).isMaximal hQ.ne_zero
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) Q
    ((RingOfIntegers.ker_algebraMap_eq_bot F L).le.trans bot_le)
  change P.comap ι = Q at hPQ
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) A P
  have frob (x : 𝓞 L) : a • x - x ^ Ideal.absNorm (P.comap ι) ∈ P := ha x
  refine ⟨P,a,hP,hPQ.symm,fun x => ?_⟩
  have h := frob x
  rwa [hPQ] at h

private lemma cy_imaginary {L F : Subfield ℂ} [NumberField L]
    {A : Subgroup (L ≃ₐ[ℚ] L)}
    (hfix : ∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x)
    (c : L ≃ₐ[ℚ] L) (hc : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) (ha : c ∉ A) :
    ∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ) := by
  by_contra! h
  apply ha
  rw [← IntermediateField.fixingSubgroup_fixedField A]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  have hm := (hfix x).mpr ((IntermediateField.mem_fixedField_iff A x).mp hx)
  apply Subtype.ext
  exact (hc x).trans (h ⟨(x : ℂ),hm⟩)

private lemma cy_incl {L F : Subfield ℂ} {A : Subgroup (L ≃ₐ[ℚ] L)}
    (hFL : F ≤ L) (hfix : ∀ x : L, (x : ℂ) ∈ F ↔ ∀ a ∈ A, a x = x)
    (ρ : A →* ℂˣ) (K : IntermediateField ℚ L) (θ : ρ.range →* (K ≃ₐ[ℚ] K))
    (hK : IntermediateField.fixedField A ≤ K)
    (hθ : ∀ (a : A) (x : K), (θ (ρ.rangeRestrict a) x : L) = a.1 (x : L)) :
    ∃ ι : F →+* K, (∀ x : F, (ι x : L) = Subfield.inclusion hFL x) ∧
      ∀ x : K, (∃ y : F, ι y = x) ↔ ∀ g, θ g x = x := by
  have h (x : F) : Subfield.inclusion hFL x ∈ K :=
    hK ((IntermediateField.mem_fixedField_iff A _).mpr ((hfix _).mp x.property))
  let ι := (Subfield.inclusion hFL).codRestrict K h
  refine ⟨ι,fun _ => rfl,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl⟩ g
    obtain ⟨a,rfl⟩ := ρ.rangeRestrict_surjective g
    apply Subtype.ext
    exact (hθ a (ι y)).trans ((hfix _).mp y.property a.1 a.property)
  · intro hall
    have hx : ((x : L) : ℂ) ∈ F := by
      apply (hfix _).mpr
      intro a ha
      rw [← show (θ (ρ.rangeRestrict ⟨a,ha⟩) x : L) = a (x : L) from hθ ⟨a,ha⟩ x, hall]
    exact ⟨⟨_,hx⟩, rfl⟩

private lemma cy_prime {L F : Subfield ℂ} [NumberField L] [NumberField F]
    (hFL : F ≤ L) (K : IntermediateField ℚ L)
    (ι : F →+* K) (hi : ∀ x : F, (ι x : L) = Subfield.inclusion hFL x)
    (P : Ideal (𝓞 L)) (hP : P.IsMaximal) (a : L ≃ₐ[ℚ] L)
    (b : K ≃ₐ[ℚ] K) (hb : ∀ x : K, (b x : L) = a (x : L))
    (Q : Ideal (𝓞 F)) (hQ : Q = P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL)))
    (ha : ∀ x : 𝓞 L, a • x - x ^ Ideal.absNorm Q ∈ P) :
    ∃ R : Ideal (𝓞 K), R.IsMaximal ∧ R.comap (RingOfIntegers.mapRingHom ι) = Q ∧
      ∀ x : 𝓞 K, b • x - x ^ Ideal.absNorm Q ∈ R := by
  let j := algebraMap (𝓞 K) (𝓞 L)
  have hj (x : 𝓞 F) : j (RingOfIntegers.mapRingHom ι x) =
      RingOfIntegers.mapRingHom (Subfield.inclusion hFL) x := by
    apply RingOfIntegers.ext
    exact hi x
  have he (x : 𝓞 K) : j (b • x) = a • j x := by
    apply RingOfIntegers.ext
    exact hb x
  refine ⟨P.comap j, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P, ?_, ?_⟩
  · rw [hQ]
    ext x
    simp only [Ideal.mem_comap, hj]
  · intro x
    rw [Ideal.mem_comap, map_sub, map_pow, he]
    exact ha (j x)

/-- Cyclic reciprocity over a quadratic field. The two embeddings specify
the signs at the real places. The cyclic group is realised as a finite
subgroup of the complex units. -/
def H1 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F),
    Module.finrank ℚ F = 2 → σ ≠ 1 →
    ∀ (K : Type) [Field K] [NumberField K] (ι : F →+* K) (u v : K →+* ℂ)
      (G : Subgroup ℂˣ) [Finite G] (θ : G →* (K ≃ₐ[ℚ] K)),
      Function.Injective θ →
      (∀ x : F, u (ι x) = (x : ℂ)) → (∀ x : F, v (ι x) = (σ x : ℂ)) →
      (∀ x : K, (∃ y : F, ι y = x) ↔ ∀ g, θ g x = x) →
      ∃ (d : ℕ) (w : Ideal (𝓞 F) → ℂˣ), 0 < d ∧
        (∀ P : Ideal (𝓞 K), P.IsMaximal →
          let Q := P.comap (RingOfIntegers.mapRingHom ι)
          IsCoprime Q (Ideal.span {(d : 𝓞 F)}) →
          ∀ g : G, (∀ x : 𝓞 K, θ g • x - x ^ Ideal.absNorm Q ∈ P) → w Q = g.1) ∧
        (∀ α : 𝓞 F, α ≠ 0 → (d : 𝓞 F) ∣ α - 1 →
          let y := ((normalizedFactors (Ideal.span {α})).map w).prod
          ((∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) → y = 1) ∧
          ∀ a b : G, (∀ x : K, u (θ a x) = starRingEnd ℂ (u x)) →
            (∀ x : K, v (θ b x) = starRingEnd ℂ (v x)) →
            y = (if 0 < ((α : F) : ℂ).re then 1 else a.1) *
              (if 0 < (σ (α : F) : ℂ).re then 1 else b.1))

/-- A character of a subgroup of the Galois group acts faithfully on
a number field inside the given extension through its finite image. -/
def H2 : Prop :=
  ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (A : Subgroup (L ≃ₐ[ℚ] L)) (ρ : A →* ℂˣ),
    ∃ (K : IntermediateField ℚ L) (θ : ρ.range →* (K ≃ₐ[ℚ] K)),
      IntermediateField.fixedField A ≤ K ∧ Function.Injective θ ∧ ∀ (a : A) (x : K), (θ (ρ.rangeRestrict a) x : L) = a.1 (x : L)

/-- Assemble scalar laws into one finite abelian law on ideals. V prescribes
the possible values at a prime and S the required value at a principal ideal.
The common modulus is stable under the ring automorphism. -/
def H3 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (D : ℕ), D ≠ 0 →
    ∀ (σ : 𝓞 F ≃+* 𝓞 F) (G : Type) [CommGroup G] [Finite G]
      (V : Ideal (𝓞 F) → G → Prop) (S : 𝓞 F → G → Prop),
      (∀ Q, Prime Q → ∃ v, V Q v) →
      (∀ χ : G →* ℂˣ, ∃ (d : ℕ) (w : Ideal (𝓞 F) → ℂˣ), 0 < d ∧
        (∀ Q v, V Q v → IsCoprime Q (Ideal.span {(d : 𝓞 F)}) → w Q = χ v) ∧
        (∀ α : 𝓞 F, α ≠ 0 → (d : 𝓞 F) ∣ α - 1 →
          ∀ v, S α v → ((normalizedFactors (Ideal.span {α})).map w).prod = χ v)) →
      ∃ (f : Ideal (𝓞 F)) (T : Ideal (𝓞 F) → G),
        f ≠ ⊥ ∧ f ≠ ⊤ ∧ f.map σ = f ∧ D ∣ Ideal.absNorm f ∧ T 1 = 1 ∧
        (∀ I J, IsCoprime I f → IsCoprime J f → T (I*J) = T I * T J) ∧
        (∀ Q v, V Q v → Prime Q → IsCoprime Q f → T Q = v) ∧
        (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ f →
          ∀ v, S α v → T (Ideal.span {α}) = v)

set_option maxHeartbeats 2300000 in
theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hcy hquot hcomb L _ _ c A τ F _ hFL σ hc _ _ hdeg hfix hσ hτ σO
  let j := RingOfIntegers.mapRingHom (Subfield.inclusion hFL)
  let V (Q : Ideal (𝓞 F)) (v : Abelianization A) : Prop :=
    ∃ (P : Ideal (𝓞 L)) (a : A), P.IsMaximal ∧ Q = P.comap j ∧
      (∀ x : 𝓞 L, a.1 • x - x ^ Ideal.absNorm Q ∈ P) ∧ v = Abelianization.of a
  let S (α : 𝓞 F) (v : Abelianization A) : Prop :=
    (c ∉ A ∧ v = 1) ∨ ∃ (hcA : c ∈ A) (b : A), b.1 = τ⁻¹ * c * τ ∧
      v = (if 0 < ((α : F) : ℂ).re then 1 else Abelianization.of ⟨c,hcA⟩) *
          (if 0 < ((σO α : F) : ℂ).re then 1 else Abelianization.of b)
  have hV (Q : Ideal (𝓞 F)) (hQ : Prime Q) : ∃ v, V Q v := by
    obtain ⟨P,a,hP,hPQ,ha⟩ := cy_lift L F hFL A hfix Q hQ
    exact ⟨_,P,a,hP,hPQ,ha,rfl⟩
  have hscalar (χ : Abelianization A →* ℂˣ) :
      ∃ (d : ℕ) (w : Ideal (𝓞 F) → ℂˣ), 0 < d ∧
        (∀ Q v, V Q v → IsCoprime Q (Ideal.span {(d : 𝓞 F)}) → w Q = χ v) ∧
        (∀ α : 𝓞 F, α ≠ 0 → (d : 𝓞 F) ∣ α - 1 →
          ∀ v, S α v → ((normalizedFactors (Ideal.span {α})).map w).prod = χ v) := by
    let ρ : A →* ℂˣ := χ.comp Abelianization.of
    obtain ⟨K,θ,hK,hθ,he⟩ := hquot L A ρ
    obtain ⟨ι,hi,hg⟩ := cy_incl hFL hfix ρ K θ hK he
    let u := L.subtype.comp K.val.toRingHom
    let v := L.subtype.comp (τ.toRingEquiv.toRingHom.comp K.val.toRingHom)
    have hu (x : F) : u (ι x) = (x : ℂ) :=
      congrArg (fun t : L => (t : ℂ)) (hi x)
    have hv (x : F) : v (ι x) = (σ x : ℂ) :=
      (congrArg (fun t : L => (τ t : ℂ)) (hi x)).trans (hτ x).symm
    obtain ⟨d,w,hd,hp,hs⟩ := hcy F σ hdeg hσ K ι u v ρ.range θ hθ hu hv hg
    refine ⟨d,w,hd,?_,?_⟩
    · rintro Q _ ⟨P,a,hP,hQ,hfro,rfl⟩ hco
      obtain ⟨R,hR,hRQ,hfr⟩ := cy_prime hFL K ι hi P hP a.1 _ (he a) Q hQ hfro
      have h := hp R hR
      dsimp only at h
      rw [hRQ] at h
      exact h hco (ρ.rangeRestrict a) hfr
    · intro α hα hα' z hz
      rcases hz with ⟨hn,rfl⟩ | ⟨hcA,b,hb,rfl⟩
      · rw [map_one]
        exact (hs α hα hα').1 (cy_imaginary hfix c hc hn)
      · have h₁ (x : K) : u (θ (ρ.rangeRestrict ⟨c,hcA⟩) x) = starRingEnd ℂ (u x) :=
          (congrArg (fun t : L => (t : ℂ)) (he ⟨c,hcA⟩ x)).trans (hc x)
        have h₂ (x : K) : v (θ (ρ.rangeRestrict b) x) = starRingEnd ℂ (v x) := by
          change (τ (θ (ρ.rangeRestrict b) x : L) : ℂ) = starRingEnd ℂ (τ (x : L) : ℂ)
          rw [he, hb, ← hc]
          change (τ (τ.symm (c (τ (x : L)))) : ℂ) = _
          rw [AlgEquiv.apply_symm_apply]
        rw [map_mul, apply_ite χ, apply_ite χ, map_one]
        exact (hs α hα hα').2 _ _ h₁ h₂
  obtain ⟨f,T,hf0,hf,hmap,hdiv,h1,hmul,hp,hs⟩ := hcomb F (discr L).natAbs
    (Int.natAbs_ne_zero.mpr (discr_ne_zero L)) σO (Abelianization A) V S hV hscalar
  refine ⟨f, { toFun := fun I => T I.1, map_one' := h1,
               map_mul' := fun I J => hmul _ _ I.2 J.2 }, hf0,hf,hmap,hdiv,?_,?_⟩
  · intro α hα hα'
    have hi : IsCoprime (Ideal.span {α}) f := by
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
      have hu : α ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
      have hv : α - 1 ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_right hα'
      simpa only [sub_sub_cancel] using (Ideal.span {α} ⊔ f).sub_mem hu hv
    exact ⟨hi,fun hn => hs α hα hα' _ (.inl ⟨hn,rfl⟩),
      fun hcA b hb => hs α hα hα' _ (.inr ⟨hcA,b,hb,rfl⟩)⟩
  · intro P hP a hfr hco
    have hn : P.comap j ≠ ⊥ := by
      intro hz
      apply hf
      have h : IsCoprime (P.comap j) f := hco
      simpa only [hz,bot_sup_eq] using h.sup_eq
    have hQ := Ideal.prime_of_isPrime hn (Ideal.comap_isPrime j P)
    refine hp (P.comap j) _ ⟨P,a,hP,rfl,?_,rfl⟩ hQ hco
    intro x
    obtain ⟨y,hy,hm⟩ := hfr x
    have he : y = a.1 • x := RingOfIntegers.ext hy
    rwa [he] at hm

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

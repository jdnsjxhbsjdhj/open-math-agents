import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recombining scalar laws

Use a positive rational integer divisible by every conductor and twice
the prescribed norm divisor. Choose a value at each prime, extend it by
unique factorisation, and test the required identities against every
complex character of the finite abelian target.
-/

namespace CyclicDescent

noncomputable section

open NumberField UniqueFactorizationMonoid
open scoped Classical

lemma art_mod (F : Subfield ℂ) [NumberField F] (D : ℕ) (hD : D ≠ 0)
    (σ : 𝓞 F ≃+* 𝓞 F) (ι : Type) [Finite ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ f : Ideal (𝓞 F), f ≠ ⊥ ∧ f ≠ ⊤ ∧ f.map σ = f ∧
      D ∣ Ideal.absNorm f ∧ ∀ i, f ≤ Ideal.span {(d i : 𝓞 F)} := by
  letI := Fintype.ofFinite ι
  let m := ∏ i, d i
  let n := 2 * D * m
  let f : Ideal (𝓞 F) := Ideal.span {(n : 𝓞 F)}
  have hm : 0 < m := Finset.prod_pos fun i _ => hd i
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos (by decide : (0 : ℕ) < 2) (Nat.pos_of_ne_zero hD)) hm
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  have hnorm : n ∣ Ideal.absNorm f := by
    unfold f
    rw [Ideal.absNorm_span_natCast]
    exact dvd_pow_self n hr.ne'
  have hdvd : 2 * D ∣ Ideal.absNorm f := dvd_trans (dvd_mul_right (2 * D) m) hnorm
  refine ⟨f, ?_, ?_, ?_, dvd_trans (dvd_mul_left D 2) hdvd, ?_⟩
  · unfold f
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hn.ne'
  · intro h
    have ht : 2 ∣ Ideal.absNorm f := dvd_trans (dvd_mul_right 2 D) hdvd
    rw [h, Ideal.absNorm_top] at ht
    exact (by decide : ¬ (2 : ℕ) ∣ 1) ht
  · unfold f
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  · intro i
    have hi : d i ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hin : d i ∣ n := dvd_trans hi (dvd_mul_left m (2 * D))
    obtain ⟨u, hu⟩ := hin
    unfold f
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨(u : 𝓞 F), by rw [hu, Nat.cast_mul]⟩

section

open UniqueFactorizationMonoid

variable {F : Subfield ℂ} [NumberField F] {G : Type} [CommGroup G]

lemma art_fac_mul (v : Ideal (𝓞 F) → G) (I J : Ideal (𝓞 F)) (hi : I ≠ 0) (hj : J ≠ 0) :
    ((normalizedFactors (I * J)).map v).prod =
      ((normalizedFactors I).map v).prod * ((normalizedFactors J).map v).prod := by
  rw [normalizedFactors_mul hi hj, Multiset.map_add, Multiset.prod_add]

lemma art_fac_prime (v : Ideal (𝓞 F) → G) (Q : Ideal (𝓞 F)) (hQ : Prime Q) :
    ((normalizedFactors Q).map v).prod = v Q := by
  rw [normalizedFactors_irreducible hQ.irreducible, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

lemma art_fac_eq (v : Ideal (𝓞 F) → G) (χ : G →* ℂˣ) (w : Ideal (𝓞 F) → ℂˣ)
    (I f : Ideal (𝓞 F)) (hi : IsCoprime I f)
    (hw : ∀ Q, Prime Q → IsCoprime Q f → w Q = χ (v Q)) :
    χ ((normalizedFactors I).map v).prod = ((normalizedFactors I).map w).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl ?_)
  intro Q hQ
  exact (hw Q (prime_of_normalized_factor Q hQ)
    (hi.of_isCoprime_of_dvd_left (dvd_of_mem_normalizedFactors hQ))).symm

end

theorem art_combine : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro F _ D hD σ G _ _ V S hv hχ
  choose d w hd hw hS using hχ
  obtain ⟨f,hf0,hf,hσ,hdiv,hfd⟩ := art_mod F D hD σ (G →* ℂˣ) d hd
  choose! v hv' using hv
  let T := fun I : Ideal (𝓞 F) => ((normalizedFactors I).map v).prod
  have ext (x y : G) (he : ∀ χ : G →* ℂˣ, χ x = χ y) : x = y := by
    by_contra hn
    obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ
      (show x⁻¹ * y ≠ 1 from fun h => hn (inv_mul_eq_one.mp h))
    apply hψ
    rw [map_mul, map_inv, he ψ, inv_mul_cancel]
  have nz (I : Ideal (𝓞 F)) (hi : IsCoprime I f) : I ≠ 0 := by
    intro he
    apply hf
    simpa only [he,Ideal.zero_eq_bot,bot_sup_eq] using hi.sup_eq
  have hcop (I : Ideal (𝓞 F)) (hi : IsCoprime I f) (χ : G →* ℂˣ) :
      IsCoprime I (Ideal.span {(d χ : 𝓞 F)}) :=
    hi.of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.mpr (hfd χ))
  refine ⟨f,T,hf0,hf,hσ,hdiv,by simp only [T, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero],fun I J hi hj => art_fac_mul v I J
    (nz I hi) (nz J hj),?_,?_⟩
  · intro Q b hb hQ hcopQ
    dsimp only [T]
    rw [art_fac_prime v Q hQ]
    exact ext _ _ (fun χ => (hw χ Q _ (hv' Q hQ) (hcop Q hcopQ χ)).symm.trans
      (hw χ Q b hb (hcop Q hcopQ χ)))
  · intro α hα hαf b hb
    have hi : IsCoprime (Ideal.span {α}) f := by
      rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
      have hu : α ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
      have hv : α - 1 ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_right hαf
      simpa only [sub_sub_cancel] using (Ideal.span {α} ⊔ f).sub_mem hu hv
    apply ext
    intro χ
    have hdα := Ideal.mem_span_singleton.mp (hfd χ hαf)
    exact (art_fac_eq v χ (w χ) _ f hi (fun Q hQ hc => hw χ Q _ (hv' Q hQ)
      (hcop Q hc χ))).trans (hS χ α hα hdα b hb)

end

end CyclicDescent

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := CyclicDescent.art_combine

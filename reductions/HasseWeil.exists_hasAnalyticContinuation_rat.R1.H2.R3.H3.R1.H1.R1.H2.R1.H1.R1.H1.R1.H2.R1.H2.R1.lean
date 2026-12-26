import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Octahedral representations and depletion in weight one

The image of order 48 is solvable by its action on three Sylow cosets.
Complex conjugation acts on the square root of −3 by negation, giving
oddness. Thus it suffices to construct the form and prove the local
formulae outside some finite set of primes, and separately to project
the resulting series onto indices prime to a prescribed multiple b of
the level. We check that projection preserves all required good-prime
relations and the first coefficient.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups
noncomputable section

/-- Weight-one modularity for odd irreducible representations with solvable image,
with local formulae required only outside a finite exceptional set. -/
def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    Matrix.det (ρ c).1 = -1 →
    Group.IsSolvable (MonoidHom.range ρ) →
    ∃ M T : ℕ, 0 < M ∧ 0 < T ∧
      ∃ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 M,
          (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) ∧
        (qExpansion 1 f).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
          (qExpansion 1 f).coeff (p*n) +
            (if p % 3 = 1 then (1 : ℂ) else -1) *
              (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
            (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ T →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
              (qExpansion 1 f).coeff p = Matrix.trace (ρ σ).1)

/-- Projection onto the coefficients prime to a multiple of the level. -/
def H2 : Prop :=
  ∀ K b : ℕ, 0 < K → 0 < b → K ∣ b → 3 ∣ b →
    ∀ f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
      (∀ γ ∈ Gamma0 K, (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) →
      ∃ g : CuspForm ((Gamma1 (b^2)).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 (b^2), (g : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
          (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (g : ℍ → ℂ)) ∧
        ∀ n : ℕ, (qExpansion 1 g).coeff n =
          if n.Coprime b then (qExpansion 1 f).coeff n else 0

lemma dp_rec (a : ℕ → ℂ) (b p : ℕ) (hcp : p.Coprime b) (z : ℂ)
    (ha : ∀ n : ℕ, a (p*n) + z * (if p ∣ n then a (n/p) else 0) = a p * a n) (n : ℕ) :
    (if (p*n).Coprime b then a (p*n) else 0) + z * (if p ∣ n then (if (n/p).Coprime b then a (n/p) else 0) else 0) = (if p.Coprime b then a p else 0) * (if n.Coprime b then a n else 0) := by
  have he : (p*n).Coprime b ↔ n.Coprime b := by
    rw [Nat.coprime_mul_iff_left, and_iff_right hcp]
  have hdiv (hp : p ∣ n) : (n / p).Coprime b ↔ n.Coprime b := by
    conv_rhs => rw [← Nat.mul_div_cancel' hp]
    rw [Nat.coprime_mul_iff_left, and_iff_right hcp]
  simp only [he, if_pos hcp]
  by_cases hn : n.Coprime b
  · have ht := ha n
    rw [if_pos hn, if_pos hn]
    by_cases hp : p ∣ n
    · rw [if_pos hp, if_pos ((hdiv hp).mpr hn)]
      rwa [if_pos hp] at ht
    · rw [if_neg hp]
      rwa [if_neg hp] at ht
  · rw [if_neg hn, if_neg hn]
    by_cases hp : p ∣ n
    · rw [if_pos hp, if_neg (mt (hdiv hp).mp hn)]
      simp
    · simp [hp]

lemma dp_bad {p b : ℕ} (hp : Nat.Prime p) (hd : p ∣ b^2) (n : ℕ) :
    ¬ (p*n).Coprime b := by
  intro he
  exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp he).1) (hp.dvd_of_dvd_pow hd)

lemma dp_odd (L : Subfield ℂ) (c : L ≃ₐ[ℚ] L)
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ))
    (hs : Complex.I * (Real.sqrt 3 : ℂ) ∈ L)
    (hact : ∀ σ : L ≃ₐ[ℚ] L, (σ ⟨Complex.I * (Real.sqrt 3 : ℂ),hs⟩ : ℂ) =
      Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) :
    Matrix.det (ρ c).1 = -1 := by
  have ht := hact c
  rw [hc] at ht
  change starRingEnd ℂ (Complex.I * (Real.sqrt 3 : ℂ)) = _ at ht
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] at ht
  have hn := mul_ne_zero Complex.I_ne_zero (show (Real.sqrt 3 : ℂ) ≠ 0 by norm_num)
  apply mul_right_cancel₀ hn
  rw [neg_one_mul]
  exact ht.symm

private lemma dp_perm_small (X : Type) [Finite X] (h : Nat.card X ≤ 3) :
    Group.IsSolvable (Equiv.Perm X) := by
  classical
  letI := Fintype.ofFinite X
  letI : Group.IsSolvable (alternatingGroup X) :=
    Group.isSolvable_of_comm (alternatingGroup.isMulCommutative_of_card_le_three h).is_comm.comm
  refine Group.isSolvable_of_ker_le_range (alternatingGroup X).subtype Equiv.Perm.sign ?_
  exact (Subgroup.range_subtype (alternatingGroup X)).ge

-- The kernel of the action on the three left cosets of a Sylow 2-subgroup
-- is contained in that subgroup, which is nilpotent.
private lemma dp_order_fortyeight (G : Type) [Group G] [Finite G] (h : Nat.card G = 48) :
    Group.IsSolvable G := by
  have hd : 2 ^ 4 ∣ Nat.card G := by rw [h]; decide
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
  letI : Group.IsNilpotent P := (IsPGroup.of_card hP).isNilpotent
  have hc : Nat.card (G ⧸ P) ≤ 3 := by
    rw [← P.index_eq_card]
    have he := P.index_mul_card
    rw [hP, h] at he
    norm_num at he
    omega
  letI : Group.IsSolvable (Equiv.Perm (G ⧸ P)) := dp_perm_small _ hc
  refine Group.isSolvable_of_ker_le_range P.subtype (MulAction.toPermHom G (G ⧸ P)) ?_
  rw [P.range_subtype, ← P.normalCore_eq_ker]
  exact P.normalCore_le

lemma dp_solvable : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  apply dp_order_fortyeight
  rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  decide

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h hdep L hfd hgal c ρ hc hs hirr hi S hS h3
  obtain ⟨e⟩ := hi
  haveI : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := dp_solvable
  have hsol : Group.IsSolvable (MonoidHom.range ρ) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  obtain ⟨t, ht⟩ := hs
  obtain ⟨K,T,hK,hT,f,hχ,h1,he,htrace⟩ :=
    h L c ρ hc ⟨t,ht⟩ hirr (dp_odd L c ρ hc t ht) hsol
  let b := S * K * T
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos hS hK) hT
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero K := ⟨hK.ne'⟩
  have hSb : S ∣ b := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hKb : K ∣ b := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hTb : T ∣ b := dvd_mul_left _ _
  have h3b := h3.trans hSb
  have hb2 : b ∣ b^2 := dvd_pow_self b (by decide)
  obtain ⟨g,hg,hcoeff⟩ := hdep K b hK hb hKb h3b f hχ
  refine ⟨b^2, pow_pos hb _, hSb.trans hb2, g, hg, ?_, ?_, ?_, ?_⟩
  · rw [hcoeff, if_pos (Nat.coprime_one_left b)]
    exact h1
  · intro p hp hd n
    rw [hcoeff, if_neg (dp_bad hp hd n)]
  · intro p hp hd n
    have hcp := hp.coprime_iff_not_dvd.mpr (fun h => hd (h.trans hb2))
    have hgood : ¬ p ∣ T := fun h => hd (h.trans (hTb.trans hb2))
    simp only [hcoeff]
    exact dp_rec (fun j => (qExpansion 1 f).coeff j) b p hcp _ (he p hp hgood) n
  · intro p hp hd P hP hm hu σ hσ
    have hcp := hp.coprime_iff_not_dvd.mpr (fun h => hd (h.trans hb2))
    have hgood : ¬ p ∣ T := fun h => hd (h.trans (hTb.trans hb2))
    rw [hcoeff, if_pos hcp]
    exact htrace p hp hgood P hP hm hu σ hσ

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

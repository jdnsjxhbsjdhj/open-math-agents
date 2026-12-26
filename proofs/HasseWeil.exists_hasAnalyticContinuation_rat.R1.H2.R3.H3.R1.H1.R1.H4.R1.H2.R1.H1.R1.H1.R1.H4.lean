import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LocalField/Basic.lean
-- The compactness argument for adic completeness is adapted from Mathlib.
-- Copyright (c) 2025 Andrew Yang. Apache-2.0.

namespace TeichBasis

open Polynomial IsLocalRing
open scoped WithZero Valued

open scoped Pointwise in
private theorem complete (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R] :
    IsAdicComplete (maximalIdeal R) R where
  prec' f hf := by
    let I := maximalIdeal R
    let S n : Set R := f n +ᵥ ((I ^ n : Ideal R) : Set R)
    have hS n : S (n + 1) ⊆ S n := by
      apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
      simpa [S, I] using (hf n.le_succ).symm
    have hc n : IsClosed (S n) := (IsNoetherianRing.isClosed_ideal (I ^ n)).vadd (f n)
    obtain ⟨x, hx⟩ := (hc 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hS
      (by simp [S]) hc
    refine ⟨x, fun n => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.mp hx n
    simpa [SModEq.sub_mem, I] using hy

/-- Every residue class has a representative fixed by the q-th power map. -/
private theorem digits (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [Fintype (ResidueField R)] :
    ∀ c : ResidueField R, ∃ x : R, x ^ Fintype.card (ResidueField R) = x ∧ residue R x = c := by
  let q := Fintype.card (ResidueField R)
  have hq : 1 < q := Fintype.one_lt_card
  have hz : (q : ResidueField R) = 0 := FiniteField.cast_card_eq_zero _
  let f : R[X] := X ^ q - X
  have hf : f.Monic := monic_X_pow_sub (p := (X : R[X])) (n := q)
    (by rw [degree_X]; exact_mod_cast hq)
  intro c
  obtain ⟨a, rfl⟩ := residue_surjective (R := R) c
  have hm : f.eval a ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp only [f, eval_sub, eval_pow, eval_X, map_sub, map_pow]
    exact sub_eq_zero.mpr (FiniteField.pow_card _)
  have hu : IsUnit (residue R (f.derivative.eval a)) := by
    rw [isUnit_iff_ne_zero]
    simp only [f, derivative_sub, derivative_X_pow, derivative_X, eval_sub, eval_mul,
      eval_natCast, eval_one, map_sub, map_mul, map_natCast, hz, zero_mul, map_one, zero_sub]
    exact neg_ne_zero.mpr (one_ne_zero : (1 : ResidueField R) ≠ 0)
  obtain ⟨x, hx, he⟩ := HenselianRing.is_henselian (I := maximalIdeal R) f hf a hm hu
  refine ⟨x, ?_, ?_⟩
  · simpa only [IsRoot, f, eval_sub, eval_pow, eval_X, sub_eq_zero] using hx
  · rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact he

/-- A full set of distinct roots gives splitting, separability and an enumeration. -/
private theorem enumerate {F K k : Type} [Field F] [Field K] [Algebra F K] [Fintype k]
    (g : F[X]) (hg : g ≠ 0) (hd : g.natDegree = Fintype.card k)
    (a : k → K) (ha : Function.Injective a) (hr : ∀ i, a i ∈ g.rootSet K) :
    (g.map (algebraMap F K)).Splits ∧ g.Separable ∧ ∀ x ∈ g.rootSet K, ∃ i, a i = x := by
  classical
  let j : k → g.rootSet K := fun i => ⟨a i, hr i⟩
  have hj : Function.Injective j := fun _ _ h => ha (congrArg Subtype.val h)
  have h₁ : Fintype.card k ≤ Fintype.card (g.rootSet K) := Fintype.card_le_of_injective j hj
  have h₂ : Fintype.card (g.rootSet K) ≤ (g.map (algebraMap F K)).roots.card := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    exact Multiset.toFinset_card_le _
  have hs : (g.map (algebraMap F K)).Splits := by
    apply splits_iff_card_roots.mpr
    refine le_antisymm (card_roots' _) ?_
    rw [natDegree_map, hd]
    exact h₁.trans h₂
  have hcard : Fintype.card (g.rootSet K) = g.natDegree := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map] at h₂
    exact le_antisymm h₂ (hd.le.trans h₁)
  refine ⟨hs, (card_rootSet_eq_natDegree_iff_of_splits hg hs).mp hcard, ?_⟩
  have hbij : Function.Bijective j := hj.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hd])
  intro x hx
  obtain ⟨i, hi⟩ := hbij.2 ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

section ValuedFields

variable (F K : Type) [Field F] [Field K] [Valued F ℤᵐ⁰] [Valued K ℤᵐ⁰]
  [(Valued.v : Valuation F ℤᵐ⁰).RankOne] [(Valued.v : Valuation K ℤᵐ⁰).RankOne]
  [Algebra F K]

private theorem continuous_base (hs : Function.Surjective (Valued.v : F → ℤᵐ⁰))
    (he : ∀ x, Valued.v (algebraMap F K x) = Valued.v x) : ContinuousSMul F K := by
  apply continuousSMul_of_algebraMap
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨r, hr, hr'⟩ := NormedField.exists_norm_lt K hε
  obtain ⟨d, hd⟩ := hs (Valued.v r)
  have hd' : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact ((Valued.v : Valuation K ℤᵐ⁰).ne_zero_iff.mpr (norm_pos_iff.mp hr)) hd.symm
  refine ⟨‖d‖, norm_pos_iff.mpr hd', ?_⟩
  intro y hy
  rw [dist_eq_norm_sub, Valued.toNormedField.norm_lt_iff] at hy
  rw [dist_eq_norm_sub, ← map_sub]
  refine lt_trans ?_ hr'
  rw [Valued.toNormedField.norm_lt_iff, he, ← hd]
  exact hy

variable [CompleteSpace F] [FiniteDimensional F K]

/-- A closest point in a proper subspace could be improved by lifting one residue
digit of the error after scaling it to valuation one. -/
private theorem generate [ContinuousSMul F K] [ProperSpace K]
    (hs : Function.Surjective (Valued.v : F → ℤᵐ⁰))
    (he : ∀ x, Valued.v (algebraMap F K x) = Valued.v x)
    (U : Subalgebra F K)
    (hlift : ∀ x : K, Valued.v x ≤ 1 → ∃ b ∈ U, Valued.v (x - b) < 1) :
    U = ⊤ := by
  let v : Valuation K ℤᵐ⁰ := Valued.v
  have hc : IsClosed (U : Set K) := U.toSubmodule.closed_of_finiteDimensional
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨y, hy, hdist⟩ := hc.exists_infDist_eq_dist ⟨0, U.zero_mem⟩ x
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ hy))
  obtain ⟨c, hval⟩ := hs (v (x - y))
  let a := algebraMap F K c
  have ha : v a = v (x - y) := (he c).trans hval
  have hv : v (x - y) ≠ 0 := v.ne_zero_iff.mpr hxy
  have ha' : a ≠ 0 := v.ne_zero_iff.mp (by rw [ha]; exact hv)
  have hunit : v ((x - y) / a) = 1 := by rw [v.map_div, ha, div_self hv]
  obtain ⟨b, hb, hb'⟩ := hlift _ hunit.le
  have hm : y + a * b ∈ U := U.add_mem hy (U.mul_mem (U.algebraMap_mem c) hb)
  have hlt : dist x (y + a * b) < dist x y := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub, Valued.toNormedField.norm_lt_iff]
    have h : x - (y + a * b) = ((x - y) / a - b) * a := by
      rw [sub_mul, div_mul_cancel₀ _ ha']
      ring
    change v (x - (y + a * b)) < v (x - y)
    rw [h, v.map_mul, ha]
    have h' := mul_lt_mul_of_pos_right hb' (zero_lt_iff.mpr hv)
    rwa [one_mul] at h'
  rw [← hdist] at hlt
  exact hlt.not_ge (Metric.infDist_le_dist_of_mem hm)

private theorem local_galois [LocallyCompactSpace F]
    (hs : Function.Surjective (Valued.v : F → ℤᵐ⁰))
    (he : ∀ x, Valued.v (algebraMap F K x) = Valued.v x) :
    IsGalois F K ∧ ∀ σ τ : K ≃ₐ[F] K, σ ≠ τ →
      ∃ x : K, Valued.v x ≤ 1 ∧ Valued.v (σ x - τ x) = 1 := by
  classical
  letI : ContinuousSMul F K := continuous_base F K hs he
  letI : LocallyCompactSpace K := LocallyCompactSpace.of_finiteDimensional_of_complete F K
  letI : ProperSpace K := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  let R := Valued.integer K
  letI : CompactSpace R :=
    (Valued.integer.properSpace_iff_compactSpace_integer (K := K) (Γ₀ := ℤᵐ⁰)).mp inferInstance
  have hR := (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := K) (Γ₀ := ℤᵐ⁰)).mp (inferInstance : CompactSpace R)
  letI : IsDiscreteValuationRing R := hR.2.1
  letI : IsAdicComplete (maximalIdeal R) R := complete R
  let k := ResidueField R
  letI : Finite k := hR.2.2
  letI : Fintype k := Fintype.ofFinite k
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  choose t ht ht' using digits R
  let a : k → K := fun i => (t i : K)
  have hi : Function.Injective a := by
    intro i j h
    have h' : t i = t j := Subtype.ext h
    exact (ht' i).symm.trans ((congrArg (residue R) h').trans (ht' j))
  let g : F[X] := X ^ q - X
  have hd : g.natDegree = q := by
    unfold g
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X, natDegree_X_pow]
  have hg : g ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    exact (lt_trans zero_lt_one hq).ne hd
  have hr (i : k) : a i ∈ g.rootSet K := by
    apply (mem_rootSet_of_ne hg).mpr
    have hp : a i ^ q = a i := congrArg (fun x : R => (x : K)) (ht i)
    simp [g, hp]
  obtain ⟨hspl, hsep, hall⟩ := enumerate (k := k) (K := K) g hg hd a hi hr
  let v : Valuation K ℤᵐ⁰ := Valued.v
  have hgen : Algebra.adjoin F (g.rootSet K) = ⊤ := by
    apply generate F K hs he
    intro x hx
    let b : R := ⟨x, hx⟩
    let i := residue R b
    refine ⟨a i, Algebra.subset_adjoin (hr i), ?_⟩
    have hn : ¬ IsUnit (b - t i) := by
      intro h
      apply (residue_ne_zero_iff_isUnit _).mpr h
      rw [map_sub, ht' i]
      exact sub_self _
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := v) (x := b - t i)).mp hn
  letI : Polynomial.IsSplittingField F K g := ⟨hspl, hgen⟩
  refine ⟨IsGalois.of_separable_splitting_field hsep, ?_⟩
  intro σ τ hστ
  have hne : ∃ x ∈ g.rootSet K, σ x ≠ τ x := by
    by_contra! h
    apply hστ
    apply AlgEquiv.coe_toAlgHom_injective
    exact AlgHom.ext_of_adjoin_eq_top hgen (fun x hx => h x hx)
  obtain ⟨x, hx, hneq⟩ := hne
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hall x hx
    exact (t i).property
  · obtain ⟨i, hi⟩ := hall (σ x) (rootSet_mapsTo σ.toAlgHom hx)
    obtain ⟨j, hj⟩ := hall (τ x) (rootSet_mapsTo τ.toAlgHom hx)
    rw [← hi, ← hj] at hneq ⊢
    have hu : IsUnit (t i - t j) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, ht' i, ht' j]
      exact sub_ne_zero.mpr (fun h => hneq (congrArg a h))
    exact (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp hu

end ValuedFields

open NumberField IsDedekindDomain

theorem galois (v : HeightOneSpectrum (𝓞 ℚ)) (D : Type) [Field D] [NumberField D]
    (w : HeightOneSpectrum (𝓞 D))
    [Algebra (v.adicCompletion ℚ) (w.adicCompletion D)]
    [FiniteDimensional (v.adicCompletion ℚ) (w.adicCompletion D)]
    (hbase : ∀ x, Valued.v (algebraMap (v.adicCompletion ℚ) (w.adicCompletion D) x) =
      Valued.v x) :
    IsGalois (v.adicCompletion ℚ) (w.adicCompletion D) ∧
      ∀ σ τ : (w.adicCompletion D) ≃ₐ[v.adicCompletion ℚ] (w.adicCompletion D), σ ≠ τ →
        ∃ x : w.adicCompletion D, Valued.v x ≤ 1 ∧ Valued.v (σ x - τ x) = 1 := by
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  letI : LocallyCompactSpace (v.adicCompletion ℚ) :=
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.locallyCompactSpace_iff.mpr
      inferInstance
  exact local_galois (v.adicCompletion ℚ) (w.adicCompletion D)
    (v.valuedAdicCompletion_surjective ℚ) hbase

end TeichBasis

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 :=
  TeichBasis.galois

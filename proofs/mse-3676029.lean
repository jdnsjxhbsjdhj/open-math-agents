import OMAStatements.S_mse_3676029
import Mathlib

namespace OMA_H_O
open OMA.S_mse_3676029

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  (𝒜 : ℕ → Submodule A R) [GradedAlgebra 𝒜] (d : ℕ)

lemma mem_v (k : ℕ) (x : R) (h : x ∈ 𝒜 (d * k)) : x ∈ veroneseSubalgebra 𝒜 d :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨k, h⟩)

lemma integ (hd : 0 < d) : Algebra.IsIntegral (veroneseSubalgebra 𝒜 d) R := by
  classical
  constructor
  intro r
  rw [← DirectSum.sum_support_decompose 𝒜 r]
  refine IsIntegral.sum _ fun i _ => ?_
  refine IsIntegral.of_pow hd ?_
  have h : ((DirectSum.decompose 𝒜 r i : R)) ^ d ∈ 𝒜 (d * i) := by
    simpa using SetLike.pow_mem_graded d (DirectSum.decompose 𝒜 r i).2
  exact isIntegral_algebraMap (R := veroneseSubalgebra 𝒜 d) (x := ⟨_, mem_v 𝒜 d i _ h⟩)

lemma mon {ι : Type} [Fintype ι] (x : ι → R) (g : ι → ℕ) (hx : ∀ i, x i ∈ 𝒜 (g i)) (e : ι → ℕ) :
    (∏ i, x i ^ e i) ∈ 𝒜 (∑ i, e i * g i) := by
  classical
  refine SetLike.prod_mem_graded _ _ _ fun i _ => ?_
  simpa using SetLike.pow_mem_graded (e i) (hx i)

lemma fgv (hd : 0 < d) (hR : Algebra.FiniteType A R) : (veroneseSubalgebra 𝒜 d).FG := by
  classical
  obtain ⟨S, hS⟩ := hR.out
  let J : Finset (R × ℕ) := S ×ˢ (S.biUnion fun s => (DirectSum.decompose 𝒜 s).support)
  let x : J → R := fun j => (DirectSum.decompose 𝒜 j.1.1 j.1.2 : R)
  let g : J → ℕ := fun j => j.1.2
  have hx : ∀ j, x j ∈ 𝒜 (g j) := fun j => (DirectSum.decompose 𝒜 j.1.1 j.1.2).2
  have hgen : ∀ r : R, r ∈ (MvPolynomial.aeval (R := A) x).range := by
    intro r
    have hr : r ∈ Algebra.adjoin A (S : Set R) := by rw [hS]; trivial
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin A (S : Set R) ≤ _) hr
    intro s hs
    rw [SetLike.mem_coe, ← DirectSum.sum_support_decompose 𝒜 s]
    refine Subalgebra.sum_mem _ fun i hi => ?_
    have hj : (s, i) ∈ J := Finset.mem_product.2 ⟨hs, Finset.mem_biUnion.2 ⟨s, hs, hi⟩⟩
    exact ⟨MvPolynomial.X ⟨(s, i), hj⟩, by simp [x]⟩
  let T1 : Set R := Set.range fun j => x j ^ d
  let T2 : Set R := (fun e : J → Fin d => ∏ j, x j ^ (e j : ℕ)) '' {e | d ∣ ∑ j, (e j : ℕ) * g j}
  have hfin : (T1 ∪ T2).Finite := (Set.finite_range _).union ((Set.toFinite _).image _)
  have key : ∀ e : J → ℕ, d ∣ ∑ j, e j * g j → (∏ j, x j ^ e j) ∈ Algebra.adjoin A (T1 ∪ T2) := by
    intro e he
    have h1 : (∏ j, x j ^ e j) = (∏ j, (x j ^ d) ^ (e j / d)) * ∏ j, x j ^ (e j % d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [h1]
    have hT1 : ∀ j, x j ^ d ∈ Algebra.adjoin A (T1 ∪ T2) := fun j => by
      have hm : x j ^ d ∈ T1 ∪ T2 := Or.inl ⟨j, rfl⟩
      exact Algebra.subset_adjoin hm
    refine Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun j _ =>
      Subalgebra.pow_mem _ (hT1 j) _) ?_
    suffices hd2 : d ∣ ∑ j, (e j % d) * g j by
      have hm : (∏ j, x j ^ (e j % d)) ∈ T1 ∪ T2 :=
        Or.inr ⟨fun j => ⟨e j % d, Nat.mod_lt _ hd⟩, hd2, rfl⟩
      exact Algebra.subset_adjoin hm
    have h2 : ∑ j, e j * g j = d * (∑ j, (e j / d) * g j) + ∑ j, (e j % d) * g j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← Nat.div_add_mod (e j) d]
      ring
    rw [h2] at he
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 he
  have proj : ∀ r : R, ∀ k, (DirectSum.decompose 𝒜 r (d * k) : R) ∈ Algebra.adjoin A (T1 ∪ T2) := by
    intro r
    obtain ⟨p, rfl⟩ := hgen r
    change ∀ k, (DirectSum.decompose 𝒜 (MvPolynomial.aeval x p) (d * k) : R) ∈ _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_induction _ (fun r : R => ∀ k, (DirectSum.decompose 𝒜 r (d * k) : R) ∈ Algebra.adjoin A (T1 ∪ T2)) ?_ ?_ ?_
    · intro a b ha hb k
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact Subalgebra.add_mem _ (ha k) (hb k)
    · intro k
      simp
    · intro e _ k
      rw [← Algebra.smul_def]
      have hm := (𝒜 _).smul_mem (p.coeff e) (mon 𝒜 x g hx e)
      by_cases hk : ∑ j, e j * g j = d * k
      · rw [hk] at hm
        rw [DirectSum.decompose_of_mem_same 𝒜 hm]
        exact Subalgebra.smul_mem _ (key e ⟨k, hk⟩) _
      · rw [DirectSum.decompose_of_mem_ne 𝒜 hm hk]
        exact Subalgebra.zero_mem _
  refine Subalgebra.fg_def.2 ⟨T1 ∪ T2, hfin, le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · rintro _ (⟨j, rfl⟩ | ⟨e, ⟨k, hk⟩, rfl⟩)
    · exact mem_v 𝒜 d (g j) _ (by simpa using SetLike.pow_mem_graded d (hx j))
    · exact mem_v 𝒜 d k _ (hk ▸ mon 𝒜 x g hx fun j => (e j : ℕ))
  · intro r hr
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hr
    have := proj r k
    rwa [DirectSum.decompose_of_mem_same 𝒜 hk] at this
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mse_3676029.main := by
  intro A R _ _ _ 𝒜 _ d hd
  have hi := OMA_H_O.integ 𝒜 d hd
  refine ⟨hi, ?_, ?_⟩
  · intro h
    refine ⟨(Subalgebra.fg_iff_finiteType _).1 (OMA_H_O.fgv 𝒜 d hd h), ?_⟩
    haveI : Algebra.FiniteType (OMA.S_mse_3676029.veroneseSubalgebra 𝒜 d) R :=
      Algebra.FiniteType.of_restrictScalars_finiteType A _ R
    exact Algebra.IsIntegral.finite
  · rintro ⟨h1, h2⟩
    exact Algebra.FiniteType.trans h1 inferInstance

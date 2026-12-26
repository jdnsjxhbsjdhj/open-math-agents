import OMAStatements.S_mo_408179
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_408179 Pointwise

lemma body_eq {n : ℕ} (a : Fin n → ℕ) :
    okounkovBody a = Set.Icc 0 (fun i => (a i : ℝ)) := by
  apply Set.Subset.antisymm
  · apply closedConvexHull_min _ (convex_Icc _ _) isClosed_Icc
    rintro v ⟨m, hm, s, hs, α, hα, hv⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [hv i]
      exact div_nonneg (Nat.cast_nonneg _) hm'.le
    · rw [hv i]
      have h1 : α i ≤ m * a i := le_trans (MvPolynomial.monomial_le_degreeOf i hα.1) (hs i)
      have h2 : (α i : ℝ) ≤ m * a i := by exact_mod_cast h1
      show (α i : ℝ) / m ≤ a i
      rw [div_le_iff₀ hm']
      linarith
  · have h : Set.Icc (0 : Fin n → ℝ) (fun i => (a i : ℝ)) =
        convexHull ℝ (Set.univ.pi (fun i => ({0, (a i : ℝ)} : Set ℝ))) := by
      rw [convexHull_pi, ← Set.pi_univ_Icc]
      congr 1
      funext i
      rw [convexHull_pair, segment_eq_Icc (Nat.cast_nonneg _)]
      rfl
    rw [h]
    refine convexHull_min ?_ convex_closedConvexHull
    intro v hv
    apply subset_closedConvexHull
    classical
    have hv' : ∀ i, v i = 0 ∨ v i = a i := fun i => by simpa using hv i (Set.mem_univ i)
    let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => if v i = 0 then 0 else a i)
    have hα : ∀ i, α i = if v i = 0 then 0 else a i := fun i => rfl
    refine ⟨1, le_rfl, MvPolynomial.monomial α 1, ?_, α, ?_, ?_⟩
    · intro i
      rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero, hα]
      split_ifs <;> simp
    · have hs : (MvPolynomial.monomial α (1 : ℂ)).support = {α} := by
        rw [MvPolynomial.support_monomial, if_neg one_ne_zero]
      refine ⟨by rw [hs]; simp, fun β hβ => ?_⟩
      rw [hs, Finset.mem_singleton] at hβ
      rw [hβ]
    · intro i
      rw [hα]
      rcases hv' i with h0 | h0
      · simp [h0]
      · split_ifs with h1
        · simp [h1]
        · simp [h0]

lemma icc_add {n : ℕ} (a b : Fin n → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.Icc 0 a + Set.Icc 0 b = Set.Icc 0 (a + b) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨add_nonneg hy.1 hz.1, add_le_add hy.2 hz.2⟩
  · rintro ⟨h0, h1⟩
    refine ⟨x ⊓ a, ⟨le_inf h0 ha, inf_le_right⟩, x - x ⊓ a, ⟨sub_nonneg.2 inf_le_left, ?_⟩, by simp⟩
    intro i
    have h2 := h1 i
    have h3 := hb i
    simp only [Pi.sub_apply, Pi.inf_apply, Pi.add_apply, Pi.zero_apply] at *
    rcases le_total (x i) (a i) with h | h
    · rw [inf_eq_left.2 h]; linarith
    · rw [inf_eq_right.2 h]; linarith

lemma sum_body {n : ℕ} (A : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    ∑ i ∈ S, okounkovBody (A i) = Set.Icc 0 (fun j => ∑ i ∈ S, (A i j : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Set.Icc_self (0 : Fin n → ℝ)).symm
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, ih, body_eq, icc_add]
    · congr 1
      funext j
      simp [Finset.sum_insert hi]
    · intro j; exact Nat.cast_nonneg _
    · intro j; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma vol_icc {n : ℕ} (a : Fin n → ℝ) (ha : 0 ≤ a) :
    MeasureTheory.volume.real (Set.Icc 0 a) = ∏ j, a j := by
  rw [MeasureTheory.measureReal_def, Real.volume_Icc_pi_toReal ha]
  simp

lemma sum_bij_eq {n : ℕ} {R : Type*} [CommRing R] (g : (Fin n → Fin n) → R) :
    ∑ f : Fin n → Fin n, (if Function.Bijective f then g f else 0)
      = ∑ σ : Equiv.Perm (Fin n), g σ := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun σ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    have hf' : Function.Bijective f := (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).2
    exact ⟨Equiv.ofBijective f hf', by simp, rfl⟩
  · intro σ _; rfl

lemma inter_eq {n : ℕ} (A : Fin n → Fin n → ℕ) :
    intersectionNumber A = ∑ σ : Equiv.Perm (Fin n), ∏ i, (A i (σ i) : ℤ) := by
  classical
  unfold intersectionNumber
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, MvPolynomial.coeff_sum,
    ← sum_bij_eq (fun f => ∏ i, (A i (f i) : ℤ))]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : ∏ i, (MvPolynomial.C (A i (f i) : ℤ) * MvPolynomial.X (f i) :
      MvPolynomial (Fin n) ℤ) =
      MvPolynomial.monomial (∑ i, Finsupp.single (f i) 1) (∏ i, (A i (f i) : ℤ)) := by
    rw [MvPolynomial.monomial_sum_index, Finset.prod_mul_distrib, map_prod]
    rfl
  rw [h1, MvPolynomial.coeff_monomial]
  congr 1
  apply propext
  constructor
  · intro h
    apply Finite.injective_iff_bijective.1 ∘ Finite.injective_iff_surjective.2
    intro j
    by_contra hj
    push Not at hj
    have := DFunLike.congr_fun h j
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hj] at this
  · intro h
    ext j
    obtain ⟨k, hk⟩ := h.2 j
    subst hk
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, h.1.eq_iff]

lemma sign_sum {n : ℕ} (f : Fin n → Fin n) :
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * (if ∀ j, f j ∈ S then 1 else 0)
      = if Function.Bijective f then 1 else 0 := by
  classical
  have h := Finset.prod_add (fun _ : Fin n => (1 : ℝ))
    (fun i => if ∃ j, f j = i then 0 else -1) Finset.univ
  rw [Finset.powerset_univ] at h
  trans ∏ i : Fin n, ((1 : ℝ) + if ∃ j, f j = i then 0 else -1)
  · rw [h]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const_one, one_mul]
    split_ifs with hS
    · rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℝ)), Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      · simp
      · intro i hi
        rw [if_neg]
        rintro ⟨j, rfl⟩
        exact (Finset.mem_sdiff.1 hi).2 (hS j)
    · push Not at hS
      obtain ⟨j, hj⟩ := hS
      rw [mul_zero]
      symm
      exact Finset.prod_eq_zero (i := f j) (by simp [hj]) (if_pos ⟨j, rfl⟩)
  · split_ifs with hf
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [if_pos (hf.2 i), add_zero]
    · have : ¬ Function.Surjective f := fun hs =>
        hf ⟨Finite.injective_iff_surjective.2 hs, hs⟩
      unfold Function.Surjective at this
      push Not at this
      obtain ⟨i, hi⟩ := this
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [if_neg (by push Not; exact hi)]
      norm_num

lemma ryser {n : ℕ} (A : Fin n → Fin n → ℝ) :
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * ∏ j, ∑ i ∈ S, A i j
      = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
  classical
  have h1 : ∀ S : Finset (Fin n), ∏ j, ∑ i ∈ S, A i j =
      ∑ f : Fin n → Fin n, (if ∀ j, f j ∈ S then 1 else 0) * ∏ j, A (f j) j := by
    intro S
    rw [Finset.prod_univ_sum]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp
  simp_rw [h1, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sign_sum, ite_mul, one_mul, zero_mul]
  rw [sum_bij_eq (fun f => ∏ j, A (f j) j), ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ]
  simp

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_408179.main := by
  intro n
  refine ⟨body_eq, fun a => ?_, fun A => ?_⟩
  · rw [body_eq, vol_icc _ (fun j => Nat.cast_nonneg _), inter_eq]
    push_cast
    have h : ∀ σ : Equiv.Perm (Fin n), ∏ i, (a (σ i) : ℝ) = ∏ i, (a i : ℝ) :=
      fun σ => Equiv.prod_comp σ (fun i => (a i : ℝ))
    simp [h, Fintype.card_perm]
  · rw [inter_eq]
    push_cast
    rw [← ryser (fun i j => (A i j : ℝ))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sum_body, vol_icc _ (fun j => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]

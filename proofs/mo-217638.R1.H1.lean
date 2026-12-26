import OMAReductions.R_mo_217638_R1
import Mathlib

/-!
Proof of `OMA.R_mo_217638_R1.H1`: ultraproduct / compactness transfer for `C_r` fields.
Using `Filter.hyperfilter ℕ`, we take the ultraproduct of the sequence of fields `K D`
and verify that bounded `C_r` up to degree `D` transfers to full `C_r`, while a uniform
anisotropic form of degree `d0` in `n0 > d0` variables transfers to an anisotropic form
over the ultraproduct, refuting `C_1`.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_217638 OMA.R_mo_217638_R1

namespace OMA.P_mo_217638_R1_H1

private def ultraIdeal (K : ℕ → Type) [∀ D, Field (K D)] : Ideal (∀ D, K D) where
  carrier := { f | { D : ℕ | f D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ) }
  add_mem' {a b} ha hb := by
    change { D : ℕ | (a + b) D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ)
    filter_upwards [ha, hb] with D hDa hDb
    simp [hDa, hDb]
  zero_mem' := by
    change { D : ℕ | (0 : ∀ D, K D) D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ)
    simp
  smul_mem' c {x} hx := by
    change { D : ℕ | (c • x) D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ)
    filter_upwards [hx] with D hDx
    simp [hDx]

private lemma ultraIdeal_isMaximal (K : ℕ → Type) [∀ D, Field (K D)] :
    (ultraIdeal K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    have hmem : { D : ℕ | (1 : ∀ D, K D) D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ) := h1
    have hempty : ({ D : ℕ | (1 : ∀ D, K D) D = 0 } : Set ℕ) = ∅ := by
      ext D
      simp
    rw [hempty] at hmem
    exact Filter.empty_notMem _ hmem
  · intro J x hle hx_not hxJ
    have hcompl : { D : ℕ | x D ≠ 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
      have h1 : ({ D : ℕ | x D = 0 } : Set ℕ) ∉ (Filter.hyperfilter ℕ : Filter ℕ) := hx_not
      exact (Ultrafilter.compl_mem_iff_notMem (f := Filter.hyperfilter ℕ)).mpr h1
    let y : ∀ D, K D := fun D => (x D)⁻¹
    have hsub : (1 : ∀ D, K D) - y * x ∈ ultraIdeal K := by
      change { D : ℕ | ((1 : ∀ D, K D) - y * x) D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ)
      filter_upwards [hcompl] with D hD
      simp [y, inv_mul_cancel₀ hD]
    have h1 : (1 : ∀ D, K D) - y * x ∈ J := hle hsub
    have h2 : y * x ∈ J := J.mul_mem_left y hxJ
    have h3 : (1 : ∀ D, K D) - y * x + y * x ∈ J := J.add_mem h1 h2
    simpa using h3

private def UltraField (K : ℕ → Type) [∀ D, Field (K D)] : Type :=
  (∀ D, K D) ⧸ ultraIdeal K

private noncomputable instance ultraFieldInst (K : ℕ → Type) [∀ D, Field (K D)] :
    Field (UltraField K) :=
  @Ideal.Quotient.field (∀ D, K D) _ (ultraIdeal K) (ultraIdeal_isMaximal K)

private def ultraMk (K : ℕ → Type) [∀ D, Field (K D)] :
    (∀ D, K D) →+* UltraField K :=
  Ideal.Quotient.mk (ultraIdeal K)

private lemma ultraMk_surjective (K : ℕ → Type) [∀ D, Field (K D)] :
    Function.Surjective (ultraMk K) :=
  Ideal.Quotient.mk_surjective

private lemma ultraMk_eq_zero_iff (K : ℕ → Type) [∀ D, Field (K D)] (v : ∀ D, K D) :
    ultraMk K v = 0 ↔ v ∈ ultraIdeal K :=
  Ideal.Quotient.eq_zero_iff_mem

private lemma mem_hyperfilter_of_finset_biUnion {ι : Type*} {s : Finset ι} {P : ι → Set ℕ}
    (h : (⋃ i ∈ s, P i) ∈ (Filter.hyperfilter ℕ : Filter ℕ)) :
    ∃ i ∈ s, P i ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at h
  | @insert a t ha ih =>
    have h' : P a ∪ (⋃ i ∈ t, P i) ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
      simpa [Finset.set_biUnion_insert] using h
    rcases (Ultrafilter.union_mem_iff (f := Filter.hyperfilter ℕ)).mp h' with hPa | hPt
    · exact ⟨a, Finset.mem_insert_self a t, hPa⟩
    · rcases ih hPt with ⟨i, hit, hPi⟩
      exact ⟨i, Finset.mem_insert_of_mem hit, hPi⟩

private lemma eval_sum_monomial {n : ℕ} {R : Type*} [CommSemiring R]
    (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → R) (x : Fin n → R) :
    MvPolynomial.eval x (∑ m ∈ s, MvPolynomial.monomial m (c m)) =
      ∑ m ∈ s, c m * ∏ i : Fin n, x i ^ m i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

private lemma sum_support_eq_univ {n : ℕ} (m : Fin n →₀ ℕ) :
    ∑ i ∈ m.support, m i = ∑ i : Fin n, m i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  exact Finsupp.notMem_support_iff.mp hi

private lemma isHomogeneous_sum_monomial {n d : ℕ} {R : Type*} [CommSemiring R]
    (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → R)
    (hs : ∀ m ∈ s, ∑ i ∈ m.support, m i = d) :
    (∑ m ∈ s, MvPolynomial.monomial m (c m)).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum s _ d fun m hm => ?_
  intro k hk
  rw [MvPolynomial.coeff_monomial] at hk
  split_ifs at hk with hmk
  · subst hmk
    simpa [Finsupp.weight_apply, Finsupp.sum] using hs m hm
  · exact False.elim (hk rfl)

private noncomputable def degMonomials (n0 d0 : ℕ) : Finset (Fin n0 →₀ ℕ) :=
  (Finset.univ.image fun g : Fin n0 → Fin (d0 + 1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ))).filter
    (fun m => ∑ i : Fin n0, m i = d0)

private lemma mem_degMonomials_iff {n0 d0 : ℕ} (m : Fin n0 →₀ ℕ) :
    m ∈ degMonomials n0 d0 ↔ ∑ i : Fin n0, m i = d0 := by
  simp only [degMonomials, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.2
  · intro hsum
    refine ⟨⟨fun i => ⟨m i, ?_⟩, ?_⟩, hsum⟩
    · have hle : m i ≤ ∑ j : Fin n0, m j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
      omega
    · ext i
      simp

private lemma mem_hyperfilter_ge (d : ℕ) :
    { D : ℕ | d ≤ D } ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
  refine Filter.mem_hyperfilter_of_finite_compl ?_
  have hEq : ({ D : ℕ | d ≤ D } : Set ℕ)ᶜ = { D : ℕ | D < d } := by
    ext D
    simp
  rw [hEq]
  exact Set.finite_lt_nat d

private lemma ultraField_isC (r : ℝ) (K : ℕ → Type) [∀ D, Field (K D)]
    (hcb : ∀ D : ℕ, ∀ d n : ℕ, 1 ≤ d → d ≤ D → ((n : ℝ) > (d : ℝ) ^ r) →
      ∀ f : MvPolynomial (Fin n) (K D), f.IsHomogeneous d →
        ∃ x : Fin n → K D, x ≠ 0 ∧ MvPolynomial.eval x f = 0) :
    IsC r (UltraField K) := by
  intro d n hd hnr f hf
  let q := ultraMk K
  have hq_surj : Function.Surjective q := ultraMk_surjective K
  let cLift : (Fin n →₀ ℕ) → (∀ D, K D) := fun m => (hq_surj (f.coeff m)).choose
  have hcLift : ∀ m, q (cLift m) = f.coeff m := fun m => (hq_surj (f.coeff m)).choose_spec
  let liftPoly : ∀ D, MvPolynomial (Fin n) (K D) :=
    fun D => ∑ m ∈ f.support, MvPolynomial.monomial m (cLift m D)
  have hlift_hom : ∀ D, (liftPoly D).IsHomogeneous d := fun D => by
    refine isHomogeneous_sum_monomial f.support (fun m => cLift m D) fun m hm => ?_
    exact (MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support hf hm).symm
  have hex : ∀ D, ∃ x : Fin n → K D, d ≤ D → x ≠ 0 ∧ MvPolynomial.eval x (liftPoly D) = 0 := by
    intro D
    by_cases hle : d ≤ D
    · rcases hcb D d n hd hle hnr (liftPoly D) (hlift_hom D) with ⟨x, hxne, hxeval⟩
      exact ⟨x, fun _ => ⟨hxne, hxeval⟩⟩
    · exact ⟨0, fun h => False.elim (hle h)⟩
  let xD : ∀ D, Fin n → K D := fun D => (hex D).choose
  have hxD : ∀ D, d ≤ D → xD D ≠ 0 ∧ MvPolynomial.eval (xD D) (liftPoly D) = 0 :=
    fun D => (hex D).choose_spec
  let xSeq : Fin n → (∀ D, K D) := fun i D => xD D i
  let x : Fin n → UltraField K := fun i => q (xSeq i)
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    have hge : { D : ℕ | d ≤ D } ∈ (Filter.hyperfilter ℕ : Filter ℕ) := mem_hyperfilter_ge d
    have hsub : { D : ℕ | d ≤ D } ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), { D : ℕ | xSeq i D ≠ 0 } := by
      intro D hD
      have hne : xD D ≠ 0 := (hxD D hD).1
      have hex_i : ∃ i : Fin n, xD D i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex_i with ⟨i, hi⟩
      exact Set.mem_biUnion (Finset.mem_univ i) hi
    have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), { D : ℕ | xSeq i D ≠ 0 }) ∈
        (Filter.hyperfilter ℕ : Filter ℕ) := Filter.mem_of_superset hge hsub
    rcases mem_hyperfilter_of_finset_biUnion hunion with ⟨i0, _, hi0_ne⟩
    have hxi0 : q (xSeq i0) = 0 := congrFun hx0 i0
    have hi0_eq : { D : ℕ | xSeq i0 D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
      (ultraMk_eq_zero_iff K (xSeq i0)).mp hxi0
    have hinter : ({ D : ℕ | xSeq i0 D ≠ 0 } ∩ { D : ℕ | xSeq i0 D = 0 }) ∈
        (Filter.hyperfilter ℕ : Filter ℕ) := Filter.inter_mem hi0_ne hi0_eq
    have hempty : ({ D : ℕ | xSeq i0 D ≠ 0 } ∩ { D : ℕ | xSeq i0 D = 0 } : Set ℕ) = ∅ := by
      ext D
      simp
    rw [hempty] at hinter
    exact Filter.empty_notMem _ hinter
  · let v : ∀ D, K D := ∑ m ∈ f.support, cLift m * ∏ i : Fin n, (xSeq i) ^ m i
    have heval : MvPolynomial.eval x f = q v := by
      rw [MvPolynomial.eval_eq']
      simp only [v, map_sum, map_mul, map_prod, map_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcLift m]
    rw [heval, ultraMk_eq_zero_iff K v]
    change { D : ℕ | v D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ)
    have hge : { D : ℕ | d ≤ D } ∈ (Filter.hyperfilter ℕ : Filter ℕ) := mem_hyperfilter_ge d
    refine Filter.mem_of_superset hge fun D hD => ?_
    have hvD : v D = MvPolynomial.eval (xD D) (liftPoly D) := by
      rw [eval_sum_monomial]
      simp [v, xSeq, Finset.sum_apply, Finset.prod_apply]
    change v D = 0
    rw [hvD]
    exact (hxD D hD).2

private lemma ultraField_not_isC1 (d0 n0 : ℕ) (K : ℕ → Type) [∀ D, Field (K D)]
    (hd0 : 1 ≤ d0) (hlt : d0 < n0)
    (han : ∀ D : ℕ, ∃ F : MvPolynomial (Fin n0) (K D), F.IsHomogeneous d0 ∧
      ∀ x : Fin n0 → K D, x ≠ 0 → MvPolynomial.eval x F ≠ 0) :
    ¬ IsC (1 : ℝ) (UltraField K) := by
  intro hC1
  let FD : ∀ D, MvPolynomial (Fin n0) (K D) := fun D => (han D).choose
  have hFD_hom : ∀ D, (FD D).IsHomogeneous d0 := fun D => (han D).choose_spec.1
  have hFD_aniso : ∀ D, ∀ x : Fin n0 → K D, x ≠ 0 → MvPolynomial.eval x (FD D) ≠ 0 :=
    fun D => (han D).choose_spec.2
  let q := ultraMk K
  have hq_surj : Function.Surjective q := ultraMk_surjective K
  let M : Finset (Fin n0 →₀ ℕ) := degMonomials n0 d0
  let coeffSeq : (Fin n0 →₀ ℕ) → (∀ D, K D) := fun m D => (FD D).coeff m
  let F : MvPolynomial (Fin n0) (UltraField K) :=
    ∑ m ∈ M, MvPolynomial.monomial m (q (coeffSeq m))
  have hF_hom : F.IsHomogeneous d0 := by
    refine isHomogeneous_sum_monomial M (fun m => q (coeffSeq m)) fun m hm => ?_
    rw [sum_support_eq_univ]
    exact (mem_degMonomials_iff m).mp hm
  have hnr : (n0 : ℝ) > (d0 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact Nat.cast_lt.mpr hlt
  rcases hC1 d0 n0 hd0 hnr F hF_hom with ⟨x, hxne, hxeval⟩
  let xSeq : Fin n0 → (∀ D, K D) := fun i => (hq_surj (x i)).choose
  have hxSeq : ∀ i, q (xSeq i) = x i := fun i => (hq_surj (x i)).choose_spec
  have hex_i : ∃ i0 : Fin n0, x i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hxne (funext hall)
  rcases hex_i with ⟨i0, hi0⟩
  have hnotmem : xSeq i0 ∉ ultraIdeal K := by
    intro hmem
    exact hi0 ((hxSeq i0).symm.trans ((ultraMk_eq_zero_iff K (xSeq i0)).mpr hmem))
  have hS1 : { D : ℕ | xSeq i0 D ≠ 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
    (Ultrafilter.compl_mem_iff_notMem (f := Filter.hyperfilter ℕ)).mpr hnotmem
  let v : ∀ D, K D := ∑ m ∈ M, coeffSeq m * ∏ i : Fin n0, (xSeq i) ^ m i
  have hqv : q v = 0 := by
    have heval : MvPolynomial.eval x F = q v := by
      rw [eval_sum_monomial]
      simp only [v, map_sum, map_mul, map_prod, map_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hxSeq i]
    rw [← heval]
    exact hxeval
  have hS2 : { D : ℕ | v D = 0 } ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
    (ultraMk_eq_zero_iff K v).mp hqv
  have hne_inter : ({ D : ℕ | xSeq i0 D ≠ 0 } ∩ { D : ℕ | v D = 0 }).Nonempty :=
    Filter.nonempty_of_mem (Filter.inter_mem hS1 hS2)
  rcases hne_inter with ⟨D, hD1, hD2⟩
  have hxD_ne : (fun i : Fin n0 => xSeq i D) ≠ 0 := by
    intro h0
    exact hD1 (congrFun h0 i0)
  have hsupp_sub : (FD D).support ⊆ M := by
    intro m hm
    rw [mem_degMonomials_iff, ← sum_support_eq_univ]
    exact (MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support (hFD_hom D) hm).symm
  have hvD_eq : v D = MvPolynomial.eval (fun i : Fin n0 => xSeq i D) (FD D) := by
    rw [MvPolynomial.eval_eq']
    simp only [v, coeffSeq, Finset.sum_apply, Finset.prod_apply, Pi.mul_apply, Pi.pow_apply]
    symm
    refine Finset.sum_subset hsupp_sub fun m _ hm_not => ?_
    rw [MvPolynomial.notMem_support_iff.mp hm_not, zero_mul]
  exact hFD_aniso D (fun i => xSeq i D) hxD_ne (hvD_eq.symm.trans hD2)

end OMA.P_mo_217638_R1_H1

theorem OMA.solution : OMA.R_mo_217638_R1.H1 := by
  intro r d0 n0 hd0 hlt hfam
  let K : ℕ → Type := fun D => (hfam D).choose
  let _ : ∀ D, Field (K D) := fun D => (hfam D).choose_spec.choose
  have hcb : ∀ D : ℕ, ∀ d n : ℕ, 1 ≤ d → d ≤ D → ((n : ℝ) > (d : ℝ) ^ r) →
      ∀ f : MvPolynomial (Fin n) (K D), f.IsHomogeneous d →
        ∃ x : Fin n → K D, x ≠ 0 ∧ MvPolynomial.eval x f = 0 :=
    fun D => (hfam D).choose_spec.choose_spec.1
  have han : ∀ D : ℕ, ∃ F : MvPolynomial (Fin n0) (K D), F.IsHomogeneous d0 ∧
      ∀ x : Fin n0 → K D, x ≠ 0 → MvPolynomial.eval x F ≠ 0 :=
    fun D => (hfam D).choose_spec.choose_spec.2
  exact ⟨OMA.P_mo_217638_R1_H1.UltraField K, inferInstance,
    OMA.P_mo_217638_R1_H1.ultraField_isC r K hcb,
    OMA.P_mo_217638_R1_H1.ultraField_not_isC1 d0 n0 K hd0 hlt han⟩
